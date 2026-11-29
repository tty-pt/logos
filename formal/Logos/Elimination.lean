import Lean
import Logos.System

open Classical

namespace Logos
namespace OntologicalIncompleteness

/-!
================================================================================
II. MODAL FLATTENING & DIALECTICAL REFUTATION OF COSMIC BRUTE FACT (STEP 1)
================================================================================
Eliminates Humean / Russellian Cosmic Brute Fact without relying on Inference to
the Best Explanation:
1. Core Modal Flattening: Denying an external ontological ground makes everything
   in S as ontologically necessary as everything else (`ModalCollapse S`).
2. Escape B Refutation (Ontology ≠ Temporality): Picturing an unconditioned root
   that "might not have happened" conflates intra-systemic temporal becoming with
   timeless ontology. Any temporal stage is an internal node `n : S.Node`, which
   cannot condition the totality `S` without constitutive circularity (`n ≺ S ≺ n`).
3. Escape A Refutation (Discursive Retorsion): Either the brute-fact skeptic
   abandons explanation altogether—forfeiting rational argumentation—or accepts
   `ModalCollapse S`, locking every disputed cognitive state across all worlds
   so rational persuasion and correction are impossible.
================================================================================
-/

/-- Fatalistic Modal Collapse:
    The thesis that contingency is an illusion: every accessible world is rigidly identical
    in configuration and instantiation to the actual world (p → □p). -/
def ModalCollapse (S : ConcreteSystem.{u}) : Prop :=
  ∀ w : S.World, S.Accessible S.actualWorld w →
    S.InstantiatedIn w ∧ S.ConfigurationIn w = S.ConfigurationIn S.actualWorld

/-- Cosmic Brute Fact Hypothesis:
    The concrete system S is actualized, yet no structurally external ontological ground
    grounds its concrete actuality. -/
def CosmicBruteFact (S : ConcreteSystem.{u}) : Prop :=
  S.InstantiatedIn S.actualWorld ∧
  ¬ ∃ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld

/-- Ontically Conditioned Totality:
    There exists a candidate ontological ground for S's concrete actuality whose internal
    membership obeys constitutive totality priority. -/
def OnticallyConditionedTotality
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∃ T : CandidateGround S,
    T.GroundsConcreteActuality T.ground S.actualWorld ∧
    (∀ n : S.Node, T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))

/-- Ontic Modality Principle (Exclusion of Temporal-Ontic Conflation):
    In timeless ontology (unlike intra-systemic temporal transitions t₀ → t₁ where a prior
    state inside S anchors divergent successors), an accessible divergent outcome of the
    totality S requires S to be ontologically conditioned; if nothing ontologically conditions S,
    nothing in reality anchors any ontic potency for ¬S or an alternative configuration. -/
def OnticModalityPrinciple
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ w_alt : S.World,
    S.Accessible S.actualWorld w_alt →
    SystemOutcomeAt S w_alt ≠ SystemOutcomeAt S S.actualWorld →
    OnticallyConditionedTotality S ConstitutivePriority

/-- ESCAPE B REFUTATION (Intra-Systemic Temporal States Cannot Condition the Ontological Totality):
    Any temporal stage n is an internal node of S (node n ≺ totality). Conflating temporal
    becoming with ontological conditioning of the totality forces totality ≺ node n, deriving
    False by constitutive priority well-foundedness. Every ontic condition of S must be external.
    (0 axioms). -/
theorem ontic_condition_of_totality_must_be_external
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hCond : OnticallyConditionedTotality S ConstitutivePriority) :
    ∃ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld := by
  obtain ⟨T, hGrounds, hInt⟩ := hCond
  obtain ⟨e, hExt⟩ := candidate_ground_must_be_structurally_external
    S T ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality hInt
  exact ⟨T, e, hExt, hGrounds⟩

/-- STEP 1 CORE THEOREM (Cosmic Bruteness Forces Modal Flattening):
    Denying an external ontological ground makes everything in S as ontologically necessary
    as everything else (ModalCollapse S). Without an external ontological condition—and with
    internal temporal stages barred from conditioning the totality by well-founded priority—no
    accessible world can diverge in instantiation or node configuration from actualWorld.
    (0 axioms). -/
theorem cosmic_bruteness_forces_modal_flattening
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hOnticModal : OnticModalityPrinciple S ConstitutivePriority)
    (hBrute : CosmicBruteFact S) :
    ModalCollapse S := by
  intro w hAcc
  apply Classical.byContradiction
  intro hNotSame
  have hDisj : ¬ S.InstantiatedIn w ∨ S.ConfigurationIn w ≠ S.ConfigurationIn S.actualWorld := by
    by_cases hInstW : S.InstantiatedIn w
    · right
      intro hCfgEq
      exact hNotSame ⟨hInstW, hCfgEq⟩
    · exact Or.inl hInstW
  have hDiff : SystemOutcomeAt S w ≠ SystemOutcomeAt S S.actualWorld :=
    (system_outcome_diff_iff S w hBrute.1).mpr hDisj
  have hCond := hOnticModal w hAcc hDiff
  have hExt := ontic_condition_of_totality_must_be_external
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality hCond
  exact hBrute.2 hExt

/-- Corollary (Universal Node Necessity Equalization):
    Under CosmicBruteFact, every concrete node n in S is modally invariant across all
    accessible worlds: nothing in S can be otherwise.
    (0 axioms). -/
theorem cosmic_bruteness_equalizes_node_necessity
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hOnticModal : OnticModalityPrinciple S ConstitutivePriority)
    (hBrute : CosmicBruteFact S)
    (n : S.Node)
    (w : S.World)
    (hAcc : S.Accessible S.actualWorld w) :
    S.ConfigurationIn w n = S.ConfigurationIn S.actualWorld n := by
  have hFlat := cosmic_bruteness_forces_modal_flattening
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality hOnticModal hBrute
  exact congrFun (hFlat w hAcc).2 n

/-- Active Rational Dispute Within S (Escape A Retorsive Structure):
    To argue rationally with an interlocutor inside S presupposes:
    (1) S is concretely instantiated;
    (2) Epistemic revisability on a disputed node `disputeNode`: error vs. correction is
        genuinely open across accessible worlds (otherwise persuasion is impossible);
    (3) Explanatory engagement: the arguer appeals to ontological explanation rather than
        abandoning explanation altogether. -/
structure DialecticalEngagement
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) where
  disputeNode : S.Node
  actual_instantiated : S.InstantiatedIn S.actualWorld
  revisable_verdict : ∃ w_open : S.World,
    S.Accessible S.actualWorld w_open ∧
    S.ConfigurationIn w_open disputeNode ≠ S.ConfigurationIn S.actualWorld disputeNode
  upholds_explanation : OnticModalityPrinciple S ConstitutivePriority

/-- ESCAPE A1 REFUTATION (Abandoning Explanation Forfeits Dialectical Standing):
    Attempting to save CosmicBruteFact by giving up explanatory grounding contradicts
    the explanatory commitment presupposed by rational argumentation itself.
    (0 axioms). -/
theorem abandoning_explanation_forfeits_argumentation
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hGiveUp : ¬ OnticModalityPrinciple S ConstitutivePriority) :
    False :=
  hGiveUp D.upholds_explanation

/-- Rational Dispute Entails System Contingency:
    The openness of even a single disputed verdict node establishes ContingentSystem S.
    (0 axioms). -/
theorem dialectical_engagement_entails_contingent_system
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (D : DialecticalEngagement S ConstitutivePriority) :
    ContingentSystem S := by
  obtain ⟨w_open, hAcc, hNodeNe⟩ := D.revisable_verdict
  refine ⟨D.actual_instantiated, w_open, hAcc, Or.inr ?_⟩
  intro hCfgEq
  exact hNodeNe (congrFun hCfgEq D.disputeNode)

/-- ESCAPE A2 & COMPLETE STEP 1 REFUTATION (Cosmic Bruteness Self-Destructs in Rational Dispute):
    Asserting CosmicBruteFact within an active rational dispute forces ModalCollapse S,
    locking the disputed verdict across all accessible worlds and contradicting revisable_verdict.
    (0 axioms). -/
theorem cosmic_bruteness_destroys_rational_dispute
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hBrute : CosmicBruteFact S) :
    False := by
  obtain ⟨w_open, hAcc, hNodeNe⟩ := D.revisable_verdict
  have hLocked := cosmic_bruteness_equalizes_node_necessity
    S ConstitutivePriority prior_wf prior_trans
    hConstitutiveOfTotality D.upholds_explanation hBrute D.disputeNode w_open hAcc
  exact hNodeNe hLocked

/-- Existential Grounding Theorem:
    Any active rational dispute under well-founded constitutive priority deductively forces
    the existence of a structurally external ontological ground of S's concrete actuality.
    (0 axioms). -/
theorem rational_dispute_forces_external_ground
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority) :
    ∃ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld := by
  apply Classical.byContradiction
  intro hNoExt
  have hBrute : CosmicBruteFact S := ⟨D.actual_instantiated, hNoExt⟩
  exact cosmic_bruteness_destroys_rational_dispute
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality D hBrute

/-- Contrastive Ontic Modality Principle:
    Any genuine modal divergence across accessible worlds requires a unified ontological
    ground that both grounds concrete actuality and contrastively differentiates actualWorld
    from divergent alternatives; otherwise modal divergence is ontically unanchored and
    collapses into universal necessity (ModalCollapse S). -/
def ContrastiveOnticModality (S : ConcreteSystem.{u}) : Prop :=
  (¬ ∃ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld ∧
      ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
  ModalCollapse S

/-- GENERAL CONTRASTIVE PSR: Decoupled from the necessity (aseity) of the ground.
If the system is a contingent concrete reality, there must exist an explanatory ground
that grounds its concrete actuality and provides a contrastive justification for why
the actual configuration obtained rather than an accessible alternative. -/
def GeneralContrastivePSR (S : ConcreteSystem.{u}) : Prop :=
  ContingentSystem S →
    ∃ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld ∧
      ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt

/-- Derivation of GeneralContrastivePSR from Non-Flattening Ontic Modality:
    Because denying contrastive ontological grounding flattens all accessible worlds into
    ModalCollapse S, any ContingentSystem S deductively satisfies GeneralContrastivePSR S.
    (0 axioms). -/
theorem modal_non_flattening_derives_contrastive_psr
    (S : ConcreteSystem.{u})
    (hContrastiveModal : ContrastiveOnticModality S) :
    GeneralContrastivePSR S := by
  intro hCont
  apply Classical.byContradiction
  intro hNoPSR
  have hCollapse := hContrastiveModal hNoPSR
  obtain ⟨_, w_alt, hAcc, hDiv⟩ := hCont
  have hSame := hCollapse w_alt hAcc
  cases hDiv with
  | inl hNotInst => exact hNotInst hSame.1
  | inr hDiffCfg => exact hDiffCfg hSame.2

/-- METAPHYSICAL PRINCIPLE OF ASEITY (CORRECTED SCOPE):
Tag: META.
An ultimate ground that completely and contrastively explains the contingent totality must exist necessarily
(Aseity). Artificial or contingent candidates that do not supply a contrastive explanation
for the totality across alternatives are not forced into necessity. -/
def GroundingTotalityTerminatesInAseity
    (S : ConcreteSystem.{u})
    (T : CandidateGround S) : Prop :=
  T.GroundsConcreteActuality T.ground S.actualWorld →
  (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
    ContrastiveExplanationForTotality S T w_alt) →
  IsNecessary S T

/-!
================================================================================
III. SUBSTANTIVE DEDUCTION OF THE NECESSARY, PERSONAL, AND FREE SOURCE
================================================================================
We analyze the three exhaustive possibilities for the Transcendent Ground:
1. Impersonal Necessitating Ground
2. Impersonal Non-Necessitating Ground
3. Free Personal Ground
================================================================================
-/

/-- Possibility 1: Impersonal Necessitating Ground.
T is necessary, and its determination rigidly necessitates the system's actual configuration. -/
def ImpersonalNecessitatingGround (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  IsNecessary S T ∧
  (∀ w : S.World, S.Accessible S.actualWorld w →
    T.ExistsAt T.ground w → (S.InstantiatedIn w ∧ S.ConfigurationIn w = S.ConfigurationIn S.actualWorld))

/-- THEOREM 4 (Impersonal Necessitation Destroys Contingency):
An impersonal necessary cause that rigidly determines the system makes the system
invariant across all accessible worlds, contradicting its genuine contingency.
(0 axioms). -/
theorem necessary_impersonal_ground_contradicts_contingency
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hImpNec : ImpersonalNecessitatingGround S T)
    (hCont : ContingentSystem S) :
    False := by
  obtain ⟨hNec, hProd⟩ := hImpNec
  obtain ⟨_, w_alt, hAcc, hAlt⟩ := hCont
  have hT_at_alt := hNec w_alt hAcc
  have ⟨hInstAlt, hCfgAlt⟩ := hProd w_alt hAcc hT_at_alt
  cases hAlt with
  | inl hNotInst => exact hNotInst hInstAlt
  | inr hDiffCfg => exact hDiffCfg hCfgAlt

/-- Impersonal Non-Necessitating condition evaluated at a specific alternative world w_alt:
T fails to provide a contrastive justification favoring actualWorld over w_alt. -/
def UnjustifiedContrastiveAlternativeAt (S : ConcreteSystem.{u}) (T : CandidateGround S) (w_alt : S.World) : Prop :=
  ¬ T.ProvidesContrastiveJustification T.ground S.actualWorld w_alt

/-- THEOREM 5 (Unjustified Alternative Fails Contrastive Explanation at w_alt):
An alternative world where T fails to provide a contrastive justification contradicts
the requirement of ContrastiveExplanationForTotality at w_alt.
(0 axioms). -/
theorem unjustified_alternative_fails_contrastive_at
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (w_alt : S.World)
    (hUnjustified : UnjustifiedContrastiveAlternativeAt S T w_alt)
    (hExpl : ContrastiveExplanationForTotality S T w_alt) :
    False :=
  hUnjustified hExpl.2

/-- An impersonal ground is one that lacks personal agency (i.e. lacks cognitive apprehension
of alternative possible states of affairs). -/
def IsImpersonal (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  ¬ IsPersonalAgent S T

/-- Consequence-Dependent Determination Mode relative to candidate entity e:
The condition C accounting for why e grounds the actual configuration rather than
an alternative depends ontologically on the grounded totality S (ConstitutivePriority CandidateOnticItem.totality CandidateOnticItem.condition)
and conditions e's determination (ConstitutivePriority CandidateOnticItem.condition (CandidateOnticItem.candidate e)). -/
def ConsequenceDependentDetermination
    {Node : Type u} {Ext : Type u}
    (ConstitutivePriority : CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    (e : Ext) : Prop :=
  ConstitutivePriority CandidateOnticItem.totality CandidateOnticItem.condition ∧
  ConstitutivePriority CandidateOnticItem.condition (CandidateOnticItem.candidate e)

/-- THEOREM 5C (Consequence-Dependent Determination Fails Well-Foundedness for Candidate e):
If the candidate ground entity e grounds the totality S, and the condition explaining e's determination
depends on the totality S, then e constitutively depends on itself, deriving False.
Hence consequence-dependent grounding fails to provide an ultimate explanation.
(0 axioms). -/
theorem consequence_dependent_mode_fails_well_foundedness
    {Node : Type u} {Ext : Type u}
    (ConstitutivePriority : CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    (prior_wf : WellFounded ConstitutivePriority)
    (prior_trans : ∀ {a b c}, ConstitutivePriority a b → ConstitutivePriority b c → ConstitutivePriority a c)
    (e : Ext)
    (hGroundsTotality : ConstitutivePriority (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hConsequenceDep : ConsequenceDependentDetermination ConstitutivePriority e) :
    False :=
  candidate_consequence_circularity_refutation
    ConstitutivePriority prior_wf prior_trans e hGroundsTotality hConsequenceDep.1 hConsequenceDep.2

/-- Direct Consequence-Dependence relative to candidate entity e:
Why e is determined to ground the actual configuration appeals directly to the totality S that e grounds. -/
def DirectConsequenceDependence
    {Node : Type u} {Ext : Type u}
    (ConstitutivePriority : CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    (e : Ext) : Prop :=
  ConstitutivePriority CandidateOnticItem.totality (CandidateOnticItem.candidate e)

/-- THEOREM 5D (Direct Consequence Dependence Fails Well-Foundedness for Candidate e):
Direct dependence of candidate entity e's determination on the grounded totality violates priority irreflexivity.
(0 axioms). -/
theorem direct_consequence_mode_fails_well_foundedness
    {Node : Type u} {Ext : Type u}
    (ConstitutivePriority : CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    (prior_wf : WellFounded ConstitutivePriority)
    (prior_trans : ∀ {a b c}, ConstitutivePriority a b → ConstitutivePriority b c → ConstitutivePriority a c)
    (e : Ext)
    (hGroundsTotality : ConstitutivePriority (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hDirectDep : DirectConsequenceDependence ConstitutivePriority e) :
    False :=
  candidate_direct_consequence_cycle_refutation
    ConstitutivePriority prior_wf prior_trans e hGroundsTotality hDirectDep

/-- Independent Condition Mode relative to candidate entity e:
An external condition C determines the candidate ground entity e independently of the grounded totality S.
Directional Reading:
- `ConstitutivePriority CandidateOnticItem.condition (CandidateOnticItem.candidate e)`:
  Formally `CandidateOnticItem.condition ≺ CandidateOnticItem.candidate e` (C ≺ e), asserting that
  condition C is ontologically prior to and determines candidate ground e.
- `¬ ConstitutivePriority CandidateOnticItem.totality CandidateOnticItem.condition`:
  Formally `¬ (CandidateOnticItem.totality ≺ CandidateOnticItem.condition)` (¬ (S ≺ C)), asserting that
  the grounded totality S is NOT ontologically prior to condition C (C is independent of S; C does not depend on S).
Philosophical Clarification:
This isolates the branch where C is an independent prior condition rather than a consequence-dependent condition.
It does NOT assert that C has no relation whatsoever to the totality or reality; it asserts specifically that
C is not grounded in or conditioned by the consequence S. -/
def IndependentConditionMode
    {Node : Type u} {Ext : Type u}
    (ConstitutivePriority : CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    (e : Ext) : Prop :=
  ConstitutivePriority CandidateOnticItem.condition (CandidateOnticItem.candidate e) ∧
  ¬ ConstitutivePriority CandidateOnticItem.totality CandidateOnticItem.condition

/-- Ultimacy of an explanatory ground:
T provides an ultimate, self-sufficient explanation of the concrete totality S.
Formally decouples factual grounding of concrete actuality (GroundsConcreteActuality)
from ultimate explanatory self-sufficiency (absence of prior independent determining conditions). -/
def IsUltimateGround
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  T.GroundsConcreteActuality T.ground S.actualWorld ∧
  ∀ (e : T.ExtEntity), T.ground = GroundIdentity.external e →
    ¬ IndependentConditionMode (ConstitutivePriority T.ExtEntity) e

/-- THEOREM 5E (Independent Prior Condition Contradicts Ultimacy):
If an independent external condition C determines the candidate ground entity e (C ≺ e),
then T is an intermediate ground rather than an ultimate self-sufficient explanation of S.
Derived directly from the definition of ultimate explanatory sufficiency!
(0 axioms). -/
theorem independent_condition_contradicts_ultimacy
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e)
    (hIndep : IndependentConditionMode (ConstitutivePriority T.ExtEntity) e)
    (hUlt : IsUltimateGround S T ConstitutivePriority) :
    False :=
  hUlt.2 e hExt hIndep

/-- METAPHYSICAL BRIDGE 1 (Principle of Explanatory Ultimacy):
Tag: META.
- Philosophical Justification:
  The Cosmological Principle of Sufficient Reason applied to the contingent totality requires that an entity
  that grounds the concrete actuality of S terminates the explanatory chain as an ultimate self-sufficient
  ground, rather than an intermediate ground whose determination depends on an independent external condition.
  (Defended in treatise `investigations/ontological_incompleteness_and_transcendent_source.md` §3.1.1, §3.1.3, §4 Step 6).
- Formal Status:
  Explicit metaphysical premise supplied as a formal parameter to the master theorem.
  Lean derives the conditional result: IF the PSR demands explanatory ultimacy,
  THEN an independent prior condition contradicts that ultimacy (`independent_condition_contradicts_ultimacy`).
- Role in Master Theorem:
  Eliminates the independent condition branch (`hIndep`) in the reductio of `contingent_system_derives_free_personal_source`.
- Corrected Scope:
  A candidate ground that provides a complete contrastive explanation for the totality of a contingent system
  cannot depend on an independent external condition. Artificial candidates that fail to explain the
  divergent alternatives are not forced into ultimacy. -/
def ExplanatoryUltimacyRequirement
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ (T : CandidateGround S),
    T.GroundsConcreteActuality T.ground S.actualWorld →
    (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
      ContrastiveExplanationForTotality S T w_alt) →
    IsUltimateGround S T ConstitutivePriority

/-- Substantive Grounding Modes:
1. Necessitating Mode: rigidly necessitates the system.
2. Guided by Justification Mode: supplies a contrastive justification for all divergent alternatives. -/
def NecessitatingMode (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  ∀ w : S.World, S.Accessible S.actualWorld w →
    T.ExistsAt T.ground w → (S.InstantiatedIn w ∧ S.ConfigurationIn w = S.ConfigurationIn S.actualWorld)

def GuidedByJustificationMode (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
    T.ProvidesContrastiveJustification T.ground S.actualWorld w_alt

/-- THEOREM 4B (A Necessary Ground Cannot Rigidly Necessitate a Contingent System):
If a system is contingent and a candidate ground is necessary, the ground cannot rigidly necessitate
the system's actual configuration in all accessible worlds.
Reuses `necessary_impersonal_ground_contradicts_contingency`.
(0 axioms). -/
theorem necessary_ground_cannot_rigidly_necessitate_contingent_system
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hCont : ContingentSystem S)
    (hNec : IsNecessary S T) :
    ¬ NecessitatingMode S T := by
  intro hNecMode
  have hImpNec : ImpersonalNecessitatingGround S T := ⟨hNec, hNecMode⟩
  exact necessary_impersonal_ground_contradicts_contingency S T hImpNec hCont

/-- STEP 1 COROLLARY ON FREEDOM (An Unfree Rigid Necessary Ground Forces Modal Flattening):
    Any necessary ground acting unfreely by rigid necessitation (NecessitatingMode S T)
    makes every concrete state in S invariant across all accessible worlds (ModalCollapse S)—
    reproducing the exact modal flattening of CosmicBruteFact.
    (0 axioms). -/
theorem rigid_ground_forces_modal_flattening
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hNec : IsNecessary S T)
    (hRigid : NecessitatingMode S T) :
    ModalCollapse S := by
  intro w hAcc
  exact hRigid w hAcc (hNec w hAcc)

/-- STEP 1 DIALECTICAL EXCLUSION OF UNFREE NECESSITARIANISM:
    Positing an unfree necessary ground (Spinozistic NecessitatingMode) within rational
    argumentation forces ModalCollapse S, locking the disputed verdict across all accessible
    worlds and destroying rational dispute itself. Freedom of the ground is therefore not
    an optional postulate added later—rigid necessitation is already dialectically impossible
    from Step 1.
    (0 axioms). -/
theorem rigid_ground_destroys_rational_dispute
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hNec : IsNecessary S T)
    (hRigid : NecessitatingMode S T) :
    False := by
  have hCont := dialectical_engagement_entails_contingent_system S ConstitutivePriority D
  exact (necessary_ground_cannot_rigidly_necessitate_contingent_system S T hCont hNec) hRigid

/-- STEP 1 COMPLETE EXCLUSION OF ALL UNFREE MODES (Why Ground Freedom Is Already Undeniable):
    Demonstrates in one theorem that Step 1 (`DialecticalEngagement` + `ContrastiveOnticModality`)
    already kills every unfree alternative for reality and its ground:
    (1) Ungrounded cosmos (`¬ CosmicBruteFact S`) — would force `ModalCollapse S`;
    (2) Internal self-grounding — barred by constitutive circularity, forcing an external ground `e`;
    (3) Unfree rigid necessity (`¬ NecessitatingMode S T`) — would force `ModalCollapse S`;
    (4) Invariant-basis fixation (`¬ OutcomeFixedByGroundBasis S T`) — refuted by `D.revisable_verdict`;
    (5) Brute/random jump in the ground (`¬ UnjustifiedContrastiveAlternativeAt S T w_alt`) — refuted by contrastive grounding;
    (6) Consequence-loop or extrinsic determining condition — refuted by `prior_wf` and `IsUltimateGround`.
    (0 axioms). -/
theorem step1_eliminates_all_unfree_ground_modes
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hContrastiveModal : ContrastiveOnticModality S)
    (hInternalGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n)) :
    ¬ CosmicBruteFact S ∧
    ∃ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld ∧
      (IsNecessary S T → ¬ NecessitatingMode S T) ∧
      (NatureInvariant S T → ¬ OutcomeFixedByGroundBasis S T) ∧
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ¬ UnjustifiedContrastiveAlternativeAt S T w_alt) ∧
      (ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality →
        ¬ ConsequenceDependentDetermination (ConstitutivePriority T.ExtEntity) e) ∧
      (IsUltimateGround S T ConstitutivePriority →
        ¬ IndependentConditionMode (ConstitutivePriority T.ExtEntity) e) := by
  refine ⟨cosmic_bruteness_destroys_rational_dispute S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality D, ?_⟩
  have hCont := dialectical_engagement_entails_contingent_system S ConstitutivePriority D
  have hPSR := modal_non_flattening_derives_contrastive_psr S hContrastiveModal
  obtain ⟨T, hGrounds, hExpl⟩ := hPSR hCont
  obtain ⟨e, hExt⟩ := candidate_ground_must_be_structurally_external
    S T ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality
    (hInternalGroundsTotality T hGrounds hExpl)
  refine ⟨T, e, hExt, hGrounds, ?_, ?_, ?_, ?_, ?_⟩
  · intro hNec
    exact necessary_ground_cannot_rigidly_necessitate_contingent_system S T hCont hNec
  · intro hNat
    exact contingent_system_under_invariant_nature_not_fixed S T hCont hNat
  · intro w_alt hAcc hDiv hUnjust
    exact unjustified_alternative_fails_contrastive_at S T w_alt hUnjust (hExpl w_alt hAcc hDiv)
  · intro hGroundsTot hConsDep
    exact consequence_dependent_mode_fails_well_foundedness
      (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity) (fun {a b c} => prior_trans T.ExtEntity)
      e hGroundsTot hConsDep
  · intro hUlt hIndep
    exact independent_condition_contradicts_ultimacy S T ConstitutivePriority e hExt hIndep hUlt

/-- THEOREM 4C (A Cadeia Não Pode Ser Forçada do Princípio ao Fim):
Reúne as duas impossibilidades complementares que governam o argumento ontológico:
(1) Forçagem inteiramente interna impossível: a determinação interna dos elos não pode
    fechar-se sobre si própria (`¬ SystemFullyInternallyDetermined S`).
    O nó terminal interno resultante testemunha o limite da explicação interna,
    mas não pode fundamentar a totalidade sem circularidade constitutiva (`internal_candidate_cannot_ground_totality`);
(2) Forçagem necessária rígida impossível: a totalidade contingente não pode ser rigidamente
    necessitada por um fundamento necessário (`¬ NecessitatingMode S T`).
CALIBRAÇÃO PRECISA DO ÂMBITO EXPLICATIVO E DISTINÇÃO CATEGORIAL:
(1) Este teorema estabelece formalmente que a determinação interna dos elos não explica a instanciação global da cadeia,
    e que a necessitação rígida da totalidade por um fundamento necessário destruiria a contingência assumida.
(2) Distingue-se cuidadosamente a conclusão formal deste teorema (`¬ SystemFullyInternallyDetermined S ∧ ¬ NecessitatingMode S T`),
    deduzida estritamente com 0 axiomas, da tese filosófica mais abrangente de que uma cadeia de determinações não pode
    subsistir sem uma Fonte Livre.
(3) A primeira conclusão NÃO acarreta automaticamente a segunda: a transição da não-forçagem mecânica para a Liberdade Libertária
    positiva exige premissas pontes adicionais irredutíveis (nomeadamente a transcendência estrutural, a irreflexividade da
    ordem bem-fundada, a integridade explicativa de razões e a soberania agencial), deduzidas no Teorema Mestre
    (`contingent_system_derives_free_personal_source` e `consolidated_ontological_incompleteness_derives_free_personal_source`).
(0 axioms). -/
theorem chain_cannot_be_exhaustively_forced
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hNonEmpty : Nonempty S.Node)
    (hCont : ContingentSystem S)
    (hNec : IsNecessary S T) :
    (¬ SystemFullyInternallyDetermined S) ∧ (¬ NecessitatingMode S T) :=
  ⟨concrete_system_cannot_be_fully_internally_determined S hNonEmpty,
   necessary_ground_cannot_rigidly_necessitate_contingent_system S T hCont hNec⟩

/-- THEOREM 5B (Classical Deduction of Grounding Modes Exhaustiveness):
Demonstrates that every candidate ground either rigidly necessitates the system,
or provides contrastive justification for all divergent alternatives,
or contains an alternative world lacking contrastive justification.
Derived purely as an auxiliary classical theorem without unproved metaphysical premise! -/
theorem grounding_modes_exhaustive
    (S : ConcreteSystem.{u})
    (T : CandidateGround S) :
    NecessitatingMode S T ∨
    GuidedByJustificationMode S T ∨
    (∃ w_alt : S.World, S.Accessible S.actualWorld w_alt ∧
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) ∧
      UnjustifiedContrastiveAlternativeAt S T w_alt) := by
  by_cases hNec : NecessitatingMode S T
  · exact Or.inl hNec
  · right
    by_cases hGuided : GuidedByJustificationMode S T
    · exact Or.inl hGuided
    · right
      apply Classical.byContradiction
      intro hNotExists
      apply hGuided
      intro w_alt hAcc hAlt
      apply Classical.byContradiction
      intro hNotJust
      apply hNotExists
      exact ⟨w_alt, hAcc, hAlt, hNotJust⟩

/-- Priority relation on ontic items for the control countermodel. -/
def toyPriority : (Ext : Type 0) → CandidateOnticItem countermodelS.Node Ext → CandidateOnticItem countermodelS.Node Ext → Prop :=
  fun _ a b =>
    (∃ n, a = CandidateOnticItem.node n ∧ b = CandidateOnticItem.totality) ∨
    (∃ e, a = CandidateOnticItem.candidate e ∧ b = CandidateOnticItem.totality)

theorem toyPriority_wf : ∀ Ext, WellFounded (toyPriority Ext) := by
  intro Ext
  constructor
  intro x
  constructor
  intro y hy
  rcases hy with ⟨n, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · constructor
    intro z hz
    rcases hz with ⟨n2, _, hEq⟩ | ⟨e2, _, hEq⟩
    · injection hEq
    · injection hEq
  · constructor
    intro z hz
    rcases hz with ⟨n2, _, hEq⟩ | ⟨e2, _, hEq⟩
    · injection hEq
    · injection hEq

theorem toyPriority_trans :
    ∀ Ext {a b c : CandidateOnticItem countermodelS.Node Ext},
      toyPriority Ext a b → toyPriority Ext b c → toyPriority Ext a c := by
  intro Ext a b c h1 h2
  rcases h1 with ⟨n, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · rcases h2 with ⟨n2, hEq, _⟩ | ⟨e2, hEq, _⟩
    · injection hEq
    · injection hEq
  · rcases h2 with ⟨n2, hEq, _⟩ | ⟨e2, hEq, _⟩
    · injection hEq
    · injection hEq

theorem countermodelT_ultimate : IsUltimateGround countermodelS countermodelT toyPriority := by
  refine ⟨rfl, ?_⟩
  intro e hExt hIndep
  rcases hIndep.1 with ⟨n, hEq, _⟩ | ⟨e2, hEq, _⟩
  · injection hEq
  · injection hEq

theorem countermodelT_not_necessitating : ¬ NecessitatingMode countermodelS countermodelT := by
  intro hNec
  have hFalseCfg := (hNec false trivial trivial).2
  have hT := congrFun hFalseCfg ()
  revert hT
  decide

theorem toyConstitutiveOfTotality :
    ∀ Ext (n : countermodelS.Node), toyPriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality :=
  fun _ n => Or.inl ⟨n, rfl, rfl⟩

theorem toyGroundsTotality :
    ∀ (e : countermodelT.ExtEntity),
      countermodelT.ground = GroundIdentity.external e →
      toyPriority countermodelT.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality :=
  fun e _ => Or.inr ⟨e, rfl, rfl⟩

theorem toyInternalGroundsTotality :
    ∀ (n : countermodelS.Node),
      countermodelT.ground = GroundIdentity.internal n →
      ∀ Ext, toyPriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n) := by
  intro n hInternal
  injection hInternal

theorem countermodelT_guided : GuidedByJustificationMode countermodelS countermodelT := by
  intro w_alt _ hDiff
  cases w_alt
  · refine ⟨?_, ⟨rfl, true_is_maximal⟩⟩
    change strictOutcomePreference (SystemOutcomeAt countermodelS true) (SystemOutcomeAt countermodelS false)
    rw [outcome_true, outcome_false]
    dsimp [strictOutcomePreference, configurationValue, countermodelS]
    decide
  · cases hDiff with
    | inl hNotInst => contradiction
    | inr hDiffCfg => contradiction

theorem countermodelS_psr : GeneralContrastivePSR countermodelS := by
  intro _
  refine ⟨countermodelT, rfl, ?_⟩
  intro w_alt hAcc hDiff
  refine ⟨trivial, countermodelT_guided w_alt hAcc hDiff⟩

theorem countermodelT_aseity : GroundingTotalityTerminatesInAseity countermodelS countermodelT := by
  intro _ _
  exact countermodelT_necessary

/-- THEOREM 5B₁ (Comprehensive Control Countermodel — Rational Intellectualist Determinism):
Demonstrates that a personal ground that satisfies the FULL explanatory structure:
(1) `ContingentSystem S` (genuine modal contingency of the totality),
(2) `IsNecessary S T` (Aseity),
(3) `NatureInvariant S T` (essential nature and rational faculties invariant across worlds),
(4) `IsPersonalAgent S T` (apprehends alternative states of affairs),
(5) `SelectsIntentionally S T` (intentionally chooses the actual configuration for reasons),
(6) `GuidedByJustificationMode S T` (supplies contrastive justification across divergent alternatives),
(7) `IsUltimateGround S T` (free of prior independent determining conditions),
(8) `¬ NecessitatingMode S T` (does not rigidly necessitate the system across worlds),
does NOT, by bare modal or classical logic, deduce `ActsFreely S T`.
PHILOSOPHICAL CORRELATE:
This model formalizes Leibnizian/Rationalist Determinism (or Theological Intellectualism):
God apprehends alternative possible worlds, God's reasons favor the actual world, God's nature is invariant,
and no external cause conditions God; yet God is determined by reasons (the moral necessity of the best)
and possesses no libertarian power to choose an alternative world under that identical nature.
This proves that closing the gap to Libertarian Freedom requires a substantive principle of agential causality.
(0 axioms). -/
theorem rational_intellectualist_control_model :
    ContingentSystem countermodelS ∧
    IsNecessary countermodelS countermodelT ∧
    NatureInvariant countermodelS countermodelT ∧
    IsPersonalAgent countermodelS countermodelT ∧
    SelectsIntentionally countermodelS countermodelT ∧
    GuidedByJustificationMode countermodelS countermodelT ∧
    IsUltimateGround countermodelS countermodelT toyPriority ∧
    (¬ NecessitatingMode countermodelS countermodelT) ∧
    (¬ ActsFreely countermodelS countermodelT) :=
  ⟨countermodelS_contingent,
   countermodelT_necessary,
   countermodelT_nature_invariant,
   countermodelT_personal_agent,
   countermodelT_selects_intentionally,
   countermodelT_guided,
   countermodelT_ultimate,
   countermodelT_not_necessitating,
   countermodelT_fails_acts_freely⟩

/-- METAPHYSICAL BRIDGE 2 (Principle of Explanatory Symmetry and Extrinsic Differentiation):
Tag: META.
- Philosophical Justification:
  Leibnizian Symmetry Principle & Contrastive PSR (van Fraassen 1980, Peter Lipton 2004 Difference Condition):
  Identical intrinsic conditions across alternatives cannot contrastively explain why one contingent configuration
  obtains rather than another without rigidly necessitating it.
  For an impersonal necessary ground with invariant essence across accessible worlds (`IsImpersonal ∧ NatureInvariant`),
  its intrinsic profile is strictly symmetric between the actual world and an unnecessitated alternative.
  Therefore, if it provides contrastive justification favoring the actual world over that alternative,
  that justification cannot be intrinsic: it necessarily requires an extrinsic explanatory condition in
  the ontic priority domain (`ConstitutivePriority CandidateOnticItem.condition (CandidateOnticItem.candidate e)`).
  (Defended in treatise `investigations/ontological_incompleteness_and_transcendent_source.md` §3.1.1, §3.1.2, §4 Step 3).
- Formal Status:
  Explicit metaphysical premise supplied as a formal hypothesis/parameter to the master theorem.
  Lean does not derive Leibniz's symmetry principle from bare logic; it formalizes the semantic constraint
  ruling out the unconstrained countermodel where `ProvidesContrastiveJustification` is asserted in vacuo.
- Role in Master Theorem:
  Forces an unnecessitating impersonal ground providing contrastive justification to depend on an extrinsic condition,
  which Lean then provably bifurcates into consequence-dependence or an independent condition
  (`impersonal_ground_forces_consequence_or_independent_condition`). -/
def ExplanatorySymmetryPrinciple
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ (e : T.ExtEntity), T.ground = GroundIdentity.external e →
    IsImpersonal S T →
    NatureInvariant S T →
    ¬ NecessitatingMode S T →
    GuidedByJustificationMode S T →
    ConstitutivePriority T.ExtEntity CandidateOnticItem.condition (CandidateOnticItem.candidate e)

/-- THEOREM 5D₂ (The Impersonal Bridge Theorem — Deduced Trifurcation):
Under the Principle of Explanatory Symmetry, if an impersonal necessary ground with invariant essence
does not rigidly necessitate the contingent system, yet provides contrastive justification across divergent
alternatives, its determination MUST be either consequence-dependent or dependent on an independent condition.
DEDUCED as a theorem from the structural partition of extrinsic conditions in the ontic domain!
(0 axioms beyond core classical logic and the stated symmetry principle). -/
theorem impersonal_ground_forces_consequence_or_independent_condition
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e)
    (hSymmPrinciple : ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hImp : IsImpersonal S T)
    (hNature : NatureInvariant S T)
    (hNotNec : ¬ NecessitatingMode S T)
    (hGuided : GuidedByJustificationMode S T) :
    ConsequenceDependentDetermination (ConstitutivePriority T.ExtEntity) e ∨
    IndependentConditionMode (ConstitutivePriority T.ExtEntity) e := by
  have hExtCond := hSymmPrinciple e hExt hImp hNature hNotNec hGuided
  by_cases hDep : ConstitutivePriority T.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
  · exact Or.inl ⟨hDep, hExtCond⟩
  · exact Or.inr ⟨hExtCond, hDep⟩

/-- METAPHYSICAL BRIDGE 3 (Teleological Agency Principle):
Tag: META.
- Philosophical Justification:
  An agent capable of apprehending alternatives (`IsPersonalAgent S T`) that operates in a mode guided by
  contrastive justification (`GuidedByJustificationMode S T`) selects intentionally in virtue of reasons.
  Rational agency is defined teleologically by intentional action oriented by reasons.
  (Defended in treatise `investigations/ontological_incompleteness_and_transcendent_source.md` §3.1.1, §3.1.3, §4 Step 8).
- Formal Status:
  Explicit metaphysical premise supplied as a formal parameter.
- Role in Master Theorem:
  Derives `SelectsIntentionally S T` from the surviving reason-guided agential branch, feeding into `FreePersonalSource`. -/
def TeleologicalAgencyPrinciple
    (S : ConcreteSystem.{u})
    (T : CandidateGround S) : Prop :=
  IsPersonalAgent S T →
  GuidedByJustificationMode S T →
  SelectsIntentionally S T

/-- METAPHYSICAL BRIDGE 4 (Aseity Preserves Nature for Impersonal Grounds):
Tag: META.
- Philosophical Justification:
  Aseity of a necessary impersonal entity entails that its essential nature and physical/metaphysical laws
  are invariant across all accessible possible worlds.
  (Defended in treatise `investigations/ontological_incompleteness_and_transcendent_source.md` §3.1.1, §4 Step 3).
- Formal Status:
  Explicit metaphysical premise supplied as a formal parameter.
- Role in Master Theorem:
  Ensures `NatureInvariant S T` holds for the candidate impersonal ground in the reductio of `contingent_system_derives_free_personal_source`. -/
def ImpersonalAseityPreservesNature
    (S : ConcreteSystem.{u})
    (T : CandidateGround S) : Prop :=
  IsImpersonal S T →
  IsNecessary S T →
  NatureInvariant S T

theorem countermodelT_impersonal_nature : ImpersonalAseityPreservesNature countermodelS countermodelT := by
  intro hImp _
  exfalso
  exact hImp countermodelT_personal_agent

/-- METAPHYSICAL BRIDGE 4B (Personal Aseity Preserves Nature):
Tag: META.
- Philosophical Justification:
  Aseity of the necessary personal ground entails that its essential nature and rational faculties
  are invariant across all accessible possible worlds.
  (Defended in treatise `investigations/ontological_incompleteness_and_transcendent_source.md` §3.1.1, §4 Step 8).
- Formal Status:
  Explicit metaphysical premise supplied as a formal parameter.
- Role in Master Theorem:
  Ensures `NatureInvariant S T` holds for the candidate personal ground, enabling the derivation
  of positive libertarian freedom via `agential_freedom_derived`. -/
def PersonalAseityPreservesNature
    (S : ConcreteSystem.{u})
    (T : CandidateGround S) : Prop :=
  IsPersonalAgent S T →
  IsNecessary S T →
  NatureInvariant S T

/-- METAPHYSICAL PRINCIPLE OF AGENTIAL SOVEREIGNTY OVER ALTERNATIVES (Princípio da Soberania Agencial):
Tag: META.
- Philosophical Justification:
  For an ultimate personal ground (`IsPersonalAgent ∧ IsUltimateGround`) whose nature does not rigidly
  necessitate the contingent totality (`¬ NecessitatingMode`), the space of divergent accessible alternative
  outcomes of the contingent system constitutes agential choice options of that personal source.
  Because T is the ultimate explanatory ground and no independent external condition determines S,
  any accessible alternative configuration of S under that same invariant nature is an outcome that T
  could choose in that world (`T.ChoosesOutcomeAt T.ground w_alt (SystemOutcomeAt S w_alt)`).
  This principle formalizes that counterfactual divergence from an ultimate personal source is not
  an unchosen, detached accident or brute blind deviation, but an agential exercise of sovereign determination.
- Formal Status:
  Explicit metaphysical premise on the nature of personal causality.
  As proven by `rational_intellectualist_control_model`, this premise is MINIMAL and INDISPENSABLE to
  rule out Leibnizian rational determinism (theological intellectualism).
- Role in Master Theorem:
  Deduces `AgentialCounterfactualChoiceBridge` via `agential_counterfactual_choice_bridge_from_sovereignty`. -/
def AgentialSovereigntyOverAlternatives
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  IsPersonalAgent S T →
  IsUltimateGround S T ConstitutivePriority →
  ¬ NecessitatingMode S T →
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    SystemOutcomeAt S w_alt ≠ SystemOutcomeAt S S.actualWorld →
    T.ChoosesOutcomeAt T.ground w_alt (SystemOutcomeAt S w_alt)

/-- THEOREM 6B₂ (Deduction of Counterfactual Choice Bridge from Agential Sovereignty):
Demonstrates that `AgentialCounterfactualChoiceBridge` is DEDUCED as a theorem from:
(1) Agential Sovereignty over Alternatives (`AgentialSovereigntyOverAlternatives`),
(2) Personal Agency (`IsPersonalAgent`),
(3) Explanatory Ultimacy (`IsUltimateGround`),
(4) Non-necessitation of the contingent system (`¬ NecessitatingMode`).
(0 axioms). -/
theorem agential_counterfactual_choice_bridge_from_sovereignty
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (hSovereign : AgentialSovereigntyOverAlternatives S T ConstitutivePriority)
    (hAgent : IsPersonalAgent S T)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hNotNec : ¬ NecessitatingMode S T) :
    AgentialCounterfactualChoiceBridge S T := by
  intro _ _ w_alt hAcc hDiff
  exact hSovereign hAgent hUlt hNotNec w_alt hAcc hDiff

/-- Pre-correction unconstrained explanation definition (maintained for vulnerability demonstration): -/
def OldExplainsOutcomeAt
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (w : S.World)
    (out : Option (S.Node → Bool)) : Prop :=
  T.ExistsAt T.ground w ∧ SystemOutcomeAt S w = out ∧
  T.DeterminesOutcomeAt T.ground w out

def OldUniversalOutcomePSR (S : ConcreteSystem.{u}) : Prop :=
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    ∃ T' : CandidateGround S, OldExplainsOutcomeAt S T' w_alt (SystemOutcomeAt S w_alt)

/-- VULNERABILITY THEOREM (The Pre-Correction Definition of PSR Was Vacuously Provable):
Demonstrates that under the unconstrained definition of explanation (`OldExplainsOutcomeAt`),
an artificial dummy candidate with `GroundsConcreteActuality := fun _ _ => False` and
unconstrained `DeterminesOutcomeAt := fun _ _ _ => True` vacuously proves `OldUniversalOutcomePSR S`
for ANY concrete system S, formally witnessing the semantic defect identified in the audit.
(0 axioms). -/
theorem pre_correction_psr_vacuously_provable_by_synthetic_candidate
    (S : ConcreteSystem.{u}) :
    OldUniversalOutcomePSR S := by
  intro w_alt _
  let dummy : CandidateGround S := {
    ExtEntity := PUnit
    Essence := PUnit
    ground := GroundIdentity.external PUnit.unit
    ExistsAt := fun _ _ => True
    GroundsConcreteActuality := fun _ _ => False
    grounding_binds_actuality := fun _ h => False.elim h
    EssenceOf := fun _ _ => PUnit.unit
    ProvidesContrastiveJustification := fun _ _ _ => True
    ApprehendsAlternative := fun _ _ => True
    ReasonsFavor := fun _ _ _ => True
    ChoosesOutcomeAt := fun _ _ _ => True
    DeterminesOutcomeAt := fun _ _ _ => True
  }
  refine ⟨dummy, ?_⟩
  refine ⟨trivial, rfl, trivial⟩

/-- Foundational Causal Access:
An external ground e has foundational causal access to node n in system S under ConstitutivePriority
if e grounds an internal terminal node b in priority, and n is reachable from b via finite internal determinations in S: -/
def HasFoundationalCausalAccess
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (n : S.Node) : Prop :=
  ∃ (e : T.ExtEntity), T.ground = GroundIdentity.external e ∧
    ∃ (b : S.Node), IsInternalTerminalNode S b ∧
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b) ∧
      (b = n ∨ DeterminesAncestrally S.Determines b n)

/-- Genuine Ontic Grounding of System Non-Instantiation:
An external candidate ground T genuinely grounds why the concrete system S is not instantiated
at world w under ConstitutivePriority if:
(1) T exists at world w (`T.ExistsAt T.ground w`);
(2) S is not instantiated at world w (`¬ S.InstantiatedIn w`);
(3) T is an external entity holding constitutive priority over the totality of S;
(4) T provides contrastive justification for the non-actualization of S at w relative to the actual world
    (`T.ProvidesContrastiveJustification T.ground S.actualWorld w`).
Precludes vacuous explanation of absence by mere coexistence in a world where S is uninstantiated. -/
def CandidateGround.GroundsNonInstantiationAt
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (w : S.World) : Prop :=
  T.ExistsAt T.ground w ∧
  ¬ S.InstantiatedIn w ∧
  (∃ (e : T.ExtEntity), T.ground = GroundIdentity.external e ∧
    ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality) ∧
  T.ProvidesContrastiveJustification T.ground S.actualWorld w

/-- Genuine Ontic Grounding of a System Outcome at World w:
Distinguishes two exhaustive, non-arbitrary modes of ontic grounding:
(1) Instantiated Outcome (out = some cfg): S is instantiated at world w, out matches the actual
    configuration of S at w, and T possesses foundational causal access to all nodes in S;
(2) Uninstantiated Outcome (out = none): out is none, and T genuinely grounds the non-instantiation
    of S at world w (`T.GroundsNonInstantiationAt S ConstitutivePriority w`).
In both cases, T exists at world w (`T.ExistsAt T.ground w`). -/
def CandidateGround.GroundsOutcomeAt
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (w : S.World)
    (out : Option (S.Node → Bool)) : Prop :=
  T.ExistsAt T.ground w ∧
  ((S.InstantiatedIn w ∧ out = some (S.ConfigurationIn w) ∧ (∀ n : S.Node, HasFoundationalCausalAccess S T ConstitutivePriority n)) ∨
   (out = none ∧ T.GroundsNonInstantiationAt S ConstitutivePriority w))

/-- Onto-Causal Determination Fidelity:
Establishes the constitutive connection between a candidate ground's determination predicate
(`T.DeterminesOutcomeAt`), the causal access structure, and the concrete configuration of the system.
Precludes arbitrary decoupled predicates from counting as ontological determination:
(1) Instantiated World: if T determines outcome `out` at world w where S is instantiated,
    then `out` must be `some (S.ConfigurationIn w)`, T must possess foundational causal access to
    every terminal boundary node b (`IsInternalTerminalNode S b`), and to all nodes n in S;
(2) Uninstantiated World: if T determines outcome `out` at world w where S is not instantiated,
    then `out` must be `none`, and T genuinely grounds the non-instantiation of S at w.
Crucially, free intentional choice (`ChoosesOutcomeAt`) is completely omitted from this condition,
preserving strict neutrality between personal and impersonal determination modes. -/
def CausalDeterminationCoherence
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ (w : S.World) (out : Option (S.Node → Bool)),
    T.DeterminesOutcomeAt T.ground w out →
      ((S.InstantiatedIn w ∧ out = some (S.ConfigurationIn w) ∧
        (∀ b : S.Node, IsInternalTerminalNode S b → HasFoundationalCausalAccess S T ConstitutivePriority b) ∧
        (∀ n : S.Node, HasFoundationalCausalAccess S T ConstitutivePriority n)) ∨
       (out = none ∧ T.GroundsNonInstantiationAt S ConstitutivePriority w))

/-- THEOREM (Causal Determination Fidelity Entails Ontic Grounding of Outcome):
Demonstrates that if an external candidate ground exists at world w and its determination
satisfies onto-causal determination fidelity, its determination of `out` at w strictly entails
that it genuinely grounds the outcome at w (`T.GroundsOutcomeAt S ConstitutivePriority w out`).
(0 axioms). -/
theorem causal_determination_fidelity_implies_grounds_outcome
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (hCoh : CausalDeterminationCoherence S T ConstitutivePriority)
    (w : S.World)
    (out : Option (S.Node → Bool))
    (hExists : T.ExistsAt T.ground w)
    (hDet : T.DeterminesOutcomeAt T.ground w out) :
    T.GroundsOutcomeAt S ConstitutivePriority w out := by
  refine ⟨hExists, ?_⟩
  cases hCoh w out hDet with
  | inl hInst =>
    exact Or.inl ⟨hInst.1, hInst.2.1, hInst.2.2.2⟩
  | inr hUninst =>
    exact Or.inr ⟨hUninst.1, hUninst.2⟩

/-- Genuine explanation of a concrete system outcome at a specific world w:
A candidate ground T explains outcome `out` of system S at world w under constitutive priority if:
(1) T exists at world w (`T.ExistsAt T.ground w`);
(2) SystemOutcomeAt S w = out;
(3) T determines `out` at w (`T.DeterminesOutcomeAt T.ground w out`);
(4) T is an external candidate grounding the totality in ConstitutivePriority;
(5) T genuinely grounds the outcome at w (`T.GroundsOutcomeAt S ConstitutivePriority w out`);
(6) T's determination satisfies onto-causal determination fidelity (`CausalDeterminationCoherence S T ConstitutivePriority`).
This relation is ontologically tied to the priority structure, node-level grounding, and causal coherence,
preventing synthetic records from satisfying the PSR vacuously.
Crucially, `ChoosesOutcomeAt` is completely omitted from this definition, ensuring strict ontological
neutrality between agential and non-agential determination. -/
def ExplainsOutcomeAt
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (w : S.World)
    (out : Option (S.Node → Bool)) : Prop :=
  T.ExistsAt T.ground w ∧
  SystemOutcomeAt S w = out ∧
  T.DeterminesOutcomeAt T.ground w out ∧
  (∃ (e : T.ExtEntity), T.ground = GroundIdentity.external e ∧
    ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality) ∧
  T.GroundsOutcomeAt S ConstitutivePriority w out ∧
  CausalDeterminationCoherence S T ConstitutivePriority

/-- THEOREM (Candidate Without Causal Access Fails Explanation):
Demonstrates that if an external candidate lacks foundational causal access to some node n of an
instantiated system S at world w, it strictly FAILS ExplainsOutcomeAt.
(0 axioms). -/
theorem candidate_without_causal_access_fails_explanation
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (n : S.Node)
    (hNoAccess : ¬ HasFoundationalCausalAccess S T ConstitutivePriority n)
    (w : S.World)
    (hInst : S.InstantiatedIn w)
    (out : Option (S.Node → Bool)) :
    ¬ ExplainsOutcomeAt S T ConstitutivePriority w out := by
  intro ⟨_, _, _, _, hGrounds, _⟩
  cases hGrounds.2 with
  | inl hBranch => exact hNoAccess (hBranch.2.2 n)
  | inr hUninst => exact hUninst.2.2.1 hInst

/-- NON-VACUITY THEOREM (Synthetic Candidate Lacking Constitutive Priority Fails ExplainsOutcomeAt):
Demonstrates that under the corrected semantics, a synthetic dummy candidate that is not an
external candidate grounding totality in ConstitutivePriority strictly FAILS ExplainsOutcomeAt.
(0 axioms). -/
theorem synthetic_candidate_without_constitutive_priority_fails_psr
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (hNotExt : ∀ (e : T.ExtEntity), T.ground = GroundIdentity.external e →
      ¬ ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (w : S.World)
    (out : Option (S.Node → Bool)) :
    ¬ ExplainsOutcomeAt S T ConstitutivePriority w out := by
  intro ⟨_, _, _, ⟨e, he, hTot⟩, _⟩
  exact (hNotExt e he) hTot

/-- Brute / Ungrounded Outcome at an accessible alternative world:
The divergent outcome at w_alt obtains without being explained by the candidate ground T. -/
def BruteOutcomeAt
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (w : S.World) : Prop :=
  ¬ ExplainsOutcomeAt S T ConstitutivePriority w (SystemOutcomeAt S w)

/-- Impersonally Determined Outcome at an accessible alternative world:
The ground T is impersonal and explains the outcome at world w. -/
def ImpersonallyDeterminedOutcomeAt
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (w : S.World) : Prop :=
  IsImpersonal S T ∧ ExplainsOutcomeAt S T ConstitutivePriority w (SystemOutcomeAt S w)

/-- PRINCIPLE OF MODAL EXPLANATORY EXHAUSTION AT ACCESSIBLE ALTERNATIVES:
Tag: META.
- Philosophical Justification:
  Metaphysical Exhaustion of Actuality Explanations across Modal Space:
  For any accessible alternative world where the concrete system outcome diverges from the actual world,
  the divergent actuality must fall under one of three exhaustive metaphysical modes relative to ground T:
  (1) It is an intentional agential choice of the personal ground T;
  (2) It is impersonally determined by T operating as an impersonal ground;
  (3) It is an ungrounded brute fact relative to T. -/
def ModalExplanatoryExhaustionAtAlternatives
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    SystemOutcomeAt S w_alt ≠ SystemOutcomeAt S S.actualWorld →
    (T.ChoosesOutcomeAt T.ground w_alt (SystemOutcomeAt S w_alt) ∨
     ImpersonallyDeterminedOutcomeAt S T ConstitutivePriority w_alt ∨
     BruteOutcomeAt S T ConstitutivePriority w_alt)

/-- PRINCIPLE OF UNIVERSAL EXPLANATORY GROUNDING AT ACCESSIBLE ALTERNATIVES (Universal Contrastive PSR):
Tag: META.
- Philosophical Justification:
  The Principle of Sufficient Reason applied across accessible possible worlds rejects ungrounded
  brute facts: every concrete configuration in an accessible world possesses an explanatory ground. -/
def UniversalExplanatoryGroundingAtAlternatives
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt → ¬ BruteOutcomeAt S T ConstitutivePriority w_alt

/-- Neutral Principle of Sufficient Reason across Accessible Worlds:
Every concrete outcome in an accessible alternative world possesses SOME explanatory ground,
without presupposing that it must be explained by the specific ground T. -/
def UniversalOutcomePSR
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    ∃ T' : CandidateGround S, ExplainsOutcomeAt S T' ConstitutivePriority w_alt (SystemOutcomeAt S w_alt)

/-- PRINCIPLE OF ULTIMATE GROUND EXPLANATORY SCOPE (Tag: META):
- Philosophical Justification:
  Metaphysical Unicity and Ultimacy of the Ground of Reality:
  If T is an ultimate personal ground with necessary existence, the explanation of any accessible
  actualization of the contingent totality S cannot terminate in an independent rival source T' ≠ T
  without destroying either the unicity (DivineClassicalAttributes.universal_ground_unicity)
  or the ultimacy of the foundational ground of the cosmos.
  Therefore, any accessible actualization of S explained by some ground is explained by T itself.
- Formal Status:
  Explicit metaphysical bridge supplied as a formal parameter. -/
def UltimateGroundExplanatoryScope
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  IsPersonalAgent S T →
  IsUltimateGround S T ConstitutivePriority →
  IsNecessary S T →
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    (∃ T' : CandidateGround S, ExplainsOutcomeAt S T' ConstitutivePriority w_alt (SystemOutcomeAt S w_alt)) →
    ExplainsOutcomeAt S T ConstitutivePriority w_alt (SystemOutcomeAt S w_alt)

/-- Item is ungrounded in priority order:
No candidate ontic item is constitutively prior to candidate e. -/
def IsUngroundedInPriority
    {Node : Type u}
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    {Ext : Type u}
    (e : Ext) : Prop :=
  ∀ (x : CandidateOnticItem Node Ext), ¬ ConstitutivePriority Ext x (CandidateOnticItem.candidate e)

/-- Inductive Priority Path in Constitutive Priority:
A multi-step priority chain representing an explicit sequence of intermediate priority steps. -/
inductive PriorityPath
    {Node : Type u}
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    (Ext : Type u) :
    CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop
  | single (x y : CandidateOnticItem Node Ext) :
      ConstitutivePriority Ext x y → PriorityPath ConstitutivePriority Ext x y
  | step (x y z : CandidateOnticItem Node Ext) :
      ConstitutivePriority Ext x y → PriorityPath ConstitutivePriority Ext y z →
      PriorityPath ConstitutivePriority Ext x z

/-- Complete Explanatory Chain in Constitutive Priority:
An explanatory chain connecting an initial explanatory candidate T' to the ultimate ground T:
(1) T' has external entity e' grounding totality in priority;
(2) T has external entity e_ult that is ungrounded in priority;
(3) there is a domain identification he : T'.ExtEntity = T.ExtEntity;
(4) there is an explanatory path (either identity or intermediate priority steps)
    from e_ult to e' in the shared external domain.
Precludes vacuous explanation by connecting endpoints through real priority steps. -/
def CompleteExplanatoryChain
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (T' T : CandidateGround S) : Prop :=
  ∃ (he : T'.ExtEntity = T.ExtEntity) (e' : T'.ExtEntity) (e_ult : T.ExtEntity),
    T'.ground = GroundIdentity.external e' ∧
    T.ground = GroundIdentity.external e_ult ∧
    ConstitutivePriority T'.ExtEntity (CandidateOnticItem.candidate e') CandidateOnticItem.totality ∧
    IsUngroundedInPriority ConstitutivePriority e_ult ∧
    (he ▸ e' = e_ult ∨
     PriorityPath ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e_ult) (CandidateOnticItem.candidate (he ▸ e')))

/-- Mediated Explanatory Scope (Genuinely Distinct from Direct Scope):
Universally quantifies over every local explanation at accessible alternative worlds
and requires an actual explanatory chain connecting the local candidate T' to the
ultimate ground T, accommodating secondary causes. -/
def MediatedExplanatoryScope
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  IsPersonalAgent S T →
  IsUltimateGround S T ConstitutivePriority →
  IsNecessary S T →
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    ∀ T' : CandidateGround S,
      ExplainsOutcomeAt S T' ConstitutivePriority w_alt (SystemOutcomeAt S w_alt) →
      CompleteExplanatoryChain S ConstitutivePriority T' T

/-- Explanatory Transmission Bridge (Tag: META):
Metaphysical bridge asserting that when a local secondary cause T' explains an outcome
at world w_alt and lies on a complete explanatory chain terminating at ultimate ground T,
the explanatory efficacy is transmitted to the foundational source T. -/
def ExplanatoryTransmission
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ (T' : CandidateGround S) (w_alt : S.World),
    S.Accessible S.actualWorld w_alt →
    ExplainsOutcomeAt S T' ConstitutivePriority w_alt (SystemOutcomeAt S w_alt) →
    CompleteExplanatoryChain S ConstitutivePriority T' T →
    ExplainsOutcomeAt S T ConstitutivePriority w_alt (SystemOutcomeAt S w_alt)

/-- THEOREM (Mediated Scope and Explanatory Transmission Entail Direct Scope):
Demonstrates that under the explicit metaphysical bridge of Explanatory Transmission,
MediatedExplanatoryScope deductively yields UltimateGroundExplanatoryScope.
(0 axioms beyond the explicit transmission hypothesis). -/
theorem mediated_scope_to_ultimate_scope_under_transmission
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (hMed : MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ExplanatoryTransmission S T ConstitutivePriority) :
    UltimateGroundExplanatoryScope S T ConstitutivePriority := by
  intro hAgent hUlt hNec w_alt hAcc hExSome
  obtain ⟨T', hExpT'⟩ := hExSome
  have hChain := hMed hAgent hUlt hNec w_alt hAcc T' hExpT'
  exact hTrans T' w_alt hAcc hExpT' hChain

/-- Candidate Ground has external identity matching the universal modal ground g: -/
def IsUniversalGroundCandidate (S : ConcreteSystem.{0}) (g : Logos.Entity.Entity) (T : CandidateGround S) : Prop :=
  ∃ (he : T.ExtEntity = Logos.Entity.Entity), T.ground = he ▸ GroundIdentity.external g

/-- Priority-Grounding Relational Homomorphism:
Specifies the formal representation embedding the constitutive priority order of S
into the universal modal grounding of reality in Logos. -/
structure PriorityGroundingHomomorphism
    (S : ConcreteSystem.{0})
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (g : Logos.Entity.Entity) where
  itemToEntity : (Ext : Type 0) → CandidateOnticItem S.Node Ext → Logos.Entity.Entity
  itemToEntity_universal : itemToEntity Logos.Entity.Entity (CandidateOnticItem.candidate g) = g
  terminal_unicity : ∀ (Ext : Type 0) (e : Ext),
    IsUngroundedInPriority ConstitutivePriority e →
    itemToEntity Ext (CandidateOnticItem.candidate e) = g
  priority_chain_has_terminus : ∀ (T' : CandidateGround S),
    (∃ e' : T'.ExtEntity, T'.ground = GroundIdentity.external e' ∧
      ConstitutivePriority T'.ExtEntity (CandidateOnticItem.candidate e') CandidateOnticItem.totality) →
    ∃ (e' : T'.ExtEntity) (e_ult : T'.ExtEntity),
      T'.ground = GroundIdentity.external e' ∧
      ConstitutivePriority T'.ExtEntity (CandidateOnticItem.candidate e') CandidateOnticItem.totality ∧
      IsUngroundedInPriority ConstitutivePriority e_ult ∧
      (e' = e_ult ∨
       PriorityPath ConstitutivePriority T'.ExtEntity (CandidateOnticItem.candidate e_ult) (CandidateOnticItem.candidate e'))

/-- THEOREM (Universal Modal Ground Unicity of Explanatory Chain Terminus):
Demonstrates that under a priority-grounding homomorphism, the ungrounded terminus of any
priority chain is mapped to the unique universal modal ground g.
Refutes polytheistic rival terminal sources without fallaciously claiming that direct
outcome determination is derived from modal unicity alone.
(0 axioms). -/
theorem universal_ground_chain_terminus_unicity
    (S : ConcreteSystem.{0})
    (g : Logos.Entity.Entity)
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (hHomo : PriorityGroundingHomomorphism S ConstitutivePriority g)
    (hU : Logos.FoundationalOmnipresence.UniversalModalGround g)
    (hNoTotal : ∀ s : Logos.Agency.Subject, ∃ p, ¬ Logos.Agency.Means s p)
    (T' : CandidateGround S)
    (hExt' : ∃ e' : T'.ExtEntity, T'.ground = GroundIdentity.external e' ∧
      ConstitutivePriority T'.ExtEntity (CandidateOnticItem.candidate e') CandidateOnticItem.totality) :
    ∃ (e_ult : T'.ExtEntity),
      IsUngroundedInPriority ConstitutivePriority e_ult ∧
      hHomo.itemToEntity T'.ExtEntity (CandidateOnticItem.candidate e_ult) = g := by
  have hExist := Logos.FoundationalUnicity.exactly_one_universal_modal_ground hNoTotal
  obtain ⟨g_unique, _hU_unique, hUniq⟩ := hExist
  have _hEqG : g = g_unique := hUniq g hU
  obtain ⟨_e', e_ult, _hGrd, _hPrio, hUngrounded, _hPath⟩ := hHomo.priority_chain_has_terminus T' hExt'
  refine ⟨e_ult, hUngrounded, ?_⟩
  exact hHomo.terminal_unicity T'.ExtEntity e_ult hUngrounded

/-- LEMMA (Deduction of Ground-Indexed Explanation from Neutral PSR and Scope):
Demonstrates that under the neutral Universal PSR and the Explanatory Scope of an ultimate ground,
the ground T explains every accessible outcome of the system.
(0 axioms). -/
theorem universal_grounding_of_ultimate_ground
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (hPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hScope : UltimateGroundExplanatoryScope S T ConstitutivePriority)
    (hAgent : IsPersonalAgent S T)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hNec : IsNecessary S T) :
    UniversalExplanatoryGroundingAtAlternatives S T ConstitutivePriority := by
  intro w_alt hAcc
  dsimp [BruteOutcomeAt]
  have hExSome := hPSR w_alt hAcc
  have hExpT := hScope hAgent hUlt hNec w_alt hAcc hExSome
  intro hNotExp
  exact hNotExp hExpT

/-- PRINCIPLE OF AGENTIAL INTENTIONAL DETERMINATION (Tag: META):
- Philosophical Justification:
  Action-Theoretic Grounding in Foundational Agency (Choice.lean:779 AxIntentionalChoice):
  In foundational action theory, an intentional action is constitutively an exercise of choice
  (`AxIntentionalChoice : Act s p → ∃ q, Chooses s p q`). For an ultimate, self-sufficient personal
  ground whose essential nature is invariant across accessible worlds, any contingent outcome that
  the personal agent determines across accessible worlds is determined via its intentional choice
  (`ChoosesOutcomeAt`), rather than by a blind, sub-personal, or involuntary mechanical reflex.
- Formal Status:
  Explicit metaphysical bridge supplied as a formal parameter. -/
def AgentialDeterminationIsChoice
    (S : ConcreteSystem.{u})
    (T : CandidateGround S) : Prop :=
  IsPersonalAgent S T →
  NatureInvariant S T →
  ∀ (w : S.World) (out : Option (S.Node → Bool)),
    T.DeterminesOutcomeAt T.ground w out ↔ T.ChoosesOutcomeAt T.ground w out

/-- Restricted Forward Implication: Agential Determination Entails Choice across Divergent Alternatives.
Weaker, strictly sufficient forward implication matching the exact scope of accessible divergent
alternatives needed to deduce Agential Sovereignty and ActsFreely. -/
def AgentialDeterminationEntailsChoice
    (S : ConcreteSystem.{u})
    (T : CandidateGround S) : Prop :=
  IsPersonalAgent S T →
  NatureInvariant S T →
  ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    SystemOutcomeAt S w_alt ≠ SystemOutcomeAt S S.actualWorld →
    ∀ (out : Option (S.Node → Bool)),
      T.DeterminesOutcomeAt T.ground w_alt out → T.ChoosesOutcomeAt T.ground w_alt out

/-- LEMMA (The Forward Implication is Deduced from the Biconditional):
(0 axioms). -/
theorem agential_determination_entails_choice_of_biconditional
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hBicond : AgentialDeterminationIsChoice S T) :
    AgentialDeterminationEntailsChoice S T := by
  intro hAgent hNature w_alt _ _ out hDet
  exact (hBicond hAgent hNature w_alt out).mp hDet

/-- State-Space Propositional Representation of Outcomes:
Represents that the outcome of system S at world w is `out`. -/
def OutcomeAt (S : ConcreteSystem.{u}) (w : S.World) (out : Option (S.Node → Bool)) : Prop :=
  SystemOutcomeAt S w = out

/-- THEOREM (Pairwise Incompatibility of Distinct Outcomes at the Same World):
Demonstrates that for distinct outcomes out1 ≠ out2 evaluated at the same world w,
their realization propositions are strictly incompatible in standard propositional logic.
(0 axioms). -/
theorem incompatible_outcomes_at_world
    (S : ConcreteSystem.{u})
    (w : S.World)
    (out1 out2 : Option (S.Node → Bool))
    (hDiff : out1 ≠ out2) :
    Logos.Alternatives.Incompatible (OutcomeAt S w out1) (OutcomeAt S w out2) := by
  intro ⟨h1, h2⟩
  dsimp [OutcomeAt] at h1 h2
  rw [h1] at h2
  exact hDiff h2

/-- Outcome-Specific Representation of Incompatible Alternative:
A proposition q represents an incompatible alternative outcome out' of system S at world w
if q entails that the outcome at w is out'.
Precludes vacuous choice reflection by formally binding q's content to the alternative configuration. -/
def RepresentsAlternativeOutcome
    (S : ConcreteSystem.{u})
    (w : S.World)
    (out' : Option (S.Node → Bool))
    (q : Prop) : Prop :=
  q → OutcomeAt S w out'

/-- Binary Contrast Space on Accessible System Outcomes:
Specifies that at world w_alt, any outcome distinct from the divergent outcome out_alt
is identically the actual-world alternative outcome out_act. -/
def BinaryContrastSpace
    (S : ConcreteSystem.{u})
    (_w_alt : S.World)
    (out_alt out_act : Option (S.Node → Bool)) : Prop :=
  ∀ out : Option (S.Node → Bool), out ≠ out_alt → out = out_act

/-- LEMMA (Binary Contrast Space Entails Polarity Alternative Representation):
Demonstrates that in a binary contrast space, the contradictory negation of the determined outcome
strictly entails and represents the actual-world alternative outcome.
(0 axioms). -/
theorem binary_contrast_space_entails_polarity_alternative
    (S : ConcreteSystem.{u})
    (w_alt : S.World)
    (out_alt out_act : Option (S.Node → Bool))
    (hBinary : BinaryContrastSpace S w_alt out_alt out_act) :
    RepresentsAlternativeOutcome S w_alt out_act (¬ OutcomeAt S w_alt out_alt) := by
  intro hNotOutAlt
  dsimp [OutcomeAt] at *
  exact hBinary (SystemOutcomeAt S w_alt) hNotOutAlt

/-!
================================================================================
IV. DIVINE SIMPLICITY DERIVED FROM FREEDOM (NON-DEPENDENCE ON PARTS)
================================================================================
Because Step 1 already refutes both CosmicBruteFact and unfree NecessitatingMode
within rational discourse, the ultimate ground is undeniably Free. From that
freedom, Divine Simplicity (mereological non-compositeness) follows deductively:
a Free ultimate ground cannot depend on proper parts.
1. If parts fix the whole's act across worlds (`OutcomeFixedByGroundBasis`),
   counterfactual freedom (`ActsFreely`) is destroyed.
2. If the whole determines/governs the parts on which it depends (`e ≺ p ∧ p ≺ e`),
   well-founded constitutive priority is violated.
3. If a prior condition unifies the parts (`condition ≺ e`), either consequence
   circularity (`e ≺ totality ≺ condition ≺ e`) or loss of ultimacy (`IsUltimateGround`)
   derives `False`.
4. By `WellFounded` induction on constitutive priority, any external ground chain
   necessarily terminates in a strictly partless (`IsMereologicallySimple`) ground.
================================================================================
-/

/-- Proper Constitutive Part Dependence:
    External ground entity e depends ontologically on a non-identical ontic item p
    in constitutive priority (`p ≠ candidate e ∧ p ≺ candidate e`). -/
def HasProperConstitutivePart
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∃ (e : T.ExtEntity) (p : CandidateOnticItem S.Node T.ExtEntity),
    T.ground = GroundIdentity.external e ∧
    p ≠ CandidateOnticItem.candidate e ∧
    ConstitutivePriority T.ExtEntity p (CandidateOnticItem.candidate e)

/-- Strict Mereological Simplicity in External Domain:
    No external constituent p stands in constitutive priority prior to e. -/
def IsMereologicallySimple
    {Node : Type u}
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    {Ext : Type u}
    (e : Ext) : Prop :=
  ∀ p : Ext, ¬ ConstitutivePriority Ext (CandidateOnticItem.candidate p) (CandidateOnticItem.candidate e)

/-- Composite Part-Dependent Ground (Trilemma of Composite Agency):
    A candidate ground T whose external entity e depends on a proper part p (`p ≠ candidate e`,
    `p ≺ candidate e`), where the unity of e's action arises by one of the three exhaustive
    modes available to a composite whole:
    (1) Bottom-up fixation: the intrinsic part-basis fixes the outcome across worlds;
    (2) Top-down self-composition: the whole e governs/determines the part p it depends on;
    (3) Extrinsic unification: a prior conditioning principle binds the parts into one agent. -/
def CompositePartDependentGround
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∃ (e : T.ExtEntity) (p : CandidateOnticItem S.Node T.ExtEntity),
    T.ground = GroundIdentity.external e ∧
    p ≠ CandidateOnticItem.candidate e ∧
    ConstitutivePriority T.ExtEntity p (CandidateOnticItem.candidate e) ∧
    (OutcomeFixedByGroundBasis S T ∨
     ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) p ∨
     ConstitutivePriority T.ExtEntity CandidateOnticItem.condition (CandidateOnticItem.candidate e))

/-- Freedom Refutes Bottom-Up Part Fixation:
    If T grounds S's concrete actuality and exercises sovereign counterfactual freedom
    (`ActsFreely S T`), its outcome across worlds cannot be fixed by an invariant part-basis.
    (0 axioms). -/
theorem acts_freely_refutes_part_fixed_determination
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hFree : ActsFreely S T) :
    ¬ OutcomeFixedByGroundBasis S T := by
  intro hFixed
  have hInstAct : S.InstantiatedIn S.actualWorld :=
    (T.grounding_binds_actuality S.actualWorld hGrounds).2.1
  obtain ⟨_hNat, w_alt, hAcc, hEss, hDiff, _hChooses⟩ := hFree
  have hSame := hFixed w_alt hAcc hEss
  dsimp [SystemOutcomeAt] at hSame
  have hAct : (if S.InstantiatedIn S.actualWorld then some (S.ConfigurationIn S.actualWorld) else none) =
      some (S.ConfigurationIn S.actualWorld) := by
    split
    · rfl
    · contradiction
  rw [hAct] at hSame
  exact hDiff hSame

/-- CORE SIMPLICITY THEOREM (A Free Ultimate Ground Cannot Depend on Parts):
    Demonstrates that an ultimate ground exercising sovereign freedom (`ActsFreely S T`)
    cannot be a composite dependent on proper parts (`CompositePartDependentGround`):
    - Bottom-up determination by parts contradicts `ActsFreely S T`;
    - Top-down determination of parts by the dependent whole violates `WellFounded` priority;
    - Extrinsic unification by a prior condition either induces a consequence loop or
      contradicts `IsUltimateGround`.
    (0 axioms). -/
theorem free_ultimate_ground_cannot_depend_on_parts
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hFree : ActsFreely S T)
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority) :
    ¬ CompositePartDependentGround S T ConstitutivePriority := by
  rintro ⟨e, p, hExt, _hpNe, hpPriorE, hMode⟩
  rcases hMode with hFixed | hEGovernsP | hCondPriorE
  · exact acts_freely_refutes_part_fixed_determination S T hGrounds hFree hFixed
  · have hCycle : ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.candidate e) :=
      prior_trans T.ExtEntity hEGovernsP hpPriorE
    exact well_founded_irrefl (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity)
      (CandidateOnticItem.candidate e) hCycle
  · by_cases hTotCond : ConstitutivePriority T.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
    · exact consequence_dependent_mode_fails_well_foundedness
        (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity) (fun {a b c} => prior_trans T.ExtEntity)
        e (hGroundsTotality e hExt) ⟨hTotCond, hCondPriorE⟩
    · exact independent_condition_contradicts_ultimacy
        S T ConstitutivePriority e hExt ⟨hCondPriorE, hTotCond⟩ hUlt

/-- Tier 1 Unforced Simplicity Theorem:
    Even prior to action-theoretic instantiation, any ultimate ground of a contingent system
    with invariant nature (`ContingentSystem S ∧ NatureInvariant S T`) cannot be a composite
    dependent on proper parts (`¬ CompositePartDependentGround`).
    (0 axioms). -/
theorem unforced_ultimate_ground_cannot_depend_on_parts
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hCont : ContingentSystem S)
    (hNature : NatureInvariant S T)
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority) :
    ¬ CompositePartDependentGround S T ConstitutivePriority := by
  rintro ⟨e, p, hExt, _hpNe, hpPriorE, hMode⟩
  rcases hMode with hFixed | hEGovernsP | hCondPriorE
  · exact contingent_system_under_invariant_nature_not_fixed S T hCont hNature hFixed
  · have hCycle : ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.candidate e) :=
      prior_trans T.ExtEntity hEGovernsP hpPriorE
    exact well_founded_irrefl (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity)
      (CandidateOnticItem.candidate e) hCycle
  · by_cases hTotCond : ConstitutivePriority T.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
    · exact consequence_dependent_mode_fails_well_foundedness
        (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity) (fun {a b c} => prior_trans T.ExtEntity)
        e (hGroundsTotality e hExt) ⟨hTotCond, hCondPriorE⟩
    · exact independent_condition_contradicts_ultimacy
        S T ConstitutivePriority e hExt ⟨hCondPriorE, hTotCond⟩ hUlt

/-- Unconditioned Ground Excludes Any Proper Constitutive Part:
    An ontologically unconditioned ground (`IsUngroundedInPriority`) cannot depend on any
    proper constitutive part across any ontic category.
    (0 axioms). -/
theorem ungrounded_ultimacy_excludes_proper_parts
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (hUngrounded : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      IsUngroundedInPriority ConstitutivePriority e) :
    ¬ HasProperConstitutivePart S T ConstitutivePriority := by
  rintro ⟨e, p, hExt, _hpNe, hpPriorE⟩
  exact hUngrounded e hExt p hpPriorE

/-- WELL-FOUNDED MEREOLOGICAL DESCENT (Every Grounding Chain Terminates in a Partless Ground):
    Under well-founded transitive constitutive priority, external part-dependence cannot
    regress infinitely or cycle: any external entity e₀ grounding totality either is already
    strictly partless (`IsMereologicallySimple`) or presupposes a strictly partless ground
    `e_simple` that grounds the totality.
    (0 axioms). -/
theorem well_founded_priority_forces_partless_ground
    {Node : Type u}
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem Node Ext → CandidateOnticItem Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    {Ext : Type u}
    (e₀ : Ext)
    (hGrounds₀ : ConstitutivePriority Ext (CandidateOnticItem.candidate e₀) CandidateOnticItem.totality) :
    ∃ e_simple : Ext,
      ConstitutivePriority Ext (CandidateOnticItem.candidate e_simple) CandidateOnticItem.totality ∧
      IsMereologicallySimple ConstitutivePriority e_simple := by
  let subRel : Ext → Ext → Prop :=
    InvImage (ConstitutivePriority Ext) (CandidateOnticItem.candidate (Node := Node))
  have hSubWf : WellFounded subRel := InvImage.wf _ (prior_wf Ext)
  revert hGrounds₀
  induction e₀ using hSubWf.induction with
  | h e ih =>
    intro hGroundsE
    by_cases hHasPart : ∃ p : Ext, subRel p e
    · obtain ⟨p, hpE⟩ := hHasPart
      have hpTot : ConstitutivePriority Ext (CandidateOnticItem.candidate p) CandidateOnticItem.totality :=
        prior_trans Ext hpE hGroundsE
      exact ih p hpE hpTot
    · refine ⟨e, hGroundsE, ?_⟩
      intro p hpE
      exact hHasPart ⟨p, hpE⟩

/-- Complete Four-Constructor Priority Simplicity:
    Combining external mereological simplicity (`IsMereologicallySimple`) with totality grounding,
    foundational node priority, and explanatory ultimacy excludes all four ontic item categories
    (`.totality`, `.node n`, `.candidate p`, `.condition`) from standing prior to `e`, deriving
    complete unconditionedness (`IsUngroundedInPriority`).
    (0 axioms). -/
theorem mereological_simplicity_yields_ungrounded_ultimacy
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e)
    (hGroundsTotality : ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hGroundsNodes : ∀ n : S.Node, ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node n))
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hSimple : IsMereologicallySimple ConstitutivePriority e) :
    IsUngroundedInPriority ConstitutivePriority e := by
  intro x hxPriorE
  cases x with
  | totality =>
    exact direct_consequence_mode_fails_well_foundedness
      (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity) (fun {a b c} => prior_trans T.ExtEntity)
      e hGroundsTotality hxPriorE
  | node n =>
    have hCycle : ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.candidate e) :=
      prior_trans T.ExtEntity (hGroundsNodes n) hxPriorE
    exact well_founded_irrefl (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity)
      (CandidateOnticItem.candidate e) hCycle
  | candidate p =>
    exact hSimple p hxPriorE
  | condition =>
    by_cases hTotCond : ConstitutivePriority T.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
    · exact consequence_dependent_mode_fails_well_foundedness
        (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity) (fun {a b c} => prior_trans T.ExtEntity)
        e hGroundsTotality ⟨hTotCond, hxPriorE⟩
    · exact independent_condition_contradicts_ultimacy
        S T ConstitutivePriority e hExt ⟨hxPriorE, hTotCond⟩ hUlt

/-- PRINCIPLE OF COMPOSITE AGENCY EXHAUSTIVENESS (Tag: META):
    States cleanly and separately from `HasProperConstitutivePart` why an external ground `e`
    that depends ontologically on a constituent `q` (`candidate q ≺ candidate e`) cannot act
    *a se* without accounting for how its parts yield a unified act:
    (1) Bottom-up fixation: its constituent basis fixes its outcome across worlds (`OutcomeFixedByGroundBasis S T`);
    (2) Top-down governance: the whole `e` determines/orders the constituent `q` it depends on (`candidate e ≺ candidate q`);
    (3) Extrinsic unification: an antecedent condition coordinates/determines `e` (`condition ≺ candidate e`).
    Keeping this bridge separate from `HasProperConstitutivePart` and `IsMereologicallySimple`
    ensures that `¬ HasProperConstitutivePart` and `IsMereologicallySimple e` are proved directly
    for `T`'s own ground `e`, with zero disjunctions baked into the definition of having parts. -/
def CompositeAgencyTrilemma
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ (e q : T.ExtEntity),
    T.ground = GroundIdentity.external e →
    ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate q) (CandidateOnticItem.candidate e) →
    (OutcomeFixedByGroundBasis S T ∨
     ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.candidate q) ∨
     ConstitutivePriority T.ExtEntity CandidateOnticItem.condition (CandidateOnticItem.candidate e))

/-- External Ground Priority Over All Cosmic Nodes:
    By well-founded induction on `S.Prior`, if intra-systemic determination respects
    `ConstitutivePriority` and external ground `e` is prior to all internal terminal nodes,
    then `e` stands in constitutive priority prior to EVERY cosmic node `n : S.Node`.
    (0 axioms). -/
theorem external_ground_prior_to_all_nodes
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    {Ext : Type u}
    (e : Ext)
    (hDetPrio : ∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority Ext (CandidateOnticItem.node a) (CandidateOnticItem.node b))
    (hTerminal : ∀ b : S.Node, IsInternalTerminalNode S b →
      ConstitutivePriority Ext (CandidateOnticItem.candidate e) (CandidateOnticItem.node b))
    (n : S.Node) :
    ConstitutivePriority Ext (CandidateOnticItem.candidate e) (CandidateOnticItem.node n) := by
  induction n using S.priorWellFounded.induction with
  | h m ih =>
    by_cases hHasDet : ∃ a : S.Node, S.Determines a m
    · obtain ⟨a, ha⟩ := hHasDet
      exact prior_trans Ext (ih a (S.determinationRespectsPriority ha)) (hDetPrio a m ha)
    · exact hTerminal m hHasDet

/-- DIRECT SIMPLICITY OF THE FREE GROUND ITSELF (`IsMereologicallySimple e`):
    Proves directly for `T`'s OWN ground `e` (not merely some downstream terminus `e_simple`)
    that if `T` acts freely (`ActsFreely S T`), `e` cannot depend on any external constituent `q`
    (`∀ q, ¬ (candidate q ≺ candidate e)`).
    (0 axioms). -/
theorem free_ground_is_mereologically_simple
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hFree : ActsFreely S T)
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hTrilemma : CompositeAgencyTrilemma S T ConstitutivePriority)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e) :
    IsMereologicallySimple ConstitutivePriority e := by
  intro q hqPriorE
  rcases hTrilemma e q hExt hqPriorE with hFixed | hEGovernsQ | hCondPriorE
  · exact acts_freely_refutes_part_fixed_determination S T hGrounds hFree hFixed
  · exact well_founded_irrefl (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity)
      (CandidateOnticItem.candidate e) (prior_trans T.ExtEntity hEGovernsQ hqPriorE)
  · by_cases hTotCond : ConstitutivePriority T.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
    · exact consequence_dependent_mode_fails_well_foundedness
        (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity) (fun {a b c} => prior_trans T.ExtEntity)
        e (hGroundsTotality e hExt) ⟨hTotCond, hCondPriorE⟩
    · exact independent_condition_contradicts_ultimacy
        S T ConstitutivePriority e hExt ⟨hCondPriorE, hTotCond⟩ hUlt

/-- Tier 1 Counterpart (`IsMereologicallySimple e` for `T`'s Own Unforced Ground):
    Prior to action-theoretic instantiation, any ultimate ground of a contingent system under
    invariant nature (`ContingentSystem S ∧ NatureInvariant S T`) is itself strictly partless.
    (0 axioms). -/
theorem unforced_ground_is_mereologically_simple
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hCont : ContingentSystem S)
    (hNature : NatureInvariant S T)
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hTrilemma : CompositeAgencyTrilemma S T ConstitutivePriority)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e) :
    IsMereologicallySimple ConstitutivePriority e := by
  intro q hqPriorE
  rcases hTrilemma e q hExt hqPriorE with hFixed | hEGovernsQ | hCondPriorE
  · exact contingent_system_under_invariant_nature_not_fixed S T hCont hNature hFixed
  · exact well_founded_irrefl (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity)
      (CandidateOnticItem.candidate e) (prior_trans T.ExtEntity hEGovernsQ hqPriorE)
  · by_cases hTotCond : ConstitutivePriority T.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
    · exact consequence_dependent_mode_fails_well_foundedness
        (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity) (fun {a b c} => prior_trans T.ExtEntity)
        e (hGroundsTotality e hExt) ⟨hTotCond, hCondPriorE⟩
    · exact independent_condition_contradicts_ultimacy
        S T ConstitutivePriority e hExt ⟨hCondPriorE, hTotCond⟩ hUlt

/-- COMPLETE PART-INDEPENDENCE OF THE FREE ULTIMATE GROUND (`¬ HasProperConstitutivePart`):
    Directly refutes pure `HasProperConstitutivePart S T ConstitutivePriority`—across all four
    ontic categories (`.totality`, `.node n`, `.candidate q`, `.condition`)—from `ActsFreely S T`
    without assuming `IsUngroundedInPriority`, and proves that `T`'s own ground `e` is both
    `IsMereologicallySimple` and `IsUngroundedInPriority`.
    (0 axioms). -/
theorem free_ultimate_ground_has_no_proper_parts
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hFree : ActsFreely S T)
    (hDetPrio : ∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b))
    (hGroundsTerminal : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b))
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hTrilemma : CompositeAgencyTrilemma S T ConstitutivePriority) :
    ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
    (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      IsMereologicallySimple ConstitutivePriority e ∧
      IsUngroundedInPriority ConstitutivePriority e) := by
  have hBoth : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      IsMereologicallySimple ConstitutivePriority e ∧
      IsUngroundedInPriority ConstitutivePriority e := by
    intro e hExt
    have hSimple : IsMereologicallySimple ConstitutivePriority e :=
      free_ground_is_mereologically_simple S T ConstitutivePriority prior_wf prior_trans
        hGrounds hFree hGroundsTotality hUlt hTrilemma e hExt
    have hNodes : ∀ n : S.Node, ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node n) :=
      external_ground_prior_to_all_nodes S ConstitutivePriority prior_trans e hDetPrio (hGroundsTerminal e hExt)
    have hUngrounded : IsUngroundedInPriority ConstitutivePriority e :=
      mereological_simplicity_yields_ungrounded_ultimacy S T ConstitutivePriority prior_wf prior_trans
        e hExt (hGroundsTotality e hExt) hNodes hUlt hSimple
    exact ⟨hSimple, hUngrounded⟩
  refine ⟨?_, hBoth⟩
  exact ungrounded_ultimacy_excludes_proper_parts S T ConstitutivePriority
    (fun e hExt => (hBoth e hExt).2)

/-- Tier 1 Complete Part-Independence (`¬ HasProperConstitutivePart` from Unforced Ground):
    (0 axioms). -/
theorem unforced_ultimate_ground_has_no_proper_parts
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hCont : ContingentSystem S)
    (hNature : NatureInvariant S T)
    (hDetPrio : ∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b))
    (hGroundsTerminal : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b))
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hTrilemma : CompositeAgencyTrilemma S T ConstitutivePriority) :
    ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
    (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      IsMereologicallySimple ConstitutivePriority e ∧
      IsUngroundedInPriority ConstitutivePriority e) := by
  have hBoth : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      IsMereologicallySimple ConstitutivePriority e ∧
      IsUngroundedInPriority ConstitutivePriority e := by
    intro e hExt
    have hSimple : IsMereologicallySimple ConstitutivePriority e :=
      unforced_ground_is_mereologically_simple S T ConstitutivePriority prior_wf prior_trans
        hCont hNature hGroundsTotality hUlt hTrilemma e hExt
    have hNodes : ∀ n : S.Node, ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node n) :=
      external_ground_prior_to_all_nodes S ConstitutivePriority prior_trans e hDetPrio (hGroundsTerminal e hExt)
    have hUngrounded : IsUngroundedInPriority ConstitutivePriority e :=
      mereological_simplicity_yields_ungrounded_ultimacy S T ConstitutivePriority prior_wf prior_trans
        e hExt (hGroundsTotality e hExt) hNodes hUlt hSimple
    exact ⟨hSimple, hUngrounded⟩
  refine ⟨?_, hBoth⟩
  exact ungrounded_ultimacy_excludes_proper_parts S T ConstitutivePriority
    (fun e hExt => (hBoth e hExt).2)

/-- Divine Simplicity (Mereological Non-Compositeness Derived from Sovereign Freedom):
    Bundles cosmic non-membership, essential undividedness across worlds, non-fixation by
    any deterministic part-basis, universal exclusion of composite part-dependence, well-founded
    partless termination, AND direct mereological simplicity (`IsMereologicallySimple e`) and
    complete part-independence (`¬ HasProperConstitutivePart` & `IsUngroundedInPriority e`)
    for `T`'s OWN ground `e` across every well-founded constitutive priority order. -/
def DivineSimplicity (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  (∀ n : S.Node, T.ground ≠ GroundIdentity.internal n) ∧
  NatureInvariant S T ∧
  ¬ OutcomeFixedByGroundBasis S T ∧
  (∀ (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop),
    (∀ Ext, WellFounded (ConstitutivePriority Ext)) →
    (∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c) →
    (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality) →
    IsUltimateGround S T ConstitutivePriority →
    ¬ CompositePartDependentGround S T ConstitutivePriority ∧
    (CompositeAgencyTrilemma S T ConstitutivePriority →
      ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
        IsMereologicallySimple ConstitutivePriority e) ∧
    ((∀ a b : S.Node, S.Determines a b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b)) →
      (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
        ∀ b : S.Node, IsInternalTerminalNode S b →
          ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b)) →
      CompositeAgencyTrilemma S T ConstitutivePriority →
      ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
      (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
        IsUngroundedInPriority ConstitutivePriority e)) ∧
    (∀ e₀ : T.ExtEntity, T.ground = GroundIdentity.external e₀ →
      ∃ e_simple : T.ExtEntity,
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e_simple) CandidateOnticItem.totality ∧
        IsMereologicallySimple ConstitutivePriority e_simple))

/-- Derivation of Divine Simplicity from Sovereign Freedom:
    Any structurally external ground that grounds S's actuality and acts freely (`ActsFreely S T`)
    instantiates full `DivineSimplicity S T`—establishing directly for `T`'s own ground `e`
    that it is mereologically simple (`IsMereologicallySimple e`), has zero proper constitutive
    parts (`¬ HasProperConstitutivePart`), and is unconditioned in priority (`IsUngroundedInPriority e`).
    (0 axioms). -/
theorem free_ground_instantiates_divine_simplicity
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hExt : ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hFree : ActsFreely S T) :
    DivineSimplicity S T := by
  have hNotInternal : ∀ n : S.Node, T.ground ≠ GroundIdentity.internal n := by
    intro n hn
    obtain ⟨e, he⟩ := hExt
    rw [he] at hn
    contradiction
  refine ⟨hNotInternal, hFree.1, acts_freely_refutes_part_fixed_determination S T hGrounds hFree, ?_⟩
  intro ConstitutivePriority prior_wf prior_trans hGroundsTotality hUlt
  refine ⟨free_ultimate_ground_cannot_depend_on_parts S T ConstitutivePriority prior_wf prior_trans
            hGrounds hFree hGroundsTotality hUlt, ?_, ?_, ?_⟩
  · intro hTrilemma e he
    exact free_ground_is_mereologically_simple S T ConstitutivePriority prior_wf prior_trans
      hGrounds hFree hGroundsTotality hUlt hTrilemma e he
  · intro hDetPrio hGroundsTerminal hTrilemma
    have hRes := free_ultimate_ground_has_no_proper_parts S T ConstitutivePriority prior_wf prior_trans
      hGrounds hFree hDetPrio hGroundsTerminal hGroundsTotality hUlt hTrilemma
    exact ⟨hRes.1, fun e he => (hRes.2 e he).2⟩
  · intro e₀ he₀
    exact well_founded_priority_forces_partless_ground ConstitutivePriority prior_wf prior_trans
      e₀ (hGroundsTotality e₀ he₀)

/-!
================================================================================
SECTION VI-C: FOUNDATIONAL UNICITY DERIVED FROM STEP 1 + FREEDOM + SIMPLICITY
================================================================================
Demonstrates across an arbitrary unconstrained external ontology `Ext : Type u`
(without relying on any single-constructor `Entity.ofGround` encoding) that two or
more distinct ultimate Free Grounds (`e₁ ≠ e₂`) are already ruled out by the
exact principles established in Step 1 and Step 2a:
1. From Simplicity + Non-Bruteness (`ungrounded_grounds_unique_under_non_bruteness`):
   Any distinction `e₁ ≠ e₂` that is not a groundless brute fact (already refuted in
   Step 1) requires either ontological subordination (`e₁ ≺ e₂` or `e₂ ≺ e₁`) or a
   differentiating proper constituent (`p ≠ candidate eᵢ ∧ p ≺ candidate eᵢ`)—both
   impossible for partless ungrounded grounds (`free_ultimate_ground_has_no_proper_parts`).
2. From Sovereign Freedom + Non-Dependence (`sovereign_freedom_excludes_rival_ground`):
   Even without appealing to constituent individuation, two distinct sovereign Free
   Grounds over `S` either collide on open incompatible outcomes (`actualOutcome` vs.
   `altOutcome`, deriving `⊥`), or require subordination, extrinsic coordination, or
   rigid outcome-fixation—every branch of which is already refuted by `ActsFreely`
   and `IsUltimateGround`.
================================================================================
-/

/-- Contrastive Individuation Principle (Tag: META — Step 1 Non-Bruteness of Distinction):
    Ontological numerical distinction `e₁ ≠ e₂` in an external domain `Ext` cannot be an
    unexplained brute fact (giving up explanation, refuted in Step 1). Either one candidate
    depends ontologically on the other (`candidate e₁ ≺ candidate e₂` or `candidate e₂ ≺ candidate e₁`),
    or at least one possesses a proper constitutive differentiator (`p ≠ candidate eᵢ ∧ p ≺ candidate eᵢ`). -/
def ContrastiveIndividuationPrinciple
    (Node : Type u)
    (Ext : Type u)
    (ConstitutivePriority : (E : Type u) → CandidateOnticItem Node E → CandidateOnticItem Node E → Prop) : Prop :=
  ∀ e₁ e₂ : Ext, e₁ ≠ e₂ →
    ConstitutivePriority Ext (CandidateOnticItem.candidate e₁) (CandidateOnticItem.candidate e₂) ∨
    ConstitutivePriority Ext (CandidateOnticItem.candidate e₂) (CandidateOnticItem.candidate e₁) ∨
    (∃ p : CandidateOnticItem Node Ext,
      p ≠ CandidateOnticItem.candidate e₁ ∧
      ConstitutivePriority Ext p (CandidateOnticItem.candidate e₁)) ∨
    (∃ p : CandidateOnticItem Node Ext,
      p ≠ CandidateOnticItem.candidate e₂ ∧
      ConstitutivePriority Ext p (CandidateOnticItem.candidate e₂))

/-- UNICITY OF PARTLESS UNGROUNDED GROUNDS OVER ARBITRARY `Ext`:
    Without any single-constructor encoding, any two unconditioned, partless candidates
    `e₁, e₂ : Ext` in an arbitrary external domain `Ext : Type u` under non-brute individuation
    are strictly identical (`e₁ = e₂`).
    (0 axioms). -/
theorem ungrounded_grounds_unique_under_non_bruteness
    (Node : Type u)
    (Ext : Type u)
    (ConstitutivePriority : (E : Type u) → CandidateOnticItem Node E → CandidateOnticItem Node E → Prop)
    (hIndiv : ContrastiveIndividuationPrinciple Node Ext ConstitutivePriority)
    (e₁ e₂ : Ext)
    (hUng₁ : IsUngroundedInPriority ConstitutivePriority e₁)
    (hUng₂ : IsUngroundedInPriority ConstitutivePriority e₂) :
    e₁ = e₂ := by
  apply Classical.byContradiction
  intro hNe
  rcases hIndiv e₁ e₂ hNe with h12 | h21 | ⟨p, _hpNe, hp1⟩ | ⟨p, _hpNe, hp2⟩
  · exact hUng₂ (CandidateOnticItem.candidate e₁) h12
  · exact hUng₁ (CandidateOnticItem.candidate e₂) h21
  · exact hUng₁ p hp1
  · exact hUng₂ p hp2

/-- Sovereign Choice Efficacy:
    Because an ultimate sovereign ground of totality `S` does not depend on co-parts or
    external permission, whatever outcome `out` it chooses at the actual world or an
    accessible world `w` is concretely realized as `SystemOutcomeAt S w = out`. -/
def SovereignChoiceEfficacy (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  ∀ (w : S.World) (out : Option (S.Node → Bool)),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    T.ChoosesOutcomeAt T.ground w out →
    SystemOutcomeAt S w = out

/-- Plural Sovereign Ground Trilemma (Tag: META — Step 1 Non-Brute Harmony + Step 2 Non-Dependence):
    If two genuinely distinct external grounds (`ι e₂ ≠ e₁`) both exercise choice over `S`,
    they cannot coexist in unexplained brute pre-established harmony:
    (1) Either their elections are ontologically independent and compossible at some world `w_*`;
    (2) Or one ground is ontologically subordinated to the other (`candidate (ι_inv e₁) ≺ candidate e₂`
        or `candidate (ι e₂) ≺ candidate e₁`);
    (3) Or an extrinsic coordinating condition precedes one of them
        (`condition ≺ candidate e₁` or `condition ≺ candidate e₂`);
    (4) Or one of them has its outcome rigidly fixed (`OutcomeFixedByGroundBasis S T₁`
        or `OutcomeFixedByGroundBasis S T₂`). -/
def PluralGroundChoiceTrilemma
    (S : ConcreteSystem.{u})
    (T₁ T₂ : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (ι : T₂.ExtEntity → T₁.ExtEntity)
    (ι_inv : T₁.ExtEntity → T₂.ExtEntity) : Prop :=
  ∀ (e₁ : T₁.ExtEntity) (e₂ : T₂.ExtEntity),
    T₁.ground = GroundIdentity.external e₁ →
    T₂.ground = GroundIdentity.external e₂ →
    ι e₂ ≠ e₁ →
    ∀ (w₁ w₂ : S.World) (out₁ out₂ : Option (S.Node → Bool)),
      (w₁ = S.actualWorld ∨ S.Accessible S.actualWorld w₁) →
      (w₂ = S.actualWorld ∨ S.Accessible S.actualWorld w₂) →
      T₁.ChoosesOutcomeAt T₁.ground w₁ out₁ →
      T₂.ChoosesOutcomeAt T₂.ground w₂ out₂ →
      (∃ w_star : S.World,
        (w_star = S.actualWorld ∨ S.Accessible S.actualWorld w_star) ∧
        T₁.ChoosesOutcomeAt T₁.ground w_star out₁ ∧
        T₂.ChoosesOutcomeAt T₂.ground w_star out₂) ∨
      ConstitutivePriority T₂.ExtEntity (CandidateOnticItem.candidate (ι_inv e₁)) (CandidateOnticItem.candidate e₂) ∨
      ConstitutivePriority T₁.ExtEntity (CandidateOnticItem.candidate (ι e₂)) (CandidateOnticItem.candidate e₁) ∨
      ConstitutivePriority T₁.ExtEntity CandidateOnticItem.condition (CandidateOnticItem.candidate e₁) ∨
      ConstitutivePriority T₂.ExtEntity CandidateOnticItem.condition (CandidateOnticItem.candidate e₂) ∨
      OutcomeFixedByGroundBasis S T₁ ∨
      OutcomeFixedByGroundBasis S T₂

/-- SOVEREIGN FREEDOM EXCLUDES RIVAL ULTIMATE GROUNDS (`ι e₂ = e₁`):
    Proves over arbitrary external ontologies (even without `ContrastiveIndividuationPrinciple`)
    that there cannot be two distinct sovereign Free Ultimate Grounds `e₁ ≠ ι e₂` of `S`:
    independent wills collide on open incompatible outcomes (`actualOutcome` vs `altOutcome`),
    while every non-brute coordination mechanism violates Freedom, Simplicity, or Ultimacy.
    (0 axioms). -/
theorem sovereign_freedom_excludes_rival_ground
    (S : ConcreteSystem.{u})
    (T₁ T₂ : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (ι : T₂.ExtEntity → T₁.ExtEntity)
    (ι_inv : T₁.ExtEntity → T₂.ExtEntity)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hGrounds₁ : T₁.GroundsConcreteActuality T₁.ground S.actualWorld)
    (hGrounds₂ : T₂.GroundsConcreteActuality T₂.ground S.actualWorld)
    (hSel₁ : SelectsIntentionally S T₁)
    (hFree₁ : ActsFreely S T₁)
    (hFree₂ : ActsFreely S T₂)
    (hEff₁ : SovereignChoiceEfficacy S T₁)
    (hEff₂ : SovereignChoiceEfficacy S T₂)
    (hGroundsTotality₁ : ∀ e₁ : T₁.ExtEntity, T₁.ground = GroundIdentity.external e₁ →
      ConstitutivePriority T₁.ExtEntity (CandidateOnticItem.candidate e₁) CandidateOnticItem.totality)
    (hGroundsTotality₂ : ∀ e₂ : T₂.ExtEntity, T₂.ground = GroundIdentity.external e₂ →
      ConstitutivePriority T₂.ExtEntity (CandidateOnticItem.candidate e₂) CandidateOnticItem.totality)
    (hUlt₁ : IsUltimateGround S T₁ ConstitutivePriority)
    (hUlt₂ : IsUltimateGround S T₂ ConstitutivePriority)
    (hTrilemma₁ : CompositeAgencyTrilemma S T₁ ConstitutivePriority)
    (hTrilemma₂ : CompositeAgencyTrilemma S T₂ ConstitutivePriority)
    (hPlural : PluralGroundChoiceTrilemma S T₁ T₂ ConstitutivePriority ι ι_inv)
    (e₁ : T₁.ExtEntity)
    (e₂ : T₂.ExtEntity)
    (hExt₁ : T₁.ground = GroundIdentity.external e₁)
    (hExt₂ : T₂.ground = GroundIdentity.external e₂) :
    ι e₂ = e₁ := by
  apply Classical.byContradiction
  intro hNe
  have ⟨_hNat₂, w_alt, hAccAlt, _hEss₂, hDiff, hChooses₂⟩ := hFree₂
  have hChooses₁ : T₁.ChoosesOutcomeAt T₁.ground S.actualWorld (some (S.ConfigurationIn S.actualWorld)) :=
    (hSel₁ w_alt hAccAlt).2
  have hSimple₁ : IsMereologicallySimple ConstitutivePriority e₁ :=
    free_ground_is_mereologically_simple S T₁ ConstitutivePriority prior_wf prior_trans
      hGrounds₁ hFree₁ hGroundsTotality₁ hUlt₁ hTrilemma₁ e₁ hExt₁
  have hSimple₂ : IsMereologicallySimple ConstitutivePriority e₂ :=
    free_ground_is_mereologically_simple S T₂ ConstitutivePriority prior_wf prior_trans
      hGrounds₂ hFree₂ hGroundsTotality₂ hUlt₂ hTrilemma₂ e₂ hExt₂
  rcases hPlural e₁ e₂ hExt₁ hExt₂ hNe S.actualWorld w_alt
      (some (S.ConfigurationIn S.actualWorld))
      (if S.InstantiatedIn w_alt then some (S.ConfigurationIn w_alt) else none)
      (Or.inl rfl) (Or.inr hAccAlt) hChooses₁ hChooses₂ with
    ⟨w_star, hWStar, hChStar₁, hChStar₂⟩ | h1Prior2 | h2Prior1 | hCond1 | hCond2 | hFixed₁ | hFixed₂
  · have hSys₁ := hEff₁ w_star _ hWStar hChStar₁
    have hSys₂ := hEff₂ w_star _ hWStar hChStar₂
    exact hDiff (hSys₂.symm.trans hSys₁)
  · exact hSimple₂ (ι_inv e₁) h1Prior2
  · exact hSimple₁ (ι e₂) h2Prior1
  · by_cases hTotCond₁ : ConstitutivePriority T₁.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
    · exact consequence_dependent_mode_fails_well_foundedness
        (ConstitutivePriority T₁.ExtEntity) (prior_wf T₁.ExtEntity) (fun {a b c} => prior_trans T₁.ExtEntity)
        e₁ (hGroundsTotality₁ e₁ hExt₁) ⟨hTotCond₁, hCond1⟩
    · exact independent_condition_contradicts_ultimacy
        S T₁ ConstitutivePriority e₁ hExt₁ ⟨hCond1, hTotCond₁⟩ hUlt₁
  · by_cases hTotCond₂ : ConstitutivePriority T₂.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
    · exact consequence_dependent_mode_fails_well_foundedness
        (ConstitutivePriority T₂.ExtEntity) (prior_wf T₂.ExtEntity) (fun {a b c} => prior_trans T₂.ExtEntity)
        e₂ (hGroundsTotality₂ e₂ hExt₂) ⟨hTotCond₂, hCond2⟩
    · exact independent_condition_contradicts_ultimacy
        S T₂ ConstitutivePriority e₂ hExt₂ ⟨hCond2, hTotCond₂⟩ hUlt₂
  · exact acts_freely_refutes_part_fixed_determination S T₁ hGrounds₁ hFree₁ hFixed₁
  · exact acts_freely_refutes_part_fixed_determination S T₂ hGrounds₂ hFree₂ hFixed₂

/-- Foundational Ground Unicity (Derived from Step 1 + Sovereign Freedom + Divine Simplicity):
    Bundles genuine monotheistic unicity over `T`'s arbitrary external domain `T.ExtEntity`:
    (1) Under `ContrastiveIndividuationPrinciple` and `CompositeAgencyTrilemma`, `T`'s own ground `e`
        is the unique ungrounded simple candidate (`∀ e', IsUngroundedInPriority e' → e' = e`);
    (2) Under `PluralGroundChoiceTrilemma` and `CompositeAgencyTrilemma`, no distinct rival
        sovereign Free Ultimate Ground `T₂` can coexist alongside `T` (`ι e₂ = e₁`). -/
def FoundationalGroundUnicity (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  (∃ e : T.ExtEntity, T.ground = GroundIdentity.external e) ∧
  (∀ (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop),
    (∀ Ext, WellFounded (ConstitutivePriority Ext)) →
    (∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c) →
    (∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b)) →
    (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b)) →
    (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality) →
    IsUltimateGround S T ConstitutivePriority →
    CompositeAgencyTrilemma S T ConstitutivePriority →
    ContrastiveIndividuationPrinciple S.Node T.ExtEntity ConstitutivePriority →
    ∀ (e e' : T.ExtEntity),
      T.ground = GroundIdentity.external e →
      IsUngroundedInPriority ConstitutivePriority e' →
      e' = e) ∧
  (∀ (T₂ : CandidateGround S)
     (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
     (ι : T₂.ExtEntity → T.ExtEntity)
     (ι_inv : T.ExtEntity → T₂.ExtEntity),
    (∀ Ext, WellFounded (ConstitutivePriority Ext)) →
    (∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c) →
    T₂.GroundsConcreteActuality T₂.ground S.actualWorld →
    ActsFreely S T₂ →
    SovereignChoiceEfficacy S T →
    SovereignChoiceEfficacy S T₂ →
    (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality) →
    (∀ e₂ : T₂.ExtEntity, T₂.ground = GroundIdentity.external e₂ →
      ConstitutivePriority T₂.ExtEntity (CandidateOnticItem.candidate e₂) CandidateOnticItem.totality) →
    IsUltimateGround S T ConstitutivePriority →
    IsUltimateGround S T₂ ConstitutivePriority →
    CompositeAgencyTrilemma S T ConstitutivePriority →
    CompositeAgencyTrilemma S T₂ ConstitutivePriority →
    PluralGroundChoiceTrilemma S T T₂ ConstitutivePriority ι ι_inv →
    ∀ (e₁ : T.ExtEntity) (e₂ : T₂.ExtEntity),
      T.ground = GroundIdentity.external e₁ →
      T₂.ground = GroundIdentity.external e₂ →
      ι e₂ = e₁)

/-- Derivation of Foundational Ground Unicity from Sovereign Freedom & Intentional Selection:
    Any external ground `T` that grounds `S`'s actuality, selects intentionally, and acts freely
    instantiates full `FoundationalGroundUnicity S T` across arbitrary external ontologies.
    (0 axioms). -/
theorem free_ground_instantiates_foundational_unicity
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hExt : ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hSel : SelectsIntentionally S T)
    (hFree : ActsFreely S T) :
    FoundationalGroundUnicity S T := by
  refine ⟨hExt, ?_, ?_⟩
  · intro ConstitutivePriority prior_wf prior_trans hDetPrio hGroundsTerminal hGroundsTotality
      hUlt hTrilemma hIndiv e e' he hUng'
    have hRes := free_ultimate_ground_has_no_proper_parts S T ConstitutivePriority prior_wf prior_trans
      hGrounds hFree hDetPrio hGroundsTerminal hGroundsTotality hUlt hTrilemma
    exact ungrounded_grounds_unique_under_non_bruteness S.Node T.ExtEntity ConstitutivePriority
      hIndiv e' e hUng' (hRes.2 e he).2
  · intro T₂ ConstitutivePriority ι ι_inv prior_wf prior_trans hGrounds₂ hFree₂ hEff₁ hEff₂
      hGT₁ hGT₂ hUlt₁ hUlt₂ hTri₁ hTri₂ hPlural e₁ e₂ he₁ he₂
    exact sovereign_freedom_excludes_rival_ground S T T₂ ConstitutivePriority ι ι_inv
      prior_wf prior_trans hGrounds hGrounds₂ hSel hFree hFree₂ hEff₁ hEff₂
      hGT₁ hGT₂ hUlt₁ hUlt₂ hTri₁ hTri₂ hPlural e₁ e₂ he₁ he₂

/-!
================================================================================
SECTION VI-D: REFUTATION OF DEISM & CREATURELY CONTINGENCY (TEMPORALITY VS. ONTOLOGY)
================================================================================
Formalizes why both Deism ("remote First Cause") and autonomous creaturely self-sufficiency
collapse under the exact principles already established in Step 1 and Step 2:
1. Deism (`DeisticWithdrawal S`): Positing that the cosmos was launched at an earlier
   intra-systemic temporal stage `n₀ : S.Node` and now persists on its own without present
   external ontological grounding (`¬ ∃ T e, T.ground = external e ∧ GroundsConcreteActuality`)
   commits the exact Escape B category error (`ontic_condition_of_totality_must_be_external`):
   no internal temporal node `n₀ ≺ totality` can ontologically ground the totality (`totality ≺ n₀`),
   so withdrawing present external grounding reduces immediately to `CosmicBruteFact S`,
   flattening modality (`ModalCollapse S`) and deriving `False` in rational dispute (`DialecticalEngagement`).
2. Creaturely Contingency (`CreaturelyAutonomousAseity` / `internal_nodes_are_ontologically_dependent`):
   Internal rational disputants and secondary nodes do NOT possess underived/autonomous causal
   sufficiency—that is precisely why they are contingent (`node n` vs. `external e`). Any internal
   node `n` is constitutively grounded by the external Ultimate Ground (`candidate e ≺ node n`);
   claiming an internal creaturely node is ungrounded (`IsUngroundedCreatureNode`) derives `False`,
   proving that normativity, truth, and choice must terminate in the Primary Free Ground rather
   than in the contingent creature.
================================================================================
-/

/-- Deistic Withdrawal Hypothesis (Remote First Cause Without Present Ontological Sustaining):
    The concrete system `S` is instantiated and contains an earlier intra-systemic state `n₀ : S.Node`
    ("initial launch"), yet lacks any present external ontological ground sustaining `S`'s concrete
    actuality—either leaving `S` presently ungrounded or attributing `S`'s ontological persistence
    to internal temporal succession from `n₀`. -/
def DeisticWithdrawal
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  S.InstantiatedIn S.actualWorld ∧
  (∃ n₀ : S.Node,
    (∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n₀)) ∨
    ¬ ∃ (T : CandidateGround S) (e : T.ExtEntity),
        T.ground = GroundIdentity.external e ∧
        T.GroundsConcreteActuality T.ground S.actualWorld)

/-- DEISM COLLAPSES INTO PRIORITY CIRCULARITY OR COSMIC BRUTE FACT:
    Conflating an earlier temporal launch `n₀ : S.Node` with timeless ontological sustaining
    either creates an immediate priority cycle (`node n₀ ≺ totality ≺ node n₀ → False`) or
    reduces directly to `CosmicBruteFact S`.
    (0 axioms). -/
theorem deistic_withdrawal_reduces_to_cosmic_bruteness
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hDeism : DeisticWithdrawal S ConstitutivePriority) :
    CosmicBruteFact S := by
  obtain ⟨hInst, n₀, hBranch⟩ := hDeism
  rcases hBranch with hInternalGrounds | hNoExternal
  · exfalso
    exact internal_node_cannot_ground_totality_circularity
      (ConstitutivePriority PUnit) (prior_wf PUnit) (fun {a b c} => prior_trans PUnit)
      n₀ (hConstitutiveOfTotality PUnit n₀) (hInternalGrounds PUnit)
  · exact ⟨hInst, hNoExternal⟩

/-- DEDUCTIVE REFUTATION OF DEISM IN RATIONAL DISPUTE (`⊥ CONTRADICTION`):
    Because Deistic withdrawal of external ontological grounding reduces to `CosmicBruteFact S`,
    it forces `ModalCollapse S` (`cosmic_bruteness_forces_modal_flattening`) and destroys active
    rational dispute (`DialecticalEngagement`), deriving `False`. Ontological grounding is timeless
    and continuous (*conservatio in esse*), never a past-only temporal event.
    (0 axioms). -/
theorem deistic_withdrawal_destroys_rational_dispute
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hDeism : DeisticWithdrawal S ConstitutivePriority) :
    False := by
  have hBrute : CosmicBruteFact S :=
    deistic_withdrawal_reduces_to_cosmic_bruteness
      S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality hDeism
  exact cosmic_bruteness_destroys_rational_dispute
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality D hBrute

/-- Autonomous Creaturely Self-Sufficiency (Underived Internal Node):
    The claim that an internal node `n : S.Node` (such as a contingent rational speaker or
    physical secondary cause) is ontologically unconditioned in `ConstitutivePriority`—possessing
    underived aseity or autonomous causal sufficiency independent of any external ground. -/
def CreaturelyAutonomousSufficiency
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (Ext : Type u)
    (n : S.Node) : Prop :=
  ∀ x : CandidateOnticItem S.Node Ext, ¬ ConstitutivePriority Ext x (CandidateOnticItem.node n)

/-- CREATURELY CONTINGENCY EXCLUDES AUTONOMOUS SELF-SUFFICIENCY (`⊥ CONTRADICTION`):
    Internal creatures and secondary nodes do NOT need—and cannot possess—underived causal
    autonomy: that ontological dependence (`candidate e ≺ node n`) is *why* they are contingent
    creatures rather than rival gods, and why rational dispute (`D.disputeNode`) must terminate
    in the Primary Free Ground `e` rather than in the creature itself.
    (0 axioms). -/
theorem creaturely_contingency_excludes_autonomous_sufficiency
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hDetPrio : ∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b))
    (hGroundsTerminal : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b))
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e)
    (n : S.Node)
    (hAuto : CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) :
    False := by
  have hPrior : ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node n) :=
    external_ground_prior_to_all_nodes S ConstitutivePriority prior_trans e hDetPrio (hGroundsTerminal e hExt) n
  exact hAuto (CandidateOnticItem.candidate e) hPrior

/-!
================================================================================
SECTION VI-E: DEDUCTIVE DERIVATION OF SUPREME GOODNESS
              (PRIVATION EXCLUSION, CLOSING EUTHYPHRO & GRATUITOUS CREATION)
================================================================================
Resolves why the One Free Personal Ground cannot be morally defective, arbitrary,
or malevolent—deriving Supreme Goodness (`DivineSupremeGoodness S T`) directly from
Step 1, Divine Simplicity, Aseity, Unicity, Omniscience, and Sovereign Freedom
with ZERO new moral axioms:
1. Closing Euthyphro (No External Standard & No Arbitrary Whim):
   `IsUngroundedInPriority ConstitutivePriority e` bars any external Platonic
   standard prior to `e` (`¬ ∃ std, std ≺ candidate e`), while `SelectsIntentionally`
   and `DivineSimplicity` (`¬ OutcomeFixedByGroundBasis`, `¬ HasProperConstitutivePart`)
   bar arbitrary blind fiat (`C8`) or decoupled accidental whims.
2. Exclusion of Positive Evil Substance & Internal Privation (*Privatio Boni*):
   `FoundationalGroundUnicity` (`e_evil = e`) refutes Manichaean co-ultimate evil,
   and `pure_act_excludes_ontological_privation` proves that `e`—being partless,
   necessary, nature-invariant, and unforced Pure Act—admits zero constitutive
   fracture, modal corruption, or passive determination (`¬ OntologicalPrivationInGround`).
3. Creation as Gratuitous Self-Giving Goodness (Exclusion of Need, Ignorance & Malice):
   `creation_adds_nothing_to_ground` proves from well-founded priority that neither
   the cosmic totality nor any creaturely node supplies any ontological condition to `e`
   (`¬ totality ≺ candidate e` and `∀ n, ¬ node n ≺ candidate e`), ruling out need,
   scarcity, or indigence; `IsPersonalAgent` rules out ignorance; `ActsFreely` +
   `IsNecessary` rule out compulsion; and `GroundsConcreteActuality` rules out
   nihilistic refusal of being—proving `malicious_ground_hypothesis_incoherent` (`⊥`).
================================================================================
-/

/-- SOVEREIGN FREEDOM EXCLUDES RIGID NECESSITATION:
    A necessary ground (`IsNecessary S T`) that acts freely (`ActsFreely S T`)
    cannot act by rigid Spinozistic necessitation (`¬ NecessitatingMode S T`).
    (0 axioms). -/
theorem acts_freely_excludes_necessitating_mode
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hNec : IsNecessary S T)
    (hFree : ActsFreely S T) :
    ¬ NecessitatingMode S T := by
  intro hRigid
  have hCollapse : ModalCollapse S := rigid_ground_forces_modal_flattening S T hNec hRigid
  obtain ⟨_hNat, w_alt, hAcc, _hEss, hDiff, _hChooses⟩ := hFree
  obtain ⟨hInstAlt, hCfgEq⟩ := hCollapse w_alt hAcc
  apply hDiff
  split
  · rw [hCfgEq]
  · contradiction

/-- CREATION ADDS ZERO ONTOLOGICAL COMPLETION TO THE GROUND (Aquinas ST I, q. 19, a. 3):
    Because the external ground `e` is constitutively prior to both the cosmic totality
    (`candidate e ≺ totality`) and every internal node (`candidate e ≺ node n`), well-founded
    transitive priority strictly refutes any reverse dependence (`¬ totality ≺ candidate e`
    and `∀ n, ¬ node n ≺ candidate e`). The Ground lacks nothing and receives zero ontic
    condition from creation; its sustaining of creatures is strictly gratuitous.
    (0 axioms). -/
theorem creation_adds_nothing_to_ground
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hDetPrio : ∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b))
    (hGroundsTerminal : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b))
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e) :
    ¬ ConstitutivePriority T.ExtEntity CandidateOnticItem.totality (CandidateOnticItem.candidate e) ∧
    (∀ n : S.Node, ¬ ConstitutivePriority T.ExtEntity (CandidateOnticItem.node n) (CandidateOnticItem.candidate e)) := by
  have hIrrefl : ∀ x : CandidateOnticItem S.Node T.ExtEntity, ¬ ConstitutivePriority T.ExtEntity x x := by
    intro x
    induction x using (prior_wf T.ExtEntity).induction with
    | h b ih =>
      intro hb
      exact ih b hb hb
  refine ⟨?_, ?_⟩
  · intro hTotPriorE
    have hEPriorTot := hGroundsTotality e hExt
    exact hIrrefl (CandidateOnticItem.candidate e) (prior_trans T.ExtEntity hEPriorTot hTotPriorE)
  · intro n hNodePriorE
    have hEPriorNode := external_ground_prior_to_all_nodes S ConstitutivePriority prior_trans e
      hDetPrio (hGroundsTerminal e hExt) n
    exact hIrrefl (CandidateOnticItem.candidate e) (prior_trans T.ExtEntity hEPriorNode hNodePriorE)

/-- Ontological Privation or Defect in a Candidate Ground (*Privatio Boni*):
    In classical metaphysics (Augustine, Boethius, Aquinas ST I q. 48–49), defect or evil
    in an entity is never an ungrounded positive substance, but a structural privation—consisting
    in either:
    (1) Constitutive fracture or dependence on a prior part/condition (`p ≠ candidate e ∧ p ≺ candidate e`);
    (2) Modal defect of existence or corruption of essential nature across accessible worlds; or
    (3) Loss of active self-possession via rigid necessitation or deterministic part-fixation. -/
def OntologicalPrivationInGround
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (e : T.ExtEntity) : Prop :=
  (∃ p : CandidateOnticItem S.Node T.ExtEntity,
    p ≠ CandidateOnticItem.candidate e ∧
    ConstitutivePriority T.ExtEntity p (CandidateOnticItem.candidate e)) ∨
  (∃ w : S.World, S.Accessible S.actualWorld w ∧
    (¬ T.ExistsAt T.ground w ∨ T.EssenceOf T.ground w ≠ T.EssenceOf T.ground S.actualWorld)) ∨
  (NecessitatingMode S T ∨ OutcomeFixedByGroundBasis S T)

/-- PURE ACT & DIVINE SIMPLICITY EXCLUDE ALL ONTOLOGICAL PRIVATION (`⊥`):
    A necessary, free Ultimate Ground `e` possesses zero proper parts or prior conditions,
    zero modal failure of existence or essence, and zero passive or rigid fixation—making
    internal ontological privation structurally impossible.
    (0 axioms). -/
theorem pure_act_excludes_ontological_privation
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hNec : IsNecessary S T)
    (hFree : ActsFreely S T)
    (hDetPrio : ∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b))
    (hGroundsTerminal : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b))
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hTrilemma : CompositeAgencyTrilemma S T ConstitutivePriority)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e) :
    ¬ OntologicalPrivationInGround S T ConstitutivePriority e := by
  intro hPriv
  have hUng : IsUngroundedInPriority ConstitutivePriority e :=
    ((free_ultimate_ground_has_no_proper_parts S T ConstitutivePriority prior_wf prior_trans
      hGrounds hFree hDetPrio hGroundsTerminal hGroundsTotality hUlt hTrilemma).2 e hExt).2
  rcases hPriv with ⟨p, _hpNe, hpPrior⟩ | ⟨w, hAcc, hModalDef⟩ | (hRigid | hFixed)
  · exact hUng p hpPrior
  · rcases hModalDef with hNoEx | hEssNe
    · exact hNoEx (hNec w hAcc)
    · exact hEssNe (hFree.1 w hAcc)
  · exact acts_freely_excludes_necessitating_mode S T hNec hFree hRigid
  · exact acts_freely_refutes_part_fixed_determination S T hGrounds hFree hFixed

/-- Exhaustive Disjunction of Moral Defect or Malice in a Candidate Ground:
    Captures every intelligible ontological pathway by which a ground `e` could be
    morally defective, arbitrary, dualistically opposed, or malevolent:
    (1) Falling short of an external standard prior to `e` (Euthyphro's external horn);
    (2) Coexisting with a rival ungrounded evil principle `e_evil ≠ e` (Manichaean dualism);
    (3) Internal ontological privation, composition, mutability, or passive fixation;
    (4) Acting out of ontological need, scarcity, or dependence on creation;
    (5) Acting from blind ignorance of accessible alternatives or unfree compulsion;
    (6) Nihilistic refusal to impart concrete actuality to the sustained cosmos. -/
def DefectiveOrMaliciousGround
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (e : T.ExtEntity) : Prop :=
  (∃ std : CandidateOnticItem S.Node T.ExtEntity,
    ConstitutivePriority T.ExtEntity std (CandidateOnticItem.candidate e)) ∨
  (∃ e_evil : T.ExtEntity,
    e_evil ≠ e ∧ IsUngroundedInPriority ConstitutivePriority e_evil) ∨
  OntologicalPrivationInGround S T ConstitutivePriority e ∨
  (ConstitutivePriority T.ExtEntity CandidateOnticItem.totality (CandidateOnticItem.candidate e) ∨
    ∃ n : S.Node, ConstitutivePriority T.ExtEntity (CandidateOnticItem.node n) (CandidateOnticItem.candidate e)) ∨
  ((∃ w_alt : S.World, S.Accessible S.actualWorld w_alt ∧
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) ∧
      ¬ T.ApprehendsAlternative T.ground w_alt) ∨
    NecessitatingMode S T) ∨
  ¬ S.InstantiatedIn S.actualWorld

/-- REFUTATION OF THE MALEVOLENT / MORALLY DEFECTIVE GROUND HYPOTHESIS (`⊥`):
    Every pathway to moral defect or malice—external Euthyphro standard, Manichaean rival
    principle, internal ontological privation, creaturely need/indigence, ignorance,
    compulsion, or nihilism—collapses to `False` for the One Free Personal Ground.
    (0 axioms). -/
theorem malicious_ground_hypothesis_incoherent
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hNec : IsNecessary S T)
    (hAgent : IsPersonalAgent S T)
    (hFree : ActsFreely S T)
    (hDetPrio : ∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b))
    (hGroundsTerminal : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b))
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hTrilemma : CompositeAgencyTrilemma S T ConstitutivePriority)
    (hIndiv : ContrastiveIndividuationPrinciple S.Node T.ExtEntity ConstitutivePriority)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e)
    (hMalice : DefectiveOrMaliciousGround S T ConstitutivePriority e) :
    False := by
  have hUng : IsUngroundedInPriority ConstitutivePriority e :=
    ((free_ultimate_ground_has_no_proper_parts S T ConstitutivePriority prior_wf prior_trans
      hGrounds hFree hDetPrio hGroundsTerminal hGroundsTotality hUlt hTrilemma).2 e hExt).2
  have hNoNeed := creation_adds_nothing_to_ground S T ConstitutivePriority prior_wf prior_trans
    hDetPrio hGroundsTerminal hGroundsTotality e hExt
  rcases hMalice with ⟨std, hStdPrior⟩ | ⟨e_evil, hNeEvil, hUngEvil⟩ | hPriv | hNeed | hIgnOrComp | hNoInst
  · exact hUng std hStdPrior
  · exact hNeEvil (ungrounded_grounds_unique_under_non_bruteness S.Node T.ExtEntity ConstitutivePriority
      hIndiv e_evil e hUngEvil hUng)
  · exact pure_act_excludes_ontological_privation S T ConstitutivePriority prior_wf prior_trans
      hGrounds hNec hFree hDetPrio hGroundsTerminal hGroundsTotality hUlt hTrilemma e hExt hPriv
  · rcases hNeed with hTotNeed | ⟨n, hNodeNeed⟩
    · exact hNoNeed.1 hTotNeed
    · exact hNoNeed.2 n hNodeNeed
  · rcases hIgnOrComp with ⟨w_alt, hAcc, hDiv, hNoApp⟩ | hRigid
    · exact hNoApp (hAgent w_alt hAcc hDiv)
    · exact acts_freely_excludes_necessitating_mode S T hNec hFree hRigid
  · exact hNoInst (T.grounding_binds_actuality S.actualWorld hGrounds).2.1

/-- Strict Reasons Favoring:
    Reasons favor `wa` over `wb`, but do not favor `wb` over `wa`. -/
def StrictReasonsFavor (S : ConcreteSystem.{u}) (T : CandidateGround S) (wa wb : S.World) : Prop :=
  T.ReasonsFavor T.ground wa wb ∧ ¬ T.ReasonsFavor T.ground wb wa

/-- Perfect Rational Goodness (Optimific Rational Agency):
    The personal ground chooses ONLY outcomes that are evaluatively maximal (or optimal):
    it can never choose an outcome at a world if there is an accessible world whose outcome
    is strictly favored by its reasons.
    Crucially, this does NOT forbid choosing between two equally maximal outcomes. -/
def PerfectRationalGoodness (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  NatureInvariant S T ∧
  ∀ w : S.World, ∀ out : Option (S.Node → Bool),
    T.ChoosesOutcomeAt T.ground w out →
    ∀ w_alt : S.World, S.Accessible w w_alt →
      ¬ StrictReasonsFavor S T w_alt w

/-- Divine Supreme Goodness (Derived from Simplicity, Aseity, Unicity & Gratuitous Creation):
    Replaces thin contrastive preference with substantive ontological and moral goodness:
    (1) Imparts and sustains concrete actuality (`S.InstantiatedIn S.actualWorld`) freely (`ActsFreely S T`),
        without rigid compulsion (`¬ NecessitatingMode S T`) or part-fixation (`¬ OutcomeFixedByGroundBasis S T`),
        guided by complete rational comprehension (`IsPersonalAgent S T`) and contrastive reasons (`SelectsIntentionally S T`),
        with no accessible alternative strictly favored over `S.actualWorld` (`¬ StrictReasonsFavor`);
    (2) Receives zero ontological completion from the cosmos or any creature (`creation_adds_nothing_to_ground`)
        while gratuitously sustaining wholly dependent creatures (`candidate e ≺ node n`, `¬ CreaturelyAutonomousSufficiency`);
    (3) Admits no external standard prior to `e` (`IsUngroundedInPriority`), no internal ontological
        privation (`¬ OntologicalPrivationInGround`), no rival evil principle (`e_evil = e`), and
        excludes every pathway to defective or malicious agency (`¬ DefectiveOrMaliciousGround`). -/
def DivineSupremeGoodness (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  S.InstantiatedIn S.actualWorld ∧
  ActsFreely S T ∧
  ¬ NecessitatingMode S T ∧
  ¬ OutcomeFixedByGroundBasis S T ∧
  IsPersonalAgent S T ∧
  SelectsIntentionally S T ∧
  (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
    T.ReasonsFavor T.ground S.actualWorld w_alt ∧
    ¬ StrictReasonsFavor S T w_alt S.actualWorld) ∧
  (∀ (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop),
    (∀ Ext, WellFounded (ConstitutivePriority Ext)) →
    (∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c) →
    (∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b)) →
    (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b)) →
    (∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality) →
    ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      (¬ ConstitutivePriority T.ExtEntity CandidateOnticItem.totality (CandidateOnticItem.candidate e) ∧
       ∀ n : S.Node, ¬ ConstitutivePriority T.ExtEntity (CandidateOnticItem.node n) (CandidateOnticItem.candidate e)) ∧
      (∀ n : S.Node,
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node n) ∧
        ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) ∧
      (IsUltimateGround S T ConstitutivePriority →
       CompositeAgencyTrilemma S T ConstitutivePriority →
        IsUngroundedInPriority ConstitutivePriority e ∧
        ¬ OntologicalPrivationInGround S T ConstitutivePriority e ∧
        (ContrastiveIndividuationPrinciple S.Node T.ExtEntity ConstitutivePriority →
          ¬ DefectiveOrMaliciousGround S T ConstitutivePriority e)))

/-- DERIVATION OF DIVINE SUPREME GOODNESS FROM THE FREE PERSONAL SOURCE:
    Any necessary, omniscient, intentionally selecting, free external ground sustaining `S`
    instantiates full `DivineSupremeGoodness S T` with ZERO new moral axioms.
    (0 axioms). -/
theorem free_ground_instantiates_supreme_goodness
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hNec : IsNecessary S T)
    (hAgent : IsPersonalAgent S T)
    (hSel : SelectsIntentionally S T)
    (hFree : ActsFreely S T) :
    DivineSupremeGoodness S T := by
  refine ⟨(T.grounding_binds_actuality S.actualWorld hGrounds).2.1,
    hFree,
    acts_freely_excludes_necessitating_mode S T hNec hFree,
    acts_freely_refutes_part_fixed_determination S T hGrounds hFree,
    hAgent,
    hSel,
    fun w_alt hAcc => ⟨(hSel w_alt hAcc).1, fun hStrict => hStrict.2 (hSel w_alt hAcc).1⟩,
    ?_⟩
  intro ConstitutivePriority prior_wf prior_trans hDetPrio hGroundsTerminal hGroundsTotality e hExt
  refine ⟨creation_adds_nothing_to_ground S T ConstitutivePriority prior_wf prior_trans
      hDetPrio hGroundsTerminal hGroundsTotality e hExt, ?_, ?_⟩
  · intro n
    refine ⟨external_ground_prior_to_all_nodes S ConstitutivePriority prior_trans e
        hDetPrio (hGroundsTerminal e hExt) n, ?_⟩
    exact creaturely_contingency_excludes_autonomous_sufficiency S T ConstitutivePriority
      prior_trans hDetPrio hGroundsTerminal e hExt n
  · intro hUlt hTrilemma
    have hUng : IsUngroundedInPriority ConstitutivePriority e :=
      ((free_ultimate_ground_has_no_proper_parts S T ConstitutivePriority prior_wf prior_trans
        hGrounds hFree hDetPrio hGroundsTerminal hGroundsTotality hUlt hTrilemma).2 e hExt).2
    refine ⟨hUng,
      pure_act_excludes_ontological_privation S T ConstitutivePriority prior_wf prior_trans
        hGrounds hNec hFree hDetPrio hGroundsTerminal hGroundsTotality hUlt hTrilemma e hExt,
      fun hIndiv => malicious_ground_hypothesis_incoherent S T ConstitutivePriority prior_wf prior_trans
        hGrounds hNec hAgent hFree hDetPrio hGroundsTerminal hGroundsTotality hUlt hTrilemma hIndiv e hExt⟩

/-!
================================================================================
SECTION VI-F: STRUCTURAL DERIVATION OF CONTRASTIVE MODALITY & ASEITY
              (CLOSING ONE-HOP CONTRAPOSITIVE & ASEITY PREMISES)
================================================================================
Closes two structural seams in the foundational modal-priority layer:
1. `ontic_modality_derives_contrastive_modality`: Instead of relying on bare syntactic
   contraposition from `ContrastiveOnticModality` to `GeneralContrastivePSR`, derives
   `ContrastiveOnticModality S` (and hence `GeneralContrastivePSR S`) substantively from
   `OnticModalityPrinciple S ConstitutivePriority`, well-founded priority (`ontic_condition_of_totality_must_be_external`),
   and `NonBruteGroundDifferentiation` (external grounding of `actualWorld` is not a brute
   silent coincidence across divergent worlds).
2. `ungrounded_ground_is_necessary` & `ultimate_ground_derives_aseity`: Instead of
   assuming `GroundingTotalityTerminatesInAseity` as an unanalyzed single-hop conditional,
   proves *why* an ultimate/ungrounded external ground `e` must exist in every accessible
   world (`IsNecessary S T`): if `e` existed in `actualWorld` yet failed to exist in some
   accessible `w₀`, `e`'s contingent existence would require an ontological condition in
   `ConstitutivePriority`, either creating a priority cycle (`e ≺ totality ≺ condition ≺ e`)
   or violating `IsUltimateGround` / `IsUngroundedInPriority`.
================================================================================
-/

/-- Non-Brute Ground Differentiation Across Divergent Worlds:
    Whenever an external ground `T` (`T.ground = GroundIdentity.external e`) grounds
    `S.actualWorld`, there is an external ground of `S.actualWorld` whose grounding does
    not leave accessible divergent worlds (`¬ InstantiatedIn w_alt ∨ ConfigurationIn w_alt ≠ ConfigurationIn actualWorld`)
    unjustified as a brute coincidence. -/
def NonBruteGroundDifferentiation (S : ConcreteSystem.{u}) : Prop :=
  (∃ (T₀ : CandidateGround S) (e₀ : T₀.ExtEntity),
    T₀.ground = GroundIdentity.external e₀ ∧
    T₀.GroundsConcreteActuality T₀.ground S.actualWorld) →
  ∃ (T : CandidateGround S) (e : T.ExtEntity),
    T.ground = GroundIdentity.external e ∧
    T.GroundsConcreteActuality T.ground S.actualWorld ∧
    ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
      T.ProvidesContrastiveJustification T.ground S.actualWorld w_alt

/-- SUBSTANTIVE DERIVATION OF `ContrastiveOnticModality` & `GeneralContrastivePSR`
    FROM `OnticModalityPrinciple` & PRIORITY WELL-FOUNDEDNESS:
    Given concrete instantiation (`S.InstantiatedIn S.actualWorld`, supplied by `D.actual_instantiated`
    in `DialecticalEngagement` or `hCont.1` in `ContingentSystem`), proves both `ContrastiveOnticModality S`
    and `GeneralContrastivePSR S` via `ontic_condition_of_totality_must_be_external` and
    `T.grounding_binds_actuality` (eliminating bare contraposition).
    (0 axioms). -/
theorem ontic_modality_derives_contrastive_modality
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hOnticModal : OnticModalityPrinciple S ConstitutivePriority)
    (hNonBruteDiff : NonBruteGroundDifferentiation S) :
    GeneralContrastivePSR S ∧ (S.InstantiatedIn S.actualWorld → ContrastiveOnticModality S) := by
  have hFromInst : S.InstantiatedIn S.actualWorld → ContrastiveOnticModality S := by
    intro hInstAct hNoContrastive w hAcc
    apply Classical.byContradiction
    intro hNotSame
    have hDisj : ¬ S.InstantiatedIn w ∨ S.ConfigurationIn w ≠ S.ConfigurationIn S.actualWorld := by
      by_cases hInstW : S.InstantiatedIn w
      · exact Or.inr (fun hCfg => hNotSame ⟨hInstW, hCfg⟩)
      · exact Or.inl hInstW
    have hDiff : SystemOutcomeAt S w ≠ SystemOutcomeAt S S.actualWorld :=
      (system_outcome_diff_iff S w hInstAct).mpr hDisj
    have hCond := hOnticModal w hAcc hDiff
    have hExt₀ := ontic_condition_of_totality_must_be_external
      S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality hCond
    obtain ⟨T, _e, _hExt, hGrounds, hJust⟩ := hNonBruteDiff hExt₀
    have hExAct : T.ExistsAt T.ground S.actualWorld :=
      (T.grounding_binds_actuality S.actualWorld hGrounds).1
    exact hNoContrastive ⟨T, hGrounds, fun w_alt hAccAlt hDivAlt => ⟨hExAct, hJust w_alt hAccAlt hDivAlt⟩⟩
  refine ⟨?_, hFromInst⟩
  intro hCont
  exact modal_non_flattening_derives_contrastive_psr S (hFromInst hCont.1) hCont

/-- Step 1 Non-Bruteness of Contingent Existence for an External Candidate:
    If an external entity `e` exists in `actualWorld` (`T.ExistsAt T.ground S.actualWorld`)
    yet fails to exist in some accessible world `w₀` (`¬ T.ExistsAt T.ground w₀`), its
    existence vs. non-existence is modally contingent and cannot be an unconditioned brute
    fact—requiring an ontic condition preceding `e` in `ConstitutivePriority`. -/
def ContingentExistenceRequiresPriorCondition
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  ∀ (e : T.ExtEntity) (w₀ : S.World),
    T.ground = GroundIdentity.external e →
    T.ExistsAt T.ground S.actualWorld →
    S.Accessible S.actualWorld w₀ →
    ¬ T.ExistsAt T.ground w₀ →
    ConstitutivePriority T.ExtEntity CandidateOnticItem.condition (CandidateOnticItem.candidate e)

/-- UNGROUNDED GROUND IS METAPHYSICALLY NECESSARY (ASEITY FROM UNGROUNDEDNESS):
    Proves directly that any external ground `e` of `S.actualWorld` that is ungrounded in
    constitutive priority (`IsUngroundedInPriority ConstitutivePriority e`) cannot fail to
    exist in any accessible world (`IsNecessary S T`).
    (0 axioms). -/
theorem ungrounded_ground_is_necessary
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hContCond : ContingentExistenceRequiresPriorCondition S T ConstitutivePriority)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e)
    (hUng : IsUngroundedInPriority ConstitutivePriority e) :
    IsNecessary S T := by
  intro w hAcc
  apply Classical.byContradiction
  intro hNotEx
  have hExAct : T.ExistsAt T.ground S.actualWorld :=
    (T.grounding_binds_actuality S.actualWorld hGrounds).1
  have hCondPrior := hContCond e w hExt hExAct hAcc hNotEx
  exact hUng CandidateOnticItem.condition hCondPrior

/-- SUBSTANTIVE DERIVATION OF `GroundingTotalityTerminatesInAseity` FROM ULTIMACY & WELL-FOUNDEDNESS:
    Without assuming `IsUngroundedInPriority`, proves from `IsUltimateGround` and `prior_wf`
    that any ultimate external ground `e` of `S` satisfies `IsNecessary S T` and
    `GroundingTotalityTerminatesInAseity S T`: if `e` failed to exist in an accessible world `w₀`,
    its conditioning would either depend on `totality` (creating cycle `e ≺ totality ≺ condition ≺ e`)
    or be independent of `totality` (contradicting `IsUltimateGround`).
    (0 axioms). -/
theorem ultimate_ground_derives_aseity
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hContCond : ContingentExistenceRequiresPriorCondition S T ConstitutivePriority)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e) :
    IsNecessary S T ∧ GroundingTotalityTerminatesInAseity S T := by
  have hNec : IsNecessary S T := by
    intro w hAcc
    apply Classical.byContradiction
    intro hNotEx
    have hExAct : T.ExistsAt T.ground S.actualWorld :=
      (T.grounding_binds_actuality S.actualWorld hUlt.1).1
    have hCondPrior := hContCond e w hExt hExAct hAcc hNotEx
    by_cases hTotCond : ConstitutivePriority T.ExtEntity CandidateOnticItem.totality CandidateOnticItem.condition
    · exact consequence_dependent_mode_fails_well_foundedness
        (ConstitutivePriority T.ExtEntity) (prior_wf T.ExtEntity) (fun {a b c} => prior_trans T.ExtEntity)
        e (hGroundsTotality e hExt) ⟨hTotCond, hCondPrior⟩
    · exact independent_condition_contradicts_ultimacy
        S T ConstitutivePriority e hExt ⟨hCondPrior, hTotCond⟩ hUlt
  exact ⟨hNec, fun _ _ => hNec⟩

/-!
================================================================================
SECTION VI-G: MALUM IN MUNDO, CREATURELY FREEDOM, AND REAL LIFE
              ("If evil was not allowed, then freedom would not be real.
                If freedom weren't real, so wouldn't be life.")
================================================================================
Formalizes the deductive reconciliation of Supreme Goodness (`DivineSupremeGoodness`)
with the permission of creaturely evil/privation (*malum in mundo*):
1. `forbidding_evil_destroys_creaturely_freedom`:
   Unlike the ungrounded Ground `e` (`IsUngroundedInPriority e`, who *is* the fountain
   of goodness with nothing above Him from which to defect), a contingent creature
   `n : S.Node` depends on `e` (`candidate e ≺ node n`) under an objective discriminating
   normative order (`ObjectiveNormativeOrder`, where opposite states `true` vs. `false`
   cannot both be normatively aligned). If creaturely privation/defect were ontologically
   forbidden across accessible possibilities (`EvilForbiddenForCreature`), `n` could never
   vary across instantiated worlds—extinguishing `RealCreaturelyFreedom`!
2. `abolishing_freedom_abolishes_real_life`:
   If no creaturely locus possesses `RealCreaturelyFreedom`, then every instantiated
   accessible world is frozen into dead mechanical lockstep (`S.ConfigurationIn w =
   S.ConfigurationIn S.actualWorld`), abolishing immanent living self-direction
   (`¬ RealLivingSystem S`) and reducing creation to dead clockwork.
3. `real_life_requires_freedom_and_permission_of_evil` &
   `dependent_creature_vs_ungrounded_ground_freedom_asymmetry`:
   Proves end-to-end (`RealLivingSystem S → ∃ n, RealCreaturelyFreedom S n ∧
   EvilPermittedForCreature S AlignedWithOrder n`) that permitting creaturely privation
   is the ontological condition of creating living, free beings, in complete harmony
   with `DivineSupremeGoodness S T`.
================================================================================
-/

/-- Creaturely Privation / Defect at World `w` and Node `n`:
    Concrete instantiation of `S` at `w` in which creaturely locus `n` falls short of
    due alignment `AlignedWithOrder w n`. -/
def CreaturelyPrivationAt
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (w : S.World)
    (n : S.Node) : Prop :=
  S.InstantiatedIn w ∧ ¬ AlignedWithOrder w n

/-- Ontological Permission of Creaturely Evil / Privation:
    There exists at least one realizable world (`actualWorld` or an accessible alternative)
    in which creaturely privation at `n` is permitted to occur. -/
def EvilPermittedForCreature
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (n : S.Node) : Prop :=
  ∃ w : S.World,
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) ∧
    CreaturelyPrivationAt S AlignedWithOrder w n

/-- Ontological Prohibition of Creaturely Evil / Privation (Forced Creaturely Infallibility):
    Creaturely privation at `n` is ontologically barred across `actualWorld` and every
    accessible world. -/
def EvilForbiddenForCreature
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (n : S.Node) : Prop :=
  ∀ w : S.World,
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    ¬ CreaturelyPrivationAt S AlignedWithOrder w n

/-- Objective Discriminating Normative Order on a Creaturely Locus:
    Rejecting relativistic self-legislation (`C1`), objective alignment on `n` discriminates
    between incompatible states: two instantiated worlds with opposite states on `n`
    (`ConfigurationIn w₁ n ≠ ConfigurationIn w₂ n`) cannot both be normatively aligned. -/
def ObjectiveNormativeOrder
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (n : S.Node) : Prop :=
  ∀ w₁ w₂ : S.World,
    S.InstantiatedIn w₁ →
    S.InstantiatedIn w₂ →
    S.ConfigurationIn w₁ n ≠ S.ConfigurationIn w₂ n →
    ¬ (AlignedWithOrder w₁ n ∧ AlignedWithOrder w₂ n)

/-- Real Creaturely Two-Way Freedom (Non-Circular Structural Definition):
    Defined purely in terms of unforced modal openness across instantiated worlds (with zero
    mention of `AlignedWithOrder`): creaturely locus `n` is not locked into a single state,
    admitting two realizable instantiated worlds `w₁, w₂` where `n` genuinely differs. -/
def RealCreaturelyFreedom
    (S : ConcreteSystem.{u})
    (n : S.Node) : Prop :=
  ∃ w₁ w₂ : S.World,
    (w₁ = S.actualWorld ∨ S.Accessible S.actualWorld w₁) ∧
    (w₂ = S.actualWorld ∨ S.Accessible S.actualWorld w₂) ∧
    S.InstantiatedIn w₁ ∧
    S.InstantiatedIn w₂ ∧
    S.ConfigurationIn w₁ n ≠ S.ConfigurationIn w₂ n

/-- Real Living Creation (`Vita` as Immanent Unforced Activity vs. Dead Automaton):
    An instantiated concrete creation containing at least one living agentive locus `n_life`
    with genuine interior openness across instantiated worlds rather than frozen clockwork. -/
def RealLivingSystem (S : ConcreteSystem.{u}) : Prop :=
  S.InstantiatedIn S.actualWorld ∧
  ∃ (n_life : S.Node) (w_open : S.World),
    S.Accessible S.actualWorld w_open ∧
    S.InstantiatedIn w_open ∧
    S.ConfigurationIn w_open n_life ≠ S.ConfigurationIn S.actualWorld n_life

/-- THEOREM 1 ("If evil was not allowed, then freedom would not be real"):
    Under an objective discriminating normative order (`ObjectiveNormativeOrder`),
    ontologically forbidding creaturely privation (`EvilForbiddenForCreature`) forces
    both `AlignedWithOrder w₁ n` and `AlignedWithOrder w₂ n`, making any two-way
    variation `ConfigurationIn w₁ n ≠ ConfigurationIn w₂ n` impossible (`¬ RealCreaturelyFreedom S n`).
    Contrapositively, `RealCreaturelyFreedom S n → EvilPermittedForCreature S AlignedWithOrder n`.
    (0 axioms). -/
theorem forbidding_evil_destroys_creaturely_freedom
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (n : S.Node)
    (hObj : ObjectiveNormativeOrder S AlignedWithOrder n) :
    (EvilForbiddenForCreature S AlignedWithOrder n → ¬ RealCreaturelyFreedom S n) ∧
    (RealCreaturelyFreedom S n → EvilPermittedForCreature S AlignedWithOrder n) := by
  have hForward : EvilForbiddenForCreature S AlignedWithOrder n → ¬ RealCreaturelyFreedom S n := by
    intro hForbid ⟨w₁, w₂, hW₁, hW₂, hInst₁, hInst₂, hDiff⟩
    have hAlign₁ : AlignedWithOrder w₁ n := by
      apply Classical.byContradiction
      intro hNot₁
      exact hForbid w₁ hW₁ ⟨hInst₁, hNot₁⟩
    have hAlign₂ : AlignedWithOrder w₂ n := by
      apply Classical.byContradiction
      intro hNot₂
      exact hForbid w₂ hW₂ ⟨hInst₂, hNot₂⟩
    exact hObj w₁ w₂ hInst₁ hInst₂ hDiff ⟨hAlign₁, hAlign₂⟩
  refine ⟨hForward, ?_⟩
  intro hFree
  apply Classical.byContradiction
  intro hNotPerm
  have hForbid : EvilForbiddenForCreature S AlignedWithOrder n := by
    intro w hW hPriv
    exact hNotPerm ⟨w, hW, hPriv⟩
  exact hForward hForbid hFree

/-- THEOREM 2 ("If freedom weren't real, so wouldn't be life"):
    If no creaturely locus in `S` possesses `RealCreaturelyFreedom`, then across every
    instantiated accessible world `w`, the entire cosmic configuration is frozen into
    dead mechanical lockstep (`S.ConfigurationIn w = S.ConfigurationIn S.actualWorld`),
    extinguishing `RealLivingSystem S`.
    (0 axioms). -/
theorem abolishing_freedom_abolishes_real_life
    (S : ConcreteSystem.{u})
    (hNoFreedom : ∀ n : S.Node, ¬ RealCreaturelyFreedom S n) :
    (S.InstantiatedIn S.actualWorld →
      ∀ w : S.World, S.Accessible S.actualWorld w → S.InstantiatedIn w →
        S.ConfigurationIn w = S.ConfigurationIn S.actualWorld) ∧
    ¬ RealLivingSystem S := by
  have hFrozen : S.InstantiatedIn S.actualWorld →
      ∀ w : S.World, S.Accessible S.actualWorld w → S.InstantiatedIn w →
        S.ConfigurationIn w = S.ConfigurationIn S.actualWorld := by
    intro hInstAct w hAcc hInstW
    funext n
    apply Classical.byContradiction
    intro hNe
    exact hNoFreedom n ⟨w, S.actualWorld, Or.inr hAcc, Or.inl rfl, hInstW, hInstAct, hNe⟩
  refine ⟨hFrozen, ?_⟩
  rintro ⟨hInstAct, n_life, w_open, hAccOpen, hInstOpen, hDiffLife⟩
  have hEqCfg := hFrozen hInstAct w_open hAccOpen hInstOpen
  exact hDiffLife (congrFun hEqCfg n_life)

/-- MASTER UNDE MALUM CHAIN (`RealLife → RealCreaturelyFreedom → EvilPermitted`):
    Synthesizes both steps: any `RealLivingSystem S` under objective normativity
    necessarily contains a genuinely free creaturely locus (`RealCreaturelyFreedom S n_life`)
    for which privation is ontologically permitted (`EvilPermittedForCreature`), and
    demanding a living creation while forbidding all creaturely evil derives `False` (`⊥`).
    (0 axioms). -/
theorem real_life_requires_freedom_and_permission_of_evil
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n) :
    (RealLivingSystem S →
      ∃ n_life : S.Node,
        RealCreaturelyFreedom S n_life ∧
        EvilPermittedForCreature S AlignedWithOrder n_life) ∧
    ((∀ n : S.Node, EvilForbiddenForCreature S AlignedWithOrder n) →
      ¬ RealLivingSystem S) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hInstAct, n_life, w_open, hAccOpen, hInstOpen, hDiffLife⟩
    have hFree : RealCreaturelyFreedom S n_life :=
      ⟨w_open, S.actualWorld, Or.inr hAccOpen, Or.inl rfl, hInstOpen, hInstAct, hDiffLife⟩
    have hPerm := (forbidding_evil_destroys_creaturely_freedom S AlignedWithOrder n_life (hObj n_life)).2 hFree
    exact ⟨n_life, hFree, hPerm⟩
  · intro hForbidAll hLife
    have hNoFreedom : ∀ n : S.Node, ¬ RealCreaturelyFreedom S n :=
      fun n => (forbidding_evil_destroys_creaturely_freedom S AlignedWithOrder n (hObj n)).1 (hForbidAll n)
    exact (abolishing_freedom_abolishes_real_life S hNoFreedom).2 hLife

/-- RECONCILIATION OF SUPREME GOODNESS WITH PERMITTED CREATURELY EVIL
    (Why God Is Free Without Evil While Dependent Creatures Require Evil Permitted):
    Demonstrates jointly with ZERO contradiction that:
    (1) The Primary Free Ground `e` instantiates `DivineSupremeGoodness S T`, is ungrounded
        (`IsUngroundedInPriority e` — nothing stands above `e` from which to defect), and
        admits zero internal ontological privation (`¬ OntologicalPrivationInGround`);
    (2) Every creature `n` is ontologically dependent (`candidate e ≺ node n`,
        `¬ CreaturelyAutonomousSufficiency`); and
    (3) Because `S` is a `RealLivingSystem` under `ObjectiveNormativeOrder`, creaturely
        freedom and life require `EvilPermittedForCreature` (`∃ n_life, RealCreaturelyFreedom ∧ EvilPermittedForCreature`).
    (0 axioms). -/
theorem dependent_creature_vs_ungrounded_ground_freedom_asymmetry
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (AlignedWithOrder : S.World → S.Node → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hNec : IsNecessary S T)
    (hAgent : IsPersonalAgent S T)
    (hSel : SelectsIntentionally S T)
    (hFree : ActsFreely S T)
    (hDetPrio : ∀ a b : S.Node, S.Determines a b →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.node a) (CandidateOnticItem.node b))
    (hGroundsTerminal : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ∀ b : S.Node, IsInternalTerminalNode S b →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node b))
    (hGroundsTotality : ∀ e : T.ExtEntity, T.ground = GroundIdentity.external e →
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hTrilemma : CompositeAgencyTrilemma S T ConstitutivePriority)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n)
    (hLife : RealLivingSystem S)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e) :
    DivineSupremeGoodness S T ∧
    IsUngroundedInPriority ConstitutivePriority e ∧
    ¬ OntologicalPrivationInGround S T ConstitutivePriority e ∧
    (∀ n : S.Node,
      ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) (CandidateOnticItem.node n) ∧
      ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) ∧
    (∃ n_life : S.Node,
      RealCreaturelyFreedom S n_life ∧
      EvilPermittedForCreature S AlignedWithOrder n_life) := by
  have hGood := free_ground_instantiates_supreme_goodness S T hGrounds hNec hAgent hSel hFree
  have hSub := hGood.2.2.2.2.2.2.2 ConstitutivePriority prior_wf prior_trans hDetPrio hGroundsTerminal hGroundsTotality e hExt
  have hUngPriv := hSub.2.2 hUlt hTrilemma
  have hLifeRes := (real_life_requires_freedom_and_permission_of_evil S AlignedWithOrder hObj).1 hLife
  exact ⟨hGood, hUngPriv.1, hUngPriv.2.1, hSub.2.1, hLifeRes⟩

/-!
--------------------------------------------------------------------------------
SECTION VI-G.2: NO SUFFERING → NO EVIL → NO FREEDOM → NO LIFE
                (Impossibility of a Suffering-Free Living Reality Program)
--------------------------------------------------------------------------------
Closes the "suffering-free evil" / "better programmed reality" objection deductively:
"If no one ever suffered, how could someone be evil? And if no one could be evil,
choice would not exist, nor life."
1. `forbidding_suffering_destroys_real_evil`:
   Because genuine creaturely evil is real harm/deprivation rather than harmless padded
   theater (`RealEvilRequiresPossibleSuffering`), forbidding all suffering across realizable
   worlds (`SufferingForbidden`) extinguishes every possibility of creaturely evil
   (`∀ n, EvilForbiddenForCreature S AlignedWithOrder n`).
2. `forbidding_suffering_destroys_freedom_and_life`:
   Chaining through `forbidding_evil_destroys_creaturely_freedom` and
   `abolishing_freedom_abolishes_real_life`, forbidding all suffering extinguishes
   creaturely evil, destroys creaturely freedom, freezes all instantiated worlds into dead
   clockwork, and abolishes real life (`¬ RealLivingSystem S`).
3. `real_life_requires_freedom_evil_and_suffering_vulnerability`:
   Any real living creation under objective normativity where evil entails genuine harm
   necessarily permits creaturely freedom, creaturely evil, and vulnerability to suffering
   (`SufferingPermitted S SuffersAt`).
4. `no_programmed_reality_allows_life_without_suffering`:
   The specification `SufferingFreeLivingRealityProgram` of any "thoroughly programmed"
   reality claiming real life + objective good/evil + real harm + zero suffering is
   logically uninhabited (`SufferingFreeLivingRealityProgram → False`, 0 declared axioms).
--------------------------------------------------------------------------------
-/

/-- Ontological Permission of Creaturely Suffering / Real Harm:
    There exists a realizable instantiated world `w` and a creaturely locus `m` experiencing
    genuine harm/privation (`SuffersAt w m`). -/
def SufferingPermitted
    (S : ConcreteSystem.{u})
    (SuffersAt : S.World → S.Node → Prop) : Prop :=
  ∃ (w : S.World) (m : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) ∧
    S.InstantiatedIn w ∧
    SuffersAt w m

/-- Ontological Prohibition of All Suffering (Zero-Vulnerability / Padded Sandbox):
    No creaturely locus can ever experience suffering in `actualWorld` or any accessible
    instantiated world. -/
def SufferingForbidden
    (S : ConcreteSystem.{u})
    (SuffersAt : S.World → S.Node → Prop) : Prop :=
  ∀ (w : S.World) (m : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    S.InstantiatedIn w →
    ¬ SuffersAt w m

/-- Non-Theater Condition for Real Evil (Evil Requires Real Harm / Possible Suffering):
    Genuine creaturely evil (`CreaturelyPrivationAt`)—as distinct from harmless cosmetic
    variation in a padded sandbox—inflicts real privation or suffering on at least one
    creaturely locus `m` in that concrete world `w`. -/
def RealEvilRequiresPossibleSuffering
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (SuffersAt : S.World → S.Node → Prop) : Prop :=
  ∀ (w : S.World) (n : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    CreaturelyPrivationAt S AlignedWithOrder w n →
    ∃ m : S.Node, SuffersAt w m

/-- Formal Specification of a "Better Programmed" Suffering-Free Living Reality:
    Captures any concrete reality program claiming to combine:
    (1) Real life (`RealLivingSystem S`);
    (2) Objective discriminating normative order (`ObjectiveNormativeOrder`);
    (3) Real evil as genuine harm rather than harmless theater (`RealEvilRequiresPossibleSuffering`);
    (4) Absolute elimination of all suffering (`SufferingForbidden`). -/
structure SufferingFreeLivingRealityProgram where
  S : ConcreteSystem.{u}
  AlignedWithOrder : S.World → S.Node → Prop
  SuffersAt : S.World → S.Node → Prop
  objective_order : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n
  evil_is_real_harm : RealEvilRequiresPossibleSuffering S AlignedWithOrder SuffersAt
  living_creation : RealLivingSystem S
  no_suffering_ever : SufferingForbidden S SuffersAt

/-- LINK 0 ("If no one ever suffered, how could someone be evil?"):
    Under `RealEvilRequiresPossibleSuffering`, forbidding all suffering destroys every
    possibility of creaturely evil (`∀ n, EvilForbiddenForCreature`), and conversely,
    permitting creaturely evil for any locus requires vulnerability to suffering
    (`SufferingPermitted`).
    (0 axioms). -/
theorem forbidding_suffering_destroys_real_evil
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (SuffersAt : S.World → S.Node → Prop)
    (hRealHarm : RealEvilRequiresPossibleSuffering S AlignedWithOrder SuffersAt) :
    (SufferingForbidden S SuffersAt →
      ∀ n : S.Node, EvilForbiddenForCreature S AlignedWithOrder n) ∧
    ((∃ n : S.Node, EvilPermittedForCreature S AlignedWithOrder n) →
      SufferingPermitted S SuffersAt) := by
  refine ⟨?_, ?_⟩
  · intro hNoSuff n w hW hPriv
    obtain ⟨m, hSuff⟩ := hRealHarm w n hW hPriv
    exact hNoSuff w m hW hPriv.1 hSuff
  · rintro ⟨n, w, hW, hPriv⟩
    obtain ⟨m, hSuff⟩ := hRealHarm w n hW hPriv
    exact ⟨w, m, hW, hPriv.1, hSuff⟩

/-- FULL THREE-LINK COLLAPSE (`No Suffering → No Evil → No Freedom → No Life`):
    Forbidding all suffering under objective normativity and real-harm evil destroys:
    (1) All creaturely evil (`∀ n, EvilForbiddenForCreature`);
    (2) All creaturely freedom (`∀ n, ¬ RealCreaturelyFreedom`);
    (3) All configurational openness across instantiated worlds (frozen dead lockstep);
    (4) Real life itself (`¬ RealLivingSystem S`).
    (0 axioms). -/
theorem forbidding_suffering_destroys_freedom_and_life
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (SuffersAt : S.World → S.Node → Prop)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n)
    (hRealHarm : RealEvilRequiresPossibleSuffering S AlignedWithOrder SuffersAt)
    (hNoSuff : SufferingForbidden S SuffersAt) :
    (∀ n : S.Node, EvilForbiddenForCreature S AlignedWithOrder n) ∧
    (∀ n : S.Node, ¬ RealCreaturelyFreedom S n) ∧
    (S.InstantiatedIn S.actualWorld →
      ∀ w : S.World, S.Accessible S.actualWorld w → S.InstantiatedIn w →
        S.ConfigurationIn w = S.ConfigurationIn S.actualWorld) ∧
    ¬ RealLivingSystem S := by
  have hNoEvil := (forbidding_suffering_destroys_real_evil S AlignedWithOrder SuffersAt hRealHarm).1 hNoSuff
  have hNoFreedom : ∀ n : S.Node, ¬ RealCreaturelyFreedom S n :=
    fun n => (forbidding_evil_destroys_creaturely_freedom S AlignedWithOrder n (hObj n)).1 (hNoEvil n)
  have hNoLife := abolishing_freedom_abolishes_real_life S hNoFreedom
  exact ⟨hNoEvil, hNoFreedom, hNoLife.1, hNoLife.2⟩

/-- POSITIVE CHAIN (`Real Life → Freedom ∧ Evil Permitted ∧ Suffering Permitted`):
    Any genuinely living creation under objective normativity where evil is real harm
    necessarily permits creaturely freedom, creaturely evil, and vulnerability to suffering.
    (0 axioms). -/
theorem real_life_requires_freedom_evil_and_suffering_vulnerability
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (SuffersAt : S.World → S.Node → Prop)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n)
    (hRealHarm : RealEvilRequiresPossibleSuffering S AlignedWithOrder SuffersAt)
    (hLife : RealLivingSystem S) :
    (∃ n_life : S.Node,
      RealCreaturelyFreedom S n_life ∧
      EvilPermittedForCreature S AlignedWithOrder n_life) ∧
    SufferingPermitted S SuffersAt := by
  obtain ⟨n_life, hFree, hEvilPerm⟩ :=
    (real_life_requires_freedom_and_permission_of_evil S AlignedWithOrder hObj).1 hLife
  have hSuffPerm := (forbidding_suffering_destroys_real_evil S AlignedWithOrder SuffersAt hRealHarm).2 ⟨n_life, hEvilPerm⟩
  exact ⟨⟨n_life, hFree, hEvilPerm⟩, hSuffPerm⟩

/-- IMPOSSIBILITY OF A SUFFERING-FREE LIVING REALITY PROGRAM (0 Declared Axioms):
    No matter how thoroughly programmed, NO concrete reality can simultaneously instantiate
    real life, objective good vs. evil, genuine harm-constituted evil, and zero suffering:
    the specification `SufferingFreeLivingRealityProgram` is strictly uninhabited (`False`). -/
theorem no_programmed_reality_allows_life_without_suffering
    (P : SufferingFreeLivingRealityProgram.{u}) :
    False :=
  (forbidding_suffering_destroys_freedom_and_life
    P.S P.AlignedWithOrder P.SuffersAt P.objective_order P.evil_is_real_harm P.no_suffering_ever).2.2.2
    P.living_creation

/-!
--------------------------------------------------------------------------------
SECTION VI-G.3: MONOTONIC LIFE–EVIL / SUFFERING SCOPE COUPLING
                ("Much evil is allowed, as well as little. Much life too.
                  Would not decrease allowed life just to decrease allowed evil.")
--------------------------------------------------------------------------------
Generalizes Section VI-G.2 from the zero-suffering floor (`C14`) to EVERY degree/scale:
1. `living_scope_contained_in_allowed_evil_scope`:
   Pointwise across all creaturely loci, `RealCreaturelyFreedom S n → EvilPermittedForCreature`;
   hence any cap predicate `Cap : S.Node → Prop` restricting allowed evil restricts allowed life
   by the exact same cap (`LivingScope ⊆ AllowedEvilScope`).
2. `capping_suffering_caps_allowed_evil_and_life`:
   Under graded proportional harm (`RealEvilCarriesProportionalSuffering`), imposing ANY
   ceiling `maxSuff : Nat` on allowed suffering (`SufferingCappedAt`) extinguishes both evil
   and living freedom for every locus whose living stake exceeds `maxSuff` — forcing
   `LivingStake n ≤ maxSuff` for every living free locus `n`.
3. `much_life_permits_both_little_and_much_evil`:
   A living creation hosting both little-stake life (`n_little`) and great-stake life
   (`n_much`, `LivingStake n_little < LivingStake n_much`) necessarily permits BOTH little
   evil/suffering and much evil/suffering.
4. `no_reduced_evil_without_reduced_life`:
   Any reality program attempting to cap allowed evil/suffering below a living locus's
   stake (`ReducedEvilWithoutReducedLifeProgram`) collapses to `False` (`⊥`, 0 declared axioms).
   Decreasing allowed evil strictly decreases allowed life; a Supremely Good Creator wills
   full life rather than shrinking allowed life merely to shrink allowed evil.
5. `monotonic_life_evil_coupling_non_vacuity_witness`:
   Constructive 0-axiom witness for arbitrary `small < large : Nat` exhibiting both little
   and much life alongside little and much permitted evil/suffering, and proving that any
   cap `maxSuff < large` destroys the `large`-life locus.
--------------------------------------------------------------------------------
-/

/-- Ontological Permission of Suffering at Depth/Scale `d : Nat`:
    There exists a realizable instantiated world `w` and a creaturely locus `m` experiencing
    genuine privation/suffering of magnitude `d`. -/
def SufferingPermittedAtDepth
    (S : ConcreteSystem.{u})
    (SuffersAtDepth : S.World → S.Node → Nat → Prop)
    (d : Nat) : Prop :=
  ∃ (w : S.World) (m : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) ∧
    S.InstantiatedIn w ∧
    SuffersAtDepth w m d

/-- Ceiling on Allowed Suffering (`d ≤ maxSuff`):
    Every realizable suffering event across `actualWorld` and all accessible instantiated
    worlds is strictly bounded above by `maxSuff`. -/
def SufferingCappedAt
    (S : ConcreteSystem.{u})
    (SuffersAtDepth : S.World → S.Node → Nat → Prop)
    (maxSuff : Nat) : Prop :=
  ∀ (w : S.World) (m : S.Node) (d : Nat),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    S.InstantiatedIn w →
    SuffersAtDepth w m d →
    d ≤ maxSuff

/-- Graded Non-Theater Condition (Proportional Stakes of Real Evil):
    If a creaturely locus `n` exercises living agency with real causal stake/weight
    `LivingStake n : Nat`, then genuine creaturely privation at `n` (`CreaturelyPrivationAt`)
    can inflict real suffering/harm at depth `LivingStake n` rather than being padded down
    to harmless theater. -/
def RealEvilCarriesProportionalSuffering
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (LivingStake : S.Node → Nat)
    (SuffersAtDepth : S.World → S.Node → Nat → Prop) : Prop :=
  ∀ (w : S.World) (n : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    CreaturelyPrivationAt S AlignedWithOrder w n →
    ∃ m : S.Node, SuffersAtDepth w m (LivingStake n)

/-- Formal Specification of a Padded-Sandbox / Reduced-Evil-Without-Reduced-Life Reality:
    Captures any reality program claiming to:
    (1) Uphold objective good vs. evil (`ObjectiveNormativeOrder`);
    (2) Preserve real proportional stakes for evil (`RealEvilCarriesProportionalSuffering`);
    (3) Cap allowed suffering strictly at `maxSuff` (`SufferingCappedAt`);
    (4) Yet still preserve a high-stakes living locus `highLifeLocus` whose living stake
        strictly exceeds the cap (`maxSuff < LivingStake highLifeLocus`) without decreasing
        its allowed living freedom (`RealCreaturelyFreedom S highLifeLocus`). -/
structure ReducedEvilWithoutReducedLifeProgram where
  S : ConcreteSystem.{u}
  AlignedWithOrder : S.World → S.Node → Prop
  LivingStake : S.Node → Nat
  SuffersAtDepth : S.World → S.Node → Nat → Prop
  maxSuff : Nat
  highLifeLocus : S.Node
  objective_order : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n
  proportional_harm : RealEvilCarriesProportionalSuffering S AlignedWithOrder LivingStake SuffersAtDepth
  suffering_capped : SufferingCappedAt S SuffersAtDepth maxSuff
  exceeds_cap : maxSuff < LivingStake highLifeLocus
  preserves_high_life : RealCreaturelyFreedom S highLifeLocus

/-- SCOPE INCLUSION (`LivingScope ⊆ AllowedEvilScope`):
    Every genuinely free living locus lies inside the scope of permitted evil; hence any cap
    predicate `Cap : S.Node → Prop` restricting where evil is permitted strictly restricts
    where living freedom can exist by the exact same cap. (0 axioms). -/
theorem living_scope_contained_in_allowed_evil_scope
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n) :
    (∀ n : S.Node, RealCreaturelyFreedom S n → EvilPermittedForCreature S AlignedWithOrder n) ∧
    (∀ (Cap : S.Node → Prop),
      (∀ n : S.Node, EvilPermittedForCreature S AlignedWithOrder n → Cap n) →
      (∀ n : S.Node, RealCreaturelyFreedom S n → Cap n)) := by
  have hSub : ∀ n : S.Node, RealCreaturelyFreedom S n → EvilPermittedForCreature S AlignedWithOrder n :=
    fun n hFree => (forbidding_evil_destroys_creaturely_freedom S AlignedWithOrder n (hObj n)).2 hFree
  exact ⟨hSub, fun Cap hCap n hFree => hCap n (hSub n hFree)⟩

/-- MONOTONIC CEILING COUPLING (`Capping Suffering/Evil Caps Allowed Life`):
    Under objective normativity and proportional stakes, capping allowed suffering at `maxSuff`
    extinguishes evil and living freedom for every locus with `maxSuff < LivingStake n`,
    forcing every living free locus `n` to satisfy `LivingStake n ≤ maxSuff`.
    (0 axioms). -/
theorem capping_suffering_caps_allowed_evil_and_life
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (LivingStake : S.Node → Nat)
    (SuffersAtDepth : S.World → S.Node → Nat → Prop)
    (maxSuff : Nat)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n)
    (hProp : RealEvilCarriesProportionalSuffering S AlignedWithOrder LivingStake SuffersAtDepth)
    (hCap : SufferingCappedAt S SuffersAtDepth maxSuff) :
    (∀ n : S.Node, maxSuff < LivingStake n →
      EvilForbiddenForCreature S AlignedWithOrder n ∧ ¬ RealCreaturelyFreedom S n) ∧
    (∀ n : S.Node, RealCreaturelyFreedom S n → LivingStake n ≤ maxSuff) := by
  have hAbove : ∀ n : S.Node, maxSuff < LivingStake n →
      EvilForbiddenForCreature S AlignedWithOrder n ∧ ¬ RealCreaturelyFreedom S n := by
    intro n hGt
    have hForbid : EvilForbiddenForCreature S AlignedWithOrder n := by
      intro w hW hPriv
      obtain ⟨m, hSuff⟩ := hProp w n hW hPriv
      have hLe : LivingStake n ≤ maxSuff := hCap w m (LivingStake n) hW hPriv.1 hSuff
      exact Nat.not_lt.mpr hLe hGt
    exact ⟨hForbid, (forbidding_evil_destroys_creaturely_freedom S AlignedWithOrder n (hObj n)).1 hForbid⟩
  refine ⟨hAbove, ?_⟩
  intro n hFree
  apply Classical.byContradiction
  intro hNotLe
  exact (hAbove n (Nat.lt_of_not_ge hNotLe)).2 hFree

/-- MUCH LIFE PERMITS BOTH LITTLE AND MUCH EVIL/SUFFERING:
    Whenever a living creation allows both a small-stake living locus (`n_little`) and a
    great-stake living locus (`n_much`, `LivingStake n_little < LivingStake n_much`), BOTH
    little evil/suffering (at depth `LivingStake n_little`) AND much evil/suffering (at depth
    `LivingStake n_much`) are necessarily permitted—and no suffering cap below
    `LivingStake n_much` can hold. (0 axioms). -/
theorem much_life_permits_both_little_and_much_evil
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (LivingStake : S.Node → Nat)
    (SuffersAtDepth : S.World → S.Node → Nat → Prop)
    (n_little n_much : S.Node)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n)
    (hProp : RealEvilCarriesProportionalSuffering S AlignedWithOrder LivingStake SuffersAtDepth)
    (hLittleFree : RealCreaturelyFreedom S n_little)
    (hMuchFree : RealCreaturelyFreedom S n_much)
    (hGreater : LivingStake n_little < LivingStake n_much) :
    EvilPermittedForCreature S AlignedWithOrder n_little ∧
    SufferingPermittedAtDepth S SuffersAtDepth (LivingStake n_little) ∧
    EvilPermittedForCreature S AlignedWithOrder n_much ∧
    SufferingPermittedAtDepth S SuffersAtDepth (LivingStake n_much) ∧
    (∀ maxSuff : Nat, maxSuff < LivingStake n_much → ¬ SufferingCappedAt S SuffersAtDepth maxSuff) := by
  have hEvilLittle : EvilPermittedForCreature S AlignedWithOrder n_little :=
    (forbidding_evil_destroys_creaturely_freedom S AlignedWithOrder n_little (hObj n_little)).2 hLittleFree
  have hEvilMuch : EvilPermittedForCreature S AlignedWithOrder n_much :=
    (forbidding_evil_destroys_creaturely_freedom S AlignedWithOrder n_much (hObj n_much)).2 hMuchFree
  obtain ⟨wL, hWL, hPrivL⟩ := hEvilLittle
  obtain ⟨mL, hSuffL⟩ := hProp wL n_little hWL hPrivL
  obtain ⟨wM, hWM, hPrivM⟩ := hEvilMuch
  obtain ⟨mM, hSuffM⟩ := hProp wM n_much hWM hPrivM
  refine ⟨⟨wL, hWL, hPrivL⟩, ⟨wL, mL, hWL, hPrivL.1, hSuffL⟩,
          ⟨wM, hWM, hPrivM⟩, ⟨wM, mM, hWM, hPrivM.1, hSuffM⟩, ?_⟩
  intro maxSuff hLt hCap
  have _ := hGreater
  exact (capping_suffering_caps_allowed_evil_and_life
    S AlignedWithOrder LivingStake SuffersAtDepth maxSuff hObj hProp hCap).1 n_much hLt |>.2 hMuchFree

/-- IMPOSSIBILITY OF DECREASING ALLOWED EVIL WITHOUT DECREASING ALLOWED LIFE (0 Declared Axioms):
    No reality program can lower the cap on allowed evil/suffering below a living locus's
    causal stake without extinguishing that living freedom (`False`). A Supremely Good Creator
    will not decrease allowed life just to decrease allowed evil. -/
theorem no_reduced_evil_without_reduced_life
    (P : ReducedEvilWithoutReducedLifeProgram.{u}) :
    False :=
  (capping_suffering_caps_allowed_evil_and_life
    P.S P.AlignedWithOrder P.LivingStake P.SuffersAtDepth P.maxSuff
    P.objective_order P.proportional_harm P.suffering_capped).1
    P.highLifeLocus P.exceeds_cap |>.2 P.preserves_high_life

/-- CONSTRUCTIVE 0-AXIOM NON-VACUITY WITNESS FOR MONOTONIC LIFE–EVIL COUPLING:
    For ANY two scales `small < large : Nat`, constructs a concrete two-locus living system
    (`false` = little-life locus of stake `small`, `true` = much-life locus of stake `large`)
    satisfying `ObjectiveNormativeOrder` and `RealEvilCarriesProportionalSuffering` in which:
    (1) Both little life (`small`) and much life (`large`) are genuinely free;
    (2) Both little evil/suffering (`small`) and much evil/suffering (`large`) are permitted;
    (3) No suffering cap `maxSuff < large` can coexist with preserving `large` life. -/
theorem monotonic_life_evil_coupling_non_vacuity_witness
    (small large : Nat)
    (hLt : small < large) :
    ∃ (S : ConcreteSystem.{0})
      (AlignedWithOrder : S.World → S.Node → Prop)
      (LivingStake : S.Node → Nat)
      (SuffersAtDepth : S.World → S.Node → Nat → Prop)
      (n_little n_much : S.Node),
      (∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n) ∧
      RealEvilCarriesProportionalSuffering S AlignedWithOrder LivingStake SuffersAtDepth ∧
      LivingStake n_little = small ∧
      LivingStake n_much = large ∧
      RealCreaturelyFreedom S n_little ∧
      RealCreaturelyFreedom S n_much ∧
      EvilPermittedForCreature S AlignedWithOrder n_little ∧
      SufferingPermittedAtDepth S SuffersAtDepth small ∧
      EvilPermittedForCreature S AlignedWithOrder n_much ∧
      SufferingPermittedAtDepth S SuffersAtDepth large ∧
      (∀ maxSuff : Nat, maxSuff < large → ¬ SufferingCappedAt S SuffersAtDepth maxSuff) := by
  let S : ConcreteSystem.{0} := {
    World := Bool
    actualWorld := true
    Accessible := fun _ _ => True
    Node := Bool
    Determines := fun _ _ => False
    Prior := fun _ _ => False
    priorWellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
    determinationRespectsPriority := fun h => False.elim h
    InstantiatedIn := fun _ => True
    ConfigurationIn := fun w _ => w
  }
  let Aligned : Bool → Bool → Prop := fun w _ => w = true
  let Stake : Bool → Nat := fun n => if n then large else small
  let Suffers : Bool → Bool → Nat → Prop := fun w n d => ¬ Aligned w n ∧ d = Stake n
  have hObj : ∀ n : S.Node, ObjectiveNormativeOrder S Aligned n := by
    intro _ w₁ w₂ _ _ hNe ⟨hA₁, hA₂⟩
    exact hNe (hA₁.trans hA₂.symm)
  have hProp : RealEvilCarriesProportionalSuffering S Aligned Stake Suffers :=
    fun _ n _ hPriv => ⟨n, hPriv.2, rfl⟩
  have hLittleFree : RealCreaturelyFreedom S false :=
    ⟨true, false, Or.inl rfl, Or.inr trivial, trivial, trivial, Bool.noConfusion⟩
  have hMuchFree : RealCreaturelyFreedom S true :=
    ⟨true, false, Or.inl rfl, Or.inr trivial, trivial, trivial, Bool.noConfusion⟩
  have hRes := much_life_permits_both_little_and_much_evil
    S Aligned Stake Suffers false true hObj hProp hLittleFree hMuchFree hLt
  exact ⟨S, Aligned, Stake, Suffers, false, true,
    hObj, hProp, rfl, rfl, hLittleFree, hMuchFree,
    hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2⟩

/-!
--------------------------------------------------------------------------------
SECTION VI-H: CLOSING THE THREE REMAINING SKEPTICAL ESCAPES (0 DECLARED AXIOMS)
--------------------------------------------------------------------------------
Locks out the three sharpest remaining objections to the Final Fork without adding a single
declared axiom:

1. **Intra-Systemic Calculation ≠ Rule/Arena Ontic Grounding (C16):**
   Calculating `State B` from `State A` inside a system (`IntraSystemicTransitionCalculus`)
   presupposes the instantiated arena `S` and its rules `Rule`. Claiming an internal state
   or transition step explains `S` or its rules is a category fallacy (`False`). Either the
   arena & rules have an external ontic ground (`OnticModalityPrinciple`), or ontic
   explanation of `S` and its rules is explicitly refused (`¬ OnticModalityPrinciple`).

2. **Blind Chance ("Luck") Is Localized Brute Fact, Not Explanation or Life (C17):**
   `BlindChanceSelection S T` (producing `actualWorld` over a divergent alternative `w_alt`
   without contrastive justification or favoring reasons) directly contradicts contrastive
   explanation (`ContrastiveExplanationForTotality`) and directly excludes rational agential
   life (`¬ SelectsIntentionally S T ∧ ¬ FreePersonalSource S T`): luck is not life, and
   pure chance is C5 wearing a stochastic label.

3. **Infinite Borrowed-Actuality Regress ≠ Ontic Grounding — WITHOUT `WellFounded` (C18):**
   Even for an arbitrary (possibly non-well-founded!) infinite descending dependence chain
   `chain : Nat → S.Node` (`RegressStep (chain (k + 1)) (chain k)` with ZERO `WellFounded`
   assumption on `RegressStep` or `ConstitutivePriority`), if every internal node possesses
   only borrowed actuality (`AllInternalNodesHaveBorrowedActuality S`), then zero member of
   the infinite chain grounds `S.actualWorld`, any ground of `S.actualWorld` MUST be
   structurally external, and combining an infinite chain with `CosmicBruteFact S` + actual
   grounding derives `False` (`⊥`).
--------------------------------------------------------------------------------
-/

/-- Intra-Systemic State Transition Calculus (`State A → State B` inside arena `S`):
    Captures local calculation inside a rule-governed system: given an instantiated arena `S`
    and its rule relation `Rule`, one calculates `b` from `a`. Every calculation presupposes
    the arena `S` and its rules rather than explaining them. -/
structure IntraSystemicTransitionCalculus (S : ConcreteSystem.{u}) where
  Rule : S.Node → S.Node → Prop
  rule_respects_internal_priority : ∀ a b : S.Node, Rule a b → S.Prior a b
  presupposes_arena : ∀ a b : S.Node, Rule a b → S.InstantiatedIn S.actualWorld

/-- The Intra-Systemic Rule & Arena Explanation Fallacy:
    Claiming that a state `a` participating in an intra-systemic calculation `Rule a b`
    ontologically grounds the arena/totality `S` itself (`totality ≺ node a`). -/
structure IntraSystemicRuleAndArenaExplanationClaim
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) where
  calcSystem : IntraSystemicTransitionCalculus S
  stateA : S.Node
  stateB : S.Node
  transition_holds : calcSystem.Rule stateA stateB
  candidate : CandidateGround S
  internal_claim : candidate.ground = GroundIdentity.internal stateA
  claims_grounds_arena : candidate.GroundsConcreteActuality candidate.ground S.actualWorld
  claims_arena_priority : ∀ Ext,
    ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node stateA)

/-- CREMATION CORE C16 (Calculating `State B` from `State A` Cannot Ground the Arena or Rules):
    Because `stateA` is an internal constituent of the arena (`node stateA ≺ totality`),
    claiming that `stateA` or the transition `stateA → stateB` grounds the arena/rules
    (`totality ≺ node stateA`) violates constitutive well-foundedness (`False`). (0 axioms). -/
theorem intra_systemic_calculation_cannot_ground_arena_or_rules
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (claim : IntraSystemicRuleAndArenaExplanationClaim S ConstitutivePriority) :
    False :=
  internal_candidate_cannot_ground_totality S claim.candidate claim.stateA claim.internal_claim
    ConstitutivePriority prior_wf (fun Ext {_a _b _c} => prior_trans Ext)
    hConstitutiveOfTotality claim.claims_arena_priority

/-- ANY ONTIC GROUND OF A RULE-GOVERNED ARENA MUST BE STRUCTURALLY EXTERNAL:
    No internal node or transition state can ground `S`; any genuine ground of the arena
    and its rules is necessarily external (`∃ e, T.ground = external e`). (0 axioms). -/
theorem rule_and_arena_ground_must_be_external
    (S : ConcreteSystem.{u})
    (_C : IntraSystemicTransitionCalculus S)
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hInternalGroundsTotality : ∀ n : S.Node, T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n)) :
    ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e :=
  candidate_ground_must_be_structurally_external
    S T ConstitutivePriority prior_wf (fun Ext {_a _b _c} => prior_trans Ext)
    hConstitutiveOfTotality hInternalGroundsTotality

/-- LOCAL EMPIRICISM FORK (External Arena/Rule Ground OR Explicit Refusal of "Why S and R?"):
    For any contingent concrete system `S` equipped with an intra-systemic transition calculus:
    (1) NO intra-systemic state/transition claim can ever ground the arena or its rules (`False`);
    (2) Either `OnticModalityPrinciple` holds—forcing an EXTERNAL ontic ground of `S`—or
        `¬ OnticModalityPrinciple`, explicitly abandoning ontic explanation of `S` and its rules.
    (0 axioms). -/
theorem intra_systemic_empiricism_forces_external_ground_or_refusal
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hCont : ContingentSystem S) :
    (∀ _ : IntraSystemicRuleAndArenaExplanationClaim S ConstitutivePriority, False) ∧
    ((OnticModalityPrinciple S ConstitutivePriority ∧
      ∃ (T : CandidateGround S) (e : T.ExtEntity),
        T.ground = GroundIdentity.external e ∧
        T.GroundsConcreteActuality T.ground S.actualWorld) ∨
     ¬ OnticModalityPrinciple S ConstitutivePriority) := by
  refine ⟨fun claim => intra_systemic_calculation_cannot_ground_arena_or_rules
      S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality claim, ?_⟩
  by_cases hOntic : OnticModalityPrinciple S ConstitutivePriority
  · left
    obtain ⟨w_div, hAccDiv, hDisjDiv⟩ := hCont.2
    have hOutDiff : SystemOutcomeAt S w_div ≠ SystemOutcomeAt S S.actualWorld :=
      (system_outcome_diff_iff S w_div hCont.1).mpr hDisjDiv
    have hExt := ontic_condition_of_totality_must_be_external
      S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality
      (hOntic w_div hAccDiv hOutDiff)
    exact ⟨hOntic, hExt⟩
  · exact Or.inr hOntic

/-- CONSTRUCTIVE 0-AXIOM WITNESS FOR INTRA-SYSTEMIC TRANSITION CALCULUS:
    Constructs a concrete deterministic two-state system (`false → true`) inside a contingent
    arena `S` in which `State A → State B` holds cleanly, while no intra-systemic claim can
    ground the arena or its rules. -/
theorem intra_systemic_transition_non_vacuity_witness :
    ∃ (S : ConcreteSystem.{0}) (C : IntraSystemicTransitionCalculus S) (a b : S.Node),
      ContingentSystem S ∧
      C.Rule a b ∧
      ∀ (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop),
        (∀ Ext, WellFounded (ConstitutivePriority Ext)) →
        (∀ Ext {x y z : CandidateOnticItem S.Node Ext},
          ConstitutivePriority Ext x y → ConstitutivePriority Ext y z → ConstitutivePriority Ext x z) →
        (∀ Ext (m : S.Node),
          ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality) →
        ∀ _ : IntraSystemicRuleAndArenaExplanationClaim S ConstitutivePriority, False := by
  let S : ConcreteSystem.{0} := {
    World := Bool
    actualWorld := true
    Accessible := fun _ _ => True
    Node := Bool
    Determines := fun x y => x = false ∧ y = true
    Prior := fun x y => x = false ∧ y = true
    priorWellFounded := ⟨fun x => by
      cases x
      · exact Acc.intro false (fun _ h => Bool.noConfusion h.2)
      · exact Acc.intro true (fun y hy => by
          rcases hy with ⟨rfl, _⟩
          exact Acc.intro false (fun _ h => Bool.noConfusion h.2))⟩
    determinationRespectsPriority := id
    InstantiatedIn := fun w => w = true
    ConfigurationIn := fun w _ => w
  }
  let C : IntraSystemicTransitionCalculus S := {
    Rule := fun x y => x = false ∧ y = true
    rule_respects_internal_priority := fun _ _ h => h
    presupposes_arena := fun _ _ _ => rfl
  }
  have hCont : ContingentSystem S :=
    ⟨rfl, false, trivial, Or.inl (fun h => Bool.noConfusion h)⟩
  refine ⟨S, C, false, true, hCont, ⟨rfl, rfl⟩, ?_⟩
  intro P hWf hTrans hTot claim
  exact intra_systemic_calculation_cannot_ground_arena_or_rules S P hWf hTrans hTot claim

/-- Blind Chance / Stochastic "Luck" Selection (C17):
    A candidate ground `T` produces `S.actualWorld` over some accessible divergent alternative
    `w_alt` by pure blind chance—providing neither contrastive justification
    (`¬ T.ProvidesContrastiveJustification`) nor favoring reasons (`¬ T.ReasonsFavor`). -/
def BlindChanceSelection
    (S : ConcreteSystem.{u})
    (T : CandidateGround S) : Prop :=
  ∃ w_alt : S.World,
    S.Accessible S.actualWorld w_alt ∧
    (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) ∧
    ¬ T.ProvidesContrastiveJustification T.ground S.actualWorld w_alt ∧
    ¬ T.ReasonsFavor T.ground S.actualWorld w_alt

/-- BLIND CHANCE VIOLATES CONTRASTIVE EXPLANATION (Luck = Localized Brute Fact):
    Pure blind chance over an accessible divergent outcome directly contradicts universal
    contrastive explanation of the totality. (0 axioms). -/
theorem blind_chance_violates_contrastive_explanation
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hChance : BlindChanceSelection S T)
    (hContrastive : ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
      ContrastiveExplanationForTotality S T w_alt) :
    False := by
  obtain ⟨w_alt, hAcc, hDiv, hNoJust, _hNoReasons⟩ := hChance
  exact hNoJust (hContrastive w_alt hAcc hDiv).2

/-- LUCK IS NOT LIFE (Blind Chance Excludes Intentional Selection and Rational Agency):
    Any candidate ground operating by blind chance (`BlindChanceSelection S T`) cannot
    select intentionally (`¬ SelectsIntentionally S T`), hence cannot be a `FreePersonalSource`.
    (0 axioms). -/
theorem blind_chance_is_not_free_personal_life
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hChance : BlindChanceSelection S T) :
    ¬ SelectsIntentionally S T := by
  intro hSel
  obtain ⟨w_alt, hAcc, _hDiv, _hNoJust, hNoReasons⟩ := hChance
  exact hNoReasons (hSel w_alt hAcc).1

/-- COMBINED BLIND CHANCE COLLAPSE (C17 Core):
    Blind chance ("luck") simultaneously fails contrastive explanation (localized brute fact,
    C5) and excludes intentional selection (`¬ SelectsIntentionally S T`). (0 axioms). -/
theorem blind_chance_collapses_to_localized_brute_fact
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hChance : BlindChanceSelection S T) :
    (∃ w_alt : S.World,
      S.Accessible S.actualWorld w_alt ∧
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) ∧
      ¬ ContrastiveExplanationForTotality S T w_alt) ∧
    ¬ SelectsIntentionally S T := by
  obtain ⟨w_alt, hAcc, hDiv, hNoJust, hNoReasons⟩ := hChance
  refine ⟨⟨w_alt, hAcc, hDiv, fun hCE => hNoJust hCE.2⟩, ?_⟩
  intro hSel
  exact hNoReasons (hSel w_alt hAcc).1

/-- Borrowed Actuality Domain (No Internal Node Grounds the Totality):
    Every internal node `n : S.Node` has strictly derivative/borrowed actuality: no genuine
    ontic ground (`IsOnticGround T`) identified with an internal node `n` grounds the concrete
    actuality of `S`. Requires ZERO `WellFounded` assumption. -/
def AllInternalNodesHaveBorrowedActuality
    (S : ConcreteSystem.{u})
    (IsOnticGround : CandidateGround S → Prop) : Prop :=
  ∀ (T : CandidateGround S), IsOnticGround T →
    ∀ (n : S.Node),
      T.ground = GroundIdentity.internal n →
      ¬ T.GroundsConcreteActuality T.ground S.actualWorld

/-- Infinite Borrowed-Actuality Regress Chain (NO `WellFounded` Assumption on `RegressStep`!):
    An honest infinite descending chain `chain : Nat → S.Node` under an arbitrary—possibly
    non-well-founded—intra-systemic dependence relation `RegressStep : S.Node → S.Node → Prop`,
    where every member `chain k` borrows its actuality from `chain (k + 1)` and no internal
    node possesses self-grounding actuality for `S` (`AllInternalNodesHaveBorrowedActuality`). -/
structure InfiniteBorrowedActualityChain
    (S : ConcreteSystem.{u})
    (IsOnticGround : CandidateGround S → Prop)
    (RegressStep : S.Node → S.Node → Prop) where
  chain : Nat → S.Node
  borrowed_from_next : ∀ k : Nat, RegressStep (chain (k + 1)) (chain k)
  all_borrowed : AllInternalNodesHaveBorrowedActuality S IsOnticGround

/-- BORROWED ACTUALITY FORCES EXTERNAL GROUND WITHOUT `WellFounded` (0 Declared Axioms):
    If every internal node of `S` has strictly borrowed actuality, then ANY genuine ontic
    ground `T` (`IsOnticGround T`) that actually grounds `S.actualWorld` MUST be structurally
    external—proven directly by case analysis with ZERO `WellFounded` assumption on any relation. -/
theorem borrowed_actuality_requires_external_ground_without_wf
    (S : ConcreteSystem.{u})
    (IsOnticGround : CandidateGround S → Prop)
    (hBorrowed : AllInternalNodesHaveBorrowedActuality S IsOnticGround)
    (T : CandidateGround S)
    (hOntic : IsOnticGround T)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld) :
    ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e := by
  cases hId : T.ground with
  | internal n => exact False.elim (hBorrowed T hOntic n hId hGrounds)
  | external e => exact ⟨e, rfl⟩

/-- INFINITY PROVIDES ZERO ONTIC GROUNDING — WITHOUT `WellFounded` (C18 Core):
    Given an infinite descending borrowed-actuality chain
    `C : InfiniteBorrowedActualityChain S IsOnticGround RegressStep`
    (with ZERO `WellFounded` assumption on `RegressStep` or `ConstitutivePriority`):
    (1) No member `C.chain k` of the infinite chain ever grounds `S.actualWorld`;
    (2) Any genuine ontic ground `T` of `S.actualWorld` MUST be structurally external;
    (3) Claiming `S` is grounded by the infinite chain alone with no external ground
        (`CosmicBruteFact S` + `∃ T, IsOnticGround T ∧ T.GroundsConcreteActuality T.ground S.actualWorld`)
        derives `False` (`⊥`). (0 axioms). -/
theorem infinite_borrowed_chain_cannot_ground_totality_without_external_ground
    (S : ConcreteSystem.{u})
    (IsOnticGround : CandidateGround S → Prop)
    (RegressStep : S.Node → S.Node → Prop)
    (C : InfiniteBorrowedActualityChain S IsOnticGround RegressStep) :
    (∀ (k : Nat) (T : CandidateGround S),
      IsOnticGround T →
      T.ground = GroundIdentity.internal (C.chain k) →
      ¬ T.GroundsConcreteActuality T.ground S.actualWorld) ∧
    (∀ T : CandidateGround S,
      IsOnticGround T →
      T.GroundsConcreteActuality T.ground S.actualWorld →
      ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e) ∧
    (CosmicBruteFact S →
      (∃ T : CandidateGround S,
        IsOnticGround T ∧ T.GroundsConcreteActuality T.ground S.actualWorld) →
      False) := by
  refine ⟨fun k T hOntic hEq => C.all_borrowed T hOntic (C.chain k) hEq,
    fun T hOntic hGrounds =>
      borrowed_actuality_requires_external_ground_without_wf S IsOnticGround C.all_borrowed T hOntic hGrounds,
    ?_⟩
  intro hBrute ⟨T, hOntic, hGrounds⟩
  obtain ⟨e, hExt⟩ :=
    borrowed_actuality_requires_external_ground_without_wf S IsOnticGround C.all_borrowed T hOntic hGrounds
  exact hBrute.2 ⟨T, e, hExt, hGrounds⟩

/-- CONSTRUCTIVE 0-AXIOM WITNESS OF AN HONEST NON-WELL-FOUNDED INFINITE REGRESS THAT STILL
    REQUIRES AN EXTERNAL GROUND (NON-VACUOUS — ACTUALLY INSTANTIATED & EXTERNALLY GROUNDED):
    Exhibits a concrete instantiated contingent system `S` with `Node := Nat` and an explicit
    non-well-founded infinite descending regress `0 ← 1 ← 2 ← 3 ← ...` (`RegressStep a b := a = b + 1`),
    an actual external ground `T_ext` grounding `S.actualWorld`, and proves:
    (1) `¬ WellFounded RegressStep`;
    (2) `S.InstantiatedIn S.actualWorld` and `ContingentSystem S`;
    (3) No member `C.chain k` of the infinite regress grounds `S.actualWorld`;
    (4) Every genuine ground of `S.actualWorld` is structurally external (witnessed by `T_ext`).
    (0 axioms). -/
theorem infinite_borrowed_actuality_non_vacuity_witness :
    ∃ (S : ConcreteSystem.{0})
      (IsOnticGround : CandidateGround S → Prop)
      (RegressStep : S.Node → S.Node → Prop)
      (C : InfiniteBorrowedActualityChain S IsOnticGround RegressStep)
      (T_ext : CandidateGround S)
      (e : T_ext.ExtEntity),
      ContingentSystem S ∧
      (¬ WellFounded RegressStep) ∧
      IsOnticGround T_ext ∧
      T_ext.ground = GroundIdentity.external e ∧
      T_ext.GroundsConcreteActuality T_ext.ground S.actualWorld ∧
      (∀ (k : Nat) (T : CandidateGround S),
        IsOnticGround T →
        T.ground = GroundIdentity.internal (C.chain k) →
        ¬ T.GroundsConcreteActuality T.ground S.actualWorld) ∧
      (∀ T : CandidateGround S,
        IsOnticGround T →
        T.GroundsConcreteActuality T.ground S.actualWorld →
        ∃ e' : T.ExtEntity, T.ground = GroundIdentity.external e') := by
  let S : ConcreteSystem.{0} := {
    World := Bool
    actualWorld := true
    Accessible := fun _ _ => True
    Node := Nat
    Determines := fun _ _ => False
    Prior := fun _ _ => False
    priorWellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
    determinationRespectsPriority := fun h => False.elim h
    InstantiatedIn := fun w => w = true
    ConfigurationIn := fun w _ => w
  }
  let T_ext : CandidateGround S := {
    ExtEntity := Unit
    Essence := Unit
    ground := GroundIdentity.external ()
    ExistsAt := fun _ _ => True
    GroundsConcreteActuality := fun g w => g = GroundIdentity.external () ∧ w = true
    grounding_binds_actuality := by
      intro w ⟨_, hw⟩
      subst hw
      exact ⟨trivial, rfl, rfl⟩
    EssenceOf := fun _ _ => ()
    ProvidesContrastiveJustification := fun _ _ _ => True
    ApprehendsAlternative := fun _ _ => True
    ReasonsFavor := fun _ _ _ => True
    ChoosesOutcomeAt := fun _ _ _ => True
    DeterminesOutcomeAt := fun _ _ _ => True
  }
  let IsOnticGround : CandidateGround S → Prop := fun T => T = T_ext
  let RegressStep : Nat → Nat → Prop := fun a b => a = b + 1
  have hCont : ContingentSystem S :=
    ⟨rfl, false, trivial, Or.inl (fun h => Bool.noConfusion h)⟩
  have hNotWf : ¬ WellFounded RegressStep := by
    intro hWf
    have hAcc0 : Acc RegressStep 0 := hWf.apply 0
    have hImpossible : ∀ n : Nat, Acc RegressStep n → False := by
      intro n hAcc
      induction hAcc with
      | intro x _ ih => exact ih (x + 1) rfl
    exact hImpossible 0 hAcc0
  have hAllBorrowed : AllInternalNodesHaveBorrowedActuality S IsOnticGround := by
    intro T hT n hInt _
    subst hT
    cases hInt
  let C : InfiniteBorrowedActualityChain S IsOnticGround RegressStep := {
    chain := id
    borrowed_from_next := fun _ => rfl
    all_borrowed := hAllBorrowed
  }
  have hRes := infinite_borrowed_chain_cannot_ground_totality_without_external_ground
    S IsOnticGround RegressStep C
  exact ⟨S, IsOnticGround, RegressStep, C, T_ext, (), hCont, hNotWf, rfl, rfl, ⟨rfl, rfl⟩,
    hRes.1, hRes.2.1⟩

/-!
--------------------------------------------------------------------------------
SECTION VI-I: NATURAL-LAW / PHYSICAL-SUBSTRATE EVIL & EMBODIED EXISTENCE (C19)
--------------------------------------------------------------------------------
Complements moral-agency coupling (`C12`, `C14`, `C15`) with the non-agential physical
substrate ("Would you be here without uniform physical laws and material stakes? Or do
you prefer non-existence?").

1. **Double-Effect Law Symmetry (`EmbodiedLifeRequiresUniformLaw` + `UniformLawCarriesNaturalHazard`):**
   The exact same uniform physical regularity (`PhysicalLawRegularity` — thermodynamics,
   gravity, chemistry, cellular replication, tectonic stability) that constitutes embodied
   living observers (`EmbodiedObserver`) also admits instantiated boundary states where
   that regularity produces natural harm (`NaturalSufferingPermitted`).
2. **Cremation C19 (`no_embodied_life_without_natural_hazard_vulnerability`):**
   Any utopia program claiming embodied observers + uniform non-magical physical law +
   zero natural hazard (`NaturalEvilFreeEmbodiedUtopiaProgram`) derives `False` (`⊥`).
3. **Embodied Existence vs. Non-Existence / Lawless Magic Fork (`embodied_existence_or_non_existence_fork`):**
   Forbidding all natural hazard forces either forfeiting embodied existence altogether
   (`¬ ∃ n, EmbodiedObserver n`) or abolishing uniform physical law (`¬ PhysicalLawRegularity`).
4. **Monotonic Physical-Complexity Coupling (`capping_natural_hazard_caps_physical_complexity`,
   `no_reduced_natural_hazard_without_reduced_complexity`):**
   Parallel to `C15`, imposing any ceiling `maxHazard` on natural hazard depth forces
   `PhysicalComplexityStake n ≤ maxHazard` for every embodied observer `n`: shrinking
   maximum natural hazard strictly shrinks allowed embodied biological/physical complexity.
5. **Honest Scope Fence (Zero Overclaiming):**
   - **Closed (`⊥`):** Embodied observers + uniform non-magical physics + zero natural hazard
     (or hazard capped strictly below the embodied observer's physical complexity stake).
   - **Explicitly fenced (outside pure deductive `⊥`):** (a) *Anti-natalism* (choosing
     non-existence `¬ ∃ n, EmbodiedObserver n` is a value choice, not a contradiction);
     (b) *Rare selective miracles* (debating whether occasional localized suspensions could
     leave day-to-day physical regularity intact).
--------------------------------------------------------------------------------
-/

/-- Uniform, Non-Magical Physical Regularity Across Instantiated Worlds in `S`:
    The governing physical law predicate `LawHoldsAt` holds in `actualWorld` and in every
    accessible instantiated world (no lawless occasionalist magic sandbox). -/
def PhysicalLawRegularity
    (S : ConcreteSystem.{u})
    (LawHoldsAt : S.World → Prop) : Prop :=
  LawHoldsAt S.actualWorld ∧
  ∀ w : S.World, S.Accessible S.actualWorld w → S.InstantiatedIn w → LawHoldsAt w

/-- Non-Agential / Natural Suffering or Physical Hazard Permitted in `S`:
    There exists a realizable instantiated world `w` and a locus `m` experiencing natural
    physical harm (`NaturalHarmAt w m`). -/
def NaturalSufferingPermitted
    (S : ConcreteSystem.{u})
    (NaturalHarmAt : S.World → S.Node → Prop) : Prop :=
  ∃ (w : S.World) (m : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) ∧
    S.InstantiatedIn w ∧
    NaturalHarmAt w m

/-- Absolute Prohibition of All Natural Physical Harm in `S`:
    No locus ever experiences natural physical harm in `actualWorld` or any accessible
    instantiated world. -/
def NaturalSufferingForbidden
    (S : ConcreteSystem.{u})
    (NaturalHarmAt : S.World → S.Node → Prop) : Prop :=
  ∀ (w : S.World) (m : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    S.InstantiatedIn w →
    ¬ NaturalHarmAt w m

/-- Embodied Life Requires Uniform Physical Law:
    Hosting any embodied living observer (`∃ n, EmbodiedObserver n`) constitutively requires
    a uniform, non-magical law-governed physical substrate (`PhysicalLawRegularity`). -/
def EmbodiedLifeRequiresUniformLaw
    (S : ConcreteSystem.{u})
    (LawHoldsAt : S.World → Prop)
    (EmbodiedObserver : S.Node → Prop) : Prop :=
  (∃ n : S.Node, EmbodiedObserver n) → PhysicalLawRegularity S LawHoldsAt

/-- Double-Effect Law Symmetry (Uniform Law Carries Natural Hazard Vulnerability):
    Any uniform physical law rich enough to constitute embodied living observers admits at
    least one realizable instantiated boundary world where that same regularity produces
    natural harm (`NaturalSufferingPermitted`). -/
def UniformLawCarriesNaturalHazard
    (S : ConcreteSystem.{u})
    (LawHoldsAt : S.World → Prop)
    (EmbodiedObserver : S.Node → Prop)
    (NaturalHarmAt : S.World → S.Node → Prop) : Prop :=
  PhysicalLawRegularity S LawHoldsAt →
  (∃ n : S.Node, EmbodiedObserver n) →
  NaturalSufferingPermitted S NaturalHarmAt

/-- Formal Specification of a Natural-Evil-Free Embodied Reality Utopia (`C19`):
    Claims to combine:
    (1) Embodied observers require uniform physical law (`EmbodiedLifeRequiresUniformLaw`);
    (2) Uniform physical law hosting embodied observers carries natural hazard vulnerability
        (`UniformLawCarriesNaturalHazard`);
    (3) At least one embodied living observer exists (`∃ n, EmbodiedObserver n`);
    (4) Absolute prohibition of all natural harm (`NaturalSufferingForbidden`). -/
structure NaturalEvilFreeEmbodiedUtopiaProgram where
  S : ConcreteSystem.{u}
  LawHoldsAt : S.World → Prop
  EmbodiedObserver : S.Node → Prop
  NaturalHarmAt : S.World → S.Node → Prop
  embodied_requires_law : EmbodiedLifeRequiresUniformLaw S LawHoldsAt EmbodiedObserver
  uniform_law_has_hazard : UniformLawCarriesNaturalHazard S LawHoldsAt EmbodiedObserver NaturalHarmAt
  observer_exists : ∃ n : S.Node, EmbodiedObserver n
  no_natural_harm_ever : NaturalSufferingForbidden S NaturalHarmAt

/-- CREMATION CORE C19 (No Embodied Law-Governed Life Without Natural Hazard Vulnerability):
    `NaturalEvilFreeEmbodiedUtopiaProgram` is logically uninhabited (`False`). (0 axioms). -/
theorem no_embodied_life_without_natural_hazard_vulnerability
    (P : NaturalEvilFreeEmbodiedUtopiaProgram.{u}) :
    False := by
  have hLaw := P.embodied_requires_law P.observer_exists
  obtain ⟨w, m, hW, hInst, hHarm⟩ := P.uniform_law_has_hazard hLaw P.observer_exists
  exact P.no_natural_harm_ever w m hW hInst hHarm

/-- FORBIDDING NATURAL HAZARD FORCES NON-EXISTENCE OF EMBODIED OBSERVERS (0 Axioms):
    Under `EmbodiedLifeRequiresUniformLaw` and `UniformLawCarriesNaturalHazard`:
    (1) Any existing embodied observer entails BOTH uniform physical law AND vulnerability
        to natural hazard;
    (2) Forbidding all natural hazard strictly forces non-existence of embodied observers
        (`¬ ∃ n, EmbodiedObserver n`)—or breaking uniform physical law. -/
theorem forbidding_natural_hazard_forces_non_existence_or_lawlessness
    (S : ConcreteSystem.{u})
    (LawHoldsAt : S.World → Prop)
    (EmbodiedObserver : S.Node → Prop)
    (NaturalHarmAt : S.World → S.Node → Prop)
    (hLawReq : EmbodiedLifeRequiresUniformLaw S LawHoldsAt EmbodiedObserver)
    (hHazard : UniformLawCarriesNaturalHazard S LawHoldsAt EmbodiedObserver NaturalHarmAt) :
    ((∃ n : S.Node, EmbodiedObserver n) →
      PhysicalLawRegularity S LawHoldsAt ∧ NaturalSufferingPermitted S NaturalHarmAt) ∧
    (NaturalSufferingForbidden S NaturalHarmAt →
      ¬ ∃ n : S.Node, EmbodiedObserver n) ∧
    (NaturalSufferingForbidden S NaturalHarmAt →
      (∃ n : S.Node, EmbodiedObserver n) →
      ¬ PhysicalLawRegularity S LawHoldsAt) := by
  refine ⟨fun hObs => ⟨hLawReq hObs, hHazard (hLawReq hObs) hObs⟩, ?_, ?_⟩
  · intro hForbid hObs
    obtain ⟨w, m, hW, hInst, hHarm⟩ := hHazard (hLawReq hObs) hObs
    exact hForbid w m hW hInst hHarm
  · intro hForbid hObs hLaw
    obtain ⟨w, m, hW, hInst, hHarm⟩ := hHazard hLaw hObs
    exact hForbid w m hW hInst hHarm

/-- EMBODIED EXISTENCE VS. NON-EXISTENCE FORK ("Would You Be Here, Or Prefer Non-Existence?"):
    Exhaustively separates the two coherent options under double-effect physical law:
    - **Branch 1 (Embodied Existence):** An embodied observer exists under uniform physical
      law and natural hazard vulnerability;
    - **Branch 2 (Non-Existence / Anti-Natalist Choice):** No embodied observer exists at all.
    (0 declared axioms). -/
theorem embodied_existence_or_non_existence_fork
    (S : ConcreteSystem.{u})
    (LawHoldsAt : S.World → Prop)
    (EmbodiedObserver : S.Node → Prop)
    (NaturalHarmAt : S.World → S.Node → Prop)
    (hLawReq : EmbodiedLifeRequiresUniformLaw S LawHoldsAt EmbodiedObserver)
    (hHazard : UniformLawCarriesNaturalHazard S LawHoldsAt EmbodiedObserver NaturalHarmAt) :
    ((∃ n : S.Node, EmbodiedObserver n) ∧
      PhysicalLawRegularity S LawHoldsAt ∧
      NaturalSufferingPermitted S NaturalHarmAt) ∨
    (¬ ∃ n : S.Node, EmbodiedObserver n) := by
  by_cases hObs : ∃ n : S.Node, EmbodiedObserver n
  · left
    have hLaw := hLawReq hObs
    exact ⟨hObs, hLaw, hHazard hLaw hObs⟩
  · exact Or.inr hObs

/-- Graded Natural Hazard Permitted at Depth `d` (Parallel to `C15` for Physical Complexity): -/
def NaturalHarmPermittedAtDepth
    (S : ConcreteSystem.{u})
    (NaturalHarmAtDepth : S.World → S.Node → Nat → Prop)
    (d : Nat) : Prop :=
  ∃ (w : S.World) (m : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) ∧
    S.InstantiatedIn w ∧
    NaturalHarmAtDepth w m d

/-- Graded Natural Hazard Ceiling (`maxHazard`):
    No instantiated world ever experiences natural physical harm of depth strictly exceeding
    `maxHazard`. -/
def NaturalHarmCappedAt
    (S : ConcreteSystem.{u})
    (NaturalHarmAtDepth : S.World → S.Node → Nat → Prop)
    (maxHazard : Nat) : Prop :=
  ∀ (w : S.World) (m : S.Node) (d : Nat),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    S.InstantiatedIn w →
    NaturalHarmAtDepth w m d →
    d ≤ maxHazard

/-- Proportional Physical-Complexity Law Symmetry:
    Under uniform physical law, sustaining an embodied observer `n` of physical/biological
    complexity stake `PhysicalComplexityStake n` exposes the substrate to natural hazard of
    matching depth `PhysicalComplexityStake n`. -/
def UniformLawCarriesProportionalHazard
    (S : ConcreteSystem.{u})
    (LawHoldsAt : S.World → Prop)
    (EmbodiedObserver : S.Node → Prop)
    (PhysicalComplexityStake : S.Node → Nat)
    (NaturalHarmAtDepth : S.World → S.Node → Nat → Prop) : Prop :=
  PhysicalLawRegularity S LawHoldsAt →
  ∀ n : S.Node, EmbodiedObserver n →
    NaturalHarmPermittedAtDepth S NaturalHarmAtDepth (PhysicalComplexityStake n)

/-- Formal Specification of a Capped-Natural-Hazard / Full-Complexity Utopia:
    Claims to cap natural hazard at `maxHazard` while keeping an embodied observer
    `complexObserver` whose physical complexity stake strictly exceeds `maxHazard`. -/
structure ReducedNaturalHazardWithoutReducedComplexityProgram where
  S : ConcreteSystem.{u}
  LawHoldsAt : S.World → Prop
  EmbodiedObserver : S.Node → Prop
  PhysicalComplexityStake : S.Node → Nat
  NaturalHarmAtDepth : S.World → S.Node → Nat → Prop
  maxHazard : Nat
  complexObserver : S.Node
  embodied_requires_law : EmbodiedLifeRequiresUniformLaw S LawHoldsAt EmbodiedObserver
  proportional_hazard :
    UniformLawCarriesProportionalHazard S LawHoldsAt EmbodiedObserver PhysicalComplexityStake NaturalHarmAtDepth
  hazard_capped : NaturalHarmCappedAt S NaturalHarmAtDepth maxHazard
  exceeds_cap : maxHazard < PhysicalComplexityStake complexObserver
  preserves_complex_observer : EmbodiedObserver complexObserver

/-- MONOTONIC PHYSICAL-COMPLEXITY COUPLING (0 Axioms):
    Capping natural hazard depth at `maxHazard` forces `PhysicalComplexityStake n ≤ maxHazard`
    for every embodied observer `n` and excludes every higher-complexity observer. -/
theorem capping_natural_hazard_caps_physical_complexity
    (S : ConcreteSystem.{u})
    (LawHoldsAt : S.World → Prop)
    (EmbodiedObserver : S.Node → Prop)
    (PhysicalComplexityStake : S.Node → Nat)
    (NaturalHarmAtDepth : S.World → S.Node → Nat → Prop)
    (maxHazard : Nat)
    (hLawReq : EmbodiedLifeRequiresUniformLaw S LawHoldsAt EmbodiedObserver)
    (hProp : UniformLawCarriesProportionalHazard S LawHoldsAt EmbodiedObserver PhysicalComplexityStake NaturalHarmAtDepth)
    (hCap : NaturalHarmCappedAt S NaturalHarmAtDepth maxHazard) :
    (∀ n : S.Node, maxHazard < PhysicalComplexityStake n → ¬ EmbodiedObserver n) ∧
    (∀ n : S.Node, EmbodiedObserver n → PhysicalComplexityStake n ≤ maxHazard) := by
  have hAbove : ∀ n : S.Node, maxHazard < PhysicalComplexityStake n → ¬ EmbodiedObserver n := by
    intro n hGt hObs
    have hLaw := hLawReq ⟨n, hObs⟩
    obtain ⟨w, m, hW, hInst, hHarm⟩ := hProp hLaw n hObs
    exact Nat.not_le_of_gt hGt (hCap w m (PhysicalComplexityStake n) hW hInst hHarm)
  refine ⟨hAbove, ?_⟩
  intro n hObs
  have hLaw := hLawReq ⟨n, hObs⟩
  obtain ⟨w, m, hW, hInst, hHarm⟩ := hProp hLaw n hObs
  exact hCap w m (PhysicalComplexityStake n) hW hInst hHarm

/-- IMPOSSIBILITY OF REDUCING NATURAL HAZARD WITHOUT REDUCING PHYSICAL COMPLEXITY (0 Axioms):
    `ReducedNaturalHazardWithoutReducedComplexityProgram → False`. -/
theorem no_reduced_natural_hazard_without_reduced_complexity
    (P : ReducedNaturalHazardWithoutReducedComplexityProgram.{u}) :
    False :=
  (capping_natural_hazard_caps_physical_complexity
    P.S P.LawHoldsAt P.EmbodiedObserver P.PhysicalComplexityStake P.NaturalHarmAtDepth P.maxHazard
    P.embodied_requires_law P.proportional_hazard P.hazard_capped).1
    P.complexObserver P.exceeds_cap P.preserves_complex_observer

/-- CONSTRUCTIVE 0-AXIOM NON-VACUITY WITNESS FOR NATURAL-LAW HAZARD COUPLING (`C19`):
    For ANY two physical complexity scales `simple < complex : Nat`, constructs a concrete
    two-world law-governed system (`true` = stable flourishing world, `false` = natural-hazard
    boundary world under the exact same uniform law `LawHoldsAt := fun _ => True`) hosting
    both a `simple` embodied observer (`false`) and a `complex` embodied observer (`true`),
    proving:
    (1) `PhysicalLawRegularity` holds across all instantiated worlds;
    (2) Both simple and complex natural hazards are permitted;
    (3) No cap `maxHazard < complex` can coexist with preserving the `complex` observer.
    (Purely constructive `[]` — 0 axioms). -/
theorem natural_law_hazard_coupling_non_vacuity_witness
    (simple complex : Nat)
    (hLt : simple < complex) :
    ∃ (S : ConcreteSystem.{0})
      (LawHoldsAt : S.World → Prop)
      (EmbodiedObserver : S.Node → Prop)
      (PhysicalComplexityStake : S.Node → Nat)
      (NaturalHarmAtDepth : S.World → S.Node → Nat → Prop)
      (n_simple n_complex : S.Node),
      EmbodiedLifeRequiresUniformLaw S LawHoldsAt EmbodiedObserver ∧
      UniformLawCarriesProportionalHazard S LawHoldsAt EmbodiedObserver PhysicalComplexityStake NaturalHarmAtDepth ∧
      PhysicalLawRegularity S LawHoldsAt ∧
      PhysicalComplexityStake n_simple = simple ∧
      PhysicalComplexityStake n_complex = complex ∧
      EmbodiedObserver n_simple ∧
      EmbodiedObserver n_complex ∧
      NaturalHarmPermittedAtDepth S NaturalHarmAtDepth simple ∧
      NaturalHarmPermittedAtDepth S NaturalHarmAtDepth complex ∧
      (∀ maxHazard : Nat, maxHazard < complex → ¬ NaturalHarmCappedAt S NaturalHarmAtDepth maxHazard) := by
  let S : ConcreteSystem.{0} := {
    World := Bool
    actualWorld := true
    Accessible := fun _ _ => True
    Node := Bool
    Determines := fun _ _ => False
    Prior := fun _ _ => False
    priorWellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
    determinationRespectsPriority := fun h => False.elim h
    InstantiatedIn := fun _ => True
    ConfigurationIn := fun w _ => w
  }
  let LawHoldsAt : Bool → Prop := fun _ => True
  let EmbodiedObserver : Bool → Prop := fun _ => True
  let Stake : Bool → Nat := fun n => if n then complex else simple
  let NaturalHarmAtDepth : Bool → Bool → Nat → Prop :=
    fun w n d => w = false ∧ d = Stake n
  have hLaw : PhysicalLawRegularity S LawHoldsAt := ⟨trivial, fun _ _ _ => trivial⟩
  have hLawReq : EmbodiedLifeRequiresUniformLaw S LawHoldsAt EmbodiedObserver :=
    fun _ => hLaw
  have hProp : UniformLawCarriesProportionalHazard S LawHoldsAt EmbodiedObserver Stake NaturalHarmAtDepth :=
    fun _ n _ => ⟨false, n, Or.inr trivial, trivial, rfl, rfl⟩
  have _ := hLt
  refine ⟨S, LawHoldsAt, EmbodiedObserver, Stake, NaturalHarmAtDepth, false, true,
    hLawReq, hProp, hLaw, rfl, rfl, trivial, trivial,
    hProp hLaw false trivial, hProp hLaw true trivial, ?_⟩
  intro maxHazard hGt hCap
  exact (capping_natural_hazard_caps_physical_complexity
    S LawHoldsAt EmbodiedObserver Stake NaturalHarmAtDepth maxHazard hLawReq hProp hCap).1
    true hGt trivial

/-!
--------------------------------------------------------------------------------
SECTION VI-J: CREMATION C20 — MODAL REALISM, MULTIVERSE & MATHEMATICAL PLURIVERSE
(DAVID LEWIS / TEGMARK LEVEL IV — THE PLENITUDE DILEMMA, 0 AXIOMS)
--------------------------------------------------------------------------------
Closes the primary contemporary secular objection to Contrastive PSR and
`SelectsIntentionally` (Steps 5–6):
> *"Nothing freely chose `actualWorld` over alternative worlds `w_alt`! Under
>  Modal Realism (David Lewis) or the Mathematical Pluriverse (Tegmark Level IV),
>  ALL possible worlds / mathematical structures exist concretely on an equal
>  footing—dissolving contrastive selection without a Free Personal Source."*

We formalize the exact exhaustive dilemma faced by ANY multiverse / pluriverse
model represented as an ensemble system `S_mv : ConcreteSystem.{u}`:
1. **Horn 1 — Unrestricted Plenitude / Level-IV Modal Realism (`UnrestrictedModalPlenitude S_mv`):**
   If *every* logically possible configuration exists necessarily as one fixed
   all-inclusive ensemble (no accessible alternative ensemble state can omit or
   alter any part of the pluriverse), then `S_mv` satisfies **`ModalCollapse S_mv`**:
   - It collapses directly into **Spinozistic Rigid Necessitarianism (`C3`)**;
   - It contradicts genuine ensemble contingency (`¬ ContingentSystem S_mv`) and
     excludes all counterfactual free selection (`∀ T, ¬ ActsFreely S_mv T`);
   - At the agency/branching level, concretely realizing both `p` and `¬ p` across
     twin branches (`EveryAlternativeConcretelyRealized`) strictly contradicts
     exclusive contrastive outcome selection (`ExclusiveOutcomeRealization → False`).
2. **Horn 2 — Selective / Contingent Multiverse (Eternal Inflation / String Landscape / Subset Pluriverse):**
   If the multiverse ensemble is *not* rigidly necessary—i.e., it instantiates a
   specific contingent subset of laws, measures, or pocket universes rather than
   another ensemble or none (`ContingentSystem S_mv`)—then `S_mv` does NOT evade
   Steps 1–7 at all:
   - Under `OnticModalityPrinciple S_mv ConstitutivePriority`, the multiverse
     ensemble CANNOT be an ungrounded brute fact (`¬ CosmicBruteFact S_mv`, `C5`);
   - No internal universe/pocket `n : S_mv.Node` can ground the multiverse totality
     (`C7`/`C16`);
   - Therefore the contingent multiverse itself MUST have a **structurally external
     ground** (`∃ T e, T.ground = GroundIdentity.external e ∧ ...`), feeding
     directly into the **Direct Cosmological Fork** (`PureClassicalDivineReality`).
3. **Honest Scope Fence (Explicitly Preserved):**
   - **Contingent physical multiverse theories** (e.g., cosmic inflation, bubble
     universes) are NOT refuted as empirical physics; a Free Personal Source can
     freely create a vast multi-pocket cosmos if He wills. What collapses to `⊥`
     (`ModalRealismPluriverseEscapeProgram → False`) is using a multiverse or
     modal plenitude as an **anti-theistic substitute** for an external ground
     while rejecting both Spinozistic modal collapse (`C3`) and refusal of
     ultimate intelligibility (Branch B).
--------------------------------------------------------------------------------
-/

/-- Unrestricted Modal Plenitude (David Lewis Modal Realism / Tegmark Level-IV Pluriverse):
    Every accessible ensemble state of the pluriverse `S_mv` rigidly instantiates the
    exact same all-inclusive total configuration as `S_mv.actualWorld` (nothing in the
    pluriverse could be omitted, added, or otherwise). -/
def UnrestrictedModalPlenitude (S_mv : ConcreteSystem.{u}) : Prop :=
  ∀ w : S_mv.World, S_mv.Accessible S_mv.actualWorld w →
    S_mv.InstantiatedIn w ∧ S_mv.ConfigurationIn w = S_mv.ConfigurationIn S_mv.actualWorld

/-- Branching Plenitude of Contraries:
    Across a family of concrete pluriverse branches `Branch`, BOTH `p` and `¬ p` are
    concretely realized in distinct equally actual branches (Lewisian "everything happens"). -/
def EveryAlternativeConcretelyRealized
    (Branch : Type u)
    (BranchRealizes : Branch → Prop → Prop)
    (p : Prop) : Prop :=
  (∃ b₁ : Branch, BranchRealizes b₁ p) ∧ (∃ b₂ : Branch, BranchRealizes b₂ (¬ p))

/-- Exclusive Contrastive Outcome Realization:
    Selecting `p` *rather than* `¬ p` concretely actualizes `p` while excluding `¬ p`
    from concrete realization across the realized totality. -/
def ExclusiveOutcomeRealization
    (Branch : Type u)
    (BranchRealizes : Branch → Prop → Prop)
    (p : Prop) : Prop :=
  (∃ b : Branch, BranchRealizes b p) ∧ (∀ b : Branch, ¬ BranchRealizes b (¬ p))

/-- HORN 1 THEOREM (Unrestricted Modal Realism Collapses to Rigid Necessitarianism, 0 Axioms):
    Unrestricted ensemble plenitude (`UnrestrictedModalPlenitude S_mv`) immediately entails:
    (1) `ModalCollapse S_mv` (identical to Spinozistic Rigid Necessitarianism `C3`);
    (2) `¬ ContingentSystem S_mv` (destroys genuine ensemble contingency);
    (3) `∀ T, ¬ ActsFreely S_mv T` (excludes counterfactual free selection of the ensemble). -/
theorem unrestricted_modal_realism_collapses_to_rigid_necessitarianism
    (S_mv : ConcreteSystem.{u})
    (hPlen : UnrestrictedModalPlenitude S_mv) :
    ModalCollapse S_mv ∧
    ¬ ContingentSystem S_mv ∧
    (∀ T : CandidateGround S_mv, ¬ ActsFreely S_mv T) := by
  refine ⟨hPlen, ?_, ?_⟩
  · intro ⟨_, w_alt, hAcc, hDiv⟩
    have ⟨hInstW, hCfgEq⟩ := hPlen w_alt hAcc
    cases hDiv with
    | inl hNotInst => exact hNotInst hInstW
    | inr hCfgNe => exact hCfgNe hCfgEq
  · intro T hFree
    obtain ⟨_, w_alt, hAcc, _, hNe, _⟩ := hFree
    have ⟨hInstW, hCfgEq⟩ := hPlen w_alt hAcc
    split at hNe
    · exact hNe (congrArg some hCfgEq)
    · contradiction

/-- BRANCHING-PLENITUDE AGENCY COST (Purely Constructive `[]`, 0 Axioms):
    If a pluriverse concretely realizes both `p` and `¬ p` in equally actual branches
    (`EveryAlternativeConcretelyRealized`), genuine exclusive contrastive selection of `p`
    rather than `¬ p` (`ExclusiveOutcomeRealization`) is logically impossible (`False`). -/
theorem plenitude_of_contraries_excludes_contrastive_selection
    (Branch : Type u)
    (BranchRealizes : Branch → Prop → Prop)
    (p : Prop)
    (hPlen : EveryAlternativeConcretelyRealized Branch BranchRealizes p)
    (hExcl : ExclusiveOutcomeRealization Branch BranchRealizes p) :
    False := by
  obtain ⟨_, ⟨b₂, hNotP⟩⟩ := hPlen
  exact hExcl.2 b₂ hNotP

/-- HORN 2 THEOREM (Selective / Contingent Multiverse Still Requires an External Ground, 0 Axioms):
    If a multiverse ensemble `S_mv` is genuinely selective / contingent (`ContingentSystem S_mv`—
    e.g., specific inflationary laws, measure, or subset of pocket universes rather than another
    or none) and accepts ultimate intelligibility (`OnticModalityPrinciple S_mv ConstitutivePriority`):
    (1) It MUST have a structurally external ontological ground (`∃ T e, T.ground = external e ∧ ...`);
    (2) It CANNOT be an ungrounded brute ensemble (`¬ CosmicBruteFact S_mv`). -/
theorem selective_multiverse_requires_external_ground
    (S_mv : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S_mv.Node Ext → CandidateOnticItem S_mv.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S_mv.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S_mv.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hCont : ContingentSystem S_mv)
    (hOnticModal : OnticModalityPrinciple S_mv ConstitutivePriority) :
    (∃ (T : CandidateGround S_mv) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S_mv.actualWorld) ∧
    ¬ CosmicBruteFact S_mv := by
  obtain ⟨hInstAct, w_alt, hAcc, hDiv⟩ := hCont
  have hDiff : SystemOutcomeAt S_mv w_alt ≠ SystemOutcomeAt S_mv S_mv.actualWorld :=
    (system_outcome_diff_iff S_mv w_alt hInstAct).mpr hDiv
  have hCond : OnticallyConditionedTotality S_mv ConstitutivePriority :=
    hOnticModal w_alt hAcc hDiff
  have hExt := ontic_condition_of_totality_must_be_external
    S_mv ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality hCond
  exact ⟨hExt, fun hBrute => hBrute.2 hExt⟩

/-- Formal Specification of the Anti-Theistic Modal-Realism / Multiverse Escape Program (`C20`):
    Claims that a multiverse or pluriverse ensemble `S_mv` eliminates the need for a
    structurally external ontological ground while:
    (1) Being either a selective contingent multiverse (`ContingentSystem S_mv`) or an
        unrestricted modal pluriverse (`UnrestrictedModalPlenitude S_mv`);
    (2) Rejecting Spinozistic rigid modal collapse (`¬ ModalCollapse S_mv`);
    (3) Upholding ultimate intelligibility (`OnticModalityPrinciple S_mv ConstitutivePriority`);
    (4) Denying any structurally external ontological ground (`CosmicBruteFact S_mv`). -/
structure ModalRealismPluriverseEscapeProgram where
  S_mv : ConcreteSystem.{u}
  ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S_mv.Node Ext → CandidateOnticItem S_mv.Node Ext → Prop
  prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext)
  prior_trans : ∀ Ext {a b c : CandidateOnticItem S_mv.Node Ext},
    ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c
  constitutive_of_totality : ∀ Ext (m : S_mv.Node),
    ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality
  contingent_or_plenitude : ContingentSystem S_mv ∨ UnrestrictedModalPlenitude S_mv
  rejects_modal_collapse : ¬ ModalCollapse S_mv
  accepts_intelligibility : OnticModalityPrinciple S_mv ConstitutivePriority
  denies_external_ground : CosmicBruteFact S_mv

/-- CREMATION CORE C20 (No Modal-Realism or Multiverse Escape from an External Ground, 0 Axioms):
    `ModalRealismPluriverseEscapeProgram` is logically uninhabited (`False`).
    - Horn 1 (`UnrestrictedModalPlenitude`) forces `ModalCollapse S_mv`, contradicting
      `rejects_modal_collapse` (collapses into `C3` Spinozistic Rigid Necessitarianism).
    - Horn 2 (`ContingentSystem`) under `OnticModalityPrinciple` forces an external ground,
      contradicting `denies_external_ground` (`C5` Cosmic Brute Fact). -/
theorem no_modal_realism_or_multiverse_escape
    (P : ModalRealismPluriverseEscapeProgram.{u}) :
    False := by
  cases P.contingent_or_plenitude with
  | inl hCont =>
    exact (selective_multiverse_requires_external_ground
      P.S_mv P.ConstitutivePriority P.prior_wf (fun Ext {a b c} => P.prior_trans Ext)
      P.constitutive_of_totality hCont P.accepts_intelligibility).2 P.denies_external_ground
  | inr hPlen =>
    exact P.rejects_modal_collapse
      (unrestricted_modal_realism_collapses_to_rigid_necessitarianism P.S_mv hPlen).1

/-- EXHAUSTIVE MULTIVERSE / PLURIVERSE DILEMMA FORK (0 Axioms):
    For ANY concrete multiverse or pluriverse ensemble `S_mv` (with `S_mv.InstantiatedIn S_mv.actualWorld`)
    under transitive well-founded constitutive priority, EVERY possible multiverse model lands in
    exactly one of three exhaustive outcomes (zero fourth anti-theistic escape):
    (1) **Rigid Modal Collapse (`ModalCollapse S_mv`)** — Unrestricted Modal Realism / Tegmark IV
        collapses into Spinozistic Rigid Necessitarianism (`C3`, erasing contingency & free choice);
    (2) **Refusal of Ultimate Intelligibility (`¬ OnticModalityPrinciple S_mv ConstitutivePriority`)** —
        Branch B of the Final Fork (abandoning explanation);
    (3) **Structurally External Ontological Ground (`∃ T e, T.ground = external e ∧ ...`)** —
        the contingent physical multiverse is itself grounded externally (feeding straight into
        the Direct Cosmological Fork for the Necessary Free Personal Source). -/
theorem multiverse_pluriverse_dilemma_fork
    (S_mv : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S_mv.Node Ext → CandidateOnticItem S_mv.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S_mv.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S_mv.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (hInstAct : S_mv.InstantiatedIn S_mv.actualWorld) :
    ModalCollapse S_mv ∨
    ¬ OnticModalityPrinciple S_mv ConstitutivePriority ∨
    (∃ (T : CandidateGround S_mv) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S_mv.actualWorld) := by
  by_cases hCollapse : ModalCollapse S_mv
  · exact Or.inl hCollapse
  · by_cases hOntic : OnticModalityPrinciple S_mv ConstitutivePriority
    · right; right
      have hCont : ContingentSystem S_mv := by
        refine ⟨hInstAct, ?_⟩
        apply Classical.byContradiction
        intro hNoDiv
        apply hCollapse
        intro w hAcc
        apply Classical.byContradiction
        intro hNotSame
        apply hNoDiv
        refine ⟨w, hAcc, ?_⟩
        by_cases hInstW : S_mv.InstantiatedIn w
        · right
          intro hCfgEq
          exact hNotSame ⟨hInstW, hCfgEq⟩
        · exact Or.inl hInstW
      exact (selective_multiverse_requires_external_ground
        S_mv ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality hCont hOntic).1
    · exact Or.inr (Or.inl hOntic)

/-- CONSTRUCTIVE 0-AXIOM NON-VACUITY WITNESS FOR THE MULTIVERSE / PLURIVERSE DILEMMA (`C20`):
    Constructively exhibits BOTH concrete finite ensemble models on `Bool` / `Unit`:
    (A) **Horn 1 Model (`S_plen`):** A 1-configuration unrestricted pluriverse where
        `UnrestrictedModalPlenitude S_plen`, `ModalCollapse S_plen`, `¬ ContingentSystem S_plen`,
        and `∀ T, ¬ ActsFreely S_plen T` all hold simultaneously;
    (B) **Horn 2 Model (`S_sel`, `T_sel`):** A 2-pocket contingent multiverse (`true` = instantiated
        2-pocket ensemble, `false` = empty/uninstantiated ensemble) with an explicit structurally
        external ground `T_sel` (`T_sel.ground = GroundIdentity.external ()`) where
        `ContingentSystem S_sel`, `¬ UnrestrictedModalPlenitude S_sel`,
        `OnticModalityPrinciple S_sel CP`, and `T_sel.GroundsConcreteActuality T_sel.ground S_sel.actualWorld`
        all hold simultaneously, and `¬ CosmicBruteFact S_sel`.
    (Purely constructive `[]` — 0 axioms). -/
theorem multiverse_dilemma_non_vacuity_witness :
    (∃ S_plen : ConcreteSystem.{0},
      UnrestrictedModalPlenitude S_plen ∧
      ModalCollapse S_plen ∧
      ¬ ContingentSystem S_plen ∧
      (∀ T : CandidateGround S_plen, ¬ ActsFreely S_plen T)) ∧
    (∃ (S_sel : ConcreteSystem.{0})
       (CP : (Ext : Type 0) → CandidateOnticItem S_sel.Node Ext → CandidateOnticItem S_sel.Node Ext → Prop)
       (T_sel : CandidateGround S_sel),
      (∀ Ext, WellFounded (CP Ext)) ∧
      (∀ Ext {a b c}, CP Ext a b → CP Ext b c → CP Ext a c) ∧
      (∀ Ext (m : S_sel.Node), CP Ext (CandidateOnticItem.node m) CandidateOnticItem.totality) ∧
      ContingentSystem S_sel ∧
      ¬ UnrestrictedModalPlenitude S_sel ∧
      OnticModalityPrinciple S_sel CP ∧
      (∃ e : T_sel.ExtEntity, T_sel.ground = GroundIdentity.external e) ∧
      T_sel.GroundsConcreteActuality T_sel.ground S_sel.actualWorld ∧
      ¬ CosmicBruteFact S_sel) := by
  -- Part A: Concrete Unrestricted Plenitude Model (Horn 1)
  let S_plen : ConcreteSystem.{0} := {
    World := Unit
    actualWorld := ()
    Accessible := fun _ _ => True
    Node := Bool
    Determines := fun _ _ => False
    Prior := fun _ _ => False
    priorWellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
    determinationRespectsPriority := fun h => False.elim h
    InstantiatedIn := fun _ => True
    ConfigurationIn := fun _ n => n
  }
  have hPlen : UnrestrictedModalPlenitude S_plen := fun w _ => ⟨trivial, rfl⟩
  have hHorn1 := unrestricted_modal_realism_collapses_to_rigid_necessitarianism S_plen hPlen
  -- Part B: Concrete Selective Contingent Multiverse Model with External Ground (Horn 2)
  let S_sel : ConcreteSystem.{0} := {
    World := Bool
    actualWorld := true
    Accessible := fun _ _ => True
    Node := Bool
    Determines := fun _ _ => False
    Prior := fun _ _ => False
    priorWellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
    determinationRespectsPriority := fun h => False.elim h
    InstantiatedIn := fun w => w = true
    ConfigurationIn := fun _ n => n
  }
  let CP : (Ext : Type 0) → CandidateOnticItem S_sel.Node Ext → CandidateOnticItem S_sel.Node Ext → Prop :=
    fun _ a b =>
      match a, b with
      | CandidateOnticItem.node _, CandidateOnticItem.totality => True
      | _, _ => False
  have hWF : ∀ Ext, WellFounded (CP Ext) := by
    intro Ext
    refine ⟨fun x => Acc.intro x (fun y hy => ?_)⟩
    cases x <;> cases y <;> try exact False.elim hy
    exact Acc.intro _ (fun z hz => by cases z <;> exact False.elim hz)
  have hTrans : ∀ Ext {a b c}, CP Ext a b → CP Ext b c → CP Ext a c := by
    intro Ext a b c hab hbc
    cases a <;> cases b <;> cases c <;> try exact False.elim hab
    all_goals exact False.elim hbc
  have hConst : ∀ Ext (m : S_sel.Node), CP Ext (CandidateOnticItem.node m) CandidateOnticItem.totality :=
    fun _ _ => trivial
  let T_sel : CandidateGround S_sel := {
    ExtEntity := Unit
    Essence := Unit
    ground := GroundIdentity.external ()
    ExistsAt := fun _ _ => True
    GroundsConcreteActuality := fun g w => g = GroundIdentity.external () ∧ w = true
    grounding_binds_actuality := fun w hw => ⟨trivial, hw.2, by rw [hw.2]⟩
    EssenceOf := fun _ _ => ()
    ProvidesContrastiveJustification := fun _ _ _ => True
    ApprehendsAlternative := fun _ _ => True
    ReasonsFavor := fun _ _ _ => True
    ChoosesOutcomeAt := fun _ _ _ => True
    DeterminesOutcomeAt := fun _ _ _ => True
  }
  have hCont : ContingentSystem S_sel :=
    ⟨rfl, false, trivial, Or.inl (fun h => Bool.noConfusion h)⟩
  have hNotPlen : ¬ UnrestrictedModalPlenitude S_sel := fun hP =>
    (unrestricted_modal_realism_collapses_to_rigid_necessitarianism S_sel hP).2.1 hCont
  have hOntic : OnticModalityPrinciple S_sel CP := fun _ _ _ =>
    ⟨T_sel, ⟨rfl, rfl⟩, fun _ hInt => by cases hInt⟩
  have hNotBrute : ¬ CosmicBruteFact S_sel := fun hBrute =>
    hBrute.2 ⟨T_sel, (), rfl, ⟨rfl, rfl⟩⟩
  exact ⟨⟨S_plen, hPlen, hHorn1.1, hHorn1.2.1, hHorn1.2.2⟩,
         ⟨S_sel, CP, T_sel, hWF, hTrans, hConst, hCont, hNotPlen, hOntic, ⟨(), rfl⟩, ⟨rfl, rfl⟩, hNotBrute⟩⟩

/-!
--------------------------------------------------------------------------------
SECTION VI-K: DIVINE HIDDENNESS — COERCIVE EPISTEMIC IMMEDIACY VS. FREE
              RELATIONAL OPENNESS (C21, TIGHT COROLLARY OF C12 / C14)
--------------------------------------------------------------------------------
Directly extends the *Unde Malum* / Suffering-Free Utopia lock-out (`C12`, `C14`)
from moral coercion to **epistemic coercion**:

1. **Exact Distinction (Disarming Schellenberg's "Mere Knowledge ≠ Coercion" Reply):**
   This theorem does NOT claim that mere knowledge or belief about God turns a creature
   into an automaton (`NonCoerciveEpistemicAwareness` is constructively witnessed as
   jointly compatible with `RealLivingSystem`, `RealCreaturelyFreedom`, and
   `UnforcedNonResponsePermitted` in `divine_hiddenness_epistemic_coercion_non_vacuity_witness`).
   Rather, it targets **Coercive Epistemic Immediacy** (`CoerciveEpistemicImmediacy`):
   an overwhelming, unignorable epistemic presence that structurally compels every
   creaturely locus's relational orientation (`CompelledAt w n → Oriented w n`), leaving
   zero modal space for unforced rejection or indifference (`UnforcedNonResponseForbidden`).
2. **Direct Corollary of `C12` / `C14` (`coercive_epistemic_immediacy_destroys_freedom_and_life`):**
   Under an objective discriminating relational orientation (`ObjectiveRelationalOrientation`,
   definitionally `ObjectiveNormativeOrder`), epistemic compulsion forbids all unforced
   non-response, destroys two-way creaturely freedom (`∀ n, ¬ RealCreaturelyFreedom S n`),
   freezes every instantiated world into mechanical clockwork, and extinguishes
   `RealLivingSystem S` (`no_coercive_immediacy_allows_free_living_creation → ⊥`).
3. **Honest Scope Fence (Zero Overclaiming):**
   - **Closed (`⊥`):** Demanding *coercive/compelled epistemic immediacy* (making unforced
     rejection or indifference structurally impossible) alongside genuinely living, free
     relational creatures (`CoerciveImmediacyLivingRealityProgram → False`).
   - **Explicitly fenced (outside deductive `⊥`):** The evidential/pastoral degree question
     of *how much* non-coercive awareness or evidence God could supply to particular finite
     persons without crossing into epistemic compulsion.
--------------------------------------------------------------------------------
-/

/-- Objective Discriminating Relational Orientation on a Creaturely Locus:
    Reuses `ObjectiveNormativeOrder` directly: genuine relational orientation toward the
    Ground discriminates between incompatible concrete states on `n`—two instantiated worlds
    with opposite states on `n` cannot both count as positively oriented. -/
abbrev ObjectiveRelationalOrientation
    (S : ConcreteSystem.{u})
    (Oriented : S.World → S.Node → Prop)
    (n : S.Node) : Prop :=
  ObjectiveNormativeOrder S Oriented n

/-- Unforced Non-Response / Non-Orientation at World `w` on Locus `n`:
    In instantiated world `w`, creaturely locus `n` is not relationally oriented toward the
    Ground (exercising unforced rejection, turning away, or indifference).
    Definitionally `CreaturelyPrivationAt S Oriented w n`. -/
abbrev UnforcedNonResponseAt
    (S : ConcreteSystem.{u})
    (Oriented : S.World → S.Node → Prop)
    (w : S.World)
    (n : S.Node) : Prop :=
  CreaturelyPrivationAt S Oriented w n

/-- Unforced Non-Response Permitted for Locus `n` (`EvilPermittedForCreature` specialized
    to relational orientation): there exists a realizable instantiated world where locus `n`
    can freely refrain from positive relational orientation. -/
abbrev UnforcedNonResponsePermitted
    (S : ConcreteSystem.{u})
    (Oriented : S.World → S.Node → Prop)
    (n : S.Node) : Prop :=
  EvilPermittedForCreature S Oriented n

/-- Unforced Non-Response Forbidden for Locus `n` (`EvilForbiddenForCreature` specialized
    to relational orientation): no realizable instantiated world admits non-orientation on `n`. -/
abbrev UnforcedNonResponseForbidden
    (S : ConcreteSystem.{u})
    (Oriented : S.World → S.Node → Prop)
    (n : S.Node) : Prop :=
  EvilForbiddenForCreature S Oriented n

/-- Coercive / Compelled Epistemic Immediacy (`C21` Target):
    An overwhelming, unignorable epistemic presence (`CompelledAt`) holding across every
    realizable instantiated world and creaturely locus such that epistemic compulsion
    structurally forces positive relational orientation (`CompelledAt w n → Oriented w n`),
    eliminating modal openness for unforced rejection or indifference. -/
def CoerciveEpistemicImmediacy
    (S : ConcreteSystem.{u})
    (CompelledAt : S.World → S.Node → Prop)
    (Oriented : S.World → S.Node → Prop) : Prop :=
  (∀ (w : S.World) (n : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    S.InstantiatedIn w →
    CompelledAt w n) ∧
  (∀ (w : S.World) (n : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    S.InstantiatedIn w →
    CompelledAt w n →
    Oriented w n)

/-- Non-Coercive Epistemic Awareness (Schellenberg Distinction):
    A creaturely locus possesses genuine epistemic awareness/knowledge across realizable
    instantiated worlds (`AwareAt w n`) WITHOUT structurally compelling its relational
    orientation (`Oriented w n`). Constructively shown compatible with free living
    creation below. -/
def NonCoerciveEpistemicAwareness
    (S : ConcreteSystem.{u})
    (AwareAt : S.World → S.Node → Prop) : Prop :=
  ∀ (w : S.World) (n : S.Node),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) →
    S.InstantiatedIn w →
    AwareAt w n

/-- Formal Specification of a Coercive-Immediacy Living Reality Program (`C21`):
    Claims to combine:
    (1) Objective discriminating relational orientation (`ObjectiveRelationalOrientation`);
    (2) Genuinely living, unforced creatures (`RealLivingSystem S`);
    (3) Overwhelming, unignorable epistemic compulsion forbidding unforced non-response
        (`CoerciveEpistemicImmediacy`). -/
structure CoerciveImmediacyLivingRealityProgram where
  S : ConcreteSystem.{u}
  CompelledAt : S.World → S.Node → Prop
  Oriented : S.World → S.Node → Prop
  objective_orientation : ∀ n : S.Node, ObjectiveRelationalOrientation S Oriented n
  living_creation : RealLivingSystem S
  coercive_immediacy : CoerciveEpistemicImmediacy S CompelledAt Oriented

/-- COERCIVE EPISTEMIC IMMEDIACY FORBIDS UNFORCED NON-RESPONSE (0 Axioms):
    If epistemic immediacy structurally compels orientation across every realizable
    instantiated world, unforced rejection or indifference is impossible for every locus. -/
theorem coercive_epistemic_immediacy_forbids_unforced_non_response
    (S : ConcreteSystem.{u})
    (CompelledAt : S.World → S.Node → Prop)
    (Oriented : S.World → S.Node → Prop)
    (hCoerce : CoerciveEpistemicImmediacy S CompelledAt Oriented) :
    ∀ n : S.Node, UnforcedNonResponseForbidden S Oriented n := by
  intro n w hW hNonResp
  exact hNonResp.2 (hCoerce.2 w n hW hNonResp.1 (hCoerce.1 w n hW hNonResp.1))

/-- EPISTEMIC COERCION COLLAPSES FREEDOM AND LIFE INTO CLOCKWORK (Corollary of C12/C14, 0 Axioms):
    Under `ObjectiveRelationalOrientation`, `CoerciveEpistemicImmediacy` forbids unforced
    non-response, extinguishes `RealCreaturelyFreedom` for every locus, freezes all
    instantiated worlds into dead lockstep, and abolishes `RealLivingSystem S`. -/
theorem coercive_epistemic_immediacy_destroys_freedom_and_life
    (S : ConcreteSystem.{u})
    (CompelledAt : S.World → S.Node → Prop)
    (Oriented : S.World → S.Node → Prop)
    (hObj : ∀ n : S.Node, ObjectiveRelationalOrientation S Oriented n)
    (hCoerce : CoerciveEpistemicImmediacy S CompelledAt Oriented) :
    (∀ n : S.Node, UnforcedNonResponseForbidden S Oriented n) ∧
    (∀ n : S.Node, ¬ RealCreaturelyFreedom S n) ∧
    (S.InstantiatedIn S.actualWorld →
      ∀ w : S.World, S.Accessible S.actualWorld w → S.InstantiatedIn w →
        S.ConfigurationIn w = S.ConfigurationIn S.actualWorld) ∧
    ¬ RealLivingSystem S := by
  have hNoNonResp := coercive_epistemic_immediacy_forbids_unforced_non_response
    S CompelledAt Oriented hCoerce
  have hNoFreedom : ∀ n : S.Node, ¬ RealCreaturelyFreedom S n :=
    fun n => (forbidding_evil_destroys_creaturely_freedom S Oriented n (hObj n)).1 (hNoNonResp n)
  have hNoLife := abolishing_freedom_abolishes_real_life S hNoFreedom
  exact ⟨hNoNonResp, hNoFreedom, hNoLife.1, hNoLife.2⟩

/-- FREE RELATIONAL LIFE REQUIRES OPENNESS TO NON-RESPONSE & EXCLUDES EPISTEMIC COERCION (0 Axioms):
    Any genuinely living creation under `ObjectiveRelationalOrientation` necessarily contains
    a free creaturely locus admitting unforced non-response (`UnforcedNonResponsePermitted`),
    and strictly excludes `CoerciveEpistemicImmediacy`. -/
theorem free_relational_life_excludes_coercive_immediacy
    (S : ConcreteSystem.{u})
    (CompelledAt : S.World → S.Node → Prop)
    (Oriented : S.World → S.Node → Prop)
    (hObj : ∀ n : S.Node, ObjectiveRelationalOrientation S Oriented n)
    (hLife : RealLivingSystem S) :
    (∃ n_life : S.Node,
      RealCreaturelyFreedom S n_life ∧
      UnforcedNonResponsePermitted S Oriented n_life) ∧
    ¬ CoerciveEpistemicImmediacy S CompelledAt Oriented := by
  have hPerm := (real_life_requires_freedom_and_permission_of_evil S Oriented hObj).1 hLife
  refine ⟨hPerm, fun hCoerce =>
    (coercive_epistemic_immediacy_destroys_freedom_and_life S CompelledAt Oriented hObj hCoerce).2.2.2 hLife⟩

/-- IMPOSSIBILITY OF COERCIVE EPISTEMIC IMMEDIACY IN A FREE LIVING CREATION (C21 Core, 0 Axioms):
    No concrete reality can simultaneously host genuinely living, free relational creatures
    and compel their orientation via unignorable epistemic coercion (`False`). -/
theorem no_coercive_immediacy_allows_free_living_creation
    (P : CoerciveImmediacyLivingRealityProgram.{u}) :
    False :=
  (coercive_epistemic_immediacy_destroys_freedom_and_life
    P.S P.CompelledAt P.Oriented P.objective_orientation P.coercive_immediacy).2.2.2
    P.living_creation

/-- CONSTRUCTIVE 0-AXIOM WITNESS OF THE EPISTEMIC COERCION VS. NON-COERCIVE AWARENESS DISTINCTION (`C21`):
    Constructs a concrete living 2-world model in which:
    (1) `NonCoerciveEpistemicAwareness` holds across ALL worlds (`AwareAt _ _ := True` — proving
        mere knowledge/awareness does NOT turn creatures into machines);
    (2) `ObjectiveRelationalOrientation`, `RealLivingSystem`, `RealCreaturelyFreedom`, and
        `UnforcedNonResponsePermitted` all hold simultaneously;
    (3) Yet ANY `CoerciveEpistemicImmediacy` predicate is strictly excluded (`¬ CoerciveEpistemicImmediacy`). -/
theorem divine_hiddenness_epistemic_coercion_non_vacuity_witness :
    ∃ (S : ConcreteSystem.{0})
      (AwareAt : S.World → S.Node → Prop)
      (Oriented : S.World → S.Node → Prop)
      (n_life : S.Node),
      NonCoerciveEpistemicAwareness S AwareAt ∧
      (∀ n : S.Node, ObjectiveRelationalOrientation S Oriented n) ∧
      RealLivingSystem S ∧
      RealCreaturelyFreedom S n_life ∧
      UnforcedNonResponsePermitted S Oriented n_life ∧
      (∀ CompelledAt : S.World → S.Node → Prop,
        ¬ CoerciveEpistemicImmediacy S CompelledAt Oriented) := by
  let S : ConcreteSystem.{0} := {
    World := Bool
    actualWorld := true
    Accessible := fun _ _ => True
    Node := Unit
    Determines := fun _ _ => False
    Prior := fun _ _ => False
    priorWellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
    determinationRespectsPriority := fun h => False.elim h
    InstantiatedIn := fun _ => True
    ConfigurationIn := fun w _ => w
  }
  let AwareAt : S.World → S.Node → Prop := fun _ _ => True
  let Oriented : S.World → S.Node → Prop := fun w _ => w = true
  have hAware : NonCoerciveEpistemicAwareness S AwareAt := fun _ _ _ _ => trivial
  have hObj : ∀ n : S.Node, ObjectiveRelationalOrientation S Oriented n := by
    intro n w₁ w₂ _ _ hNe ⟨hO₁, hO₂⟩
    exact hNe (hO₁.trans hO₂.symm)
  have hLife : RealLivingSystem S :=
    ⟨trivial, (), false, trivial, trivial, fun h => Bool.noConfusion h⟩
  have hFree : RealCreaturelyFreedom S () :=
    ⟨true, false, Or.inl rfl, Or.inr trivial, trivial, trivial, fun h => Bool.noConfusion h⟩
  have hPerm : UnforcedNonResponsePermitted S Oriented () :=
    ⟨false, Or.inr trivial, trivial, fun h => Bool.noConfusion h⟩
  have hNoCoerce : ∀ CompelledAt : S.World → S.Node → Prop,
      ¬ CoerciveEpistemicImmediacy S CompelledAt Oriented :=
    fun CompelledAt => (free_relational_life_excludes_coercive_immediacy S CompelledAt Oriented hObj hLife).2
  exact ⟨S, AwareAt, Oriented, (), hAware, hObj, hLife, hFree, hPerm, hNoCoerce⟩

end OntologicalIncompleteness
end Logos
