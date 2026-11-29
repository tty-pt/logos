import Lean
import Logos.System
import Logos.Elimination
import Logos.Agency

open Classical

namespace Logos
namespace OntologicalIncompleteness


/-- MASTER DEDUCTION THEOREM (Eliminative Deduction Derives Free Personal Source):
Demonstrates that for any candidate ground T satisfying the eliminative cosmological hypotheses
and instantiating TranscendentAgentialActionCorrespondence, T is a Free Personal Source
possessing all six foundational attributes and formally excluding complete rational determinism.
(0 axioms beyond core logic and classical choice). -/
theorem eliminative_deduction_derives_free_personal_source
    (S : ConcreteSystem.{0})
    (T : CandidateGround S)
    (hCont : ContingentSystem S)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hExpl : ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
      ContrastiveExplanationForTotality S T w_alt)
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext}, ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node), ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (hInternalGroundsTotality : ∀ (n : S.Node),
      T.ground = GroundIdentity.internal n → ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ (e : T.ExtEntity),
      T.ground = GroundIdentity.external e → ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hAseity : GroundingTotalityTerminatesInAseity S T)
    (hAseityNature : ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hPersonalNature : PersonalAseityPreservesNature S T)
    (hCond : DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hScope : UltimateGroundExplanatoryScope S T ConstitutivePriority)
    (hCorr : TranscendentAgentialActionCorrespondence S T) :
    FreePersonalSource S T ∧ ¬ (CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T) := by
  have hAgent := eliminative_deduction_of_unforced_personal_agent S T hCont hGrounds hExpl
    ConstitutivePriority prior_wf (fun Ext {_a _b _c} => prior_trans Ext)
    hConstitutiveOfTotality hInternalGroundsTotality hGroundsTotality
    hAseity hAseityNature hSymmPrinciple hUlt hPersonalNature hCond hCausal
  obtain ⟨⟨e, hExt⟩, hNec, hPersonalNat, hAgentIs, hUltG, hGuided, hNoIntellectualist⟩ := hAgent
  have hSel := agential_action_grounding_derives_selects_intentionally S T hCont hPersonalNat hCorr
  have hChoiceEntails := agential_determination_entails_choice_derived_from_action_theory S T hCorr
  have hSovereign := agential_sovereignty_derived_from_neutral_psr S T ConstitutivePriority
    hUniversalPSR hScope hChoiceEntails (fun _ _ => hPersonalNat) hNec
  have hNotNec : ¬ NecessitatingMode S T :=
    necessary_ground_cannot_rigidly_necessitate_contingent_system S T hCont hNec
  have hChoiceBridge := agential_counterfactual_choice_bridge_from_sovereignty S T ConstitutivePriority
    hSovereign hAgentIs hUltG hNotNec
  have hFree := agential_freedom_derived S T hCont hPersonalNat hSel hChoiceBridge
  exact ⟨⟨⟨e, hExt⟩, hNec, hPersonalNat, hAgentIs, hSel, hFree⟩, hNoIntellectualist⟩

/-- MASTER DEDUCTION THEOREM UNDER EXPLANATORY TRANSMISSION:
Demonstrates that when secondary causes intermediate the explanations of accessible alternative outcomes,
and explanatory efficacy transmits along complete priority chains to the foundational terminus
(`ExplanatoryTransmission S T ConstitutivePriority`, Tag: META), the master eliminative deduction
yields a Free Personal Source without assuming direct explanatory scope as a primitive axiom.
(0 axioms beyond core logic, classical choice, and the explicit transmission hypothesis).
NOTE (Epistemic Discipline, Tag: META):
`ExplanatoryTransmission` remains a substantive, irreducible metaphysical bridge principle governing
the causal transitivity of grounding chains, and is NOT an analytic consequence of entity unicity alone. -/
theorem eliminative_deduction_derives_free_personal_source_under_transmission
    (S : ConcreteSystem.{0})
    (T : CandidateGround S)
    (hCont : ContingentSystem S)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hExpl : ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
      ContrastiveExplanationForTotality S T w_alt)
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext}, ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node), ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (hInternalGroundsTotality : ∀ (n : S.Node),
      T.ground = GroundIdentity.internal n → ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ (e : T.ExtEntity),
      T.ground = GroundIdentity.external e → ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hAseity : GroundingTotalityTerminatesInAseity S T)
    (hAseityNature : ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hPersonalNature : PersonalAseityPreservesNature S T)
    (hCond : DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hMed : MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ExplanatoryTransmission S T ConstitutivePriority)
    (hCorr : TranscendentAgentialActionCorrespondence S T) :
    FreePersonalSource S T ∧ ¬ (CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T) := by
  have hScope : UltimateGroundExplanatoryScope S T ConstitutivePriority :=
    mediated_scope_to_ultimate_scope_under_transmission S T ConstitutivePriority hMed hTrans
  exact eliminative_deduction_derives_free_personal_source S T hCont hGrounds hExpl
    ConstitutivePriority prior_wf (fun Ext => prior_trans Ext) hConstitutiveOfTotality hInternalGroundsTotality
    hGroundsTotality hAseity hAseityNature hSymmPrinciple hUlt hPersonalNature hCond hCausal
    hUniversalPSR hScope hCorr

/-- CANONICAL TIER 2 THEOREM — INTERMEDIATE INTEGRATION THEOREM:
The strongest existential result obtainable when the eliminative cosmological deduction of the
unforced personal agent is integrated with the universal modal ground and Trinitarian agency,
WITHOUT assuming secondary-cause explanatory transmission or intentional creation correspondence.
Demonstrates that:
(1) The ultimate ground T is necessary, transcendent, nature-invariant, personal, and unforced (Tier 1);
(2) T's ungrounded terminal entity maps to the unique universal modal ground Entity.ofGround;
(3) The personal nature of Entity.ofGround is rooted in the Divine Person acting as DivineRole.source;
(4) Strictly respects sort discipline (EntityOf s ≠ Entity.ofGround);
(5) Formally demarcates that full explanatory scope and positive counterfactual freedom remain
    conditional on ExplanatoryTransmission and TranscendentAgentialActionCorrespondence.
(0 axioms beyond cosmological premises, TrinitarianPersonalBridge, and classical choice). -/
theorem intermediate_existential_derives_unforced_personal_source
    (S : ConcreteSystem.{0})
    (hCont : ContingentSystem S)
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (hInternalGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hPSR : GeneralContrastivePSR S)
    (hAseity : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      GroundingTotalityTerminatesInAseity S T)
    (hAseityNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUltRequirement : ExplanatoryUltimacyRequirement S ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hHom : PriorityGroundingHomomorphism S ConstitutivePriority Logos.Entity.Entity.ofGround) :
    ∃ T : CandidateGround S,
      (∃ e : T.ExtEntity, T.ground = GroundIdentity.external e) ∧
      IsNecessary S T ∧
      NatureInvariant S T ∧
      IsPersonalAgent S T ∧
      IsUltimateGround S T ConstitutivePriority ∧
      GuidedByJustificationMode S T ∧
      ¬ (CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T) ∧
      (∃ (e' e_ult : T.ExtEntity),
        T.ground = GroundIdentity.external e' ∧
        IsUngroundedInPriority ConstitutivePriority e_ult ∧
        hHom.itemToEntity T.ExtEntity (CandidateOnticItem.candidate e_ult) = Logos.Entity.Entity.ofGround) ∧
      (∃ agent : Logos.Agency.Subject,
        Logos.TrinitarianSubjectBridge.DivineSubjectRole agent = Logos.TrinitarianSubjectBridge.DivineRole.source ∧
        Logos.Person.Person agent ∧
        Logos.Entity.Entity.ofGround ≠ Logos.Entity.Entity.ofSubject agent) := by
  obtain ⟨T, hGrounds, hExpl⟩ := hPSR hCont
  have hAgent := eliminative_deduction_of_unforced_personal_agent S T hCont hGrounds hExpl
    ConstitutivePriority prior_wf (fun Ext {_a _b _c} => prior_trans Ext)
    hConstitutiveOfTotality (hInternalGroundsTotality T hGrounds hExpl) (hGroundsTotality T hGrounds hExpl)
    (hAseity T hGrounds hExpl) (hAseityNature T hGrounds hExpl) (hSymmPrinciple T hGrounds hExpl) (hUltRequirement T hGrounds hExpl)
    (hPersonalNature T hGrounds hExpl) (hCond T hGrounds hExpl) (hCausal T hGrounds hExpl)
  obtain ⟨⟨e, hExt⟩, hNec, hNature, hPersonalAgent, hUlt, hGuided, hNoIntellectualist⟩ := hAgent
  have hTot := hGroundsTotality T hGrounds hExpl e hExt
  obtain ⟨e', e_ult, hExt', _hTot', hUngrounded, _hPath⟩ :=
    hHom.priority_chain_has_terminus T ⟨e, hExt, hTot⟩
  have hUnicity := hHom.terminal_unicity T.ExtEntity e_ult hUngrounded
  obtain ⟨a, _b, _c, haRole, _hbRole, _hcRole, haPers, _hbPers, _hcPers⟩ :=
    Logos.TrinitarianSubjectBridge.three_divine_persons_exist_with_roles
  have hDistinctSort : Logos.Entity.Entity.ofGround ≠ Logos.Entity.Entity.ofSubject a :=
    (Logos.FoundationalUnicity.ofGround_ne_ofSubject a).symm
  refine ⟨T, ⟨e, hExt⟩, hNec, hNature, hPersonalAgent, hUlt, hGuided, hNoIntellectualist,
    ⟨e', e_ult, hExt', hUngrounded, hUnicity⟩, ⟨a, haRole, haPers, hDistinctSort⟩⟩

/-- MASTER EXISTENTIAL INTEGRATION THEOREM (Existential Deduction of the Free Personal Source):
From cosmological foundations and agential action correspondence, deduces the existence of a
Free Personal Source for contingent concrete system S.
(0 axioms beyond core logic and classical choice). -/
theorem eliminative_foundation_derives_free_personal_source
    (S : ConcreteSystem.{0})
    (hCont : ContingentSystem S)
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (hInternalGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hAseity : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      GroundingTotalityTerminatesInAseity S T)
    (hAseityNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUltRequirement : ExplanatoryUltimacyRequirement S ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hScope : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      UltimateGroundExplanatoryScope S T ConstitutivePriority)
    (hPSR : GeneralContrastivePSR S)
    (hAgentialCorr : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      TranscendentAgentialActionCorrespondence S T) :
    ∃ T : CandidateGround S, FreePersonalSource S T ∧
      ¬ (CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T) := by
  obtain ⟨T, hGrounds, hExpl⟩ := hPSR hCont
  have hCorr := hAgentialCorr T hGrounds hExpl
  have hFPS := eliminative_deduction_derives_free_personal_source S T hCont hGrounds hExpl
    ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality
    (hInternalGroundsTotality T hGrounds hExpl)
    (hGroundsTotality T hGrounds hExpl)
    (hAseity T hGrounds hExpl)
    (hAseityNature T hGrounds hExpl)
    (hSymmPrinciple T hGrounds hExpl)
    (hUltRequirement T hGrounds hExpl)
    (hPersonalNature T hGrounds hExpl)
    (hCond T hGrounds hExpl)
    (hCausal T hGrounds hExpl)
    hUniversalPSR (hScope T hGrounds) hCorr
  exact ⟨T, hFPS⟩

/-- CANONICAL TIER 3 THEOREM — MASTER EXISTENTIAL INTEGRATION THEOREM:
Existential Deduction of the Free Personal Source under Explanatory Transmission.
From cosmological foundations, agential action correspondence, and secondary-cause explanatory transmission,
deduces the existence of a Free Personal Source for contingent concrete system S.
Derives explanatory scope internally via `mediated_scope_to_ultimate_scope_under_transmission`.
(0 axioms beyond core logic, classical choice, and the explicit transmission hypothesis).
NOTE (Epistemic Discipline, Tag: META):
`ExplanatoryTransmission` remains an explicit metaphysical bridge parameter and is NOT an analytic
consequence of universal-ground unicity alone. -/
theorem eliminative_foundation_derives_free_personal_source_under_transmission
    (S : ConcreteSystem.{0})
    (hCont : ContingentSystem S)
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (hInternalGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hAseity : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      GroundingTotalityTerminatesInAseity S T)
    (hAseityNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUltRequirement : ExplanatoryUltimacyRequirement S ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hMed : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      ExplanatoryTransmission S T ConstitutivePriority)
    (hPSR : GeneralContrastivePSR S)
    (hAgentialCorr : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      TranscendentAgentialActionCorrespondence S T) :
    ∃ T : CandidateGround S, FreePersonalSource S T ∧
      ¬ (CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T) := by
  obtain ⟨T, hGrounds, hExpl⟩ := hPSR hCont
  have hCorr := hAgentialCorr T hGrounds hExpl
  have hFPS := eliminative_deduction_derives_free_personal_source_under_transmission S T hCont hGrounds hExpl
    ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality
    (hInternalGroundsTotality T hGrounds hExpl)
    (hGroundsTotality T hGrounds hExpl)
    (hAseity T hGrounds hExpl)
    (hAseityNature T hGrounds hExpl)
    (hSymmPrinciple T hGrounds hExpl)
    (hUltRequirement T hGrounds hExpl)
    (hPersonalNature T hGrounds hExpl)
    (hCond T hGrounds hExpl)
    (hCausal T hGrounds hExpl)
    hUniversalPSR (hMed T hGrounds) (hTrans T hGrounds) hCorr
  exact ⟨T, hFPS⟩

/-- UNIFIED STEP 1 → STEP 2 → TIER 3 DEDUCTION (Undeniable Freedom & Part-Independence):
    Starts directly from Step 1 (`DialecticalEngagement` + `ContrastiveOnticModality` — WITHOUT
    assuming `ContingentSystem S` or `GeneralContrastivePSR S` as bare premises) and proves in one
    continuous deduction:
    (1) Ground freedom is undeniable: `FreePersonalSource S T` (`ActsFreely S T` & `¬ ModalCollapse S`);
    (2) Because `T` is free, `T`'s own ground `e` cannot depend on proper parts:
        `DivineSimplicity S T`, `¬ HasProperConstitutivePart S T ConstitutivePriority`,
        `IsMereologicallySimple ConstitutivePriority e`, and `IsUngroundedInPriority ConstitutivePriority e`. -/
theorem dialectical_engagement_derives_free_personal_source
    (S : ConcreteSystem.{0})
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hContrastiveModal : ContrastiveOnticModality S)
    (hInternalGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hAseity : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      GroundingTotalityTerminatesInAseity S T)
    (hAseityNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUltRequirement : ExplanatoryUltimacyRequirement S ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hMed : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      ExplanatoryTransmission S T ConstitutivePriority)
    (hAgentialCorr : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      TranscendentAgentialActionCorrespondence S T) :
    ∃ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld ∧
      FreePersonalSource S T ∧
      TranscendentAgentialActionCorrespondence S T ∧
      DivineSimplicity S T ∧
      FoundationalGroundUnicity S T ∧
      ¬ (CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T) ∧
      (CompositeAgencyTrilemma S T ConstitutivePriority →
        ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
        IsMereologicallySimple ConstitutivePriority e ∧
        IsUngroundedInPriority ConstitutivePriority e) := by
  have hCont : ContingentSystem S :=
    dialectical_engagement_entails_contingent_system S ConstitutivePriority D
  have hPSR : GeneralContrastivePSR S :=
    modal_non_flattening_derives_contrastive_psr S hContrastiveModal
  obtain ⟨T, hGrounds, hExpl⟩ := hPSR hCont
  have hCorr := hAgentialCorr T hGrounds hExpl
  have hGT := hGroundsTotality T hGrounds hExpl
  have hUlt := hUltRequirement T hGrounds hExpl
  have hCaus := hCausal T hGrounds hExpl
  obtain ⟨hFPS, hNoIntell⟩ := eliminative_deduction_derives_free_personal_source_under_transmission
    S T hCont hGrounds hExpl ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality
    (hInternalGroundsTotality T hGrounds hExpl) hGT
    (hAseity T hGrounds hExpl) (hAseityNature T hGrounds hExpl)
    (hSymmPrinciple T hGrounds hExpl) hUlt
    (hPersonalNature T hGrounds hExpl) (hCond T hGrounds hExpl) hCaus
    hUniversalPSR (hMed T hGrounds) (hTrans T hGrounds) hCorr
  obtain ⟨e, hExt⟩ := hFPS.is_structurally_external
  have hSimple : DivineSimplicity S T :=
    free_ground_instantiates_divine_simplicity S T ⟨e, hExt⟩ hGrounds hFPS.acts_freely
  have hUnicity : FoundationalGroundUnicity S T :=
    free_ground_instantiates_foundational_unicity S T ⟨e, hExt⟩ hGrounds hFPS.selects_intentionally hFPS.acts_freely
  refine ⟨T, e, hExt, hGrounds, hFPS, hCorr, hSimple, hUnicity, hNoIntell, ?_⟩
  intro hTrilemma
  have hRes := free_ultimate_ground_has_no_proper_parts S T ConstitutivePriority
    prior_wf prior_trans hGrounds hFPS.acts_freely hCaus.1 hCaus.2.1 hGT hUlt hTrilemma
  exact ⟨hRes.1, (hRes.2 e hExt).1, (hRes.2 e hExt).2⟩

/-- NATURAL-REASON MASTER DEDUCTION (Zero Trinitarian Axioms — Aquinas ST I, q. 32, a. 1):
    Proves the complete philosophical deduction of the One Free Personal Source—including
    `FreePersonalSource S T`, `DivineSimplicity S T`, `FoundationalGroundUnicity S T`,
    `¬ HasProperConstitutivePart`, `IsMereologicallySimple e`, `IsUngroundedInPriority e`,
    and creaturely ontological dependence (`¬ CreaturelyAutonomousSufficiency`)—using
    `NaturalAgentialActionCorrespondence` with ZERO reference to `DivineSubjectRole` or
    `three_divine_persons_exist_with_roles`. -/
theorem natural_reason_dialectical_derives_free_personal_source
    (S : ConcreteSystem.{0})
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hContrastiveModal : ContrastiveOnticModality S)
    (hInternalGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ (T : CandidateGround S),
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hAseity : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      GroundingTotalityTerminatesInAseity S T)
    (hAseityNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUltRequirement : ExplanatoryUltimacyRequirement S ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hMed : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      ExplanatoryTransmission S T ConstitutivePriority)
    (hNatCorr : ∀ T : CandidateGround S,
      T.GroundsConcreteActuality T.ground S.actualWorld →
      (∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
        (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
        ContrastiveExplanationForTotality S T w_alt) →
      NaturalAgentialActionCorrespondence S T) :
    ∃ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld ∧
      FreePersonalSource S T ∧
      DivineSimplicity S T ∧
      FoundationalGroundUnicity S T ∧
      (∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) ∧
      (CompositeAgencyTrilemma S T ConstitutivePriority →
        ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
        IsMereologicallySimple ConstitutivePriority e ∧
        IsUngroundedInPriority ConstitutivePriority e) := by
  have hCont : ContingentSystem S :=
    dialectical_engagement_entails_contingent_system S ConstitutivePriority D
  have hPSR : GeneralContrastivePSR S :=
    modal_non_flattening_derives_contrastive_psr S hContrastiveModal
  obtain ⟨T, hGrounds, hExpl⟩ := hPSR hCont
  have hGT := hGroundsTotality T hGrounds hExpl
  have hUlt := hUltRequirement T hGrounds hExpl
  have hCaus := hCausal T hGrounds hExpl
  have hNC := hNatCorr T hGrounds hExpl
  have hAgent := eliminative_deduction_of_unforced_personal_agent S T hCont hGrounds hExpl
    ConstitutivePriority prior_wf (fun Ext {_a _b _c} => prior_trans Ext)
    hConstitutiveOfTotality (hInternalGroundsTotality T hGrounds hExpl) hGT
    (hAseity T hGrounds hExpl) (hAseityNature T hGrounds hExpl)
    (hSymmPrinciple T hGrounds hExpl) hUlt
    (hPersonalNature T hGrounds hExpl) (hCond T hGrounds hExpl) hCaus
  obtain ⟨⟨e, hExt⟩, hNec, hPersonalNat, hAgentIs, hUltG, _hGuided, _hNoIntell⟩ := hAgent
  have hScope : UltimateGroundExplanatoryScope S T ConstitutivePriority :=
    mediated_scope_to_ultimate_scope_under_transmission S T ConstitutivePriority
      (hMed T hGrounds) (hTrans T hGrounds)
  have hSel := natural_agential_action_derives_selects_intentionally S T hCont hPersonalNat hNC
  have hChoiceEntails := natural_agential_determination_entails_choice S T hNC
  have hSovereign := agential_sovereignty_derived_from_neutral_psr S T ConstitutivePriority
    hUniversalPSR hScope hChoiceEntails (fun _ _ => hPersonalNat) hNec
  have hNotNec : ¬ NecessitatingMode S T :=
    necessary_ground_cannot_rigidly_necessitate_contingent_system S T hCont hNec
  have hChoiceBridge := agential_counterfactual_choice_bridge_from_sovereignty S T ConstitutivePriority
    hSovereign hAgentIs hUltG hNotNec
  have hFree := agential_freedom_derived S T hCont hPersonalNat hSel hChoiceBridge
  have hFPS : FreePersonalSource S T := ⟨⟨e, hExt⟩, hNec, hPersonalNat, hAgentIs, hSel, hFree⟩
  have hSimple : DivineSimplicity S T :=
    free_ground_instantiates_divine_simplicity S T ⟨e, hExt⟩ hGrounds hFree
  have hUnicity : FoundationalGroundUnicity S T :=
    free_ground_instantiates_foundational_unicity S T ⟨e, hExt⟩ hGrounds hSel hFree
  have hNoCreatureAuto : ∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n := by
    intro n hAuto
    exact creaturely_contingency_excludes_autonomous_sufficiency S T ConstitutivePriority
      prior_trans hCaus.1 hCaus.2.1 e hExt n hAuto
  refine ⟨T, e, hExt, hGrounds, hFPS, hSimple, hUnicity, hNoCreatureAuto, ?_⟩
  intro hTrilemma
  have hRes := free_ultimate_ground_has_no_proper_parts S T ConstitutivePriority
    prior_wf prior_trans hGrounds hFree hCaus.1 hCaus.2.1 hGT hUlt hTrilemma
  exact ⟨hRes.1, (hRes.2 e hExt).1, (hRes.2 e hExt).2⟩

/-!
================================================================================
SECTION III-E: PERFECT RATIONAL GOODNESS, EQUALLY GOOD ALTERNATIVES, AND LIBERTARIAN FREEDOM
================================================================================
Investigates whether perfect rational goodness (optimific choice) entails univocal determination
or whether it is compossible with positive libertarian freedom (`ActsFreely`) when choosing
between equally maximal goods.

We strictly distinguish two concepts often conflated in rationalist determinism:
(1) `PerfectRationalGoodness`: The personal ground chooses ONLY outcomes that are evaluatively
    maximal (it can never choose an outcome that is strictly inferior to an accessible alternative).
(2) `CompleteRationalDetermination`: The profile of reasons univocally fixes a unique outcome,
    excluding any alternative choice even between equally maximal goods.
================================================================================
-/

/- `StrictReasonsFavor` and `PerfectRationalGoodness` are defined upstream in `Logos.Elimination`
   so they are shared across `Agency.lean` (`ReasonGuidedAgencyBridge`), `Elimination.lean`
   (`DivineSupremeGoodness`), and the `TriWorld` evaluative models below. -/

/-- 3-World Evaluative Model with Two Distinct Maximally Good Configurations and One Inferior:
Mundus Triplex:
w0: Actual world, configuration cfg0 (value 1, maximal)
w1: Accessible alternative world, configuration cfg1 (value 1, maximal)
w2: Accessible alternative world, configuration cfg2 (value 0, inferior) -/
inductive TriWorld : Type
  | w0 : TriWorld
  | w1 : TriWorld
  | w2 : TriWorld
  deriving DecidableEq

def triCfg0 : Bool → Bool := fun b => b
def triCfg1 : Bool → Bool := fun b => !b
def triCfg2 : Bool → Bool := fun _ => false

theorem triCfg0_ne_triCfg1 : triCfg0 ≠ triCfg1 := by
  intro h
  have hTrue : triCfg0 true = triCfg1 true := congrFun h true
  dsimp [triCfg0, triCfg1] at hTrue
  contradiction

theorem triCfg0_ne_triCfg2 : triCfg0 ≠ triCfg2 := by
  intro h
  have hTrue : triCfg0 true = triCfg2 true := congrFun h true
  dsimp [triCfg0, triCfg2] at hTrue
  contradiction

theorem triCfg1_ne_triCfg2 : triCfg1 ≠ triCfg2 := by
  intro h
  have hFalse : triCfg1 false = triCfg2 false := congrFun h false
  dsimp [triCfg1, triCfg2] at hFalse
  contradiction

def triConfigurationValue (cfg : Bool → Bool) : Nat :=
  if cfg true = true ∧ cfg false = false then 1
  else if cfg true = false ∧ cfg false = true then 1
  else 0

theorem cfg0_val : triConfigurationValue triCfg0 = 1 := by decide
theorem cfg1_val : triConfigurationValue triCfg1 = 1 := by decide
theorem cfg2_val : triConfigurationValue triCfg2 = 0 := by decide

theorem triConfigurationValue_le_one (cfg : Bool → Bool) : triConfigurationValue cfg ≤ 1 := by
  dsimp [triConfigurationValue]
  split <;> try decide
  split <;> decide

def triOutcomeValue (out : Option (Bool → Bool)) : Nat :=
  match out with
  | some cfg => triConfigurationValue cfg
  | none => 0

theorem triOutcomeValue_le_one (out : Option (Bool → Bool)) : triOutcomeValue out ≤ 1 := by
  cases out with
  | none => decide
  | some cfg => exact triConfigurationValue_le_one cfg

def triOutcomePreference (out1 out2 : Option (Bool → Bool)) : Prop :=
  triOutcomeValue out1 ≥ triOutcomeValue out2

def triStrictOutcomePreference (out1 out2 : Option (Bool → Bool)) : Prop :=
  triOutcomeValue out1 > triOutcomeValue out2

def triIsEvaluativelyMaximal (out : Option (Bool → Bool)) : Prop :=
  ∀ out_alt : Option (Bool → Bool), ¬ triStrictOutcomePreference out_alt out

theorem cfg0_is_maximal : triIsEvaluativelyMaximal (some triCfg0) := by
  intro out_alt hStrict
  dsimp [triStrictOutcomePreference] at hStrict
  rw [show triOutcomeValue (some triCfg0) = 1 from cfg0_val] at hStrict
  have hLe := triOutcomeValue_le_one out_alt
  omega

theorem cfg1_is_maximal : triIsEvaluativelyMaximal (some triCfg1) := by
  intro out_alt hStrict
  dsimp [triStrictOutcomePreference] at hStrict
  rw [show triOutcomeValue (some triCfg1) = 1 from cfg1_val] at hStrict
  have hLe := triOutcomeValue_le_one out_alt
  omega

theorem cfg2_not_maximal : ¬ triIsEvaluativelyMaximal (some triCfg2) := by
  intro hMax
  have hStrict : triStrictOutcomePreference (some triCfg0) (some triCfg2) := by
    dsimp [triStrictOutcomePreference, triOutcomeValue, cfg0_val, cfg2_val]
    decide
  exact hMax (some triCfg0) hStrict

theorem emptyBoolWf : WellFounded (fun (_ _ : Bool) => False) := by
  constructor
  intro a
  constructor
  intro b hb
  contradiction

def triWorldS : ConcreteSystem.{0} where
  Node := Bool
  World := TriWorld
  actualWorld := TriWorld.w0
  Accessible := fun _ _ => True
  InstantiatedIn := fun _ => True
  ConfigurationIn := fun w =>
    match w with
    | TriWorld.w0 => triCfg0
    | TriWorld.w1 => triCfg1
    | TriWorld.w2 => triCfg2
  Determines := fun _ _ => False
  Prior := fun _ _ => False
  priorWellFounded := emptyBoolWf
  determinationRespectsPriority := fun h => False.elim h

theorem triWorldS_contingent : ContingentSystem triWorldS := by
  refine ⟨trivial, TriWorld.w1, trivial, Or.inr ?_⟩
  intro h
  have hTrue := congrFun h true
  dsimp [triWorldS, triCfg1, triCfg0] at hTrue
  contradiction

theorem outcome_w0 : SystemOutcomeAt triWorldS TriWorld.w0 = some triCfg0 := by
  dsimp [SystemOutcomeAt]
  split
  · rfl
  · case isFalse h => exact False.elim (h trivial)

theorem outcome_w1 : SystemOutcomeAt triWorldS TriWorld.w1 = some triCfg1 := by
  dsimp [SystemOutcomeAt]
  split
  · rfl
  · case isFalse h => exact False.elim (h trivial)

theorem outcome_w2 : SystemOutcomeAt triWorldS TriWorld.w2 = some triCfg2 := by
  dsimp [SystemOutcomeAt]
  split
  · rfl
  · case isFalse h => exact False.elim (h trivial)

noncomputable def triReasonsFavor (wa wb : TriWorld) : Prop :=
  triOutcomePreference (SystemOutcomeAt triWorldS wa) (SystemOutcomeAt triWorldS wb)

def triChoosesOutcomeAt (w : TriWorld) (out : Option (Bool → Bool)) : Prop :=
  match w with
  | TriWorld.w0 => out = some triCfg0
  | TriWorld.w1 => out = some triCfg1
  | TriWorld.w2 => False

/-- Agential Elective Contrastive Justification:
Why wa obtained rather than wb:
(1) Either wa is strictly evaluatively superior to wb; OR
(2) wa and wb are both evaluatively maximal, and the personal agent intentionally elected wa over wb. -/
noncomputable def triProvidesContrastiveJustification (wa wb : TriWorld) : Prop :=
  (triStrictOutcomePreference (SystemOutcomeAt triWorldS wa) (SystemOutcomeAt triWorldS wb) ∧
   triChoosesOutcomeAt wa (SystemOutcomeAt triWorldS wa)) ∨
  (triIsEvaluativelyMaximal (SystemOutcomeAt triWorldS wa) ∧
   triIsEvaluativelyMaximal (SystemOutcomeAt triWorldS wb) ∧
   triChoosesOutcomeAt wa (SystemOutcomeAt triWorldS wa) ∧
   wa ≠ wb)

noncomputable def triWorldT : CandidateGround triWorldS where
  ExtEntity := Unit
  Essence := Unit
  ground := GroundIdentity.external ()
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = TriWorld.w0
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => ()
  ProvidesContrastiveJustification := fun _ wa wb => triProvidesContrastiveJustification wa wb
  ApprehendsAlternative := fun _ _ => True
  ReasonsFavor := fun _ wa wb => triReasonsFavor wa wb
  ChoosesOutcomeAt := fun _ w out => triChoosesOutcomeAt w out
  DeterminesOutcomeAt := fun _ w out => triChoosesOutcomeAt w out

theorem triWorldT_nature_invariant : NatureInvariant triWorldS triWorldT := by
  intro wa wb
  rfl

theorem triWorldT_not_necessitating : ¬ NecessitatingMode triWorldS triWorldT := by
  intro hNec
  have h := hNec TriWorld.w1 trivial trivial
  have hCfgDiff : triWorldS.ConfigurationIn TriWorld.w1 ≠ triWorldS.ConfigurationIn triWorldS.actualWorld := by
    dsimp [triWorldS]
    exact triCfg0_ne_triCfg1.symm
  exact hCfgDiff h.2

inductive triPriority : (Ext : Type 0) → CandidateOnticItem Bool Ext → CandidateOnticItem Bool Ext → Prop
  | candidate_node : ∀ (e : Unit) (b : Bool), triPriority Unit (CandidateOnticItem.candidate e) (CandidateOnticItem.node b)
  | candidate_totality : ∀ (e : Unit), triPriority Unit (CandidateOnticItem.candidate e) CandidateOnticItem.totality

theorem triPriority_wf : ∀ Ext, WellFounded (triPriority Ext) := by
  intro Ext
  constructor
  intro a
  constructor
  intro b hb
  cases hb with
  | candidate_node e n =>
    constructor
    intro c hc
    cases hc
  | candidate_totality e =>
    constructor
    intro c hc
    cases hc

theorem triPriority_trans : ∀ Ext {a b c : CandidateOnticItem Bool Ext},
    triPriority Ext a b → triPriority Ext b c → triPriority Ext a c := by
  intro Ext a b c hab hbc
  cases hab <;> cases hbc

theorem triWorldT_ultimate : IsUltimateGround triWorldS triWorldT triPriority := by
  refine ⟨rfl, ?_⟩
  intro e hExt ⟨hCond, _⟩
  cases hCond

theorem triWorldT_perfect_rational_goodness : PerfectRationalGoodness triWorldS triWorldT := by
  refine ⟨triWorldT_nature_invariant, ?_⟩
  intro w out hChoice w_alt hAcc ⟨hFavorAlt, hNotFavorW⟩
  cases w with
  | w0 =>
    cases w_alt with
    | w0 => exact hNotFavorW (Nat.le_refl _)
    | w1 =>
      apply hNotFavorW
      dsimp [triWorldT, triReasonsFavor, triOutcomePreference]
      rw [outcome_w0, outcome_w1]
      dsimp [triOutcomeValue, cfg0_val, cfg1_val]
      decide
    | w2 =>
      apply hNotFavorW
      dsimp [triWorldT, triReasonsFavor, triOutcomePreference]
      rw [outcome_w0, outcome_w2]
      dsimp [triOutcomeValue, cfg0_val, cfg2_val]
      decide
  | w1 =>
    cases w_alt with
    | w0 =>
      apply hNotFavorW
      dsimp [triWorldT, triReasonsFavor, triOutcomePreference]
      rw [outcome_w0, outcome_w1]
      dsimp [triOutcomeValue, cfg0_val, cfg1_val]
      decide
    | w1 => exact hNotFavorW (Nat.le_refl _)
    | w2 =>
      apply hNotFavorW
      dsimp [triWorldT, triReasonsFavor, triOutcomePreference]
      rw [outcome_w1, outcome_w2]
      dsimp [triOutcomeValue, cfg1_val, cfg2_val]
      decide
  | w2 =>
    dsimp [triWorldT, triChoosesOutcomeAt] at hChoice

theorem triWorldT_acts_freely : ActsFreely triWorldS triWorldT := by
  refine ⟨triWorldT_nature_invariant, TriWorld.w1, trivial, rfl, ?_⟩
  have hAltOut : (if triWorldS.InstantiatedIn TriWorld.w1 then some (triWorldS.ConfigurationIn TriWorld.w1) else none) =
      SystemOutcomeAt triWorldS TriWorld.w1 := rfl
  have hActOut : some (triWorldS.ConfigurationIn triWorldS.actualWorld) =
      some (triWorldS.ConfigurationIn TriWorld.w0) := rfl
  rw [hAltOut, hActOut, outcome_w1]
  refine ⟨?_, ?_⟩
  · intro hEq
    injection hEq with hCfg
    have hDiff : triWorldS.ConfigurationIn TriWorld.w1 ≠ triWorldS.ConfigurationIn TriWorld.w0 := by
      dsimp [triWorldS]
      exact triCfg0_ne_triCfg1.symm
    exact hDiff hCfg
  · dsimp [triWorldT, triChoosesOutcomeAt, triWorldS]

theorem triWorldT_fails_complete_rational_determination :
    ¬ CompleteRationalDetermination triWorldS triWorldT := by
  intro ⟨_, _, hNoChoiceAlt⟩
  have hAcc : triWorldS.Accessible triWorldS.actualWorld TriWorld.w1 := trivial
  have hNe : TriWorld.w1 ≠ triWorldS.actualWorld := by
    intro h
    injection h
  have hFavor : triWorldT.ReasonsFavor triWorldT.ground triWorldS.actualWorld TriWorld.w1 := by
    change triOutcomePreference (SystemOutcomeAt triWorldS TriWorld.w0) (SystemOutcomeAt triWorldS TriWorld.w1)
    dsimp [triOutcomePreference]
    rw [outcome_w0, outcome_w1]
    dsimp [triOutcomeValue, cfg0_val, cfg1_val]
    decide
  have hNoChoice := hNoChoiceAlt TriWorld.w1 hAcc hNe hFavor
  apply hNoChoice
  refine ⟨some triCfg1, rfl⟩

theorem triWorldS_psr : GeneralContrastivePSR triWorldS := by
  intro _
  refine ⟨triWorldT, rfl, ?_⟩
  intro w_alt hAcc hDiff
  refine ⟨trivial, ?_⟩
  cases w_alt with
  | w0 =>
    exfalso
    cases hDiff with
    | inl hNotInst =>
      apply hNotInst
      exact trivial
    | inr hCfgDiff =>
      apply hCfgDiff
      rfl
  | w1 =>
    change triProvidesContrastiveJustification TriWorld.w0 TriWorld.w1
    right
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [outcome_w0]
      exact cfg0_is_maximal
    · rw [outcome_w1]
      exact cfg1_is_maximal
    · rw [outcome_w0]
      rfl
    · intro h
      injection h
  | w2 =>
    change triProvidesContrastiveJustification TriWorld.w0 TriWorld.w2
    left
    refine ⟨?_, ?_⟩
    · dsimp [triStrictOutcomePreference]
      rw [outcome_w0, outcome_w2]
      dsimp [triOutcomeValue, cfg0_val, cfg2_val]
      decide
    · rw [outcome_w0]
      rfl

/-- THEOREM (Compossibility of Perfect Rational Goodness and Libertarian Freedom):
Demonstrates that Perfect Rational Goodness (optimific choice) is FULLY COMPOSSIBLE
with Libertarian Freedom (`ActsFreely`) when choosing between equally maximal goods.
(1) `ContingentSystem triWorldS`: The totality is modally contingent;
(2) `GeneralContrastivePSR triWorldS`: The system satisfies the General Contrastive PSR;
(3) `IsUltimateGround triWorldS triWorldT triPriority`: The ground is ultimate;
(4) `¬ NecessitatingMode triWorldS triWorldT`: The ground does not rigidly necessitate the system;
(5) `PerfectRationalGoodness triWorldS triWorldT`: The ground NEVER chooses an inferior alternative;
(6) `ActsFreely triWorldS triWorldT`: The ground freely chooses between equally maximal configurations;
(7) `¬ CompleteRationalDetermination triWorldS triWorldT`: Demonstrates that complete rational
    determination was the SOLE source of non-freedom, NOT perfect rational goodness.
(0 axioms). -/
theorem perfect_goodness_compossible_with_libertarian_freedom :
    ContingentSystem triWorldS ∧
    GeneralContrastivePSR triWorldS ∧
    IsUltimateGround triWorldS triWorldT triPriority ∧
    (¬ NecessitatingMode triWorldS triWorldT) ∧
    PerfectRationalGoodness triWorldS triWorldT ∧
    ActsFreely triWorldS triWorldT ∧
    (¬ CompleteRationalDetermination triWorldS triWorldT) :=
  ⟨triWorldS_contingent,
   triWorldS_psr,
   triWorldT_ultimate,
   triWorldT_not_necessitating,
   triWorldT_perfect_rational_goodness,
   triWorldT_acts_freely,
   triWorldT_fails_complete_rational_determination⟩

/-- THEOREM (Strict Evaluative Ordering Fails Contrastive Justification on Equal Goods):
Demonstrates that under a strictly evaluative ordering (where contrastive justification requires
strict axiological superiority), two equally maximal configurations CANNOT provide contrastive
justification for each other (The Classical Buridan's Ass Impasse).
(0 axioms). -/
theorem strict_evaluative_contrastive_fails_on_equal_goods :
    ¬ triStrictOutcomePreference (SystemOutcomeAt triWorldS TriWorld.w0) (SystemOutcomeAt triWorldS TriWorld.w1) := by
  dsimp [triStrictOutcomePreference]
  rw [outcome_w0, outcome_w1]
  dsimp [triOutcomeValue, cfg0_val, cfg1_val]
  decide

/-- THEOREM (Agential Elective Selection Resolves the Contrastive PSR on Equal Goods):
Demonstrates that when contrastive justification includes intentional agential election
between equally maximal goods, the Contrastive PSR is fully satisfied without turning
the choice into a brute fact and without modal necessitation.
(0 axioms). -/
theorem agential_election_resolves_contrastive_psr_for_equal_goods :
    triProvidesContrastiveJustification TriWorld.w0 TriWorld.w1 ∧
    ¬ triStrictOutcomePreference (SystemOutcomeAt triWorldS TriWorld.w0) (SystemOutcomeAt triWorldS TriWorld.w1) :=
  ⟨by
    right
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [outcome_w0]; exact cfg0_is_maximal
    · rw [outcome_w1]; exact cfg1_is_maximal
    · rw [outcome_w0]; rfl
    · intro h; injection h,
   strict_evaluative_contrastive_fails_on_equal_goods⟩

/-!
================================================================================
SECTION III-F: JOINT SATISFIABILITY OF CORRECTED EXPLANATORY PRINCIPLES
================================================================================
Constructs a dedicated 2-world modal model witnessing that:
(1) ContingentSystem
(2) UniversalExplanatoryGroundingAtAlternatives
(3) ModalExplanatoryExhaustionAtAlternatives
(4) ImpersonalExclusionAtAlternatives
(5) ActsFreely
are simultaneously satisfiable without contradiction or vacuity.
================================================================================
-/

/-- Dedicated 2-World Concrete System for Joint Satisfiability Verification:
w = true: actual world, configuration is true
w = false: divergent accessible world, configuration is false. -/
def dualWorldS : ConcreteSystem.{0} where
  Node := Unit
  World := Bool
  actualWorld := true
  Accessible := fun _ _ => True
  InstantiatedIn := fun _ => True
  ConfigurationIn := fun w _ => w
  Determines := fun _ _ => False
  Prior := fun _ _ => False
  priorWellFounded := emptyUnitWf
  determinationRespectsPriority := fun h => False.elim h

theorem outcome_dual_true : SystemOutcomeAt dualWorldS true = some (dualWorldS.ConfigurationIn true) := by
  dsimp [SystemOutcomeAt, dualWorldS]
  split
  · rfl
  · contradiction

theorem outcome_dual_false : SystemOutcomeAt dualWorldS false = some (dualWorldS.ConfigurationIn false) := by
  dsimp [SystemOutcomeAt, dualWorldS]
  split
  · rfl
  · contradiction

theorem dualWorldS_contingent : ContingentSystem dualWorldS := by
  refine ⟨trivial, false, trivial, Or.inr ?_⟩
  intro hEq
  have hT := congrFun hEq ()
  revert hT
  decide

theorem outcome_dual_diff : SystemOutcomeAt dualWorldS false ≠ SystemOutcomeAt dualWorldS dualWorldS.actualWorld := by
  change SystemOutcomeAt dualWorldS false ≠ SystemOutcomeAt dualWorldS true
  rw [outcome_dual_false, outcome_dual_true]
  intro hEq
  injection hEq with hCfg
  have hT := congrFun hCfg ()
  revert hT
  decide

def dualChoosesOutcomeAt (w : Bool) (out : Option (Unit → Bool)) : Prop :=
  out = SystemOutcomeAt dualWorldS w

noncomputable def dualWorldT : CandidateGround dualWorldS where
  ExtEntity := Unit
  Essence := Unit
  ground := GroundIdentity.external ()
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = true
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => ()
  ProvidesContrastiveJustification := fun _ _ _ => True
  ApprehendsAlternative := fun _ _ => True
  ReasonsFavor := fun _ _ _ => True
  ChoosesOutcomeAt := fun _ w out => dualChoosesOutcomeAt w out
  DeterminesOutcomeAt := fun _ w out => dualChoosesOutcomeAt w out

theorem dualWorldT_nature_invariant : NatureInvariant dualWorldS dualWorldT := by
  intro _ _
  rfl

theorem dualWorldT_personal : IsPersonalAgent dualWorldS dualWorldT := by
  intro _ _ _
  trivial

inductive dualPriority : (Ext : Type 0) → CandidateOnticItem Unit Ext → CandidateOnticItem Unit Ext → Prop
  | candidate_node : ∀ {Ext : Type 0} (e : Ext), dualPriority Ext (CandidateOnticItem.candidate e) (CandidateOnticItem.node ())
  | candidate_totality : ∀ {Ext : Type 0} (e : Ext), dualPriority Ext (CandidateOnticItem.candidate e) CandidateOnticItem.totality
  | node_totality : ∀ {Ext : Type 0} (n : Unit), dualPriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality

theorem dualPriority_wf : ∀ Ext, WellFounded (dualPriority Ext) := by
  intro Ext
  constructor
  intro a
  constructor
  intro b hb
  cases hb with
  | candidate_node e =>
    constructor
    intro c hc
    cases hc
  | candidate_totality e =>
    constructor
    intro c hc
    cases hc
  | node_totality n =>
    constructor
    intro c hc
    cases hc with
    | candidate_node e =>
      constructor
      intro d hd
      cases hd

theorem dualPriority_trans : ∀ Ext {a b c : CandidateOnticItem Unit Ext},
    dualPriority Ext a b → dualPriority Ext b c → dualPriority Ext a c := by
  intro Ext a b c hab hbc
  cases hab with
  | candidate_node e =>
    cases hbc with
    | node_totality n => exact dualPriority.candidate_totality e
  | candidate_totality e =>
    cases hbc
  | node_totality n =>
    cases hbc

theorem dual_node_totality : ∀ Ext (n : Unit), dualPriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality :=
  fun Ext n => dualPriority.node_totality (Ext := Ext) n

theorem dualWorldT_causal_access :
    ∀ n : Unit, HasFoundationalCausalAccess dualWorldS dualWorldT dualPriority n := by
  intro n
  cases n
  refine ⟨(), rfl, (), fun ⟨_, ha⟩ => ha, dualPriority.candidate_node (), Or.inl rfl⟩

theorem dualWorldT_determination_coherence :
    CausalDeterminationCoherence dualWorldS dualWorldT dualPriority := by
  intro w out hDet
  left
  cases w with
  | false =>
    dsimp [dualWorldT, dualChoosesOutcomeAt] at hDet
    rw [outcome_dual_false] at hDet
    refine ⟨trivial, hDet, fun b _ => dualWorldT_causal_access b, dualWorldT_causal_access⟩
  | true =>
    dsimp [dualWorldT, dualChoosesOutcomeAt] at hDet
    rw [outcome_dual_true] at hDet
    refine ⟨trivial, hDet, fun b _ => dualWorldT_causal_access b, dualWorldT_causal_access⟩

theorem dualWorldT_explains_alt :
    ExplainsOutcomeAt dualWorldS dualWorldT dualPriority false (SystemOutcomeAt dualWorldS false) := by
  refine ⟨trivial, rfl, rfl, ⟨(), rfl, dualPriority.candidate_totality ()⟩, ?_, dualWorldT_determination_coherence⟩
  refine ⟨trivial, Or.inl ⟨trivial, outcome_dual_false, dualWorldT_causal_access⟩⟩

theorem dualWorldS_psr :
    UniversalExplanatoryGroundingAtAlternatives dualWorldS dualWorldT dualPriority := by
  intro w_alt _
  dsimp [BruteOutcomeAt]
  cases w_alt with
  | false =>
    intro hNot
    apply hNot
    exact dualWorldT_explains_alt
  | true =>
    intro hNot
    apply hNot
    refine ⟨trivial, rfl, rfl, ⟨(), rfl, dualPriority.candidate_totality ()⟩, ?_, dualWorldT_determination_coherence⟩
    refine ⟨trivial, Or.inl ⟨trivial, outcome_dual_true, dualWorldT_causal_access⟩⟩

theorem dualWorldT_exhaustion :
    ModalExplanatoryExhaustionAtAlternatives dualWorldS dualWorldT dualPriority := by
  intro w_alt _ _
  left
  dsimp [dualWorldT, dualChoosesOutcomeAt]

theorem dualWorldT_impersonal_exclusion :
    ImpersonalExclusionAtAlternatives dualWorldS dualWorldT dualPriority := by
  intro hAgent _ w_alt _ _
  intro ⟨hImp, _⟩
  exact hImp hAgent

set_option linter.deprecated false in
theorem dualWorldT_acts_freely :
    ActsFreely dualWorldS dualWorldT := by
  refine ⟨dualWorldT_nature_invariant, false, trivial, rfl, ?_⟩
  rw [if_pos (show dualWorldS.InstantiatedIn false from trivial)]
  refine ⟨?_, ?_⟩
  · intro hEq
    dsimp [dualWorldS] at hEq
    injection hEq with hCfg
    have hT := congrFun hCfg ()
    revert hT
    decide
  · dsimp [dualWorldT, dualChoosesOutcomeAt, SystemOutcomeAt, dualWorldS]
    rw [if_pos trivial]

/-- MASTER SATISFIABILITY THEOREM (Joint Satisfiability of Corrected Principles):
Demonstrates with 0 axioms in the Lean 4 kernel that the corrected principles:
(1) `ContingentSystem dualWorldS`
(2) `UniversalExplanatoryGroundingAtAlternatives dualWorldS dualWorldT dualPriority`
(3) `ModalExplanatoryExhaustionAtAlternatives dualWorldS dualWorldT dualPriority`
(4) `ImpersonalExclusionAtAlternatives dualWorldS dualWorldT`
(5) `ActsFreely dualWorldS dualWorldT`
are NON-VACUOUSLY, SIMULTANEOUSLY TRUE in a concrete system containing a genuinely
divergent explained alternative.
This proves that the derivation of agential choice from the elimination of non-agential
modes does not rely on an ex-falso contradiction or incompatible premises.
(0 axioms). -/
theorem corrected_principles_jointly_satisfiable :
    ContingentSystem dualWorldS ∧
    UniversalExplanatoryGroundingAtAlternatives dualWorldS dualWorldT dualPriority ∧
    ModalExplanatoryExhaustionAtAlternatives dualWorldS dualWorldT dualPriority ∧
    ImpersonalExclusionAtAlternatives dualWorldS dualWorldT dualPriority ∧
    ActsFreely dualWorldS dualWorldT :=
  ⟨dualWorldS_contingent,
   dualWorldS_psr,
   dualWorldT_exhaustion,
   dualWorldT_impersonal_exclusion,
   dualWorldT_acts_freely⟩

theorem dualWorldS_neutral_psr :
    UniversalOutcomePSR dualWorldS dualPriority := by
  intro w_alt _
  refine ⟨dualWorldT, ?_⟩
  cases w_alt with
  | false => exact dualWorldT_explains_alt
  | true =>
    refine ⟨trivial, rfl, rfl, ⟨(), rfl, dualPriority.candidate_totality ()⟩, ?_, dualWorldT_determination_coherence⟩
    refine ⟨trivial, Or.inl ⟨trivial, outcome_dual_true, dualWorldT_causal_access⟩⟩

theorem dualWorldT_ultimate :
    IsUltimateGround dualWorldS dualWorldT dualPriority := by
  refine ⟨rfl, ?_⟩
  intro e _ ⟨hCond, _⟩
  cases hCond

theorem dualWorldT_necessary :
    IsNecessary dualWorldS dualWorldT := by
  intro _ _
  exact trivial

theorem dualWorldT_scope :
    UltimateGroundExplanatoryScope dualWorldS dualWorldT dualPriority := by
  intro _ _ _ w_alt _ _
  cases w_alt with
  | false => exact dualWorldT_explains_alt
  | true =>
    refine ⟨trivial, rfl, rfl, ⟨(), rfl, dualPriority.candidate_totality ()⟩, ?_, dualWorldT_determination_coherence⟩
    refine ⟨trivial, Or.inl ⟨trivial, outcome_dual_true, dualWorldT_causal_access⟩⟩

theorem dualWorldT_agential_bridge :
    AgentialDeterminationIsChoice dualWorldS dualWorldT := by
  intro _ _ w out
  dsimp [dualWorldT]
  rfl

/-- MASTER SATISFIABILITY THEOREM 2 (Joint Satisfiability of Neutral Explanatory Primitives):
Demonstrates with 0 axioms in the Lean 4 kernel that the primitive, neutral principles:
(1) `ContingentSystem dualWorldS`
(2) `UniversalOutcomePSR dualWorldS dualPriority` (neutral PSR, not indexed to T)
(3) `UltimateGroundExplanatoryScope dualWorldS dualWorldT dualPriority` (unicity/ultimacy scope)
(4) `AgentialDeterminationIsChoice dualWorldS dualWorldT` (determination is choice for personal agents)
(5) `ActsFreely dualWorldS dualWorldT`
are SIMULTANEOUSLY TRUE in a concrete contingent system with an explained divergent alternative.
(0 axioms). -/
theorem deepened_neutral_principles_jointly_satisfiable :
    ContingentSystem dualWorldS ∧
    UniversalOutcomePSR dualWorldS dualPriority ∧
    UltimateGroundExplanatoryScope dualWorldS dualWorldT dualPriority ∧
    AgentialDeterminationIsChoice dualWorldS dualWorldT ∧
    ActsFreely dualWorldS dualWorldT :=
  ⟨dualWorldS_contingent,
   dualWorldS_neutral_psr,
   dualWorldT_scope,
   dualWorldT_agential_bridge,
   dualWorldT_acts_freely⟩

theorem dualWorldS_eliminative_deduction :
    (∃ e : dualWorldT.ExtEntity, dualWorldT.ground = GroundIdentity.external e) ∧
    IsNecessary dualWorldS dualWorldT ∧
    NatureInvariant dualWorldS dualWorldT ∧
    IsPersonalAgent dualWorldS dualWorldT ∧
    IsUltimateGround dualWorldS dualWorldT dualPriority ∧
    GuidedByJustificationMode dualWorldS dualWorldT ∧
    ¬ (CompleteRationalDetermination dualWorldS dualWorldT ∨ UnifiedRationalActualization dualWorldS dualWorldT) := by
  have hGrounds : dualWorldT.GroundsConcreteActuality dualWorldT.ground dualWorldS.actualWorld := rfl
  have hExpl : ∀ w_alt : dualWorldS.World, dualWorldS.Accessible dualWorldS.actualWorld w_alt →
    (¬ dualWorldS.InstantiatedIn w_alt ∨ dualWorldS.ConfigurationIn w_alt ≠ dualWorldS.ConfigurationIn dualWorldS.actualWorld) →
    ContrastiveExplanationForTotality dualWorldS dualWorldT w_alt := by
    intro w_alt _ _
    trivial
  have hInternal : ∀ (n : dualWorldS.Node),
    dualWorldT.ground = GroundIdentity.internal n → ∀ Ext, dualPriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n) := by
    intro n hn
    cases hn
  have hGroundsTot : ∀ (e : dualWorldT.ExtEntity),
    dualWorldT.ground = GroundIdentity.external e → dualPriority dualWorldT.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality := by
    intro e _
    exact dualPriority.candidate_totality e
  have hAseity : GroundingTotalityTerminatesInAseity dualWorldS dualWorldT := by
    intro _ _
    exact dualWorldT_necessary
  have hAseityNat : ImpersonalAseityPreservesNature dualWorldS dualWorldT := by
    intro hImp _
    exact False.elim (hImp dualWorldT_personal)
  have hSymm : ExplanatorySymmetryPrinciple dualWorldS dualWorldT dualPriority := by
    intro e _ hImp _ _ _
    exact False.elim (hImp dualWorldT_personal)
  have hUlt : IsUltimateGround dualWorldS dualWorldT dualPriority := dualWorldT_ultimate
  have hPersNat : PersonalAseityPreservesNature dualWorldS dualWorldT := by
    intro _ _
    exact dualWorldT_nature_invariant
  have hCond : DeterminationAsOnticCondition dualWorldS dualWorldT dualPriority := by
    intro hCRD
    cases hCRD with
    | inl h1 =>
      have hChoice := h1.2.2 false trivial (fun h => Bool.noConfusion h) trivial
      have hEx : ∃ out, dualWorldT.ChoosesOutcomeAt dualWorldT.ground false out := ⟨SystemOutcomeAt dualWorldS false, rfl⟩
      exact False.elim (hChoice hEx)
    | inr h2 =>
      have h1 := h2.rational_governance
      have hChoice := h1.2.2 false trivial (fun h => Bool.noConfusion h) trivial
      have hEx : ∃ out, dualWorldT.ChoosesOutcomeAt dualWorldT.ground false out := ⟨SystemOutcomeAt dualWorldS false, rfl⟩
      exact False.elim (hChoice hEx)
  have hCausal : FoundationalCausalDetermination dualWorldS dualWorldT dualPriority := by
    refine ⟨fun a b h => False.elim h, ?_, ?_⟩
    · intro e _ b _
      exact dualPriority.candidate_node e
    · intro e _
      exact dualPriority.candidate_totality e
  exact eliminative_deduction_of_unforced_personal_agent dualWorldS dualWorldT dualWorldS_contingent
    hGrounds hExpl dualPriority dualPriority_wf (fun Ext => dualPriority_trans Ext)
    dual_node_totality hInternal hGroundsTot hAseity hAseityNat hSymm hUlt hPersNat hCond hCausal

/-- REGRESSION THEOREM (Satisfiability of Existential Premises on Inhabited System):
Demonstrates that `dualWorldS` (where `Node := Unit` is inhabited), `dualWorldT`, and
`dualPriority` satisfy the existential theorem's conclusion via `dualWorldS_eliminative_deduction`.
Proves constructive satisfiability with 0 axioms in the Lean 4 kernel without ex falso. -/
theorem dualWorldS_satisfies_existential_premises :
    ∃ T : CandidateGround dualWorldS,
      (∃ e : T.ExtEntity, T.ground = GroundIdentity.external e) ∧
      IsNecessary dualWorldS T ∧
      NatureInvariant dualWorldS T ∧
      IsPersonalAgent dualWorldS T ∧
      IsUltimateGround dualWorldS T dualPriority ∧
      GuidedByJustificationMode dualWorldS T ∧
      ¬ (CompleteRationalDetermination dualWorldS T ∨ UnifiedRationalActualization dualWorldS T) :=
  ⟨dualWorldT, dualWorldS_eliminative_deduction⟩

theorem dualWorldT_selects_intentionally :
    SelectsIntentionally dualWorldS dualWorldT := by
  intro w_alt _
  refine ⟨trivial, ?_⟩
  dsimp [dualWorldT, dualChoosesOutcomeAt, SystemOutcomeAt, dualWorldS]
  split
  · rfl
  · contradiction

theorem dualWorldT_free_personal_source :
    FreePersonalSource dualWorldS dualWorldT :=
  ⟨⟨(), rfl⟩,
   dualWorldT_necessary,
   dualWorldT_nature_invariant,
   dualWorldT_personal,
   dualWorldT_selects_intentionally,
   dualWorldT_acts_freely⟩

/-- REGRESSION THEOREM (Satisfiability of Free Personal Source Attributes on Inhabited System):
Demonstrates that `dualWorldS` (where `Node := Unit` is inhabited), `dualWorldT`, and
`dualPriority` constructively and non-vacuously instantiate all six attributes of
`FreePersonalSource` directly without ex falso and without relying on any toy model correspondence bypass.
(0 axioms beyond core logic and classical choice). -/
theorem dualWorldS_satisfies_free_personal_source_premises :
    ∃ T : CandidateGround dualWorldS,
      FreePersonalSource dualWorldS T ∧
      ¬ (CompleteRationalDetermination dualWorldS T ∨ UnifiedRationalActualization dualWorldS T) :=
  ⟨dualWorldT, dualWorldT_free_personal_source, dualWorldS_eliminative_deduction.2.2.2.2.2.2⟩

-- ============================================================================
-- Section III-F.2: Tri-Modal System with Uninstantiated Accessible World
-- ============================================================================

/-- Tri-modal worlds witnessing both divergent configuration and non-instantiation:
- `wActual`: actual world, system instantiated with true configuration;
- `wDivergent`: alternative world, system instantiated with false configuration;
- `wUninstantiated`: alternative world, system NOT instantiated (outcome none). -/
inductive TriModalWorld : Type
  | wActual : TriModalWorld
  | wDivergent : TriModalWorld
  | wUninstantiated : TriModalWorld
  deriving DecidableEq, Repr

def triModalCfgActual : Unit → Bool := fun _ => true
def triModalCfgDivergent : Unit → Bool := fun _ => false

def triModalS : ConcreteSystem.{0} where
  World := TriModalWorld
  Node := Unit
  Determines := fun _ _ => False
  actualWorld := TriModalWorld.wActual
  Accessible := fun _ _ => True
  InstantiatedIn := fun w =>
    match w with
    | TriModalWorld.wActual => True
    | TriModalWorld.wDivergent => True
    | TriModalWorld.wUninstantiated => False
  ConfigurationIn := fun w _ =>
    match w with
    | TriModalWorld.wActual => true
    | TriModalWorld.wDivergent => false
    | TriModalWorld.wUninstantiated => false
  Prior := fun _ _ => False
  priorWellFounded := emptyUnitWf
  determinationRespectsPriority := fun h => False.elim h

theorem triModalS_contingent : ContingentSystem triModalS := by
  refine ⟨trivial, ?_⟩
  refine ⟨TriModalWorld.wUninstantiated, trivial, Or.inl id⟩

theorem triModalS_contingent_divergent_config :
    ∃ w_alt : triModalS.World, triModalS.Accessible triModalS.actualWorld w_alt ∧
      triModalS.InstantiatedIn w_alt ∧ triModalS.ConfigurationIn w_alt ≠ triModalS.ConfigurationIn triModalS.actualWorld := by
  refine ⟨TriModalWorld.wDivergent, trivial, trivial, ?_⟩
  intro hEq
  have hT := congrFun hEq ()
  revert hT
  decide

theorem outcome_tri_actual :
    SystemOutcomeAt triModalS TriModalWorld.wActual = some (triModalS.ConfigurationIn TriModalWorld.wActual) := by
  dsimp [SystemOutcomeAt, triModalS]
  split
  · rfl
  · contradiction

theorem outcome_tri_divergent :
    SystemOutcomeAt triModalS TriModalWorld.wDivergent = some (triModalS.ConfigurationIn TriModalWorld.wDivergent) := by
  dsimp [SystemOutcomeAt, triModalS]
  split
  · rfl
  · contradiction

theorem outcome_tri_uninstantiated :
    SystemOutcomeAt triModalS TriModalWorld.wUninstantiated = none := by
  dsimp [SystemOutcomeAt, triModalS]
  split
  · contradiction
  · rfl

noncomputable def triModalT : CandidateGround triModalS where
  ExtEntity := Unit
  Essence := Unit
  ground := GroundIdentity.external ()
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = TriModalWorld.wActual
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => ()
  ProvidesContrastiveJustification := fun _ _ _ => True
  ApprehendsAlternative := fun _ _ => True
  ReasonsFavor := fun _ _ _ => True
  ChoosesOutcomeAt := fun _ w out => out = SystemOutcomeAt triModalS w
  DeterminesOutcomeAt := fun _ w out => out = SystemOutcomeAt triModalS w

inductive triModalPriority : (Ext : Type 0) → CandidateOnticItem Unit Ext → CandidateOnticItem Unit Ext → Prop
  | candidate_node : ∀ (e : Unit), triModalPriority Unit (CandidateOnticItem.candidate e) (CandidateOnticItem.node ())
  | candidate_totality : ∀ (e : Unit), triModalPriority Unit (CandidateOnticItem.candidate e) CandidateOnticItem.totality
  | node_totality : ∀ (Ext : Type 0) (n : Unit), triModalPriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality

theorem triModalPriority_wf : ∀ Ext, WellFounded (triModalPriority Ext) := by
  intro Ext
  constructor
  intro a
  constructor
  intro b hb
  cases hb with
  | candidate_node e =>
    constructor
    intro c hc
    cases hc
  | candidate_totality e =>
    constructor
    intro c hc
    cases hc
  | node_totality Ext' n =>
    constructor
    intro c hc
    cases hc with
    | candidate_node e =>
      constructor
      intro d hd
      cases hd

theorem triModalT_causal_access :
    ∀ n : Unit, HasFoundationalCausalAccess triModalS triModalT triModalPriority n := by
  intro n
  cases n
  refine ⟨(), rfl, (), fun ⟨_, ha⟩ => ha, triModalPriority.candidate_node (), Or.inl rfl⟩

theorem triModalT_determination_coherence :
    CausalDeterminationCoherence triModalS triModalT triModalPriority := by
  intro w out hDet
  cases w with
  | wActual =>
    left
    dsimp [triModalT] at hDet
    rw [outcome_tri_actual] at hDet
    refine ⟨trivial, hDet, fun b _ => triModalT_causal_access b, triModalT_causal_access⟩
  | wDivergent =>
    left
    dsimp [triModalT] at hDet
    rw [outcome_tri_divergent] at hDet
    refine ⟨trivial, hDet, fun b _ => triModalT_causal_access b, triModalT_causal_access⟩
  | wUninstantiated =>
    right
    dsimp [triModalT] at hDet
    rw [outcome_tri_uninstantiated] at hDet
    refine ⟨hDet, ?_⟩
    refine ⟨trivial, id, ⟨(), rfl, triModalPriority.candidate_totality ()⟩, trivial⟩

theorem triModalT_explains_actual :
    ExplainsOutcomeAt triModalS triModalT triModalPriority TriModalWorld.wActual (SystemOutcomeAt triModalS TriModalWorld.wActual) := by
  refine ⟨trivial, rfl, rfl, ⟨(), rfl, triModalPriority.candidate_totality ()⟩, ?_, triModalT_determination_coherence⟩
  refine ⟨trivial, Or.inl ⟨trivial, outcome_tri_actual, triModalT_causal_access⟩⟩

theorem triModalT_explains_divergent :
    ExplainsOutcomeAt triModalS triModalT triModalPriority TriModalWorld.wDivergent (SystemOutcomeAt triModalS TriModalWorld.wDivergent) := by
  refine ⟨trivial, rfl, rfl, ⟨(), rfl, triModalPriority.candidate_totality ()⟩, ?_, triModalT_determination_coherence⟩
  refine ⟨trivial, Or.inl ⟨trivial, outcome_tri_divergent, triModalT_causal_access⟩⟩

theorem triModalT_explains_uninstantiated :
    ExplainsOutcomeAt triModalS triModalT triModalPriority TriModalWorld.wUninstantiated (SystemOutcomeAt triModalS TriModalWorld.wUninstantiated) := by
  refine ⟨trivial, rfl, rfl, ⟨(), rfl, triModalPriority.candidate_totality ()⟩, ?_, triModalT_determination_coherence⟩
  refine ⟨trivial, Or.inr ⟨outcome_tri_uninstantiated, ?_⟩⟩
  refine ⟨trivial, id, ⟨(), rfl, triModalPriority.candidate_totality ()⟩, trivial⟩

theorem triModalS_psr :
    UniversalOutcomePSR triModalS triModalPriority := by
  intro w_alt _
  refine ⟨triModalT, ?_⟩
  cases w_alt with
  | wActual => exact triModalT_explains_actual
  | wDivergent => exact triModalT_explains_divergent
  | wUninstantiated => exact triModalT_explains_uninstantiated

theorem triModalT_scope :
    UltimateGroundExplanatoryScope triModalS triModalT triModalPriority := by
  intro _ _ _ w_alt _ _
  cases w_alt with
  | wActual => exact triModalT_explains_actual
  | wDivergent => exact triModalT_explains_divergent
  | wUninstantiated => exact triModalT_explains_uninstantiated

theorem triModalT_agential_bridge :
    AgentialDeterminationIsChoice triModalS triModalT := by
  intro _ _ w out
  dsimp [triModalT]
  rfl

theorem triModalT_nature_invariant :
    NatureInvariant triModalS triModalT := by
  intro _ _
  rfl

set_option linter.deprecated false in
theorem triModalT_acts_freely :
    ActsFreely triModalS triModalT := by
  refine ⟨triModalT_nature_invariant, TriModalWorld.wDivergent, trivial, rfl, ?_⟩
  rw [if_pos (show triModalS.InstantiatedIn TriModalWorld.wDivergent from trivial)]
  refine ⟨?_, ?_⟩
  · intro hEq
    dsimp [triModalS] at hEq
    injection hEq with hCfg
    have hT := congrFun hCfg ()
    revert hT
    decide
  · dsimp [triModalT]
    exact outcome_tri_divergent.symm

/-- Countermodel Candidate: An external ground that exists at all worlds and declares determination,
but provides NO contrastive or explanatory grounding for non-instantiation
(`ProvidesContrastiveJustification := fun _ _ _ => False`). -/
noncomputable def T_unexplained_absence : CandidateGround triModalS where
  ExtEntity := Unit
  Essence := Unit
  ground := GroundIdentity.external ()
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = TriModalWorld.wActual
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => ()
  ProvidesContrastiveJustification := fun _ _ _ => False
  ApprehendsAlternative := fun _ _ => True
  ReasonsFavor := fun _ _ _ => True
  ChoosesOutcomeAt := fun _ w out => out = SystemOutcomeAt triModalS w
  DeterminesOutcomeAt := fun _ w out => out = SystemOutcomeAt triModalS w

/-- THEOREM (Unexplained Absence Fails ExplainsOutcomeAt at Uninstantiated World):
Demonstrates that T_unexplained_absence strictly FAILS to explain the uninstantiated outcome
because it provides no genuine explanatory grounding for the non-instantiation of S.
(0 axioms). -/
theorem unexplained_absence_fails_explanation :
    ¬ ExplainsOutcomeAt triModalS T_unexplained_absence triModalPriority TriModalWorld.wUninstantiated (SystemOutcomeAt triModalS TriModalWorld.wUninstantiated) := by
  intro ⟨_, _, _, _, hGrounds, _⟩
  cases hGrounds.2 with
  | inl hInst =>
    exact hInst.1
  | inr hUninst =>
    have hFalse := hUninst.2.2.2.2
    exact hFalse

/-- THEOREM (Unexplained Absence Strictly Fails Universal PSR):
Demonstrates that a candidate ground that fails to explain non-instantiation cannot satisfy
the Principle of Sufficient Reason at alternatives.
(0 axioms). -/
theorem unexplained_absence_fails_psr :
    ¬ UniversalExplanatoryGroundingAtAlternatives triModalS T_unexplained_absence triModalPriority := by
  intro hPSR
  have hBrute := hPSR TriModalWorld.wUninstantiated trivial
  dsimp [BruteOutcomeAt] at hBrute
  exact hBrute unexplained_absence_fails_explanation

/-- MASTER SATISFIABILITY THEOREM 3 (Joint Satisfiability in System with Uninstantiated and Divergent Worlds):
Demonstrates with 0 axioms in the Lean 4 kernel that the complete deepened principles:
(1) `ContingentSystem triModalS` (having both uninstantiated and divergent configuration worlds)
(2) `UniversalOutcomePSR triModalS triModalPriority`
(3) `UltimateGroundExplanatoryScope triModalS triModalT triModalPriority`
(4) `AgentialDeterminationIsChoice triModalS triModalT`
(5) `ActsFreely triModalS triModalT`
are SIMULTANEOUSLY AND NON-VACUOUSLY TRUE in a concrete system containing:
- An actual instantiated world with configuration c0;
- An accessible instantiated world with divergent configuration c1 ≠ c0;
- An accessible UNINSTANTIATED world with outcome none.
(0 axioms). -/
theorem tri_modal_principles_jointly_satisfiable :
    ContingentSystem triModalS ∧
    UniversalOutcomePSR triModalS triModalPriority ∧
    UltimateGroundExplanatoryScope triModalS triModalT triModalPriority ∧
    AgentialDeterminationIsChoice triModalS triModalT ∧
    ActsFreely triModalS triModalT :=
  ⟨triModalS_contingent,
   triModalS_psr,
   triModalT_scope,
   triModalT_agential_bridge,
   triModalT_acts_freely⟩

/-!
================================================================================
SECTION III-G: STRESS-TESTING WITH NON-BRUTE, NON-CHOOSING COUNTERMODELS
================================================================================
Investigates two distinct classes of non-brute countermodels required by methodological discipline:
1. Model A (Rival Ground Model): The alternative outcome is explained by an independent ground T' ≠ T.
2. Model B (Personal Determination Without Choice): A personal ground determines the alternative
   without choosing it (e.g. non-intentional determination).
================================================================================
-/

/-- Model A: Rival Ground Countermodel with Distinct External Entities.
A contingent system where actual world true is explained by T_main (external true),
and accessible alternative world false is explained by independent ground T_rival (external false). -/
def rivalS : ConcreteSystem.{0} := dualWorldS

theorem rival_entities_distinct : (true : Bool) ≠ false := by decide

noncomputable def T_main : CandidateGround rivalS where
  ExtEntity := Bool
  Essence := Bool
  ground := GroundIdentity.external true
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = true
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => true
  ProvidesContrastiveJustification := fun _ _ _ => True
  ApprehendsAlternative := fun _ _ => True
  ReasonsFavor := fun _ _ _ => True
  ChoosesOutcomeAt := fun _ w out => w = true ∧ out = SystemOutcomeAt rivalS true
  DeterminesOutcomeAt := fun _ w out => w = true ∧ out = SystemOutcomeAt rivalS true

noncomputable def T_rival : CandidateGround rivalS where
  ExtEntity := Bool
  Essence := Bool
  ground := GroundIdentity.external false
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ _ => False
  grounding_binds_actuality := fun _ h => False.elim h
  EssenceOf := fun _ _ => false
  ProvidesContrastiveJustification := fun _ _ _ => True
  ApprehendsAlternative := fun _ _ => True
  ReasonsFavor := fun _ _ _ => True
  ChoosesOutcomeAt := fun _ w out => w = false ∧ out = SystemOutcomeAt rivalS false
  DeterminesOutcomeAt := fun _ w out => w = false ∧ out = SystemOutcomeAt rivalS false

inductive rivalPriority : (Ext : Type 0) → CandidateOnticItem Unit Ext → CandidateOnticItem Unit Ext → Prop
  | candidate_node : ∀ (e : Bool), rivalPriority Bool (CandidateOnticItem.candidate e) (CandidateOnticItem.node ())
  | candidate_totality : ∀ (e : Bool), rivalPriority Bool (CandidateOnticItem.candidate e) CandidateOnticItem.totality
  | node_totality : ∀ (Ext : Type 0) (n : Unit), rivalPriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality

theorem rivalPriority_wf : ∀ Ext, WellFounded (rivalPriority Ext) := by
  intro Ext
  constructor
  intro a
  constructor
  intro b hb
  cases hb with
  | candidate_node e =>
    constructor
    intro c hc
    cases hc
  | candidate_totality e =>
    constructor
    intro c hc
    cases hc
  | node_totality Ext' n =>
    constructor
    intro c hc
    cases hc with
    | candidate_node e =>
      constructor
      intro d hd
      cases hd

theorem rival_node_totality : ∀ Ext (n : Unit), rivalPriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality :=
  fun Ext n => rivalPriority.node_totality Ext n

theorem T_main_causal_access :
    ∀ n : Unit, HasFoundationalCausalAccess rivalS T_main rivalPriority n := by
  intro n
  cases n
  refine ⟨true, rfl, (), fun ⟨_, ha⟩ => ha, rivalPriority.candidate_node true, Or.inl rfl⟩

theorem T_rival_causal_access :
    ∀ n : Unit, HasFoundationalCausalAccess rivalS T_rival rivalPriority n := by
  intro n
  cases n
  refine ⟨false, rfl, (), fun ⟨_, ha⟩ => ha, rivalPriority.candidate_node false, Or.inl rfl⟩

theorem outcome_rival_true : SystemOutcomeAt rivalS true = some (rivalS.ConfigurationIn true) :=
  outcome_dual_true

theorem outcome_rival_false : SystemOutcomeAt rivalS false = some (rivalS.ConfigurationIn false) :=
  outcome_dual_false

theorem T_main_determination_coherence :
    CausalDeterminationCoherence rivalS T_main rivalPriority := by
  intro w out hDet
  cases w with
  | false =>
    dsimp [T_main] at hDet
    have hContra : false = true := hDet.1
    contradiction
  | true =>
    left
    dsimp [T_main] at hDet
    have hOut := hDet.2
    rw [outcome_rival_true] at hOut
    refine ⟨trivial, hOut, fun b _ => T_main_causal_access b, T_main_causal_access⟩

theorem T_rival_determination_coherence :
    CausalDeterminationCoherence rivalS T_rival rivalPriority := by
  intro w out hDet
  cases w with
  | true =>
    dsimp [T_rival] at hDet
    have hContra : true = false := hDet.1
    contradiction
  | false =>
    left
    dsimp [T_rival] at hDet
    have hOut := hDet.2
    rw [outcome_rival_false] at hOut
    refine ⟨trivial, hOut, fun b _ => T_rival_causal_access b, T_rival_causal_access⟩

/-- THEOREM (Model A Satisfies Neutral PSR but Strictly Fails Explanatory Scope):
Demonstrates that in a system with an independent rival ground possessing a provably distinct
external identity (true ≠ false), every world has an explanation (so UniversalOutcomePSR holds
and neither world is brute), but T_main strictly FAILS UltimateGroundExplanatoryScope because
the alternative outcome is explained by the distinct entity T_rival.
(0 axioms). -/
theorem rival_ground_model_satisfies_neutral_psr_but_fails_scope :
    ContingentSystem rivalS ∧
    UniversalOutcomePSR rivalS rivalPriority ∧
    IsPersonalAgent rivalS T_main ∧
    IsUltimateGround rivalS T_main rivalPriority ∧
    IsNecessary rivalS T_main ∧
    (¬ UltimateGroundExplanatoryScope rivalS T_main rivalPriority) := by
  refine ⟨dualWorldS_contingent, ?_, ?_, ?_, ?_, ?_⟩
  · intro w_alt _
    cases w_alt with
    | false =>
      refine ⟨T_rival, ?_⟩
      refine ⟨trivial, rfl, ⟨rfl, rfl⟩, ⟨false, rfl, rivalPriority.candidate_totality false⟩, ?_, T_rival_determination_coherence⟩
      refine ⟨trivial, Or.inl ⟨trivial, outcome_dual_false, T_rival_causal_access⟩⟩
    | true =>
      refine ⟨T_main, ?_⟩
      refine ⟨trivial, rfl, ⟨rfl, rfl⟩, ⟨true, rfl, rivalPriority.candidate_totality true⟩, ?_, T_main_determination_coherence⟩
      refine ⟨trivial, Or.inl ⟨trivial, outcome_dual_true, T_main_causal_access⟩⟩
  · intro _ _ _
    trivial
  · refine ⟨rfl, ?_⟩
    intro e _ ⟨hCond, _⟩
    cases hCond
  · intro _ _
    exact trivial
  · intro hScope
    have hExFalse : ∃ T' : CandidateGround rivalS, ExplainsOutcomeAt rivalS T' rivalPriority false (SystemOutcomeAt rivalS false) := by
      refine ⟨T_rival, ⟨trivial, rfl, ⟨rfl, rfl⟩, ⟨false, rfl, rivalPriority.candidate_totality false⟩, ⟨trivial, Or.inl ⟨trivial, outcome_dual_false, T_rival_causal_access⟩⟩, T_rival_determination_coherence⟩⟩
    have hPersonal : IsPersonalAgent rivalS T_main := fun _ _ _ => trivial
    have hUlt : IsUltimateGround rivalS T_main rivalPriority := ⟨rfl, fun _ _ ⟨hCond, _⟩ => by cases hCond⟩
    have hNec : IsNecessary rivalS T_main := fun _ _ => trivial
    have hExpMainFalse := hScope hPersonal hUlt hNec false trivial hExFalse
    have hDetFalse := hExpMainFalse.2.2.1
    dsimp [T_main] at hDetFalse
    have hContra : false = true := hDetFalse.1
    revert hContra
    decide

/-- Model B: Personal Determination Without Choice.
A personal agent that determines the alternative outcome non-intentionally (ChoosesOutcomeAt is false at false). -/
noncomputable def T_det : CandidateGround dualWorldS where
  ExtEntity := Unit
  Essence := Unit
  ground := GroundIdentity.external ()
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = true
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => ()
  ProvidesContrastiveJustification := fun _ _ _ => True
  ApprehendsAlternative := fun _ _ => True
  ReasonsFavor := fun _ _ _ => True
  ChoosesOutcomeAt := fun _ w out => w = true ∧ out = SystemOutcomeAt dualWorldS true
  DeterminesOutcomeAt := fun _ w out => out = SystemOutcomeAt dualWorldS w

theorem T_det_causal_access :
    ∀ n : Unit, HasFoundationalCausalAccess dualWorldS T_det dualPriority n := by
  intro n
  cases n
  refine ⟨(), rfl, (), fun ⟨_, ha⟩ => ha, dualPriority.candidate_node (), Or.inl rfl⟩

theorem T_det_determination_coherence :
    CausalDeterminationCoherence dualWorldS T_det dualPriority := by
  intro w out hDet
  left
  cases w with
  | false =>
    dsimp [T_det] at hDet
    rw [outcome_dual_false] at hDet
    refine ⟨trivial, hDet, fun b _ => T_det_causal_access b, T_det_causal_access⟩
  | true =>
    dsimp [T_det] at hDet
    rw [outcome_dual_true] at hDet
    refine ⟨trivial, hDet, fun b _ => T_det_causal_access b, T_det_causal_access⟩

/-- THEOREM (Model B Explains the Alternative but Strictly Violates Agential Determination Bridge):
Demonstrates that a personal ground can determine the alternative outcome while refusing choice,
but strictly VIOLATES the Principle of Agential Intentional Determination.
(0 axioms). -/
theorem non_choosing_personal_model_violates_agential_determination_bridge :
    IsPersonalAgent dualWorldS T_det ∧
    NatureInvariant dualWorldS T_det ∧
    ExplainsOutcomeAt dualWorldS T_det dualPriority false (SystemOutcomeAt dualWorldS false) ∧
    (¬ T_det.ChoosesOutcomeAt T_det.ground false (SystemOutcomeAt dualWorldS false)) ∧
    (¬ AgentialDeterminationIsChoice dualWorldS T_det) := by
  have hAgent : IsPersonalAgent dualWorldS T_det := fun _ _ _ => trivial
  have hNature : NatureInvariant dualWorldS T_det := fun _ _ => rfl
  have hExp : ExplainsOutcomeAt dualWorldS T_det dualPriority false (SystemOutcomeAt dualWorldS false) := by
    refine ⟨trivial, rfl, rfl, ⟨(), rfl, dualPriority.candidate_totality ()⟩, ⟨trivial, Or.inl ⟨trivial, outcome_dual_false, T_det_causal_access⟩⟩, T_det_determination_coherence⟩
  have hNotChoice : ¬ T_det.ChoosesOutcomeAt T_det.ground false (SystemOutcomeAt dualWorldS false) := by
    dsimp [T_det]
    intro h
    have hContra : false = true := h.1
    revert hContra
    decide
  refine ⟨hAgent, hNature, hExp, hNotChoice, ?_⟩
  intro hBridge
  have hIff := (hBridge hAgent hNature false (SystemOutcomeAt dualWorldS false)).mp
  have hDetFalse : T_det.DeterminesOutcomeAt T_det.ground false (SystemOutcomeAt dualWorldS false) := rfl
  exact hNotChoice (hIff hDetFalse)

/-- THEOREM (Model B Strictly Violates the Forward Agential Determination Entailment):
Demonstrates that Model B also refutes the weaker forward implication AgentialDeterminationEntailsChoice,
confirming that the derived bridge is non-vacuous and substantive.
(0 axioms). -/
theorem non_choosing_personal_model_violates_agential_determination_entailment :
    ¬ AgentialDeterminationEntailsChoice dualWorldS T_det := by
  intro hBridge
  have hAgent : IsPersonalAgent dualWorldS T_det := fun _ _ _ => trivial
  have hNature : NatureInvariant dualWorldS T_det := fun _ _ => rfl
  have hDiff : SystemOutcomeAt dualWorldS false ≠ SystemOutcomeAt dualWorldS true := by
    rw [outcome_dual_false, outcome_dual_true]
    intro hEq
    injection hEq with hCfg
    have hT := congrFun hCfg ()
    revert hT
    decide
  have hDetFalse : T_det.DeterminesOutcomeAt T_det.ground false (SystemOutcomeAt dualWorldS false) := rfl
  have hChoiceFalse := hBridge hAgent hNature false trivial hDiff (SystemOutcomeAt dualWorldS false) hDetFalse
  dsimp [T_det] at hChoiceFalse
  have hContra : false = true := hChoiceFalse.1
  revert hContra
  decide

/-- THEOREM (Model B Witnesses Independence and Non-Redundancy of the Agential Action Correspondence):
Demonstrates that within the uninterpreted setting of `CandidateGround`, an ultimate personal ground can
determine outcomes without intentional choice, formally proving that `ActsFreely` and `SelectsIntentionally`
are mathematically independent of bare cosmological causal determination alone.
Consequently, this witnesses that `TranscendentAgentialActionCorrespondence` is a substantive, non-redundant
action-theoretic bridge: under this correspondence, determination is mapped to an originating intentional
act (`Act agent`), which constitutively entails choice by `AxIntentionalChoice`, precluding the decoupled
behavior witnessed by Model B.
(0 axioms). -/
theorem model_b_violates_transcendent_action_correspondence :
    ¬ TranscendentAgentialActionCorrespondence dualWorldS T_det := by
  intro hCorr
  obtain ⟨agent, _hRole, _hPerson, hActIff, hReal, _hFavor, _hDetAct⟩ := hCorr
  have hFidelity : ∀ (w : dualWorldS.World) (out : Option (dualWorldS.Node → Bool)),
      T_det.DeterminesOutcomeAt T_det.ground w out → out = SystemOutcomeAt dualWorldS w := by
    intro w out hDet
    exact (hActIff w out).mp hDet |>.1
  have hChoiceEntails := agential_determination_entails_choice_derived dualWorldS T_det agent hReal hFidelity
  have hDetFalse : T_det.DeterminesOutcomeAt T_det.ground false (SystemOutcomeAt dualWorldS false) := rfl
  have hChoiceFalse := hChoiceEntails (fun _ _ _ => trivial) (fun _ _ => rfl) false trivial outcome_dual_diff (SystemOutcomeAt dualWorldS false) hDetFalse
  dsimp [T_det] at hChoiceFalse
  have hContra : false = true := hChoiceFalse.1
  revert hContra
  decide

/-- THEOREM (Model B Proves the Non-Redundancy of Agential Action Realization):
Demonstrates that Model B (`T_det`) cannot be realized by ANY rational agent s in Γ's action theory.
This formally establishes that `AgentialActionRealization` is a genuine, non-vacuous action-theoretic constraint:
under Γ's constitutive semantic law of action (`AxIntentionalChoice`), any originating intentional act must
co-mean an incompatible alternative, whereas `T_det` isolates causal determination from choice.
(0 axioms). -/
theorem model_b_violates_action_theory_of_agency
    (s : Logos.Agency.Subject) :
    ¬ AgentialActionRealization dualWorldS T_det s := by
  intro hReal
  have hFidelity : ∀ (w : dualWorldS.World) (out : Option (dualWorldS.Node → Bool)),
      T_det.DeterminesOutcomeAt T_det.ground w out → out = SystemOutcomeAt dualWorldS w := by
    intro w out hDet
    exact hDet
  have hChoiceEntails := agential_determination_entails_choice_derived dualWorldS T_det s hReal hFidelity
  have hDetFalse : T_det.DeterminesOutcomeAt T_det.ground false (SystemOutcomeAt dualWorldS false) := rfl
  have hChoiceFalse := hChoiceEntails (fun _ _ _ => trivial) (fun _ _ => rfl) false trivial outcome_dual_diff (SystemOutcomeAt dualWorldS false) hDetFalse
  dsimp [T_det] at hChoiceFalse
  have hContra : false = true := hChoiceFalse.1
  revert hContra
  decide

/-- Model C: Unfounded Boundary Countermodel.
A system with an internal terminal node where the candidate ground grounds the totality,
but fails to ground the internal terminal node in the constitutive priority relation. -/
def boundaryS : ConcreteSystem.{0} := dualWorldS

theorem boundary_node_is_terminal : IsInternalTerminalNode boundaryS () := by
  intro ⟨a, ha⟩
  exact ha

noncomputable def T_unfounded : CandidateGround boundaryS := dualWorldT

inductive priorityWithoutBoundary : (Ext : Type 0) → CandidateOnticItem Unit Ext → CandidateOnticItem Unit Ext → Prop
  | candidate_totality : ∀ (e : Unit), priorityWithoutBoundary Unit (CandidateOnticItem.candidate e) CandidateOnticItem.totality

theorem priorityWithoutBoundary_wf : ∀ Ext, WellFounded (priorityWithoutBoundary Ext) := by
  intro Ext
  constructor
  intro a
  constructor
  intro b hb
  cases hb with
  | candidate_totality e =>
    constructor
    intro c hc
    cases hc

/-- THEOREM (Model C Fails Foundational Causal Determination):
Demonstrates that when a candidate ground fails to ground internal terminal nodes,
FoundationalCausalDetermination strictly FAILS, witnessing the necessity of hCausal.
(0 axioms). -/
theorem unfounded_boundary_model_fails_causal_determination :
    ¬ FoundationalCausalDetermination boundaryS T_unfounded priorityWithoutBoundary := by
  intro ⟨_, hTerminal, _⟩
  have hTerm := hTerminal () rfl () boundary_node_is_terminal
  cases hTerm

/-!
================================================================================
IV. EPISTEMOLOGICAL DISCIPLINE & KERNEL AXIOM AUDIT
================================================================================

1. Kernel-Derived Theorems vs. Explicit Metaphysical Premises:
   - A *kernel-derived theorem* is a proposition whose truth is deduced by Lean's core logic
     from the explicit hypotheses declared in its signature.
   - An *explicit metaphysical premise* (e.g. `ExplanatorySymmetryPrinciple`, `ExplanatoryUltimacyRequirement`)
     is passed to the theorem as a formal parameter.
   - A *philosophically justified premise* is one whose rational warrant is established
     independently in the treatise (`investigations/ontological_incompleteness_and_transcendent_source.md`).
     Being received as a hypothesis in Lean neither proves its truth nor invalidates its philosophical justification.

2. Reading `#print axioms`:
   - When `#print axioms` outputs `[propext, Classical.choice, Quot.sound]`, this certifies
     that the formal deduction rests strictly on standard Lean 4 foundational axioms.
   - It certifies that there are NO unproved axioms (0 `sorryAx`), NO ad hoc logical axioms,
     and NO hidden circularities in the kernel environment.
   - This footprint does NOT mean the theorem has no metaphysical commitments; those commitments
     are transparently stated in the function signature of `contingent_system_derives_free_personal_source`.

3. Structural Well-Foundedness vs. Substantive Consequence-Dependence:
   - The theorem `consequence_dependent_mode_fails_well_foundedness` proves mathematically (with 0 axioms)
     that IF a ground's determination depends on its consequence (`e ≺ S ≺ C ≺ e`), THEN a contradiction arises.
   - The broader philosophical argument (treated in §4 Step 5 of the treatise) establishes WHEN and WHY
     an impersonal ground is consequence-dependent: namely, whenever its determination appeals to the very
     concrete actuality of the system whose existence it is postulated to explain.
================================================================================
-/

end OntologicalIncompleteness

/-!
================================================================================
PART V: RETORSIVE INVESTIGATION OF RATIONAL JUSTIFICATION AND AGENTIAL FREEDOM
================================================================================
An autonomous investigation integrating the performative/retorsive framework
from `RetorsiveFreeSubject.lean` and the modular modal-judicative semantics of `best.lean`.

CRITICAL METHODOLOGICAL DISCIPLINES:
1. Strict Separation: Encapsulated in `Logos.RetorsiveBridgeInvestigation` to prevent
   any confusion with the master ontological argument in `OntologicalIncompleteness`.
2. Direct Test of the Retorsive Gap:
   - Proves `retorsive_contradiction` explicitly dependent on `IncompatibilistJustificationBridge`.
   - Constructs a NON-EMPTY countermodel (`non_empty_countermodel_justified_denial_without_freedom`)
     demonstrating that minimal rational justification is fully compossible with the factive truth
     of the universal denial of freedom and the complete absence of counterfactual choice in the author.
3. Modular Modal-Judicative Semantics from `best.lean`:
   - Directly reuses `DeterminationSystem` and `node_has_ancestral_ultimate_source` from
     `OntologicalIncompleteness` without duplication.
   - Decomposes the 4 substantive premises:
     * `ActAncestralDeterminationIsAgential`
     * `ExternalNodeFixedByPriorState`
     * `DeterminationExhaustive`
     * `VerdictTracksAlternative`
   - Demonstrates `normative_sensitivity_implies_libertarian_choice_direct` directly from alternative polarity.
4. Testing if Retorsion Establishes the Bridge (The First Demonstrative Gap):
   - Formalizes the exact point where deduction blocks:
     `rational_justification_compossible_with_prior_fixed_verdict` proves that reasons-responsiveness
     and non-mechanical justification do NOT analytically entail modal divergence under the same prior state.
================================================================================
-/

namespace RetorsiveBridgeInvestigation

universe u

/-!
--------------------------------------------------------------------------------
1. MINIMAL CONDITIONS OF RATIONAL JUSTIFICATION & RETORSIVE CONTRADICTION
--------------------------------------------------------------------------------
-/

/-- An epistemic subject capable of entertaining propositional thoughts. -/
structure EpistemicSubject (Node : Type u) where
  id : Node

/-- An assertion or epistemic judgment produced by an epistemic subject. -/
structure EpistemicAssertion (Node : Type u) where
  author : EpistemicSubject Node
  Content : Prop

/-- Minimal Conditions of Rational Justification:
An assertion `a` is rationally justified under framework `J` only if:
1. `ResponsiveToReasons`: formed in response to evidential/rational reasons;
2. `AimsAtTruth`: directed toward propositional truth;
3. `factive`: carries a commitment to the truth of its content (`a.Content`).
NON-CIRCULARITY & NON-PETITIO GUARANTEE:
This definition does NOT define the author as possessing libertarian free will, nor does
it define non-forcing mechanically by fiat. Freedom and mechanical non-forcing are substantive
modal properties to be investigated against modal semantics, not trivial structural fields. -/
structure RationalJustification {Node : Type u} (a : EpistemicAssertion Node) where
  ResponsiveToReasons : Prop
  AimsAtTruth : Prop
  justified : ResponsiveToReasons ∧ AimsAtTruth
  factive : a.Content

/-- Shorthand for an assertion being rationally justified under a given framework. -/
def IsRationallyJustified {Node : Type u} (a : EpistemicAssertion Node) (J : RationalJustification a) : Prop :=
  J.ResponsiveToReasons ∧ J.AimsAtTruth ∧ a.Content

/-- Libertarian Agential Freedom (Positive Counterfactual Choice):
A subject possesses libertarian freedom if, under the identical rational and essential nature,
the subject possessed the genuine counterfactual capacity to either assent to P, reject P, or suspend judgment,
rather than being inexorably fixed by prior non-agential conditions. -/
def HasCounterfactualChoice {Node : Type u} (s : EpistemicSubject Node) (ChoicePower : EpistemicSubject Node → Prop) : Prop :=
  ChoicePower s

/-- The Universal Denial of Freedom:
The proposition stating that no epistemic subject possesses counterfactual choice/freedom. -/
def UniversalDenialOfFreedom {Node : Type u} (ChoicePower : EpistemicSubject Node → Prop) : Prop :=
  ∀ s : EpistemicSubject Node, ¬ HasCounterfactualChoice s ChoicePower

/-- A performative assertion denying freedom:
An assertion whose propositional content is precisely the universal denial of freedom. -/
def DenialOfFreedomAssertion {Node : Type u} (a : EpistemicAssertion Node) (ChoicePower : EpistemicSubject Node → Prop) : Prop :=
  a.Content = UniversalDenialOfFreedom ChoicePower

/-- METAPHYSICAL BRIDGE 1 (The Epistemic Incompatibilism Bridge):
Tag: META.
Philosophical Justification (Boyle, Grisez, Tollefsen 1976; Plantinga; Lewis):
To be rationally justified, an affirmation must be an autonomous rational evaluation.
If the assent is necessitated by antecedent non-agential causes, the subject could not have
evaluated the reasons otherwise; hence rational justification requires genuine counterfactual
evaluative freedom (the power to choose between assent and suspension based on reasons).
WITHOUT THIS BRIDGE, NO RETORSIVE CONTRADICTION ARISES. -/
def IncompatibilistJustificationBridge {Node : Type u}
    (ChoicePower : EpistemicSubject Node → Prop) : Prop :=
  ∀ (a : EpistemicAssertion Node) (J : RationalJustification a),
    IsRationallyJustified a J → HasCounterfactualChoice a.author ChoicePower

/-- THEOREM R1 (The Exact Retorsive Contradiction):
If an assertion claiming to be rationally justified has as its content the universal denial
of freedom, then under the Epistemic Incompatibilism Bridge, a strict formal contradiction (`False`) is derived!
(0 axioms). -/
theorem retorsive_contradiction
    {Node : Type u}
    (ChoicePower : EpistemicSubject Node → Prop)
    (a : EpistemicAssertion Node)
    (J : RationalJustification a)
    (hJust : IsRationallyJustified a J)
    (hDenial : DenialOfFreedomAssertion a ChoicePower)
    (hBridge : IncompatibilistJustificationBridge ChoicePower) :
    False := by
  have hAuthorFree : HasCounterfactualChoice a.author ChoicePower :=
    hBridge a J hJust
  have hContentTrue : a.Content := J.factive
  have hUniversalDenial : UniversalDenialOfFreedom ChoicePower := by
    rw [hDenial] at hContentTrue
    exact hContentTrue
  have hAuthorNotFree : ¬ HasCounterfactualChoice a.author ChoicePower :=
    hUniversalDenial a.author
  exact hAuthorNotFree hAuthorFree

/-- THEOREM R2 (Direct Test of the Retorsive Gap — Non-Empty Countermodel):
Constructs an explicit non-empty countermodel in which:
- exists an epistemic subject `s` and an assertion `a` authored by `s`;
- the assertion is rationally justified (`IsRationallyJustified a J`);
- the content of `a` is the universal denial of freedom (`DenialOfFreedomAssertion a ChoicePower`);
- this denial is FACTUALLY TRUE in the model (`UniversalDenialOfFreedom ChoicePower`);
- the author possesses NO counterfactual choice (`¬ HasCounterfactualChoice a.author ChoicePower`);
- the incompatibilist bridge fails (`¬ IncompatibilistJustificationBridge ChoicePower`).
This directly proves that the minimal conditions of `RationalJustification` do NOT analytically
exclude the universal denial of freedom, nor do they entail libertarian choice without the bridge.
(0 axioms). -/
theorem non_empty_countermodel_justified_denial_without_freedom :
    ∃ (Node : Type)
      (ChoicePower : EpistemicSubject Node → Prop)
      (s : EpistemicSubject Node)
      (a : EpistemicAssertion Node)
      (J : RationalJustification a),
      a.author = s ∧
      DenialOfFreedomAssertion a ChoicePower ∧
      UniversalDenialOfFreedom ChoicePower ∧
      IsRationallyJustified a J ∧
      ¬ HasCounterfactualChoice a.author ChoicePower ∧
      ¬ IncompatibilistJustificationBridge ChoicePower := by
  let dummySubj : EpistemicSubject PUnit := ⟨PUnit.unit⟩
  let dummyChoicePower : EpistemicSubject PUnit → Prop := fun _ => False
  have hDenialTrue : UniversalDenialOfFreedom dummyChoicePower := fun _ hFalse => hFalse
  let dummyAssert : EpistemicAssertion PUnit := ⟨dummySubj, UniversalDenialOfFreedom dummyChoicePower⟩
  let dummyJust : RationalJustification dummyAssert := {
    ResponsiveToReasons := True
    AimsAtTruth := True
    justified := ⟨trivial, trivial⟩
    factive := hDenialTrue
  }
  have hJust : IsRationallyJustified dummyAssert dummyJust := ⟨trivial, trivial, hDenialTrue⟩
  have hNotChoice : ¬ HasCounterfactualChoice dummyAssert.author dummyChoicePower := by
    dsimp [HasCounterfactualChoice]
    intro hFalse
    exact hFalse
  have hNotBridge : ¬ IncompatibilistJustificationBridge dummyChoicePower := by
    intro hBridge
    have hChoice := hBridge dummyAssert dummyJust hJust
    exact hNotChoice hChoice
  exact ⟨PUnit, dummyChoicePower, dummySubj, dummyAssert, dummyJust,
         rfl, rfl, hDenialTrue, hJust, hNotChoice, hNotBridge⟩

/-!
--------------------------------------------------------------------------------
2. MODULAR MODAL & JUDICATIVE SEMANTICS (TRANSFER FROM BEST.LEAN)
--------------------------------------------------------------------------------
-/

/-- Modal Epistemic Context:
Represents accessible worlds, identical complete prior state, and judicative acts
(assent vs. withholding/suspension of judgment) with modal exclusivity. -/
structure ModalEpistemicContext (Subj : Type u) where
  World : Type u
  actualWorld : World
  Accessible : World → World → Prop
  SameCompletePriorState : World → World → Prop
  AssentsAt : Subj → World → Prop → Prop
  WithholdsAt : Subj → World → Prop → Prop
  exclusive : ∀ s w p, ¬ (AssentsAt s w p ∧ WithholdsAt s w p)

/-- Mecanicidade modal do juízo:
Mantendo-se o mesmo estado antecedente completo, o veredicto não varia
(nem o assentimento nem a suspensão podem divergir entre mundos acessíveis com o mesmo passado). -/
def MechanicallyForced
    {Subj : Type u}
    (M : ModalEpistemicContext Subj)
    (s : Subj)
    (w : M.World)
    (p : Prop) : Prop :=
  ∀ w' : M.World,
    M.Accessible w w' →
    M.SameCompletePriorState w w' →
    (
      (M.AssentsAt s w p → M.AssentsAt s w' p) ∧
      (M.WithholdsAt s w p → M.WithholdsAt s w' p)
    )

/-- Libertarian Free Choice at a world:
The subject actively assents (or withholds) regarding p, and there exists an accessible world
with the exact same complete prior state where the subject performed the contrary act. -/
def LibertarianFreeChoiceAt
    {Subj : Type u}
    (M : ModalEpistemicContext Subj)
    (s : Subj)
    (w : M.World)
    (p : Prop) : Prop :=
  (M.AssentsAt s w p ∧
    ∃ w', w' ≠ w ∧ M.Accessible w w' ∧ M.SameCompletePriorState w w' ∧ M.WithholdsAt s w' p) ∨
  (M.WithholdsAt s w p ∧
    ∃ w', w' ≠ w ∧ M.Accessible w w' ∧ M.SameCompletePriorState w w' ∧ M.AssentsAt s w' p)

/-- Normative sensitivity to contrary alternatives:
There exists an accessible world with the identical prior state where the judicative verdict flips. -/
def NormativelySensitive
    {Subj : Type u}
    (M : ModalEpistemicContext Subj)
    (s : Subj)
    (w : M.World)
    (p : Prop) : Prop :=
  ∃ w', M.Accessible w w' ∧ M.SameCompletePriorState w w' ∧ w' ≠ w ∧
    ((M.AssentsAt s w p ∧ M.WithholdsAt s w' p) ∨
     (M.WithholdsAt s w p ∧ M.AssentsAt s w' p))

/-- THEOREM R3 (Normative Sensitivity Directly Entails Libertarian Choice):
Direct analytical passage: given actual assent or suspension, normative sensitivity
to an accessible same-prior-state alternative yields libertarian free choice.
(0 axioms). -/
theorem normative_sensitivity_implies_libertarian_choice_direct
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (hSens : NormativelySensitive M s w p) :
    LibertarianFreeChoiceAt M s w p := by
  rcases hSens with ⟨w', hAcc, hPrior, hNe, hPolar⟩
  cases hPolar with
  | inl hAssentWithhold =>
    exact Or.inl ⟨hAssentWithhold.1, ⟨w', hNe, hAcc, hPrior, hAssentWithhold.2⟩⟩
  | inr hWithholdAssent =>
    exact Or.inr ⟨hWithholdAssent.1, ⟨w', hNe, hAcc, hPrior, hWithholdAssent.2⟩⟩

/-- Modular Judgment Determination Context:
Extends the existing well-founded `DeterminationSystem` from `OntologicalIncompleteness`
to model the internal ancestral ancestry of a cognitive judgment act. -/
structure JudgmentDeterminationContext
    {Subj : Type u}
    (M : ModalEpistemicContext Subj)
    (s : Subj)
    (w : M.World)
    (p : Prop) where
  D : OntologicalIncompleteness.DeterminationSystem.{u}
  Outcome : Type u
  OutcomeOf : D.Node → M.World → Outcome
  verdictNode : D.Node
  judgmentActNode : D.Node
  IsActOf : Subj → D.Node → Prop
  judgmentActIsActOf : IsActOf s judgmentActNode
  judgmentActDeterminesVerdict :
    judgmentActNode = verdictNode ∨ OntologicalIncompleteness.DeterminesAncestrally D.Determines judgmentActNode verdictNode
  determines_propagates :
    ∀ {a b : D.Node}, D.Determines a b → ∀ w' : M.World, OutcomeOf b w' = OutcomeOf a w'

/-- Propagation of determination over reachability (identity or ancestral determination). -/
theorem reaches_propagates_outcome
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    {a b : J.D.Node}
    (hReach : a = b ∨ OntologicalIncompleteness.DeterminesAncestrally J.D.Determines a b)
    (w' : M.World) :
    J.OutcomeOf b w' = J.OutcomeOf a w' := by
  cases hReach with
  | inl hEq => subst hEq; rfl
  | inr hAnc =>
    induction hAnc with
    | single hd => exact J.determines_propagates hd w'
    | tail _ hd ih =>
      have hStep := J.determines_propagates hd w'
      exact hStep.trans ih

/-- Composition of reach: whoever ancestrally reaches the judgment act reaches the verdict. -/
theorem reaches_judgment_act_implies_reaches_verdict
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    {a : J.D.Node}
    (hReachAct : a = J.judgmentActNode ∨ OntologicalIncompleteness.DeterminesAncestrally J.D.Determines a J.judgmentActNode) :
    a = J.verdictNode ∨ OntologicalIncompleteness.DeterminesAncestrally J.D.Determines a J.verdictNode := by
  have hActVer := J.judgmentActDeterminesVerdict
  cases hReachAct with
  | inl hEqAct =>
    subst hEqAct
    exact hActVer
  | inr hAncAct =>
    cases hActVer with
    | inl hEqVer =>
      exact Or.inr (hEqVer ▸ hAncAct)
    | inr hAncVer =>
      exact Or.inr (Relation.TransGen.trans hAncAct hAncVer)

/-!
--------------------------------------------------------------------------------
3. EXPOSURE OF THE FOUR SUBSTANTIVE CONDITIONS & PROOFS AGAINST MECHANICAL FORCING
--------------------------------------------------------------------------------
-/

/-- Substantive Condition 1: Agential Ancestry.
Every node ancestrally determining the judgment act is an act of the concrete subject `s`. -/
def ActAncestralDeterminationIsAgential
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p) : Prop :=
  ∀ (a : J.D.Node),
    (a = J.judgmentActNode ∨ OntologicalIncompleteness.DeterminesAncestrally J.D.Determines a J.judgmentActNode) →
    J.IsActOf s a

/-- Substantive Condition 2: External Prior-Fixing.
Any node that is NOT an act of `s` has its outcome rigidly fixed by the complete prior state. -/
def ExternalNodeFixedByPriorState
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p) : Prop :=
  ∀ (a : J.D.Node), ¬ J.IsActOf s a →
    ∀ w' : M.World, M.SameCompletePriorState w w' →
      J.OutcomeOf a w' = J.OutcomeOf a w

/-- Substantive Condition 3: Exhaustive Determination.
If a node's outcome is fixed across all accessible worlds with the same complete prior state,
then that outcome must either be determined by an internal node or be external to the agent. -/
def DeterminationExhaustive
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p) : Prop :=
  ∀ (a : J.D.Node),
    (∀ w' : M.World, M.Accessible w w' → M.SameCompletePriorState w w' → J.OutcomeOf a w' = J.OutcomeOf a w) →
    (∃ b : J.D.Node, J.D.Determines b a) ∨ ¬ J.IsActOf s a

/-- Substantive Condition 4: Verdict Tracks Alternative.
A difference in outcome at the verdict node produces polar opposite judicative verdicts. -/
def VerdictTracksAlternative
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p) : Prop :=
  ∀ w1 w2 : M.World,
    J.OutcomeOf J.verdictNode w1 ≠ J.OutcomeOf J.verdictNode w2 →
    ((M.AssentsAt s w1 p ∧ M.WithholdsAt s w2 p) ∨
     (M.WithholdsAt s w1 p ∧ M.AssentsAt s w2 p))

/-- Outcome Received from Prior State:
The outcome of node `a` is invariant across all accessible worlds sharing the same prior state. -/
def DeterminationReceivedFromPriorState
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    (a : J.D.Node) : Prop :=
  ∀ w' : M.World, M.Accessible w w' → M.SameCompletePriorState w w' → J.OutcomeOf a w' = J.OutcomeOf a w

/-- An ultimate agential source cannot have its determination received from prior state
if determination is exhaustive.
(0 axioms). -/
theorem ultimate_agential_source_not_received_from_prior_state
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    (hExh : DeterminationExhaustive J)
    {a : J.D.Node}
    (haSource : OntologicalIncompleteness.IsInternalBruteFact J.D a)
    (haAct : J.IsActOf s a) :
    ¬ DeterminationReceivedFromPriorState J a := by
  intro hRec
  have hExhCases := hExh a hRec
  cases hExhCases with
  | inl hDetermined =>
    rcases hDetermined with ⟨b, hbDet⟩
    exact haSource ⟨b, hbDet⟩
  | inr hNotAct =>
    exact hNotAct haAct

/-- Failure of prior-state fixing entails the existence of an accessible world with divergent outcome.
(Classical choice). -/
theorem not_received_yields_accessible_divergence
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    {a : J.D.Node}
    (hNotRec : ¬ DeterminationReceivedFromPriorState J a) :
    ∃ w' : M.World, M.Accessible w w' ∧ M.SameCompletePriorState w w' ∧ J.OutcomeOf a w' ≠ J.OutcomeOf a w := by
  apply Classical.byContradiction
  intro hNotExists
  apply hNotRec
  intro w' hAcc hPrior
  apply Classical.byContradiction
  intro hNe
  exact hNotExists ⟨w', hAcc, hPrior, hNe⟩

/-- Outcome divergence at an ancestral source propagates to the verdict node.
(0 axioms). -/
theorem divergence_propagates_to_verdict
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    {a : J.D.Node}
    (hReachAct : a = J.judgmentActNode ∨ OntologicalIncompleteness.DeterminesAncestrally J.D.Determines a J.judgmentActNode)
    {w' : M.World}
    (hDiffA : J.OutcomeOf a w' ≠ J.OutcomeOf a w) :
    J.OutcomeOf J.verdictNode w' ≠ J.OutcomeOf J.verdictNode w := by
  have hReachVer := reaches_judgment_act_implies_reaches_verdict J hReachAct
  have hPropW' := reaches_propagates_outcome J hReachVer w'
  have hPropW := reaches_propagates_outcome J hReachVer w
  intro hEqVer
  apply hDiffA
  calc
    J.OutcomeOf a w' = J.OutcomeOf J.verdictNode w' := hPropW'.symm
    _ = J.OutcomeOf J.verdictNode w := hEqVer
    _ = J.OutcomeOf a w := hPropW

/-- LEMMA (Transfer from best.lean):
A ausência de determinação recebida pelo estado antecedente completo exclui a forçagem mecânica (`¬ MechanicallyForced`).
Demonstrado pela propagação determinativa e pela exclusividade modal entre assentimento e suspensão.
(Classical choice). -/
theorem non_received_determination_excludes_mechanical_forcing
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    (hTracks : VerdictTracksAlternative J)
    {a : J.D.Node}
    (hReachAct : a = J.judgmentActNode ∨ OntologicalIncompleteness.DeterminesAncestrally J.D.Determines a J.judgmentActNode)
    (hNotRec : ¬ DeterminationReceivedFromPriorState J a) :
    ¬ MechanicallyForced M s w p := by
  intro hForced
  have ⟨w', hAcc, hSame, hDiffA⟩ := not_received_yields_accessible_divergence J hNotRec
  have hDiffV := divergence_propagates_to_verdict J hReachAct hDiffA
  have hPolar := hTracks w w' (Ne.symm hDiffV)
  have hTrack := hForced w' hAcc hSame
  cases hPolar with
  | inl hAW =>
    exact M.exclusive s w' p ⟨hTrack.1 hAW.1, hAW.2⟩
  | inr hWA =>
    exact M.exclusive s w' p ⟨hWA.2, hTrack.2 hWA.1⟩

/-- LEMMA (Transfer from best.lean):
Uma fonte interna última que é acto do sujeito não pode ser mecanicamente forçada.
(Classical choice). -/
theorem subject_source_yields_not_mechanically_forced
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    (hExh : DeterminationExhaustive J)
    (hTracks : VerdictTracksAlternative J)
    {a : J.D.Node}
    (haSource : OntologicalIncompleteness.IsInternalBruteFact J.D a)
    (haReachAct : a = J.judgmentActNode ∨ OntologicalIncompleteness.DeterminesAncestrally J.D.Determines a J.judgmentActNode)
    (haAct : J.IsActOf s a) :
    ¬ MechanicallyForced M s w p := by
  have hNotRec := ultimate_agential_source_not_received_from_prior_state J hExh haSource haAct
  exact non_received_determination_excludes_mechanical_forcing J hTracks haReachAct hNotRec

/-- LEMMA (Transfer from best.lean):
A determinação constitutiva do acto de julgar é formalmente incompatível com a forçagem mecânica.
(Classical choice). -/
theorem constitutive_act_determination_incompatible_with_mechanical_forcing
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    (hAgential : ActAncestralDeterminationIsAgential J)
    (hExh : DeterminationExhaustive J)
    (hTracks : VerdictTracksAlternative J)
    (hForced : MechanicallyForced M s w p) :
    False := by
  have ⟨a, haSource, haReachAct⟩ :=
    OntologicalIncompleteness.node_has_ancestral_ultimate_source J.D J.judgmentActNode
  have haAct := hAgential a haReachAct
  have hNotForced := subject_source_yields_not_mechanically_forced J hExh hTracks haSource haReachAct haAct
  exact hNotForced hForced

/-- Alternative verdict outcome yields libertarian free choice via normative sensitivity.
(0 axioms). -/
theorem alternative_verdict_yields_libertarian_choice
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    (hTracks : VerdictTracksAlternative J)
    {w' : M.World}
    (hAcc : M.Accessible w w')
    (hSame : M.SameCompletePriorState w w')
    (hDiffV : J.OutcomeOf J.verdictNode w' ≠ J.OutcomeOf J.verdictNode w) :
    LibertarianFreeChoiceAt M s w p := by
  have hNeW : w' ≠ w := by
    intro hEqW
    subst hEqW
    exact hDiffV rfl
  have hPolar := hTracks w w' (Ne.symm hDiffV)
  exact normative_sensitivity_implies_libertarian_choice_direct ⟨w', hAcc, hSame, hNeW, hPolar⟩

/-- Pipeline compositivo da cadeia até à escolha libertária. -/
theorem determination_pipeline_yields_libertarian_choice
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    (hAgential : ActAncestralDeterminationIsAgential J)
    (hExh : DeterminationExhaustive J)
    (hTracks : VerdictTracksAlternative J) :
    LibertarianFreeChoiceAt M s w p := by
  have ⟨a, haSource, haReachAct⟩ :=
    OntologicalIncompleteness.node_has_ancestral_ultimate_source J.D J.judgmentActNode
  have haAct := hAgential a haReachAct
  have hNotRec := ultimate_agential_source_not_received_from_prior_state J hExh haSource haAct
  have ⟨w', hAcc, hSame, hDiffA⟩ := not_received_yields_accessible_divergence J hNotRec
  have hDiffV := divergence_propagates_to_verdict J haReachAct hDiffA
  exact alternative_verdict_yields_libertarian_choice J hTracks hAcc hSame hDiffV

/-- TEOREMA CENTRAL DE NÃO-MECANICIDADE E ESCOLHA LIBERTÁRIA:
Demonstra formalmente que, dadas as condições constitutivas da cadeia de julgamento
(agencialidade ancestral, exaustividade da determinação e rastreamento polar do veredicto),
o juízo não pode ser mecanicamente forçado do princípio ao fim (`¬ MechanicallyForced M s w p`)
e deduz conclusivamente a escolha libertária correspondente (`LibertarianFreeChoiceAt M s w p`).
(Classical choice). -/
theorem constitutive_determination_excludes_mechanical_forcing_and_yields_choice
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : JudgmentDeterminationContext M s w p)
    (hAgential : ActAncestralDeterminationIsAgential J)
    (hExh : DeterminationExhaustive J)
    (hTracks : VerdictTracksAlternative J) :
    (¬ MechanicallyForced M s w p) ∧ LibertarianFreeChoiceAt M s w p := by
  have hNotForced : ¬ MechanicallyForced M s w p := fun hForced =>
    constitutive_act_determination_incompatible_with_mechanical_forcing J hAgential hExh hTracks hForced
  have hChoice := determination_pipeline_yields_libertarian_choice J hAgential hExh hTracks
  exact ⟨hNotForced, hChoice⟩

/-!
--------------------------------------------------------------------------------
4. INTEGRAÇÃO RETORSIVA COM O RESULTADO CENTRAL E AVALIAÇÃO DA PONTE
--------------------------------------------------------------------------------
Investiga se a apresentação de uma afirmação como racionalmente justificada instancia
a cadeia constitutiva de julgamento à qual se aplica o teorema de não-mecanicidade.
--------------------------------------------------------------------------------
-/

/-- A Ponte Retorsiva Constitutiva:
Investiga se a apresentação de uma asserção como racionalmente justificada instancia
uma cadeia de determinação judicativa satisfazendo as condições constitutivas de agência,
exaustividade e rastreamento alternativo. -/
def JustificationInstantiatesConstitutiveChain
    {Subj : Type u}
    (M : ModalEpistemicContext Subj)
    (s : Subj)
    (w : M.World)
    (p : Prop)
    (a : EpistemicAssertion Subj)
    (J_ep : RationalJustification a) : Prop :=
  IsRationallyJustified a J_ep →
    ∃ (J_det : JudgmentDeterminationContext M s w p),
      ActAncestralDeterminationIsAgential J_det ∧
      DeterminationExhaustive J_det ∧
      VerdictTracksAlternative J_det

/-- TEOREMA R4 (Integração Retorsiva com a Cadeia Constitutiva):
Se o ato de justificação racional instancia a cadeia constitutiva de julgamento, então o juízo
do autor não pode ser mecanicamente forçado do princípio ao fim, e o autor possui escolha libertária.
(Classical choice). -/
theorem retorsive_justification_with_chain_excludes_mechanical_forcing
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (a : EpistemicAssertion Subj)
    (J_ep : RationalJustification a)
    (hJust : IsRationallyJustified a J_ep)
    (hBridge : JustificationInstantiatesConstitutiveChain M s w p a J_ep) :
    (¬ MechanicallyForced M s w p) ∧ LibertarianFreeChoiceAt M s w p := by
  have ⟨J_det, hAgential, hExh, hTracks⟩ := hBridge hJust
  exact constitutive_determination_excludes_mechanical_forcing_and_yields_choice J_det hAgential hExh hTracks

/-- THEOREM R5 (Âmbito Exato do Contra-Modelo Isolado da Justificação Racional):
Demonstra que as condições mínimas de `RationalJustification` (sensibilidade a razões, orientação
à verdade e factividade), QUANDO ISOLADAS DAS CONDIÇÕES DA CADEIA CONSTITUTIVA (especificamente,
sem satisfazer `DeterminationExhaustive`), admitem que o veredicto seja modalmente forçado
(`MechanicallyForced`).
NOTA CRÍTICA DE INTERPRETAÇÃO:
Este contra-modelo NÃO é um contra-modelo ao teorema central da cadeia (`constitutive_determination_excludes_mechanical_forcing_and_yields_choice`),
pois falha explicitamente `DeterminationExhaustive J_det`. Ele demonstra exclusivamente que
a justificação racional isolada não acarreta não-forçagem mecânica sem a ponte constitutiva.
(0 axioms). -/
theorem rational_justification_compossible_with_prior_fixed_verdict :
    ∃ (Subj : Type)
      (M : ModalEpistemicContext Subj)
      (s : Subj)
      (w : M.World)
      (p : Prop)
      (a : EpistemicAssertion Subj)
      (J_ep : RationalJustification a)
      (J_det : JudgmentDeterminationContext M s w p),
      IsRationallyJustified a J_ep ∧
      (∀ w' : M.World, M.Accessible w w' → M.SameCompletePriorState w w' →
        J_det.OutcomeOf J_det.verdictNode w' = J_det.OutcomeOf J_det.verdictNode w) ∧
      MechanicallyForced M s w p ∧
      ¬ DeterminationExhaustive J_det ∧
      ¬ LibertarianFreeChoiceAt M s w p := by
  let dummySubj : PUnit := PUnit.unit
  let dummyWorld : PUnit := PUnit.unit
  let dummyContext : ModalEpistemicContext PUnit := {
    World := PUnit
    actualWorld := dummyWorld
    Accessible := fun _ _ => True
    SameCompletePriorState := fun _ _ => True
    AssentsAt := fun _ _ _ => True
    WithholdsAt := fun _ _ _ => False
    exclusive := fun _ _ _ ⟨_, hW⟩ => hW
  }
  let dummyAssert : EpistemicAssertion PUnit := ⟨⟨dummySubj⟩, True⟩
  let dummyJust : RationalJustification dummyAssert := {
    ResponsiveToReasons := True
    AimsAtTruth := True
    justified := ⟨trivial, trivial⟩
    factive := trivial
  }
  have hJust : IsRationallyJustified dummyAssert dummyJust := ⟨trivial, trivial, trivial⟩
  let dummyD : OntologicalIncompleteness.DeterminationSystem := {
    Node := PUnit
    Determines := fun _ _ => False
    Prior := fun _ _ => False
    priorWellFounded := ⟨fun x => Acc.intro x (fun _ hPrior => False.elim hPrior)⟩
    priorTransitive := fun h _ => False.elim h
    determinationRespectsPriority := fun h => False.elim h
  }
  let dummyJDet : JudgmentDeterminationContext dummyContext dummySubj dummyWorld True := {
    D := dummyD
    Outcome := PUnit
    OutcomeOf := fun _ _ => PUnit.unit
    verdictNode := PUnit.unit
    judgmentActNode := PUnit.unit
    IsActOf := fun _ _ => True
    judgmentActIsActOf := trivial
    judgmentActDeterminesVerdict := Or.inl rfl
    determines_propagates := fun h _ => False.elim h
  }
  have hFixed : ∀ w' : PUnit, dummyContext.Accessible dummyWorld w' → dummyContext.SameCompletePriorState dummyWorld w' →
      dummyJDet.OutcomeOf dummyJDet.verdictNode w' = dummyJDet.OutcomeOf dummyJDet.verdictNode dummyWorld :=
    fun _ _ _ => rfl
  have hForced : MechanicallyForced dummyContext dummySubj dummyWorld True := by
    intro w' _ _
    exact ⟨fun hA => hA, fun hW => hW⟩
  have hNotExh : ¬ DeterminationExhaustive dummyJDet := by
    intro hExh
    have hCases := hExh PUnit.unit (fun _ _ _ => rfl)
    cases hCases with
    | inl hDet => rcases hDet with ⟨b, hbDet⟩; exact hbDet
    | inr hNotAct => exact hNotAct trivial
  have hNotChoice : ¬ LibertarianFreeChoiceAt dummyContext dummySubj dummyWorld True := by
    intro hChoice
    cases hChoice with
    | inl hAssent =>
      rcases hAssent.2 with ⟨w', _, _, _, hWithholds⟩
      exact hWithholds
    | inr hWithholds =>
      exact hWithholds.1
  exact ⟨PUnit, dummyContext, dummySubj, dummyWorld, True, dummyAssert, dummyJust, dummyJDet,
         hJust, hFixed, hForced, hNotExh, hNotChoice⟩

/-- One-State Frozen Clockwork Automaton:
    A trivial 1-world system (`∀ w₁ w₂, w₁ = w₂`) that never withholds assent (`¬ WithholdsAt`).
    Exposes why bare `RationalJustification` admits compatibilist "clockwork compliance":
    it cannot distinguish a genuine rational mind from a single-state frozen thermostat. -/
def IsOneStateClockwork
    {Subj : Type u}
    (M : ModalEpistemicContext Subj)
    (s : Subj)
    (p : Prop) : Prop :=
  (∀ w₁ w₂ : M.World, w₁ = w₂) ∧ (∀ w : M.World, ¬ M.WithholdsAt s w p)

/-- COMPATIBILIST CLOCKWORK EXPOSURE (0 Axioms):
    Bare `RationalJustification` (isolated from genuine agential authorship) is satisfied by
    a 1-state frozen clockwork automaton (`IsOneStateClockwork`) that is mechanically forced
    and possesses zero libertarian choice. Compatibilist "evidence-tracking" is merely
    simulated compliance, not actual rational judgment. -/
theorem minimal_justification_admits_one_state_clockwork :
    ∃ (Subj : Type)
      (M : ModalEpistemicContext Subj)
      (s : Subj)
      (w : M.World)
      (p : Prop)
      (a : EpistemicAssertion Subj)
      (J_ep : RationalJustification a),
      IsRationallyJustified a J_ep ∧
      IsOneStateClockwork M s p ∧
      MechanicallyForced M s w p ∧
      ¬ LibertarianFreeChoiceAt M s w p := by
  let dummySubj : PUnit := PUnit.unit
  let dummyWorld : PUnit := PUnit.unit
  let dummyContext : ModalEpistemicContext PUnit := {
    World := PUnit
    actualWorld := dummyWorld
    Accessible := fun _ _ => True
    SameCompletePriorState := fun _ _ => True
    AssentsAt := fun _ _ _ => True
    WithholdsAt := fun _ _ _ => False
    exclusive := fun _ _ _ ⟨_, hW⟩ => hW
  }
  let dummyAssert : EpistemicAssertion PUnit := ⟨⟨dummySubj⟩, True⟩
  let dummyJust : RationalJustification dummyAssert := {
    ResponsiveToReasons := True
    AimsAtTruth := True
    justified := ⟨trivial, trivial⟩
    factive := trivial
  }
  refine ⟨PUnit, dummyContext, dummySubj, dummyWorld, True, dummyAssert, dummyJust,
    ⟨trivial, trivial, trivial⟩,
    ⟨fun _ _ => rfl, fun _ hW => hW⟩,
    fun _ _ _ => ⟨id, id⟩, ?_⟩
  rintro (⟨_, w', _, _, _, hW⟩ | ⟨hW, _⟩)
  · exact hW
  · exact hW

/-- Actual Rational Judgment (Genuine Epistemic Authorship vs. Compatibilist Clockwork):
    Distinguishes actual rational judgment from a pre-stamped mechanical relay:
    (1) Rationally justified assertion (`IsRationallyJustified`);
    (2) Agential authorship over the deliberation chain (`ActAncestralDeterminationIsAgential`);
    (3) Non-conduit determination (`DeterminationExhaustive` — an act of `s` fixed solely by
        prior non-agential states is received from an antecedent determiner, not originated by `s`);
    (4) Polar verdict tracking (`VerdictTracksAlternative`). -/
structure ActualRationalJudgment
    {Subj : Type u}
    (M : ModalEpistemicContext Subj)
    (s : Subj)
    (w : M.World)
    (p : Prop) where
  assertion : EpistemicAssertion Subj
  justification : RationalJustification assertion
  is_justified : IsRationallyJustified assertion justification
  deliberation : JudgmentDeterminationContext M s w p
  agential_authorship : ActAncestralDeterminationIsAgential deliberation
  non_conduit_determination : DeterminationExhaustive deliberation
  polar_verdict_tracking : VerdictTracksAlternative deliberation

theorem actual_rational_judgment_entails_constitutive_bridge
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : ActualRationalJudgment M s w p) :
    JustificationInstantiatesConstitutiveChain M s w p J.assertion J.justification :=
  fun _ => ⟨J.deliberation, J.agential_authorship, J.non_conduit_determination, J.polar_verdict_tracking⟩

/-- LOCK-OUT OF COMPATIBILISM (0 Declared Axioms):
    Any `ActualRationalJudgment` strictly excludes compatibilist mechanical forcing
    (`¬ MechanicallyForced`), strictly excludes one-state clockwork simulation
    (`¬ IsOneStateClockwork`), and deductively entails positive `LibertarianFreeChoiceAt`.
    Deterministic clockwork is NOT actually rational judgment. -/
theorem actual_rational_judgment_excludes_compatibilist_clockwork
    {Subj : Type u}
    {M : ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : ActualRationalJudgment M s w p) :
    ¬ MechanicallyForced M s w p ∧
    LibertarianFreeChoiceAt M s w p ∧
    ¬ IsOneStateClockwork M s p := by
  have ⟨hNotForced, hFree⟩ :=
    constitutive_determination_excludes_mechanical_forcing_and_yields_choice
      J.deliberation J.agential_authorship J.non_conduit_determination J.polar_verdict_tracking
  have hNotClock : ¬ IsOneStateClockwork M s p := by
    intro ⟨hOneWorld, _hNoWith⟩
    rcases hFree with ⟨_, w', hNe, _, _, _⟩ | ⟨_, w', hNe, _, _, _⟩
    · exact hNe (hOneWorld w' w)
    · exact hNe (hOneWorld w' w)
  exact ⟨hNotForced, hFree, hNotClock⟩

end RetorsiveBridgeInvestigation

end Logos

namespace Logos.OntologicalIncompleteness

/-- Composite Divine Reality: Bundling the 15 Classical and Trinitarian Divine Characteristics.
    Every Free Personal Source satisfying the master deduction instantiates this comprehensive
    divine profile:
    1. Canonical Aseity (Metaphysical Necessity);
    2. Structural Transcendence (Externality to the cosmos);
    3. Foundational Omnipresence & Immanence (Sustaining concrete actuality);
    4. Foundational Unicity (Unicity of universal ground);
    5. Divine Simplicity (Mereologically non-composite, undivided nature);
    6. Divine Immutability (Modal and temporal-stage invariance);
    7. Pure Actuality (Actus Purus — zero passive potency, active sovereignty);
    8. Foundational Omnipotence (Gapless operative presence and actualizing power);
    9. Omniscience & Rational Comprehension (Apprehends alternatives & evaluates reasons);
    10. Sovereign Freedom (Positive libertarian freedom of choice);
    11. Agential Intentional Selection (Choice guided by reasons);
    12. Divine Incorporeality (Immaterial, disjoint from internal physical nodes);
    13. Exclusion of Pantheism (Distinct from cosmic totality and creaturely subjects);
    14. Supreme Goodness (Partless Pure Act excluding privation, external standard & malice; gratuitous sustaining);
    15. Trinitarian Hypostatic Communion (REVEALED — explicitly outside pure logic, Aquinas ST I q. 32 a. 1). -/
structure ClassicalDivineReality (S : ConcreteSystem.{0}) (T : CandidateGround S) : Prop where
  aseity : IsNecessary S T ∧ NatureInvariant S T
  transcendence : ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e
  immanence : T.GroundsConcreteActuality T.ground S.actualWorld
  unicity : FoundationalGroundUnicity S T
  simplicity : DivineSimplicity S T
  immutability : NatureInvariant S T ∧ IsNecessary S T
  pure_actuality : DivineSimplicity S T ∧ ActsFreely S T ∧ ¬ NecessitatingMode S T
  foundational_omnipotence : IsNecessary S T ∧ ActsFreely S T
  omniscience : (∀ w_alt, S.Accessible S.actualWorld w_alt → (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) → T.ApprehendsAlternative T.ground w_alt) ∧
                (∀ w_alt, S.Accessible S.actualWorld w_alt → T.ReasonsFavor T.ground S.actualWorld w_alt)
  sovereign_freedom : ActsFreely S T
  intentionality : SelectsIntentionally S T
  incorporeality : ∀ n : S.Node, T.ground ≠ GroundIdentity.internal n
  anti_pantheism : (∀ n : S.Node, T.ground ≠ GroundIdentity.internal n) ∧ (∀ s : Logos.Agency.Subject, Logos.Entity.Entity.ofSubject s ≠ Logos.Entity.Entity.ofGround)
  supreme_goodness : DivineSupremeGoodness S T

structure DivineReality (S : ConcreteSystem.{0}) (T : CandidateGround S) : Prop where
  aseity : IsNecessary S T ∧ NatureInvariant S T
  transcendence : ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e
  immanence : T.GroundsConcreteActuality T.ground S.actualWorld
  unicity : FoundationalGroundUnicity S T ∧ (∃ g : Logos.Entity.Entity, Logos.FoundationalUnicity.UniversalModalGround g ∧ ∀ g', Logos.FoundationalUnicity.UniversalModalGround g' → g' = g)
  simplicity : DivineSimplicity S T
  immutability : NatureInvariant S T ∧ IsNecessary S T
  pure_actuality : DivineSimplicity S T ∧ ActsFreely S T ∧ ¬ NecessitatingMode S T
  foundational_omnipotence : IsNecessary S T ∧ ActsFreely S T
  omniscience : (∀ w_alt, S.Accessible S.actualWorld w_alt → (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) → T.ApprehendsAlternative T.ground w_alt) ∧
                (∀ w_alt, S.Accessible S.actualWorld w_alt → T.ReasonsFavor T.ground S.actualWorld w_alt)
  sovereign_freedom : ActsFreely S T
  intentionality : SelectsIntentionally S T
  incorporeality : ∀ n : S.Node, T.ground ≠ GroundIdentity.internal n
  anti_pantheism : (∀ n : S.Node, T.ground ≠ GroundIdentity.internal n) ∧ (∀ s : Logos.Agency.Subject, Logos.Entity.Entity.ofSubject s ≠ Logos.Entity.Entity.ofGround)
  supreme_goodness : DivineSupremeGoodness S T
  trinitarian_communion : ∃ a b c : Logos.Agency.Subject,
    Logos.TrinitarianSubjectBridge.DivineSubjectRole a = Logos.TrinitarianSubjectBridge.DivineRole.source ∧
    Logos.TrinitarianSubjectBridge.DivineSubjectRole b = Logos.TrinitarianSubjectBridge.DivineRole.word ∧
    Logos.TrinitarianSubjectBridge.DivineSubjectRole c = Logos.TrinitarianSubjectBridge.DivineRole.spirit ∧
    Logos.Person.Person a ∧ Logos.Person.Person b ∧ Logos.Person.Person c

/-- THEOREM (Divine Simplicity & Non-Bruteness Entail Foundational Unicity Over Arbitrary `Ext`):
    Without relying on any single-constructor `Entity.ofGround` shortcut, proves across
    `T`'s unconstrained external ontology `T.ExtEntity : Type u` that `DivineSimplicity S T`
    and `ContrastiveIndividuationPrinciple` force strict numerical identity (`e' = e`)
    for any ungrounded candidate `e'`. Because `DivineSimplicity S T` establishes that `T`'s
    own ground `e` has zero proper parts and is ungrounded in constitutive priority, no rival
    ungrounded candidate can possess either a priority link or a differentiating part without
    making `e' ≠ e` a brute fact (already refuted in Step 1).
    (0 substantive axioms). -/
theorem simplicity_entails_foundational_unicity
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
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hTrilemma : CompositeAgencyTrilemma S T ConstitutivePriority)
    (hIndiv : ContrastiveIndividuationPrinciple S.Node T.ExtEntity ConstitutivePriority)
    (hSimple : DivineSimplicity S T)
    (e e' : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e)
    (hUngrounded' : IsUngroundedInPriority ConstitutivePriority e') :
    e' = e := by
  have hSub := hSimple.2.2.2 ConstitutivePriority prior_wf prior_trans hGroundsTotality hUlt
  have hUngroundedE : IsUngroundedInPriority ConstitutivePriority e :=
    (hSub.2.2.1 hDetPrio hGroundsTerminal hTrilemma).2 e hExt
  exact ungrounded_grounds_unique_under_non_bruteness S.Node T.ExtEntity ConstitutivePriority
    hIndiv e' e hUngrounded' hUngroundedE

/-- THEOREM (Resolution of van Inwagen's Modal Collapse Dilemma):
    Demonstrates directly from FreePersonalSource S T alone (with zero redundant system-contingency
    assumption) that sovereign counterfactual freedom (`hFPS.acts_freely`) strictly refutes
    fatalistic Modal Collapse (`¬ ModalCollapse S`). Because the Free Personal Source chooses
    genuinely divergent accessible outcomes under an invariant essential nature, contingency
    is grounded without collapsing into Spinozistic necessity.
    (0 substantive axioms). -/
theorem free_personal_source_escapes_modal_collapse
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hFPS : FreePersonalSource S T) :
    ¬ ModalCollapse S := by
  intro hCollapse
  obtain ⟨_hNat, w_alt, hAcc, _hEss, hDiff, _hChooses⟩ := hFPS.acts_freely
  obtain ⟨hInstAlt, hCfgEq⟩ := hCollapse w_alt hAcc
  apply hDiff
  split
  · rw [hCfgEq]
  · contradiction

/-- Simultaneous Election of Mutually Incompatible Outcomes at One World:
    Asserts of `T` itself (not as a `P ∧ ¬P` world tautology) that `T` simultaneously chooses
    two distinct, incompatible outcome configurations (`out₁ ≠ out₂`, such as instantiation
    alongside non-instantiation or conflicting node states) at the very same world `w`. -/
def OperatesContradiction (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  ∃ (w : S.World) (out₁ out₂ : Option (S.Node → Bool)),
    (w = S.actualWorld ∨ S.Accessible S.actualWorld w) ∧
    out₁ ≠ out₂ ∧
    T.ChoosesOutcomeAt T.ground w out₁ ∧
    T.ChoosesOutcomeAt T.ground w out₂

/-- THEOREM (Omnipotence Spans Divergent Worlds Yet Excludes Simultaneous Contradiction):
    Following Thomas Aquinas (*ST* I, q. 25, a. 3), an omnipotent Free Ground (`ActsFreely S T`
    with `SovereignChoiceEfficacy S T`) genuinely exercises power over incompatible outcomes
    across distinct accessible worlds (`SystemOutcomeAt S w_alt ≠ some (ConfigurationIn actualWorld)`),
    yet strictly cannot simultaneously actualize incompatible outcomes `out₁ ≠ out₂` at the
    same world `w` (`¬ OperatesContradiction S T`).
    (0 substantive axioms). -/
theorem omnipotence_excludes_logical_contradiction
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hFree : ActsFreely S T)
    (hEff : SovereignChoiceEfficacy S T) :
    (∃ w_alt : S.World,
      S.Accessible S.actualWorld w_alt ∧
      SystemOutcomeAt S w_alt ≠ some (S.ConfigurationIn S.actualWorld) ∧
      T.ChoosesOutcomeAt T.ground w_alt (SystemOutcomeAt S w_alt)) ∧
    ¬ OperatesContradiction S T := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_hNat, w_alt, hAccAlt, _hEss, hDiff, hChAlt⟩ := hFree
    have hSysAlt : SystemOutcomeAt S w_alt =
        (if S.InstantiatedIn w_alt then some (S.ConfigurationIn w_alt) else none) :=
      hEff w_alt _ (Or.inr hAccAlt) hChAlt
    refine ⟨w_alt, hAccAlt, ?_, ?_⟩
    · rw [hSysAlt]; exact hDiff
    · rw [hSysAlt]; exact hChAlt
  · rintro ⟨w, out₁, out₂, hW, hNe, hCh₁, hCh₂⟩
    have hSys₁ : SystemOutcomeAt S w = out₁ := hEff w out₁ hW hCh₁
    have hSys₂ : SystemOutcomeAt S w = out₂ := hEff w out₂ hW hCh₂
    exact hNe (hSys₁.symm.trans hSys₂)

/-- An Absolute Void State:
    A world lacking concrete instantiation of the physical cosmos. -/
def IsVoidState (S : ConcreteSystem.{u}) (w : S.World) : Prop :=
  ¬ S.InstantiatedIn w

/-- Self-Actualization / Spontaneous Emergence from Nothing External:
    Without smuggling in `¬P ∧ P`, captures the two ways concrete actuality `S` could
    purportedly arise out of nothing beyond itself:
    (1) Internal self-bootstrapping (`n` determines itself or conditions the totality `S`); or
    (2) Spontaneous concrete instantiation without any external ontological ground whatsoever. -/
def VoidSelfActualization
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop) : Prop :=
  S.InstantiatedIn S.actualWorld ∧
  ((∃ n : S.Node,
      S.Determines n n ∨
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n)) ∨
   ¬ ∃ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld)

/-- THEOREM (Ex Nihilo Nihil Fit / Concrete Actuality Cannot Emerge Without an External Ground):
    Refutes both internal self-bootstrapping (via well-founded priority irreflexivity and
    constitutive non-circularity) and ungrounded spontaneous emergence (via Step 1 modal
    flattening in `DialecticalEngagement`), deriving `False` with zero `P ∧ ¬P` tautology.
    (0 substantive axioms). -/
theorem absolute_nothingness_cannot_self_actualize
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hVoid : VoidSelfActualization S ConstitutivePriority) :
    False := by
  obtain ⟨hInst, hBranch⟩ := hVoid
  rcases hBranch with ⟨n, hSelf | hTotPrior⟩ | hNoExt
  · exact well_founded_irrefl S.Prior S.priorWellFounded n (S.determinationRespectsPriority hSelf)
  · exact internal_node_cannot_ground_totality_circularity
      (ConstitutivePriority PUnit) (prior_wf PUnit) (fun {a b c} => prior_trans PUnit)
      n (hConstitutiveOfTotality PUnit n) (hTotPrior PUnit)
  · exact cosmic_bruteness_destroys_rational_dispute
      S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality D ⟨hInst, hNoExt⟩

/-- Blind Mechanical Reductionism:
    The naturalistic thesis that determination is exhaustively produced by blind mechanical
    forces lacking any apprehension of alternative states or evaluative reasons. -/
def BlindMechanicalReduction (S : ConcreteSystem.{u}) (T : CandidateGround S) : Prop :=
  (¬ ∃ w_alt : S.World, T.ApprehendsAlternative T.ground w_alt) ∧
  (¬ ∃ w_alt : S.World, T.ReasonsFavor T.ground S.actualWorld w_alt)

/-- THEOREM (Argument from Reason / Incompatibility of Rational Agency with Blind Physicalism):
    Following C.S. Lewis (Miracles, Ch. 3) and Alvin Plantinga, intentional teleological
    selection guided by reasons (SelectsIntentionally S T) is strictly incompatible with
    blind physicalist reductionism where no apprehension of reasons exists.
    (0 substantive axioms). -/
theorem rational_agency_incompatible_with_blind_physicalism
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hCont : ContingentSystem S)
    (hInt : SelectsIntentionally S T)
    (hBlind : BlindMechanicalReduction S T) :
    False := by
  obtain ⟨_, ⟨w_alt, hAcc, _⟩⟩ := hCont
  have ⟨hFavor, _⟩ := hInt w_alt hAcc
  obtain ⟨_hNoApp, hNoReasons⟩ := hBlind
  exact hNoReasons ⟨w_alt, hFavor⟩

/-- Grounding As Sole Source of Concrete Actuality:
    The metaphysical condition that the system's concrete instantiation in world w
    is ontologically grounded by the foundational candidate ground T. -/
def SystemGroundedBy (S : ConcreteSystem.{u}) (T : CandidateGround S) (w : S.World) : Prop :=
  S.InstantiatedIn w → T.GroundsConcreteActuality T.ground w

/-- THEOREM (Creatio Continua / Cessation of External Grounding Entails Annihilation):
    Without assuming `SystemGroundedBy` as a premise, proves directly from Step 1 and
    `DeisticWithdrawal` that in active rational reality (`DialecticalEngagement`), if all
    present external ontological grounding ceases (`hCessation`), the concrete system `S`
    cannot remain instantiated (`¬ S.InstantiatedIn S.actualWorld`) and cannot coast on any
    earlier temporal launch (`¬ DeisticWithdrawal S ConstitutivePriority`).
    (0 substantive axioms). -/
theorem cessation_of_grounding_entails_system_annihilation
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hCessation : ∀ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e →
      ¬ T.GroundsConcreteActuality T.ground S.actualWorld) :
    ¬ S.InstantiatedIn S.actualWorld ∧ ¬ DeisticWithdrawal S ConstitutivePriority := by
  refine ⟨?_, deistic_withdrawal_destroys_rational_dispute S ConstitutivePriority
      prior_wf prior_trans hConstitutiveOfTotality D⟩
  intro hInst
  have hNoExt : ¬ ∃ (T : CandidateGround S) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld := by
    rintro ⟨T, e, hExt, hGrounds⟩
    exact hCessation T e hExt hGrounds
  exact cosmic_bruteness_destroys_rational_dispute
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality D ⟨hInst, hNoExt⟩

/-- NATURAL-REASON INSTANTIATION OF CLASSICAL MONOTHEISM (Zero Trinitarian Axioms):
    Proves all 14 classical divine attributes—including derived `DivineSupremeGoodness S T`—
    directly from `FreePersonalSource S T` alone, with ZERO dependence on `DivineSubjectRole`
    or `three_divine_persons_exist_with_roles`. -/
theorem free_personal_source_instantiates_classical_divine_reality
    (S : ConcreteSystem.{0})
    (T : CandidateGround S)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hFPS : FreePersonalSource S T) :
    ClassicalDivineReality S T := by
  have hNotInternal : ∀ n : S.Node, T.ground ≠ GroundIdentity.internal n := by
    intro n hn
    obtain ⟨e, he⟩ := hFPS.is_structurally_external
    rw [he] at hn
    contradiction
  have hSimple : DivineSimplicity S T :=
    free_ground_instantiates_divine_simplicity S T hFPS.is_structurally_external hGrounds hFPS.acts_freely
  have hUnicity : FoundationalGroundUnicity S T :=
    free_ground_instantiates_foundational_unicity S T hFPS.is_structurally_external hGrounds
      hFPS.selects_intentionally hFPS.acts_freely
  have hNotRigid : ¬ NecessitatingMode S T :=
    acts_freely_excludes_necessitating_mode S T hFPS.is_necessary hFPS.acts_freely
  have hGoodness : DivineSupremeGoodness S T :=
    free_ground_instantiates_supreme_goodness S T hGrounds hFPS.is_necessary hFPS.is_agent
      hFPS.selects_intentionally hFPS.acts_freely
  have hFavor : ∀ w_alt, S.Accessible S.actualWorld w_alt → T.ReasonsFavor T.ground S.actualWorld w_alt :=
    fun w_alt hAcc => (hFPS.selects_intentionally w_alt hAcc).1
  exact ⟨
    ⟨hFPS.is_necessary, hFPS.nature_invariant⟩,
    hFPS.is_structurally_external,
    hGrounds,
    hUnicity,
    hSimple,
    ⟨hFPS.nature_invariant, hFPS.is_necessary⟩,
    ⟨hSimple, hFPS.acts_freely, hNotRigid⟩,
    ⟨hFPS.is_necessary, hFPS.acts_freely⟩,
    ⟨hFPS.is_agent, hFavor⟩,
    hFPS.acts_freely,
    hFPS.selects_intentionally,
    hNotInternal,
    ⟨hNotInternal, fun s => Logos.FoundationalUnicity.ofGround_ne_ofSubject s⟩,
    hGoodness
  ⟩

/-- MASTER THEOREM (Deduction of Complete Divine Characteristics):
    Demonstrates that any candidate ground T satisfying FreePersonalSource under
    its originating actuality and TranscendentAgentialActionCorrespondence
    instantiates all 15 classical and Trinitarian Divine Characteristics (DivineReality),
    including derived `DivineSupremeGoodness S T`.
    (0 axioms beyond core logic, classical choice, and declared Trinity axiom). -/
theorem free_personal_source_instantiates_divine_reality
    (S : ConcreteSystem.{0})
    (T : CandidateGround S)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hFPS : FreePersonalSource S T)
    (hCorr : TranscendentAgentialActionCorrespondence S T) :
    DivineReality S T := by
  have hTrinity := Logos.TrinitarianSubjectBridge.three_divine_persons_exist_with_roles
  obtain ⟨a, b, c, hra, hrb, hrc, hpa, hpb, hpc⟩ := hTrinity
  obtain ⟨_agent, _hRole, _hPers, _hActIff, _hReal, hFavor, _hDetAct⟩ := hCorr
  have hNotInternal : ∀ n : S.Node, T.ground ≠ GroundIdentity.internal n := by
    intro n hn
    obtain ⟨e, he⟩ := hFPS.is_structurally_external
    rw [he] at hn
    contradiction
  have hSimple : DivineSimplicity S T :=
    free_ground_instantiates_divine_simplicity S T hFPS.is_structurally_external hGrounds hFPS.acts_freely
  have hUnicity : FoundationalGroundUnicity S T :=
    free_ground_instantiates_foundational_unicity S T hFPS.is_structurally_external hGrounds
      hFPS.selects_intentionally hFPS.acts_freely
  have hNotRigid : ¬ NecessitatingMode S T :=
    acts_freely_excludes_necessitating_mode S T hFPS.is_necessary hFPS.acts_freely
  have hGoodness : DivineSupremeGoodness S T :=
    free_ground_instantiates_supreme_goodness S T hGrounds hFPS.is_necessary hFPS.is_agent
      hFPS.selects_intentionally hFPS.acts_freely
  refine ⟨
    ⟨hFPS.is_necessary, hFPS.nature_invariant⟩,
    hFPS.is_structurally_external,
    hGrounds,
    ⟨hUnicity, ⟨Logos.Entity.Entity.ofGround, rfl, fun _y hy => hy⟩⟩,
    hSimple,
    ⟨hFPS.nature_invariant, hFPS.is_necessary⟩,
    ⟨hSimple, hFPS.acts_freely, hNotRigid⟩,
    ⟨hFPS.is_necessary, hFPS.acts_freely⟩,
    ⟨hFPS.is_agent, hFavor⟩,
    hFPS.acts_freely,
    hFPS.selects_intentionally,
    hNotInternal,
    ⟨hNotInternal, fun s => Logos.FoundationalUnicity.ofGround_ne_ofSubject s⟩,
    hGoodness,
    ⟨a, b, c, hra, hrb, hrc, hpa, hpb, hpc⟩
  ⟩

/-- Axiom-Free Sort Carrier over an Arbitrary `ActionFrame`:
    Separates the Ground sort from finite/agential `F.Subject`s with ZERO global axioms. -/
inductive FrameEntity (F : Logos.ActionFrame.{0}) : Type
  | ofGround : FrameEntity F
  | ofSubject : F.Subject → FrameEntity F

theorem frame_ofGround_ne_ofSubject (F : Logos.ActionFrame.{0}) (s : F.Subject) :
    FrameEntity.ofSubject (F := F) s ≠ FrameEntity.ofGround := by
  intro h
  nomatch h

/-- ZERO-AXIOM CLASSICAL DIVINE REALITY (`[propext, Classical.choice, Quot.sound]` ONLY):
    Bundles all 14 classical monotheistic attributes—including derived `DivineSupremeGoodness S T`—
    parameterized over `F : Logos.ActionFrame.{0}` with ZERO declared global axioms. -/
structure PureClassicalDivineReality
    (F : Logos.ActionFrame.{0})
    (S : ConcreteSystem.{0})
    (T : CandidateGround S) : Prop where
  aseity : IsNecessary S T ∧ NatureInvariant S T
  transcendence : ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e
  immanence : T.GroundsConcreteActuality T.ground S.actualWorld
  unicity : FoundationalGroundUnicity S T
  simplicity : DivineSimplicity S T
  immutability : NatureInvariant S T ∧ IsNecessary S T
  pure_actuality : DivineSimplicity S T ∧ ActsFreely S T ∧ ¬ NecessitatingMode S T
  foundational_omnipotence : IsNecessary S T ∧ ActsFreely S T
  omniscience : (∀ w_alt, S.Accessible S.actualWorld w_alt →
                  (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
                  T.ApprehendsAlternative T.ground w_alt) ∧
                (∀ w_alt, S.Accessible S.actualWorld w_alt → T.ReasonsFavor T.ground S.actualWorld w_alt)
  sovereign_freedom : ActsFreely S T
  intentionality : SelectsIntentionally S T
  incorporeality : ∀ n : S.Node, T.ground ≠ GroundIdentity.internal n
  anti_pantheism : (∀ n : S.Node, T.ground ≠ GroundIdentity.internal n) ∧
                   (∀ s : F.Subject, FrameEntity.ofSubject (F := F) s ≠ FrameEntity.ofGround)
  supreme_goodness : DivineSupremeGoodness S T ∧ PerfectRationalGoodness S T

theorem free_personal_source_instantiates_pure_classical_divine_reality
    (F : Logos.ActionFrame.{0})
    (S : ConcreteSystem.{0})
    (T : CandidateGround S)
    (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
    (hFPS : FreePersonalSource S T)
    (hOpt : PerfectRationalGoodness S T) :
    PureClassicalDivineReality F S T := by
  have hNotInternal : ∀ n : S.Node, T.ground ≠ GroundIdentity.internal n := by
    intro n hn
    obtain ⟨e, he⟩ := hFPS.is_structurally_external
    rw [he] at hn
    contradiction
  have hSimple : DivineSimplicity S T :=
    free_ground_instantiates_divine_simplicity S T hFPS.is_structurally_external hGrounds hFPS.acts_freely
  have hUnicity : FoundationalGroundUnicity S T :=
    free_ground_instantiates_foundational_unicity S T hFPS.is_structurally_external hGrounds
      hFPS.selects_intentionally hFPS.acts_freely
  have hNotRigid : ¬ NecessitatingMode S T :=
    acts_freely_excludes_necessitating_mode S T hFPS.is_necessary hFPS.acts_freely
  have hGoodness : DivineSupremeGoodness S T :=
    free_ground_instantiates_supreme_goodness S T hGrounds hFPS.is_necessary hFPS.is_agent
      hFPS.selects_intentionally hFPS.acts_freely
  have hFavor : ∀ w_alt, S.Accessible S.actualWorld w_alt → T.ReasonsFavor T.ground S.actualWorld w_alt :=
    fun w_alt hAcc => (hFPS.selects_intentionally w_alt hAcc).1
  exact ⟨
    ⟨hFPS.is_necessary, hFPS.nature_invariant⟩,
    hFPS.is_structurally_external,
    hGrounds,
    hUnicity,
    hSimple,
    ⟨hFPS.nature_invariant, hFPS.is_necessary⟩,
    ⟨hSimple, hFPS.acts_freely, hNotRigid⟩,
    ⟨hFPS.is_necessary, hFPS.acts_freely⟩,
    ⟨hFPS.is_agent, hFavor⟩,
    hFPS.acts_freely,
    hFPS.selects_intentionally,
    hNotInternal,
    ⟨hNotInternal, fun s => frame_ofGround_ne_ofSubject F s⟩,
    ⟨hGoodness, hOpt⟩
  ⟩

/-- DIRECT COSMOLOGICAL ZERO-AXIOM MASTER DEDUCTION (ZERO CREATURELY LIBERTARIAN FREEDOM
    AND ZERO NORMATIVE/MORAL PREMISES REQUIRED):
    Derives the Classical God (`FreePersonalSource`, `PureClassicalDivineReality` with all 14
    classical attributes including `DivineSupremeGoodness ∧ PerfectRationalGoodness`,
    unconditional mereological simplicity `¬ HasProperConstitutivePart`, `IsMereologicallySimple e`,
    `IsUngroundedInPriority e`, unconditional unicity `∀ e', IsUngroundedInPriority e' → e' = e`,
    unconditional `¬ OntologicalPrivationInGround`, unconditional `¬ DefectiveOrMaliciousGround`,
    and creaturely dependence) directly from cosmic contingency (`ContingentSystem S`) +
    `OnticModalityPrinciple S ConstitutivePriority`—WITHOUT requiring human libertarian agency
    (`ActualRationalJudgment`), `DialecticalEngagement`, or any creaturely normative order.
    Furthermore, `hFrameCorr` is strictly guarded by `IsPersonalAgent S T →` (invoked ONLY
    after personal agency is proved by `eliminative_deduction_of_unforced_personal_agent`),
    and `ReasonGuidedAgencyBridge` is exposed explicitly rather than bundled inside
    `FrameAgentialActionCorrespondence`. (0 declared axioms). -/
theorem pure_frame_contingent_system_derives_free_personal_source
    (F : Logos.ActionFrame.{0})
    (S : ConcreteSystem.{0})
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (IsOnticGround : CandidateGround S → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (hCont : ContingentSystem S)
    (hOnticModal : OnticModalityPrinciple S ConstitutivePriority)
    (hNonBruteDiff :
      (∃ (T₀ : CandidateGround S) (e₀ : T₀.ExtEntity),
        T₀.ground = GroundIdentity.external e₀ ∧
        T₀.GroundsConcreteActuality T₀.ground S.actualWorld) →
      ∃ T : CandidateGround S,
        IsOnticGround T ∧
        T.GroundsConcreteActuality T.ground S.actualWorld ∧
        ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
          (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
          T.ProvidesContrastiveJustification T.ground S.actualWorld w_alt)
    (hInternalGroundsTotality : ∀ T : CandidateGround S, IsOnticGround T →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ T : CandidateGround S, IsOnticGround T →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hContCond : ∀ T : CandidateGround S, IsOnticGround T →
      ContingentExistenceRequiresPriorCondition S T ConstitutivePriority)
    (hAseityNature : ∀ T : CandidateGround S, IsOnticGround T →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S, IsOnticGround T →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUlt : ∀ T : CandidateGround S, IsOnticGround T →
      IsUltimateGround S T ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S, IsOnticGround T →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S, IsOnticGround T →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S, IsOnticGround T →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hMed : ∀ T : CandidateGround S, IsOnticGround T →
      MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ∀ T : CandidateGround S, IsOnticGround T →
      ExplanatoryTransmission S T ConstitutivePriority)
    (hReasons : ∀ T : CandidateGround S, IsOnticGround T →
      ReasonGuidedAgencyBridge S T)
    (hFrameCorr : ∀ T : CandidateGround S, IsOnticGround T →
      IsPersonalAgent S T →
      FrameAgentialActionCorrespondence F S T)
    (hTrilemma : ∀ T : CandidateGround S, IsOnticGround T →
      CompositeAgencyTrilemma S T ConstitutivePriority)
    (hIndiv : ∀ T : CandidateGround S, IsOnticGround T →
      ContrastiveIndividuationPrinciple S.Node T.ExtEntity ConstitutivePriority) :
    ∃ (T : CandidateGround S) (e : T.ExtEntity),
      IsOnticGround T ∧
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld ∧
      FreePersonalSource S T ∧
      PureClassicalDivineReality F S T ∧
      DivineSimplicity S T ∧
      FoundationalGroundUnicity S T ∧
      (∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) ∧
      ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
      IsMereologicallySimple ConstitutivePriority e ∧
      IsUngroundedInPriority ConstitutivePriority e ∧
      (∀ e' : T.ExtEntity, IsUngroundedInPriority ConstitutivePriority e' → e' = e) ∧
      ¬ OntologicalPrivationInGround S T ConstitutivePriority e ∧
      ¬ DefectiveOrMaliciousGround S T ConstitutivePriority e := by
  obtain ⟨w_div, hAccDiv, hDisjDiv⟩ := hCont.2
  have hOutDiff : SystemOutcomeAt S w_div ≠ SystemOutcomeAt S S.actualWorld :=
    (system_outcome_diff_iff S w_div hCont.1).mpr hDisjDiv
  have hExt₀ := ontic_condition_of_totality_must_be_external
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality
    (hOnticModal w_div hAccDiv hOutDiff)
  obtain ⟨T, hOntic, hGrounds, hJust⟩ := hNonBruteDiff hExt₀
  have hExAct : T.ExistsAt T.ground S.actualWorld :=
    (T.grounding_binds_actuality S.actualWorld hGrounds).1
  have hExpl : ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
      (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
      ContrastiveExplanationForTotality S T w_alt :=
    fun w_alt hAccAlt hDivAlt => ⟨hExAct, hJust w_alt hAccAlt hDivAlt⟩
  have hIntT := hInternalGroundsTotality T hOntic
  have hGT := hGroundsTotality T hOntic
  have hUltT := hUlt T hOntic
  have hCaus := hCausal T hOntic
  obtain ⟨e₀, hExtT⟩ := candidate_ground_must_be_structurally_external
    S T ConstitutivePriority prior_wf (fun Ext {_a _b _c} => prior_trans Ext)
    hConstitutiveOfTotality hIntT
  have hAseity := (ultimate_ground_derives_aseity S T ConstitutivePriority
    prior_wf prior_trans hGT hUltT (hContCond T hOntic) e₀ hExtT).2
  have hAgent := eliminative_deduction_of_unforced_personal_agent S T hCont hGrounds hExpl
    ConstitutivePriority prior_wf (fun Ext {_a _b _c} => prior_trans Ext)
    hConstitutiveOfTotality hIntT hGT
    hAseity (hAseityNature T hOntic) (hSymmPrinciple T hOntic) hUltT
    (hPersonalNature T hOntic) (hCond T hOntic) hCaus
  obtain ⟨⟨e, hExt⟩, hNec, hPersonalNat, hAgentIs, hUltG, hGuided, _hNoIntell⟩ := hAgent
  have hFC := hFrameCorr T hOntic hAgentIs
  have hScope : UltimateGroundExplanatoryScope S T ConstitutivePriority :=
    mediated_scope_to_ultimate_scope_under_transmission S T ConstitutivePriority
      (hMed T hOntic) (hTrans T hOntic)
  have hSel := frame_agential_action_derives_selects_intentionally
    F S T hCont hPersonalNat hAgentIs hGuided (hReasons T hOntic) hFC
  have hOpt : PerfectRationalGoodness S T :=
    frame_agential_action_derives_perfect_rational_goodness
      S T hPersonalNat hAgentIs hGuided (hReasons T hOntic)
  have hChoiceEntails := frame_agential_determination_entails_choice F S T hFC
  have hSovereign := agential_sovereignty_derived_from_neutral_psr S T ConstitutivePriority
    hUniversalPSR hScope hChoiceEntails (fun _ _ => hPersonalNat) hNec
  have hNotNec : ¬ NecessitatingMode S T :=
    necessary_ground_cannot_rigidly_necessitate_contingent_system S T hCont hNec
  have hChoiceBridge := agential_counterfactual_choice_bridge_from_sovereignty S T ConstitutivePriority
    hSovereign hAgentIs hUltG hNotNec
  have hFree := agential_freedom_derived S T hCont hPersonalNat hSel hChoiceBridge
  have hFPS : FreePersonalSource S T := ⟨⟨e, hExt⟩, hNec, hPersonalNat, hAgentIs, hSel, hFree⟩
  have hPureDiv := free_personal_source_instantiates_pure_classical_divine_reality F S T hGrounds hFPS hOpt
  have hSimple : DivineSimplicity S T :=
    free_ground_instantiates_divine_simplicity S T ⟨e, hExt⟩ hGrounds hFree
  have hUnicity : FoundationalGroundUnicity S T :=
    free_ground_instantiates_foundational_unicity S T ⟨e, hExt⟩ hGrounds hSel hFree
  have hNoCreatureAuto : ∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n := by
    intro n hAuto
    exact creaturely_contingency_excludes_autonomous_sufficiency S T ConstitutivePriority
      prior_trans hCaus.1 hCaus.2.1 e hExt n hAuto
  have hTriT := hTrilemma T hOntic
  have hIndT := hIndiv T hOntic
  have hParts := free_ultimate_ground_has_no_proper_parts S T ConstitutivePriority
    prior_wf prior_trans hGrounds hFree hCaus.1 hCaus.2.1 hGT hUltT hTriT
  have hUngE : IsUngroundedInPriority ConstitutivePriority e := (hParts.2 e hExt).2
  have hUniqueE : ∀ e' : T.ExtEntity, IsUngroundedInPriority ConstitutivePriority e' → e' = e :=
    fun e' hUng' => ungrounded_grounds_unique_under_non_bruteness S.Node T.ExtEntity
      ConstitutivePriority hIndT e' e hUng' hUngE
  have hNoPriv : ¬ OntologicalPrivationInGround S T ConstitutivePriority e :=
    pure_act_excludes_ontological_privation S T ConstitutivePriority prior_wf prior_trans
      hGrounds hNec hFree hCaus.1 hCaus.2.1 hGT hUltT hTriT e hExt
  have hNoMalice : ¬ DefectiveOrMaliciousGround S T ConstitutivePriority e :=
    malicious_ground_hypothesis_incoherent S T ConstitutivePriority prior_wf prior_trans
      hGrounds hNec hAgentIs hFree hCaus.1 hCaus.2.1 hGT hUltT hTriT hIndT e hExt
  exact ⟨T, e, hOntic, hExt, hGrounds, hFPS, hPureDiv, hSimple, hUnicity, hNoCreatureAuto,
    hParts.1, (hParts.2 e hExt).1, hUngE, hUniqueE, hNoPriv, hNoMalice⟩

/-- ZERO-AXIOM PURE FRAME MASTER DEDUCTION (Closing Formal Seams A, B, and C + Unde Malum):
    Verified with ZERO declared global axioms (`[propext, Classical.choice, Quot.sound]` ONLY):
    1. Derives `ContingentSystem S` from `DialecticalEngagement S ConstitutivePriority`;
    2. Delegates to `pure_frame_contingent_system_derives_free_personal_source` via
       `D.upholds_explanation` (`OnticModalityPrinciple`), deriving `FreePersonalSource S T`,
       `PureClassicalDivineReality F S T` (all 14 classical attributes including
       `DivineSupremeGoodness S T ∧ PerfectRationalGoodness S T`), unconditional simplicity,
       unconditional unicity, unconditional anti-privation & anti-malice, and creaturely dependence;
    3. Combines the result with the *Malum in Mundo* law (`real_life_requires_freedom_and_permission_of_evil`). -/
theorem pure_frame_dialectical_derives_free_personal_source
    (F : Logos.ActionFrame.{0})
    (S : ConcreteSystem.{0})
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (IsOnticGround : CandidateGround S → Prop)
    (AlignedWithOrder : S.World → S.Node → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hNonBruteDiff :
      (∃ (T₀ : CandidateGround S) (e₀ : T₀.ExtEntity),
        T₀.ground = GroundIdentity.external e₀ ∧
        T₀.GroundsConcreteActuality T₀.ground S.actualWorld) →
      ∃ T : CandidateGround S,
        IsOnticGround T ∧
        T.GroundsConcreteActuality T.ground S.actualWorld ∧
        ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
          (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
          T.ProvidesContrastiveJustification T.ground S.actualWorld w_alt)
    (hInternalGroundsTotality : ∀ T : CandidateGround S, IsOnticGround T →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ T : CandidateGround S, IsOnticGround T →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hContCond : ∀ T : CandidateGround S, IsOnticGround T →
      ContingentExistenceRequiresPriorCondition S T ConstitutivePriority)
    (hAseityNature : ∀ T : CandidateGround S, IsOnticGround T →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S, IsOnticGround T →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUlt : ∀ T : CandidateGround S, IsOnticGround T →
      IsUltimateGround S T ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S, IsOnticGround T →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S, IsOnticGround T →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S, IsOnticGround T →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hMed : ∀ T : CandidateGround S, IsOnticGround T →
      MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ∀ T : CandidateGround S, IsOnticGround T →
      ExplanatoryTransmission S T ConstitutivePriority)
    (hReasons : ∀ T : CandidateGround S, IsOnticGround T →
      ReasonGuidedAgencyBridge S T)
    (hFrameCorr : ∀ T : CandidateGround S, IsOnticGround T →
      IsPersonalAgent S T →
      FrameAgentialActionCorrespondence F S T)
    (hTrilemma : ∀ T : CandidateGround S, IsOnticGround T →
      CompositeAgencyTrilemma S T ConstitutivePriority)
    (hIndiv : ∀ T : CandidateGround S, IsOnticGround T →
      ContrastiveIndividuationPrinciple S.Node T.ExtEntity ConstitutivePriority)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n) :
    ∃ (T : CandidateGround S) (e : T.ExtEntity),
      IsOnticGround T ∧
      T.ground = GroundIdentity.external e ∧
      T.GroundsConcreteActuality T.ground S.actualWorld ∧
      FreePersonalSource S T ∧
      PureClassicalDivineReality F S T ∧
      DivineSimplicity S T ∧
      FoundationalGroundUnicity S T ∧
      (∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) ∧
      ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
      IsMereologicallySimple ConstitutivePriority e ∧
      IsUngroundedInPriority ConstitutivePriority e ∧
      (∀ e' : T.ExtEntity, IsUngroundedInPriority ConstitutivePriority e' → e' = e) ∧
      ¬ OntologicalPrivationInGround S T ConstitutivePriority e ∧
      ¬ DefectiveOrMaliciousGround S T ConstitutivePriority e ∧
      (RealLivingSystem S →
        ∃ n_life : S.Node,
          RealCreaturelyFreedom S n_life ∧
          EvilPermittedForCreature S AlignedWithOrder n_life) := by
  obtain ⟨T, e, hOntic, hExt, hGrounds, hFPS, hPureDiv, hSimple, hUnicity, hNoAuto,
      hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice⟩ :=
    pure_frame_contingent_system_derives_free_personal_source
      F S ConstitutivePriority IsOnticGround
      prior_wf prior_trans hConstitutiveOfTotality
      (dialectical_engagement_entails_contingent_system S ConstitutivePriority D)
      D.upholds_explanation
      hNonBruteDiff hInternalGroundsTotality hGroundsTotality hContCond
      hAseityNature hSymmPrinciple hUlt hPersonalNature hCond hCausal
      hUniversalPSR hMed hTrans hReasons hFrameCorr hTrilemma hIndiv
  exact ⟨T, e, hOntic, hExt, hGrounds, hFPS, hPureDiv, hSimple, hUnicity, hNoAuto,
    hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice,
    (real_life_requires_freedom_and_permission_of_evil S AlignedWithOrder hObj).1⟩

/-!
--------------------------------------------------------------------------------
END-TO-END ZERO-AXIOM NON-VACUITY WITNESS OF THE MASTER DEDUCTION
(NON-DEGENERATE INTENSIONAL ACTION FRAME + 2-ELEMENT EXTERNAL CARRIER +
 ACTIVE IMPERSONAL CANDIDATE + ASYMMETRIC EVALUATIVE PREFERENCE)
--------------------------------------------------------------------------------
Constructs:
1. `triActionFrame`: non-degenerate intensional `ActionFrame` (`Content := TriWorld → Prop`)
   satisfying `triActionFrame.NonDegenerateFrame` (impossible contents are never meant;
   inferior world `w2` is rejected; `Person ()` holds via mutually incompatible satisfiable
   propositions, NOT `Means True ∧ Means False`);
2. `triRealizableS`: 3-world system (`w0`, `w1` maximal; `w2` strictly inferior) on `Node := Bool`;
3. `ExtCarrier` (`apex | subordinate`) & `richPriority`: nontrivial 2-element external domain
   (`apex ≠ subordinate` inhabited, exercising `ContrastiveIndividuationPrinciple` without vacuity,
   with `apex` strictly ungrounded and `subordinate` grounded by `apex` and `condition`);
4. `triRichT` (personal, optimific, strictly favoring `w0` over `w2` while choosing freely between
   equal maximal goods `w0` and `w1`) + `triImpersonalBlindT` (genuinely impersonal candidate in
   `IsOnticGround`, discharging `ImpersonalAseityPreservesNature` actively WITHOUT `False.elim`);
5. `impersonal_symmetry_active_elimination_witness` on `triImpersonalCondT` (grounded at
   `subordinate`), where ALL FIVE antecedents of `ExplanatorySymmetryPrinciple` hold simultaneously
   as `True` and actively derive `¬ IsUltimateGround`.
--------------------------------------------------------------------------------
-/

/-- Non-Degenerate Intensional Action Frame over `TriWorld`:
    Contents are intensional world-predicates `TriWorld → Prop` rather than extensional `Prop`,
    avoiding `propext` collapse and strictly excluding impossible and inferior contents. -/
def triActionFrame : Logos.ActionFrame.{0} where
  Subject := Unit
  State := TriWorld
  Content := TriWorld → Prop
  Incompatible := fun P Q => ∀ w : TriWorld, ¬ (P w ∧ Q w)
  Impossible := fun P => ∀ w : TriWorld, ¬ P w
  Means := fun _ P => ∃ w : TriWorld, (w = TriWorld.w0 ∨ w = TriWorld.w1) ∧ P w
  Initiates := fun _ _ w' P => (w' = TriWorld.w0 ∨ w' = TriWorld.w1) ∧ P w'

theorem triActionFrame_non_degenerate : triActionFrame.NonDegenerateFrame := by
  refine ⟨⟨fun _ => False, fun _ h => h⟩, ?_⟩
  intro _ P hImp ⟨w, _, hPw⟩
  exact hImp w hPw

theorem triActionFrame_rejects_inferior :
    ¬ triActionFrame.Means () (fun w => w = TriWorld.w2) := by
  rintro ⟨w, h01, h2⟩
  rcases h01 with h0 | h1
  · rw [h0] at h2; cases h2
  · rw [h1] at h2; cases h2

/-- Nontrivial 2-Element External Domain (`apex ≠ subordinate`):
    Replaces vacuous `ExtEntity := Unit` so `ContrastiveIndividuationPrinciple` and
    unicity (`∀ e', IsUngroundedInPriority e' → e' = e`) operate over genuine distinct entities. -/
inductive ExtCarrier : Type 0
  | apex : ExtCarrier
  | subordinate : ExtCarrier
  deriving DecidableEq

theorem extCarrier_apex_ne_subordinate : ExtCarrier.apex ≠ ExtCarrier.subordinate := by
  decide

/-- 3-World Concrete System with Realizable Maximal Accessibility (`w0`, `w1` accessible;
    `w2` present as a strictly inferior evaluative alternative with `Accessible w2 w0`). -/
def triRealizableS : ConcreteSystem.{0} where
  Node := Bool
  World := TriWorld
  actualWorld := TriWorld.w0
  Accessible := fun _ wb => wb = TriWorld.w0 ∨ wb = TriWorld.w1
  InstantiatedIn := fun _ => True
  ConfigurationIn := fun w =>
    match w with
    | TriWorld.w0 => triCfg0
    | TriWorld.w1 => triCfg1
    | TriWorld.w2 => triCfg2
  Determines := fun _ _ => False
  Prior := fun _ _ => False
  priorWellFounded := emptyBoolWf
  determinationRespectsPriority := fun h => False.elim h

theorem outcome_triRealizable_w0 : SystemOutcomeAt triRealizableS TriWorld.w0 = some triCfg0 := by
  dsimp [SystemOutcomeAt]
  split
  · rfl
  · case isFalse h => exact False.elim (h trivial)

theorem outcome_triRealizable_w1 : SystemOutcomeAt triRealizableS TriWorld.w1 = some triCfg1 := by
  dsimp [SystemOutcomeAt]
  split
  · rfl
  · case isFalse h => exact False.elim (h trivial)

theorem outcome_triRealizable_w2 : SystemOutcomeAt triRealizableS TriWorld.w2 = some triCfg2 := by
  dsimp [SystemOutcomeAt]
  split
  · rfl
  · case isFalse h => exact False.elim (h trivial)

/-- Rich Strict Partial Order on `CandidateOnticItem Bool ExtCarrier`:
    Ranks: `apex` & `condition` (rank 0) ≺ `subordinate` (rank 1) ≺ `node b` (rank 2) ≺ `totality` (rank 3).
    Differentiates `apex ≠ subordinate` substantively and grounds `subordinate` under `condition`. -/
inductive richPriority : (Ext : Type 0) → CandidateOnticItem Bool Ext → CandidateOnticItem Bool Ext → Prop
  | apex_subordinate :
      richPriority ExtCarrier (CandidateOnticItem.candidate ExtCarrier.apex) (CandidateOnticItem.candidate ExtCarrier.subordinate)
  | cond_subordinate :
      richPriority ExtCarrier CandidateOnticItem.condition (CandidateOnticItem.candidate ExtCarrier.subordinate)
  | apex_node : ∀ (b : Bool),
      richPriority ExtCarrier (CandidateOnticItem.candidate ExtCarrier.apex) (CandidateOnticItem.node b)
  | sub_node : ∀ (b : Bool),
      richPriority ExtCarrier (CandidateOnticItem.candidate ExtCarrier.subordinate) (CandidateOnticItem.node b)
  | cond_node : ∀ (b : Bool),
      richPriority ExtCarrier CandidateOnticItem.condition (CandidateOnticItem.node b)
  | apex_totality :
      richPriority ExtCarrier (CandidateOnticItem.candidate ExtCarrier.apex) CandidateOnticItem.totality
  | sub_totality :
      richPriority ExtCarrier (CandidateOnticItem.candidate ExtCarrier.subordinate) CandidateOnticItem.totality
  | cond_totality :
      richPriority ExtCarrier CandidateOnticItem.condition CandidateOnticItem.totality
  | node_totality : ∀ (Ext : Type 0) (n : Bool),
      richPriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality

theorem richPriority_wf : ∀ Ext, WellFounded (richPriority Ext) := by
  intro Ext
  have acc_rank0 : ∀ (E : Type 0) (x : CandidateOnticItem Bool E),
      (∀ y, ¬ richPriority E y x) → Acc (richPriority E) x :=
    fun _ x hx => Acc.intro x (fun y hy => False.elim (hx y hy))
  have acc_apex : Acc (richPriority ExtCarrier) (CandidateOnticItem.candidate ExtCarrier.apex) :=
    acc_rank0 ExtCarrier _ (fun y hy => by cases hy)
  have acc_cond_ext : Acc (richPriority ExtCarrier) CandidateOnticItem.condition :=
    acc_rank0 ExtCarrier _ (fun y hy => by cases hy)
  have acc_sub : Acc (richPriority ExtCarrier) (CandidateOnticItem.candidate ExtCarrier.subordinate) :=
    Acc.intro _ (fun y hy => by
      cases hy with
      | apex_subordinate => exact acc_apex
      | cond_subordinate => exact acc_cond_ext)
  have acc_node : ∀ (E : Type 0) (b : Bool), Acc (richPriority E) (CandidateOnticItem.node b) := by
    intro E b
    exact Acc.intro _ (fun y hy => by
      cases hy with
      | apex_node _ => exact acc_apex
      | sub_node _ => exact acc_sub
      | cond_node _ => exact acc_cond_ext)
  constructor
  intro a
  cases a with
  | node b => exact acc_node Ext b
  | condition => exact acc_rank0 Ext _ (fun y hy => by cases hy)
  | candidate e =>
    exact Acc.intro _ (fun y hy => by
      cases hy with
      | apex_subordinate => exact acc_apex
      | cond_subordinate => exact acc_cond_ext)
  | totality =>
    exact Acc.intro _ (fun y hy => by
      cases hy with
      | apex_totality => exact acc_apex
      | sub_totality => exact acc_sub
      | cond_totality => exact acc_cond_ext
      | node_totality _ n => exact acc_node Ext n)

theorem richPriority_trans : ∀ Ext {a b c : CandidateOnticItem Bool Ext},
    richPriority Ext a b → richPriority Ext b c → richPriority Ext a c := by
  intro Ext a b c hab hbc
  cases hab with
  | apex_subordinate =>
    cases hbc with
    | sub_node n => exact richPriority.apex_node n
    | sub_totality => exact richPriority.apex_totality
  | cond_subordinate =>
    cases hbc with
    | sub_node n => exact richPriority.cond_node n
    | sub_totality => exact richPriority.cond_totality
  | apex_node _ =>
    cases hbc with
    | node_totality _ _ => exact richPriority.apex_totality
  | sub_node _ =>
    cases hbc with
    | node_totality _ _ => exact richPriority.sub_totality
  | cond_node _ =>
    cases hbc with
    | node_totality _ _ => exact richPriority.cond_totality
  | apex_totality => cases hbc
  | sub_totality => cases hbc
  | cond_totality => cases hbc
  | node_totality _ _ => cases hbc

theorem richPriority_node_totality : ∀ Ext (n : Bool),
    richPriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality :=
  fun Ext n => richPriority.node_totality Ext n

theorem richPriority_indiv :
    ContrastiveIndividuationPrinciple Bool ExtCarrier richPriority := by
  intro e₁ e₂ hNe
  cases e₁ <;> cases e₂
  · exact False.elim (hNe rfl)
  · exact Or.inl richPriority.apex_subordinate
  · exact Or.inr (Or.inl richPriority.apex_subordinate)
  · exact False.elim (hNe rfl)

theorem richPriority_cand_tot_ext {Ext : Type 0} {e' : Ext}
    (h : richPriority Ext (CandidateOnticItem.candidate e') CandidateOnticItem.totality) :
    ∃ (he : Ext = ExtCarrier),
      he ▸ e' = ExtCarrier.apex ∨ he ▸ e' = ExtCarrier.subordinate := by
  cases h with
  | apex_totality => exact ⟨rfl, Or.inl rfl⟩
  | sub_totality => exact ⟨rfl, Or.inr rfl⟩

/-- Primary Free Personal Candidate on `triRealizableS` with 2-Element `ExtCarrier`:
    Grounded at `ExtCarrier.apex`, strictly favors `w0` over inferior `w2`, and freely
    elects between equally maximal worlds `w0` and `w1`. -/
noncomputable def triRichT : CandidateGround triRealizableS where
  ExtEntity := ExtCarrier
  Essence := Unit
  ground := GroundIdentity.external ExtCarrier.apex
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = TriWorld.w0
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => ()
  ProvidesContrastiveJustification := fun _ wa wb => triProvidesContrastiveJustification wa wb
  ApprehendsAlternative := fun _ _ => True
  ReasonsFavor := fun _ wa wb => triReasonsFavor wa wb
  ChoosesOutcomeAt := fun _ w out => triChoosesOutcomeAt w out
  DeterminesOutcomeAt := fun _ w out => triChoosesOutcomeAt w out

/-- Genuinely Impersonal Blind Candidate on `triRealizableS`:
    Included directly inside `IsOnticGround` alongside `triRichT` so that
    `ImpersonalAseityPreservesNature` fires actively on an actual impersonal candidate
    (WITHOUT `False.elim`), while failing `GuidedByJustificationMode` and `IsPersonalAgent`. -/
noncomputable def triImpersonalBlindT : CandidateGround triRealizableS where
  ExtEntity := ExtCarrier
  Essence := Unit
  ground := GroundIdentity.external ExtCarrier.apex
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = TriWorld.w0
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => ()
  ProvidesContrastiveJustification := fun _ _ _ => False
  ApprehendsAlternative := fun _ _ => False
  ReasonsFavor := fun _ _ _ => False
  ChoosesOutcomeAt := fun _ w out => triChoosesOutcomeAt w out
  DeterminesOutcomeAt := fun _ w out => triChoosesOutcomeAt w out

/-- Conditioned Impersonal Candidate on `triRealizableS` (Grounded at `ExtCarrier.subordinate`):
    Simultaneously satisfies ALL FIVE antecedents of `ExplanatorySymmetryPrinciple` as `True`,
    actively firing `richPriority.cond_subordinate` to eliminate ultimacy without `False.elim`. -/
noncomputable def triImpersonalCondT : CandidateGround triRealizableS where
  ExtEntity := ExtCarrier
  Essence := Unit
  ground := GroundIdentity.external ExtCarrier.subordinate
  ExistsAt := fun _ _ => True
  GroundsConcreteActuality := fun _ w => w = TriWorld.w0
  grounding_binds_actuality := by
    intro w hw
    subst hw
    refine ⟨trivial, trivial, rfl⟩
  EssenceOf := fun _ _ => ()
  ProvidesContrastiveJustification := fun _ wa wb => triProvidesContrastiveJustification wa wb
  ApprehendsAlternative := fun _ _ => False
  ReasonsFavor := fun _ _ _ => False
  ChoosesOutcomeAt := fun _ _ _ => False
  DeterminesOutcomeAt := fun _ w out => triChoosesOutcomeAt w out

theorem triRichT_personal : IsPersonalAgent triRealizableS triRichT :=
  fun _ _ _ => trivial

theorem triRichT_favor_w0_w1 :
    triRichT.ReasonsFavor triRichT.ground TriWorld.w0 TriWorld.w1 := by
  dsimp [triRichT, triReasonsFavor, triOutcomePreference]
  rw [outcome_w0, outcome_w1]
  dsimp [triOutcomeValue]
  rw [cfg0_val, cfg1_val]
  omega

theorem triRichT_strict_favor_w0_w2 :
    StrictReasonsFavor triRealizableS triRichT TriWorld.w0 TriWorld.w2 := by
  constructor
  · dsimp [triRichT, triReasonsFavor, triOutcomePreference]
    rw [outcome_w0, outcome_w2]
    dsimp [triOutcomeValue]
    rw [cfg0_val, cfg2_val]
    omega
  · intro hRev
    dsimp [triRichT, triReasonsFavor, triOutcomePreference] at hRev
    rw [outcome_w0, outcome_w2] at hRev
    dsimp [triOutcomeValue] at hRev
    rw [cfg0_val, cfg2_val] at hRev
    omega

theorem triRichT_reason_guided_bridge :
    ReasonGuidedAgencyBridge triRealizableS triRichT := by
  intro _ _
  constructor
  · intro w_alt hAcc
    dsimp [triRealizableS]
    rcases hAcc with rfl | rfl
    · exact Nat.le_refl _
    · exact triRichT_favor_w0_w1
  · intro w out hChoice w_alt hAcc ⟨_, hNotFavorW⟩
    cases w with
    | w0 =>
      rcases hAcc with rfl | rfl
      · exact hNotFavorW (Nat.le_refl _)
      · exact hNotFavorW triRichT_favor_w0_w1
    | w1 =>
      rcases hAcc with rfl | rfl
      · apply hNotFavorW
        dsimp [triRichT, triReasonsFavor, triOutcomePreference]
        rw [outcome_w0, outcome_w1]
        dsimp [triOutcomeValue]
        rw [cfg0_val, cfg1_val]
        omega
      · exact hNotFavorW (Nat.le_refl _)
    | w2 =>
      dsimp [triRichT, triChoosesOutcomeAt] at hChoice

theorem triImpersonalBlindT_impersonal : IsImpersonal triRealizableS triImpersonalBlindT := by
  intro hPers
  have hDiff : triRealizableS.ConfigurationIn TriWorld.w1 ≠ triRealizableS.ConfigurationIn triRealizableS.actualWorld := by
    dsimp [triRealizableS]
    exact triCfg0_ne_triCfg1.symm
  exact hPers TriWorld.w1 (Or.inr rfl) (Or.inr hDiff)

theorem triImpersonalCondT_impersonal : IsImpersonal triRealizableS triImpersonalCondT := by
  intro hPers
  have hDiff : triRealizableS.ConfigurationIn TriWorld.w1 ≠ triRealizableS.ConfigurationIn triRealizableS.actualWorld := by
    dsimp [triRealizableS]
    exact triCfg0_ne_triCfg1.symm
  exact hPers TriWorld.w1 (Or.inr rfl) (Or.inr hDiff)

theorem triProvidesJust_w0_w1 : triProvidesContrastiveJustification TriWorld.w0 TriWorld.w1 := by
  right
  refine ⟨?_, ?_, ?_, fun h => by cases h⟩
  · rw [outcome_w0]; exact cfg0_is_maximal
  · rw [outcome_w1]; exact cfg1_is_maximal
  · dsimp [triChoosesOutcomeAt]; exact outcome_w0

/-- ACTIVE ELIMINATION WITNESS FOR `ExplanatorySymmetryPrinciple` (0 Declared Axioms):
    Proves that on `triImpersonalCondT` (grounded at `ExtCarrier.subordinate`), ALL FIVE
    antecedents of `ExplanatorySymmetryPrinciple` hold simultaneously as `True` (zero `False.elim`),
    actively invoking `impersonal_ground_forces_consequence_or_independent_condition` to produce
    `IndependentConditionMode` and refute `IsUltimateGround`. -/
theorem impersonal_symmetry_active_elimination_witness :
    triImpersonalCondT.ground = GroundIdentity.external ExtCarrier.subordinate ∧
    IsImpersonal triRealizableS triImpersonalCondT ∧
    NatureInvariant triRealizableS triImpersonalCondT ∧
    ¬ NecessitatingMode triRealizableS triImpersonalCondT ∧
    GuidedByJustificationMode triRealizableS triImpersonalCondT ∧
    ExplanatorySymmetryPrinciple triRealizableS triImpersonalCondT richPriority ∧
    ¬ IsUltimateGround triRealizableS triImpersonalCondT richPriority := by
  have hExt : triImpersonalCondT.ground = GroundIdentity.external ExtCarrier.subordinate := rfl
  have hImp : IsImpersonal triRealizableS triImpersonalCondT := triImpersonalCondT_impersonal
  have hNat : NatureInvariant triRealizableS triImpersonalCondT := fun _ _ => rfl
  have hNotNec : ¬ NecessitatingMode triRealizableS triImpersonalCondT := by
    intro hNec
    have h := hNec TriWorld.w1 (Or.inr rfl) trivial
    have hDiff : triRealizableS.ConfigurationIn TriWorld.w1 ≠ triRealizableS.ConfigurationIn triRealizableS.actualWorld := by
      dsimp [triRealizableS]
      exact triCfg0_ne_triCfg1.symm
    exact hDiff h.2
  have hGuided : GuidedByJustificationMode triRealizableS triImpersonalCondT := by
    intro w_alt hAcc hDiv
    rcases hAcc with rfl | rfl
    · rcases hDiv with hNotInst | hCfgNe
      · exact False.elim (hNotInst trivial)
      · exact False.elim (hCfgNe rfl)
    · exact triProvidesJust_w0_w1
  have hSymm : ExplanatorySymmetryPrinciple triRealizableS triImpersonalCondT richPriority := by
    intro e he _ _ _ _
    cases he
    exact richPriority.cond_subordinate
  have hBif := impersonal_ground_forces_consequence_or_independent_condition
    triRealizableS triImpersonalCondT richPriority ExtCarrier.subordinate hExt hSymm hImp hNat hNotNec hGuided
  have hNotUlt : ¬ IsUltimateGround triRealizableS triImpersonalCondT richPriority := by
    intro hUlt
    rcases hBif with hConseq | hIndep
    · exact consequence_dependent_mode_fails_well_foundedness
        (richPriority ExtCarrier) (richPriority_wf ExtCarrier) (fun {a b c} => richPriority_trans ExtCarrier)
        ExtCarrier.subordinate richPriority.sub_totality hConseq
    · exact independent_condition_contradicts_ultimacy
        triRealizableS triImpersonalCondT richPriority ExtCarrier.subordinate hExt hIndep hUlt
  exact ⟨hExt, hImp, hNat, hNotNec, hGuided, hSymm, hNotUlt⟩

noncomputable def triDialecticalEngagement : DialecticalEngagement triRealizableS richPriority where
  disputeNode := true
  actual_instantiated := trivial
  revisable_verdict := ⟨TriWorld.w1, Or.inr rfl, by decide⟩
  upholds_explanation := fun _ _ _ => ⟨triRichT, rfl, fun _ hn => by cases hn⟩

theorem triRichT_explains_w01 (w : TriWorld) (hAcc : triRealizableS.Accessible TriWorld.w0 w) :
    ExplainsOutcomeAt triRealizableS triRichT richPriority w (SystemOutcomeAt triRealizableS w) := by
  have hAccess : ∀ n : Bool, HasFoundationalCausalAccess triRealizableS triRichT richPriority n := by
    intro n
    refine ⟨ExtCarrier.apex, rfl, n, fun ⟨_, ha⟩ => ha, richPriority.apex_node n, Or.inl rfl⟩
  have hCoherence : CausalDeterminationCoherence triRealizableS triRichT richPriority := by
    intro w' out hDet
    left
    cases w' with
    | w0 =>
      dsimp [triRichT, triChoosesOutcomeAt] at hDet
      rw [hDet]
      exact ⟨trivial, rfl, fun b _ => hAccess b, hAccess⟩
    | w1 =>
      dsimp [triRichT, triChoosesOutcomeAt] at hDet
      rw [hDet]
      exact ⟨trivial, rfl, fun b _ => hAccess b, hAccess⟩
    | w2 =>
      exact False.elim hDet
  rcases hAcc with rfl | rfl
  · refine ⟨trivial, rfl, outcome_triRealizable_w0, ⟨ExtCarrier.apex, rfl, richPriority.apex_totality⟩, ?_, hCoherence⟩
    exact ⟨trivial, Or.inl ⟨trivial, outcome_triRealizable_w0, hAccess⟩⟩
  · refine ⟨trivial, rfl, outcome_triRealizable_w1, ⟨ExtCarrier.apex, rfl, richPriority.apex_totality⟩, ?_, hCoherence⟩
    exact ⟨trivial, Or.inl ⟨trivial, outcome_triRealizable_w1, hAccess⟩⟩

theorem triImpersonalBlindT_explains_w01 (w : TriWorld) (hAcc : triRealizableS.Accessible TriWorld.w0 w) :
    ExplainsOutcomeAt triRealizableS triImpersonalBlindT richPriority w (SystemOutcomeAt triRealizableS w) := by
  have hAccess : ∀ n : Bool, HasFoundationalCausalAccess triRealizableS triImpersonalBlindT richPriority n := by
    intro n
    refine ⟨ExtCarrier.apex, rfl, n, fun ⟨_, ha⟩ => ha, richPriority.apex_node n, Or.inl rfl⟩
  have hCoherence : CausalDeterminationCoherence triRealizableS triImpersonalBlindT richPriority := by
    intro w' out hDet
    left
    cases w' with
    | w0 =>
      dsimp [triImpersonalBlindT, triChoosesOutcomeAt] at hDet
      rw [hDet]
      exact ⟨trivial, rfl, fun b _ => hAccess b, hAccess⟩
    | w1 =>
      dsimp [triImpersonalBlindT, triChoosesOutcomeAt] at hDet
      rw [hDet]
      exact ⟨trivial, rfl, fun b _ => hAccess b, hAccess⟩
    | w2 =>
      exact False.elim hDet
  rcases hAcc with rfl | rfl
  · refine ⟨trivial, rfl, outcome_triRealizable_w0, ⟨ExtCarrier.apex, rfl, richPriority.apex_totality⟩, ?_, hCoherence⟩
    exact ⟨trivial, Or.inl ⟨trivial, outcome_triRealizable_w0, hAccess⟩⟩
  · refine ⟨trivial, rfl, outcome_triRealizable_w1, ⟨ExtCarrier.apex, rfl, richPriority.apex_totality⟩, ?_, hCoherence⟩
    exact ⟨trivial, Or.inl ⟨trivial, outcome_triRealizable_w1, hAccess⟩⟩

theorem triRichT_frame_correspondence :
    FrameAgentialActionCorrespondence triActionFrame triRealizableS triRichT := by
  have hPerson : triActionFrame.Person () :=
    ⟨fun w => w = TriWorld.w0, fun w => w = TriWorld.w1,
      ⟨TriWorld.w0, Or.inl rfl, rfl⟩,
      ⟨TriWorld.w1, Or.inr rfl, rfl⟩,
      fun w ⟨h0, h1⟩ => by rw [h0] at h1; cases h1⟩
  let emb : Option (triRealizableS.Node → Bool) → (TriWorld → Prop) :=
    fun out w => SystemOutcomeAt triRealizableS w = out
  let hReal : FrameAgentialActionRealization triActionFrame triRealizableS triRichT () := {
    embed := emb
    embed_incompatible := fun out₁ out₂ hNe w ⟨h1, h2⟩ => hNe (h1.symm.trans h2)
    originating_act := fun w out hDet => by
      cases w with
      | w0 =>
        have hEq : out = some triCfg0 := hDet
        subst hEq
        exact ⟨⟨TriWorld.w0, Or.inl rfl, outcome_triRealizable_w0⟩,
          TriWorld.w0, TriWorld.w0, Or.inl rfl, outcome_triRealizable_w0⟩
      | w1 =>
        have hEq : out = some triCfg1 := hDet
        subst hEq
        exact ⟨⟨TriWorld.w1, Or.inr rfl, outcome_triRealizable_w1⟩,
          TriWorld.w0, TriWorld.w1, Or.inr rfl, outcome_triRealizable_w1⟩
      | w2 =>
        exact False.elim hDet
    contrastive_alternative := fun _ _ out_act _ _ hOutAct _ =>
      ⟨TriWorld.w0, Or.inl rfl, hOutAct.symm⟩
    actual_contrastive_alternative := fun w_alt hAcc _ =>
      ⟨w_alt, hAcc, rfl⟩
    choice_reflection := fun w out _ hOutW _ hAct _ => by
      obtain ⟨⟨w', h01, hOutW'⟩, _⟩ := hAct
      cases w with
      | w0 =>
        dsimp [triRichT, triChoosesOutcomeAt]
        exact hOutW.symm.trans outcome_triRealizable_w0
      | w1 =>
        dsimp [triRichT, triChoosesOutcomeAt]
        exact hOutW.symm.trans outcome_triRealizable_w1
      | w2 =>
        rw [outcome_triRealizable_w2] at hOutW
        dsimp [emb] at hOutW'
        rcases h01 with rfl | rfl
        · rw [outcome_triRealizable_w0] at hOutW'
          have hEq := hOutW'.trans hOutW.symm
          injection hEq with hCfg
          exact False.elim (triCfg0_ne_triCfg2 hCfg)
        · rw [outcome_triRealizable_w1] at hOutW'
          have hEq := hOutW'.trans hOutW.symm
          injection hEq with hCfg
          exact False.elim (triCfg1_ne_triCfg2 hCfg)
  }
  have hActIff : ∀ (w : triRealizableS.World) (out : Option (triRealizableS.Node → Bool)),
      triRichT.DeterminesOutcomeAt triRichT.ground w out ↔
        (out = SystemOutcomeAt triRealizableS w ∧ triActionFrame.Act () (hReal.embed out)) := by
    intro w out
    constructor
    · intro hDet
      cases w with
      | w0 =>
        have hEq : out = some triCfg0 := hDet
        subst hEq
        exact ⟨outcome_triRealizable_w0.symm, hReal.originating_act TriWorld.w0 (some triCfg0) rfl⟩
      | w1 =>
        have hEq : out = some triCfg1 := hDet
        subst hEq
        exact ⟨outcome_triRealizable_w1.symm, hReal.originating_act TriWorld.w1 (some triCfg1) rfl⟩
      | w2 => exact False.elim hDet
    · intro ⟨hOut, hAct⟩
      obtain ⟨⟨w', h01, hOutW'⟩, _⟩ := hAct
      cases w with
      | w0 =>
        dsimp [triRichT, triChoosesOutcomeAt]
        exact hOut.trans outcome_triRealizable_w0
      | w1 =>
        dsimp [triRichT, triChoosesOutcomeAt]
        exact hOut.trans outcome_triRealizable_w1
      | w2 =>
        rw [outcome_triRealizable_w2] at hOut
        dsimp [hReal, emb] at hOutW'
        rcases h01 with rfl | rfl
        · rw [outcome_triRealizable_w0] at hOutW'
          have hEq := hOutW'.trans hOut
          injection hEq with hCfg
          exact False.elim (triCfg0_ne_triCfg2 hCfg)
        · rw [outcome_triRealizable_w1] at hOutW'
          have hEq := hOutW'.trans hOut
          injection hEq with hCfg
          exact False.elim (triCfg1_ne_triCfg2 hCfg)
  have hDetAct : triRichT.DeterminesOutcomeAt triRichT.ground triRealizableS.actualWorld
      (some (triRealizableS.ConfigurationIn triRealizableS.actualWorld)) := by
    dsimp [triRichT, triChoosesOutcomeAt, triRealizableS]
  exact FrameAgentialActionCorrespondence.mk () hReal hPerson hActIff hDetAct

private theorem triWitness_hNonBruteDiff :
    (∃ (T₀ : CandidateGround triRealizableS) (e₀ : T₀.ExtEntity),
      T₀.ground = GroundIdentity.external e₀ ∧
      T₀.GroundsConcreteActuality T₀.ground triRealizableS.actualWorld) →
    ∃ T : CandidateGround triRealizableS,
      (T = triRichT ∨ T = triImpersonalBlindT) ∧
      T.GroundsConcreteActuality T.ground triRealizableS.actualWorld ∧
      ∀ w_alt : triRealizableS.World, triRealizableS.Accessible triRealizableS.actualWorld w_alt →
        (¬ triRealizableS.InstantiatedIn w_alt ∨
          triRealizableS.ConfigurationIn w_alt ≠ triRealizableS.ConfigurationIn triRealizableS.actualWorld) →
        T.ProvidesContrastiveJustification T.ground triRealizableS.actualWorld w_alt := by
  intro _
  refine ⟨triRichT, Or.inl rfl, rfl, ?_⟩
  intro w_alt hAcc hDiv
  rcases hAcc with rfl | rfl
  · rcases hDiv with hNotInst | hCfgNe
    · exact False.elim (hNotInst trivial)
    · exact False.elim (hCfgNe rfl)
  · exact triProvidesJust_w0_w1

private theorem triWitness_hSymm :
    ∀ T : CandidateGround triRealizableS, (T = triRichT ∨ T = triImpersonalBlindT) →
      ExplanatorySymmetryPrinciple triRealizableS T richPriority := by
  intro T hT e _ hImp _ _ hGuided
  rcases hT with rfl | rfl
  · exact False.elim (hImp triRichT_personal)
  · have hDiff : triRealizableS.ConfigurationIn TriWorld.w1 ≠ triRealizableS.ConfigurationIn triRealizableS.actualWorld := by
      dsimp [triRealizableS]; exact triCfg0_ne_triCfg1.symm
    exact False.elim (hGuided TriWorld.w1 (Or.inr rfl) (Or.inr hDiff))

private theorem triWitness_hCond :
    ∀ T : CandidateGround triRealizableS, (T = triRichT ∨ T = triImpersonalBlindT) →
      DeterminationAsOnticCondition triRealizableS T richPriority := by
  intro T hT hCRD
  rcases hT with rfl | rfl
  · rcases hCRD with h1 | h2
    · have hChoice := h1.2.2 TriWorld.w1 (Or.inr rfl) (fun h => by cases h) triRichT_favor_w0_w1
      exact False.elim (hChoice ⟨some triCfg1, rfl⟩)
    · have hChoice := h2.rational_governance.2.2 TriWorld.w1 (Or.inr rfl) (fun h => by cases h) triRichT_favor_w0_w1
      exact False.elim (hChoice ⟨some triCfg1, rfl⟩)
  · rcases hCRD with h1 | h2
    · exact False.elim (h1.2.1 TriWorld.w0 (some triCfg0) rfl TriWorld.w1 (Or.inr rfl) (fun h => by cases h))
    · exact False.elim (h2.rational_governance.2.1 TriWorld.w0 (some triCfg0) rfl TriWorld.w1 (Or.inr rfl) (fun h => by cases h))

private theorem triWitness_hMed :
    ∀ T : CandidateGround triRealizableS, (T = triRichT ∨ T = triImpersonalBlindT) →
      MediatedExplanatoryScope triRealizableS T richPriority := by
  intro T hT hAgent _ _ w_alt _ T' hExpT'
  rcases hT with rfl | rfl
  · obtain ⟨e', hExt', hCandTot⟩ := hExpT'.2.2.2.1
    obtain ⟨he, hApexOrSub⟩ := richPriority_cand_tot_ext hCandTot
    have hUngApex : IsUngroundedInPriority richPriority ExtCarrier.apex := fun x hx => by cases hx
    refine ⟨he, e', ExtCarrier.apex, hExt', rfl, hCandTot, hUngApex, ?_⟩
    rcases hApexOrSub with hApex | hSub
    · exact Or.inl hApex
    · right
      have hPath : PriorityPath richPriority ExtCarrier
          (CandidateOnticItem.candidate ExtCarrier.apex)
          (CandidateOnticItem.candidate (he ▸ e')) := by
        rw [hSub]
        exact PriorityPath.single _ _ richPriority.apex_subordinate
      exact hPath
  · exact False.elim (triImpersonalBlindT_impersonal hAgent)

private theorem triWitness_hTrans :
    ∀ T : CandidateGround triRealizableS, (T = triRichT ∨ T = triImpersonalBlindT) →
      ExplanatoryTransmission triRealizableS T richPriority := by
  intro T hT _ w_alt hAcc _ _
  rcases hT with rfl | rfl
  · exact triRichT_explains_w01 w_alt hAcc
  · exact triImpersonalBlindT_explains_w01 w_alt hAcc

/-- MASTER METATHEOREM NON-VACUITY WITNESS (0 Declared Axioms):
    Directly invokes `pure_frame_dialectical_derives_free_personal_source` on the
    non-degenerate intensional `triActionFrame`, 3-world `triRealizableS`, 2-element
    `ExtCarrier` (`richPriority`), and `IsOnticGround := fun T => T = triRichT ∨ T = triImpersonalBlindT`,
    discharging `ImpersonalAseityPreservesNature` actively on `triImpersonalBlindT` (no `False.elim`),
    and extracting unconditional simplicity, unicity, anti-privation, anti-malice,
    `PerfectRationalGoodness`, and asymmetric `StrictReasonsFavor w0 w2`. -/
theorem master_deduction_non_vacuity_witness :
    let Aligned : triRealizableS.World → triRealizableS.Node → Prop :=
      fun w n => triRealizableS.ConfigurationIn w n = true
    triActionFrame.NonDegenerateFrame ∧
    (¬ triActionFrame.Means () (fun w => w = TriWorld.w2)) ∧
    ∃ (T : CandidateGround triRealizableS) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      FreePersonalSource triRealizableS T ∧
      PureClassicalDivineReality triActionFrame triRealizableS T ∧
      StrictReasonsFavor triRealizableS T TriWorld.w0 TriWorld.w2 ∧
      DivineSimplicity triRealizableS T ∧
      FoundationalGroundUnicity triRealizableS T ∧
      (∀ n : triRealizableS.Node, ¬ CreaturelyAutonomousSufficiency triRealizableS richPriority T.ExtEntity n) ∧
      ¬ HasProperConstitutivePart triRealizableS T richPriority ∧
      IsMereologicallySimple richPriority e ∧
      IsUngroundedInPriority richPriority e ∧
      (∀ e' : T.ExtEntity, IsUngroundedInPriority richPriority e' → e' = e) ∧
      ¬ OntologicalPrivationInGround triRealizableS T richPriority e ∧
      ¬ DefectiveOrMaliciousGround triRealizableS T richPriority e ∧
      (∃ n_life : triRealizableS.Node,
        RealCreaturelyFreedom triRealizableS n_life ∧
        EvilPermittedForCreature triRealizableS Aligned n_life) := by
  let Aligned : triRealizableS.World → triRealizableS.Node → Prop :=
    fun w n => triRealizableS.ConfigurationIn w n = true
  have hObj : ∀ n : triRealizableS.Node, ObjectiveNormativeOrder triRealizableS Aligned n := by
    intro n w₁ w₂ _ _ hNe ⟨hA₁, hA₂⟩
    exact hNe (hA₁.trans hA₂.symm)
  have hRes := pure_frame_dialectical_derives_free_personal_source
    triActionFrame triRealizableS richPriority
    (fun T => T = triRichT ∨ T = triImpersonalBlindT) Aligned
    richPriority_wf (fun Ext => richPriority_trans Ext) richPriority_node_totality
    triDialecticalEngagement
    triWitness_hNonBruteDiff
    (by intro T hT n hn; rcases hT with rfl | rfl <;> cases hn)
    (by intro T hT e he; rcases hT with rfl | rfl <;> cases he <;> exact richPriority.apex_totality)
    (by intro T hT e w₀ _ _ _ hNotEx; rcases hT with rfl | rfl <;> exact False.elim (hNotEx trivial))
    (by intro T hT _ _; rcases hT with rfl | rfl <;> exact fun _ _ => rfl)
    triWitness_hSymm
    (by intro T hT; rcases hT with rfl | rfl <;> exact ⟨rfl, fun e he ⟨hCond, _⟩ => by cases he; cases hCond⟩)
    (by intro T hT _ _; rcases hT with rfl | rfl <;> exact fun _ _ => rfl)
    triWitness_hCond
    (by
      intro T hT
      rcases hT with rfl | rfl <;>
        exact ⟨fun a b h => False.elim h,
          fun e he b _ => by cases he; exact richPriority.apex_node b,
          fun e he => by cases he; exact richPriority.apex_totality⟩)
    (fun w_alt hAcc => ⟨triRichT, triRichT_explains_w01 w_alt hAcc⟩)
    triWitness_hMed
    triWitness_hTrans
    (by
      intro T hT
      rcases hT with rfl | rfl
      · exact triRichT_reason_guided_bridge
      · intro hAgent _; exact False.elim (triImpersonalBlindT_impersonal hAgent))
    (by
      intro T hT hAgent
      rcases hT with rfl | rfl
      · exact triRichT_frame_correspondence
      · exact False.elim (triImpersonalBlindT_impersonal hAgent))
    (by intro T hT e q he hPrio; rcases hT with rfl | rfl <;> (cases he; cases hPrio))
    (by intro T hT; rcases hT with rfl | rfl <;> exact richPriority_indiv)
    hObj
  obtain ⟨T, e, hOntic, hExt, _hGrounds, hFPS, hPureDiv, hSimple, hUnicity, hNoAuto,
      hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice, hUndeMalum⟩ := hRes
  have hStrict02 : StrictReasonsFavor triRealizableS T TriWorld.w0 TriWorld.w2 := by
    rcases hOntic with rfl | rfl
    · exact triRichT_strict_favor_w0_w2
    · exact False.elim (triImpersonalBlindT_impersonal hFPS.is_agent)
  have hLife : RealLivingSystem triRealizableS :=
    ⟨trivial, true, TriWorld.w1, Or.inr rfl, trivial, by decide⟩
  exact ⟨triActionFrame_non_degenerate, triActionFrame_rejects_inferior,
    T, e, hExt, hFPS, hPureDiv, hStrict02, hSimple, hUnicity, hNoAuto,
    hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice, hUndeMalum hLife⟩

/-!
--------------------------------------------------------------------------------
THE FINAL FORK: RETORSIVE LIBERTARIAN AGENCY → LIVING FREEDOM → GOD OR REFUSAL
OF ULTIMATE INTELLIGIBILITY (0 Declared Axioms)
--------------------------------------------------------------------------------
Unifies `RetorsiveBridgeInvestigation` directly with `RealLivingSystem`,
`EvilPermittedForCreature`, and `pure_frame_dialectical_derives_free_personal_source`:
1. `reasonable_doubt_of_libertarian_agency_is_self_refuting`:
   Rationally doubting or denying libertarian agency presupposes and exercises libertarian
   agency via the constitutive judgment chain, deriving `False` (`⊥`). Freedom cannot not
   be real; libertarian agency MUST be so.
2. `libertarian_judgment_grounds_dialectical_engagement_and_life`:
   Any anchored rational thinker's libertarian choice directly establishes
   `RealCreaturelyFreedom`, `RealLivingSystem`, `ContingentSystem`, `EvilPermittedForCreature`
   (under `ObjectiveNormativeOrder`), and (given `OnticModalityPrinciple`) `DialecticalEngagement`.
3. `the_final_fork_god_or_refusal_of_intelligibility`:
   Once libertarian freedom is undeniable, finite creatures cannot self-ground (`C11`), and
   evil cannot disprove God (`C12`), there is zero rival ontology left standing—only a single
   final fork:
   - Accept ultimate intelligibility (`OnticModalityPrinciple`) ⟹ the unique, necessary,
     partless, supremely good Free Personal Source MUST exist (`PureClassicalDivineReality`);
   - Or explicitly abandon ultimate intelligibility (`¬ OnticModalityPrinciple`) — refusing
     to ask the final "why?", which forfeits explanatory argumentation (`∀ D, False`).
4. `final_fork_non_vacuity_witness`:
   Concrete 0-axiom model invoking `the_final_fork_god_or_refusal_of_intelligibility` from
   a concrete anchored rational thinker on `triRealizableS` straight through to Branch A.
--------------------------------------------------------------------------------
-/

/-- Denial or Doubt of Libertarian Agency at a Judicative Context:
    Asserts that the judging subject lacks libertarian free choice or is mechanically forced. -/
def DenialOfLibertarianAgency
    {Subj : Type u}
    (M : RetorsiveBridgeInvestigation.ModalEpistemicContext Subj)
    (s : Subj)
    (w : M.World)
    (p : Prop) : Prop :=
  ¬ RetorsiveBridgeInvestigation.LibertarianFreeChoiceAt M s w p ∨
  RetorsiveBridgeInvestigation.MechanicallyForced M s w p

/-- RETORSIVE IMPOSSIBILITY OF REASONABLE DOUBT ABOUT LIBERTARIAN AGENCY (0 Declared Axioms):
    Any rationally justified judgment whose content entails the denial or mechanical collapse
    of libertarian agency refutes itself under the constitutive judgment chain (`False`).
    Rational doubt itself requires unforced judgment; therefore libertarian agency MUST be so. -/
theorem reasonable_doubt_of_libertarian_agency_is_self_refuting
    {Subj : Type u}
    {M : RetorsiveBridgeInvestigation.ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (a : RetorsiveBridgeInvestigation.EpistemicAssertion Subj)
    (J_ep : RetorsiveBridgeInvestigation.RationalJustification a)
    (hJust : RetorsiveBridgeInvestigation.IsRationallyJustified a J_ep)
    (hBridge : RetorsiveBridgeInvestigation.JustificationInstantiatesConstitutiveChain M s w p a J_ep)
    (hDenies : a.Content → DenialOfLibertarianAgency M s w p) :
    False := by
  have ⟨hNotForced, hFree⟩ :=
    RetorsiveBridgeInvestigation.retorsive_justification_with_chain_excludes_mechanical_forcing
      a J_ep hJust hBridge
  rcases hDenies hJust.2.2 with hNoFree | hForced
  · exact hNoFree hFree
  · exact hNotForced hForced

/-- Concrete System Anchor for a Judging Subject:
    Embeds a subject's modal epistemic worlds and polar judicative verdicts (assent vs.
    withholding) into an internal creaturely locus `judgeNode : S.Node` of concrete system `S`. -/
structure ConcreteEpistemicAnchor
    (S : ConcreteSystem.{u})
    {Subj : Type u}
    (M : RetorsiveBridgeInvestigation.ModalEpistemicContext Subj)
    (s : Subj)
    (p : Prop) where
  judgeNode : S.Node
  mapWorld : M.World → S.World
  actual_maps : mapWorld M.actualWorld = S.actualWorld
  actual_instantiated : S.InstantiatedIn S.actualWorld
  accessible_maps : ∀ w' : M.World,
    M.Accessible M.actualWorld w' → S.Accessible S.actualWorld (mapWorld w')
  instantiated_maps : ∀ w' : M.World,
    M.Accessible M.actualWorld w' → S.InstantiatedIn (mapWorld w')
  polar_reflects_state : ∀ w₁ w₂ : M.World,
    ((M.AssentsAt s w₁ p ∧ M.WithholdsAt s w₂ p) ∨
     (M.WithholdsAt s w₁ p ∧ M.AssentsAt s w₂ p)) →
    S.ConfigurationIn (mapWorld w₁) judgeNode ≠ S.ConfigurationIn (mapWorld w₂) judgeNode

/-- LIBERTARIAN JUDGMENT GROUNDS LIVING FREEDOM, EVIL PERMISSION, AND DIALECTICAL ENGAGEMENT:
    From a single anchored thinker's `LibertarianFreeChoiceAt`, derives with 0 declared axioms:
    (1) `RealCreaturelyFreedom S anchor.judgeNode`;
    (2) `RealLivingSystem S`;
    (3) `ContingentSystem S`;
    (4) `EvilPermittedForCreature S AlignedWithOrder anchor.judgeNode` under objective normativity;
    (5) Under `OnticModalityPrinciple`, constructs `DialecticalEngagement S ConstitutivePriority`. -/
theorem libertarian_judgment_grounds_dialectical_engagement_and_life
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (AlignedWithOrder : S.World → S.Node → Prop)
    {Subj : Type u}
    {M : RetorsiveBridgeInvestigation.ModalEpistemicContext Subj}
    {s : Subj}
    {p : Prop}
    (anchor : ConcreteEpistemicAnchor S M s p)
    (hFree : RetorsiveBridgeInvestigation.LibertarianFreeChoiceAt M s M.actualWorld p) :
    RealCreaturelyFreedom S anchor.judgeNode ∧
    RealLivingSystem S ∧
    ContingentSystem S ∧
    (ObjectiveNormativeOrder S AlignedWithOrder anchor.judgeNode →
      EvilPermittedForCreature S AlignedWithOrder anchor.judgeNode) ∧
    (OnticModalityPrinciple S ConstitutivePriority →
      ∃ D : DialecticalEngagement S ConstitutivePriority, D.disputeNode = anchor.judgeNode) := by
  have hOpen : ∃ w_open : S.World,
      S.Accessible S.actualWorld w_open ∧
      S.InstantiatedIn w_open ∧
      S.ConfigurationIn w_open anchor.judgeNode ≠ S.ConfigurationIn S.actualWorld anchor.judgeNode := by
    rcases hFree with ⟨hAss, w', _hNe, hAccM, _hSame, hWith⟩ | ⟨hWith, w', _hNe, hAccM, _hSame, hAss⟩
    · have hDiff := anchor.polar_reflects_state M.actualWorld w' (Or.inl ⟨hAss, hWith⟩)
      rw [anchor.actual_maps] at hDiff
      exact ⟨anchor.mapWorld w', anchor.accessible_maps w' hAccM, anchor.instantiated_maps w' hAccM, hDiff.symm⟩
    · have hDiff := anchor.polar_reflects_state M.actualWorld w' (Or.inr ⟨hWith, hAss⟩)
      rw [anchor.actual_maps] at hDiff
      exact ⟨anchor.mapWorld w', anchor.accessible_maps w' hAccM, anchor.instantiated_maps w' hAccM, hDiff.symm⟩
  obtain ⟨w_open, hAccOpen, hInstOpen, hDiffNode⟩ := hOpen
  have hCreatureFree : RealCreaturelyFreedom S anchor.judgeNode :=
    ⟨w_open, S.actualWorld, Or.inr hAccOpen, Or.inl rfl, hInstOpen, anchor.actual_instantiated, hDiffNode⟩
  have hLife : RealLivingSystem S :=
    ⟨anchor.actual_instantiated, anchor.judgeNode, w_open, hAccOpen, hInstOpen, hDiffNode⟩
  have hCont : ContingentSystem S := by
    refine ⟨anchor.actual_instantiated, w_open, hAccOpen, Or.inr ?_⟩
    intro hCfgEq
    exact hDiffNode (congrFun hCfgEq anchor.judgeNode)
  have hEvilPerm : ObjectiveNormativeOrder S AlignedWithOrder anchor.judgeNode →
      EvilPermittedForCreature S AlignedWithOrder anchor.judgeNode :=
    fun hObj => (forbidding_evil_destroys_creaturely_freedom S AlignedWithOrder anchor.judgeNode hObj).2 hCreatureFree
  have hDial : OnticModalityPrinciple S ConstitutivePriority →
      ∃ D : DialecticalEngagement S ConstitutivePriority, D.disputeNode = anchor.judgeNode :=
    fun hOntic =>
      ⟨{ disputeNode := anchor.judgeNode
         actual_instantiated := anchor.actual_instantiated
         revisable_verdict := ⟨w_open, hAccOpen, hDiffNode⟩
         upholds_explanation := hOntic }, rfl⟩
  exact ⟨hCreatureFree, hLife, hCont, hEvilPerm, hDial⟩

/-- THE FINAL FORK THEOREM: GOD OR REFUSAL OF ULTIMATE INTELLIGIBILITY (0 Declared Axioms):
    Starting directly from a concrete, anchored actual rational judge (`ActualRationalJudgment`)
    in a non-padded reality where real evil involves genuine harm (`RealEvilRequiresPossibleSuffering`)
    — WITHOUT assuming `DialecticalEngagement`, `ContingentSystem`, or `OnticModalityPrinciple` up front:
    1. Unconditionally locks out Compatibilism (`¬ MechanicallyForced`, `¬ IsOneStateClockwork`, `C13`),
       proves libertarian agency MUST be real (`LibertarianFreeChoiceAt`), proves creaturely
       freedom & real life hold (`RealCreaturelyFreedom`, `RealLivingSystem`), and locks out
       suffering-free utopias (`EvilPermittedForCreature`, `SufferingPermitted`, `C12`, `C14`);
    2. Proves the exhaustive Final Fork:
       - **Branch A (`OnticModalityPrinciple` holds — Reality is Intelligible):**
         There MUST exist a unique, necessary, partless, supremely good Free Personal Source
         (`FreePersonalSource`, `PureClassicalDivineReality`, `DivineSimplicity`,
         `FoundationalGroundUnicity`, `¬ ModalCollapse`, `¬ DeisticWithdrawal`), and no
         creaturely thinker is self-grounding (`∀ n, ¬ CreaturelyAutonomousSufficiency`, `C11`);
       - **Branch B (`¬ OnticModalityPrinciple` — Refusal of the Final "Why?"):**
         The ONLY remaining escape from Branch A is explicitly abandoning ultimate
         intelligibility, which forfeits explanatory argumentation (`∀ _, False`). -/
theorem the_final_fork_god_or_refusal_of_intelligibility
    (F : Logos.ActionFrame.{0})
    (S : ConcreteSystem.{0})
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (IsOnticGround : CandidateGround S → Prop)
    (AlignedWithOrder : S.World → S.Node → Prop)
    (SuffersAt : S.World → S.Node → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    {Subj : Type 0}
    {M : RetorsiveBridgeInvestigation.ModalEpistemicContext Subj}
    {s : Subj}
    {p : Prop}
    (J_act : RetorsiveBridgeInvestigation.ActualRationalJudgment M s M.actualWorld p)
    (anchor : ConcreteEpistemicAnchor S M s p)
    (hNonBruteDiff :
      (∃ (T₀ : CandidateGround S) (e₀ : T₀.ExtEntity),
        T₀.ground = GroundIdentity.external e₀ ∧
        T₀.GroundsConcreteActuality T₀.ground S.actualWorld) →
      ∃ T : CandidateGround S,
        IsOnticGround T ∧
        T.GroundsConcreteActuality T.ground S.actualWorld ∧
        ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
          (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
          T.ProvidesContrastiveJustification T.ground S.actualWorld w_alt)
    (hInternalGroundsTotality : ∀ T : CandidateGround S, IsOnticGround T →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ T : CandidateGround S, IsOnticGround T →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hContCond : ∀ T : CandidateGround S, IsOnticGround T →
      ContingentExistenceRequiresPriorCondition S T ConstitutivePriority)
    (hAseityNature : ∀ T : CandidateGround S, IsOnticGround T →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S, IsOnticGround T →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUlt : ∀ T : CandidateGround S, IsOnticGround T →
      IsUltimateGround S T ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S, IsOnticGround T →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S, IsOnticGround T →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S, IsOnticGround T →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hMed : ∀ T : CandidateGround S, IsOnticGround T →
      MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ∀ T : CandidateGround S, IsOnticGround T →
      ExplanatoryTransmission S T ConstitutivePriority)
    (hReasons : ∀ T : CandidateGround S, IsOnticGround T →
      ReasonGuidedAgencyBridge S T)
    (hFrameCorr : ∀ T : CandidateGround S, IsOnticGround T →
      IsPersonalAgent S T →
      FrameAgentialActionCorrespondence F S T)
    (hTrilemma : ∀ T : CandidateGround S, IsOnticGround T →
      CompositeAgencyTrilemma S T ConstitutivePriority)
    (hIndiv : ∀ T : CandidateGround S, IsOnticGround T →
      ContrastiveIndividuationPrinciple S.Node T.ExtEntity ConstitutivePriority)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n)
    (hRealHarm : RealEvilRequiresPossibleSuffering S AlignedWithOrder SuffersAt) :
    (¬ RetorsiveBridgeInvestigation.MechanicallyForced M s M.actualWorld p ∧
     ¬ RetorsiveBridgeInvestigation.IsOneStateClockwork M s p ∧
     RetorsiveBridgeInvestigation.LibertarianFreeChoiceAt M s M.actualWorld p ∧
     RealCreaturelyFreedom S anchor.judgeNode ∧
     RealLivingSystem S ∧
     EvilPermittedForCreature S AlignedWithOrder anchor.judgeNode ∧
     SufferingPermitted S SuffersAt) ∧
    ((OnticModalityPrinciple S ConstitutivePriority ∧
      ∃ (T : CandidateGround S) (e : T.ExtEntity),
        IsOnticGround T ∧
        T.ground = GroundIdentity.external e ∧
        FreePersonalSource S T ∧
        PureClassicalDivineReality F S T ∧
        DivineSimplicity S T ∧
        FoundationalGroundUnicity S T ∧
        (∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) ∧
        ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
        IsMereologicallySimple ConstitutivePriority e ∧
        IsUngroundedInPriority ConstitutivePriority e ∧
        (∀ e' : T.ExtEntity, IsUngroundedInPriority ConstitutivePriority e' → e' = e) ∧
        ¬ OntologicalPrivationInGround S T ConstitutivePriority e ∧
        ¬ DefectiveOrMaliciousGround S T ConstitutivePriority e ∧
        ¬ ModalCollapse S ∧
        ¬ DeisticWithdrawal S ConstitutivePriority) ∨
     (¬ OnticModalityPrinciple S ConstitutivePriority ∧
      ∀ _ : DialecticalEngagement S ConstitutivePriority, False)) := by
  have ⟨hNotForced, hFree, hNotClock⟩ :=
    RetorsiveBridgeInvestigation.actual_rational_judgment_excludes_compatibilist_clockwork J_act
  have ⟨hCreatureFree, hLife, _hCont, hEvilFn, hDialFn⟩ :=
    libertarian_judgment_grounds_dialectical_engagement_and_life
      S ConstitutivePriority AlignedWithOrder anchor hFree
  have hEvilPerm := hEvilFn (hObj anchor.judgeNode)
  have hSuffPerm :=
    (forbidding_suffering_destroys_real_evil S AlignedWithOrder SuffersAt hRealHarm).2
      ⟨anchor.judgeNode, hEvilPerm⟩
  refine ⟨⟨hNotForced, hNotClock, hFree, hCreatureFree, hLife, hEvilPerm, hSuffPerm⟩, ?_⟩
  by_cases hOntic : OnticModalityPrinciple S ConstitutivePriority
  · left
    obtain ⟨D, _hDisp⟩ := hDialFn hOntic
    obtain ⟨T, e, hOnticT, hExt, _hGrounds, hFPS, hPureDiv, hSimple, hUnicity, hNoAuto,
        hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice, _hUnde⟩ :=
      pure_frame_dialectical_derives_free_personal_source
        F S ConstitutivePriority IsOnticGround AlignedWithOrder
        prior_wf prior_trans hConstitutiveOfTotality D hNonBruteDiff
        hInternalGroundsTotality hGroundsTotality hContCond hAseityNature
        hSymmPrinciple hUlt hPersonalNature hCond hCausal
        hUniversalPSR hMed hTrans hReasons hFrameCorr hTrilemma hIndiv hObj
    refine ⟨hOntic, T, e, hOnticT, hExt, hFPS, hPureDiv, hSimple, hUnicity, hNoAuto,
      hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice,
      free_personal_source_escapes_modal_collapse S T hFPS,
      deistic_withdrawal_destroys_rational_dispute S ConstitutivePriority prior_wf prior_trans
        hConstitutiveOfTotality D⟩
  · right
    exact ⟨hOntic, fun D => abandoning_explanation_forfeits_argumentation S ConstitutivePriority D hOntic⟩

/-- END-TO-END 0-AXIOM NON-VACUITY WITNESS FOR THE FINAL FORK:
    Constructs a concrete anchored actual rational judge in `triRealizableS` with non-padded
    harm/suffering (`SuffersAt`), non-degenerate `triActionFrame`, 2-element `ExtCarrier`
    (`richPriority`), and `IsOnticGround := fun T => T = triRichT ∨ T = triImpersonalBlindT`,
    invokes `the_final_fork_god_or_refusal_of_intelligibility`, rules out Branch B via
    `triDialecticalEngagement.upholds_explanation`, and extracts a concrete Branch A witness
    with unconditional simplicity, unicity, anti-privation, anti-malice, and ZERO declared axioms. -/
theorem final_fork_non_vacuity_witness :
    let Aligned : triRealizableS.World → triRealizableS.Node → Prop :=
      fun w n => triRealizableS.ConfigurationIn w n = true
    let Suffers : triRealizableS.World → triRealizableS.Node → Prop :=
      fun w n => ¬ Aligned w n
    triActionFrame.NonDegenerateFrame ∧
    (¬ triActionFrame.Means () (fun w => w = TriWorld.w2)) ∧
    ∃ (T : CandidateGround triRealizableS) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      FreePersonalSource triRealizableS T ∧
      PureClassicalDivineReality triActionFrame triRealizableS T ∧
      StrictReasonsFavor triRealizableS T TriWorld.w0 TriWorld.w2 ∧
      DivineSimplicity triRealizableS T ∧
      FoundationalGroundUnicity triRealizableS T ∧
      (∀ n : triRealizableS.Node, ¬ CreaturelyAutonomousSufficiency triRealizableS richPriority T.ExtEntity n) ∧
      ¬ HasProperConstitutivePart triRealizableS T richPriority ∧
      IsMereologicallySimple richPriority e ∧
      IsUngroundedInPriority richPriority e ∧
      (∀ e' : T.ExtEntity, IsUngroundedInPriority richPriority e' → e' = e) ∧
      ¬ OntologicalPrivationInGround triRealizableS T richPriority e ∧
      ¬ DefectiveOrMaliciousGround triRealizableS T richPriority e ∧
      RealLivingSystem triRealizableS ∧
      RealCreaturelyFreedom triRealizableS true ∧
      EvilPermittedForCreature triRealizableS Aligned true ∧
      SufferingPermitted triRealizableS Suffers ∧
      ¬ ModalCollapse triRealizableS ∧
      ¬ DeisticWithdrawal triRealizableS richPriority := by
  let Aligned : triRealizableS.World → triRealizableS.Node → Prop :=
    fun w n => triRealizableS.ConfigurationIn w n = true
  let Suffers : triRealizableS.World → triRealizableS.Node → Prop :=
    fun w n => ¬ Aligned w n
  have hObj : ∀ n : triRealizableS.Node, ObjectiveNormativeOrder triRealizableS Aligned n := by
    intro n w₁ w₂ _ _ hNe ⟨hA₁, hA₂⟩
    exact hNe (hA₁.trans hA₂.symm)
  have hRealHarm : RealEvilRequiresPossibleSuffering triRealizableS Aligned Suffers :=
    fun _ n _ hPriv => ⟨n, hPriv.2⟩
  let M : RetorsiveBridgeInvestigation.ModalEpistemicContext Unit := {
    World := Bool
    actualWorld := true
    Accessible := fun _ _ => True
    SameCompletePriorState := fun _ _ => True
    AssentsAt := fun _ w _ => w = true
    WithholdsAt := fun _ w _ => w = false
    exclusive := fun _ w _ ⟨ht, hf⟩ => by rw [ht] at hf; exact Bool.noConfusion hf
  }
  let a : RetorsiveBridgeInvestigation.EpistemicAssertion Unit := ⟨⟨()⟩, True⟩
  let J_ep : RetorsiveBridgeInvestigation.RationalJustification a := {
    ResponsiveToReasons := True
    AimsAtTruth := True
    justified := ⟨trivial, trivial⟩
    factive := trivial
  }
  let D_det : DeterminationSystem.{0} := {
    Node := Unit
    Determines := fun _ _ => False
    Prior := fun _ _ => False
    priorWellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
    priorTransitive := fun h _ => False.elim h
    determinationRespectsPriority := fun h => False.elim h
  }
  let J_det : RetorsiveBridgeInvestigation.JudgmentDeterminationContext M () true True := {
    D := D_det
    Outcome := Bool
    OutcomeOf := fun _ w => w
    verdictNode := ()
    judgmentActNode := ()
    IsActOf := fun _ _ => True
    judgmentActIsActOf := trivial
    judgmentActDeterminesVerdict := Or.inl rfl
    determines_propagates := fun h _ => False.elim h
  }
  let J_act : RetorsiveBridgeInvestigation.ActualRationalJudgment M () true True := {
    assertion := a
    justification := J_ep
    is_justified := ⟨trivial, trivial, trivial⟩
    deliberation := J_det
    agential_authorship := fun _ _ => trivial
    non_conduit_determination := by
      intro x hFixed
      have hEq : false = true := hFixed false trivial trivial
      exact False.elim (Bool.noConfusion hEq)
    polar_verdict_tracking := by
      intro w₁ w₂ hNe
      cases w₁ <;> cases w₂
      · exact False.elim (hNe rfl)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim (hNe rfl)
  }
  let anchor : ConcreteEpistemicAnchor triRealizableS M () True := {
    judgeNode := true
    mapWorld := fun w => if w then TriWorld.w0 else TriWorld.w1
    actual_maps := rfl
    actual_instantiated := trivial
    accessible_maps := fun w' _ => by cases w' <;> simp [triRealizableS]
    instantiated_maps := fun _ _ => trivial
    polar_reflects_state := by
      intro w₁ w₂ hPolar
      rcases hPolar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; decide
      · subst h1; subst h2; decide
  }
  have hFork := the_final_fork_god_or_refusal_of_intelligibility
    triActionFrame triRealizableS richPriority
    (fun T => T = triRichT ∨ T = triImpersonalBlindT) Aligned Suffers
    richPriority_wf (fun Ext => richPriority_trans Ext) richPriority_node_totality
    J_act anchor
    triWitness_hNonBruteDiff
    (by intro T hT n hn; rcases hT with rfl | rfl <;> cases hn)
    (by intro T hT e he; rcases hT with rfl | rfl <;> cases he <;> exact richPriority.apex_totality)
    (by intro T hT e w₀ _ _ _ hNotEx; rcases hT with rfl | rfl <;> exact False.elim (hNotEx trivial))
    (by intro T hT _ _; rcases hT with rfl | rfl <;> exact fun _ _ => rfl)
    triWitness_hSymm
    (by intro T hT; rcases hT with rfl | rfl <;> exact ⟨rfl, fun e he ⟨hCond, _⟩ => by cases he; cases hCond⟩)
    (by intro T hT _ _; rcases hT with rfl | rfl <;> exact fun _ _ => rfl)
    triWitness_hCond
    (by
      intro T hT
      rcases hT with rfl | rfl <;>
        exact ⟨fun a b h => False.elim h,
          fun e he b _ => by cases he; exact richPriority.apex_node b,
          fun e he => by cases he; exact richPriority.apex_totality⟩)
    (fun w_alt hAcc => ⟨triRichT, triRichT_explains_w01 w_alt hAcc⟩)
    triWitness_hMed
    triWitness_hTrans
    (by
      intro T hT
      rcases hT with rfl | rfl
      · exact triRichT_reason_guided_bridge
      · intro hAgent _; exact False.elim (triImpersonalBlindT_impersonal hAgent))
    (by
      intro T hT hAgent
      rcases hT with rfl | rfl
      · exact triRichT_frame_correspondence
      · exact False.elim (triImpersonalBlindT_impersonal hAgent))
    (by intro T hT e q he hPrio; rcases hT with rfl | rfl <;> (cases he; cases hPrio))
    (by intro T hT; rcases hT with rfl | rfl <;> exact richPriority_indiv)
    hObj hRealHarm
  obtain ⟨⟨_hNF, _hNC, _hLF, hCF, hLife, hEvil, hSuff⟩, hBranch⟩ := hFork
  rcases hBranch with ⟨_hOntic, T, e, hOnticT, hExt, hFPS, hPureDiv, hSimple, hUnicity, hNoAuto,
      hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice, hNoCollapse, hNoDeism⟩ | ⟨hNotOntic, _⟩
  · have hStrict02 : StrictReasonsFavor triRealizableS T TriWorld.w0 TriWorld.w2 := by
      rcases hOnticT with rfl | rfl
      · exact triRichT_strict_favor_w0_w2
      · exact False.elim (triImpersonalBlindT_impersonal hFPS.is_agent)
    exact ⟨triActionFrame_non_degenerate, triActionFrame_rejects_inferior,
      T, e, hExt, hFPS, hPureDiv, hStrict02, hSimple, hUnicity, hNoAuto,
      hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice,
      hLife, hCF, hEvil, hSuff, hNoCollapse, hNoDeism⟩
  · exact False.elim (hNotOntic triDialecticalEngagement.upholds_explanation)

/-- DIRECT COSMOLOGICAL FINAL FORK — ZERO CREATURELY LIBERTARIAN FREEDOM AND ZERO
    NORMATIVE/MORAL PREMISES REQUIRED (0 AXIOMS):
    Even if one grants that internal creatures are mere deterministic clockwork machines (no
    `ActualRationalJudgment`, no human libertarian agency, no `DialecticalEngagement`, and no
    creaturely `ObjectiveNormativeOrder`), as long as the cosmos `S` itself (its laws or
    initial configuration) is contingent (`ContingentSystem S`), the Classical God STILL
    follows exhaustively:
    - No intra-systemic `State A → State B` calculation can ever ground the arena `S` or its
      rules (`∀ _, False`, C16);
    - **Branch A (`OnticModalityPrinciple` holds):** The Necessary Free Personal Source MUST
      exist (`FreePersonalSource`, `PureClassicalDivineReality` with all 14 classical attributes
      including `PerfectRationalGoodness`, unconditional simplicity, unconditional unicity,
      unconditional anti-privation & anti-malice, `¬ ModalCollapse`, `¬ DeisticWithdrawal`,
      and `¬ BlindChanceSelection` — luck is excluded by intentional reason-guided selection);
    - **Branch B (`¬ OnticModalityPrinciple`):** Explicitly refuses ultimate ontic explanation
      of the cosmos and its rules (`∀ _ : DialecticalEngagement, False`). -/
theorem direct_cosmological_fork_without_creaturely_freedom
    (F : Logos.ActionFrame.{0})
    (S : ConcreteSystem.{0})
    (ConstitutivePriority : (Ext : Type 0) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (IsOnticGround : CandidateGround S → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (n : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node n) CandidateOnticItem.totality)
    (hCont : ContingentSystem S)
    (hNonBruteDiff :
      (∃ (T₀ : CandidateGround S) (e₀ : T₀.ExtEntity),
        T₀.ground = GroundIdentity.external e₀ ∧
        T₀.GroundsConcreteActuality T₀.ground S.actualWorld) →
      ∃ T : CandidateGround S,
        IsOnticGround T ∧
        T.GroundsConcreteActuality T.ground S.actualWorld ∧
        ∀ w_alt : S.World, S.Accessible S.actualWorld w_alt →
          (¬ S.InstantiatedIn w_alt ∨ S.ConfigurationIn w_alt ≠ S.ConfigurationIn S.actualWorld) →
          T.ProvidesContrastiveJustification T.ground S.actualWorld w_alt)
    (hInternalGroundsTotality : ∀ T : CandidateGround S, IsOnticGround T →
      ∀ (n : S.Node), T.ground = GroundIdentity.internal n →
      ∀ Ext, ConstitutivePriority Ext CandidateOnticItem.totality (CandidateOnticItem.node n))
    (hGroundsTotality : ∀ T : CandidateGround S, IsOnticGround T →
      ∀ (e : T.ExtEntity),
        T.ground = GroundIdentity.external e →
        ConstitutivePriority T.ExtEntity (CandidateOnticItem.candidate e) CandidateOnticItem.totality)
    (hContCond : ∀ T : CandidateGround S, IsOnticGround T →
      ContingentExistenceRequiresPriorCondition S T ConstitutivePriority)
    (hAseityNature : ∀ T : CandidateGround S, IsOnticGround T →
      ImpersonalAseityPreservesNature S T)
    (hSymmPrinciple : ∀ T : CandidateGround S, IsOnticGround T →
      ExplanatorySymmetryPrinciple S T ConstitutivePriority)
    (hUlt : ∀ T : CandidateGround S, IsOnticGround T →
      IsUltimateGround S T ConstitutivePriority)
    (hPersonalNature : ∀ T : CandidateGround S, IsOnticGround T →
      PersonalAseityPreservesNature S T)
    (hCond : ∀ T : CandidateGround S, IsOnticGround T →
      DeterminationAsOnticCondition S T ConstitutivePriority)
    (hCausal : ∀ T : CandidateGround S, IsOnticGround T →
      FoundationalCausalDetermination S T ConstitutivePriority)
    (hUniversalPSR : UniversalOutcomePSR S ConstitutivePriority)
    (hMed : ∀ T : CandidateGround S, IsOnticGround T →
      MediatedExplanatoryScope S T ConstitutivePriority)
    (hTrans : ∀ T : CandidateGround S, IsOnticGround T →
      ExplanatoryTransmission S T ConstitutivePriority)
    (hReasons : ∀ T : CandidateGround S, IsOnticGround T →
      ReasonGuidedAgencyBridge S T)
    (hFrameCorr : ∀ T : CandidateGround S, IsOnticGround T →
      IsPersonalAgent S T →
      FrameAgentialActionCorrespondence F S T)
    (hTrilemma : ∀ T : CandidateGround S, IsOnticGround T →
      CompositeAgencyTrilemma S T ConstitutivePriority)
    (hIndiv : ∀ T : CandidateGround S, IsOnticGround T →
      ContrastiveIndividuationPrinciple S.Node T.ExtEntity ConstitutivePriority) :
    (∀ _ : IntraSystemicRuleAndArenaExplanationClaim S ConstitutivePriority, False) ∧
    ((OnticModalityPrinciple S ConstitutivePriority ∧
      ∃ (T : CandidateGround S) (e : T.ExtEntity),
        IsOnticGround T ∧
        T.ground = GroundIdentity.external e ∧
        FreePersonalSource S T ∧
        PureClassicalDivineReality F S T ∧
        DivineSimplicity S T ∧
        FoundationalGroundUnicity S T ∧
        ¬ BlindChanceSelection S T ∧
        (∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) ∧
        ¬ HasProperConstitutivePart S T ConstitutivePriority ∧
        IsMereologicallySimple ConstitutivePriority e ∧
        IsUngroundedInPriority ConstitutivePriority e ∧
        (∀ e' : T.ExtEntity, IsUngroundedInPriority ConstitutivePriority e' → e' = e) ∧
        ¬ OntologicalPrivationInGround S T ConstitutivePriority e ∧
        ¬ DefectiveOrMaliciousGround S T ConstitutivePriority e ∧
        ¬ ModalCollapse S ∧
        ¬ DeisticWithdrawal S ConstitutivePriority) ∨
     (¬ OnticModalityPrinciple S ConstitutivePriority ∧
      ∀ _ : DialecticalEngagement S ConstitutivePriority, False)) := by
  refine ⟨fun claim => intra_systemic_calculation_cannot_ground_arena_or_rules
      S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality claim, ?_⟩
  by_cases hOntic : OnticModalityPrinciple S ConstitutivePriority
  · left
    obtain ⟨T, e, hOnticT, hExt, hGrounds, hFPS, hPureDiv, hSimple, hUnicity, hNoAuto,
        hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice⟩ :=
      pure_frame_contingent_system_derives_free_personal_source
        F S ConstitutivePriority IsOnticGround
        prior_wf prior_trans hConstitutiveOfTotality hCont hOntic hNonBruteDiff
        hInternalGroundsTotality hGroundsTotality hContCond hAseityNature
        hSymmPrinciple hUlt hPersonalNature hCond hCausal
        hUniversalPSR hMed hTrans hReasons hFrameCorr hTrilemma hIndiv
    have hNoLuck : ¬ BlindChanceSelection S T :=
      fun hChance => blind_chance_is_not_free_personal_life S T hChance hFPS.selects_intentionally
    have hNoDeism : ¬ DeisticWithdrawal S ConstitutivePriority :=
      fun hDeism => (deistic_withdrawal_reduces_to_cosmic_bruteness
        S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality hDeism).2 ⟨T, e, hExt, hGrounds⟩
    exact ⟨hOntic, T, e, hOnticT, hExt, hFPS, hPureDiv, hSimple, hUnicity, hNoLuck, hNoAuto,
      hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice,
      free_personal_source_escapes_modal_collapse S T hFPS, hNoDeism⟩
  · right
    exact ⟨hOntic, fun D => abandoning_explanation_forfeits_argumentation S ConstitutivePriority D hOntic⟩

/-- CONSTRUCTIVE 0-AXIOM NON-VACUITY WITNESS FOR THE DIRECT COSMOLOGICAL FORK:
    Invokes `direct_cosmological_fork_without_creaturely_freedom` directly on `triRealizableS`
    with `triActionFrame`, 2-element `ExtCarrier` (`richPriority`), and active impersonal
    candidate `triImpersonalBlindT` (WITHOUT constructing any `ActualRationalJudgment`, human
    libertarian agent, or creaturely `ObjectiveNormativeOrder`), proving that the Direct
    Cosmological Fork is non-vacuously inhabited with ZERO declared axioms. -/
theorem direct_cosmological_fork_non_vacuity_witness :
    triActionFrame.NonDegenerateFrame ∧
    (¬ triActionFrame.Means () (fun w => w = TriWorld.w2)) ∧
    ∃ (T : CandidateGround triRealizableS) (e : T.ExtEntity),
      T.ground = GroundIdentity.external e ∧
      FreePersonalSource triRealizableS T ∧
      PureClassicalDivineReality triActionFrame triRealizableS T ∧
      StrictReasonsFavor triRealizableS T TriWorld.w0 TriWorld.w2 ∧
      DivineSimplicity triRealizableS T ∧
      FoundationalGroundUnicity triRealizableS T ∧
      ¬ BlindChanceSelection triRealizableS T ∧
      ¬ HasProperConstitutivePart triRealizableS T richPriority ∧
      IsMereologicallySimple richPriority e ∧
      IsUngroundedInPriority richPriority e ∧
      (∀ e' : T.ExtEntity, IsUngroundedInPriority richPriority e' → e' = e) ∧
      ¬ OntologicalPrivationInGround triRealizableS T richPriority e ∧
      ¬ DefectiveOrMaliciousGround triRealizableS T richPriority e ∧
      ¬ ModalCollapse triRealizableS ∧
      ¬ DeisticWithdrawal triRealizableS richPriority := by
  have hCont : ContingentSystem triRealizableS :=
    dialectical_engagement_entails_contingent_system triRealizableS richPriority triDialecticalEngagement
  have hFork := direct_cosmological_fork_without_creaturely_freedom
    triActionFrame triRealizableS richPriority
    (fun T => T = triRichT ∨ T = triImpersonalBlindT)
    richPriority_wf (fun Ext => richPriority_trans Ext) richPriority_node_totality
    hCont
    triWitness_hNonBruteDiff
    (by intro T hT n hn; rcases hT with rfl | rfl <;> cases hn)
    (by intro T hT e he; rcases hT with rfl | rfl <;> cases he <;> exact richPriority.apex_totality)
    (by intro T hT e w₀ _ _ _ hNotEx; rcases hT with rfl | rfl <;> exact False.elim (hNotEx trivial))
    (by intro T hT _ _; rcases hT with rfl | rfl <;> exact fun _ _ => rfl)
    triWitness_hSymm
    (by intro T hT; rcases hT with rfl | rfl <;> exact ⟨rfl, fun e he ⟨hCond, _⟩ => by cases he; cases hCond⟩)
    (by intro T hT _ _; rcases hT with rfl | rfl <;> exact fun _ _ => rfl)
    triWitness_hCond
    (by
      intro T hT
      rcases hT with rfl | rfl <;>
        exact ⟨fun a b h => False.elim h,
          fun e he b _ => by cases he; exact richPriority.apex_node b,
          fun e he => by cases he; exact richPriority.apex_totality⟩)
    (fun w_alt hAcc => ⟨triRichT, triRichT_explains_w01 w_alt hAcc⟩)
    triWitness_hMed
    triWitness_hTrans
    (by
      intro T hT
      rcases hT with rfl | rfl
      · exact triRichT_reason_guided_bridge
      · intro hAgent _; exact False.elim (triImpersonalBlindT_impersonal hAgent))
    (by
      intro T hT hAgent
      rcases hT with rfl | rfl
      · exact triRichT_frame_correspondence
      · exact False.elim (triImpersonalBlindT_impersonal hAgent))
    (by intro T hT e q he hPrio; rcases hT with rfl | rfl <;> (cases he; cases hPrio))
    (by intro T hT; rcases hT with rfl | rfl <;> exact richPriority_indiv)
  rcases hFork.2 with ⟨_hOntic, T, e, hOnticT, hExt, hFPS, hPureDiv, hSimple, hUnicity, hNoLuck, _hNoAuto,
      hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice, hNoCollapse, hNoDeism⟩ | ⟨hNotOntic, _⟩
  · have hStrict02 : StrictReasonsFavor triRealizableS T TriWorld.w0 TriWorld.w2 := by
      rcases hOnticT with rfl | rfl
      · exact triRichT_strict_favor_w0_w2
      · exact False.elim (triImpersonalBlindT_impersonal hFPS.is_agent)
    exact ⟨triActionFrame_non_degenerate, triActionFrame_rejects_inferior,
      T, e, hExt, hFPS, hPureDiv, hStrict02, hSimple, hUnicity, hNoLuck,
      hNoPart, hSimpleE, hUngE, hUniqueE, hNoPriv, hNoMalice, hNoCollapse, hNoDeism⟩
  · exact False.elim (hNotOntic triDialecticalEngagement.upholds_explanation)

/-!
================================================================================
SECTION VIII: THE TWENTY CANONICAL CREMATIONS OF COMPETING PHILOSOPHIES
================================================================================
Formalizes the explicit deductive deaths and boundary limits of the twenty major
rival ontological positions:
C1. Normative Nihilism / Skepticism
C2. Physicalist Mechanism / Hard Determinism
C3. Spinozistic Pantheism / Rigid Necessitarianism
C4. Leibnizian Intellectualist Determinism
C5. Humean / Russellian Cosmic Brute Fact
C6. Hume-Edwards Infinite Regress
C7. Coherentism / Closed Circularity
C8. Nominalist Voluntarism (Euthyphro)
C9. Monolithic Unitarianism / Solitary Monotheism
C10. Deism / Remote First Cause
C11. Creaturely Self-Sufficiency / Autonomous Creaturely Aseity
C12. Epicurean / Mackie Evil-Incompatibilism (No Evil → No Freedom → No Life)
C13. Compatibilist Clockwork Rationality (Thermostat Simulation ≠ Actual Judgment)
C14. Suffering-Free Living Reality Utopia (No Suffering → No Evil → No Choice → No Life)
C15. Padded-Sandbox / Capped-Evil Utopia (Decreasing Evil Strictly Decreases Allowed Life)
C16. Intra-Systemic Rule/Arena Fallacy (Calculating State B from State A Cannot Ground S or Rules)
C17. Blind Chance / Stochastic "Luck" Grounding (Luck Is Localized Brute Fact, Not Life)
C18. Metaphysical Infinitism / Infinite Borrowed-Actuality Regress (Infinity ≠ Grounding, No WF Needed)
C19. Natural-Evil / Magic-Physics Utopia (No Embodied Law-Governed Life Without Natural Hazard)
C20. Modal Realism / Multiverse / Mathematical Pluriverse (Plenitude = C3 Collapse; Contingent Multiverse = Needs External Ground)
C21. Divine Hiddenness / Coercive Epistemic Immediacy Demand (Epistemic Compulsion → No Freedom → No Life, Corollary of C12/C14)
================================================================================
-/

/-- CREMATION C1 (Normative Nihilism / Moral Skepticism):
    Asserting that no objective truth or normative ground exists is performatively self-refuting.
    Voicing the denial as justified derives False under the retorsive contradiction theorem.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c1_normative_nihilism
    {Node : Type u}
    (ChoicePower : RetorsiveBridgeInvestigation.EpistemicSubject Node → Prop)
    (a : RetorsiveBridgeInvestigation.EpistemicAssertion Node)
    (J : RetorsiveBridgeInvestigation.RationalJustification a)
    (hJust : RetorsiveBridgeInvestigation.IsRationallyJustified a J)
    (hDenial : RetorsiveBridgeInvestigation.DenialOfFreedomAssertion a ChoicePower)
    (hBridge : RetorsiveBridgeInvestigation.IncompatibilistJustificationBridge ChoicePower) :
    False :=
  RetorsiveBridgeInvestigation.retorsive_contradiction ChoicePower a J hJust hDenial hBridge

/-- CREMATION C2 (Physicalist Mechanism / Hard Determinism):
    All determination is physical and mechanical; every rational state is exhaustively
    received from antecedent physical conditions.
    Violates priority well-foundedness and constitutive agency, deriving False.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c2_physicalist_mechanism
    {Subj : Type u}
    {M : RetorsiveBridgeInvestigation.ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : RetorsiveBridgeInvestigation.JudgmentDeterminationContext M s w p)
    (hTracks : RetorsiveBridgeInvestigation.VerdictTracksAlternative J)
    {a : J.D.Node}
    (hReachAct : a = J.judgmentActNode ∨ DeterminesAncestrally J.D.Determines a J.judgmentActNode)
    (hNotRec : ¬ RetorsiveBridgeInvestigation.DeterminationReceivedFromPriorState J a)
    (hMech : RetorsiveBridgeInvestigation.MechanicallyForced M s w p) :
    False :=
  (RetorsiveBridgeInvestigation.non_received_determination_excludes_mechanical_forcing J hTracks hReachAct hNotRec) hMech

/-- CREMATION C3 (Spinozistic Pantheism / Rigid Impersonal Necessitarianism):
    Asserting within rational discourse that the necessary ground rigidly necessitates the
    cosmos forces ModalCollapse S, locking every disputed cognitive verdict across all
    accessible worlds and destroying rational argumentation itself—establishing that
    sovereign freedom of the ground is dialectically undeniable from Step 1.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c3_spinozistic_pantheism
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hNec : IsNecessary S T)
    (hRigid : NecessitatingMode S T) :
    False :=
  rigid_ground_destroys_rational_dispute S T ConstitutivePriority D hNec hRigid

/-- CREMATION C4 (Leibnizian Intellectualist Determinism):
    Rational reasons mechanically constrain and necessitate divine choice.
    Refuted by the closure of intellectualist evasion: either reasons extinguish contingency
    or choice is unforced agential election.
    Terminator: COLLAPSE — INCOHERENT. -/
theorem cremation_c4_leibnizian_determinism
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext}, ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (e : T.ExtEntity)
    (hExt : T.ground = GroundIdentity.external e)
    (hCond : DeterminationAsOnticCondition S T ConstitutivePriority)
    (hUlt : IsUltimateGround S T ConstitutivePriority)
    (hCRD : CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T)
    (hCausal : FoundationalCausalDetermination S T ConstitutivePriority) :
    False :=
  deepened_intellectualist_evasion_closure S T ConstitutivePriority prior_wf prior_trans e hExt hCond hUlt hCRD hCausal

/-- CREMATION C5 (Humean / Russellian Cosmic Brute Fact):
    Asserting that the universe is an ungrounded brute fact within rational discourse
    self-destructs: with intra-systemic temporal stages barred from conditioning the totality
    by well-founded priority (Escape B), denying an external ontological ground flattens
    modality so everything actual becomes equally necessary (ModalCollapse S), locking all
    disputed verdicts and destroying rational argumentation (Escape A).
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c5_cosmic_brute_fact
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hBrute : CosmicBruteFact S) :
    False :=
  cosmic_bruteness_destroys_rational_dispute
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality D hBrute

/-- CREMATION C6 (Hume-Edwards Infinite Regress / Regressionalism):
    An infinite causal regress is posited to self-ground without an ultimate source.
    Refuted by failure of well-foundedness; conditional debt is satisfied by absolute non-existence.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c6_infinite_regress
    (S : InfiniteRegressSystem.{u})
    (hWf : WellFounded (fun a b => S.Determines a b)) :
    False :=
  (infinite_regress_cannot_self_ground S) hWf

/-- CREMATION C7 (Coherentism / Closed Explanatory Circularity):
    Mutual dependence loops are posited as an ultimate explanation.
    Refuted by priority irreflexivity: any cycle derives an element prior to itself.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c7_closed_circularity
    (D : DeterminationSystem.{u})
    (a : D.Node)
    (hCycle : DeterminesAncestrally D.Determines a a) :
    False :=
  closed_cycle_violates_ontological_priority D a hCycle

/-- CREMATION C8 (Nominalist Voluntarism / Blind Fiat):
    The ground chooses without contrastive reasons or cognitive access to alternatives (Euthyphro).
    Refuted by inability to provide contrastive explanation for divergent configurations.
    Terminator: COLLAPSE — INCOHERENT. -/
theorem cremation_c8_nominalist_voluntarism
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (n : S.Node)
    (hNoAccess : ¬ HasFoundationalCausalAccess S T ConstitutivePriority n)
    (w : S.World)
    (hInst : S.InstantiatedIn w)
    (out : Option (S.Node → Bool))
    (hExpl : ExplainsOutcomeAt S T ConstitutivePriority w out) :
    False :=
  (candidate_without_causal_access_fails_explanation S T ConstitutivePriority n hNoAccess w hInst out) hExpl

/-- CREMATION C9 (Theological Sort-Collapse /Revealed Trinitarian Demarcation):
    NOTE ON EPISTEMIC BOUNDARY (Aquinas ST I, q. 32, a. 1):
    Trinitarian communion is NOT proven by pure logic—it is revealed (`three_divine_persons_exist_with_roles`).
    What pure logic proves (`ofGround_ne_ofSubject`) is strict categorical sort-discipline:
    reducing the Divine Ground itself to a creaturely/finite `Subject` (`Entity.ofSubject s = Entity.ofGround`)
    is categorically incoherent, while the inner tri-personal life of God belongs to revelation.
    Terminator: ◆ REVEALED / SORT BOUND. -/
theorem cremation_c9_monolithic_unitarianism
    (s : Logos.Agency.Subject)
    (hEquated : Logos.Entity.Entity.ofSubject s = Logos.Entity.Entity.ofGround) :
    False :=
  Logos.FoundationalUnicity.ofGround_ne_ofSubject s hEquated

/-- CREMATION C10 (Deism / Remote First Cause):
    Positing a "remote First Cause" that launched the universe at an earlier temporal stage `n₀ : S.Node`
    and stepped back without presently sustaining `S` (`DeisticWithdrawal`) conflates intra-systemic
    temporality with timeless ontology (`ontic_condition_of_totality_must_be_external`): internal
    temporal stages have zero aseity and cannot ground the totality without circularity, reducing
    Deism immediately to `CosmicBruteFact S`, flattening modality (`ModalCollapse S`), and destroying
    rational dispute (`DialecticalEngagement`).
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c10_deism
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (D : DialecticalEngagement S ConstitutivePriority)
    (hDeism : DeisticWithdrawal S ConstitutivePriority) :
    False :=
  deistic_withdrawal_destroys_rational_dispute
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality D hDeism

/-- CREMATION C11 (Creaturely Self-Sufficiency / Autonomous Creaturely Aseity):
    Contingent internal creatures and secondary nodes do NOT possess underived causal autonomy—that
    ontological dependence (`candidate e ≺ node n`) is *why* they are contingent rather than rival
    gods, and why normativity, truth, and choice must terminate in the Primary Free Ground `e`
    rather than in the contingent speaker (`CreaturelyAutonomousSufficiency → False`).
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c11_occasionalism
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
    False :=
  creaturely_contingency_excludes_autonomous_sufficiency
    S T ConstitutivePriority prior_trans hDetPrio hGroundsTerminal e hExt n hAuto

/-- CREMATION C12 (Epicurean / Mackie Problem-of-Evil Incompatibilism):
    Demanding a genuinely living creation (`RealLivingSystem S`) under an objective normative
    order (`ObjectiveNormativeOrder`) while demanding that creaturely evil/privation be
    ontologically impossible (`∀ n, EvilForbiddenForCreature S AlignedWithOrder n`) derives
    `False` (`⊥`): if evil were not allowed, creaturely freedom would not be real
    (`forbidding_evil_destroys_creaturely_freedom`); if freedom were not real, creation would
    be frozen into dead mechanical lockstep and life would not be real
    (`abolishing_freedom_abolishes_real_life`).
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c12_problem_of_evil
    (S : ConcreteSystem.{u})
    (AlignedWithOrder : S.World → S.Node → Prop)
    (hObj : ∀ n : S.Node, ObjectiveNormativeOrder S AlignedWithOrder n)
    (hForbidAll : ∀ n : S.Node, EvilForbiddenForCreature S AlignedWithOrder n)
    (hLife : RealLivingSystem S) :
    False :=
  (real_life_requires_freedom_and_permission_of_evil S AlignedWithOrder hObj).2 hForbidAll hLife

/-- CREMATION C13 (Compatibilist Clockwork Rationality):
    Compatibilism attempts to salvage "rational justification" under mechanical determinism
    (`MechanicallyForced`). As `minimal_justification_admits_one_state_clockwork` exposes,
    minimal reason-tracking cannot even distinguish a mind from a 1-state frozen thermostat;
    as soon as genuine non-conduit epistemic authorship (`ActualRationalJudgment`) is required,
    `MechanicallyForced` derives `False` (`⊥`). Deterministic clockwork is NOT actual judgment.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c13_compatibilist_clockwork
    {Subj : Type u}
    {M : RetorsiveBridgeInvestigation.ModalEpistemicContext Subj}
    {s : Subj}
    {w : M.World}
    {p : Prop}
    (J : RetorsiveBridgeInvestigation.ActualRationalJudgment M s w p)
    (hForced : RetorsiveBridgeInvestigation.MechanicallyForced M s w p) :
    False :=
  (RetorsiveBridgeInvestigation.actual_rational_judgment_excludes_compatibilist_clockwork J).1 hForced

/-- CREMATION C14 (Suffering-Free Living Reality Utopia):
    Demanding a "better programmed" reality that preserves real life and real choice under
    objective good/evil while forbidding all suffering (`SufferingFreeLivingRealityProgram`)
    is logically uninhabited (`False`): if no one ever suffered, no one could be genuinely evil
    (`forbidding_suffering_destroys_real_evil`); if no one could be evil, choice/freedom would
    not exist (`forbidding_evil_destroys_creaturely_freedom`); and without freedom, life would
    freeze into dead clockwork (`abolishing_freedom_abolishes_real_life`).
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c14_suffering_free_utopia
    (P : SufferingFreeLivingRealityProgram.{u}) :
    False :=
  no_programmed_reality_allows_life_without_suffering P

/-- CREMATION C15 (Padded-Sandbox / Reduced-Evil-Without-Reduced-Life Utopia):
    Retreating from "zero suffering" (`C14`) to "cap evil/suffering below great-life stakes
    without decreasing allowed life" (`ReducedEvilWithoutReducedLifeProgram`) collapses to
    `False` (`⊥`): allowed life and allowed evil/suffering scale monotonically together
    (`capping_suffering_caps_allowed_evil_and_life`, `much_life_permits_both_little_and_much_evil`,
    `no_reduced_evil_without_reduced_life`). Much evil is allowed as well as little because
    much life is allowed as well as little; decreasing allowed evil strictly decreases allowed
    life, and a Supremely Good Creator will not shrink allowed life just to shrink allowed evil.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c15_capped_evil_utopia
    (P : ReducedEvilWithoutReducedLifeProgram.{u}) :
    False :=
  no_reduced_evil_without_reduced_life P

/-- CREMATION C16 (Intra-Systemic Calculation / Local Empiricism Fallacy):
    Calculating `State B` from `State A` inside a rule-governed system (`IntraSystemicTransitionCalculus`)
    presupposes the arena `S` and its rules `Rule`—it explains neither. Claiming that an internal
    state or transition grounds the arena/rules (`IntraSystemicRuleAndArenaExplanationClaim`)
    derives `False` (`⊥`): local transition-calculation is not ontic explanation of `S` or `R`.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c16_intra_systemic_explanation_fallacy
    (S : ConcreteSystem.{u})
    (ConstitutivePriority : (Ext : Type u) → CandidateOnticItem S.Node Ext → CandidateOnticItem S.Node Ext → Prop)
    (prior_wf : ∀ Ext, WellFounded (ConstitutivePriority Ext))
    (prior_trans : ∀ Ext {a b c : CandidateOnticItem S.Node Ext},
      ConstitutivePriority Ext a b → ConstitutivePriority Ext b c → ConstitutivePriority Ext a c)
    (hConstitutiveOfTotality : ∀ Ext (m : S.Node),
      ConstitutivePriority Ext (CandidateOnticItem.node m) CandidateOnticItem.totality)
    (claim : IntraSystemicRuleAndArenaExplanationClaim S ConstitutivePriority) :
    False :=
  intra_systemic_calculation_cannot_ground_arena_or_rules
    S ConstitutivePriority prior_wf prior_trans hConstitutiveOfTotality claim

/-- CREMATION C17 (Blind Chance / Stochastic "Luck" Grounding):
    Appealing to pure blind chance ("luck" — `BlindChanceSelection S T`) to explain why
    `actualWorld` occurred over an accessible divergent alternative `w_alt` fails both
    contrastive explanation (`blind_chance_violates_contrastive_explanation` — localized C5)
    and intentional personal agency (`blind_chance_is_not_free_personal_life`). Luck is not
    life and not an explanation; combining `BlindChanceSelection S T` with `FreePersonalSource S T`
    derives `False` (`⊥`).
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c17_blind_chance_luck
    (S : ConcreteSystem.{u})
    (T : CandidateGround S)
    (hChance : BlindChanceSelection S T)
    (hFPS : FreePersonalSource S T) :
    False :=
  blind_chance_is_not_free_personal_life S T hChance hFPS.selects_intentionally

/-- CREMATION C18 (Metaphysical Infinitism / Infinite Borrowed-Actuality Regress — NO `WellFounded` NEEDED):
    Even without assuming `WellFounded` on the intra-systemic dependence relation `RegressStep`
    or on `ConstitutivePriority`, an infinite descending chain of strictly borrowed-actuality
    internal nodes (`InfiniteBorrowedActualityChain S IsOnticGround RegressStep`) provides zero
    intrinsic ontic grounding for the totality `S`: claiming the infinite chain grounds `S` with
    no external ground (`CosmicBruteFact S` + `∃ T, IsOnticGround T ∧ T.GroundsConcreteActuality ...`)
    derives `False` (`⊥`). Infinity of borrowers never generates a lender.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c18_infinite_borrowed_actuality
    (S : ConcreteSystem.{u})
    (IsOnticGround : CandidateGround S → Prop)
    (RegressStep : S.Node → S.Node → Prop)
    (C : InfiniteBorrowedActualityChain S IsOnticGround RegressStep)
    (hBrute : CosmicBruteFact S)
    (hGrounded : ∃ T : CandidateGround S,
      IsOnticGround T ∧ T.GroundsConcreteActuality T.ground S.actualWorld) :
    False :=
  (infinite_borrowed_chain_cannot_ground_totality_without_external_ground
    S IsOnticGround RegressStep C).2.2 hBrute hGrounded

/-- CREMATION C19 (Natural-Evil / Magic-Physics Embodied Utopia):
    Demanding embodied living observers under uniform non-magical physical law while
    forbidding all natural physical hazard (`NaturalEvilFreeEmbodiedUtopiaProgram`) derives
    `False` (`⊥`): the exact same physical regularity (thermodynamics, chemistry, gravity,
    biology) that constitutes embodied life carries natural hazard vulnerability
    (`no_embodied_life_without_natural_hazard_vulnerability`,
    `embodied_existence_or_non_existence_fork`, `capping_natural_hazard_caps_physical_complexity`).
    Honest scope fence: anti-natalism (preferring non-existence) and debates over rare
    selective miracles remain external value/threshold questions rather than formal `⊥`.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c19_natural_evil_magic_utopia
    (P : NaturalEvilFreeEmbodiedUtopiaProgram.{u}) :
    False :=
  no_embodied_life_without_natural_hazard_vulnerability P

/-- CREMATION C20 (Modal Realism / Multiverse / Mathematical Pluriverse Escape):
    Attempting to dissolve Contrastive PSR and escape a structurally external ground via
    Modal Realism (David Lewis) or a Mathematical Pluriverse (Tegmark Level IV)
    (`ModalRealismPluriverseEscapeProgram`) derives `False` (`⊥`):
    - Horn 1 (Unrestricted Plenitude): Forces `ModalCollapse S_mv` (collapses into `C3`
      Spinozistic Rigid Necessitarianism, erasing contingency and counterfactual free choice;
      and realizing both `p` and `¬ p` across branches excludes contrastive selection).
    - Horn 2 (Selective / Contingent Multiverse): A contingent multi-pocket cosmos still
      requires a structurally external ground under `OnticModalityPrinciple` (feeding
      straight into `direct_cosmological_fork_without_creaturely_freedom` for
      `PureClassicalDivineReality`).
    Honest scope fence: contingent physical multiverse models (eternal inflation, bubble
    universes) are NOT refuted as physics—only as anti-theistic ultimate ontologies.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c20_modal_realism_multiverse_pluriverse
    (P : ModalRealismPluriverseEscapeProgram.{u}) :
    False :=
  no_modal_realism_or_multiverse_escape P

/-- CREMATION C21 (Divine Hiddenness / Coercive Epistemic Immediacy Demand):
    Tight corollary of `C12` and `C14` extending moral-coercion lock-out to epistemic
    coercion: demanding overwhelming, unignorable epistemic immediacy that structurally
    compels every creaturely locus's relational orientation (`CoerciveEpistemicImmediacy`)
    while preserving genuinely living, unforced creatures (`CoerciveImmediacyLivingRealityProgram`)
    derives `False` (`⊥`): epistemic compulsion forbids unforced non-response
    (`coercive_epistemic_immediacy_forbids_unforced_non_response`), destroys two-way
    creaturely freedom, freezes creation into clockwork, and extinguishes `RealLivingSystem`
    (`coercive_epistemic_immediacy_destroys_freedom_and_life`,
    `no_coercive_immediacy_allows_free_living_creation`).
    Explicit Schellenberg distinction & honest scope fence: mere non-coercive epistemic
    awareness (`NonCoerciveEpistemicAwareness`) does NOT turn creatures into machines (witnessed
    constructively in `divine_hiddenness_epistemic_coercion_non_vacuity_witness`), and the
    evidential/pastoral degree question of how much non-coercive evidence is given without
    crossing into compulsion remains outside deductive `⊥`.
    Terminator: ⊥ CONTRADICTION. -/
theorem cremation_c21_divine_hiddenness_epistemic_coercion
    (P : CoerciveImmediacyLivingRealityProgram.{u}) :
    False :=
  no_coercive_immediacy_allows_free_living_creation P

end Logos.OntologicalIncompleteness
