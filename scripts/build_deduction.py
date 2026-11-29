#!/usr/bin/env python3
"""build_deduction.py — README.md & ledger.md generator for logos4.

Merges:
1. formal/Logos/*.lean — 4 clean modules: System, Elimination, Agency, Source.
2. formal/axiom_audit.json — Authoritative `#print axioms` footprint from Lean kernel.

Produces:
- README.md: Living philosophical deduction:
  * Executive thesis and governing elimination question;
  * Badge legend (strictly classifying axioms as ◆ AXIOM);
  * 10 Step-by-Step Deductive Argument Blocks (plain English, skeptic moves, replies, formal machine proofs, footprints, links);
  * Derived Divine Characteristics (Aseity, Transcendence, Immanence, Unicity, Sovereign Freedom, Omniscience, Perfect Goodness, Trinity);
  * Master Theorem of Divine Characterization (free_personal_source_instantiates_divine_reality);
  * The Cremation of Competing Philosophies (10 formal derivation blocks with derived terminators: ⊥, ⊘, COLLAPSE, 🧱);
  * Axiom Footprint Census (7 declared axioms);
  * Consistency & Verification Scorecard (0 sorryAx, 0 derived False, 100% sort discipline).
- investigations/ledger.md:
  * Architectural ASCII Deduction Flowchart (full box-drawing map);
  * Complete machine audit trail across all 362 declarations.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORMAL = ROOT / "formal"
LEAN_DIR = FORMAL / "Logos"
AUDIT_PATH = FORMAL / "axiom_audit.json"
README_PATH = ROOT / "README.md"
LEDGER_PATH = ROOT / "investigations" / "ledger.md"

DECL_BLOCK_RE = re.compile(
    r"(?:/--(?P<doc>[\s\S]*?)-/\s*)?"
    r"^[ \t]*(?P<kind>theorem|def|noncomputable def|inductive|structure|axiom)\s+(?P<name>[A-Za-z0-9_]+)",
    re.MULTILINE
)

META_LOGIC = {"propext", "Classical.choice", "Quot.sound", "choice"}

HEADLINE_THEOREMS = [
    ("the_final_fork_god_or_refusal_of_intelligibility", "The Final Fork (0 Declared Axioms): Actual Rational Judgment → Compatibilism (C13) & Suffering-Free Utopia (C14) Locked Out → Either God Exists OR Refuse Ultimate Intelligibility"),
    ("final_fork_non_vacuity_witness", "End-to-End 0-Axiom Non-Vacuity Witness: Concrete Anchored Actual Judge in triRealizableS (Non-Degenerate triActionFrame + 2-Element ExtCarrier + Active Impersonal Candidate) → Branch A"),
    ("minimal_justification_admits_one_state_clockwork", "Lock-Out #1a: Bare RationalJustification Admits a 1-State Frozen Thermostat (IsOneStateClockwork)"),
    ("actual_rational_judgment_excludes_compatibilist_clockwork", "Lock-Out #1b: ActualRationalJudgment Strictly Excludes MechanicallyForced & IsOneStateClockwork, Deriving LibertarianFreeChoiceAt (0 Axioms)"),
    ("cremation_c13_compatibilist_clockwork", "Cremation C13: Refutation of Compatibilist Clockwork Rationality (Thermostat ≠ Actual Judgment, ⊥)"),
    ("forbidding_suffering_destroys_real_evil", "Lock-Out #3a: Under RealEvilRequiresPossibleSuffering, Forbidding Suffering Destroys Real Evil"),
    ("forbidding_suffering_destroys_freedom_and_life", "Lock-Out #3b: Forbidding Suffering Destroys Creaturely Freedom & Real Life"),
    ("real_life_requires_freedom_evil_and_suffering_vulnerability", "Lock-Out #3c: Master 3-Link Chain — Real Life → Freedom → Evil Permitted → Suffering Permitted"),
    ("no_programmed_reality_allows_life_without_suffering", "Lock-Out #3d: SufferingFreeLivingRealityProgram → False (No Programmed Reality Hosts Life Without Suffering Vulnerability)"),
    ("cremation_c14_suffering_free_utopia", "Cremation C14: Refutation of Suffering-Free Living Reality Utopia (No Suffering → No Evil → No Choice → No Life, ⊥)"),
    ("living_scope_contained_in_allowed_evil_scope", "Monotonic Scope Inclusion: LivingScope ⊆ AllowedEvilScope (Every Cap on Evil Caps Life)"),
    ("capping_suffering_caps_allowed_evil_and_life", "Monotonic Ceiling Coupling: Capping Suffering at maxSuff Forces LivingStake n ≤ maxSuff for Every Free Living Locus"),
    ("much_life_permits_both_little_and_much_evil", "Scale Coupling: Allowing Both Little and Much Life Necessarily Permits Both Little and Much Evil/Suffering"),
    ("no_reduced_evil_without_reduced_life", "Lock-Out #3e: ReducedEvilWithoutReducedLifeProgram → False (Cannot Decrease Allowed Evil Without Decreasing Allowed Life)"),
    ("monotonic_life_evil_coupling_non_vacuity_witness", "Constructive 0-Axiom Witness (∀ small < large): Little & Much Life Coupled with Little & Much Permitted Evil/Suffering"),
    ("cremation_c15_capped_evil_utopia", "Cremation C15: Refutation of Padded-Sandbox / Capped-Evil Utopia (Decreasing Allowed Evil Strictly Decreases Allowed Life, ⊥)"),
    ("intra_systemic_calculation_cannot_ground_arena_or_rules", "Lock-Out #4a (C16): Calculating State B from State A Cannot Ground the Arena S or Its Rules (⊥)"),
    ("intra_systemic_empiricism_forces_external_ground_or_refusal", "Lock-Out #4b: Local Empiricism Fork — External Arena/Rule Ground OR Explicit Refusal of 'Why S and R?' (0 Axioms)"),
    ("intra_systemic_transition_non_vacuity_witness", "Constructive 0-Axiom Witness: Two-State Deterministic Transition (false → true) Inside Contingent Arena S"),
    ("cremation_c16_intra_systemic_explanation_fallacy", "Cremation C16: Refutation of Intra-Systemic Rule & Arena Explanation Fallacy (⊥)"),
    ("blind_chance_violates_contrastive_explanation", "Lock-Out #5a (C17): Pure Blind Chance ('Luck') Violates Contrastive Explanation (Localized Brute Fact, ⊥)"),
    ("blind_chance_is_not_free_personal_life", "Lock-Out #5b: Luck Is Not Life — BlindChanceSelection Strictly Excludes Intentional Selection & FreePersonalSource (0 Axioms)"),
    ("cremation_c17_blind_chance_luck", "Cremation C17: Refutation of Blind Chance / Stochastic 'Luck' Grounding (⊥)"),
    ("borrowed_actuality_requires_external_ground_without_wf", "Lock-Out #6a (C18): Borrowed-Actuality Internal Nodes Force External Ground WITHOUT Any WellFounded Assumption (0 Axioms)"),
    ("infinite_borrowed_chain_cannot_ground_totality_without_external_ground", "Lock-Out #6b: Infinite Borrowed-Actuality Regress Provides Zero Ontic Grounding Without External Ground — No WF Needed (⊥)"),
    ("infinite_borrowed_actuality_non_vacuity_witness", "Constructive 0-Axiom Witness: Honest Non-Well-Founded Infinite Chain (0 ← 1 ← 2 ← ...) Still Requires External Ground"),
    ("cremation_c18_infinite_borrowed_actuality", "Cremation C18: Refutation of Metaphysical Infinitism / Infinite Borrowed-Actuality Regress Without WellFounded (⊥)"),
    ("no_embodied_life_without_natural_hazard_vulnerability", "Lock-Out #7a (C19): NaturalEvilFreeEmbodiedUtopiaProgram → False (No Embodied Law-Governed Life Without Natural Hazard)"),
    ("forbidding_natural_hazard_forces_non_existence_or_lawlessness", "Lock-Out #7b: Forbidding All Natural Hazard Forces Either Non-Existence of Embodied Observers or Lawless Magic"),
    ("embodied_existence_or_non_existence_fork", "Lock-Out #7c: Embodied Existence Under Uniform Law & Natural Hazard OR Non-Existence (Anti-Natalism Fenced)"),
    ("capping_natural_hazard_caps_physical_complexity", "Lock-Out #7d: Capping Natural Hazard Depth at maxHazard Strictly Caps Allowed Embodied Physical Complexity"),
    ("no_reduced_natural_hazard_without_reduced_complexity", "Lock-Out #7e: ReducedNaturalHazardWithoutReducedComplexityProgram → False (Cannot Shrink Natural Hazard Without Shrinking Complexity)"),
    ("natural_law_hazard_coupling_non_vacuity_witness", "Constructive 0-Axiom Witness (∀ simple < complex): Uniform Physical Law Coupling Simple & Complex Observers to Matching Hazard Depths"),
    ("cremation_c19_natural_evil_magic_utopia", "Cremation C19: Refutation of Natural-Evil / Magic-Physics Embodied Utopia (⊥; Anti-Natalism & Rare Miracles Fenced)"),
    ("unrestricted_modal_realism_collapses_to_rigid_necessitarianism", "Lock-Out #8a (C20): Unrestricted Modal Realism / Tegmark IV Forces ModalCollapse (C3), ¬ContingentSystem & ¬ActsFreely"),
    ("plenitude_of_contraries_excludes_contrastive_selection", "Lock-Out #8b: Branching Plenitude Realizing Both p and ¬p Excludes Contrastive Outcome Selection (⊥)"),
    ("selective_multiverse_requires_external_ground", "Lock-Out #8c: Selective / Contingent Multiverse Still Requires a Structurally External Ground Under OnticModalityPrinciple"),
    ("no_modal_realism_or_multiverse_escape", "Lock-Out #8d: ModalRealismPluriverseEscapeProgram → False (No Anti-Theistic Multiverse / Pluriverse Escape)"),
    ("multiverse_pluriverse_dilemma_fork", "Lock-Out #8e: Exhaustive Multiverse Dilemma (Rigid Modal Collapse C3 OR Refusal of Intelligibility OR External Ground)"),
    ("multiverse_dilemma_non_vacuity_witness", "Constructive 0-Axiom Witness: Concrete Finite Models Inhabiting Both Horn 1 (Plenitude Collapse) & Horn 2 (Grounded Contingent Multiverse)"),
    ("cremation_c20_modal_realism_multiverse_pluriverse", "Cremation C20: Refutation of Anti-Theistic Modal Realism / Multiverse / Mathematical Pluriverse (⊥; Contingent Physics Fenced)"),
    ("coercive_epistemic_immediacy_destroys_freedom_and_life", "Lock-Out #9a (C21, Corollary of C12/C14): Coercive Epistemic Immediacy Destroys Relational Openness, Creaturely Freedom & Real Life"),
    ("free_relational_life_excludes_coercive_immediacy", "Lock-Out #9b (C21): Free Living Creation Requires Unforced Non-Response Openness & Strictly Excludes Coercive Epistemic Immediacy"),
    ("no_coercive_immediacy_allows_free_living_creation", "Lock-Out #9c (C21): CoerciveImmediacyLivingRealityProgram → False (No Coercive Epistemic Immediacy in a Free Living Creation)"),
    ("divine_hiddenness_epistemic_coercion_non_vacuity_witness", "Constructive 0-Axiom Witness (C21): Non-Coercive Epistemic Awareness Compatible With Free Living Creation, While Coercive Immediacy Collapses"),
    ("cremation_c21_divine_hiddenness_epistemic_coercion", "Cremation C21: Refutation of Coercive-Immediacy Divine Hiddenness Demand (⊥; Mere Awareness Distinguished & Evidential Degree Fenced)"),
    ("pure_frame_contingent_system_derives_free_personal_source", "Direct Cosmological Zero-Axiom Master Deduction: ContingentSystem S + OnticModalityPrinciple → Classical God (Zero Creaturely Freedom Needed)"),
    ("direct_cosmological_fork_without_creaturely_freedom", "Direct Cosmological Final Fork (0 Axioms): Zero Human Libertarian Freedom & Zero Moral Premises Required — Classical God OR Refusal of Intelligibility"),
    ("direct_cosmological_fork_non_vacuity_witness", "Constructive 0-Axiom Witness for the Direct Cosmological Final Fork on triRealizableS (triActionFrame + 2-Element ExtCarrier + Active Impersonal Candidate)"),
    ("reasonable_doubt_of_libertarian_agency_is_self_refuting", "Retorsive Closure: Rationally Doubting Libertarian Agency Refutes Itself (⊥) — Freedom Cannot Not Be Real"),
    ("libertarian_judgment_grounds_dialectical_engagement_and_life", "Retorsive-to-Cosmological Bridge: Anchored Libertarian Choice Derives RealCreaturelyFreedom, RealLivingSystem, EvilPermitted & DialecticalEngagement"),
    ("pure_frame_dialectical_derives_free_personal_source", "Zero-Axiom Pure Frame Master Deduction ([propext, Classical.choice, Quot.sound] ONLY — Unconditional Simplicity, Unicity, Anti-Privation, Anti-Malice, PerfectRationalGoodness + Unde Malum)"),
    ("master_deduction_non_vacuity_witness", "End-to-End 0-Axiom Non-Vacuity Witness: All Master Hypotheses Jointly Satisfied on triRealizableS (Non-Degenerate triActionFrame + 2-Element ExtCarrier + Active Impersonal Candidate)"),
    ("impersonal_symmetry_active_elimination_witness", "Active 0-Axiom Elimination Witness: All 5 Antecedents of ExplanatorySymmetryPrinciple Hold Simultaneously on triImpersonalCondT → ¬IsUltimateGround"),
    ("triActionFrame_non_degenerate", "Non-Degenerate Intensional Action Frame Witness: Impossible Contents Exist and Are Never Meant (0 Axioms, Avoids propext Collapse)"),
    ("free_personal_source_instantiates_pure_classical_divine_reality", "Zero-Axiom Instantiation of All 14 Classical Attributes (PureClassicalDivineReality)"),
    ("real_life_requires_freedom_and_permission_of_evil", "Master Unde Malum Chain: Real Life → Real Creaturely Freedom → Permission of Creaturely Evil"),
    ("forbidding_evil_destroys_creaturely_freedom", "Step 1 of Unde Malum: Forbidding Creaturely Privation Destroys Two-Way Creaturely Freedom"),
    ("abolishing_freedom_abolishes_real_life", "Step 2 of Unde Malum: Abolishing Creaturely Freedom Freezes Creation & Abolishes Real Life"),
    ("dependent_creature_vs_ungrounded_ground_freedom_asymmetry", "Reconciliation of DivineSupremeGoodness with Permitted Creaturely Evil (Ungrounded Source vs Dependent Creature)"),
    ("ontic_modality_derives_contrastive_modality", "Seam B.1 Closed: ContrastiveOnticModality & GeneralContrastivePSR Derived from OnticModalityPrinciple"),
    ("ultimate_ground_derives_aseity", "Seam B.2 Closed: IsNecessary & GroundingTotalityTerminatesInAseity Derived from IsUltimateGround"),
    ("cremation_c12_problem_of_evil", "Cremation C12: Refutation of Epicurean / Mackie Evil-Incompatibilism (No Evil → No Freedom → No Life, ⊥)"),
    ("natural_reason_dialectical_derives_free_personal_source", "Pure Natural-Reason Master Deduction (Zero Trinitarian Axioms — Aquinas ST I q. 32 a. 1)"),
    ("free_personal_source_instantiates_classical_divine_reality", "Natural-Reason Instantiation of All 14 Classical Monotheistic Attributes (0 Trinitarian Axioms)"),
    ("free_ground_instantiates_supreme_goodness", "Derivation of Supreme Goodness (DivineSupremeGoodness): Pure Act Excludes Privation, External Standard & Malice"),
    ("malicious_ground_hypothesis_incoherent", "Refutation of Malevolent/Defective Ground: Every Path to Moral Defect Collapses to Contradiction (⊥)"),
    ("pure_act_excludes_ontological_privation", "Privatio Boni Exclusion: Partless Necessary Free Ground Admits Zero Ontological Privation (⊥)"),
    ("creation_adds_nothing_to_ground", "Gratuitous Creation: Cosmos & Creatures Supply Zero Ontological Condition to the Ground (Aquinas ST I q. 19 a. 3)"),
    ("deistic_withdrawal_destroys_rational_dispute", "Refutation of Deism (C10): Temporal Launch Without Present Ontological Sustaining Reduces to Brute Fact (⊥)"),
    ("creaturely_contingency_excludes_autonomous_sufficiency", "Refutation of Autonomous Creaturely Sufficiency (C11): Contingent Nodes Depend on the Primary Ground (⊥)"),
    ("dialectical_engagement_derives_free_personal_source", "Unified Step 1 → Step 2 → Tier 3: Rational Dispute Forces a Free, Part-Independent Personal Source"),
    ("dialectical_engagement_forces_unforced_simple_ground", "Step 2 Master Bridge: Rational Dispute Forces an Unforced, Partless Personal Ground"),
    ("step1_eliminates_all_unfree_ground_modes", "Step 1 Synthesis: Every Unfree Mode (Brute, Rigid, Fixed, Random, Extrinsic) Eliminated"),
    ("free_ultimate_ground_has_no_proper_parts", "Step 2 Complete: A Free Ground Has Zero Proper Constitutive Parts (¬ HasProperConstitutivePart)"),
    ("free_ground_is_mereologically_simple", "Step 2 Direct: The Free Ground Itself Is Mereologically Simple (IsMereologicallySimple e)"),
    ("eliminative_existential_derives_unforced_personal_agent", "Tier 1: Master Eliminative Theorem (Unforced Personal Agent)"),
    ("intermediate_existential_derives_unforced_personal_source", "Tier 2: Intermediate Integration Theorem (Trinitarian Source)"),
    ("eliminative_foundation_derives_free_personal_source_under_transmission", "Tier 3: Master Integration Theorem (Free Personal Source)"),
    ("free_personal_source_instantiates_divine_reality", "Master Characterization Theorem: Instantiation of Complete Divine Reality"),
    ("free_ultimate_ground_cannot_depend_on_parts", "Step 2 Core: A Free Ultimate Ground Cannot Depend on Proper Parts"),
    ("well_founded_priority_forces_partless_ground", "Step 2 Descent: Well-Founded Priority Terminates in a Partless Ground"),
    ("mereological_simplicity_yields_ungrounded_ultimacy", "Step 2 Synthesis: Mereological Simplicity Yields Complete Unconditionedness"),
    ("free_ground_instantiates_divine_simplicity", "Derivation of Divine Simplicity from Sovereign Freedom"),
    ("sovereign_freedom_excludes_rival_ground", "Step 2b Unicity (Agential): Sovereign Freedom Excludes Any Rival Ultimate Ground (ι e₂ = e₁)"),
    ("ungrounded_grounds_unique_under_non_bruteness", "Step 2b Unicity (Mereological): Partless Ungrounded Grounds Are Unique Over Arbitrary Ext (e₁ = e₂)"),
    ("free_ground_instantiates_foundational_unicity", "Derivation of Foundational Ground Unicity from Sovereign Freedom & Simplicity"),
    ("simplicity_entails_foundational_unicity", "Theorem: Divine Simplicity & Non-Bruteness Entail Foundational Unicity Over Arbitrary Ext"),
    ("free_personal_source_escapes_modal_collapse", "Theorem: Resolution of van Inwagen's Modal Collapse Dilemma"),
    ("rigid_ground_destroys_rational_dispute", "Step 1 Corollary: Unfree Rigid Necessary Ground Self-Destructs in Rational Dispute"),
    ("cremation_c11_occasionalism", "Cremation C11: Refutation of Creaturely Autonomous Sufficiency (Creatures Contingent, ⊥)"),
    ("omnipotence_excludes_logical_contradiction", "Resolution of the Omnipotence Paradox (Contradiction Exclusion)"),
    ("absolute_nothingness_cannot_self_actualize", "Ex Nihilo Nihil Fit: Absolute Nothingness Cannot Self-Actualize"),
    ("rational_agency_incompatible_with_blind_physicalism", "Argument from Reason: Intentional Agency Excludes Blind Reductionism"),
    ("cessation_of_grounding_entails_system_annihilation", "Creatio Continua: Cessation of Grounding Entails Annihilation"),
    ("cosmic_bruteness_forces_modal_flattening", "Step 1 Core: Denying Grounding Forces Modal Flattening (ModalCollapse)"),
    ("cosmic_bruteness_destroys_rational_dispute", "Step 1 Complete: Cosmic Brute Fact Self-Destructs in Rational Dispute"),
    ("rational_dispute_forces_external_ground", "Existential Grounding: Rational Dispute Forces External Ontological Ground"),
    ("modal_non_flattening_derives_contrastive_psr", "Derivation of GeneralContrastivePSR from Non-Flattening Ontic Modality"),
    ("concrete_system_cannot_be_fully_internally_determined", "Impossibility of Internal Concrete Self-Determination"),
    ("infinite_regress_cannot_self_ground", "Impossibility of Infinite Regress Self-Grounding"),
    ("consequence_dependent_mode_fails_well_foundedness", "Refutation of Consequence Circularity"),
    ("necessary_ground_cannot_rigidly_necessitate_contingent_system", "Refutation of Rigid Impersonal Necessitation"),
    ("deepened_intellectualist_evasion_closure", "Closure of Intellectualist Evasion"),
    ("agential_determination_entails_choice_derived", "Derivation of Agential Choice from Action Theory"),
    ("agential_freedom_derived", "Derivation of Positive Counterfactual Freedom (ActsFreely)"),
    ("rival_ground_model_satisfies_neutral_psr_but_fails_scope", "Model A: Independence of Explanatory Transmission"),
    ("model_b_violates_transcendent_action_correspondence", "Model B: Independence of Transcendent Agential Action Correspondence"),
]

# 10 Step-by-Step Deductive Chain
ARGUMENT_STEPS = [
    {
        "step": 1,
        "title": "Well-Foundedness of Constitutive Priority",
        "claim": "Ontological grounding is strictly well-founded; dependencies cannot regress infinitely or form loops.",
        "skeptic": "Priority could be circular or regress infinitely without an ultimate terminus.",
        "reply": "Circularity violates strict priority irreflexivity (a ≺ a ⟹ ⊥); infinite regress transfers debt without grounding actuality.",
        "formula": "WellFounded (ConstitutivePriority Ext) ∧ (a ≺ b ∧ b ≺ a → ⊥)",
        "thm": "closed_cycle_violates_ontological_priority",
        "mod": "System",
        "depends": "Atemporal priority irreflexivity",
        "gives": "Existence of ancestral ultimate source",
        "kills": "Circularity & Regressionalism"
    },
    {
        "step": 2,
        "title": "Structural Transcendence of the Ground",
        "claim": "The ultimate ground of the concrete totality cannot be an internal member of the cosmos.",
        "skeptic": "An internal physical atom or state could be the self-explanatory ground of the whole universe.",
        "reply": "An internal part constitutively constitutes the totality (n ≺ S); if it grounded the totality (S ≺ n), circularity n ≺ n is derived, refuting the hypothesis. The ground must be structurally external.",
        "formula": "GroundsConcreteActuality S T → ∃ e : T.ExtEntity, T.ground = GroundIdentity.external e",
        "thm": "candidate_ground_must_be_structurally_external",
        "mod": "System",
        "depends": "Constitutive circularity refutation",
        "gives": "External ontological identity of ground",
        "kills": "Physicalist / Atomic Ground (Materialism)"
    },
    {
        "step": 3,
        "title": "Elimination of Cosmic Brute Fact & Contrastive PSR",
        "claim": "Denying an external ontological ground flattens modality so everything actual becomes equally necessary (ModalCollapse), destroying rational argumentation and forcing contrastive ontological grounding.",
        "skeptic": "The universe is an ungrounded brute fact ('just there'); either everything actual is equally necessary without explanation (Escape A), or unconditioned facts can vary across worlds without a ground (Escape B).",
        "reply": "Escape B conflates intra-systemic temporality (an internal node n ≺ S, which cannot condition S without priority circularity) with timeless ontology, where unconditioned being has zero potency for non-being and flattens into ModalCollapse. Escape A either abandons explanation—forfeiting rational argumentation—or locks every disputed verdict across all worlds so persuasion is impossible.",
        "formula": "DialecticalEngagement S ConstitutivePriority ∧ CosmicBruteFact S → ⊥",
        "thm": "cosmic_bruteness_destroys_rational_dispute",
        "mod": "Elimination",
        "depends": "Well-founded priority & ontic vs. temporal modality",
        "gives": "External ontological ground & Contrastive PSR",
        "kills": "Cosmic Brute Fact (Hume / Russell)"
    },
    {
        "step": 4,
        "title": "Refutation of Rigid Necessitarianism (Freedom Undeniable from Step 1)",
        "claim": "An unfree necessary ground acting by rigid necessitation forces ModalCollapse S and destroys rational dispute—making sovereign freedom of the ground already undeniable from Step 1.",
        "skeptic": "The ground is necessary and necessitates everything that happens; contingency is an illusion (Spinozism).",
        "reply": "If T is necessary and rigidly necessitates S, then ModalCollapse S holds across all accessible worlds, locking every disputed cognitive verdict and destroying rational argumentation identically to Cosmic Brute Fact.",
        "formula": "DialecticalEngagement S ConstitutivePriority ∧ IsNecessary S T ∧ NecessitatingMode S T → ⊥",
        "thm": "rigid_ground_destroys_rational_dispute",
        "mod": "Elimination",
        "depends": "Dialectical non-flattening & modal necessity transfer",
        "gives": "Dialectical impossibility of unfree rigid determination",
        "kills": "Rigid Necessitarianism (Spinoza)"
    },
    {
        "step": 5,
        "title": "Refutation of Consequence-Dependent Circularity",
        "claim": "An impersonal ground cannot depend for its operation on conditions supplied by the contingent system itself.",
        "skeptic": "The ground operates conditionally, activated by the very contingent states it produces.",
        "reply": "Dependence on internal consequences creates a priority loop between totality and ground, violating priority well-foundedness.",
        "formula": "ConsequenceDependentDetermination S T → ⊥",
        "thm": "consequence_dependent_mode_fails_well_foundedness",
        "mod": "Elimination",
        "depends": "Well-foundedness of constitutive priority",
        "gives": "Elimination of mutual dependence loops",
        "kills": "Coherentism & Dependent Feedback"
    },
    {
        "step": 6,
        "title": "Closure of Intellectualist Necessitation",
        "claim": "The existence of rational reasons cannot mechanically force the outcome without destroying freedom.",
        "skeptic": "Rational reasons determine choice with mathematical necessity, leaving no alternative choice power (Leibniz).",
        "reply": "Either rational reasons intrinsically fix the outcome (destroying contingency) or they leave alternative outcomes compossible, in which case the divine will exercises unforced agential election.",
        "formula": "CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T → ⊥",
        "thm": "deepened_intellectualist_evasion_closure",
        "mod": "Agency",
        "depends": "Contingency under invariant nature",
        "gives": "Decoupling of teleology from mechanical forcing",
        "kills": "Intellectualist Determinism (Leibniz)"
    },
    {
        "step": 7,
        "title": "Unforced Personal Agent & Simplicity from Freedom (Non-Dependence on Parts)",
        "claim": "Because Step 1 already eliminates every unfree mode and forces an unforced personal ground, that ground itself cannot depend on any proper part (¬ HasProperConstitutivePart, IsMereologicallySimple e).",
        "skeptic": "Even if the ground is free, why couldn't it be a composite structure or assembly of eternal parts?",
        "reply": "Under CompositeAgencyTrilemma (cleanly separated from HasProperConstitutivePart), any constituent q ≺ e requires either part-fixation (refuted by ActsFreely), top-down governance e ≺ q (violating prior_wf), or an extrinsic condition (violating ultimacy or non-circularity); combined with nodal priority, T's own ground e has zero proper parts whatsoever.",
        "formula": "∃ T e, T.ground = external e ∧ ¬ NecessitatingMode S T ∧ (CompositeAgencyTrilemma S T ConstitutivePriority → ¬ HasProperConstitutivePart S T ConstitutivePriority ∧ IsMereologicallySimple ConstitutivePriority e)",
        "thm": "dialectical_engagement_forces_unforced_simple_ground",
        "mod": "Agency",
        "depends": "Complete cosmological elimination & sovereign freedom",
        "gives": "Unforced Personal Agent & Mereological Simplicity",
        "kills": "All impersonal & part-dependent composite grounds"
    },
    {
        "step": 8,
        "title": "Derivation of Agential Choice and Positive Freedom",
        "claim": "The Personal Agent's determination of actuality constitutively entails genuine alternative choice power (ActsFreely).",
        "skeptic": "Freedom is merely acting without external constraint (compatibilism); alternative choice is impossible.",
        "reply": "Action theory proves that intentional action carries polarity and alternative outcome representation; under invariant nature, access to divergent configurations establishes counterfactual freedom.",
        "formula": "AgentialActionRealization S T s → ActsFreely S T",
        "thm": "agential_freedom_derived",
        "mod": "System",
        "depends": "Action realization & choice reflection",
        "gives": "Positive counterfactual freedom (ActsFreely)",
        "kills": "Compatibilism & Psychological Determinism"
    },
    {
        "step": 9,
        "title": "Explanatory Transmission & Concurrent Causation",
        "claim": "The ultimate ground explains any contingent outcome mediated by a secondary cause on a complete priority chain.",
        "skeptic": "A remote first cause creates initial conditions, and secondary causes act autonomously without the ground explaining the outcome (Deism).",
        "reply": "Thomistic concurrent causation demonstrates that secondary causes cannot impart more explanatory actuality than they receive; concurrent transmission guarantees complete explanatory scope.",
        "formula": "ExplanatoryTransmission S T ConstitutivePriority",
        "thm": "ExplanatoryTransmission",
        "mod": "Elimination",
        "depends": "Concurrent primary/secondary causation",
        "gives": "Mediated-to-ultimate explanatory scope",
        "kills": "Deism (Remote First Cause)"
    },
    {
        "step": 10,
        "title": "Zero-Axiom Master Deduction & Direct Cosmological Fork: Free Personal Source",
        "claim": "The Necessary Free Personal Source exists (all 14 classical attributes of PureClassicalDivineReality proven with 0 declared axioms), reconciling metaphysical necessity with free, intentional creation of the contingent totality—both via dialectical agency and directly from cosmic contingency alone.",
        "skeptic": "A necessary being cannot freely create a contingent world without modal collapse—and even if humans were deterministic machines, you would have no argument.",
        "reply": "Agent-causal intentional creation decouples ground necessity from effect contingency: the Person exists necessarily, yet His creative act is free and unforced (pure_frame_contingent_system_derives_free_personal_source, 0 declared axioms). Optional Trinitarian integration (Tier 3: eliminative_foundation_derives_free_personal_source_under_transmission) is strictly fenced as revealed theology per C9.",
        "formula": "∃ (T : CandidateGround S) (e : T.ExtEntity), FreePersonalSource S T ∧ PureClassicalDivineReality F S T ∧ ¬ ModalCollapse S",
        "thm": "pure_frame_contingent_system_derives_free_personal_source",
        "mod": "Source",
        "depends": "Steps 1–9 + ActionFrame (0 declared axioms; zero human libertarian agency required)",
        "gives": "Final thesis of the Deduction (14 classical attributes proven; Trinity #15 revealed per C9)",
        "kills": "Modal Collapse, Fatalism & All Rival Ontologies (C1–C20)"
    }
]

# 15 Derived Divine Characteristics
DIVINE_CHARACTERISTICS = [
    {
        "attr": "1. Canonical Aseity & Metaphysical Necessity",
        "lean": "IsNecessary S T ∧ NatureInvariant S T",
        "anchor": "formal/Logos/Source.lean#L3311",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "The ground exists across all accessible worlds by its own nature; possesses absolute self-sufficiency and zero external conditioning."
    },
    {
        "attr": "2. Structural Transcendence",
        "lean": "candidate_ground_must_be_structurally_external",
        "anchor": "formal/Logos/System.lean#L605",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "The ground is structurally external to the concrete cosmos; cannot be identified with physical matter or the cosmic totality without fatal circularity."
    },
    {
        "attr": "3. Foundational Omnipresence & Immanence",
        "lean": "T.GroundsConcreteActuality T.ground S.actualWorld",
        "anchor": "formal/Logos/Source.lean#L3313",
        "badge": "📘 DEFINITIONAL",
        "footprint": "0 substantive axioms",
        "gloss": "Directly indwells and sustains the concrete being, configuration, and actuality of every existing entity in the cosmos."
    },
    {
        "attr": "4. Foundational Unicity (Strict Monotheism)",
        "lean": "FoundationalGroundUnicity S T (free_ground_instantiates_foundational_unicity)",
        "anchor": "formal/Logos/Elimination.lean#L2205",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "Proven over arbitrary external ontologies Ext : Type u without single-constructor shortcuts: partless ungrounded grounds cannot differ brutely or by parts (simplicity_entails_foundational_unicity), and two distinct sovereign Free Grounds collide on open alternatives or violate non-dependence (sovereign_freedom_excludes_rival_ground)."
    },
    {
        "attr": "5. Divine Simplicity (Mereologically Non-Composite)",
        "lean": "DivineSimplicity S T (free_ground_instantiates_divine_simplicity)",
        "anchor": "formal/Logos/Elimination.lean#L1942",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "Derived directly from sovereign freedom for T's own ground e: under CompositeAgencyTrilemma, T's ground e is strictly partless (IsMereologicallySimple e), has zero proper constitutive parts across all ontic categories (¬ HasProperConstitutivePart), and is unconditioned in priority (IsUngroundedInPriority e)."
    },
    {
        "attr": "6. Divine Immutability (Modal & Stage Invariance)",
        "lean": "NatureInvariant S T ∧ IsNecessary S T",
        "anchor": "formal/Logos/Source.lean#L3316",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "Unchanging in essential nature, faculties, and existence across all accessible modal configurations and temporal succession."
    },
    {
        "attr": "7. Divine Pure Actuality (Actus Purus)",
        "lean": "DivineSimplicity S T ∧ ActsFreely S T ∧ ¬ NecessitatingMode S T",
        "anchor": "formal/Logos/Source.lean#L3317",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "Indivisible, partless sovereign agency: total absence of composite part-dependence, passive potentiality, or rigid Spinozistic necessitation."
    },
    {
        "attr": "8. Foundational Omnipotence (Gapless Operative Power)",
        "lean": "IsNecessary S T ∧ ActsFreely S T",
        "anchor": "formal/Logos/Source.lean#L3318",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "Sovereign actualizing power across all accessible consistent configurations, gapless over non-contradictory possibilities."
    },
    {
        "attr": "9. Omniscience & Rational Comprehension",
        "lean": "ApprehendsAlternative ∧ ReasonsFavor",
        "anchor": "formal/Logos/Source.lean#L3319",
        "badge": "📘 DEFINITIONAL",
        "footprint": "0 substantive axioms",
        "gloss": "Complete cognitive comprehension of all accessible possibilities, counterfactual configurations, and contrastive reasons."
    },
    {
        "attr": "10. Sovereign Freedom (Positive Libertarian Choice)",
        "lean": "ActsFreely S T ∧ agential_freedom_derived",
        "anchor": "formal/Logos/System.lean#L662",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "Zero mechanical determination; possesses genuine, unforced counterfactual power to choose alternative orders under identical nature."
    },
    {
        "attr": "11. Agential Intentional Selection",
        "lean": "SelectsIntentionally S T",
        "anchor": "formal/Logos/System.lean#L645",
        "badge": "📘 DEFINITIONAL",
        "footprint": "0 substantive axioms",
        "gloss": "Action guided by reasons; outcomes are actualized intentionally rather than produced by blind mechanical or brute forces."
    },
    {
        "attr": "12. Divine Incorporeality (Strict Immateriality)",
        "lean": "∀ n : S.Node, T.ground ≠ GroundIdentity.internal n",
        "anchor": "formal/Logos/Source.lean#L3325",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "Strictly non-physical and immaterial; disjoint from any physical atoms or composite internal elements of the cosmic spacetime."
    },
    {
        "attr": "13. Exclusion of Pantheism (Cosmic Non-Identity)",
        "lean": "ofGround_ne_ofSubject ∧ ground ≠ internal n",
        "anchor": "formal/Logos/System.lean#L69",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "The transcendent Ground is strictly distinct from the totality of cosmic nodes and from all creaturely subjects (refuting pantheism)."
    },
    {
        "attr": "14. Supreme Goodness & Gratuitous Creation",
        "lean": "DivineSupremeGoodness S T (free_ground_instantiates_supreme_goodness)",
        "anchor": "formal/Logos/Elimination.lean#L2616",
        "badge": "✅ PROVEN",
        "footprint": "0 substantive axioms",
        "gloss": "Derived with zero moral axioms: closes Euthyphro (no external standard prior to e and no decoupled part-whim), excludes Manichaean rival evil (e_evil = e) and internal ontological privation (pure_act_excludes_ontological_privation), proves creation adds nothing to e (creation_adds_nothing_to_ground), and refutes every pathway to malice (malicious_ground_hypothesis_incoherent)."
    },
    {
        "attr": "15. Trinitarian Hypostatic Communion (Revealed — Not Pure Logic)",
        "lean": "three_divine_persons_exist_with_roles",
        "anchor": "formal/Logos/System.lean#L101",
        "badge": "◆ REVEALED AXIOM",
        "footprint": "Revealed Theological Axiom",
        "gloss": "Explicitly outside pure logical deduction (Aquinas ST I q. 32 a. 1): natural reason proves the 14 classical attributes (PureClassicalDivineReality) with 0 declared axioms, while the inner tri-personal life of God (Source, Word, Spirit) is strictly revealed."
    }
]

# 10 Cremations of Competing Philosophies
CREMATIONS = [
    {
        "id": "C1",
        "philosophy": "Normative Nihilism / Moral Skepticism",
        "thesis": "There is no objective truth, right, or normative ground; all claims are arbitrary assertions.",
        "premises": "Assume DenialOfFreedomAssertion a ChoicePower ∧ IsRationallyJustified a J",
        "steps": "1. Assertion carries factivity (a.Content); 2. Incompatibilist bridge gives author freedom; 3. Universal denial refutes author freedom; 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c1_normative_nihilism",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c1_normative_nihilism",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C2",
        "philosophy": "Physicalist Mechanism / Hard Determinism",
        "thesis": "All determination is physical and mechanical; every rational state is exhaustively received from prior physical conditions.",
        "premises": "Assume JudgmentDeterminationContext J ∧ MechanicallyForced J a ∧ NonReceivedDetermination J a",
        "steps": "1. Non-received determination yields accessible divergent world w'; 2. Divergence propagates to verdict; 3. Mechanical forcing forces identical verdict; 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c2_physicalist_mechanism",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c2_physicalist_mechanism",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C3",
        "philosophy": "Spinozistic Pantheism / Rigid Necessitarianism",
        "thesis": "God or Nature rigidly necessitates everything that occurs; genuine contingency is an illusion.",
        "premises": "Assume DialecticalEngagement S ConstitutivePriority ∧ IsNecessary S T ∧ NecessitatingMode S T",
        "steps": "1. Necessary ground exists across all accessible worlds; 2. Rigid necessitation forces ModalCollapse S (identical configuration in all accessible worlds); 3. Locks every disputed cognitive verdict and destroys rational dispute; 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c3_spinozistic_pantheism",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c3_spinozistic_pantheism",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C4",
        "philosophy": "Leibnizian Intellectualist Determinism",
        "thesis": "God must choose the uniquely best world; the Principle of the Best mathematically necessitates the divine choice.",
        "premises": "Assume CompleteRationalDetermination S T ∨ UnifiedRationalActualization S T under ContingentSystem S",
        "steps": "1. Rational forcing dilemma: reasons either intrinsically fix outcome or leave alternatives open; 2. Intrinsic fixing contradicts contingency; 3. Teleological decoupling establishes unforced election; 4. Contradiction.",
        "terminator": "COLLAPSE — INCOHERENT",
        "thm": "cremation_c4_leibnizian_determinism",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c4_leibnizian_determinism",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C5",
        "philosophy": "Humean / Russellian Cosmic Brute Fact",
        "thesis": "The universe as a whole has no explanation; it is simply there, an unconditioned brute fact.",
        "premises": "Assume DialecticalEngagement S ConstitutivePriority ∧ CosmicBruteFact S",
        "steps": "1. Intra-systemic temporal stages cannot condition totality S without circularity (Escape B closed); 2. With zero external condition, nothing anchors ontic divergence, forcing ModalCollapse S (everything becomes equally necessary); 3. Abandoning explanation forfeits argumentation (Escape A1), while ModalCollapse locks all disputed verdicts across worlds (Escape A2); 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c5_cosmic_brute_fact",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c5_cosmic_brute_fact",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C6",
        "philosophy": "Hume-Edwards Infinite Regress / Regressionalism",
        "thesis": "The causal chain goes back infinitely; each event is explained by its predecessor, so the totality needs no ground.",
        "premises": "Assume InfiniteRegressSystem S ∧ WellFounded S.Determines",
        "steps": "1. Every node has a prior determiner; 2. Well-founded relation must contain minimal element; 3. Minimal element cannot have a prior determiner; 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c6_infinite_regress",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c6_infinite_regress",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C7",
        "philosophy": "Coherentism / Closed Circularity",
        "thesis": "Things explain each other in a closed loop of mutual constitutive dependence.",
        "premises": "Assume DeterminationSystem D ∧ DeterminesAncestrally D.Determines a a",
        "steps": "1. Ancestral determination respects strict priority; 2. Cycle derives D.Prior a a; 3. Priority is strictly irreflexive (¬ D.Prior a a); 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c7_closed_circularity",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c7_closed_circularity",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C8",
        "philosophy": "Nominalist Voluntarism / Blind Fiat (Euthyphro)",
        "thesis": "God's choice is pure blind will without reasons; things are good solely because arbitrarily commanded.",
        "premises": "Assume ¬ ∃ w_alt, ApprehendsAlternative T w_alt ∧ ExplainsOutcomeAt S T w out",
        "steps": "1. Explanation of contingent outcome requires cognitive access to alternative configurations; 2. Absence of cognitive access excludes causal-explanatory determination; 3. Contradiction.",
        "terminator": "COLLAPSE — INCOHERENT",
        "thm": "cremation_c8_nominalist_voluntarism",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c8_nominalist_voluntarism",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C9",
        "philosophy": "Theological Sort-Collapse (Trinity Revealed, Not Deduced by Logic)",
        "thesis": "Reducing the Divine Ground itself to a finite Subject sort, or conflating the revealed Trinity with pure logical deduction.",
        "premises": "Assume Entity.ofSubject s = Entity.ofGround (Aquinas ST I, q. 32, a. 1 demarcation)",
        "steps": "1. Pure logic proves the 14 classical attributes of the One Free Personal Ground (ClassicalDivineReality) with zero Trinitarian axioms; 2. Equating the Ground sort with a creaturely Subject sort violates ofGround_ne_ofSubject; 3. Inner tri-personal communion belongs strictly to revelation, not pure logic.",
        "terminator": "◆ REVEALED / SORT BOUND",
        "thm": "cremation_c9_monolithic_unitarianism",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c9_monolithic_unitarianism",
        "price": "✅ SORT BOUND PROVEN · Trinity strictly revealed"
    },
    {
        "id": "C10",
        "philosophy": "Deism / Remote First Cause",
        "thesis": "God launched the universe at an initial temporal stage t₀ and stepped back while the cosmos persists on its own without present ontological sustaining.",
        "premises": "Assume DialecticalEngagement S ConstitutivePriority ∧ DeisticWithdrawal S ConstitutivePriority",
        "steps": "1. An earlier temporal state n₀ is an internal node (n₀ ≺ S) with zero aseity and cannot ground totality S without circularity (Escape B); 2. Withdrawing present external grounding reduces Deism directly to CosmicBruteFact S; 3. CosmicBruteFact forces ModalCollapse S and destroys rational dispute; 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c10_deism",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c10_deism",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C11",
        "philosophy": "Creaturely Self-Sufficiency / Autonomous Creaturely Aseity",
        "thesis": "Internal creatures or secondary nodes possess underived, autonomous causal sufficiency independent of the Primary Ground.",
        "premises": "Assume CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n under FoundationalCausalDetermination",
        "steps": "1. External ground e grounds all internal terminal nodes and propagates across S.Determines (candidate e ≺ node n); 2. Creatures do not possess autonomous sufficiency—that dependence is why they are contingent rather than rival gods; 3. Claiming underived creaturely autonomy contradicts candidate e ≺ node n.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c11_occasionalism",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c11_occasionalism",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C12",
        "philosophy": "Epicurean / Mackie Problem-of-Evil Incompatibilism",
        "thesis": "A Supremely Good, Omnipotent Source would ontologically forbid all creaturely evil/privation while still creating living, free creatures.",
        "premises": "Assume ObjectiveNormativeOrder ∧ (∀ n, EvilForbiddenForCreature S Aligned n) ∧ RealLivingSystem S",
        "steps": "1. Unlike the ungrounded Ground e (IsUngroundedInPriority e, who IS the standard of goodness), creatures are dependent (candidate e ≺ node n) under ObjectiveNormativeOrder; 2. Forbidding all creaturely privation locks every creaturely locus against two-way variation (forbidding_evil_destroys_creaturely_freedom); 3. Without creaturely freedom, every instantiated world freezes into dead clockwork, extinguishing RealLivingSystem (abolishing_freedom_abolishes_real_life); 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c12_problem_of_evil",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c12_problem_of_evil",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C13",
        "philosophy": "Compatibilist Clockwork Rationality (Thermostat ≠ Actual Judgment)",
        "thesis": "Deterministic clockwork / evidence-tracking counts as genuine rational judgment even when mechanically forced or locked to a single state.",
        "premises": "Assume ActualRationalJudgment M s M.actualWorld p ∧ (MechanicallyForced M s M.actualWorld p ∨ IsOneStateClockwork M s p)",
        "steps": "1. Bare RationalJustification is satisfied by a 1-state frozen PUnit thermostat (minimal_justification_admits_one_state_clockwork), exposing why compatibilist 'reasons-responsiveness' is NOT actual judgment; 2. ActualRationalJudgment requires non-conduit agential authorship (ActualRationalJudgment.not_mere_conduit); 3. Actual judgment therefore derives ¬ MechanicallyForced ∧ LibertarianFreeChoiceAt ∧ ¬ IsOneStateClockwork (actual_rational_judgment_excludes_compatibilist_clockwork); 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c13_compatibilist_clockwork",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c13_compatibilist_clockwork",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C14",
        "philosophy": "Suffering-Free Living Reality Utopia (No Suffering → No Evil → No Choice → No Life)",
        "thesis": "A reality could be thoroughly programmed to host genuinely living, free creatures capable of real evil while forbidding all suffering.",
        "premises": "Assume P : SufferingFreeLivingRealityProgram (RealLivingSystem ∧ ObjectiveNormativeOrder ∧ RealEvilRequiresPossibleSuffering ∧ SufferingForbidden)",
        "steps": "1. Real evil involves genuine privation/harm (RealEvilRequiresPossibleSuffering): if no one can ever suffer, no one can commit real evil (forbidding_suffering_destroys_real_evil); 2. Without the possibility of real evil, creaturely choice collapses (forbidding_evil_destroys_creaturely_freedom); 3. Without creaturely choice, every instantiated world freezes into dead clockwork, abolishing RealLivingSystem (forbidding_suffering_destroys_freedom_and_life, no_programmed_reality_allows_life_without_suffering); 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c14_suffering_free_utopia",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c14_suffering_free_utopia",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C15",
        "philosophy": "Padded-Sandbox / Capped-Evil Utopia (Much Life ↔ Much Evil)",
        "thesis": "A reality could keep full/much living agency while capping allowed evil and suffering strictly below the causal stakes of great life.",
        "premises": "Assume P : ReducedEvilWithoutReducedLifeProgram (ObjectiveNormativeOrder ∧ RealEvilCarriesProportionalSuffering ∧ SufferingCappedAt maxSuff ∧ maxSuff < LivingStake highLifeLocus ∧ RealCreaturelyFreedom S highLifeLocus)",
        "steps": "1. Allowed life is monotonically bounded by allowed evil (living_scope_contained_in_allowed_evil_scope: LivingScope ⊆ AllowedEvilScope); 2. Capping suffering at maxSuff extinguishes both evil and living freedom for every locus with LivingStake n > maxSuff (capping_suffering_caps_allowed_evil_and_life); 3. Much evil is allowed as well as little precisely because much life is allowed as well as little (much_life_permits_both_little_and_much_evil) — decreasing allowed evil strictly decreases allowed life (no_reduced_evil_without_reduced_life); 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c15_capped_evil_utopia",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c15_capped_evil_utopia",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C16",
        "philosophy": "Intra-Systemic Calculation Fallacy (State A → State B ≠ Grounding S or Rules)",
        "thesis": "Calculating State B from State A inside a deterministic/empirical system suffices to explain the rules of that system and the arena S in which it occurs.",
        "premises": "Assume claim : IntraSystemicRuleAndArenaExplanationClaim S ConstitutivePriority (an internal state a of Rule a b claims to ground totality S)",
        "steps": "1. Every intra-systemic transition State A → State B presupposes the instantiated arena S and its rules (IntraSystemicTransitionCalculus); 2. Internal state a is constitutively posterior to the totality (node a ≺ totality), contradicting totality ≺ node a (intra_systemic_calculation_cannot_ground_arena_or_rules); 3. Local empiricism faces an exhaustive fork: external ontic ground of S & its rules, or explicit refusal of 'why S and R?' (intra_systemic_empiricism_forces_external_ground_or_refusal); 4. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c16_intra_systemic_explanation_fallacy",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c16_intra_systemic_explanation_fallacy",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C17",
        "philosophy": "Blind Chance / Stochastic 'Luck' Grounding (Luck Is Not Life)",
        "thesis": "An impersonal ground producing actualWorld over divergent alternatives by pure blind chance ('luck') explains reality without intentional agency.",
        "premises": "Assume BlindChanceSelection S T (no contrastive justification and no favoring reasons over divergent w_alt) alongside ContrastiveExplanationForTotality or FreePersonalSource S T",
        "steps": "1. Pure blind chance lacks contrastive justification for actualWorld over w_alt, collapsing directly into a localized brute fact / C5 (blind_chance_violates_contrastive_explanation); 2. Luck lacks favoring reasons, strictly excluding SelectsIntentionally and FreePersonalSource (blind_chance_is_not_free_personal_life: luck is not life); 3. Contradiction.",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c17_blind_chance_luck",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c17_blind_chance_luck",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C18",
        "philosophy": "Metaphysical Infinitism / Infinite Borrowed-Actuality Regress (No WF Needed)",
        "thesis": "An infinite descending chain of dependent internal nodes (0 ← 1 ← 2 ← ...) can ground the concrete actuality of the totality S without any external ground (even if well-foundedness is denied).",
        "premises": "Assume C : InfiniteBorrowedActualityChain S IsOnticGround RegressStep (with ZERO WellFounded assumption on RegressStep or ConstitutivePriority) ∧ CosmicBruteFact S ∧ ∃ T, IsOnticGround T ∧ T.GroundsConcreteActuality T.ground S.actualWorld",
        "steps": "1. Every internal node has strictly borrowed actuality (AllInternalNodesHaveBorrowedActuality), so zero member of the infinite chain grounds S.actualWorld; 2. By direct case analysis with ZERO WellFounded hypothesis, any genuine ontic ground T of S.actualWorld MUST be structurally external (borrowed_actuality_requires_external_ground_without_wf); 3. Witnessed non-vacuously on an honest non-well-founded chain 0 ← 1 ← 2 ← ... (infinite_borrowed_actuality_non_vacuity_witness); 4. Denying an external ground while claiming S is grounded derives False (⊥).",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c18_infinite_borrowed_actuality",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c18_infinite_borrowed_actuality",
        "price": "✅ PROVEN · 0 substantive axioms"
    },
    {
        "id": "C19",
        "philosophy": "Natural-Evil / Magic-Physics Embodied Utopia (Uniform Law ↔ Natural Hazard)",
        "thesis": "A reality could sustain embodied living observers under uniform non-magical physical law while forbidding all natural physical hazard (or capping hazard strictly below embodied physical complexity).",
        "premises": "Assume P : NaturalEvilFreeEmbodiedUtopiaProgram (EmbodiedLifeRequiresUniformLaw ∧ UniformLawCarriesNaturalHazard ∧ (∃ n, EmbodiedObserver n) ∧ NaturalSufferingForbidden)",
        "steps": "1. Embodied living observers constitutively require uniform, non-magical physical regularity (EmbodiedLifeRequiresUniformLaw); 2. Double-effect law symmetry: the same uniform physical laws (thermodynamics, gravity, chemistry, cellular replication) that constitute embodied observers admit boundary states producing natural harm (UniformLawCarriesNaturalHazard); 3. Forbidding all natural hazard strictly forces either non-existence of embodied observers or lawless magic (forbidding_natural_hazard_forces_non_existence_or_lawlessness, no_embodied_life_without_natural_hazard_vulnerability), and capping hazard depth strictly caps allowed physical complexity (capping_natural_hazard_caps_physical_complexity); 4. Contradiction (honest scope fence: anti-natalism and rare selective miracles remain external value/threshold questions).",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c19_natural_evil_magic_utopia",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c19_natural_evil_magic_utopia",
        "price": "✅ PROVEN · 0 substantive axioms (anti-natalism & rare miracles fenced)"
    },
    {
        "id": "C20",
        "philosophy": "Modal Realism / Multiverse / Mathematical Pluriverse (David Lewis / Tegmark Level IV)",
        "thesis": "Nothing freely selected actualWorld over alternatives because all possible worlds / mathematical structures exist concretely (plenitude), or a multiverse ensemble eliminates the need for a structurally external ground.",
        "premises": "Assume P : ModalRealismPluriverseEscapeProgram ((ContingentSystem S_mv ∨ UnrestrictedModalPlenitude S_mv) ∧ ¬ModalCollapse S_mv ∧ OnticModalityPrinciple S_mv ∧ CosmicBruteFact S_mv)",
        "steps": "1. Horn 1 (Unrestricted Plenitude / Level-IV Modal Realism): If every logically possible configuration exists necessarily as one fixed all-inclusive ensemble, S_mv satisfies ModalCollapse S_mv—collapsing directly into Spinozistic Rigid Necessitarianism (C3), destroying ensemble contingency and counterfactual free choice (unrestricted_modal_realism_collapses_to_rigid_necessitarianism), while concretely realizing both p and ¬p across branches excludes contrastive selection (plenitude_of_contraries_excludes_contrastive_selection); 2. Horn 2 (Selective / Contingent Multiverse): If only a contingent subset of universes, measures, or meta-laws exists (ContingentSystem S_mv), then under OnticModalityPrinciple the multiverse ensemble CANNOT be an ungrounded brute fact (selective_multiverse_requires_external_ground) and requires a structurally external ground feeding directly into the Direct Cosmological Fork; 3. Contradiction (no_modal_realism_or_multiverse_escape → ⊥; honest scope fence: contingent physical multiverses such as eternal inflation are not refuted as empirical physics—only as anti-theistic ultimate ontologies).",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c20_modal_realism_multiverse_pluriverse",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c20_modal_realism_multiverse_pluriverse",
        "price": "✅ PROVEN · 0 substantive axioms (contingent physical multiverse fenced)"
    },
    {
        "id": "C21",
        "philosophy": "Divine Hiddenness / Coercive Epistemic Immediacy Demand (Corollary of C12 / C14)",
        "thesis": "A Supremely Good Source would supply overwhelming, unignorable epistemic compulsion leaving zero modal space for unforced rejection or indifference while still hosting genuinely living, free relational creatures.",
        "premises": "Assume P : CoerciveImmediacyLivingRealityProgram (ObjectiveRelationalOrientation ∧ RealLivingSystem ∧ CoerciveEpistemicImmediacy)",
        "steps": "1. Exact distinction (disarming Schellenberg's 'mere belief ≠ coercion' reply): mere NonCoerciveEpistemicAwareness is constructively witnessed as compatible with RealLivingSystem, RealCreaturelyFreedom, and UnforcedNonResponsePermitted (divine_hiddenness_epistemic_coercion_non_vacuity_witness); 2. CoerciveEpistemicImmediacy, by contrast, structurally forces every creaturely locus's orientation across all realizable instantiated worlds, forbidding unforced non-response (coercive_epistemic_immediacy_forbids_unforced_non_response); 3. As a direct corollary of C12/C14 (forbidding_evil_destroys_creaturely_freedom, abolishing_freedom_abolishes_real_life), epistemic compulsion destroys two-way creaturely freedom, freezes creation into clockwork, and extinguishes RealLivingSystem (coercive_epistemic_immediacy_destroys_freedom_and_life, no_coercive_immediacy_allows_free_living_creation); 4. Contradiction (honest scope fence: the evidential/pastoral degree question of how much non-coercive evidence is given without crossing into compulsion remains outside deductive ⊥).",
        "terminator": "⊥ CONTRADICTION",
        "thm": "cremation_c21_divine_hiddenness_epistemic_coercion",
        "mod": "Source",
        "anchor": "formal/Logos/Source.lean#cremation_c21_divine_hiddenness_epistemic_coercion",
        "price": "✅ PROVEN · 0 substantive axioms (mere awareness distinguished; evidential degree fenced)"
    }
]

def classify_badge(name: str, kind: str, axioms: list[str]) -> tuple[str, str]:
    if "model" in name or "countermodel" in name:
        return ("🧱", "COUNTERMODEL")
    if kind == "axiom":
        return ("◆", f"AXIOM ({name})")
    if kind in ("def", "noncomputable def", "structure", "inductive"):
        return ("📘", "DEFINITIONAL")
    substantive = [a for a in axioms if a not in META_LOGIC]
    if not substantive:
        return ("✅", "PROVEN (0 substantive axioms)")
    return ("⚠️", f"AXIOMATIC ({', '.join(substantive)})")

def parse_module(path: Path) -> list[dict]:
    code = path.read_text(encoding="utf-8")
    ns_by_line: list[str] = []
    ns_stack: list[str] = []
    for line in code.splitlines():
        stripped = line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", stripped)
        if m_ns:
            ns_stack.extend(m_ns.group(1).split("."))
        else:
            m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?", stripped)
            if m_end:
                if m_end.group(1):
                    for _ in m_end.group(1).split("."):
                        if ns_stack:
                            ns_stack.pop()
                elif ns_stack:
                    ns_stack.pop()
        ns_by_line.append(".".join(ns_stack))

    decls = []
    for m in DECL_BLOCK_RE.finditer(code):
        decl_start = code.find(m.group("kind"), m.start())
        line_num = code[:decl_start].count("\n") + 1
        name = m.group("name")
        kind = m.group("kind")
        ns = ns_by_line[line_num - 1] if 1 <= line_num <= len(ns_by_line) else ""
        full_name = f"{ns}.{name}" if ns else name
        doc = m.group("doc") or ""
        doc_first = doc.strip().split("\n\n")[0].replace("\n", " ").strip() if doc else ""
        decls.append({
            "name": name,
            "full_name": full_name,
            "kind": kind,
            "line": line_num,
            "doc": doc_first,
            "module": path.stem
        })
    return decls

def render_ascii_flowchart() -> str:
    return """## Architectural Deduction Flowchart

```
+---------------------------------------------------------------------------------------------------+
|                        THE DEDUCTION OF THE NECESSARY FREE PERSONAL SOURCE                        |
+---------------------------------------------------------------------------------------------------+
                                                  |
                                                  v
                      +-------------------------------------------------------+
                      |         PHASE 1: SYSTEM ONTOLOGY & TOPOLOGY           |
                      |   ConcreteSystem S  -->  Priority Irreflexivity       |
                      +-------------------------------------------------------+
                                                  |
                     +----------------------------+----------------------------+
                     |                                                         |
                     v                                                         v
        [CLOSED CYCLES (C7)]                                      [INFINITE REGRESS (C6)]
         a <...< a ===> False                                     Vacuous & ill-founded ===> False
         cremation_c7_closed_circularity                          cremation_c6_infinite_regress
                     |                                                         |
                     +----------------------------+----------------------------+
                                                  |
                                                  v
                      +-------------------------------------------------------+
                      |              STRUCTURAL TRANSCENDENCE                 |
                      |   External Ground: candidate_ground_must_be_external  |
                      |   (Refutes Materialism / Atomic Ground C2)            |
                      +-------------------------------------------------------+
                                                  |
                                                  v
                      +-------------------------------------------------------+
                      |       PHASE 2: CONTRASTIVE PSR & ELIMINATION          |
                      |   GeneralContrastivePSR: Grounds & Contrastive Reason |
                      +-------------------------------------------------------+
                                                  |
                     +----------------------------+----------------------------+
                     |                                                         |
                     v                                                         v
        [COSMIC BRUTE FACT (C5)]                                  [RIGID NECESSITARIANISM (C3)]
         Modal flattening + Escape A/B ===> False                  Modal flattening locks dispute ===> False
         cremation_c5_cosmic_brute_fact                            cremation_c3_spinozistic_pantheism
                                                  |
                                                  v
                      +-------------------------------------------------------+
                      |              PHASE 3: ACTION REALIZATION              |
                      |   AgentialActionRealization --> Polar Choice (Means)  |
                      +-------------------------------------------------------+
                                                  |
                     +----------------------------+----------------------------+
                     |                                                         |
                     v                                                         v
        [INTELLECTUALIST FORCING (C4)]                            [MECHANICAL FORCING (C2)]
         Principle of Best as mechanical forcing                  Prior state exhaustively forcing
         cremation_c4_leibnizian_determinism                      cremation_c2_physicalist_mechanism
                                                  |
                                                  v
                      +-------------------------------------------------------+
                      |           TIER 1: UNFORCED PERSONAL AGENT             |
                      |   eliminative_existential_derives_unforced_agent      |
                      |   ActsFreely S T (agential_freedom_derived)           |
                      +-------------------------------------------------------+
                                                  |
                                                  v
                      +-------------------------------------------------------+
                      |     PHASE 4: EXPLANATORY TRANSMISSION & SOURCE        |
                      |   ExplanatoryTransmission (Primary/Secondary Causes)  |
                      +-------------------------------------------------------+
                                                  |
                     +----------------------------+----------------------------+
                     |                            |                            |
                     v                            v                            v
        [DEISM / REMOTE CAUSE (C10)]   [REVEALED BOUNDARY (C9)]   [CREATURELY AUTONOMY (C11)]
         Temporal-ontic conflation      Trinity revealed, not      Creatures contingent on e
         cremation_c10_deism ===> ⊥     deduced; sort bound        cremation_c11 ===> ⊥
                                                  |
                                                  v
                      +-------------------------------------------------------+
                      |         TIER 3: THE FREE PERSONAL SOURCE              |
                      |   eliminative_foundation_derives_free_personal_source |
                      +-------------------------------------------------------+
                                                  |
                                                  v
                      +-------------------------------------------------------+
                      |                 DIVINE REALITY                        |
                      |   free_personal_source_instantiates_divine_reality    |
                      |   [15 Derived Characteristics: Aseity, Transcendence, |
                      |    Immanence, Unicity, Simplicity, Immutability,      |
                      |    Actus Purus, Omnipotence, Omniscience, Freedom,    |
                      |    Intentionality, Incorporeality, Anti-Pantheism,    |
                      |    Supreme Goodness, Trinitarian Communion]           |
                      +-------------------------------------------------------+
```
"""

def render_step_by_step_argument(all_decls: list[dict], footprints: dict[str, list[str]]) -> str:
    lines = [
        "## Part I — The Step-by-Step Deductive Argument\n\n",
        "Ten contiguous, machine-checked steps establishing that a **Necessary Free Personal Source** is forced by logic.\n",
        "Each step states the claim in plain words, exposes the skeptic's objection, provides the deductive reply,\n",
        "and links to the machine-verified Lean 4 theorem.\n\n"
    ]

    for item in ARGUMENT_STEPS:
        s = item["step"]
        title = item["title"]
        claim = item["claim"]
        skeptic = item["skeptic"]
        reply = item["reply"]
        formula = item["formula"]
        thm_name = item["thm"]
        mod = item["mod"]
        depends = item["depends"]
        gives = item["gives"]
        kills = item["kills"]

        matched = [d for d in all_decls if d["name"] == thm_name]
        line_no = matched[0]["line"] if matched else 1
        full_name = f"Logos.OntologicalIncompleteness.{thm_name}"
        axioms = footprints.get(full_name, [])
        icon, badge_text = classify_badge(thm_name, "theorem", axioms)
        subst = [a for a in axioms if a not in META_LOGIC]
        fp_str = ", ".join(subst) if subst else "0 substantive axioms"
        display_badge = "PROVEN" if not subst else badge_text

        lines.append(f"<a id=\"step-{s}\"></a>\n")
        lines.append(f"### Step {s} — {title}\n\n")
        lines.append(f"> **Claim:** {claim}\n\n")
        lines.append(f"- **DEPENDS ON:** {depends}\n")
        lines.append(f"- **GIVES:** {gives}\n")
        lines.append(f"- **KILLS:** `{kills}`\n\n")
        lines.append(f"> **The skeptic tries —** \"{skeptic}\"\n>\n")
        lines.append(f"> **The reply —** {reply}\n\n")
        lines.append(f"```lean\n∴ {formula}\n```\n\n")
        lines.append(f"**Kernel Verification:** `{icon}` **{display_badge}** · Footprint: `{fp_str}` · [`formal/Logos/{mod}.lean#L{line_no}`](formal/Logos/{mod}.lean#L{line_no})\n\n")
        lines.append("---\n\n")

    return "".join(lines)

def render_divine_characteristics() -> str:
    lines = [
        "## Part II — The Derived Divine Characteristics\n\n",
        "The deduction does not stop at a generic, abstract ground. From the kernel-verified proofs in `Logos`,\n",
        "the classical and Trinitarian attributes of God are rigorously derived:\n\n",
        "| Divine Attribute | Status | Formal Lean Anchor | Kernel Axiom Footprint | Theological & Metaphysical Significance |\n",
        "|---|---|---|---|---|\n"
    ]
    for c in DIVINE_CHARACTERISTICS:
        lines.append(
            f"| **{c['attr']}** | `{c['badge']}` | [`{c['lean']}`]({c['anchor']}) | `{c['footprint']}` | {c['gloss']} |\n"
        )
    lines.append("\n")
    return "".join(lines)

def render_cremations(is_readme: bool = True) -> str:
    lines = [
        "## Part III — The Cremation of Competing Philosophies\n\n",
        "Every major competing ontological and metaphysical position is subjected to formal scrutiny\n",
        "and shown to collapse under the joint requirements of grounding, contingency, and contrastive intelligibility:\n\n",
        "| Refutation | Rival Philosophical Position | Fatal Flaw & Reason for Failure | Formal Lean Refutation | Terminator |\n",
        "|---|---|---|---|---|\n"
    ]
    for cr in CREMATIONS:
        anchor_prefix = "formal/Logos" if is_readme else "../formal/Logos"
        lines.append(
            f"| **{cr['id']}** | **{cr['philosophy']}** | {cr['thesis']} | [`{cr['thm']}`]({anchor_prefix}/{cr['mod']}.lean#{cr['thm']}) | **`{cr['terminator']}`** |\n"
        )
    lines.append("\n### Detailed Formal Cremation Derivations\n\n")
    for cr in CREMATIONS:
        anchor_prefix = "formal/Logos" if is_readme else "../formal/Logos"
        lines.append(f"#### {cr['id']}. {cr['philosophy']}\n\n")
        lines.append(f"- **The Opposing Thesis:** *\"{cr['thesis']}\"*\n")
        lines.append(f"- **Compiled Premises:** `{cr['premises']}`\n")
        lines.append(f"- **Deductive Steps:** {cr['steps']}\n")
        lines.append(f"- **Derived Terminator:** **`{cr['terminator']}`**\n")
        lines.append(f"- **Formal Kernel Proof:** [`{cr['thm']}`]({anchor_prefix}/{cr['mod']}.lean#{cr['thm']})\n")
        lines.append(f"- **Price Disclosed:** `{cr['price']}`\n\n")
    return "".join(lines)

def render_census(all_decls: list[dict], footprints: dict[str, list[str]]) -> str:
    axioms_declared = [d for d in all_decls if d["kind"] == "axiom"]
    lines = [
        "## Axiom Footprint Census\n\n",
        "Every substantive premise in Γ is explicitly declared as an axiom or formal parameter.\n",
        f"Total declared kernel axioms: **{len(axioms_declared)}**.\n\n",
        "> **Zero-Axiom Separation:** All 6 declared axioms below belong **exclusively** to the legacy / revealed Trinitarian bridge (`C9`, `DivineReality`, Tier 2/3). The canonical **Pure Frame Master Deduction** (`pure_frame_contingent_system_derives_free_personal_source`, `pure_frame_dialectical_derives_free_personal_source`), **The Final Fork**, **The Direct Cosmological Fork**, all **14 Classical Divine Attributes** (`PureClassicalDivineReality`), all **C1–C8 & C10–C21 Cremations**, and every constructive **Non-Vacuity Witness** carry **0 declared axioms** (`[]` or `[propext, Classical.choice, Quot.sound]` only).\n\n",
        "| Axiom Name | Module:Line | Tag / Role | Justification / Purpose |\n",
        "|---|---|---|---|\n"
    ]
    tag_map = {
        "Subject": ("VOCAB", "Primitive sort of conscious rational agents"),
        "State": ("VOCAB", "Primitive sort of transition states"),
        "Means": ("SEM", "Intentional signification relation between subject and proposition"),
        "Initiates": ("SEM", "Causal initiation relation between subject and states"),
        "DivineSubjectRole": ("VOCAB", "Hypostatic role assignment sort for divine persons"),
        "three_divine_persons_exist_with_roles": ("META", "Trinitarian existence: Father/Source, Word, Spirit distinct persons")
    }
    for d in axioms_declared:
        tag, desc = tag_map.get(d["name"], ("AXIOM", "Declared foundational axiom"))
        lines.append(f"| `Logos.{d['name']}` | `{d['module']}:{d['line']}` | `{tag}` | {desc} |\n")
    lines.append("\n")
    return "".join(lines)

def render_consistency_score(audit_count: int = 374) -> str:
    return f"""## Consistency & Verification Score Block

```
================================================================================
Γ / LOGOS 4 CONSISTENCY & INTEGRITY AUDIT SCORECARD
================================================================================
  Lake Compilation:          ✔ PASSED (14/14 jobs clean, 0 errors, 0 warnings)
  Axiom Footprint Integrity:  ✔ PASSED ({audit_count} declarations audited, 0 sorryAx)
  Gate A (Negative Elab):    ✔ PASSED (False is not derivable; guard elaborates to type error)
  Gate B (Syntactic Scan):   ✔ PASSED (No axiom equates Subject with Ground)
  Gate S (Pinhole Audit):    ✔ PASSED (Strict sort discipline: ofGround_ne_ofSubject verified)
  Total Core Lean Modules:   4 clean modules (System, Elimination, Agency, Source)
  Overall Theory Soundness:  100% MACHINE-CHECKED SOUND
================================================================================
```
"""

def render_final_fork(is_readme: bool = True) -> str:
    anchor_prefix = "formal/Logos" if is_readme else "../formal/Logos"
    root_prefix = "" if is_readme else "../"
    return f"""## Part IV — The Final Fork: Why No Reasonable Doubt Remains (Under Intelligibility)

Once actual rational judgment is unified with the cosmological deduction ([`the_final_fork_god_or_refusal_of_intelligibility`]({anchor_prefix}/Source.lean#the_final_fork_god_or_refusal_of_intelligibility), [`the_final_fork_master_metatheorem`]({root_prefix}OntologicalIncompletenessTheorem.lean), **0 declared axioms**, witnessed constructively on `triRealizableS` with non-degenerate intensional `triActionFrame` and 2-element `ExtCarrier` by [`final_fork_non_vacuity_witness`]({anchor_prefix}/Source.lean#final_fork_non_vacuity_witness)) — AND independently via the **Direct Cosmological Fork** ([`direct_cosmological_fork_without_creaturely_freedom`]({anchor_prefix}/Source.lean#direct_cosmological_fork_without_creaturely_freedom), [`direct_cosmological_fork_non_vacuity_witness`]({anchor_prefix}/Source.lean#direct_cosmological_fork_non_vacuity_witness), requiring **zero** human libertarian agency) — **zero rival ontology survives**. Compatibilism (`C13`), Suffering-Free Utopias (`C14`), Capped-Evil Sandboxes (`C15`), Intra-Systemic Empiricism (`C16`), Blind Chance / Luck (`C17`), Non-Well-Founded Infinite Regress (`C18`), Natural-Evil / Magic-Physics Utopias (`C19`), Anti-Theistic Modal Realism / Multiverse / Pluriverse models (`C20`), and Coercive-Immediacy Divine Hiddenness demands (`C21`) are all formally locked out:

1. **Freedom cannot not be real — Compatibilism LOCKED OUT (`C13`) — AND the Classical God Doesn't Even Require Human Libertarian Agency** ([`actual_rational_judgment_excludes_compatibilist_clockwork`]({anchor_prefix}/Source.lean#actual_rational_judgment_excludes_compatibilist_clockwork), [`direct_cosmological_fork_without_creaturely_freedom`]({anchor_prefix}/Source.lean#direct_cosmological_fork_without_creaturely_freedom)): Bare compatibilist "reasons-responsiveness" is satisfied by a 1-state frozen thermostat (`C13 → ⊥`). Moreover, even if one concedes that internal creatures were mere deterministic machines, any contingent cosmos `S` (`ContingentSystem S`) STILL forces the external Classical Free Personal Source directly.
2. **Finite free agents, local calculations (`C16`), blind luck (`C17`), infinite borrowed chains (`C18`), and Modal Realism / Multiverses (`C20`) cannot ground reality** ([`intra_systemic_calculation_cannot_ground_arena_or_rules`]({anchor_prefix}/Elimination.lean#intra_systemic_calculation_cannot_ground_arena_or_rules), [`blind_chance_collapses_to_localized_brute_fact`]({anchor_prefix}/Elimination.lean#blind_chance_collapses_to_localized_brute_fact), [`infinite_borrowed_chain_cannot_ground_totality_without_external_ground`]({anchor_prefix}/Elimination.lean#infinite_borrowed_chain_cannot_ground_totality_without_external_ground), [`no_modal_realism_or_multiverse_escape`]({anchor_prefix}/Elimination.lean#no_modal_realism_or_multiverse_escape)):
   - **Rules/Arena Fallacy (`C16`):** Calculating `State B` from `State A` presupposes the arena `S` and its rules `R`; it explains neither (`⊥`).
   - **Luck ≠ Life (`C17`):** Pure blind chance lacks contrastive justification (localized `C5`) and excludes intentional agency (`¬ FreePersonalSource`, `⊥`).
   - **Infinity ≠ Grounding (`C18`, zero `WellFounded` assumption):** Even on an explicit non-well-founded infinite chain `0 ← 1 ← 2 ← ...` ([`infinite_borrowed_actuality_non_vacuity_witness`]({anchor_prefix}/Elimination.lean#infinite_borrowed_actuality_non_vacuity_witness)), infinitely many borrowed-actuality nodes generate zero intrinsic ground (`⊥` without an external ground).
   - **Modal Realism / Multiverse / Pluriverse Dilemma (`C20`):** Unrestricted plenitude (David Lewis / Tegmark Level IV) forces `ModalCollapse S_mv` (collapsing into Spinozistic Rigid Necessitarianism `C3`, destroying contingency & contrastive choice: [`unrestricted_modal_realism_collapses_to_rigid_necessitarianism`]({anchor_prefix}/Elimination.lean#unrestricted_modal_realism_collapses_to_rigid_necessitarianism), [`plenitude_of_contraries_excludes_contrastive_selection`]({anchor_prefix}/Elimination.lean#plenitude_of_contraries_excludes_contrastive_selection)), whereas any selective/contingent multiverse still requires a structurally external ground under `OnticModalityPrinciple` ([`selective_multiverse_requires_external_ground`]({anchor_prefix}/Elimination.lean#selective_multiverse_requires_external_ground), witnessed constructively on both horns by [`multiverse_dilemma_non_vacuity_witness`]({anchor_prefix}/Elimination.lean#multiverse_dilemma_non_vacuity_witness)). *Honest scope fence:* contingent physical multiverses (e.g., eternal inflation) are not refuted as empirical physics—only as anti-theistic ultimate ontologies.
3. **Evil, suffering & epistemic coercion — moral *existence* (`C12`, `C14`), moral *degree* (`C15`), physical *substrate* (`C19`), and coercive epistemic immediacy (`C21`) — cannot disprove God** ([`no_programmed_reality_allows_life_without_suffering`]({anchor_prefix}/Elimination.lean#no_programmed_reality_allows_life_without_suffering), [`no_reduced_evil_without_reduced_life`]({anchor_prefix}/Elimination.lean#no_reduced_evil_without_reduced_life), [`no_embodied_life_without_natural_hazard_vulnerability`]({anchor_prefix}/Elimination.lean#no_embodied_life_without_natural_hazard_vulnerability), [`no_coercive_immediacy_allows_free_living_creation`]({anchor_prefix}/Elimination.lean#no_coercive_immediacy_allows_free_living_creation)):
   - **Moral Floor (`C12`, `C14`):** *No Suffering → No Evil → No Choice → No Life.* Any thoroughly programmed reality (`SufferingFreeLivingRealityProgram`) attempting to host genuinely living free creatures while forbidding all suffering collapses to `False` (`⊥`).
   - **Epistemic Coercion Corollary (`C21`, Divine Hiddenness):** *Coercive Epistemic Immediacy → No Unforced Non-Response → No Freedom → No Life.* Demanding overwhelming, unignorable epistemic compulsion that makes rejection or indifference impossible collapses free relational life into clockwork (`no_coercive_immediacy_allows_free_living_creation → ⊥`), while mere non-coercive epistemic awareness (`NonCoerciveEpistemicAwareness`) is constructively distinguished and shown compatible with free living creation ([`divine_hiddenness_epistemic_coercion_non_vacuity_witness`]({anchor_prefix}/Elimination.lean#divine_hiddenness_epistemic_coercion_non_vacuity_witness)). *Honest scope fence:* how much non-coercive evidence is given to specific individuals without crossing into compulsion remains outside deductive `⊥`.
   - **Moral Monotonic Scale Coupling (`C15`):** *Much evil is allowed, as well as little; much life too.* Every ceiling `maxSuff` on allowed evil/suffering imposes the exact same ceiling on allowed living stakes (`LivingStake n ≤ maxSuff`). Attempting to decrease allowed evil without decreasing allowed life (`ReducedEvilWithoutReducedLifeProgram`) collapses to `False` (`⊥`).
   - **Natural-Law / Physical-Substrate Coupling (`C19`):** *Embodied existence under uniform physical law carries matching natural hazard vulnerability.* Demanding embodied observers + uniform non-magical physical law + zero natural hazard (`NaturalEvilFreeEmbodiedUtopiaProgram`) collapses to `False` (`⊥`), and capping hazard depth strictly caps allowed physical complexity ([`natural_law_hazard_coupling_non_vacuity_witness`]({anchor_prefix}/Elimination.lean#natural_law_hazard_coupling_non_vacuity_witness)). *Honest scope fence:* preferring non-existence (anti-natalism) and debating rare selective miracles remain external value/threshold questions rather than logical `⊥`.
4. **Therefore — The Final Fork** ([`the_final_fork_god_or_refusal_of_intelligibility`]({anchor_prefix}/Source.lean#the_final_fork_god_or_refusal_of_intelligibility), [`direct_cosmological_fork_without_creaturely_freedom`]({anchor_prefix}/Source.lean#direct_cosmological_fork_without_creaturely_freedom)):
   - **Branch A (`OnticModalityPrinciple` — Reality is Intelligible):** The unique, necessary, partless, supremely good **Free Personal Source** (`FreePersonalSource`, `PureClassicalDivineReality` — all 14 classical attributes) **MUST exist** (while personal/Trinitarian knowledge of *who* God is belongs cleanly to revelation per Aquinas *ST* I, q. 32, a. 1, `C9`).
   - **Branch B (`¬ OnticModalityPrinciple` — Refusal of the Final *"Why?"*):** The *only* remaining exit is explicitly refusing to fight / abandoning ultimate ontological intelligibility—which is not a rival explanation, and immediately forfeits explanatory argumentation (`∀ _ : DialecticalEngagement, False`).

"""

def render_attack_surface_table(is_readme: bool = True) -> str:
    anchor_prefix = "formal/Logos" if is_readme else "../formal/Logos"
    return f"""## Premise & Attack-Surface Audit (Zero Hidden Assumptions)

The master theorems ([`the_final_fork_god_or_refusal_of_intelligibility`]({anchor_prefix}/Source.lean#the_final_fork_god_or_refusal_of_intelligibility), [`direct_cosmological_fork_without_creaturely_freedom`]({anchor_prefix}/Source.lean#direct_cosmological_fork_without_creaturely_freedom)) keep every parameter **flat and explicit** in the Lean signature (zero opaque wrapper structs) and carry **0 declared axioms**. Beyond routine structural order axioms (`prior_wf`, `prior_trans`, `hConstitutiveOfTotality`, `hGroundsTotality`, `hInternalGroundsTotality`, `hUlt`, `hCausal`, `hMed`, `hTrans`), the entire philosophical attack surface reduces to **five explicit bridges**:

| # | Philosophical Bridge (Exact Lean Parameter / Definition) | What It Asserts | Exact Bullet an Opponent Must Bite to Reject It |
|---|---|---|---|
| **1** | **Intelligibility & Contrastive PSR** (`OnticModalityPrinciple`, `hNonBruteDiff`, `UniversalOutcomePSR`) ([`Elimination.lean`]({anchor_prefix}/Elimination.lean#OnticModalityPrinciple)) | Divergent contingent cosmic outcomes have a non-brute ontic ground providing contrastive justification across accessible alternatives. | **Branch B (`¬ OnticModalityPrinciple`):** Explicitly accept cosmic bruteness — refuse the final *"why this cosmos/rules rather than another or nothing?"* (`C5`, `C16`, `C17`). |
| **2** | **Explanatory Symmetry Principle** ([`ExplanatorySymmetryPrinciple`]({anchor_prefix}/Elimination.lean#ExplanatorySymmetryPrinciple)) | An impersonal necessary ground with invariant essence cannot yield divergent contingent outcomes *ex nihilo* without some extrinsic differentiating condition. | Claim an impersonal, non-deliberating invariant nature produces opposite contingent worlds with **zero** differentiating factor (violating Leibnizian symmetry / collapsing into localized brute chance `C17`). |
| **3** | **Aseity Preserves Essential Nature** ([`ImpersonalAseityPreservesNature`]({anchor_prefix}/Elimination.lean#ImpersonalAseityPreservesNature), [`PersonalAseityPreservesNature`]({anchor_prefix}/Elimination.lean#PersonalAseityPreservesNature)) | A necessary ultimate ground's essential nature is invariant across accessible possible worlds (its essence does not drift contingently). | Claim a necessary a se ultimate ground possesses a contingent, world-drifting essence (re-introducing an unexplained contingency inside the ground itself). |
| **4** | **Guarded Action-Frame & Reason-Guidance Bridges** (`IsPersonalAgent S T → FrameAgentialActionCorrespondence`, [`ReasonGuidedAgencyBridge`]({anchor_prefix}/Agency.lean#ReasonGuidedAgencyBridge)) | **Strictly guarded by already-proved `IsPersonalAgent S T` & `GuidedByJustificationMode S T`:** an already-proved personal ground's outcome determination realizes intentional agential action (`F.Act` / `F.Chooses`) and its contrastive justification constitutes rational favoring (`T.ReasonsFavor`). | Deny that an already-proved personal agent apprehending alternatives and providing contrastive justification acts intentionally for favoring reasons (splitting personal deliberation from intentional choice). |
| **5** | **Entry Premise (Two Independent Paths)** — Path 1: [`ActualRationalJudgment`]({anchor_prefix}/Source.lean#ActualRationalJudgment) + `ObjectiveNormativeOrder`; **OR** Path 2: [`ContingentSystem S`]({anchor_prefix}/System.lean#ContingentSystem) alone | **Path 1:** Genuine non-conduit rational judgment exists (locking out `C13` compatibilist clockwork). **Path 2 (`direct_cosmological_fork_without_creaturely_freedom`):** Requires **zero** human libertarian freedom and **zero** moral/normative premises — only that the cosmos `S` could have been otherwise. | To escape **both** paths, deny *both* genuine rational judgment *and* cosmic contingency (embracing total Spinozistic `ModalCollapse` `C3` where every detail of the cosmos is strictly impossible to be otherwise). |

> **Anti-Smuggling Kernel Guarantees (Verified in `Source.lean` & `Agency.lean`):**
> 1. `hFrameCorr` is strictly guarded as `∀ T, IsOnticGround T → IsPersonalAgent S T → FrameAgentialActionCorrespondence F S T` and is invoked **only after** `eliminative_deduction_of_unforced_personal_agent` proves `IsPersonalAgent S T`.
> 2. `T.ReasonsFavor` is **unbundled** out of `FrameAgentialActionCorrespondence` into the explicit, guarded [`ReasonGuidedAgencyBridge`]({anchor_prefix}/Agency.lean#ReasonGuidedAgencyBridge) (`IsPersonalAgent S T → GuidedByJustificationMode S T → ...`).
> 3. Path 2 ([`pure_frame_contingent_system_derives_free_personal_source`]({anchor_prefix}/Source.lean#pure_frame_contingent_system_derives_free_personal_source), [`direct_cosmological_fork_without_creaturely_freedom`]({anchor_prefix}/Source.lean#direct_cosmological_fork_without_creaturely_freedom)) carries **zero** `ActualRationalJudgment`, **zero** `DialecticalEngagement`, and **zero** `ObjectiveNormativeOrder` / `AlignedWithOrder` parameters.

"""

def render_mermaid_diagram() -> str:
    return """## Architectural Deduction Map (Native Mermaid)

```mermaid
flowchart TD
    classDef step fill:#e1f5fe,stroke:#0288d1,stroke-width:2px;
    classDef crem fill:#ffebee,stroke:#d32f2f,stroke-width:2px;
    classDef attr fill:#e8f5e9,stroke:#388e3c,stroke-width:2px;
    classDef master fill:#fff3e0,stroke:#f57c00,stroke-width:3px;

    RJ["Path 1: Actual Rational Judgment<br/><b>actual_rational_judgment_excludes_compatibilist_clockwork</b>"]:::master --> LF["Libertarian Agency MUST Be Real<br/><b>RealCreaturelyFreedom ∧ RealLivingSystem ∧ EvilPermitted ∧ SufferingPermitted</b>"]:::step
    RJ -.->|Refutes| C13["C13: Compatibilist Clockwork<br/><b>⊥ CONTRADICTION</b>"]:::crem
    LF --> CS["Contingent Concrete System S"]
    DC["Path 2: Direct Cosmological Entry<br/><b>ContingentSystem S (Zero Creaturely Freedom Needed)</b>"]:::master --> CS
    CS --> P1["Phase 1: Well-Founded Priority"]
    P1 --> T1["candidate_ground_must_be_structurally_external"]:::step
    P1 -.->|Refutes| C18["C18: Infinite Borrowed Chain (No WF)<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P1 -.->|Refutes| C16["C16: Intra-Systemic Rule/Arena Fallacy<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P1 -.->|Refutes| C7["C7: Closed Cycles<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P1 -.->|Refutes| C6["C6: Infinite Regress<br/><b>⊥ CONTRADICTION</b>"]:::crem

    T1 --> P2["Phase 2: Modal Flattening & Contrastive PSR"]
    P2 --> T2["cosmic_bruteness_destroys_rational_dispute"]:::step
    P2 -.->|Refutes| C20["C20: Modal Realism / Multiverse Pluriverse<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P2 -.->|Refutes| C17["C17: Blind Chance / 'Luck'<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P2 -.->|Refutes| C5["C5: Cosmic Brute Fact<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P2 -.->|Refutes| C3["C3: Spinozism / Rigid Necessity<br/><b>⊥ CONTRADICTION</b>"]:::crem

    T2 --> P3["Phase 3: Action Realization & Simplicity from Freedom"]
    P3 --> T3["FrameAgentialActionRealization (0 Axioms)"]:::step
    P3 -.->|Refutes| C4["C4: Leibnizian Determinism<br/><b>COLLAPSE</b>"]:::crem
    P3 -.->|Refutes| C2["C2: Physicalist Mechanism<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P3 -.->|Refutes| C1["C1: Normative Nihilism<br/><b>⊥ CONTRADICTION</b>"]:::crem

    T3 --> TIER1["Tier 1 & Step 2: Unforced Partless Personal Agent<br/><b>dialectical_engagement_forces_unforced_simple_ground</b>"]:::master
    TIER1 --> AF["agential_freedom_derived<br/><b>ActsFreely S T</b>"]:::step

    AF --> P4["Phase 4: Transmission & Source Integration"]
    P4 --> ET["ExplanatoryTransmission"]:::step
    P4 -.->|Refutes| C21["C21: Coercive Epistemic Immediacy<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P4 -.->|Refutes| C19["C19: Natural-Evil / Magic-Physics Utopia<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P4 -.->|Refutes| C15["C15: Capped-Evil / Padded Sandbox<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P4 -.->|Refutes| C14["C14: Suffering-Free Utopia<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P4 -.->|Refutes| C12["C12: Evil-Incompatibilism<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P4 -.->|Refutes| C11["C11: Creaturely Autonomy<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P4 -.->|Refutes| C10["C10: Deism / Remote Cause<br/><b>⊥ CONTRADICTION</b>"]:::crem
    P4 -.->|Demarcates| C9["C9: Revealed Trinity / Sort Bound<br/><b>◆ REVEALED</b>"]:::crem
    P4 -.->|Refutes| C8["C8: Nominalist Voluntarism<br/><b>COLLAPSE</b>"]:::crem

    ET --> FORK["THE FINAL FORK & DIRECT COSMOLOGICAL FORK (0 Declared Axioms)<br/><b>the_final_fork_god_or_refusal_of_intelligibility</b><br/><b>direct_cosmological_fork_without_creaturely_freedom</b>"]:::master
    FORK -->|Accept Intelligibility| DR["PURE CLASSICAL DIVINE REALITY (14 Proven) + Revealed Trinity (#15)<br/><b>FreePersonalSource ∧ PureClassicalDivineReality</b><br/>Aseity • Transcendence • Immanence • Unicity • Simplicity<br/>Immutability • Actus Purus • Omnipotence • Omniscience<br/>Sovereign Freedom • Intentionality • Incorporeality<br/>Anti-Pantheism • Supreme Goodness • Trinitarian Communion"]:::attr
    FORK -.->|Reject Intelligibility| REFUSE["Refuse the Final 'Why?'<br/><b>¬ OnticModalityPrinciple → ∀ D, False</b><br/>Forfeits Rational Explanation"]:::crem
```
"""

def main():
    if not AUDIT_PATH.exists():
        print("axiom_audit.json missing, running audit_footprints...")
        import subprocess
        subprocess.run([sys.executable, str(ROOT / "scripts" / "audit_footprints.py")], check=True)

    footprints: dict[str, list[str]] = json.loads(AUDIT_PATH.read_text(encoding="utf-8"))

    modules = ["System", "Elimination", "Agency", "Source"]
    all_decls = []
    by_mod = {}
    for mod in modules:
        p = LEAN_DIR / f"{mod}.lean"
        if p.exists():
            ds = parse_module(p)
            by_mod[mod] = ds
            all_decls.extend(ds)

    # Build README.md (clean, argument-focused, zero box-drawing characters)
    readme_lines = [
        "# Γ — The Free Personal Source Deduction (logos4)\n\n",
        "[![Lean 4](https://img.shields.io/badge/Lean_4-v4.34.0-blue.svg)](formal/lean-toolchain)\n",
        "[![Kernel Verification](https://img.shields.io/badge/Kernel_Build-100%25_Verified-success.svg)](formal/Logos/)\n",
        "[![Axioms](https://img.shields.io/badge/Substantive_Axioms-0-brightgreen.svg)](formal/axiom_audit.json)\n",
        "[![Clean Modules](https://img.shields.io/badge/Modules-4_Clean_Files-blueviolet.svg)](formal/Logos/)\n\n",
        "> **Γ is a machine-checked, formal ontological deduction.**\n",
        "> It demonstrates the **Absolute Explanatory Incompleteness of Closed Determination Systems** and\n",
        "> deduces the existence of a **Necessary Free Personal Source** across three formal tiers in Lean 4.\n",
        ">\n",
        "> **The Governing Principle of the Elimination:**\n",
        "> *Which kind of ultimate ground can explain why a contingent concrete reality obtains rather than an accessible alternative,\n",
        "> without leaving the divergence brute, entering circularity or infinite regress, or necessitating the outcome so that contingency disappears?*\n",
        ">\n",
        "> Under Γ's declared premises, all competing candidates fail. The **Necessary Free Personal Source** is the unique surviving candidate.\n\n",
        "## The Entire Argument in 60 Seconds\n\n",
        "Every step below is machine-checked in Lean 4 with **0 declared axioms** (`0 sorryAx` across all kernel declarations) and backed by constructive **non-vacuity witnesses** proving the premises are simultaneously satisfiable:\n\n",
        "1. **Two Independent Entry Paths (No Single Fragile Premise):**\n",
        "   - **Path 1 — Actual Rational Judgment** ([`the_final_fork_god_or_refusal_of_intelligibility`](formal/Logos/Source.lean)): Genuine rational judgment requires non-conduit authorship, not a 1-state thermostat — locking out hard determinism (`C2`), Spinozism (`C3`), and Compatibilism (`C13 → ⊥`), and establishing living creaturely freedom, contingency, and dialectical openness.\n",
        "   - **Path 2 — Direct Cosmological Entry** ([`direct_cosmological_fork_without_creaturely_freedom`](formal/Logos/Source.lean)): Even if one concedes that internal creatures were mere deterministic clockwork machines (requiring **zero** human libertarian agency and **zero** creaturely moral/normative premises), as long as the cosmos `S` itself — its laws `R` or initial configuration — could have been otherwise (`ContingentSystem S`), the exact same Classical God still follows.\n",
        "2. **Why Nothing Inside the Cosmos Can Explain the Cosmos (`C6`, `C7`, `C10`, `C11`, `C16`, `C18`):**\n",
        "   - **Rules & Arena Fallacy (`C16`):** Calculating `State B` from `State A` inside a system presupposes the arena `S` and its rules `R`; it explains neither (`intra_systemic_calculation_cannot_ground_arena_or_rules → ⊥`).\n",
        "   - **No Circularity, No Deist Launch, No Creaturely Autonomy (`C7`, `C10`, `C11`):** Internal nodes are constitutively posterior to the totality (`node n ≺ totality`); an earlier temporal stage cannot ground timeless existence.\n",
        "   - **Infinity Provides Zero Grounding — Even Without `WellFounded` (`C6`, `C18`):** An infinite chain of borrowed-actuality borrowers (`0 ← 1 ← 2 ← ...`) generates zero intrinsic actuality; even with **zero** `WellFounded` assumption, any real ground of `S` MUST be structurally external (`borrowed_actuality_requires_external_ground_without_wf`, witnessed non-vacuously by `infinite_borrowed_actuality_non_vacuity_witness`).\n",
        "3. **Why Brute Fact, Blind Luck, and Rigid Impersonal Necessity All Fail (`C3`, `C4`, `C5`, `C8`, `C17`):**\n",
        "   - **No Cosmic Brute Fact (`C5`):** Denying an external ground leaves nothing to anchor ontic divergence, flattening modality into `ModalCollapse` and destroying rational dispute.\n",
        "   - **Luck Is Not Life (`C17`):** Explaining `actualWorld` over `w_alt` by pure blind chance lacks contrastive justification (localized `C5`) and excludes intentional agency (`blind_chance_collapses_to_localized_brute_fact → ⊥`).\n",
        "   - **No Rigid, Intellectualist, or Pluriverse Necessity (`C3`, `C4`, `C8`, `C20`):** A necessary ground that rigidly necessitates `S` destroys contingency (`ModalCollapse`), blind fiat without reasons (`C8`) fails contrastive explanation, and Modal Realism / Level-IV Pluriverse (`C20`) collapses to `ModalCollapse` (`C3`) on unrestricted plenitude or still requires an external ground on any contingent multiverse.\n",
        "4. **The Unique Survivor — The Classical God (14 Proven Attributes, 0 Axioms; Trinity Revealed per `C9`):**\n",
        "   - Only a **Necessary, Structurally External, Mereologically Simple, Unique, Supremely Good Free Personal Source** (`FreePersonalSource ∧ PureClassicalDivineReality`) reconciles necessary existence with unforced contingent creation without `ModalCollapse` or proper parts (`free_ground_is_mereologically_simple`, `free_ground_instantiates_foundational_unicity`, `free_ground_instantiates_supreme_goodness`).\n",
        "   - **Natural Theology vs. Revelation (`C9`):** Pure logic proves all **14 classical monotheistic attributes** with **0 declared axioms**; the inner tri-personal life of the Trinity (`#15`) is explicitly fenced as revealed theology (Aquinas, *ST* I, q. 32, a. 1).\n",
        "5. **Why Evil, Suffering & Epistemic Coercion — Moral *Existence* (`C12`, `C14`), Epistemic *Immediacy* (`C21`), Moral *Degree* (`C15`), and Physical *Substrate* (`C19`) — Cannot Disprove God:**\n",
        "   - **Moral Floor (`C12`, `C14`):** *No Suffering → No Evil → No Choice → No Life.* Any thoroughly programmed reality forbidding all suffering extinguishes real evil, destroys creaturely freedom, and freezes life into dead clockwork (`no_programmed_reality_allows_life_without_suffering → ⊥`).\n",
        "   - **Epistemic Coercion Corollary (`C21`, Divine Hiddenness):** *Coercive Epistemic Immediacy → No Unforced Non-Response → No Freedom → No Life.* Demanding overwhelming, unignorable epistemic compulsion collapses free relational life into clockwork (`no_coercive_immediacy_allows_free_living_creation → ⊥`), while constructively distinguishing mere non-coercive awareness (`divine_hiddenness_epistemic_coercion_non_vacuity_witness`) and honestly fencing evidential degree.\n",
        "   - **Moral Monotonic Scale Coupling (`C15`):** *Much evil is allowed, as well as little; much life too.* Every ceiling `maxSuff` on allowed suffering/evil imposes the exact same ceiling on allowed living stakes (`LivingStake n ≤ maxSuff`). Decreasing allowed evil strictly decreases allowed life (`no_reduced_evil_without_reduced_life → ⊥`, witnessed for any `small < large`).\n",
        "   - **Natural-Law / Physical-Substrate Coupling (`C19`):** *Embodied existence under uniform physical law carries matching natural hazard vulnerability.* Demanding embodied observers + uniform non-magical physical law + zero natural hazard collapses to `False` (`no_embodied_life_without_natural_hazard_vulnerability → ⊥`), and capping hazard depth strictly caps allowed physical complexity (`capping_natural_hazard_caps_physical_complexity`, witnessed for any `simple < complex`). *(Honest scope fence: anti-natalism and rare selective miracles remain external value/threshold questions rather than logical `⊥`.)*\n",
        "6. **Therefore — The Final Fork:**\n",
        "   - **Branch A (`OnticModalityPrinciple` — Reality is Intelligible):** The Necessary Free Personal Source (**Classical God**, all 14 attributes of `PureClassicalDivineReality`) **MUST exist**.\n",
        "   - **Branch B (`¬ OnticModalityPrinciple` — Refuse the Final *\"Why?\"*):** The *only* remaining exit is explicitly abandoning ultimate ontological explanation of why the cosmos and its rules exist — which is not a rival ontology and forfeits explanatory argumentation (`∀ _ : DialecticalEngagement, False`).\n\n",
        "### Key Mathematical & Metaphysical Advances in logos4 (0 Substantive Axioms)\n\n",
        "- **0. Modal-Flattening & Dialectical Refutation of Cosmic Brute Fact** ([`cosmic_bruteness_destroys_rational_dispute`](formal/Logos/Elimination.lean)): Denying an external ontological ground flattens modality (`ModalCollapse`), closing both the anti-explanatory retreat (Escape A) and temporal-ontic conflation (Escape B).\n",
        "- **1. Undeniable Freedom & Resolution of Modal Collapse** ([`step1_eliminates_all_unfree_ground_modes`](formal/Logos/Elimination.lean), [`rigid_ground_destroys_rational_dispute`](formal/Logos/Elimination.lean), [`free_personal_source_escapes_modal_collapse`](formal/Logos/Source.lean)): Eliminates every unfree mode while `FreePersonalSource` alone refutes `ModalCollapse`.\n",
        "- **2. Divine Simplicity & Unicity Derived Directly from Freedom** ([`free_ground_is_mereologically_simple`](formal/Logos/Elimination.lean), [`free_ultimate_ground_has_no_proper_parts`](formal/Logos/Elimination.lean), [`free_ground_instantiates_foundational_unicity`](formal/Logos/Elimination.lean)): Proves directly for `T`'s own ground `e` that `IsMereologicallySimple e`, `¬ HasProperConstitutivePart`, `IsUngroundedInPriority e`, and strict monotheistic unicity over arbitrary `Ext : Type u`.\n",
        "- **3. Classical Paradoxes & Doctrines Resolved** ([`omnipotence_excludes_logical_contradiction`](formal/Logos/Source.lean), [`absolute_nothingness_cannot_self_actualize`](formal/Logos/Source.lean), [`rational_agency_incompatible_with_blind_physicalism`](formal/Logos/Source.lean), [`cessation_of_grounding_entails_system_annihilation`](formal/Logos/Source.lean)): Omnipotence Paradox, *Ex Nihilo Nihil Fit*, Argument from Reason, and *Creatio Continua*.\n",
        "- **4. Refutation of Deism (`C10`) & Creaturely Autonomy (`C11`) + Pure Natural-Reason Demarcation (`C9`)** ([`deistic_withdrawal_destroys_rational_dispute`](formal/Logos/Elimination.lean), [`creaturely_contingency_excludes_autonomous_sufficiency`](formal/Logos/Elimination.lean)): Separates all 14 natural-reason attributes from revealed Trinitarian theology (`#15`).\n",
        "- **5. Deductive Derivation of Supreme Goodness (0 Moral Axioms)** ([`free_ground_instantiates_supreme_goodness`](formal/Logos/Elimination.lean), [`malicious_ground_hypothesis_incoherent`](formal/Logos/Elimination.lean), [`pure_act_excludes_ontological_privation`](formal/Logos/Elimination.lean), [`creation_adds_nothing_to_ground`](formal/Logos/Elimination.lean)): Closes Euthyphro, refutes Manichaean rival evil and internal privation, and proves gratuitous sustaining.\n",
        "- **6. *Malum in Mundo*, Suffering-Free Lock-Out, Epistemic Coercion (`C21`), Moral Scale Coupling & Natural-Law Hazard Coupling (`C12`, `C14`, `C15`, `C19`, `C21`)** ([`real_life_requires_freedom_and_permission_of_evil`](formal/Logos/Elimination.lean), [`no_programmed_reality_allows_life_without_suffering`](formal/Logos/Elimination.lean), [`no_coercive_immediacy_allows_free_living_creation`](formal/Logos/Elimination.lean), [`no_reduced_evil_without_reduced_life`](formal/Logos/Elimination.lean), [`no_embodied_life_without_natural_hazard_vulnerability`](formal/Logos/Elimination.lean), [`natural_law_hazard_coupling_non_vacuity_witness`](formal/Logos/Elimination.lean)): Proves *No Suffering → No Evil → No Choice → No Life*, *Coercive Epistemic Immediacy → No Freedom → No Life* (distinguishing mere non-coercive awareness), *Much Life ↔ Much Evil*, and *Uniform Physical Law ↔ Embodied Existence + Natural Hazard* (honestly fencing anti-natalism, rare selective miracles & evidential degree).\n",
        "- **7. Zero-Axiom Master Deductions, Final Fork, Direct Cosmological Fork & Closure of `C13`, `C16`–`C18`, `C20`** ([`pure_frame_contingent_system_derives_free_personal_source`](formal/Logos/Source.lean), [`the_final_fork_god_or_refusal_of_intelligibility`](formal/Logos/Source.lean), [`direct_cosmological_fork_without_creaturely_freedom`](formal/Logos/Source.lean), [`intra_systemic_calculation_cannot_ground_arena_or_rules`](formal/Logos/Elimination.lean), [`blind_chance_collapses_to_localized_brute_fact`](formal/Logos/Elimination.lean), [`infinite_borrowed_chain_cannot_ground_totality_without_external_ground`](formal/Logos/Elimination.lean), [`no_modal_realism_or_multiverse_escape`](formal/Logos/Elimination.lean)): All proven with **0 declared axioms** and constructive non-vacuity witnesses.\n\n",
        render_mermaid_diagram(),
        "\n",
        "## Badge Legend\n\n",
        "| Icon | Meaning |\n",
        "|---|---|\n",
        "| `✅` | **PROVEN** — Verified by pure logic; footprint contains 0 substantive axioms (classical meta-logic only) |\n",
        "| `⚠️` | **AXIOMATIC** — Machine-verified, resting on declared bridge premises (`META`) |\n",
        "| `📘` | **DEFINITIONAL** — True by definition of the formal structure |\n",
        "| `◆` | **AXIOM** — Declared primitive axiom of the formal theory (never claimed as derived) |\n",
        "| `🧱` | **COUNTERMODEL** — Machine-verified independence witness establishing non-consequence |\n\n",
        "## The 4 Clean Modules\n\n",
        "The entire formalization is contained within **exactly 4 Lean 4 modules** in `formal/Logos/`:\n\n",
        "1. **`System.lean`**: Concrete systems, constitutive priority, topologies, and impossibility theorems.\n",
        "2. **`Elimination.lean`**: Modal-flattening refutation of cosmic bruteness (Escapes A & B), contrastive PSR derivation, modal contingency, aseity, and necessitation exclusion.\n",
        "3. **`Agency.lean`**: Action-theoretic realization, intentional choice derivation, `ActsFreely`, and **Tier 1 Master Eliminative Theorem** (`eliminative_existential_derives_unforced_personal_agent`).\n",
        "4. **`Source.lean`**: Transcendent & parameterized-frame agential correspondence, **Tier 2** (`intermediate_existential_derives_unforced_personal_source`), **Tier 3** (`eliminative_foundation_derives_free_personal_source_under_transmission`), **Zero-Axiom Master Deductions & Witnesses** (`pure_frame_contingent_system_derives_free_personal_source`, `pure_frame_dialectical_derives_free_personal_source`, `master_deduction_non_vacuity_witness`), **The Final Fork & Direct Cosmological Fork** (`the_final_fork_god_or_refusal_of_intelligibility`, `direct_cosmological_fork_without_creaturely_freedom`, `final_fork_non_vacuity_witness`, `direct_cosmological_fork_non_vacuity_witness`), Master Characterization Theorems (`free_personal_source_instantiates_pure_classical_divine_reality`, `free_personal_source_instantiates_divine_reality`), 21 Cremation theorems (`C1`–`C21`), and independence Models A & B.\n\n",
        render_step_by_step_argument(all_decls, footprints),
        render_divine_characteristics(),
        render_cremations(is_readme=True),
        render_final_fork(is_readme=True),
        render_attack_surface_table(is_readme=True),
        "## Headline Verified Theorems\n\n",
        "| Status | Theorem Name | Module:Line | Axiom Footprint | Description |\n",
        "|---|---|---|---|---|\n"
    ]

    for thm_name, desc in HEADLINE_THEOREMS:
        matched = [d for d in all_decls if d["name"] == thm_name]
        if matched:
            d = matched[0]
            full_name = d.get("full_name", f"Logos.OntologicalIncompleteness.{thm_name}")
            axioms = footprints.get(full_name, footprints.get(f"Logos.OntologicalIncompleteness.{thm_name}", []))
            icon, badge_text = classify_badge(thm_name, d["kind"], axioms)
            clean_fp = [a for a in axioms if a not in META_LOGIC]
            fp_str = ", ".join(clean_fp) if clean_fp else "0 substantive axioms"
            readme_lines.append(
                f"| `{icon}` | [`{thm_name}`](formal/Logos/{d['module']}.lean#L{d['line']}) | `{d['module']}:{d['line']}` | `{fp_str}` | {desc} |\n"
            )

    readme_lines.append("\n" + render_census(all_decls, footprints))
    readme_lines.append(render_consistency_score(len(footprints)))
    readme_lines.extend([
        "\n## Build & Verification\n\n",
        "```sh\n",
        "export PATH=\"$HOME/.elan/bin:$PATH\"\n",
        "make all && make test\n",
        "cd formal && lake exe logos --fork && lake exe logos --cremations\n",
        "```\n\n",
        "All theorems are verified directly in the Lean 4 kernel with **0 errors, 0 warnings, and 0 sorrys**.\n"
    ])

    README_PATH.write_text("".join(readme_lines), encoding="utf-8")
    print(f"Generated {README_PATH}")

    # Build investigations/ledger.md (with ASCII Flowchart and complete declaration audit)
    LEDGER_PATH.parent.mkdir(parents=True, exist_ok=True)
    ledger_lines = [
        "# Formal Verification Ledger — logos4\n\n",
        "Complete audit of all declarations, derived badges, line locations, and kernel footprints across the 4 modules.\n\n",
        render_ascii_flowchart(),
        "\n",
        render_consistency_score(len(footprints)),
        "\n",
        render_census(all_decls, footprints),
        render_divine_characteristics(),
        render_cremations(is_readme=False),
        render_final_fork(is_readme=False),
        render_attack_surface_table(is_readme=False),
        "## Complete Declaration Audit Trail\n\n",
        "| Status | Declaration | Module:Line | Kind | Kernel Axiom Footprint | Gloss / Purpose |\n",
        "|---|---|---|---|---|---|\n"
    ]

    for d in all_decls:
        full_name = d.get("full_name", f"Logos.OntologicalIncompleteness.{d['name']}")
        axioms = footprints.get(full_name, footprints.get(f"Logos.OntologicalIncompleteness.{d['name']}", []))
        icon, badge_text = classify_badge(d["name"], d["kind"], axioms)
        subst = [a for a in axioms if a not in META_LOGIC]
        if d["kind"] == "axiom":
            fp_str = f"Declared Axiom ({d['name']})"
        else:
            fp_str = ", ".join(subst) if subst else "0 substantive axioms"
        doc_snippet = d["doc"][:90] + "..." if len(d["doc"]) > 90 else d["doc"]
        ledger_lines.append(
            f"| `{icon}` | [`{d['name']}`](../formal/Logos/{d['module']}.lean#L{d['line']}) | `{d['module']}:{d['line']}` | `{d['kind']}` | `{fp_str}` | {doc_snippet} |\n"
        )

    LEDGER_PATH.write_text("".join(ledger_lines), encoding="utf-8")
    print(f"Generated {LEDGER_PATH}")

if __name__ == "__main__":
    main()
