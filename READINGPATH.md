# Reading and Auditing Path: $\Gamma$ / Logos 4

**A Guide for Analytic Metaphysicians, Mathematicians, and Logicians**

Welcome to **Logos 4**, a machine-checked, formal ontological deduction in the **Lean 4** kernel.
This document outlines the recommended sequence for reading, verifying, and auditing the repository.

---

## 1. Quick Navigation Matrix

Depending on your objective, follow one of these paths:

| Reader Profile | Recommended Starting Point | Primary Files | Approximate Time |
|---|---|---|---|
| **Executive / High-Level** | `README.md` | `README.md` | 5 minutes |
| **Interactive Terminal Auditor** | `lake exe logos` | `formal/Main.lean` | 2 minutes |
| **Analytic Philosopher / Theologian** | `investigations/` | `investigations/philosophical_foundations_free_personal_source.md` | 30 minutes |
| **Formal Logician / Lean 4 Specialist** | Unified Metatheorem & Modules | `OntologicalIncompletenessTheorem.lean` $\to$ `formal/Logos/*.lean` | 45 minutes |

---

## 2. Recommended Reading Sequence

### Step 1: The Canonical Argument Surface (`README.md`)
* **What it is:** The ~500-line, fully visible living deduction.
* **Key Focus Areas:**
  - The governing elimination question and thesis;
  - The native **Mermaid Architectural Flowchart**;
  - The **10-Step Deductive Chain** (plain English, skeptic objections, deductive replies, and formal anchors);
  - The **15 Derived Divine Characteristics** of `DivineReality`;
  - The **20 Canonical Cremations** of competing philosophies (C1–C20, including Compatibilist Clockwork `C13`, Suffering-Free Utopia `C14`, Capped-Evil Sandbox `C15`, Intra-Systemic Rule/Arena Fallacy `C16`, Blind Chance / Luck `C17`, Non-Well-Founded Infinite Borrowed-Actuality Regress `C18`, Natural-Evil / Magic-Physics Utopia `C19`, & Anti-Theistic Modal Realism / Multiverse / Pluriverse `C20`);
  - **Part IV — The Final Fork & Direct Cosmological Fork** (`the_final_fork_god_or_refusal_of_intelligibility`, `direct_cosmological_fork_without_creaturely_freedom`): why no rival ontology survives — even without assuming human libertarian freedom;
  - The **Headline Verified Theorems** table.

### Step 2: The Interactive Terminal Auditor (`make run` / `lake exe logos`)
* **What it is:** A fast, colorful CLI terminal visualizer built in pure Lean 4.
* **Usage:**
  ```sh
  cd formal && lake exe logos [OPTION]
  ```
  - `lake exe logos --steps` $\to$ Inspect only the 10 deductive steps;
  - `lake exe logos --attributes` $\to$ Inspect the 15 divine characteristics;
  - `lake exe logos --cremations` $\to$ Inspect the 20 philosophical cremations;
  - `lake exe logos --fork` $\to$ Inspect Part IV: The Final Fork (God vs. Refusal of Intelligibility);
  - `lake exe logos --check` $\to$ Fast quiet verification.

### Step 3: The Unified Master Metatheorems (`OntologicalIncompletenessTheorem.lean`)
* **What it is:** The top-level metatheorems in the repository root, explicitly separating **pure natural reason** (zero Trinitarian axioms) from **revealed Trinitarian integration**.
* **The Final Fork Master Metatheorem (0 Declared Axioms) & Concrete Thinker Non-Vacuity Witness:**
  ```lean
  theorem the_final_fork_master_metatheorem ... :
      (¬ MechanicallyForced M s M.actualWorld p ∧
       ¬ IsOneStateClockwork M s p ∧
       LibertarianFreeChoiceAt M s M.actualWorld p ∧
       RealCreaturelyFreedom S anchor.judgeNode ∧ RealLivingSystem S ∧
       EvilPermittedForCreature S AlignedWithOrder anchor.judgeNode ∧
       SufferingPermitted S SuffersAt) ∧
      ((OnticModalityPrinciple S ConstitutivePriority ∧
        ∃ T e, FreePersonalSource S T ∧ PureClassicalDivineReality F S T ∧ ...) ∨
       (¬ OnticModalityPrinciple S ConstitutivePriority ∧
        ∀ _ : DialecticalEngagement S ConstitutivePriority, False))

  theorem final_fork_master_non_vacuity_witness : ...
  theorem no_reduced_evil_without_reduced_life_metatheorem : ...
  theorem monotonic_life_evil_coupling_witness_metatheorem : ...
  ```
* **Zero-Axiom Pure Frame Master Metatheorem (`[propext, Classical.choice, Quot.sound]` ONLY) & Non-Vacuity Witness:**
  ```lean
  theorem pure_frame_ontological_incompleteness_master_metatheorem ... :
      ∃ (T : CandidateGround S) (e : T.ExtEntity),
        IsOnticGround T ∧ T.ground = GroundIdentity.external e ∧
        FreePersonalSource S T ∧ PureClassicalDivineReality F S T ∧
        DivineSimplicity S T ∧ FoundationalGroundUnicity S T ∧
        (∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S ConstitutivePriority T.ExtEntity n) ∧
        ... ∧
        (RealLivingSystem S → ∃ n_life : S.Node,
          RealCreaturelyFreedom S n_life ∧ EvilPermittedForCreature S AlignedWithOrder n_life) ∧
        ¬ ModalCollapse S ∧ ¬ DeisticWithdrawal S ConstitutivePriority

  theorem master_metatheorem_non_vacuity_witness : ...
  ```
* **Pure Natural-Reason Master Metatheorem (0 Trinitarian Axioms):**
  ```lean
  theorem natural_reason_ontological_incompleteness_master_metatheorem
      (S : ConcreteSystem.{0}) (T : CandidateGround S)
      (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
      (hDial : DialecticalEngagement S)
      (hModality : ContrastiveOnticModality S T)
      (hUnivPSR : UniversalOutcomePSR S (ConstitutivePriority S T))
      (hScope : MediatedExplanatoryScope S T (ConstitutivePriority S T))
      (hTrans : ExplanatoryTransmission S T (ConstitutivePriority S T))
      (hNatCorr : NaturalAgentialActionCorrespondence S T) :
      FreePersonalSource S T ∧ ClassicalDivineReality S T ∧ DivineSimplicity S T ∧
      (∀ (hNonDep : ∀ e' : T.Ground, GroundNonDependence S T e'), FoundationalGroundUnicity S T) ∧
      (∀ n : S.Node, ¬ CreaturelyAutonomousSufficiency S T n) ∧
      (¬ ModalCollapse S) ∧ (¬ DeisticWithdrawal S)
  ```
* **Integrated Master Metatheorem (Classical Monotheism + Revealed Trinity):**
  ```lean
  theorem ontological_incompleteness_master_metatheorem
      (S : ConcreteSystem.{0})
      (T : CandidateGround S)
      (hGrounds : T.GroundsConcreteActuality T.ground S.actualWorld)
      (hFPS : FreePersonalSource S T)
      (hCorr : TranscendentAgentialActionCorrespondence S T) :
      DivineReality S T ∧ (¬ ModalCollapse S)
  ```

### Step 4: The Four Clean Modules (`formal/Logos/`)
The mathematical engine is partitioned into exactly four cleanly factored Lean 4 modules:

1. **`System.lean` (Structural Foundations, Abstract Essence, ActionFrame & Revealed Boundary):**
   - Formalizes atemporal constitutive priority as a strict, well-founded partial order (`prior_irrefl`), parameterizes agency over axiom-free `ActionFrame` (`canonicalActionFrame`), and equips `CandidateGround` with an abstract ontological carrier `Essence : Type u`.
   - Refutes internal closed cycles (`closed_cycle_violates_ontological_priority`) and infinite regress (`infinite_regress_cannot_self_ground`).
   - Proves the existence of an internal boundary node (`closed_system_has_unexplained_boundary`) and strictly deduces that any ground of the totality must be structurally external (`candidate_ground_must_be_structurally_external`).
   - Explicitly demarcates the **Revealed Trinitarian Axiom Layer** (`DivineSubjectRole`, `three_divine_persons_exist_with_roles`) from pure natural reason (Aquinas, *ST* I, q. 32, a. 1).

2. **`Elimination.lean` (Brute-Fact, Rigid-Necessity, Deism & Creaturely Autonomy Refutation, Simplicity & Unicity):**
   - Proves that denying an external ontological ground flattens modality (`cosmic_bruteness_forces_modal_flattening`), locking all disputed verdicts (`cosmic_bruteness_destroys_rational_dispute`), closing both the abandonment of explanation (Escape A) and the conflation of intra-systemic temporality with ontology (Escape B, `ontic_condition_of_totality_must_be_external`), and deriving `GeneralContrastivePSR` (`modal_non_flattening_derives_contrastive_psr`).
   - Refutes **Deism** (`DeisticWithdrawal`, `deistic_withdrawal_destroys_rational_dispute` → `⊥ CONTRADICTION`): positing an earlier intra-systemic launch `n₀ : S.Node` without present external ontological sustaining mistakes intra-systemic time for timeless ontology and collapses immediately to `CosmicBruteFact S` → `ModalCollapse S` → `False`.
   - Excludes **Creaturely Autonomous Sufficiency** (`CreaturelyAutonomousSufficiency`, `creaturely_contingency_excludes_autonomous_sufficiency` → `⊥ CONTRADICTION`): contingent internal creatures depend constitutively on the Primary Ground (`candidate e ≺ node n`); lacking underived causal autonomy is *why* they are contingent rather than rival gods.
   - Proves that unfree rigid necessitation forces `ModalCollapse S` (`rigid_ground_destroys_rational_dispute`), derives `GeneralContrastivePSR` and `IsNecessary` without one-hop contrapositive/aseity premises (`ontic_modality_derives_contrastive_modality`, `ultimate_ground_derives_aseity`), deduces **Divine Simplicity (`DivineSimplicity`), Foundational Unicity (`FoundationalGroundUnicity`), and Supreme Goodness (`DivineSupremeGoodness`) directly from Step 1 + Freedom**, resolves ***Malum in Mundo*** (`forbidding_evil_destroys_creaturely_freedom`, `abolishing_freedom_abolishes_real_life`, `real_life_requires_freedom_and_permission_of_evil`, `dependent_creature_vs_ungrounded_ground_freedom_asymmetry`), locks out **Suffering-Free Living Utopias** (`forbidding_suffering_destroys_real_evil`, `forbidding_suffering_destroys_freedom_and_life`, `real_life_requires_freedom_evil_and_suffering_vulnerability`, `no_programmed_reality_allows_life_without_suffering` — *No Suffering → No Evil → No Choice → No Life*), and proves **Monotonic Life–Evil/Suffering Scale Coupling** (`living_scope_contained_in_allowed_evil_scope`, `capping_suffering_caps_allowed_evil_and_life`, `much_life_permits_both_little_and_much_evil`, `no_reduced_evil_without_reduced_life`, `monotonic_life_evil_coupling_non_vacuity_witness` — *much evil is allowed as well as little, because much life is allowed as well as little; decreasing allowed evil strictly decreases allowed life*).

   - Locks out **Local Empiricism / Intra-Systemic Rule & Arena Fallacy (`C16`)** (`IntraSystemicTransitionCalculus`, `intra_systemic_calculation_cannot_ground_arena_or_rules`, `intra_systemic_empiricism_forces_external_ground_or_refusal`, `intra_systemic_transition_non_vacuity_witness`), **Blind Chance / Stochastic "Luck" (`C17`)** (`BlindChanceSelection`, `blind_chance_violates_contrastive_explanation`, `blind_chance_is_not_free_personal_life`, `blind_chance_collapses_to_localized_brute_fact`), **Non-Well-Founded Infinite Borrowed-Actuality Regress (`C18`)** (`InfiniteBorrowedActualityChain`, `borrowed_actuality_requires_external_ground_without_wf`, `infinite_borrowed_chain_cannot_ground_totality_without_external_ground`, `infinite_borrowed_actuality_non_vacuity_witness` — proving infinity of borrowers never generates a lender with **zero** `WellFounded` assumption), **Natural-Evil / Magic-Physics Embodied Utopias (`C19`)** (`NaturalEvilFreeEmbodiedUtopiaProgram`, `no_embodied_life_without_natural_hazard_vulnerability`, `embodied_existence_or_non_existence_fork`, `capping_natural_hazard_caps_physical_complexity`, `natural_law_hazard_coupling_non_vacuity_witness` — honestly fencing anti-natalism and rare selective miracles), and **Anti-Theistic Modal Realism / Multiverse / Mathematical Pluriverse (`C20`)** (`UnrestrictedModalPlenitude`, `unrestricted_modal_realism_collapses_to_rigid_necessitarianism`, `plenitude_of_contraries_excludes_contrastive_selection`, `selective_multiverse_requires_external_ground`, `no_modal_realism_or_multiverse_escape`, `multiverse_pluriverse_dilemma_fork`, `multiverse_dilemma_non_vacuity_witness` — honestly fencing contingent physical multiverses as physics).

3. **`Agency.lean` (Action Theory, Zero-Axiom Frame Correspondence, Tier 1 & Step 2 Master Bridge):**
   - Connects modal contrast with intentional action theory (`SelectsIntentionally`) and derives libertarian freedom (`agential_freedom_derived` deriving `ActsFreely S T`).
   - Provides both **`FrameAgentialActionCorrespondence`** (0 declared axioms over `ActionFrame`) and **`NaturalAgentialActionCorrespondence`** (0 Trinitarian axioms).
   - Proves the **Tier 1 Master Eliminative Theorem** (`eliminative_existential_derives_unforced_personal_agent`) and the **Step 2 Master Bridge** (`dialectical_engagement_forces_unforced_simple_ground`).

4. **`Source.lean` (Transmission, Zero-Axiom Master Deductions, Final & Direct Cosmological Forks, Non-Vacuity Witnesses, and the 20 Cremations):**
   - Formalizes explanatory transmission (`ExplanatoryTransmission`), proves the **Direct Cosmological Zero-Axiom Master Deduction** (`pure_frame_contingent_system_derives_free_personal_source` — requiring zero human libertarian agency), the **Zero-Axiom Pure Frame Master Deduction** (`pure_frame_dialectical_derives_free_personal_source`), **The Final Fork** (`the_final_fork_god_or_refusal_of_intelligibility`), **The Direct Cosmological Fork** (`direct_cosmological_fork_without_creaturely_freedom`), and **Concrete Non-Vacuity Witnesses** (`master_deduction_non_vacuity_witness`, `final_fork_non_vacuity_witness`, `direct_cosmological_fork_non_vacuity_witness`), alongside `natural_reason_dialectical_derives_free_personal_source` and the Trinitarian-integrated Tier 2 & Tier 3 theorems.
   - Proves **`free_personal_source_instantiates_pure_classical_divine_reality`** (0 declared axioms) and **`free_personal_source_instantiates_classical_divine_reality`** (0 Trinitarian axioms) alongside **`free_personal_source_instantiates_divine_reality`**.
   - Proves the **20 Canonical Cremations**: 19 deductive collapses/contradictions (including **C12: Evil-Incompatibilism**, **C13: Compatibilist Clockwork Rationality** `cremation_c13_compatibilist_clockwork` → `⊥ CONTRADICTION`, **C14: Suffering-Free Living Reality Utopia** `cremation_c14_suffering_free_utopia` → `⊥ CONTRADICTION`, **C15: Capped-Evil / Padded-Sandbox Utopia** `cremation_c15_capped_evil_utopia` → `⊥ CONTRADICTION`, **C16: Intra-Systemic Rule/Arena Fallacy** `cremation_c16_intra_systemic_explanation_fallacy` → `⊥ CONTRADICTION`, **C17: Blind Chance / Luck** `cremation_c17_blind_chance_luck` → `⊥ CONTRADICTION`, **C18: Infinite Borrowed-Actuality Regress Without WellFounded** `cremation_c18_infinite_borrowed_actuality` → `⊥ CONTRADICTION`, **C19: Natural-Evil / Magic-Physics Embodied Utopia** `cremation_c19_natural_evil_magic_utopia` → `⊥ CONTRADICTION`, and **C20: Modal Realism / Multiverse / Mathematical Pluriverse** `cremation_c20_modal_realism_multiverse_pluriverse` → `⊥ CONTRADICTION`) and 1 revealed / sort boundary (`◆ REVEALED / SORT BOUND` — Monolithic Unitarianism, since the Trinity is revealed rather than deduced by pure logic).
   - Substantively proves the resolution of the Omnipotence Paradox (`omnipotence_excludes_logical_contradiction` via `ActsFreely` + `SovereignChoiceEfficacy`), *Ex Nihilo Nihil Fit* (`absolute_nothingness_cannot_self_actualize` via priority irreflexivity + Step 1), the Argument from Reason, and *Creatio Continua* (`cessation_of_grounding_entails_system_annihilation` directly from Step 1 + `DeisticWithdrawal` without assuming `SystemGroundedBy`).

### Step 5: Philosophical Treatises (`investigations/`)
For deep philosophical analysis:
- `philosophical_foundations_free_personal_source.md`: Comprehensive 1,200-line analytical treatise.
- `comparative_divine_attributes_audit.md`: Systematic comparative audit of the 40 classical attributes from $\Gamma$.
- `trinitarian_plurality_and_divine_goodness.md`: Deep exploration of Aquinas vs. Richard of St. Victor on divine goodness and hypostatic plurality.
- `ledger.md`: Authoritative declaration-by-declaration audit trail with full ASCII flowchart.

---

## 3. How to Verify and Audit the Codebase

From the root of `logos4`:

```sh
# Full build, consistency check, footprint audit, and ledger generation:
make all

# Run automated regression test suite:
make test

# Launch the interactive terminal auditor:
make run

# Clean build cache and temporary artifacts:
make clean
```

All theorems are verified directly by the **Lean 4 kernel with 0 errors, 0 warnings, and 0 sorrys**.
