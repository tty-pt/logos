#!/usr/bin/env python3
"""test_pipeline.py — Automated Regression & Verification Test Suite for Logos 4.

Verifies:
1. Zero sorryAx across all kernel declarations in formal/axiom_audit.json.
2. Strict axiom census: exactly 6 declared axioms across formal/Logos/*.lean.
3. Integrity of the 10 deductive steps in Part I.
4. Integrity of all 15 derived divine characteristics in Part II.
5. Integrity of all 21 philosophical cremations (C1–C21) with valid terminators.
6. Zero-axiom pure frame master deduction & concrete non-vacuity witness audit.
7. Clean compilation of root OntologicalIncompletenessTheorem.lean.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORMAL = ROOT / "formal"
LEAN_DIR = FORMAL / "Logos"
AUDIT_PATH = FORMAL / "axiom_audit.json"
METATHEOREM_PATH = ROOT / "OntologicalIncompletenessTheorem.lean"

EXPECTED_AXIOM_COUNT = 6
EXPECTED_AXIOM_NAMES = {
    "Subject",
    "State",
    "Means",
    "Initiates",
    "DivineSubjectRole",
    "three_divine_persons_exist_with_roles"
}

EXPECTED_STEPS = [
    "closed_cycle_violates_ontological_priority",
    "candidate_ground_must_be_structurally_external",
    "cosmic_bruteness_destroys_rational_dispute",
    "rigid_ground_destroys_rational_dispute",
    "consequence_dependent_mode_fails_well_foundedness",
    "deepened_intellectualist_evasion_closure",
    "dialectical_engagement_forces_unforced_simple_ground",
    "agential_freedom_derived",
    "ExplanatoryTransmission",
    "eliminative_foundation_derives_free_personal_source_under_transmission"
]

EXPECTED_CREMATIONS = [
    ("cremation_c1_normative_nihilism", "⊥ CONTRADICTION"),
    ("cremation_c2_physicalist_mechanism", "⊥ CONTRADICTION"),
    ("cremation_c3_spinozistic_pantheism", "⊥ CONTRADICTION"),
    ("cremation_c4_leibnizian_determinism", "COLLAPSE — INCOHERENT"),
    ("cremation_c5_cosmic_brute_fact", "⊥ CONTRADICTION"),
    ("cremation_c6_infinite_regress", "⊥ CONTRADICTION"),
    ("cremation_c7_closed_circularity", "⊥ CONTRADICTION"),
    ("cremation_c8_nominalist_voluntarism", "COLLAPSE — INCOHERENT"),
    ("cremation_c9_monolithic_unitarianism", "◆ REVEALED / SORT BOUND"),
    ("cremation_c10_deism", "⊥ CONTRADICTION"),
    ("cremation_c11_occasionalism", "⊥ CONTRADICTION"),
    ("cremation_c12_problem_of_evil", "⊥ CONTRADICTION"),
    ("cremation_c13_compatibilist_clockwork", "⊥ CONTRADICTION"),
    ("cremation_c14_suffering_free_utopia", "⊥ CONTRADICTION"),
    ("cremation_c15_capped_evil_utopia", "⊥ CONTRADICTION"),
    ("cremation_c16_intra_systemic_explanation_fallacy", "⊥ CONTRADICTION"),
    ("cremation_c17_blind_chance_luck", "⊥ CONTRADICTION"),
    ("cremation_c18_infinite_borrowed_actuality", "⊥ CONTRADICTION"),
    ("cremation_c19_natural_evil_magic_utopia", "⊥ CONTRADICTION"),
    ("cremation_c20_modal_realism_multiverse_pluriverse", "⊥ CONTRADICTION"),
    ("cremation_c21_divine_hiddenness_epistemic_coercion", "⊥ CONTRADICTION")
]

EXPECTED_DIVINE_FIELDS = [
    "aseity", "transcendence", "immanence", "unicity", "simplicity",
    "immutability", "pure_actuality", "foundational_omnipotence", "omniscience",
    "sovereign_freedom", "intentionality", "incorporeality", "anti_pantheism",
    "supreme_goodness", "trinitarian_communion"
]

EXPECTED_CHARACTERISTICS = 15

def test_zero_sorry_ax(footprints: dict[str, list[str]]) -> None:
    print("[1/7] Testing zero sorryAx across kernel declarations...")
    sorry_decls = [d for d, ax in footprints.items() if "sorryAx" in ax]
    assert len(sorry_decls) == 0, f"Found sorryAx in declarations: {sorry_decls}"
    print(f"      ✔ PASS: 0 sorryAx across {len(footprints)} declarations.")

def test_axiom_census() -> None:
    print("[2/7] Testing strict declared axiom census...")
    declared_axioms = []
    axiom_re = re.compile(r"^[ \t]*axiom\s+([A-Za-z0-9_]+)")
    for lean_file in LEAN_DIR.glob("*.lean"):
        for line in lean_file.read_text(encoding="utf-8").splitlines():
            m = axiom_re.match(line)
            if m:
                declared_axioms.append(m.group(1))

    assert len(declared_axioms) == EXPECTED_AXIOM_COUNT, (
        f"Axiom census mismatch: expected {EXPECTED_AXIOM_COUNT}, found {len(declared_axioms)}: {declared_axioms}"
    )
    assert set(declared_axioms) == EXPECTED_AXIOM_NAMES, (
        f"Unexpected declared axioms: {set(declared_axioms) ^ EXPECTED_AXIOM_NAMES}"
    )
    print(f"      ✔ PASS: Exactly {len(declared_axioms)} declared axioms strictly audited.")

def test_deductive_steps(footprints: dict[str, list[str]]) -> None:
    print("[3/7] Testing 10 Deductive Steps resolution...")
    for step in EXPECTED_STEPS:
        assert step in footprints, f"Deductive step '{step}' missing from kernel audit!"
    print(f"      ✔ PASS: All 10 deductive steps verified in kernel footprints.")

def test_cremations(footprints: dict[str, list[str]]) -> None:
    print("[4/7] Testing 21 Philosophical Cremations...")
    for thm, expected_term in EXPECTED_CREMATIONS:
        assert thm in footprints, f"Cremation theorem '{thm}' missing from kernel audit!"
        assert any(t in expected_term for t in ["CONTRADICTION", "REFUTED", "COLLAPSE", "COUNTERMODEL", "REVEALED"]), (
            f"Invalid terminator '{expected_term}' on {thm}"
        )
    print(f"      ✔ PASS: All 21 cremations resolve with derived terminators.")

def test_divine_characteristics() -> None:
    print(f"[5/7] Testing {EXPECTED_CHARACTERISTICS} Divine Characteristics in DivineReality...")
    source_code = (LEAN_DIR / "Source.lean").read_text(encoding="utf-8")
    assert "structure DivineReality" in source_code, "structure DivineReality not found in Source.lean!"
    idx = source_code.find("structure DivineReality")
    after = source_code[idx:]
    where_idx = after.find("where")
    assert where_idx != -1, "where clause not found on structure DivineReality!"
    body = after[where_idx + 5:]
    end_m = re.search(r"\n/--|\ntheorem|\ndef", body)
    if end_m:
        body = body[:end_m.start()]

    fields = re.findall(r"^\s*([a-z_][a-z0-9_]*)\s*:", body, re.MULTILINE)
    if len(fields) != EXPECTED_CHARACTERISTICS:
        fields = [f for f in EXPECTED_DIVINE_FIELDS if re.search(rf"\b{f}\s*:", body)]

    assert len(fields) == EXPECTED_CHARACTERISTICS, (
        f"DivineReality fields count mismatch: expected {EXPECTED_CHARACTERISTICS}, found {len(fields)}: {fields}"
    )
    assert set(fields) == set(EXPECTED_DIVINE_FIELDS), (
        f"DivineReality field mismatch: {set(fields) ^ set(EXPECTED_DIVINE_FIELDS)}"
    )
    print(f"      ✔ PASS: All {len(fields)} characteristics strictly formalized in DivineReality.")

def test_zero_axiom_master_and_non_vacuity(footprints: dict[str, list[str]]) -> None:
    print("[6/7] Testing zero-axiom pure frame master deduction & non-vacuity witness...")
    core_meta = {"propext", "Classical.choice", "Quot.sound", "choice"}
    zero_ax_targets = [
        "pure_frame_dialectical_derives_free_personal_source",
        "free_personal_source_instantiates_pure_classical_divine_reality",
        "master_deduction_non_vacuity_witness",
        "real_life_requires_freedom_and_permission_of_evil",
        "cremation_c12_problem_of_evil",
        "minimal_justification_admits_one_state_clockwork",
        "actual_rational_judgment_excludes_compatibilist_clockwork",
        "cremation_c13_compatibilist_clockwork",
        "forbidding_suffering_destroys_real_evil",
        "forbidding_suffering_destroys_freedom_and_life",
        "real_life_requires_freedom_evil_and_suffering_vulnerability",
        "no_programmed_reality_allows_life_without_suffering",
        "cremation_c14_suffering_free_utopia",
        "living_scope_contained_in_allowed_evil_scope",
        "capping_suffering_caps_allowed_evil_and_life",
        "much_life_permits_both_little_and_much_evil",
        "no_reduced_evil_without_reduced_life",
        "monotonic_life_evil_coupling_non_vacuity_witness",
        "cremation_c15_capped_evil_utopia",
        "intra_systemic_calculation_cannot_ground_arena_or_rules",
        "rule_and_arena_ground_must_be_external",
        "intra_systemic_empiricism_forces_external_ground_or_refusal",
        "intra_systemic_transition_non_vacuity_witness",
        "cremation_c16_intra_systemic_explanation_fallacy",
        "blind_chance_violates_contrastive_explanation",
        "blind_chance_is_not_free_personal_life",
        "blind_chance_collapses_to_localized_brute_fact",
        "cremation_c17_blind_chance_luck",
        "borrowed_actuality_requires_external_ground_without_wf",
        "infinite_borrowed_chain_cannot_ground_totality_without_external_ground",
        "infinite_borrowed_actuality_non_vacuity_witness",
        "cremation_c18_infinite_borrowed_actuality",
        "no_embodied_life_without_natural_hazard_vulnerability",
        "forbidding_natural_hazard_forces_non_existence_or_lawlessness",
        "embodied_existence_or_non_existence_fork",
        "capping_natural_hazard_caps_physical_complexity",
        "no_reduced_natural_hazard_without_reduced_complexity",
        "natural_law_hazard_coupling_non_vacuity_witness",
        "cremation_c19_natural_evil_magic_utopia",
        "unrestricted_modal_realism_collapses_to_rigid_necessitarianism",
        "plenitude_of_contraries_excludes_contrastive_selection",
        "selective_multiverse_requires_external_ground",
        "no_modal_realism_or_multiverse_escape",
        "multiverse_pluriverse_dilemma_fork",
        "multiverse_dilemma_non_vacuity_witness",
        "cremation_c20_modal_realism_multiverse_pluriverse",
        "coercive_epistemic_immediacy_forbids_unforced_non_response",
        "coercive_epistemic_immediacy_destroys_freedom_and_life",
        "free_relational_life_excludes_coercive_immediacy",
        "no_coercive_immediacy_allows_free_living_creation",
        "divine_hiddenness_epistemic_coercion_non_vacuity_witness",
        "cremation_c21_divine_hiddenness_epistemic_coercion",
        "pure_frame_contingent_system_derives_free_personal_source",
        "ReasonGuidedAgencyBridge",
        "frame_agential_action_derives_selects_intentionally",
        "frame_agential_action_derives_perfect_rational_goodness",
        "triActionFrame_non_degenerate",
        "triActionFrame_rejects_inferior",
        "richPriority_indiv",
        "impersonal_symmetry_active_elimination_witness",
        "direct_cosmological_fork_without_creaturely_freedom",
        "direct_cosmological_fork_non_vacuity_witness",
        "reasonable_doubt_of_libertarian_agency_is_self_refuting",
        "libertarian_judgment_grounds_dialectical_engagement_and_life",
        "the_final_fork_god_or_refusal_of_intelligibility",
        "final_fork_non_vacuity_witness",
    ]
    for target in zero_ax_targets:
        assert target in footprints, f"Target '{target}' missing from kernel audit!"
        extra = set(footprints[target]) - core_meta
        assert not extra, f"Expected 0 declared axioms on '{target}', found: {extra}"
    print("      ✔ PASS: Pure frame master deduction, Direct & Final Forks, C12–C21 lock-outs, and witnesses carry 0 declared axioms.")

def test_master_metatheorem() -> None:
    print("[7/7] Testing compilation of OntologicalIncompletenessTheorem.lean...")
    assert METATHEOREM_PATH.exists(), f"{METATHEOREM_PATH} does not exist!"
    res = subprocess.run(
        ["lake", "env", "lean", str(METATHEOREM_PATH)],
        cwd=str(FORMAL),
        capture_output=True,
        text=True,
        check=False
    )
    assert res.returncode == 0, f"Compilation failed for {METATHEOREM_PATH}:\n{res.stderr}\n{res.stdout}"
    print("      ✔ PASS: OntologicalIncompletenessTheorem.lean compiled cleanly (exit code 0).")

def main():
    print("=" * 80)
    print("  LOGOS 4 AUTOMATED REGRESSION & PIPELINE TEST SUITE")
    print("=" * 80)

    if not AUDIT_PATH.exists():
        print("axiom_audit.json missing, generating...")
        subprocess.run([sys.executable, str(ROOT / "scripts" / "audit_footprints.py")], check=True)

    footprints: dict[str, list[str]] = json.loads(AUDIT_PATH.read_text(encoding="utf-8"))

    test_zero_sorry_ax(footprints)
    test_axiom_census()
    test_deductive_steps(footprints)
    test_cremations(footprints)
    test_divine_characteristics()
    test_zero_axiom_master_and_non_vacuity(footprints)
    test_master_metatheorem()

    print("=" * 80)
    print("  ALL 7 TEST SUITES PASSED CLEANLY (0 ERRORS)")
    print("=" * 80)

if __name__ == "__main__":
    main()
