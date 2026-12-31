module

public import OAI.NumberTheory.Langlands.CForm.Chip
public import OAI.NumberTheory.Langlands.CellOps

/-!
# Local specialization of a ramp; criterion for restriction

Say an output is striped, given starting point, levels and height,
if it is the join of the chips prescribed by those levels.
If the positive levels are contained in a generic cut, restriction is again striped.

This also verifies the criterion for the local restriction conclusion
of the blade and boundary comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open scoped Ac ENNReal
open EBT CForm

variable [GenericKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {P Q R : FG C}

/-- Levels (fractions of ramp height). -/
abbrev zones := Set.Ioc (0:ℝ) 1

/-- Join of level chips, at a given starting point. -/
structure Stripes (u : ℝ → Sb P) (t : ℝ) (o x : CForm P) : Prop where
  height : 0 ≤ t
  anti : AntitoneOn u (Set.Icc 0 1)
  test : ∀ y, x ≤ y ↔ ∀ s ∈ zones, chip o (u s) (s*t) ≤ y

namespace Stripes

open Geometry.Langlands

variable {u : ℝ → Sb P} {t : ℝ} {o x : CForm P}

lemma unique (b : Stripes u t o x) {x'} (b' : Stripes u t o x') : x = x' :=
  eq_of_forall_ge_iff fun y ↦ by rw [b.test, b'.test]

lemma layer (b : Stripes u t o x) (s) (hs : s ∈ zones) :
    chip o (u s) (s*t) ≤ x := (b.test _).mp le_rfl s hs

lemma lower (b : Stripes u t o x) : o ≤ x :=
  (le_chip ..).trans (b.layer 1 ⟨one_pos, le_rfl⟩)

lemma upper (b : Stripes u t o x) : x ≤ eshift o t := by
  rw [b.test]
  intro s hs
  rw [chip_le]
  exact ⟨(eshift_zero o).ge.trans (eshift_mono le_rfl b.height),
    mono_restrict _ (eshift_mono le_rfl (mul_le_of_le_one_left b.height hs.2))⟩

lemma projected (b : Stripes u t o x) {p : Mor P R} (hp : p.Epic)
    (h : ∀ s ∈ zones, u s ≤ p.ker) : project hp x = project hp o := by
  refine le_antisymm ((project_le hp).mpr ?_) (mono_project hp b.lower)
  apply And.right ∘ (le_pull (x := x)).mp
  rw [b.test]
  intro s hs
  have z : (u s).incl ≫ₐ p = 0 := by
    rw [← Mor.range_le_ker_iff, Sb.range_incl]
    exact h s hs
  rw [le_pull]
  refine ⟨b.layer s hs, ?_⟩
  rw [chip, integral_from_push, z, ← project_le hp]
  exact ⟨integral_zero .., le_rfl⟩

private lemma layer_iff {i : Mor Q P} (hi : i.Monic)
    {w : Sb P} (h : w ≤ i.range) (d : ℝ) :
    chip o w d ≤ x ↔ o ≤ x ∧ chip (restrict hi o) (i.pull w) d ≤ restrict hi x := by
  let a := i.pull w
  have e : (a.incl ≫ₐ i).range = w := by
    rw [Mor.range_seq, Sb.range_incl, Mor.push_pull, inf_eq_left.mpr h]
  change _ ↔ _ ∧ chip _ a _ ≤ _
  rw [← e, chip_range _ (a.incl_monic.seq hi), push_le,
    ← le_restrict (a.incl_monic.seq hi), and_comm, chip_le,
    restrict_eshift, restrict_seq, restrict_seq]
  exact and_congr_right fun k ↦ (and_iff_right (mono_restrict hi k)).symm

lemma restricted (b : Stripes u t o x) {i : Mor Q P} (hi : i.Monic)
    (h : ∀ s ∈ zones, u s ≤ i.range) :
    Stripes (fun s => i.pull (u s)) t (restrict hi o) (restrict hi x) := by
  have lower (s) (hs : s ∈ zones) :=
    ((layer_iff hi (h s hs) _).mp (b.layer s hs)).2
  refine ⟨b.height, fun _ hs _ ht le ↦ i.pull_mono (b.anti hs ht le),
    fun y ↦ ⟨fun k s hs => (lower s hs).trans k, fun ky => ?_⟩⟩
  -- An upper bound. Trim below restricted x.
  let z := restrict hi x ⊓ y
  have hz (s) (hs : s ∈ zones) : chip (restrict hi o) (i.pull (u s)) (s*t) ≤ z :=
    le_inf (lower s hs) (ky s hs)
  have base : restrict hi o ≤ z := (le_chip ..).trans (hz 1 ⟨one_pos, le_rfl⟩)
  -- Push still an upper bound, now over the original levels.
  have big : x ≤ push i z o := by
    rw [b.test]
    intro s hs
    rw [layer_iff hi (h s hs), le_restrict]
    exact ⟨le_push .., (integral_push i z o).mono (hz s hs) le_rfl⟩
  -- So z gained no gap over restricted origin.
  have small : egap (restrict hi x) (restrict hi o) ≤ egap z (restrict hi o) := by
    calc
      _ ≤ egap x o := egap_restrict ..
      _ ≤ egap (push i z o) (push i (restrict hi o) o) :=
        egap_mono big (push_le.mpr ⟨(le_restrict hi).mp le_rfl, le_rfl⟩)
      _ ≤ _ := by simpa using egap_push i z (restrict hi o) o o
  have fin : egap z (restrict hi o) < ∞ := by
    apply lt_of_le_of_lt ((egap_mono inf_le_left le_rfl).trans
      ((egap_restrict hi x o).trans (egap_mono b.upper le_rfl)))
    rw [egap_orbit]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  apply le_trans (b := z) _ inf_le_right
  rw [← egap_zero]
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right fin.ne).mp
    (by rw [zero_add, ← egap_chain base inf_le_left]; exact small))

lemma head (b : Stripes u t o x) {s} (hs : s ∈ zones) : u s ≤ u 0 :=
  b.anti ⟨le_rfl,zero_le_one⟩ (Set.Ioc_subset_Icc_self hs) hs.1.le

/-- Restriction preserves stripes; criterion holds. -/
lemma criterion {L : LForm P} {c : L.Cell} (b : Stripes u t (Finish.mk L) c.val)
    {i : Mor Q P} {p : Mor P R} (a : ShortExactA i p)
    (h : u 0 ≤ i.range) :
    0 ≤ c ∧ LForm.Cell.project a.epic c = 0 ∧
    Stripes (fun s => i.pull (u s)) t (Finish.mk (L.restrict a.monic))
      (LForm.Cell.restrict a.monic c).val := by
  have r (s) (hs : s ∈ zones) : u s ≤ i.range := (b.head hs).trans h
  refine ⟨b.lower, EBT.Cell.ext ((b.projected a.epic
    (fun s hs => (r s hs).trans a.exact.range.le)).trans (project_mk ..)), ?_⟩
  rw [LForm.Cell.val_restrict, ← restrict_mk]
  exact b.restricted a.monic r

end Stripes
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
