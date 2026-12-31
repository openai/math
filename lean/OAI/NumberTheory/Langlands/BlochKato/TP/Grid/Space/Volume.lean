module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Kernel

/-!
# Width products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

namespace Space

variable [PartialOrder S] [Turn S] (s : Space P S)

def frameFactor (d : Twist P S) (U : Finset ℕ) (i : ℕ) : ℝ :=
  (if i ∈ U then 1 else max (s.bed.w d i) 0) / s.bed.b i

/-- Remaining volume after factoring off widths at `U`. -/
def frame (d : Twist P S) (U : Finset ℕ) : ℝ :=
  ∏ᶠ i, s.frameFactor d U i

variable {s} {d e : Twist P S} {U : Finset ℕ} {x y : ℕ}

theorem frame_empty : s.frame d ∅ = s.vol d := by simp [frame, frameFactor, vol]

theorem frame_eq (h : ∀ i ∉ U, s.bed.w d i = s.bed.w e i) :
    s.frame d U = s.frame e U := by
  apply finprod_congr
  intro i
  by_cases hi : i ∈ U
  · simp [frameFactor, hi]
  simp [frameFactor, hi, h i hi]

theorem vol_eq (h : ∀ i, s.bed.w d i = s.bed.w e i) : s.vol d = s.vol e := by
  simp [vol, h]

variable [Lattice P]

namespace OK

variable (ok : s.OK)
include ok

theorem frameFactor_nonneg (d : Twist P S) (U : Finset ℕ) (i : ℕ) : 0 ≤ s.frameFactor d U i :=
  div_nonneg (ite_nonneg zero_le_one (le_max_right ..)) (ok.pos _).le

theorem frame_nonneg (d : Twist P S) (U : Finset ℕ) : 0 ≤ s.frame d U :=
  finprod_nonneg (ok.frameFactor_nonneg _ _)

theorem vol_nonneg (d : Twist P S) : 0 ≤ s.vol d := by
  rw [← frame_empty]
  exact ok.frame_nonneg _ _

theorem frame_fin (d : Twist P S) (U : Finset ℕ) :
    HasFiniteMulSupport (s.frameFactor d U) := by
  refine (U ∪ d.axes).finite_toSet.subset fun i hi ↦ ?_
  contrapose! hi
  simp only [Finset.mem_coe, Finset.mem_union, not_or] at hi
  simp [frameFactor, Bed.w, hi.1, s.bed.shift_of_notMem hi.2, (ok.pos i).le, (ok.pos i).ne']

theorem frame_le (h : ∀ i ∉ U, s.bed.w d i ≤ s.bed.w e i) :
    s.frame d U ≤ s.frame e U := by
  refine finprod_le_finprod₀ (ok.frame_fin ..) (ok.frameFactor_nonneg _ _) (ok.frame_fin ..)
    (fun i ↦ div_le_div_of_nonneg_right ?_ (ok.pos i).le)
  split
  · exact le_rfl
  · exact max_le_max (h i ‹_›) le_rfl

theorem vol_le (h : ∀ i, s.bed.w d i ≤ s.bed.w e i) : s.vol d ≤ s.vol e := by
  rw [← frame_empty, ← frame_empty]
  exact ok.frame_le fun i _ ↦ h i

theorem vol_mono : Monotone s.vol := fun _ _ h ↦ ok.vol_le (ok.bed.w_mono h)

theorem peel (hd : 0 ≤ s.bed.w d x) (hx : x ∉ U) :
    s.frame d U = s.bed.w d x * s.frame d (insert x U) := by
  let p (i) := if i = x then s.bed.w d x else 1
  have hp : HasFiniteMulSupport p := by
    refine (Set.finite_singleton x).subset fun i hi ↦ ?_
    contrapose! hi
    simp [p, show i ≠ x from hi]
  have he : finprod p = s.bed.w d x := by
    rw [finprod_eq_single p x (by intro i hi; simp [p, hi])]
    simp [p]
  rw [← he, frame, frame, ← finprod_mul_distrib hp (ok.frame_fin ..)]
  apply finprod_congr
  intro i
  by_cases hi : i = x
  · simp [frameFactor, hi, hx, hd, p, div_eq_mul_inv]
  simp [frameFactor, hi, p]

theorem peel_vol (hd : s.High d) (x : ℕ) :
    s.vol d = s.bed.w d x * s.frame d {x} := by
  rw [← frame_empty]
  exact ok.peel (hd.2 x) (by simp)

theorem peel_pair (hd : s.High d) (h : x ≠ y) :
    s.vol d = s.bed.w d x * (s.bed.w d y * s.frame d {x,y}) := by
  rw [ok.peel_vol hd x, ok.peel (hd.2 y) (by simp [Ne.symm h]), Finset.pair_comm]

end OK
end Space

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
