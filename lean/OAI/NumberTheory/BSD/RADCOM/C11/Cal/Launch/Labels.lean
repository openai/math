module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.RV
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Defs
import Mathlib.Tactic.FinCases

-- Round d-labels and prove matrix moment hypotheses.
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius

theorem test0 : test 0 = Pi.single 0 1 := rfl
theorem test1 : test 1 = Pi.single 1 1 := rfl
theorem test2 : test 2 = 1 := rfl

def bin {R : Type} [Add R] (z : Dir → R) : Matrix (Fin 2) (Fin 2) R :=
  !![z 0 + z 2, z 2; z 2, z 1 + z 2]

theorem real_bin (z : Dir → ℤ) :
    realM (bin z) = bin (fun r => (z r : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bin]

theorem bin_coord {g : GBin} (hg : g.IsSymm) :
    bin (coord (quadM g)) = g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bin, coord0, coord1, coord2, quadM, test0, test1, test2,
      dotProduct, mulVec, Fin.sum_univ_two, hg.apply 0 1] <;> ring

def shade (x : ℝ) : Bool := decide (0 ≤ x)

def paint (K : ℕ) (b : Bool) : ℤ := if b then K else -(K:ℤ)

def Lot.tint (l : Lot) (K : ℕ) (a : l.ι) : TBin :=
  bin (fun r => paint K (shade (l.c r a)))

def shades (K : ℕ) : Finset TBin := by
  classical
  exact Finset.univ.image fun b : Dir → Bool => bin (paint K ∘ b)

theorem shades_nonempty (K : ℕ) : Nonempty (shades K) :=
  (Finset.univ_nonempty.image _).to_subtype

theorem shades_symm (K : ℕ) : ∀ T ∈ shades K, T.IsSymm := by
  intro T h
  unfold shades at h
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Lot.tint_mem (l : Lot) (K a) : l.tint K a ∈ shades K := by
  unfold shades
  exact Finset.mem_image.mpr ⟨fun r => shade (l.c r a), Finset.mem_univ _, rfl⟩

theorem Lot.center_coord {l : Lot} (v : l.Valid) (r) : l.avg (l.c r) = 0 := by
  unfold Lot.c
  fin_cases r <;> simp [coord0, coord1, coord2, div_eq_inv_mul, Lot.avg_sub, Lot.avg_mul, v.mean]

namespace RV

abbrev Mat (l : ℕ → Lot) := ∀ n, (l n).ι → GBin

variable {l : ℕ → Lot} {v : ∀ n, (l n).Valid} {u : Filter ℕ} {f g : Mat l}

def Entries (v : ∀ n, (l n).Valid) (u : Filter ℕ) (f g : Mat l) : Prop :=
  ∀ i j, Pair v u (fun n a => f n a i j) (fun n a => g n a i j)

namespace Entries

theorem of_bin {f g : ∀ n, (l n).ι → Dir → ℝ}
    (h : ∀ r, Pair v u (fun n a => f n a r) (fun n a => g n a r)) :
    Entries v u (fun n a => bin (f n a)) (fun n a => bin (g n a)) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact (h 0).add (h 2)
  · exact h 2
  · exact h 2
  · exact (h 1).add (h 2)

variable (h : Entries v u f g)
include h

theorem limit : Tendsto (fun n => ∑ a, (l n).w a • g n a) u (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact (h i j).limit

theorem quad (x : Axis) :
    Pair v u (fun n a => quadM (f n a) x) (fun n a => quadM (g n a) x) := by
  have row (i) := (((h i 0).mul (x 0)).add ((h i 1).mul (x 1))).mul (x i)
  apply ((row 0).add (row 1)).congr <;>
    intros <;> simp [quadM, dotProduct, mulVec, Fin.sum_univ_two, mul_comm]

theorem det : Tendsto (fun n => (l n).avg fun a => (g n a).det - (f n a).det) u (𝓝 0) := by
  have t := ((h 0 0).moment (h 1 1)).sub ((h 0 1).moment (h 1 0))
  rw [sub_zero] at t
  refine t.congr (fun n => ?_)
  rw [← Lot.avg_sub]
  apply Lot.avg_congr
  intro a
  simp only [Matrix.det_fin_two]
  ring

omit h in
private theorem norm (A : GBin) : ‖A‖ ≤ ∑ i, ∑ j, |A i j| := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, Real.rpow_two]
  apply Real.sqrt_le_iff.mpr
  have h (i) : 0 ≤ ∑ j, |A i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact ⟨Finset.sum_nonneg (fun _ _ => h _),
    (Finset.sum_le_sum fun _ _ => Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => h _)⟩

theorem fourth : B4 v u (fun n a => ‖f n a‖) := by
  have row (i) := (h i 0).left.abs.add (h i 1).left.abs
  refine ((row 0).add (row 1)).smaller fun n a => ?_
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  simpa [Fin.sum_univ_two] using norm (f n a)

end Entries
end RV

open RV

structure MatrixMoments (u : Filter ℕ) (β : ℝ) (l : ℕ → Lot) (K : ℕ) (g d : Mat l) : Prop where
  valid (n) : (l n).Valid
  symm (n a) : (g n a).IsSymm
  d_symm (n a) : (d n a).IsSymm
  quad (n a x) : quadM (g n a) x = (l n).g false x a
  d_quad (n a x) : quadM (d n a) x = (l n).g true x a
  fourth (r) : ∃ C, ∀ᶠ n in u, (l n).fourth (test r) ≤ C
  cube (n r a) : |(l n).c r a| ≤ K
  corners (r) : Tendsto (fun n => (l n).avg fun a => (K - |(l n).c r a|)^2) u (𝓝 0)
  det : Tendsto (fun n => (l n).avg fun a => (d n a).det) u (𝓝 0)
  mix (x y) : Tendsto (fun n => (l n).gram false true x y) u (𝓝 (β⁻¹ * (x ⬝ᵥ y)^2))

namespace MatrixMoments
variable {u β l K g d} (m : MatrixMoments u β l K g d)
include m

theorem entries : Entries m.valid u g g := by
  have e : (fun n a => bin (coord (fun x => (l n).g false x a))) = g := by
    funext n a
    simp only [← m.quad]
    exact bin_coord (m.symm n a)
  -- Avoid rewriting the proof parameter.
  have at_test (r) : Pair m.valid u
      (fun n => (l n).g false (test r)) (fun n => (l n).g false (test r)) :=
    Pair.refl (m.fourth r) (fun n => (m.valid n).mean ..)
  apply (congrArg (fun z => Entries m.valid u z z) e).mp
  apply Entries.of_bin
  intro r
  have c := (((at_test 2).sub (at_test 0)).sub (at_test 1)).mul 2⁻¹
  fin_cases r <;> simp [coord0, coord1, coord2, div_eq_inv_mul]
  · exact (at_test 0).sub c
  · exact (at_test 1).sub c
  · exact c

omit m in
private theorem paint_spec (K : ℕ) (x : ℝ) :
    let y : ℝ := paint K (shade x)
    |y| ≤ |(K:ℝ)| ∧ (y-x)^2 = (K - |x|)^2 := by
  by_cases h : 0 ≤ x
  · simp [paint, shade, h, abs_of_nonneg]
  · simp [paint, shade, h, abs_of_neg (not_le.mp h)]
    ring

theorem tint : Entries m.valid u d (fun n a => realM ((l n).tint K a)) := by
  have e : (fun n a => bin (fun r => (l n).c r a)) = d := by
    funext n a
    simp only [Lot.c, ← m.d_quad]
    exact bin_coord (m.d_symm n a)
  apply (congrArg (fun z => Entries m.valid u z (fun n a => realM ((l n).tint K a))) e).mp
  simp only [Lot.tint, real_bin]
  apply Entries.of_bin
  intro r
  refine {
    left := (B4.const (K:ℝ)).smaller (fun n o => (m.cube n r o).trans (le_abs_self _))
    right := (B4.const (K:ℝ)).smaller (fun _ _ => (paint_spec _ _).1)
    mean := fun n => Lot.center_coord (m.valid n) r
    error := (m.corners r).congr fun _ => Lot.avg_congr fun _ => (paint_spec _ _).2.symm
  }

theorem labels :
    LabelBounds β u (shades K) (fun n => (l n).w) g (fun n => (l n).tint K) where
  g_symm := m.symm
  t_mem _ := Lot.tint_mem _ _
  t_symm _ _ := shades_symm _ _ (Lot.tint_mem ..)
  fourth := m.entries.fourth
  mean_g := m.entries.limit
  mean_t := m.tint.limit
  det := by
    have t := m.tint.det.add m.det
    simp only [Lot.avg_sub, sub_add_cancel, add_zero] at t
    exact t
  mixed x y := by
    have t := ((m.entries.quad x).moment (m.tint.quad y)).add (m.mix x y)
    rw [zero_add] at t
    refine t.congr fun n => ?_
    rw [Lot.gram, ← Lot.avg_add]
    exact Lot.avg_congr (g := fun _ => _) (fun _ => by rw [m.d_quad, ← m.quad, sub_add_cancel])

theorem error (x : Axis) :
    Tendsto (fun n => (l n).avg fun a =>
      |quadM (realM ((l n).tint K a)) x - (l n).g true x a|) u (𝓝 0) := by
  simpa only [m.d_quad] using (m.tint.quad x).abs

end MatrixMoments
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
