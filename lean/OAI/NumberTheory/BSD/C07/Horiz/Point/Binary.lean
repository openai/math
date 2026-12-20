module

public import OAI.NumberTheory.BSD.C07.Horiz.ValidAPI
public import OAI.NumberTheory.BSD.C07.Pair.Base
import OAI.NumberTheory.BSD.AG.FMat.Spectral
import OAI.NumberTheory.BSD.AG.Widths.Induction

/-!
# Binary widths for rectangle interpolation

On two divided axes of color E we widen a diagonal width along
the difference. Positivity checks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Horiz.Binary

open scoped ComplexOrder
open FMat

def x : Axis := ⟨.E, true, 0⟩
def y : Axis := ⟨.E, true, 1⟩
def J : Scope := {x,y}
def δ : MarkRow := x.row - y.row

lemma ne : x ≠ y := by simp [x, y]
lemma hx : x ∈ J := by simp [J]
lemma hy : y ∈ J := by simp [J]
lemma hJ : UniformDiv J := by
  refine ⟨.E, ?_, ?_⟩ <;> simp [J, x, y, AllDiv]

lemma changedRow : ∃ M : Width, IntegralUnimod J J M ∧ M.vecMul x.row = δ := by
  refine ⟨shearW J x (-y.row), .shearW hx ?_ ?_ ?_, ?_⟩
  · exact (y.agRow).neg
  · simp [hy]
  · simp [Axis.row_apply, ne]
  · rw [x.row_vecMul_shearW hx, δ, sub_eq_add_neg]

lemma validδ : Valid J (outer δ) := by
  obtain ⟨M, hM, he⟩ := changedRow
  rw [← he, ← pullW_outer]
  exact (Valid.sq hJ hx).pull hM hJ.allDiv

/-- Width on x,y. -/
def W (a c t : ℚ) : Width := a • x.sq + c • y.sq + t • outer δ

lemma valid (a c t : ℚ) : Valid J (W a c t) :=
  (((Valid.sq hJ hx).smul a).add ((Valid.sq hJ hy).smul c)).add (validδ.smul t)

lemma sub_x (a c t b : ℚ) : W a c t - b • x.sq = W (a-b) c t := by
  unfold W; rw [sub_smul]; abel
lemma sub_y (a c t b : ℚ) : W a c t - b • y.sq = W a (c-b) t := by
  unfold W; rw [sub_smul]; abel
lemma sub_δ (a c t b : ℚ) : W a c t - b • outer δ = W a c (t-b) := by
  unfold W; rw [sub_smul]; abel

lemma step (a c t : ℚ) : Step J (W a c 0) (W a c t) (t • outer δ) :=
  ⟨valid .., valid .., by simp [W]⟩

lemma parts (a c : ℚ) : Parts₂ {y} {x} J (c • y.sq) (a • x.sq) (W a c 0) := by
  refine ⟨?_, hJ,
    (show Unary y (c • y.sq) c from ⟨rfl, rfl⟩).valid.good,
    (show Unary x (a • x.sq) a from ⟨rfl, rfl⟩).valid.good,
    by simp [W, add_comm]⟩
  exact ⟨by simp [ne.symm], by ext; simp [J, or_comm]⟩

lemma det (a c t : ℚ) :
    (W a c t).det J = ((a*c + t*(a+c) : ℚ) : ℂ) := by
  let f : Fin 2 → J
    | 0 => ⟨x, hx⟩
    | 1 => ⟨y, hy⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [f, ne, ne.symm]
    · rintro ⟨z, hz⟩
      simp [J] at hz
      rcases hz with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [det_eq, ← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf),
    Matrix.det_fin_two]
  simp [f, W, Axis.sq, δ, Axis.row_apply, ne, ne.symm, Rat.smul_def]
  ring

lemma re_det (a c t : ℚ) :
    ((W a c t).det J).re = (a : ℝ)*c + t*((a : ℝ)+c) := by
  rw [det, Complex.ratCast_re]; push_cast; rfl

variable {a c t : ℚ}

lemma pos_of (hac : 0 < a + c) (hd : 0 < a*c + t*(a+c)) : Pos J (W a c t) := by
  have h : (a+c) • W a c t =
      outer (a • x.row + c • y.row) + (a*c+t*(a+c)) • outer δ := by
    ext i j
    simp only [FMat.smul_apply, W, Axis.sq, FMat.add_apply, outer_apply, δ,
      Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Rat.smul_def, Complex.star_def]
    push_cast
    simp only [map_sub, map_add, map_mul, map_ratCast]
    ring
  rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ (a*c+t*(a+c))] at h
  have hp : (W a c t).PSD := by
    apply FMat.nonneg_iff.mp
    have hac' := Rat.cast_pos (K := ℝ) |>.mpr hac
    rw [← inv_smul_smul₀ hac'.ne' (W a c t), h]
    apply smul_nonneg (inv_nonneg.mpr hac'.le)
    exact add_nonneg (outer_nonneg _) (smul_nonneg (Rat.cast_nonneg.mpr hd.le) (outer_nonneg _))
  refine ⟨valid .., (hp.pd_iff (valid ..).good.2).mpr ?_⟩
  rw [det]; exact_mod_cast hd.ne'

lemma pos (ha : 0 < a) (hc : 0 < c) (ht : 0 ≤ t) : Pos J (W a c t) :=
  pos_of (add_pos ha hc) (by positivity)

lemma pos_below (ha : 0 < a) (hc : 0 < c) (ht : (t : ℝ) < C07.harm a c) :
    Pos J (W a c (-t)) := by
  have hp := (lt_div_iff₀ (by positivity : (0 : ℝ) < a + c)).mp ht
  apply pos_of (add_pos ha hc)
  rw [neg_mul, ← sub_eq_add_neg, sub_pos]
  exact_mod_cast hp

lemma wide (hac : 0 < a + c) : ∃ t : ℚ, 0 ≤ t ∧ Pos J (W a c t) := by
  obtain ⟨t,ht⟩ := exists_gt (max (-(a*c)/(a+c)) 0)
  refine ⟨t, (le_max_right ..).trans ht.le, pos_of hac ?_⟩
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp ((div_lt_iff₀ hac).mp ((le_max_left ..).trans_lt ht))


open Filter

/-- Descend a property of PD widths along squares. -/
theorem by_squares (P : Width → Prop) (base : ∀ q : ℚ, 0 < q → P (W q q 0))
    (move : ∀ U, Pos J U → ∀ c v, GoodRowIn J c v → ∀ a : ℚ, 0 < a →
      P (U + a • outer v) → P U) {U : Width} (hU : Pos J U) : P U := by
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and hU.good.upper_sandwich).exists
  have e : n • projW J = W n n 0 := by
    rw [← sum_sq]; simp [J, ne, W, smul_add, Nat.cast_smul_eq_nsmul]
  rw [e] at h
  refine ((valid n n 0).sub hU.toValid).good.induct_nonneg
    (p := fun X => P (U + X) → P U) h.nonneg hU.pd hJ.allDiv ?_ ?_ ?_
  · simp
  · intro X hX nn c v hv a ha _ _ ih hp
    exact ih (move _ (hU.add_nonneg ⟨hJ, hX⟩ nn) _ _ hv _ ha (by rwa [add_assoc]))
  · rw [add_sub_cancel]
    exact base _ (by exact_mod_cast hn)

end OAI.NumberTheory.BSD.Horiz.Binary
