module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Normed raw spaces

Auxiliaries connecting K calculus to ordinary calculus. In particular, when
a raw counterpart of a Cartesian shape is a real normed space:

* There is a symbolic reading iff the norm is moderate.
* Whenever there's a reading, the price of the value matches the price of
  the raw norm.
* Equality of readings matches flatness of the raw difference.

`ofZ` and `shadowZ` are convenience choices of readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

noncomputable section

open Ultra

/-! ## Choice of value -/

section Value

variable {R A : Type} [Reps A R] [Nonempty A]

open Classical in
/-- Read a raw point if possible. -/
def ofZ (A : Type) [Reps A R] [Nonempty A] (x : Hy R) : A :=
  if h : ∃ a : A, Reads a x then h.choose else Classical.ofNonempty

theorem reads_ofZ {x : Hy R} (h : ∃ a : A, Reads a x) : Reads (ofZ A x) x := by
  rw [ofZ, dite_eq_left h]
  exact h.choose_spec

theorem Reads.ofZ_eq {a : A} {x : Hy R} (h : Reads a x) : ofZ A x = a :=
  (reads_ofZ ⟨_,h⟩).uniq h

/-- Shadow of a raw operation: one representative used to attempt to read
each value. Generally one wants `ModelsOn`, not just this construction. -/
@[expose] def shadowZ (A B : Type) {S : Type} [Reps A R] [Reps B S] [Nonempty B]
    (g : Hy (R → S)) (a : A) : B :=
  ofZ B (g (rep a))

end Value

theorem ModelsOn.shadowZ_eq {A R B S : Type}
    [Reps A R] [Reps B S] [Nonempty B]
    {f : A → B} {g : Hy (R → S)} {U : Set A}
    (h : ModelsOn f g U) :
    U.EqOn (shadowZ A B g) f :=
  fun a ha => (h ha (.rep a)).ofZ_eq

/-! ## Comparing finitely many coordinates -/

theorem bound_pi_iff {ι : Type} [Fintype ι]
    {x : Hy (ι → ℝ)} {y : Hy ℝ} {b : Budget} :
    ‖x‖ ≲[b] y ↔ ∀ i, x i ≲[b] y := by
  classical
  constructor
  · intro h i
    have hx : x i ≲[b] ‖x‖ :=
      .of_abs_le (.of_forall (fun [_] => by
        rw [abs_norm, ← Real.norm_eq_abs]
        exact norm_le_pi_norm x i))
    exact hx.trans h
  · intro h
    have hs (s : Finset ι) : (∑ i ∈ s, ‖x i‖) ≲[b] y := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact .zero
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hx : ‖x i‖ ≲[b] x i :=
          .of_abs_le (.of_forall (fun [_] => by rw [abs_norm, Real.norm_eq_abs]))
        exact (hx.trans (h i)).add ih
    have hx : ‖x‖ ≲[b] (∑ i, ‖x i‖) :=
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (fun [_] => by
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
        exact fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
    exact hx.trans (hs _)

variable [Zoom] {A R : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] [Reps A R]

include A in
theorem RepsCart.finiteDimensional [AddCommGroup R] [Module ℝ R] [RepsCart A R] :
    FiniteDimensional ℝ R :=
  (RepsCart.coord (A:=A) (R:=R)).symm.finiteDimensional

variable [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
variable {a b : A} {x y : Hy R} {p : ℝ}

private theorem norm_coords {z : Hy ℝ} {b : Budget} :
    ‖x‖ ≲[b] z ↔ ∀ i, RepsCart.coord (A:=A) x i ≲[b] z := by
  let := Fintype.ofFinite (Cart.Index A)
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  let L := (RepsCart.coord (A:=A) (R:=R)).toContinuousLinearEquiv
  have h : ‖L x‖ ≲[b] ‖x‖ :=
    b.of_at (b.const ‖L.toContinuousLinearMap‖)
      (.of_forall (fun [_] => by rw [abs_norm, abs_norm]; exact L.toContinuousLinearMap.le_opNorm x))
  have g : ‖x‖ ≲[b] ‖L x‖ :=
    b.of_at (b.const ‖L.symm.toContinuousLinearMap‖)
      (.of_forall (fun [_] => by
        rw [abs_norm, abs_norm]
        simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using
          L.symm.toContinuousLinearMap.le_opNorm (L x)))
  exact (show ‖x‖ ≲[b] z ↔ ‖L x‖ ≲[b] z from ⟨h.trans,g.trans⟩).trans bound_pi_iff

/-! ## Moderate and prices -/

theorem Reads.moderate_norm (h : Reads a x) : Moderate ‖x‖ :=
  (norm_coords (A:=A) (R:=R)).mpr fun i =>
    ((RepsCart.reads_iff).mp h i).moderate

theorem Moderate.exists_norm_value (h : Moderate ‖x‖) : ∃ a : A, Reads a x := by
  have hc (i : Cart.Index A) : Moderate (RepsCart.coord (A:=A) x i) :=
    (norm_coords (A:=A) (R:=R)).mp h i
  choose y hy using fun i => (hc i).exists_value
  refine ⟨Cart.coord.symm y, RepsCart.reads_iff.mpr ?_⟩
  simpa only [LinearEquiv.apply_symm_apply] using hy

theorem exists_reading_iff :
    (∃ a : A, Reads a x) ↔ Moderate ‖x‖ :=
  ⟨fun ⟨_,h⟩ => h.moderate_norm, Moderate.exists_norm_value⟩

theorem Moderate.reads_ofZ (h : Moderate ‖x‖) : Reads (ofZ A x) x :=
  ZoomCalc.reads_ofZ h.exists_norm_value

theorem Reads.price_norm_iff (h : Reads a x) :
    Price p a ↔ ‖x‖ ≲[thin] stepR p := by
  rw [Cart.price_iff, norm_coords (A:=A)]
  exact forall_congr' fun i => (RepsCart.reads_iff.mp h i).price_iff

private theorem norm_price_zero (h : Reads a x) {b : K} (g : Reads b ‖x‖) :
    a = 0 ↔ b = 0 := by
  have he (p : ℝ) : Price p a ↔ Price p b := h.price_norm_iff.trans g.price_iff.symm
  constructor
  · rintro rfl
    exact zero_of_price fun p => (he p).mp .zero
  · rintro rfl
    exact zero_of_price fun p => (he p).mpr .zero

theorem Reads.high_norm_iff (h : Reads a x) :
    High p a ↔ ‖x‖ ≺[thin] stepR p := by
  obtain ⟨b,g⟩ := h.moderate_norm.exists_value
  have he (q : ℝ) : Price q a ↔ Price q b := h.price_norm_iff.trans g.price_iff.symm
  rw [← g.high_iff]
  simp only [High, he]

theorem Reads.low_norm_iff (h : Reads a x) :
    Low p a ↔ stepR p ≲[thin] ‖x‖ :=
  (not_congr h.high_norm_iff).trans not_not

theorem Reads.exactPrice_norm_iff (h : Reads a x) :
    ExactPrice p a ↔ ‖x‖ ≐[thin] stepR p :=
  ⟨fun g => ⟨h.price_norm_iff.mp g.1,h.low_norm_iff.mp g.2⟩,
    fun g => ⟨h.price_norm_iff.mpr g.1,h.low_norm_iff.mpr g.2⟩⟩

theorem Reads.price_norm_raw_iff (h : Reads a x) :
    Price p a ↔ ∀ q < p, Ev (‖x‖ < stepR q) := by
  obtain ⟨b,g⟩ := h.moderate_norm.exists_value
  rw [h.price_norm_iff, ← g.price_iff, g.price_raw_iff]
  simp only [abs_norm]

theorem Moderate.of_thin {x : Hy ℝ} (h : x ≲[thin] stepR p) :
    Moderate x :=
  (moderate_stepR p).of_bound (h.mono thin_le_wide)

/-! ## Negligible norm -/

theorem Reads.flat_norm_iff (h : Reads a x) : Flat ‖x‖ ↔ a = 0 :=
  let ⟨_,g⟩ := h.moderate_norm.exists_value
  g.flat_iff.trans (norm_price_zero h g).symm

theorem reads_zero_iff_flat_norm : Reads (0:A) x ↔ Flat ‖x‖ := by
  constructor
  · exact fun h => h.flat_norm_iff.mpr rfl
  · intro h
    obtain ⟨a,g⟩ := h.moderate.exists_norm_value (A:=A)
    exact (g.flat_norm_iff.mp h) ▸ g

theorem Reads.flat_norm_sub_iff (h : Reads a x) (g : Reads b y) :
    Flat ‖x-y‖ ↔ a = b :=
  (h.sub g).flat_norm_iff.trans sub_eq_zero

theorem Reads.of_flat_norm (h : Reads a x) (e : Flat ‖y-x‖) : Reads a y :=
  let hr := (reads_zero_iff_flat_norm (A:=A) (R:=R)).mpr e
  by simpa only [zero_add,sub_add_cancel] using hr.add h

theorem reads_iff_flat_norm : Reads a x ↔ Flat ‖x - rep a‖ :=
  ⟨fun h => (h.flat_norm_sub_iff (.rep a)).mpr rfl,
    (Reads.rep a).of_flat_norm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
