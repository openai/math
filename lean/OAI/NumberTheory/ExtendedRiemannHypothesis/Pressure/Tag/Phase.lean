module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Local
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Exp

/-!
# Algebra of phases

Lemmas here are purely formal power series identities. We never need
analytic convergence of weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Y : Type} [CommRing R] {x y : Signal R L X}

namespace Signal

/-- A signal vanishes at rows = 0 (for every label). -/
def Vanishes (x : Signal R L X) : Prop :=
  ∀ l, MvPolynomial.constantCoeff (x l) = 0

namespace Vanishes

lemma zero : Vanishes (0 : Signal R L X) := fun _ => map_zero _

lemma var (i : X) : Vanishes (var i : Signal R L X) := fun _ => MvPolynomial.constantCoeff_X _ _

lemma rename (hx : x.Vanishes) (e : X → Y) : (rename e x).Vanishes :=
  fun _ => by simp [rename_apply, hx _]

lemma add (hx : x.Vanishes) (hy : y.Vanishes) : (x + y).Vanishes :=
  fun _ => by simp [hx _, hy _]

lemma sub (hx : x.Vanishes) (hy : y.Vanishes) : (x - y).Vanishes :=
  fun _ => by simp [hx _, hy _]

lemma neg (hx : x.Vanishes) : (-x).Vanishes :=
  fun _ => by simp [hx _]

lemma mul_left (hy : y.Vanishes) (x : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hy _]

lemma mul_right (hx : x.Vanishes) (y : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hx _]

lemma smul (hx : x.Vanishes) (r : R) : (r • x).Vanishes := by
  rw [Algebra.smul_def]
  exact hx.mul_left _

lemma pow (hx : x.Vanishes) {n : ℕ} (hn : n ≠ 0) : (x ^ n).Vanishes :=
  fun _ => by simp [hx _, hn]

lemma sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) : (∑ i ∈ s, z i).Vanishes :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Vanishes

end Signal

namespace LocalData

open PowerSeries

variable {K : Type} [Field K] {p : ℕ} (D : LocalData R K p)

/-- Evaluate a signal at a label, as a series over K. -/
def image (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map D.φ))

lemma image_apply (l : L) (x : Signal R L X) :
    D.image l x = ↑(Signal.map D.φ x l) := rfl

lemma image_rename [Finite X] (l : L) (e : X → Y) (x : Signal R L X) :
    D.image l (Signal.rename e x) = MvPowerSeries.rename e (D.image l x) := by
  rw [image_apply, image_apply, MvPowerSeries.rename_coe, Signal.map_rename, Signal.rename_apply]

lemma image_var (l : L) (i : X) : D.image l (Signal.var i) = MvPowerSeries.X i := by
  rw [image_apply, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]

lemma hasSubst_image (hx : x.Vanishes) (l : L) : HasSubst (D.image l x) := by
  apply HasSubst.of_constantCoeff_zero
  rw [image_apply]
  change MvPolynomial.constantCoeff (Signal.map D.φ x l) = 0
  simp [Signal.map_apply, hx l]

variable [CharZero K] (n : ℕ)

lemma phase_apply (x : Signal R L X) (l : L) :
    D.phase n x l = subst (D.image l x) (D.exp n) := rfl

lemma phase_eq_exp (hx : x.Vanishes) (l : L) :
    D.phase n x l =
      subst ((D.pi * D.s ^ n) • D.image l x) (PowerSeries.exp K) :=
  subst_rescale _ (D.hasSubst_image hx l) _

lemma phase_add (hx : x.Vanishes) (hy : y.Vanishes) :
    D.phase n (x + y) = D.phase n x * D.phase n y := by
  funext l
  rw [Pi.mul_apply, D.phase_eq_exp n (hx.add hy), D.phase_eq_exp n hx, D.phase_eq_exp n hy,
    map_add, smul_add]
  exact subst_exp_add ((D.hasSubst_image hx _).smul' _) ((D.hasSubst_image hy _).smul' _)

@[simp]
lemma phase_zero : D.phase n (0 : Signal R L X) = 1 := by
  funext l
  rw [Pi.one_apply, D.phase_eq_exp n .zero, map_zero, smul_zero,
    subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one, map_one]

lemma phase_mul_neg (hx : x.Vanishes) : D.phase n x * D.phase n (-x) = 1 := by
  rw [← D.phase_add n hx hx.neg, add_neg_cancel, phase_zero]

lemma phase_sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) :
    D.phase n (∑ i ∈ s, z i) = ∏ i ∈ s, D.phase n (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    rw [D.phase_add n h.1 (.sum h.2), ih h.2]

lemma subst_phase (hx : x.Vanishes) (l : L) {z : X → MvPowerSeries Y K}
    (hz : MvPowerSeries.HasSubst z) :
    MvPowerSeries.subst z (D.phase n x l) =
      subst (MvPowerSeries.subst z (D.image l x)) (D.exp n) :=
  MvPowerSeries.subst_comp_subst_apply (D.hasSubst_image hx l).const hz _

lemma rename_phase [Finite X] (hx : x.Vanishes) (e : X → Y) :
    BoseWeight.rename e (D.phase n x) = D.phase n (Signal.rename e x) := by
  funext l
  rw [BoseWeight.rename_apply, MvPowerSeries.rename_eq_subst,
    D.subst_phase n hx _ (.X_comp _), ← MvPowerSeries.rename_eq_subst,
    ← image_rename, phase_apply]

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
