module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scalary.Acted
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PhaseCore
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Cloudy actors automatically scale prices

From `actor_rank` of Acted on identity arrows we can read off phase
and mass scaling (`r` suffices). For the strict lower cut use also
that on objects each actor is a direct summand of a finite multiple
of the identity. Cost scaling now follows by Acted's statement on
bounded charges. Thus all actors are nicely billed, with no extra
assumptions about prices.

`cloudPocket`: a bow whose source acts as such a positive actor has
the scalar regularity desired as part of `Engine`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scalary

open DG _root_.CategoryTheory Detect.Signal
open scoped Ac

variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A]
  (S : Performance D A)

variable {w : A → ℝ} {m : Mist}
  (nn : ∀ a, 0 ≤ w a)
  (additive : ∀ a b, w (bip a b) = w a + w b)
  (unit : w (tUnit A) = 1)
  (full : ∀ r, 0 < r → ∃ a, w a = r)
  (cloud : ∀ a b, w a = w b → m.Like (S.actor a) (S.actor b))
  (P : Price D.triCat)

include nn additive unit full cloud

theorem actor_r (p : ℝ) (a : A) (v : D.Obj) :
    P.r p ((S.actor a).ob v) = w a * P.r p v := by
  have one (x : D.triCat) : (1 : Bow D.triCat).act (𝟙 x) = 𝟙 x := by
    change 𝟙 x ≫ 𝟙 x = _
    rw [Category.id_comp]
  have h := actor_rank S nn additive unit full cloud P p 1 (𝟙 v) a
  rw [CategoryTheory.Functor.map_id, one, one] at h
  rw [←Price.rk_id, ←Price.rk_id]
  exact h

theorem actor_mass (a : A) (v : D.Obj) :
    P.mass ((S.actor a).ob v) = w a * P.mass v := by
  apply mul_left_cancel₀ (show (2:ℝ)/Real.pi ≠ 0 from by positivity)
  rw [←Price.integral_r, mul_left_comm, ←Price.integral_r,
    ←MeasureTheory.integral_const_mul]
  simp_rw [actor_r S nn additive unit full cloud]

theorem actor_fee {f : D.triCat → ℝ} (hf : IsCharge f)
    {M : ℝ} (bound : ∀ X, |f X| ≤ M * P.mass X) (a : A) (v : D.Obj) :
    f ((S.actor a).ob v) = w a * f v :=
  actor_charge S nn additive unit full cloud P (fun x _ => actor_mass S nn additive unit full cloud P x) hf bound a v

theorem actor_high {p : ℝ} {v : D.Obj} (hv : P.High p v) (a : A) :
    P.High p ((S.actor a).ob v) := by
  let f : A → D.triCat := fun x => (S.actor x).ob v
  have plus (x y) : D.triCat.ext (f x) (f (bip x y)) (f y) :=
    (D.triCat.biprod_tri _ _).ext.of_iso (Iso.refl _)
      (((S.action.left (D.triCat.pack v)).bipIso x y).untri.symm)
      (Iso.refl _)
  have h : P.High p (f (tUnit A)) :=
    P.high_iso hv (S.action.unit (D.triCat.pack v)).untri.symm
  have natural (n : ℕ) : ∃ x, w x = n+1 ∧ P.High p (f x) := by
    induction n with
    | zero => exact ⟨_, by simp [unit], h⟩
    | succ n ih =>
      obtain ⟨x, l, hx⟩ := ih
      exact ⟨_, by rw [additive, l, unit, Nat.cast_succ], P.high_ext (plus _ _) hx h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (w a)
  obtain ⟨x, l, hx⟩ := natural n
  obtain ⟨y, ly⟩ := full (n+1-w a) (by linarith)
  have ge : P.Ge p ((S.actor y).ob v) := by
    apply P.ge_iff_r.mpr
    intro q g
    rw [actor_r S nn additive unit full cloud, P.ge_iff_r.mp (P.high_ge hv) q g, mul_zero]
  obtain ⟨i⟩ := m.same (cloud x (bip y a) (by rw [l, additive, ly, sub_add_cancel])) v
  exact P.high_right (plus y a) (P.high_iso hx i)
    (ge (show p-1 < p by linarith)) (by linarith)

theorem actor_cost {f : D.triCat → ℂ} (hf : IsCharge f)
    {M : ℝ} (bound : ∀ X, ‖f X‖ ≤ M * P.mass X) (a : A) (v : D.Obj) :
    f ((S.actor a).ob v) = w a • f v := by
  apply Complex.ext
  · rw [Complex.real_smul, Complex.re_ofReal_mul]
    exact actor_fee S nn additive unit full cloud P (f := fun x => (f x).re)
      (fun _ _ _ e => congrArg Complex.re (hf e))
      (fun x => (Complex.abs_re_le_norm _).trans (bound x)) a v
  · rw [Complex.real_smul, Complex.im_ofReal_mul]
    exact actor_fee S nn additive unit full cloud P (f := fun x => (f x).im)
      (fun _ _ _ e => congrArg Complex.im (hf e))
      (fun x => (Complex.abs_im_le_norm _).trans (bound x)) a v

theorem actor_bills (a : A) (ha : 0 < w a) :
    Show P P (S.actor a).h (w a) := by
  refine ⟨ha, (S.actor a).exact, ?_, ?_, ?_⟩
  · intro v
    rw [P.scale_Z ha, ray_zero, mul_one, ←Complex.real_smul]
    exact actor_cost S nn additive unit full cloud P (M := 1) (fun _ _ _ e => P.add e)
      (fun x => by simpa only [one_mul] using P.norm_Z_le_mass x) a v
  · intro p v h
    rw [Price.scale_high, sub_zero] at h
    exact actor_high S nn additive unit full cloud P h a
  · intro p v h
    rw [Price.scale_low, sub_zero] at h
    apply P.low_iff_r.mpr
    intro q g
    change P.r _ ((S.actor a).ob v) = _
    rw [actor_r S nn additive unit full cloud, P.low_iff_r.mp h q g, mul_zero]

theorem cloudPocket {a : A} (ha : 0 < w a) {b : Bow D.triCat}
    (src : ∀ v, Nonempty (b.A.obj v ≅ (S.actor a).ob v)) (prices : ℝ → Price D.triCat) :
    Pocket prices b (w a) :=
  actor_pocket S nn additive unit full cloud prices (fun _ _ => actor_bills S nn additive unit full cloud _) ha src

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scalary
