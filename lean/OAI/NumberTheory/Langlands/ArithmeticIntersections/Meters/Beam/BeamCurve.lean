module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PricingAPI

/-!
# Calorimetry via game pricing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Filter MeasureTheory Real Epoch Cuts
open scoped Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {X D : Type} [Finite X] [Finite D]

namespace Beam
variable (b : Beam p X D)

def balance (a r s : ℝ) :=
  (log (Nat.card X) / log b.t.M - log (Nat.card D) / log b.t.M - b.weight) * a
    + b.weight*r + log (Nat.card D) / log b.t.M * s

omit [Finite D] in
lemma balance_all :
    b.balance (log b.t.M) (log b.t.M) (log b.t.M) = log (Nat.card X) := by
  unfold balance
  field_simp [(log_pos b.t.one_lt).ne']
  ring

omit [Finite D] in
lemma rect_eq (s H) {f g : ℝ → ℝ} (hi : Integrable (Line.rect f g H) (b.game s).μ) (hf : ∀ x, 0 ≤ f x) :
    ∫ q, Line.rect f g H q ∂(b.game s).μ = b.t.fee f g H := by
  rw [(b.game s).μ_real rfl (a := b.t.lo) (b := b.t.hi)
    (by rw [Timber.hi,neg_neg,exp_log b.t.pos];rfl)
    (by rw [Timber.lo,neg_neg,exp_log ((b.t.pos.trans b.t.lt).trans_le b.t.le)];rfl)] at hi ⊢
  exact integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ => le_max_of_le_left (mul_nonneg (le_max_right ..) (hf _))) hi.aestronglyMeasurable


variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI] [Pricing] [Nonempty X]
variable (r : Epoch p N) {u v : Mode}

lemma price (hu : u.Ok) (hv : v.Ok) (s H) :
    (both (r.c s) H (b.clip r u s) (b.clip r v s)).val.price =
      b.balance
        (b.t.fee (fun _ => u.m) (fun _ => v.m) H)
        (b.t.fee (b.t.profile u.m u.h s) (b.t.profile v.m v.h s) H)
        (b.t.fee (fun _ => u.n) (fun _ => v.n) H) := by
  have h := b.link_play r s hu hv H
  obtain ⟨i,j,k⟩ := h.integrable (b.valid s)
  rw [h.price (b.valid s),Game.bill,
    integral_add _ (k.const_mul _),
    integral_add (i.const_mul _) (j.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    b.rect_eq _ _ i (fun _ => hu.1), b.rect_eq _ _ j (fun _ =>
      add_nonneg hu.1 (mul_nonneg hu.2.1 (latch_nonneg ..))),
    b.rect_eq _ _ k (fun _ => hu.1.trans hu.2.2),Game.wt,
    show (b.game s).r.weight = b.weight from b.wt s]
  · rfl
  exact (i.const_mul _).add (j.const_mul _)

lemma clear (hu : u.Ok) (s) : Clear (r.c s) (b.clip r u s) where
  center := (le_sup_left.trans le_sup_left).trans le_sup_left
  real := by rw [← both_zero_self (r.c s) (b.clip r u s), b.price r hu hu,EReal.toReal_coe]


lemma bill_eq (hu : u.Ok) (hv : v.Ok) (s H) :
    bill (r.c s) H (b.clip r u s) (b.clip r v s) =
      b.balance
        (b.t.score (fun _ => u.m) (fun _ => v.m) H)
        (b.t.score (b.t.profile u.m u.h s) (b.t.profile v.m v.h s) H)
        (b.t.score (fun _ => u.n) (fun _ => v.n) H) := by
  have i := b.price r hu hu s 0
  have j := b.price r hv hv s 0
  rw [both_zero_self] at i j
  rw [Cuts.bill,b.price r hu hv,i,j,EReal.toReal_coe,EReal.toReal_coe,EReal.toReal_coe,
    ← b.balance_all]
  unfold balance Timber.score
  ring

def energy (u v : Mode) : ℝ :=
  warmth (b.weight * b.t.moment 2) (b.weight * b.t.moment 1) (log (Nat.card X))
    (u.m-v.m) (u.h-v.h)
  + log (Nat.card D) * ((u.n-v.n)^2 - (u.m-v.m)^2)

omit [Finite D] [VerticalSystem] [TestAPI] [Pricing] [Nonempty X] in
lemma energy_eq :
    b.energy u v = b.balance
      (log b.t.M * (u.m-v.m)^2)
      (warmth (b.t.moment 2) (b.t.moment 1) (log b.t.M) (u.m-v.m) (u.h-v.h))
      (log b.t.M * (u.n-v.n)^2) := by
  unfold energy balance warmth
  field_simp [(log_pos b.t.one_lt).ne']
  ring


theorem curve (hu : u.Ok) (hv : v.Ok) :
    r.Curve (fun _ => 1) (b.clip r u) (b.clip r v) (b.energy u v) where
  link s H _ := ⟨b.clear _ hu _,b.clear _ hv _, (b.clear _ hu _).center.trans le_sup_left,
    by rw [b.price r hu hv,EReal.toReal_coe]⟩
  tends J hJ := by
    have t := height_top hJ
    have i := b.t.score_const hu.1 hv.1 t
    have j := (b.t.bar hu.1 hu.2.1).score (b.t.bar hv.1 hv.2.1) (b.t.energy ..) t
    have k := b.t.score_const (hu.1.trans hu.2.2) (hv.1.trans hv.2.2) t
    rw [energy_eq]
    simp only [div_one,b.bill_eq r hu hv]
    apply Tendsto.mono_left _ haze_free
    exact ((i.const_mul _).add (j.const_mul _)).add (k.const_mul _)

end Beam
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
