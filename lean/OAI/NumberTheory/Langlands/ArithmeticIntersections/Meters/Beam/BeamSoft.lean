module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam.BeamCurve
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Soft

/-!
# Calorimetry against the softened clip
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


def soften (r : Rise) : Beam p X D := {b with t := b.t.soften r}

variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI] [Pricing] [Nonempty X]
variable (r : Epoch p N) {u v : Mode}

variable (σ : Rise)

omit [Pricing] [Nonempty X] in
lemma link_soft (s) {u v} (hu : Mode.Ok u) (hv : Mode.Ok v) (H) :
    (b.game s).Play (r.c s) r.ap (both (r.c s) H (b.clip r u s) ((b.soften σ).clip r v s))
      (Line.rect (fun _ => u.m) (fun _ => v.m) H)
      (Line.rect (b.t.profile u.m u.h s) ((b.soften σ).t.profile v.m v.h s) H)
      (Line.rect (fun _ => u.n) (fun _ => v.n) H) := by
  have h := b.play r s hu 0
  rw [show (r.c s).D.vertState 0 _ = _ from State.ext ((r.c s).D.vert_zero _)] at h
  refine (h.sup ((b.soften σ).play r s hv H)).congr ?_ ?_ ?_ <;>
    intro q <;> simp [stream,Line.rect]

lemma price_soft (hu : u.Ok) (hv : v.Ok) (s H) :
    (both (r.c s) H (b.clip r u s) ((b.soften σ).clip r v s)).val.price =
      b.balance
        (b.t.fee (fun _ => u.m) (fun _ => v.m) H)
        (b.t.fee (b.t.profile u.m u.h s) ((b.soften σ).t.profile v.m v.h s) H)
        (b.t.fee (fun _ => u.n) (fun _ => v.n) H) := by
  have h := b.link_soft r σ s hu hv H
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

lemma bill_soft (hu : u.Ok) (hv : v.Ok) (s H) :
    bill (r.c s) H (b.clip r u s) ((b.soften σ).clip r v s) =
      b.balance
        (b.t.score (fun _ => u.m) (fun _ => v.m) H)
        (b.t.score (b.t.profile u.m u.h s) ((b.soften σ).t.profile v.m v.h s) H)
        (b.t.score (fun _ => u.n) (fun _ => v.n) H) := by
  have i := b.price r hu hu s 0
  have j := (b.soften σ).price r hv hv s 0
  rw [both_zero_self] at i j
  rw [Cuts.bill,b.price_soft r σ hu hv,i,j,EReal.toReal_coe,EReal.toReal_coe,EReal.toReal_coe,
    ← b.balance_all]
  unfold balance Timber.score
  simp only [soften,Timber.soften,Timber.fee,Timber.lo,Timber.hi]
  ring


theorem soft_error (ht : b.t.crest = .sharp) (hu : u.Ok) :
    r.Curve (fun _ => 1) (b.clip r u) ((b.soften σ).clip r u)
      (b.weight * (u.h^2 * deficit σ b.t.a b.t.b)) where
  link s H _ := ⟨b.clear _ hu _,(b.soften σ).clear _ hu _, (b.clear _ hu _).center.trans le_sup_left,
    by rw [b.price_soft r σ hu hu,EReal.toReal_coe]⟩
  tends J hJ := by
    have t := height_top hJ
    have i := b.t.score_const hu.1 hu.1 t
    have j := (b.t.bar hu.1 hu.2.1).score ((b.soften σ).t.bar hu.1 hu.2.1)
      (b.t.soften_limit ht σ u.m u.h) t
    have k := b.t.score_const (hu.1.trans hu.2.2) (hu.1.trans hu.2.2) t
    rw [show _ * _ = b.balance (log b.t.M * (u.m-u.m)^2) (u.h^2 * deficit σ b.t.a b.t.b)
      (log b.t.M * (u.n-u.n)^2) by simp [balance]]
    simp only [div_one,b.bill_soft r σ hu hu]
    apply Tendsto.mono_left _ haze_free
    exact ((i.const_mul _).add (j.const_mul _)).add (k.const_mul _)

end Beam
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
