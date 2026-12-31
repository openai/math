module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sandwich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox

/-!
# Paying for actual excess

A tariff for a profile pays not just for its height, but simultaneously
for a sum of actual-kernel errors over distinct compatible primes.
This uses specialization excess twice: on evaluation against a slot, and
on combining kernel cuts by intersection.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith
open scoped Ac

namespace PrimePlaces.ValidOn

variable {R : Arith} [R.Excess] {P : PrimePlaces R} {S : Set Nat.Primes}
  {F : Finset Nat.Primes} (vp : P.ValidOn S) (sub : ↑F ⊆ S) (a b : Nat.Primes → ℝ)

include vp sub in
lemma sum_excessMap {A B : R.Bundle} (f : Mor A.obj B.obj) {X : A.Cut} {Y : B.Cut}
    (hx : A.Rational X) (hy : B.Rational Y) :
    ∑ p ∈ F, (rk (P.sp p (a p) (b p) A X ⊓ ((P.reduce p (a p) (b p)).map f).pull
                (P.sp p (a p) (b p) B Y)) -
              rk (P.sp p (a p) (b p) A (X ⊓ (A.map B f).pull Y))) ≤
      (B.d ((A.map B f).push X ⊔ Y)).toReal + (A.d (X ⊓ (A.map B f).pull Y)).toReal -
      (A.d X).toReal - (B.d Y).toReal := by
  have : ∀ p : F, (P.spec p).Good := fun p => vp.spec (sub p.2)
  have co : Pairwise fun i j : F => (P.place i).Coprime (P.place j) := by
    intro i j n
    exact vp.coprime (sub i.2) (sub j.2) (fun h => n (Subtype.ext h))
  have h := sum_weight_mul_excessMap_le co (fun p => P.spec p)
    F.attach (fun p => a p) (fun p => b p) f hx hy
  rw [← Finset.sum_attach]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro i _
  rw [vp.weight (sub i.2), one_mul, Specialization.excessMap,
    vp.rk_sp (sub i.2), Place.len, vp.weight (sub i.2), div_one]
  rfl

include vp sub in
lemma sum_excess {A : R.Bundle} {X Y : A.Cut}
    (hx : A.Rational X) (hy : A.Rational Y) :
    ∑ p ∈ F, (rk (P.sp p (a p) (b p) A X ⊓ P.sp p (a p) (b p) A Y) -
              rk (P.sp p (a p) (b p) A (X ⊓ Y))) ≤
      (A.d (X ⊔ Y)).toReal + (A.d (X ⊓ Y)).toReal -
      (A.d X).toReal - (A.d Y).toReal := by
  simpa using vp.sum_excessMap sub a b (aid _) hx hy

end PrimePlaces.ValidOn

namespace Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}

/-- Unnormalized specialization error length. -/
noncomputable def debt (l : t.Label G) (p : Nat.Primes) (w a b : ℝ) (f : Profile G) : ℝ :=
  rk (l.actual p w a b f) - rk (l.spKernel p w a b f)

variable [LengthComplete R.G]

namespace ValidAt

variable {p : Nat.Primes} {h : P.Eval p → G}
variable (v : l.ValidAt p h)
include v

lemma debt_nonneg (hw : 0 ≤ w) (a b f) :
    0 ≤ l.debt p w a b f :=
  sub_nonneg.mpr (rk_mono (v.sp_le_actual hw a b f))

lemma debt_sup (hw : 0 ≤ w) (a b f g) :
    l.debt p w a b (f ⊔ g) ≤
    l.debt p w a b f + l.debt p w a b g +
    (rk (l.spKernel p w a b f ⊓ l.spKernel p w a b g) - rk (l.spKernel p w a b (f ⊔ g))) := by
  have le := rk_mono (sup_le_sup (v.sp_le_actual hw a b f) (v.sp_le_actual hw a b g))
  unfold debt
  rw [(v.actual_laws hw a b).sup]
  linarith only [le, rk_sup_add_rk_inf (l.actual p w a b f) (l.actual p w a b g),
    rk_sup_add_rk_inf (l.spKernel p w a b f) (l.spKernel p w a b g)]

end ValidAt

variable [R.Excess]

include hl ht

namespace Tariff

theorem bound (i : l.Interpolates) (hw : 0 ≤ w)
    (F : Finset Nat.Primes) (a b : Nat.Primes → ℝ)
    (at_p : ∀ p ∈ F, ∃ h, l.ValidAt p h)
    {c} (r : l.Tariff w f c) :
    ∑ p ∈ F, l.debt p w (a p) (b p) f ≤
      c * t.mult + ((t.T w).d (l.kernel w f)).toReal := by
  have sub : ↑F ⊆ t.uses := fun p hp => (at_p p hp).choose_spec.mem
  have k := hl.kernel_laws ht hw
  induction r with
  | zero =>
    simp only [debt, spKernel, k.zero, zero_mul, Bundle.d_top, (ht.neutral hw).deg,
      EReal.coe_zero, EReal.toReal_zero, add_zero]
    refine Finset.sum_nonpos ?_
    intro p hp
    rw [ht.places.sp_top (sub hp)]
    exact sub_nonpos.mpr (rk_mono le_top)
  | @single f r B small fit c le =>
    have epic : (t.evG B w).push ⊤ = ⊤ := by
      have fitB : l.Interp w (0 ⊔ B.profile) := i.interp ht (by
        rwa [sup_eq_right.mpr (fun _ => nonneg ..), Box.mass_profile])
      have h := fitB.ev_push hl ht hw
      rwa [k.zero,(hl.slot_laws ht B w).zero] at h
    have s := ht.places.sum_excessMap sub a b (t.ev B w) ((t.T w).rational_top) (r B w)
    have pull := hl.kernel_fit ht hw fit
    change ((t.T w).map (t.S B w) (t.ev B w)).push _ = _ at epic
    change l.kernel w f = ((t.T w).map (t.S B w) _).pull _ at pull
    rw [epic, ← pull, top_inf_eq, top_sup_eq, Bundle.d_top, Bundle.d_top,
      (ht.neutral hw).deg] at s
    refine le_trans (le_trans (Finset.sum_le_sum ?_) s) ?_
    · intro p hp
      obtain ⟨_,v⟩ := at_p p hp
      rw [ht.places.sp_top (sub hp), top_inf_eq, debt, v.actual_fit hw _ _ fit]
    · have h := (div_le_iff₀ ht.mult_pos).mp le
      simp only [EReal.toReal_coe]
      linarith only [h]
  | @sup f g x y u v ih ik =>
    have s := ht.places.sum_excess sub a b
      ((u.regular hl ht).kernel_rat hl ht hw)
      ((v.regular hl ht).kernel_rat hl ht hw)
    rw [← k.sup f g] at s
    have h := add_le_add (add_le_add ih ik) s
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at h
    refine le_trans (le_trans (Finset.sum_le_sum ?_) h) ?_
    · intro p hp
      obtain ⟨_,V⟩ := at_p p hp
      exact V.debt_sup hw _ _ f g
    · have n := EReal.toReal_nonpos ((ht.neutral hw).nonpos (l.kernel w f ⊔ l.kernel w g))
      linarith only [n]

theorem sum_debt_le (i : l.Interpolates) (hw : 0 ≤ w)
    (F : Finset Nat.Primes) (a b : Nat.Primes → ℝ)
    (at_p : ∀ p ∈ F, ∃ h, l.ValidAt p h)
    {c} (r : l.Tariff w f c) :
    ∑ p ∈ F, l.debt p w (a p) (b p) f ≤ c * t.mult :=
  (r.bound hl ht i hw F a b at_p).trans
    (add_le_of_nonpos_right (EReal.toReal_nonpos ((ht.neutral hw).nonpos _)))

theorem price_le (i : l.Interpolates) (hw : 0 ≤ w) {c} (r : l.Tariff w f c) :
    (l.source.height w f).toReal ≤ c := by
  have h := r.bound hl ht i hw ∅ 0 0 (by simp)
  rw [height_toReal ht hw, div_le_iff₀ ht.mult_pos]
  rw [Finset.sum_empty] at h
  exact neg_le_iff_add_nonneg.mpr h

theorem height_le (i : l.Interpolates) (hw : 0 ≤ w) {c} (r : l.Tariff w f c) :
    l.source.height w f ≤ ENNReal.ofReal c := by
  have h := ENNReal.ofReal_le_ofReal (r.price_le hl ht i hw)
  rwa [ENNReal.ofReal_toReal ((r.regular hl ht).height_ne_top hl ht hw)] at h

end Tariff
end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
