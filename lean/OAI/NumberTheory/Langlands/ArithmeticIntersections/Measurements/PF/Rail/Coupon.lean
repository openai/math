module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar

/-!
# Settlement with common outside budget
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal

variable {E : Finset Nat.Primes}

/-- Average condition in a vector space. -/
def Centered {V : Type} [AddCommMonoid V] [SMul ℝ V]
    (E : Finset Nat.Primes) (z : V) (x : Nat.Primes → V) : Prop :=
  (E.card : ℝ) • z = ∑ p ∈ E, x p

theorem Centered.map {V W : Type} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] {z : V} {x : Nat.Primes → V}
    (h : Centered E z x) (g : V →ₗ[ℝ] W) : Centered E (g z) (fun p => g (x p)) := by
  unfold Centered at *
  simpa using congrArg g h

open Arith
open scoped PrimeCentral

variable {B : Base} {N L I S : Type}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N}

/-- An outside budget. Entries should all be integral up to this twist. -/
structure Outside (B : Base) (E : Finset Nat.Primes) where
  D : B.R.Twist
  b : Nat.Primes → ℝ
  bounded : ∃ e, 0 ≤ e ∧ D ≤ e
  split (p) : p ∈ E → D.Split (B.prime p) (b p)

def Outside.degree (o : Outside B E) := o.D.deg - ∑ p ∈ E, o.b p

/-- The fee for the budget *in price units*. -/
def cost (X : Roster B N) (o : Outside B E) : ℝ := X.f.m * o.degree


/-- Coupon, still in unplaced format. -/
structure Coupon (o : Outside B E)
    (A C : Ports (arena B))
    (F : Format S I) (f : L → I → Mor A.obj C.obj)
    (z : Config A.pos C.pos S I) (x : Nat.Primes → Config A.pos C.pos S I) : Prop where
  legal : Legal (C := arena B) Bundle.BoundedSlopes (A.retime z.tin) (C.retime z.tout) F z.score f
  measured (p) : p ∈ E →
    Legal (C := (B.prime p).L) Bundle.BoundedSlopes
      (A.retime (x p).tin) (C.retime (x p).tout) F (x p).score
      (fun l i => atPlace (post B p) (f l i))
  centered : Centered E z x
  budget (l i) : Bundle.Budget A.obj C.obj (f l i).val o.D

namespace Coupon
variable [Finite I] {o : Outside B E} {A C : Ports (arena B)}
  {F : Format S I} {f : L → I → Mor A.obj C.obj}
  {z : Config A.pos C.pos S I} {x : Nat.Primes → Config A.pos C.pos S I}
  (h : Coupon o A C F f z x) (a : S → Apt N) (k : E.Nonempty)

variable (X) in
def settlement (h : Coupon o A C F f z x) (a : S → Apt N) (k : E.Nonempty) :
    Settlement X (.standard k) L where
  A := A
  C := C
  I := I
  S := S
  F := F
  a := a
  f := f
  z := (z.tin, z.tout, z.coord, fun i => z.score i + -(cost X o / E.card))
  x := x
  D := fun _ => o.D
  b := fun _ => o.b
  legal := { h.legal with scores := h.legal.scores.add (.const _) }
  measured := h.measured
  layout := by
    rw [Account.standard_rate]
    exact h.centered.map ⟨⟨Config.layout, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  symmetric := .const _
  budget := h.budget
  bounded _ := o.bounded
  split _ := o.split
  fees i := by
    rw [Account.standard_rate, Account.standard_E]
    have e := h.centered.map ⟨⟨fun z => z.score i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    change (E.card : ℝ) * z.score i = ∑ p ∈ E, (x p).score i at e
    change (E.card : ℝ) * (z.score i + -(cost X o / E.card)) + cost X o ≤ _
    rw [mul_add, mul_neg, mul_div_cancel₀ _ (by exact_mod_cast k.card_pos.ne'),
      e, neg_add_cancel_right]

/-- Play at averaged configuration. -/
abbrev center (h : Coupon o A C F f z x) (a : S → Apt N) : Play B N L :=
  ⟨A.retime z.tin, C.retime z.tout, z.format F a, z.score, f,
   { h.legal with scores := h.legal.scores.map _ }⟩

variable [Finite L]

theorem voucher (d : ℝ) :
    (h.settlement X a k).voucher.shift ((cost X o + E.card * d) / E.card : ℝ) =
      (X.generic.ofTrial ((h.center a).paint ((E.card : ℝ)⁻¹).toNNReal)).shift d := by
  have tint : (Account.standard k).tint = ((E.card : ℝ)⁻¹).toNNReal :=
    by rw [Account.tint, Account.standard_rate]
  let y := (h.center a).paint (Account.standard k).tint
  erw [Settlement.voucher, ← tint, Scene.ofTrial_eq, Scene.ofTrial_eq]
  change (X.generic.token y.A y.B y.F (fun i => y.s i + -(cost X o / E.card)) y.f).shift _ = _
  rw [X.generic.token_shift y.legal, Probe.shift_shift, ← EReal.coe_add,
      add_div, mul_div_cancel_left₀ _ (by exact_mod_cast k.card_pos.ne'),
      neg_add_cancel_left]

theorem payment (s : Station X) p i :
    (h.settlement X a k).payment s p i =
      (X.localD p i).token
        (A.retime (x p).tin) (C.retime (x p).tout) ((x p).format F a) (x p).score
        (fun l j => atPlace (post B p) (f l j)) := rfl

end Coupon
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
