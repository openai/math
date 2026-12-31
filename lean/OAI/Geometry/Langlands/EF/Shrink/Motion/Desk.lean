module


public import OAI.Geometry.Langlands.EF.TCGrid.Defs

/-!
# EF Shrink: a grading interface for column representations

For cheapness of planner steps, need trivalent tensor realizations of the
coarse transitions. We work columnwise under a TCGrid allowance. This module
packages the few primitives needed with loose costs: combine grades by adding
and allowing one more, with the actual fee at each grade to be set when
connecting the proofs of the primitives. Rewires are free as usual.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

/-- Grade fees in TCGrid steps. -/
class Fees where
  fee : ℕ → ℕ
  base : 1 ≤ fee 0

/-- Encoded-input context. -/
structure Desk (γ : Type) where
  g : TCGrid
  X : Type
  [bits : Bits X]
  enc : γ → X

attribute [instance] Desk.bits

namespace Desk

open Fees

variable [Fees] {γ α I : Type}

abbrev Rows (D : Desk γ) (I : Type) := Nat.card I ≤ D.g.N

/-- Encoded data has trivalent representation. -/
def WireRep (D : Desk γ) [Bits α] (i : ℕ) (f : γ → α) : Prop :=
  D.g.Has D.enc (fee i) f

/-- Numeric column. -/
def Count (D : Desk γ) [Finite I] (i : ℕ) (f : γ → I → ℕ) : Prop :=
  D.g.Col D.enc (fee i) f

end Desk

open Desk

/-- Column primitives (packed assumption with uniform charging rules). -/
class Fees.Laws [Fees] : Prop where
  encoded {γ} (D : Desk γ) : D.WireRep 0 D.enc
  weaken {γ α} {D : Desk γ} [Bits α] {i j f} :
    D.WireRep i (α := α) f → i ≤ j → D.WireRep j f
  pair {γ α β} {D : Desk γ} [Bits α] [Bits β] {i j} {f : γ → α} {g : γ → β} :
    D.WireRep i f → D.WireRep j g → D.WireRep (i+j+1) (fun a => (f a, g a))
  rewire {γ α β} {D : Desk γ} [Bits α] [Bits β] {i f} {g : α → β} :
    D.WireRep i f → Rewire g → D.WireRep i (fun a => g (f a))
  vector {γ I} {D : Desk γ} [Finite I] {i} {f : γ → I → ℕ} :
    D.Count i f → ∀ n, D.WireRep i (fun a x => BitVec.ofNat n (f a x))
  nat {γ I} {D : Desk γ} [Finite I] {i n} {f : γ → I → BitVec n} :
    D.WireRep i f → D.Rows I → n ≤ D.g.w → D.Count (i+1) (fun a x => (f a x).toNat)
  mono {γ I} {D : Desk γ} [Finite I] {i j f} :
    D.Count i (I := I) f → i ≤ j → D.Count j f
  reindex {γ I J} {D : Desk γ} [Finite I] [Finite J] {i} {f : γ → I → ℕ} :
    D.Count i f → ∀ p : J → I, D.Rows J → D.Count i (fun a x => f a (p x))
  add {γ I} {D : Desk γ} [Finite I] {i j} {f g : γ → I → ℕ} :
    D.Count i f → D.Count j g → D.Count (i+j+1) (fun a x => f a x + g a x)
  sub {γ I} {D : Desk γ} [Finite I] {i j} {f g : γ → I → ℕ} :
    D.Count i f → D.Count j g → D.Count (i+j+1) (fun a x => f a x - g a x)
  iteLE {γ I} {D : Desk γ} [Finite I] {i j k l} {f g u v : γ → I → ℕ} :
    D.Count i f → D.Count j g → D.Count k u → D.Count l v →
      D.Count (i+j+k+l+1) (fun a x => if f a x ≤ g a x then u a x else v a x)
  sumEq {γ I J} {D : Desk γ} [Finite I] [Fintype J] {i j k}
      {f : γ → I → ℕ} {g v : γ → J → ℕ} :
    D.Count i f → D.Count j g → D.Count k v →
      D.Count (i+j+k+1) (fun a x => ∑ y, if g a y = f a x then v a y else 0)

namespace Desk

export Fees.Laws (encoded)

namespace WireRep
export Fees.Laws (weaken pair rewire nat)
end WireRep

namespace Count
export Fees.Laws (mono vector reindex add sub iteLE sumEq)
end Count

variable [Fees] {γ : Type} {D : Desk γ} {i j : ℕ}
variable {α β : Type} [Bits α] [Bits β]
variable {I : Type} [Finite I]

theorem WireRep.congr {f g : γ → α} (hf : D.WireRep i f) (e : ∀ a, f a = g a) :
    D.WireRep i g := funext e ▸ hf

theorem Count.congr {f g : γ → I → ℕ} (hf : D.Count i f) (e : ∀ a x, f a x = g a x) :
    D.Count i g := (funext fun a => funext (e a)) ▸ hf

theorem Count.rows {f : γ → I → ℕ} (hf : D.Count i f) : D.Rows I := hf.card

variable [Fees.Laws]

theorem fixed (D : Desk γ) (a : α) : D.WireRep 0 (fun _ => a) :=
  D.encoded.rewire (.const a)

open Fees in
theorem numberAt (D : Desk γ) (i) (f : I → ℕ) (rows : D.Rows I)
    (h : ∀ x, f x < 2^(D.g.w * fee i)) : D.Count i (fun _ => f) :=
  ⟨rows, fun _ => h,
    (D.fixed (fun x => BitVec.ofNat (D.g.w * fee i) (f x))).weaken (Nat.zero_le i)⟩

theorem number (D : Desk γ) (f : I → ℕ) (rows : D.Rows I)
    (h : ∀ x, f x < 2^D.g.w) : D.Count 0 (fun _ => f) := by
  apply D.numberAt _ _ rows
  intro x
  refine lt_of_lt_of_le (h x) (Nat.pow_le_pow_right (by decide) ?_)
  simpa only [mul_one] using Nat.mul_le_mul_left D.g.w Fees.base

theorem zeros (D : Desk γ) (rows : D.Rows I) : D.Count 0 (fun _ (_ : I) => 0) :=
  D.number _ rows (fun _ => Nat.two_pow_pos _)

namespace WireRep

theorem fst {f : γ → α × β} (hf : D.WireRep i f) :
    D.WireRep i (fun a => (f a).1) := hf.rewire .fst

theorem snd {f : γ → α × β} (hf : D.WireRep i f) :
    D.WireRep i (fun a => (f a).2) := hf.rewire .snd

theorem eval {f : γ → I → α} (hf : D.WireRep i f) (x : I) :
    D.WireRep i (fun a => f a x) := hf.rewire (.eval x)

theorem tile {f : γ → α} (hf : D.WireRep i f) (I : Type) [Finite I] :
    D.WireRep i (fun a (_ : I) => f a) :=
  hf.rewire (.pi fun _ => .id)

theorem post {f : γ → I → α} (hf : D.WireRep i f) {g : α → β} (hg : Rewire g) :
    D.WireRep i (fun a x => g (f a x)) :=
  hf.rewire (.pi fun x => hg.comp (.eval x))

theorem zip {f : γ → I → α} (hf : D.WireRep i f)
    {g : γ → I → β} (hg : D.WireRep j g) :
    D.WireRep (i+j+1) (fun a x => (f a x, g a x)) :=
  (hf.pair hg).rewire
    (.pi fun x => .pair ((Rewire.eval x).comp .fst) ((Rewire.eval x).comp .snd))

variable {J : Type} [Finite J]

theorem reindex {f : γ → I → α} (hf : D.WireRep i f) (p : J → I) :
    D.WireRep i (fun a x => f a (p x)) :=
  hf.rewire (.pi fun x => .eval (p x))

theorem curry {f : γ → I × J → α} (hf : D.WireRep i f) :
    D.WireRep i (fun a x y => f a (x, y)) :=
  hf.rewire (.pi fun x => .pi fun y => .eval (x, y))

theorem uncurry {f : γ → I → J → α} (hf : D.WireRep i f) :
    D.WireRep i (fun a (p : I × J) => f a p.1 p.2) :=
  hf.rewire (.pi fun p : I × J => (Rewire.eval p.2).comp (.eval p.1))

end WireRep

end Desk

end Motion
end OAI.Geometry.Langlands.EF.Shrink
