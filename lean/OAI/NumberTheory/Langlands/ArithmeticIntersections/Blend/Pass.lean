module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Spin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow

/-!
# Rectifying an arithmetic passage as a loom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {π : Passage U R S}
  {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}


def Mix.limit (U : UFrame I) : Mix I where
  support := U.f
  mass := 1
  has f x := Tendsto f U.f (𝓝 x)
  const a := by rw [one_mul]; exact tendsto_const_nhds
  add h k := h.add k
  mul h c := h.mul tendsto_const_nhds
  le h k := le_of_tendsto_of_tendsto h k
  congr h := h.congr'

/-- A passage with specified match of all prime places. -/
structure Gates (π : Passage U R S) (P : ∀ i, PrimePlaces (R i)) (Q : PrimePlaces S) where
  br (p : Nat.Primes) : PlaceBridge π (fun i => (P i).place p) (Q.place p)
  sp (p : Nat.Primes) : (br p).Spec (fun i => (P i).spec p) (Q.spec p)

/-- Choice of window-local arrow passage. -/
structure Pass (g : Gates π P Q) where
  loc {A B A' B'} (p : Nat.Primes) (a b : ℝ) :
    Bridge π A A' → Bridge π B B' → Loc P .id p a b A B →
    Mor (Q.reduce p a b A'.obj) (Q.reduce p a b B'.obj)

namespace Pass
variable {g : Gates π P Q} (q : Pass g)

def loom : Loom P Q := {
  lens := .id
  mix := .limit U
  ticket := Bridge π
  send := Bridge.mor
  loc := q.loc }

def warp : Warp q.loom where
  cut := Bridge.Cut
  win p a b x := (g.br p).win x a b

theorem can {A : Bundles R} : q.loom.Can A ↔ UI U A :=
  ⟨fun ⟨_,⟨x⟩⟩ => (x : Bridge π _ _).ui,
   fun h => ⟨_,⟨π.bridge h⟩⟩⟩

structure Sound : Prop where
  good : q.warp.Good
  spins : q.loom.Spins
  short {A B C A' B' C'} (x : q.loom.ticket A A') (y : q.loom.ticket B B')
    (z : q.loom.ticket C C') {f : Arr A B} {h : Arr B C} :
    (∀ᶠ i in U.f, ShortExactA (f i) (h i)) →
    ShortExactA (q.loom.send x y f) (q.loom.send y z h)
  tilt {A A'} (x : q.loom.ticket A A') (t : ℝ) :
    Tendsto (fun i => (A i).tiltSup [] t) U.f (𝓝 (A'.tiltSup [] t))
  ui_neutral {A : Bundles R} :
    (∃ c, ∀ᶠ i in U.f, (A i).rank ≤ c) → (∀ᶠ i in U.f, (A i).Neutral) → UI U A

end Pass

class PassAPI : Prop where
  build {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {π : Passage U R S}
    {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S} (g : Gates π P Q) :
    ∃ q : Pass g, q.Sound

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
