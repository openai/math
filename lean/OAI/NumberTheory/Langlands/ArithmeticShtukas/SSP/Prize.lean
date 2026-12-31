module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Shelf
public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.Tandem
public import OAI.NumberTheory.Langlands.CatLimit

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
# The pin prize (interface)

Here we work directly at the **slot**, over passive coefficient categories
A and B (year steps). A gate from the A-slot to the B-slot is enriched by
factorization through an extension with colors. Such a prize contains a
distinguished tuple; we'd like to see an exact indicator pattern in the
readings of its colorings. See `Prize.Pattern`.
-/

open scoped Ac

/-- Slot store for years of a fixed store. -/
abbrev Depot {I : Type} (U : UFrame I) (Ω : Store.{0}) :=
  U.store (fun _ => Ω)

variable {Λ I J : Type} {A B : Ac.{0}} [Tensor A] [Tensor B]
  {U : UFrame I} {V : UFrame J} {Ω : Store.{0}}

variable {X : Stock A (Depot U Ω)} {Y : Stock B (Depot V Ω)}

def Gate.Carries (g : Gate X Y) (base : J → I) : Prop :=
  ∀ m : I → Ω.Move, g.Moves (U.cls m) (V.cls fun j => m (base j))

/-- This coefficient category is itself obtained by a ranked year step
from a category with split sequences. Evidence used to activate Db.price
completeness for pin palette construction. -/
inductive StepOrigin (U : UFrame I) :
    (C : Ac.{0}) → [Abel C] → [Measured C] → [QLinear C] → Prop
  | ranked [Serre.Available.{0}] (D : Ac.{0}) [Abel D] [Measured D] [QLinear D]
    (split : ∀ (a b : D) (f : Mor a b), f.Epic → f.SplitEpi) :
    StepOrigin U (U.ranked (fun _ => D)).cat

variable (Λ)

/-- Color factorization through a colored stock. It remembers the two
ultrasonics: the colors' year frame is the source frame; their slots
coexist with the original slots. -/
structure Prize (g : Gate X Y) (base : J → I) (core : Ω.Region) where
  κ : Type
  Z : Stock A (Depot U ((Slots.store κ).tandem Ω))
  sound : Z.Sound
  add : X.Fuse Z
  pin : Z.Fuse (Y.pull g.j)
  perm : Equiv.Perm ℕ → Z.Fuse Z
  z : Λ → Shelf Z
  chain {a b} (f : X.arr a b) : pin.map (add.map f) = g.map f
  add_move (n : I → Slots.Move κ) (m : I → Ω.Move) {a b} (f : X.arr a b) :
    Z.stored.move (U.cls fun i => (n i, m i)) (add.map f) =
      add.map (X.stored.move (U.cls m) f)
  pin_move (m : I → Ω.Move) (h : ∀ i, Ω.Agree core (m i) 1) {a b} (f : Z.arr a b) :
    (Y.pull g.j).stored.move (V.cls fun j => m (base j)) (pin.map f) =
      pin.map (Z.stored.move (U.cls fun i => (1, m i)) f)
  perm_fix (σ) {a b} (f : X.arr a b) : (perm σ).map (add.map f) = add.map f
  perm_one {a b} (f : Z.arr a b) : (perm 1).map f = f
  perm_mul (σ τ) {a b} (f : Z.arr a b) :
    (perm (σ * τ)).map f = (perm σ).map ((perm τ).map f)
  perm_move (σ) (r : I → ℕ ↪ ℕ) (m : I → Ω.Move) {a b} (f : Z.arr a b) :
    Z.stored.move (U.cls fun i => (.serial (r i), m i)) ((perm σ).map f) =
      (perm σ).map (Z.stored.move (U.cls fun i => (.serial (r i), m i)) f)
  fixed (σ) (m : I → Ω.Move) (l : Λ) :
    Z.stored.move (U.cls fun i => (1, m i)) ((perm σ).map (z l)) =
      (perm σ).map (z l)
  origin : StepOrigin U Z.C

variable {Λ}

/-- Fixed under core-preserving movement (constant across target years). -/
def Fixed (core : Ω.Region) (x : Λ → Shelf Y) : Prop :=
  ∀ m : Ω.Move, Ω.Agree core m 1 → ∀ l, Y.stored.move (V.cls fun _ => m) (x l) = x l

namespace Prize

variable {g : Gate X Y} {base : J → I} {core : Ω.Region} (p : Prize Λ g base core)

def gate : Gate p.Z Y :=
  ⟨g.j, p.pin⟩

def color (σ : Equiv.Perm ℕ) (l : Λ) : Shelf Y :=
  p.gate.send ((p.perm σ).map (p.z l))

/-- Exact asymmetry at the low reading. -/
def Pattern [Finite Λ] (P : Panel Λ (Shelf Y)) : Prop :=
  ∃ v : ℂ, v ≠ 0 ∧ ∀ σ, P.read (p.color σ) = if σ 0 = 0 then v else 0

end Prize

variable [Finite Λ]

/-- The PP probe comparison we ask for. We only need equality of mass (and
only for tuples that don't move). -/
def Gate.Equalizes [X.Sound] (g : Gate X Y) (core : Ω.Region)
    (P : Panel Λ (Shelf Y)) : Prop :=
  ∀ x y, Fixed core x → Fixed core y → g.Sync x y →
    P.price.mass (P.cone x) = P.price.mass (P.cone y)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
