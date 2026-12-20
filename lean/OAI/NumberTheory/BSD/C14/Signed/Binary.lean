module

public import OAI.NumberTheory.BSD.C14.Register.Union
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bit permutations and flags

Binary system on a fully ranked tensor stage (intended for use
with exact tensors and volume product formula). One bit object has
an action of permutations of bits; similarly finite words of such
objects, as tensor powers, have compatible actions of **all**
permutations of strings.

Also includes P/M opposing flags and invariances. These are the
properties we will use for the reading flag calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage HeckeWeil.AR ProbabilityTheory

namespace BinaryData

abbrev Cube (s : Finset ℕ) := s → Bool

abbrev powObj {C : Stage} [C.Tensor] (bit : C.Obj) (s : Finset ℕ) : C.Obj :=
  Stage.Obj.tensor (fun _ : s => bit)

abbrev powFlag {C : Stage} [C.Tensor] [C.Full] (bit : C.Obj) (s : Finset ℕ) :=
  F (powObj bit s).Cut

end BinaryData

open BinaryData in
structure BinaryData (C : Stage) [C.Tensor] [C.Full] where
  bit : C.Obj
  act (s : Finset ℕ) (g : Equiv.Perm (Cube s)) : powObj bit s ≅ₒ powObj bit s
  P : ∀ s, powFlag bit s
  M : ∀ s, powFlag bit s

namespace BinaryData

variable {C : Stage} [C.Tensor] [C.Full] (b : BinaryData C)
section
variable {s t u : Finset ℕ}

/-- Restrict a string to the first part. -/
def west (d : Disjoint s t) (h : s ∪ t = u) (a : Cube u) : Cube s :=
  fun i => a (unionEquiv d h (.inl i))

/-- Restrict a string to the second part. -/
def east (d : Disjoint s t) (h : s ∪ t = u) (a : Cube u) : Cube t :=
  fun i => a (unionEquiv d h (.inr i))

def merge (d : Disjoint s t) (h : s ∪ t = u) :
    powObj b.bit s ⊗ₒ powObj b.bit t ≅ₒ powObj b.bit u :=
  Stage.Obj.tensorUnion (fun _ => b.bit) d h

def action (s : Finset ℕ) (g : Equiv.Perm (Cube s)) :
    powFlag b.bit s → powFlag b.bit s :=
  pushF (b.act s g).hom.map

def left (d : Disjoint s t) (h : s ∪ t = u) :
    powFlag b.bit s → powFlag b.bit u :=
  pushF (fun U => (b.merge d h).hom.map (U ⊗ₛ ⊤))

def right (d : Disjoint s t) (h : s ∪ t = u) :
    powFlag b.bit t → powFlag b.bit u :=
  pushF (fun V => (b.merge d h).hom.map (⊤ ⊗ₛ V))

end

def var (s : Finset ℕ) : ℝ := Real.log 2 * s.card

/-- Required properties.

We use the forward permutation convention; thus a permutation
taking strings to strings by moving bits from position `i` to
position `e i` acts by `tensorEquiv e`. -/
structure Good : Prop where
  vol_bit : b.bit.vol = 1
  act_one (s) : b.act s 1 = .refl _
  act_mul (s) (g k) : b.act s (g*k) = (b.act s k).trans (b.act s g)
  act_addr (s : Finset ℕ) (g : Equiv.Perm (Cube s)) (e : Equiv.Perm s) :
    (∀ x i, g x (e i) = x i) →
    b.act s g = Stage.Obj.tensorEquiv e (fun _ => b.bit)
  /-- Acting on one part with a spectator. -/
  act_union {s t u} (d : Disjoint s t) (h : s ∪ t = u)
      (g : Equiv.Perm (Cube s)) (k : Equiv.Perm (Cube u)) :
    (∀ x, west d h (k x) = g (west d h x)) →
    (∀ x, east d h (k x) = east d h x) →
    ((b.act s g).tens (.refl _)).trans (b.merge d h) =
      (b.merge d h).trans (b.act u k)

  P_law (s) : displ 0 (b.P s) = gaussianReal 0 (var s).toNNReal
  M_law (s) : displ 0 (b.M s) = gaussianReal 0 (var s).toNNReal
  antipode (s) : cadd (b.P s) (b.M s) = 0
  P_act (s g) : b.action s g (b.P s) = b.P s
  M_act (s g) : b.action s g (b.M s) = b.M s
  P_union {s t u} (d : Disjoint s t) (h : s ∪ t = u) :
    cadd (b.left d h (b.P s)) (b.right d h (b.P t)) = b.P u
  M_union {s t u} (d : Disjoint s t) (h : s ∪ t = u) :
    cadd (b.left d h (b.M s)) (b.right d h (b.M t)) = b.M u
  /-- Fixation of P-cylinder, even if each permutation of remaining
  bits is controlled by the bits in `s`. -/
  P_control {s t u} (d : Disjoint s t) (h : s ∪ t = u) (g : Equiv.Perm (Cube u)) :
    (∀ x, west d h (g x) = west d h x) →
    b.action u g (b.left d h (b.P s)) = b.left d h (b.P s)
  P_displ {s t u} (d : Disjoint s t) (h : s ∪ t = u) (g) :
    let x := b.left d h (b.P s)
    let y := b.action u g x
    displ x y = gaussianReal 0 (dist x y ^ 2).toNNReal

end BinaryData

/-- Binary system. -/
structure Binary (C : Stage) [C.Tensor] [C.Full] extends BinaryData C where
  good : toBinaryData.Good

end OAI.NumberTheory.BSD
