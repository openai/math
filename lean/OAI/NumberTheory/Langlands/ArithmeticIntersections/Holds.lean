module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Refine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces

/-!
# Spindle laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-!
## A family of palettes
-/

section

variable {R : Arith}

/-- Place assignments indexed by finite Galois fields.
Only values at available label fields will matter. -/
abbrev Palettes (R : Arith) := (F : GField) → Palette R F

/-- Rational prime assignments. -/
@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Palette.P (A : Palette R ⊥) : PrimePlaces R where
  place p := A.place (botPrime p)
  spec p := A.spec (botPrime p)

abbrev Palettes.P (A : Palettes R) : PrimePlaces R := (A ⊥).P

end

/-!
## Slots at a node
-/

section

variable {R : Arith}

/-- Active slots and index increment condition at a node. No validity condition
on arithmetic or palettes is included. -/
structure Node.Holds (n : Node R) (A : Palettes R) (S : Set GField) (r w : ℝ)
    (slot : Spool n.X) : Prop extends n.Valid r w where
  active {F} : F ∈ S → Price.IsActive (A F) n.X r w (slot F)
  refine {F K} (hF : F ∈ S) (hK : K ∈ S) (h : F ≤ K) (f) :
    slot K (refineSlot h f) = slot F f
  increment {p} {B : Box 0.54} {t a b} :
    B.age * logPrime p < t → t ≤ w →
    a ≤ b → b - a ≤ (t - B.age * logPrime p) * B.band.lower →
    A.P.sp p a b n.X (slot ⊥ B.profile) ≤
      A.P.sp p a b n.X (n.L (Finsupp.single p t))

/-- Assembled scalar diagram. Slot axiom `Node.Holds` at each node, together
with exact pushforward of **all** profile slots along the radices. Includes
positivity of multiplier but not validity of arithmetic or palettes. -/
structure Spindle.Valid (s : Spindle R) (A : Palettes R) (S : Set GField)
    (r : ℝ) : Prop where
  pos : 0 < r
  shaft : s.toShaft.Valid r
  holds {w} : 0 ≤ w → (s.node w).Holds A S r w (s.slot w)
  push {w v i F} : Hop w v i → F ∈ S → ∀ f,
    ((s.X w).map (s.X v) (s.rad w v i)).push (s.slot w F f) = s.slot v F f

/-- Node criterion in packaged form. -/
abbrev Hub.Works (x : Hub R) (A : Palettes R) (S : Set GField) (r w : ℝ) :=
  x.toNode.Holds A S r w x.slot

/-- Node quotient respecting slots. -/
structure Hub.Steps (x y : Hub R) (S : Set GField) (i : Ix) (f : Mor x.X.obj y.X.obj) :
    Prop where
  link : x.toNode.Link y.toNode i f
  push {F} : F ∈ S → ∀ g, (x.X.map y.X f).push (x.slot F g) = y.slot F g

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
