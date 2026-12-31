module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Ports
public import OAI.NumberTheory.Langlands.ShapeBatch

/-!
# Powered ports

Powering keeps all ports but raises each wire separately. The exponent
is a shape `s` (e.g. `.chain n` for an n-th power). This way the same
constructions can be used both on the clock and in finite computations
such as the scored-price envelope.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

variable {C : Ac.{0}} [Tensor C]

namespace Ports

/-- Powered ports. Keeps positions, times, colors; furthermore commutes
definitionally with all constructors. -/
abbrev pow (A : Ports C) (s : Shape) : Ports C :=
  { A with wire := vectors A.shape (fun i => s.pow (A.wire i)) }

theorem pow_wire (A : Ports C) (s : Shape) (i : A.pos) :
    (A.pow s).wire i = s.pow (A.wire i) :=
  congrFun (vectors_eq A.shape (fun i => s.pow (A.wire i))) i

/-- Transposing the batches, by the monoidal structure. -/
def batch (A : Ports C) (s : Shape) : IsoA (A.pow s).obj (s.pow A.obj) :=
  Shape.rec (motive := fun t => ∀ (X : t.pos → C),
      IsoA (t.eval (vectors t fun i => s.pow (X i))) (s.pow (t.eval X)))
    (fun _ => s.unit C)
    (fun _ => .refl _)
    (fun _ _ l r X =>
      ((l (fun i => X (.inl i))).tensor (r (fun i => X (.inr i)))).trans <|
        s.mul (fun _ => _) (fun _ => _))
    A.shape A.wire

end Ports

/-- Batch morphisms into a morphism of powered ports. -/
def batch (A B : Ports C) (s : Shape) (f : s.pos → Mor A.obj B.obj) :
    Mor (A.pow s).obj (B.pow s).obj :=
  (A.batch s).hom ≫ₐ s.map f ≫ₐ (B.batch s).inv

/-- Power of a family/tensor. -/
def powEntries (A B : Ports C) (s : Shape) {L : Type} (f : L → Mor A.obj B.obj)
    (i : s.pos → L) : Mor (A.pow s).obj (B.pow s).obj :=
  batch A B s (fun k => f (i k))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
