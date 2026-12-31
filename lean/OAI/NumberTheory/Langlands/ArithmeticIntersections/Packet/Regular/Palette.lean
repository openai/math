module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Rotation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.CutMetric
import Mathlib.Topology.Sequences

/-!
# Predicate systems and splitting

Concrete rank-category formulation for the Splitting Theorem.
`Palette` consists of a base object (later a tensor product over packet
wires) together with generating unary predicates.
`Shape` is a finite array, represented by a binary product tree.
`Gen` is generation under linear pp-operations and rank closure.

Objects in the generated system are intervals (subquotients); maps are
graphs. We use predicates rather than bundled types. For instance
`Obj P a I` says `I` is an object, presented in array `a`. A morphism
between `I` and `J`, the latter presented in array `b`, is a graph `f`
such that `Gen P (a ⋈ b) f` and `f.Hom I J`. Subobjects of `I` are
represented by predicates `X` with `Gen P a X` and `I.Has X`.
All exactness notions (image, kernel, epic, monic) are computed as in
the ambient system.

The property `Splitting` expresses the theorem, and
`Simultaneous` the following simultaneous rank choice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology

/-- A (nonempty finite) array shape. Zero objects can already
be presented in any such shape. -/
inductive Shape
 | one
 | join (a b : Shape)

scoped infixl:70 " ⋈ " => Shape.join

variable {S : Space}

def Shape.obj (I : Ivl S) : Shape → Ivl S
 | .one => I
 | a ⋈ b => (Shape.obj I a).prod (Shape.obj I b)

structure Palette (S : Space) where
  base : Ivl S
  seed : Cut S → Prop
  has {X} : seed X → base.Has X

abbrev Palette.arr (P : Palette S) (a : Shape) := a.obj P.base


/-- Predicates generated in arrays by linear operations and rank closure.
For derived operations see `PaletteOps`. -/
inductive Gen (P : Palette S) : Shape → Cut S → Prop
 | seed {X} : P.seed X → Gen P .one X
 | lo (a) : Gen P a (P.arr a).lo
 | hi (a) : Gen P a (P.arr a).hi
 | sup {a X Y} : Gen P a X → Gen P a Y → Gen P a (X ⊔ Y)
 | inf {a X Y} : Gen P a X → Gen P a Y → Gen P a (X ⊓ Y)
 | prod {a b X Y} : Gen P a X → Gen P b Y → Gen P (a ⋈ b) (X.prod Y)
 | ident (a) : Gen P (a ⋈ a) (P.arr a).ident
 | rev {a b R} : Gen P (a ⋈ b) R → Gen P (b ⋈ a) R.rev
 | dom {a b R} : Gen P (a ⋈ b) R → Gen P a R.dom
 | rotate {a b c R} : Gen P (a ⋈ b ⋈ c) R → Gen P (b ⋈ c ⋈ a) (rot R)
 | limit {a X} {u : ℕ → Cut S} :
     (∀ n, Gen P a (u n)) → Tendsto u atTop (𝓝 X) → Gen P a X

/-- Objects in the generated system, presented as subquotients. -/
structure Obj (P : Palette S) (a : Shape) (I : Ivl S) : Prop where
  lo : Gen P a I.lo
  hi : Gen P a I.hi

/-- Splitting in the generated system. For short exact sequences,
we state existence of a section (for any epic, which does not require
mentioning the other arrow). -/
structure Splitting (P : Palette S) : Prop where
  lift {a b I J f} :
    Obj P a I → Obj P b J →
    Gen P (a ⋈ b) f → f.Hom I J → f.ran = J.hi →
    ∃ g, Gen P (b ⋈ a) g ∧ g.Hom J I ∧ (g ≫ₖ f) = J.ident
  embedding {a b I J} :
    Obj P a I → Obj P b J →
    ((∃ f, Gen P (a ⋈ b) f ∧ f.Hom I J ∧ f.ker = I.lo) ↔ I.rk ≤ J.rk)
  fill {a I r} :
    Obj P a I → 0 ≤ r → r ≤ I.rk →
    ∃ X, Gen P a X ∧ I.Has X ∧ I.size X = r

/-- Simultaneous rank choice on finitely many tests after killing Z. -/
def Simultaneous (P : Palette S) : Prop :=
  ∀ {a b I J}, Obj P a I → Obj P b J →
    ∀ {Z}, Gen P a Z → I.Has Z →
    ∀ {ι : Type} [Finite ι] (X : ι → Cut S),
      (∀ i, Gen P a (X i) ∧ I.Has (X i)) →
    ∃ f, Gen P (a ⋈ b) f ∧ f.Hom I J ∧ Z ≤ f.ker ∧
      ∀ i, J.size (f.image (X i)) = min ((X i).gap Z) J.rk

variable {P : Palette S} {a b c : Shape} {I J : Ivl S} {X Y R : Cut S}

@[simp] theorem arr_one (P : Palette S) : P.arr .one = P.base := rfl

theorem arr_join (P : Palette S) (a b) :
    P.arr (a ⋈ b) = (P.arr a).prod (P.arr b) := rfl

theorem Gen.has (g : Gen P a X) : (P.arr a).Has X := by
  induction g with
  | seed h => exact P.has h
  | lo => exact Ivl.has_lo _
  | hi => exact Ivl.has_hi _
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k
  | prod _ _ h k => exact h.prod k
  | ident a => exact (P.arr a).rel_ident
  | @rev a b R _ h =>
    have h' : R.Rel (P.arr a) (P.arr b) := h
    exact h'.rev
  | @dom a b R _ h =>
    have h' : R.Rel (P.arr a) (P.arr b) := h
    exact h'.has_dom
  | rotate _ h =>
    simp only [arr_join, Ivl.Has, Ivl.prod_lo, Ivl.prod_hi] at h ⊢
    rw [← rot_prod, ← rot_prod _ (P.arr _).hi]
    simpa only [rot, rekey_le_rekey]
  | limit _ hl h =>
    exact isClosed_Icc.mem_of_tendsto hl (.of_forall h)

theorem Gen.rel (g : Gen P (a ⋈ b) R) : R.Rel (P.arr a) (P.arr b) := g.has

theorem gen_closed : IsClosed {X | Gen P a X} :=
  IsSeqClosed.isClosed (fun _ _ => Gen.limit)

theorem full (P : Palette S) (a) : Obj P a (P.arr a) :=
  ⟨.lo a, .hi a⟩

theorem Obj.within (g : Obj P a I) : I.Within (P.arr a) :=
  ⟨g.lo.has.1, g.hi.has.2⟩

theorem Obj.prod (g : Obj P a I) (h : Obj P b J) : Obj P (a ⋈ b) (I.prod J) :=
  ⟨g.lo.prod h.lo, g.hi.prod h.hi⟩

theorem Obj.quot (g : Obj P a I) (x : Gen P a X) : Obj P a (I.quot X) :=
  ⟨(x.inf g.hi).sup g.lo, g.hi⟩

theorem Obj.sub (g : Obj P a I) (x : Gen P a X) : Obj P a (I.sub X) :=
  ⟨g.lo, (x.inf g.hi).sup g.lo⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
