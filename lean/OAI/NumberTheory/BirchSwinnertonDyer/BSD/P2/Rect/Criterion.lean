module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.NullKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres

/-!
# Inputs and outputs of rectangle extension

`PairInputs` for a given normalized test: the K hypothesis for rectangles
on pairs of axes.

`SpareInputs` is the more general version, requiring each window to have
an enlargement with a spare axis. For an infinite set of axes,
`PairInputs` suffices.

Conclusion for each test: `NullOutputs`.

See `Rect.Extension` for the theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open SharedCat Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


section
variable [Abelian C] [Length C] [SubobjectComplete C]

/-- Input on an arbitrary window: single-pair K tests with the remaining
axes fixed at `r`. -/
def SliceInputs (r : Pole) (V : Net (I → Pole) C) : Prop :=
  ∀ e : Bool ↪ I, PairK 0 (factor Bool (mass r)) (slice V e (fun _ => r)) false true

/-- Have a spare axis: a rectangle system with one more axis, containing
the given window at a reference fiber (compatibility can be up to
postcomposing with an exact, length-preserving functor). -/
def Spare (r : Pole) (V : Net (I → Pole) C) : Prop :=
  ∃ (G : C ⥤ C) (W : Net (Option I → Pole) C),
    PreservesFiniteLimits G ∧ PreservesFiniteColimits G ∧ G.LenPres ∧
    BoxLaw 0 W ∧ SliceInputs r W ∧
    Nonempty (V ⋙ G ≅ slice W .some (fun _ => r))

end

section
variable {V W : Net (I → Pole) C}

/-- A natural transformation on arcs extending one on boxes. -/
structure ArcOver [Preadditive C] (o o' : I → ℝ) (α : V ⟶ W)
    {F G : Net (I → Arc Pole) C} (β : F ⟶ G) : Prop where
  arc_left : ArcLaw o F
  arc_right : ArcLaw o' G
  extends_arrow : ∃ (e : secsNet F ≅ V) (e' : secsNet G ≅ W),
    secsNat β ≫ e'.hom = e.hom ≫ α

/-- Surjective (split) after passing to the simultaneous obstruction
object; in duality this gives split injectivity. -/
def ObsSplit [Preadditive C] (o o' : I → ℝ) (α : V ⟶ W) : Prop :=
  ∀ {F G} (β : F ⟶ G), ArcOver o o' α β →
    ∀ B : I → Pole, IsSplitEpi (β.app (fun i => .obs (B i)))

/-- Same image law (through the seam increment) also after duality. -/
def DualImageLaw [Abelian C] (o o' : I → ℝ) (α : V ⟶ W) (s : SeamTuple I Seam) : Prop :=
  ∀ [SubobjectComplete Cᵒᵖ] {F G} (β : F ⟶ G), ArcOver o o' α β →
    ImageLaw (secsNat (dualNat 0 β)) s

end

abbrev Rows (I : Type*) := Stage.full.Rows I Seam

open Log
variable {A R : Type*} [Ring R] {r : Pole}
  {L : Plot R} {M : Support A R}
  (W : Scalar (RectLayout A Seam r) L M)
  (V : Scalar (NullLayout A Seam r) L M)

section
variable {I : Type} [Finite I]

/-- Test diagram on rectangles. -/
abbrev rectTest (T : Raw R ⥤ C) (k : I ↪ A) :=
  rawRect W.toScalarCore k ⋙ T

/-- Diagram curried by null tuples. -/
abbrev nullWin (k : I ↪ A) :=
  rawWin .full V.toScalarCore k

/-- Same, after a test. -/
abbrev nullTest (T : Raw R ⥤ C) (k : I ↪ A) :=
  nullWin V k ⋙ (Functor.whiskeringRight _ _ _).obj T

end

/-- Test-independent conclusions for the null system. -/
structure NullLaw : Prop where
  window : WindowLaw .full V.toScalarCore
  box {I : Type} [Finite I] (k : I ↪ A) (s : Rows I) :
    BoxLaw s.val.offset ((nullWin V k).obj s)
  obs {I : Type} [Finite I] (k : I ↪ A) {s t : Rows I} (h : s ≤ t) :
    ObsSplit s.val.offset t.val.offset ((nullWin V k).go h)
  obs' {I : Type} [Finite I] (k : I ↪ A) {s t : Rows I} (h : s ≤ t) :
    ObsSplit s.val.offset t.val.offset ((hereWin .full V.toScalarCore k).go h)

variable [Abelian C] [Length C] [SubobjectComplete C]
variable (T : Raw R ⥤ C)

/-- Input in a test on every ordered pair of axes. -/
def PairInputs : Prop :=
  ∀ k : Bool ↪ A, PairK 0 (factor Bool (mass r)) (rectTest W T k) false true

/-- Input with spares, also for finitely many global axes. -/
def SpareInputs : Prop :=
  ∀ {I : Type} [Finite I] (k : I ↪ A), Spare r (rectTest W T k)

structure NullOutputs : Prop where
  volume {I : Type} [Finite I] (k : I ↪ A) (s : Rows I) :
    VolumeLaw s.val.offset (factor I (mass r)) ((nullTest V T k).obj s)
  kernel {I : Type} [Finite I] (k : I ↪ A) (s : Rows I) :
    KernelLaw s.val.offset (factor I (mass r)) ((nullTest V T k).obj s)
  image {I : Type} [Finite I] (k : I ↪ A) {s t : Rows I} (h : s ≤ t) :
    ImageLaw ((nullTest V T k).go h) (t.val - s.val)
  raises {I : Type} [Finite I] (k : I ↪ A) {s t : Rows I} (h : s ≤ t) :
    Raises ((nullTest V T k).go h) (t.val - s.val)
  dual {I : Type} [Finite I] (k : I ↪ A) {s t : Rows I} (h : s ≤ t) :
    DualImageLaw s.val.offset t.val.offset ((nullTest V T k).go h) (t.val - s.val)
  propagate {I : Type} [Finite I] (k : I ↪ A) (s : Rows I)
    {i j : I} (h : i ≠ j) {p q g θ} {hg : 0 ≤ g} :
    Propagates 0 (rectTest W T ((duoAxes h).trans k)) false true p q hg θ →
    Propagates s.val.offset ((nullTest V T k).obj s) i j p q hg θ

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
