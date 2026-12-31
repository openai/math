module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Dress

/-!
# Bath lists

Both vertical bundles and horizontal arrays. The latter are assembled at each
stage from boxes. An assigned energy per leaf is kept explicitly for use in
normalization and balance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal

/-- Shape of a bath. -/
inductive Loom (I V : Type)
  | one
  | vert (X : I → V) (e : I → ℝ)
  | hor (B : I → Box) (e : I → ℝ)
  | pair (a b : Loom I V)

variable {I V H K : Type}

namespace Loom

abbrev Palette (H : Type) : Loom I V → Type :=
  Loom.rec Unit (fun _ _ => ℝ≥0) (fun _ _ => H) (fun _ _ => Prod)

abbrev energy : Loom I V → I → ℝ :=
  Loom.rec (fun _ => 0) (fun _ e => e) (fun _ e => e)
    (fun _ _ f g i => f i + g i)

abbrev foldAt (box : Box → V) (i : I) : Loom I V → Fold V :=
  Loom.rec .one (fun X _ => .leaf (X i)) (fun B _ => .leaf (box (B i)))
    (fun _ _ => Fold.pair)

abbrev colorAt (box : Box → V) (i : I) (s : Loom I V) :
    s.Palette H → (s.foldAt box i).Palette :=
  Loom.rec (motive := fun t => t.Palette H → (t.foldAt box i).Palette)
    (fun _ => ()) (fun _ _ c => c) (fun _ _ _ => (0 : ℝ≥0))
    (fun _ _ f g c => (f c.1, g c.2)) s

end Loom

/-- A list of baths with position data. -/
structure Rack (I V H : Type) where
  shape : Loom I V
  color : shape.Palette H

variable {C : Ac.{0}} [Tensor C]

namespace Rack

abbrev one : Rack I V H := ⟨.one, ()⟩
abbrev vert (X : I → V) (e : I → ℝ) (c : ℝ≥0) : Rack I V H := ⟨.vert X e,c⟩
abbrev hor (B : I → Box) (e : I → ℝ) (x : H) : Rack I V H := ⟨.hor B e,x⟩
abbrev pair (f g : Rack I V H) : Rack I V H := ⟨.pair f.1 g.1, f.2, g.2⟩

abbrev energy (f : Rack I V H) : I → ℝ := f.shape.energy

/-- Finite-stage, forgetting horizontal charges. -/
abbrev dress (f : Rack I C H) (i : I) : Dress C :=
  ⟨_, f.shape.colorAt (Box.obj C) i f.color⟩

abbrev obj (f : Rack I C H) (i : I) := (f.dress i).obj

universe u

@[elab_as_elim]
abbrev ind {motive : Rack I V H → Sort u} (one : motive one)
    (vert : ∀ X e c, motive (vert X e c))
    (hor : ∀ B e x, motive (hor B e x))
    (pair : ∀ f g, motive f → motive g → motive (pair f g)) (r : Rack I V H) :
    motive r :=
  Loom.rec (motive := fun s => (c : s.Palette H) → motive ⟨s,c⟩)
    (fun _ => one) vert hor (fun _ _ f g c => pair _ _ (f c.1) (g c.2)) r.shape r.color

/-- Recolor via maps. -/
abbrev place (r : Rack I V H) (paint : ℝ≥0 → ℝ≥0) (move : H → K) : Rack I V K :=
  ⟨r.shape, ind (motive := fun s => s.shape.Palette K) () (fun _ _ => paint) (fun _ _ => move)
    (fun _ _ a b => (a,b)) r⟩

abbrev move (r : Rack I V H) (m : H → K) := r.place id m

/-- Vertical (horizontal charges zero). -/
def Flat [Zero H] (r : Rack I V H) : Prop :=
  ind (motive := fun _ => Prop) True (fun _ _ _ => True) (fun _ _ x => x = 0)
    (fun _ _ => And) r

end Rack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
