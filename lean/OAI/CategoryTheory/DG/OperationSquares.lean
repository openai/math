import OAI.CategoryTheory.DG.CartesianModules
import OAI.CategoryTheory.DG.DiagramRepresentations

/-!
Commuting squares compare operations and transport the defining equations of module representations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open RepLift TotalRepOver

section
universe v u
variable {C : Type u} [Category.{v} C] {A A' B B' D D' : C}

/-- Compare two operations by a commutative square. Verticals are the comparisons. -/
structure MapSquare (a : A ⟶ A') (b : B ⟶ B') (f : A ⟶ B) (g : A' ⟶ B') : Prop where
  square : f ≫ b = a ≫ g

attribute [reassoc] MapSquare.square

namespace MapSquare

variable {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'}
  {f f' : A ⟶ B} {g g' : A' ⟶ B'}

theorem upstairs (p : MapSquare a b f g) (q : MapSquare a b f' g') (e : g = g') :
    f ≫ b = f' ≫ b := by
  rw [p.square, e, q.square]

theorem downstairs (p : MapSquare a b f g) (q : MapSquare a b f' g') (e : f = f') :
    a ≫ g = a ≫ g' := by
  rw [← p.square, e, q.square]

theorem id (a : A ⟶ A') : MapSquare a a (𝟙 _) (𝟙 _) :=
  ⟨by rw [id_comp, comp_id]⟩

theorem comp {h : B ⟶ D} {i : B' ⟶ D'}
    (p : MapSquare a b f g) (q : MapSquare b d h i) :
    MapSquare a d (f ≫ h) (g ≫ i) :=
  ⟨by rw [assoc, q.square, p.square_assoc]⟩

variable [MonoidalCategory C]

theorem tensor {E E' : C} {e : E ⟶ E'} {h : D ⟶ E} {i : D' ⟶ E'}
    (p : MapSquare a b f g) (q : MapSquare d e h i) :
    MapSquare (a ⊗ₘ d) (b ⊗ₘ e) (f ⊗ₘ h) (g ⊗ₘ i) :=
  ⟨by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, p.square, q.square]⟩

theorem right (p : MapSquare a b f g) (d : D ⟶ D') :
    MapSquare (a ⊗ₘ d) (b ⊗ₘ d) (f ▷ D) (g ▷ D') := by
  simpa only [tensorHom_id] using p.tensor (id d)

theorem left (p : MapSquare a b f g) (d : D ⟶ D') :
    MapSquare (d ⊗ₘ a) (d ⊗ₘ b) (D ◁ f) (D' ◁ g) := by
  simpa only [id_tensorHom] using (id d).tensor p

theorem associator (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') :
    MapSquare ((a ⊗ₘ b) ⊗ₘ d) (a ⊗ₘ b ⊗ₘ d)
      (α_ _ _ _).hom (α_ _ _ _).hom :=
  ⟨(associator_naturality a b d).symm⟩

theorem unitLeft (a : A ⟶ A') :
    MapSquare a (𝟙 _ ⊗ₘ a) (λ_ _).inv (λ_ _).inv :=
  ⟨by simp⟩

theorem unitRight (a : A ⟶ A') :
    MapSquare a (a ⊗ₘ 𝟙 _) (ρ_ _).inv (ρ_ _).inv :=
  ⟨by simp⟩

end MapSquare

end

section

variable {C : Type*} [Category C] [MonoidalCategory C]
  {V W : Type} {loose : Bool} {j : V → W}
  {A : AlgebraDiagram V C} {B : AlgebraDiagram W C} {X : ModuleDiagram A loose}
    {Y : ModuleDiagram B loose}
  {a : AlgebraDiagram.Map j A B}

theorem AlgebraDiagram.Map.onMap (a : Map j A B) {x y} (f : VertexString.ActiveMap false x y) :
    MapSquare (a.app x) (a.app y) (A.map f) (B.map (f.relabel j)) :=
  ⟨a.maps.nat f⟩

theorem AlgebraDiagram.Map.onSplit (a : Map j A B) {x l r} (p : CutAt x l r) :
    MapSquare (a.app x) (a.app l ⊗ₘ a.app r) (A.split p) (B.split (p.relabel j)) :=
  ⟨(a.maps.split p).symm⟩

theorem AlgebraDiagram.Map.onUnit (a : Map j A B) (v) :
    MapSquare (a.app (VertexString.one v)) (𝟙 _) (A.unit v) (B.unit (j v)) :=
  ⟨by rw [comp_id, a.maps.unit]⟩

theorem ModuleDiagram.Map.onMap (u : Map a X Y) {x y} (f : VertexString.ActiveMap loose x y) :
    MapSquare (u.app x) (u.app y) (X.map f) (Y.map (f.relabel j)) :=
  ⟨u.maps.nat f⟩

theorem ModuleDiagram.Map.onSplit (u : Map a X Y) {x l r} (p : CutAt x l r) :
    MapSquare (u.app x) (a.app l ⊗ₘ u.app r) (X.split p) (Y.split (p.relabel j)) :=
  ⟨(u.maps.split p).symm⟩

end

section

variable {A A' B B' : TotalRep} {a : A ⟶ A'} {b : B ⟶ B'}
  {f f' : A ⟶ B} {g g' : A' ⟶ B'}

theorem MapSquare.cartesian
    (p : MapSquare a b f g) (q : MapSquare a b f' g')
    (hb : RepLift.Cartesian forgetRep b) (e : g = g') (u : f.base = f'.base) :
    f = f' :=
  hb.ext u (p.upstairs q e)

theorem MapSquare.cocartesian
    (p : MapSquare a b f g) (q : MapSquare a b f' g')
    (ha : Cocartesian forgetRep a) (e : f = f') (u : g.base = g'.base) :
    g = g' :=
  ha.ext u (p.downstairs q e)

end

namespace TotalRep

open DGModule

variable {X Y Z : TotalRep}

def HasLift (f : X.base ⟶ Y.base) (P : (X ⟶ Y) → Prop) :=
  ∃ g : X ⟶ Y, g.base = f ∧ P g

variable {f : X.base ⟶ Y.base} {P : (X ⟶ Y) → Prop}

private theorem HasLift.exists (h : HasLift f P) :
    ∃ u : X.rep ⟶ restrict f Y.rep, P ⟨f, u⟩ := by
  obtain ⟨g, rfl, hg⟩ := h
  exact ⟨g.hom, hg⟩

@[elab_without_expected_type]
def HasLift.out (h : HasLift f P) : X.rep ⟶ restrict f Y.rep :=
  h.exists.choose

theorem HasLift.spec (h : HasLift f P) : P ⟨f, h.out⟩ :=
  h.exists.choose_spec

section

variable {f : X.base ⟶ Y.base ⊗ Z.base}
  {P : (X ⟶ Y ⊗ Z) → Prop}

@[elab_without_expected_type]
def HasLift.split (h : HasLift f P) :
    X.rep ⟶ restrict f (externalTensor Y.rep Z.rep) := h.out

theorem HasLift.split_spec (h : HasLift f P) : P (tensorArrow f h.split) :=
  h.spec

end

section

variable {f : X.base ⟶ 𝟙_ DG.DGCat}
  {P : (X ⟶ 𝟙_ TotalRep) → Prop}

@[elab_without_expected_type]
def HasLift.unit (h : HasLift f P) : X.rep ⟶ restrict f scalar := h.out

theorem HasLift.unit_spec (h : HasLift f P) : P (unitArrow f h.unit) :=
  h.spec

end

variable {X' Y' : TotalRep}

theorem hasLift_cartesian (a : X ⟶ X') (b : Y ⟶ Y')
    (g : X' ⟶ Y') (h : MapSquare a.base b.base f g.base)
    (hb : RepLift.Cartesian forgetRep b) :
    HasLift f (fun r => MapSquare a b r g) := by
  obtain ⟨r, e, h'⟩ := (hb (a ≫ g) f h.square).exists
  exact ⟨r, e, ⟨h'⟩⟩

theorem hasLift_cocartesian (a : X' ⟶ X) (b : Y' ⟶ Y)
    (g : X' ⟶ Y') (h : MapSquare a.base b.base g.base f)
    (ha : Cocartesian forgetRep a) :
    HasLift f (fun r => MapSquare a b g r) := by
  obtain ⟨r, e, h'⟩ := (ha (g ≫ b) f h.square.symm).exists
  exact ⟨r, e, ⟨h'.symm⟩⟩

end TotalRep

/-! ## Segal transfer -/

namespace TotalRep

open DGModule

theorem fiberQuasi_tensorArrow {A B D : DG.DGCat} {M : DGModule A} {N : DGModule B} {P : DGModule D}
    (f : A ⟶ B ⊗ D) (g : M ⟶ restrict f (externalTensor N P)) :
    FiberQuasi (tensorArrow f g) ↔ WeakEq g := .rfl

end TotalRep

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

theorem AlgebraRep.segal_iff (K : AlgebraRep A) :
    K.Segal ↔ ∀ ⦃x l r⦄ (p : CutAt x l r), FiberQuasi (K.total.split p) :=
  forall₄_congr fun _ _ _ _ => (TotalRep.fiberQuasi_tensorArrow _ _).symm

theorem ModuleRep.segal_iff (M : ModuleRep K X) :
    M.Segal ↔ ∀ ⦃x l r⦄ (p : CutAt x l r), FiberQuasi (M.total.split p) :=
  forall₄_congr fun _ _ _ _ => (TotalRep.fiberQuasi_tensorArrow _ _).symm

theorem AlgebraRep.Map.quasi_iff (c : Map a K L) :
    c.Quasi ↔ ∀ x, FiberQuasi (c.total.app x) := .rfl

theorem ModuleRep.Map.quasi_iff (f : Map c u M N) :
    f.Quasi ↔ ∀ x, FiberQuasi (f.total.app x) := .rfl

theorem AlgebraRep.Segal.of_quasi (h : L.Segal) (g : c.Quasi) : K.Segal := by
  rw [segal_iff] at h ⊢
  rw [AlgebraRep.Map.quasi_iff] at g
  intro x l r p
  apply ((g l).tensor (g r)).cancel
  rw [← c.total.maps.split]
  exact (g x).comp (h _)

theorem ModuleRep.Segal.of_quasi (h : N.Segal) {f : Map c u M N} (hf : f.Quasi) (g : c.Quasi) :
    M.Segal := by
  rw [segal_iff] at h ⊢
  rw [AlgebraRep.Map.quasi_iff] at g
  rw [ModuleRep.Map.quasi_iff] at hf
  intro x l r p
  apply ((g l).tensor (hf r)).cancel
  rw [← f.total.maps.split]
  exact (hf x).comp (h _)

/-! ## Pointwise cartesianness -/

def AlgebraRep.Map.Cartesian (c : Map a K L) : Prop :=
  ∀ x, RepLift.Cartesian forgetRep (c.total.app x)

def ModuleRep.Map.Cartesian (f : Map c u M N) : Prop :=
  ∀ x, RepLift.Cartesian forgetRep (f.total.app x)

theorem AlgebraRep.Map.cartesian_iff (c : Map a K L) :
    c.Cartesian ↔ ∀ x, IsIso (c.app x) :=
  forall_congr' (fun x => TotalRepOver.cartesian_iff (c.total.app x))

theorem ModuleRep.Map.cartesian_iff (f : Map c u M N) :
    f.Cartesian ↔ ∀ x, IsIso (f.app x) :=
  forall_congr' (fun x => TotalRepOver.cartesian_iff (f.total.app x))

theorem AlgebraRep.Map.Cartesian.quasi (h : c.Cartesian) : c.Quasi :=
  (quasi_iff c).mpr fun x => FiberQuasi.ofCartesian (h x)

theorem ModuleRep.Map.Cartesian.quasi {f : Map c u M N} (h : f.Cartesian) : f.Quasi :=
  (quasi_iff f).mpr fun x => FiberQuasi.ofCartesian (h x)

theorem AlgebraRep.cartesian_refl (K : AlgebraRep A) : K.refl.Cartesian :=
  fun _ => Cartesian.ofIso (𝟙 _)

theorem ModuleRep.cartesian_refl (M : ModuleRep K X) : M.refl.Cartesian :=
  fun _ => Cartesian.ofIso (𝟙 _)

end

end OAI.CategoryTheory.DG
