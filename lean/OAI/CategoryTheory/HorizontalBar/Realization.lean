import OAI.CategoryTheory.DG.SimplicialTotal.AlgebraRealization
import OAI.CategoryTheory.HorizontalBar.BarPresentation

/-!
Realization of simplicial algebras carries compatible maps, including the degree-zero inclusion and
the tensor comparison.
-/

namespace OAI.CategoryTheory.HorizontalBar.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG DG.SimplicialTotal
open scoped Whiskering DG.Ho
open Functor.LaxMonoidal

local notation "ice" => Functor.const HorizontalBar.SimplexOp

structure RealizationData where
  realize : (HorizontalBar.SimplexOp ⥤ BigradedDG.Morita.DGAlgebra) ⥤ BigradedDG.Morita.DGAlgebra
  [lax : realize.LaxBraided]
  ladder : Interchange realize
  calibrated : ladder.HomotopyInvariant
  square : NatTrans.IsMonoidal ladder.base
  leftConstantIso (A : BigradedDG.Morita.DGAlgebra) (x : HorizontalBar.SimplexOp ⥤ BigradedDG.Morita.DGAlgebra) :
    IsIso (μ realize ((ice).obj A) x)
  rightConstantIso (x : HorizontalBar.SimplexOp ⥤ BigradedDG.Morita.DGAlgebra) (A : BigradedDG.Morita.DGAlgebra) :
    IsIso (μ realize x ((ice).obj A))
  weakEq (x y : HorizontalBar.SimplexOp ⥤ BigradedDG.Morita.DGAlgebra) : WeakEq (μ realize x y)

def explicitData : RealizationData where
  realize := realizeAlg
  ladder := interchangeAlg
  calibrated := homotopyInvariantAlg
  square := inferInstanceAs (NatTrans.IsMonoidal constantAugAlg)
  leftConstantIso _ _ := inferInstance
  rightConstantIso _ _ := inferInstance
  weakEq := weakEq_μAlg

private theorem exists_data : ∃ x, x = explicitData := ⟨_, rfl⟩

def data := exists_data.choose

theorem data_eq : data = explicitData := exists_data.choose_spec

def functor := data.realize

instance : functor.LaxBraided := data.lax

def augmentedResolution : Interchange functor := data.ladder

theorem calibrated : augmentedResolution.HomotopyInvariant := data.calibrated

def constantOut : ice ⋙ functor ⟶ 𝟭 BigradedDG.Morita.DGAlgebra := augmentedResolution.base

instance : IsIso constantOut := augmentedResolution.base_iso

instance : NatTrans.IsMonoidal constantOut := data.square

instance (A : BigradedDG.Morita.DGAlgebra)
    (x : HorizontalBar.SimplexOp ⥤ BigradedDG.Morita.DGAlgebra) :
    IsIso (μ functor ((ice).obj A) x) := data.leftConstantIso A x

instance (x : HorizontalBar.SimplexOp ⥤ BigradedDG.Morita.DGAlgebra)
    (A : BigradedDG.Morita.DGAlgebra) :
    IsIso (μ functor x ((ice).obj A)) := data.rightConstantIso x A

theorem weakEq_tensorConstraint (x y) : WeakEq (μ functor x y) := data.weakEq x y

theorem homotopical : Homotopical functor := calibrated.homotopical

end

end OAI.CategoryTheory.HorizontalBar.Realization

/-! Across realization T, wires join algebras X to simplicial algebras x. -/

namespace OAI.CategoryTheory.HorizontalBar.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG DG.SimplicialTotal
open scoped Whiskering DG.Ho
open Functor.LaxMonoidal

attribute [local irreducible] functor

abbrev SimplicialAlgebra := HorizontalBar.SimplexOp ⥤ BigradedDG.Morita.DGAlgebra
local notation "ice" => Functor.const HorizontalBar.SimplexOp

def constantIn (X : BigradedDG.Morita.DGAlgebra) : X ⟶ functor.obj ((ice).obj X) :=
  inv (constantOut.app X)

instance (X : BigradedDG.Morita.DGAlgebra) : IsIso (constantIn X) := by
  unfold constantIn; infer_instance

@[reassoc]
lemma constantIn_base (X : BigradedDG.Morita.DGAlgebra) : constantIn X ≫ constantOut.app X = 𝟙 _ :=
  IsIso.inv_hom_id _

@[reassoc]
lemma base_constantIn (X : BigradedDG.Morita.DGAlgebra) : constantOut.app X ≫ constantIn X = 𝟙 _ :=
  IsIso.hom_inv_id _

lemma constantIn_map {X Y : BigradedDG.Morita.DGAlgebra} (f : X ⟶ Y) :
    f ≫ constantIn Y = constantIn X ≫ functor.map ((ice).map f) := by
  rw [← cancel_mono (constantOut.app _), assoc, assoc, constantIn_base]
  have h : functor.map ((ice).map f) ≫ constantOut.app Y =
    constantOut.app X ≫ f := constantOut.naturality f
  rw [h, constantIn_base_assoc, comp_id]

lemma constantIn_tensor (X Y : BigradedDG.Morita.DGAlgebra) :
    constantIn (X ⊗ Y) = (constantIn X ⊗ₘ constantIn Y) ≫
      μ functor _ _ ≫ functor.map (μ (ice) X Y) := by
  have h : (μ functor _ _ ≫ functor.map (μ (ice) X Y)) ≫ constantOut.app _ =
      (constantOut.app X ⊗ₘ constantOut.app Y) ≫ 𝟙 _ :=
    NatTrans.IsMonoidal.tensor (τ := constantOut) X Y
  rw [← cancel_mono (constantOut.app (X ⊗ Y)), constantIn_base, assoc, h, comp_id,
    tensorHom_comp_tensorHom, constantIn_base, constantIn_base, id_tensorHom_id]

variable {X Y Z W : BigradedDG.Morita.DGAlgebra} {x y z w : SimplicialAlgebra}

structure Comparison (X : BigradedDG.Morita.DGAlgebra) (x : SimplicialAlgebra) where
  map : X ⟶ functor.obj x

def constantComparison (X : BigradedDG.Morita.DGAlgebra) : Comparison X ((ice).obj X) :=
  ⟨constantIn X⟩

def identityComparison (x : SimplicialAlgebra) : Comparison (functor.obj x) x := ⟨𝟙 _⟩

def tensorComparisonMap (a : Comparison X x) (b : Comparison Y y) : Comparison (X ⊗ Y) (x ⊗ y) where
  map := (a.map ⊗ₘ b.map) ≫ μ functor _ _

variable {a : Comparison X x} {b : Comparison Y y} {c : Comparison Z z} {d : Comparison W w}

class Invertible (a : Comparison X x) : Prop where
  iso : IsIso a.map

attribute [instance] Invertible.iso

class EssentiallyConstant (a : Comparison X x) : Prop where
  iso_constant : ∃ X, Nonempty (x ≅ (ice).obj X)

instance constantComparison_invertible (X) : Invertible (Realization.constantComparison X) :=
  ⟨inferInstanceAs (IsIso (constantIn X))⟩

instance identityComparison_invertible (x) : Invertible (identityComparison x) :=
  ⟨inferInstanceAs (IsIso (𝟙 (functor.obj x)))⟩

instance constantComparison_essentiallyConstant (X) :
    EssentiallyConstant (Realization.constantComparison X) :=
  ⟨_, ⟨Iso.refl _⟩⟩

instance tensorComparisonMap_essentiallyConstant [EssentiallyConstant a] [EssentiallyConstant b] :
    EssentiallyConstant (tensorComparisonMap a b) := by
  obtain ⟨U, ⟨i⟩⟩ := EssentiallyConstant.iso_constant (a := a)
  obtain ⟨V, ⟨j⟩⟩ := EssentiallyConstant.iso_constant (a := b)
  exact ⟨U ⊗ V, ⟨(i ⊗ᵢ j) ≪≫ asIso (μ (ice) U V)⟩⟩

instance tensorComparisonMap_left [Invertible a] [Invertible b] [EssentiallyConstant a] :
    Invertible (tensorComparisonMap a b) := by
  obtain ⟨U, ⟨i⟩⟩ := EssentiallyConstant.iso_constant (a := a)
  have : IsIso (μ functor x y) := by
    have : IsIso (μ functor x y ≫ functor.map (i.hom ▷ₘ y)) := by
      rw [← μ_natural_left]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (functor.map (i.hom ▷ₘ y))
  exact ⟨inferInstanceAs (IsIso ((a.map ⊗ₘ b.map) ≫ μ functor x y))⟩

instance tensorComparisonMap_right [Invertible a] [Invertible b] [EssentiallyConstant b] :
    Invertible (tensorComparisonMap a b) := by
  obtain ⟨U, ⟨i⟩⟩ := EssentiallyConstant.iso_constant (a := b)
  have : IsIso (μ functor x y) := by
    have : IsIso (μ functor x y ≫ functor.map (x ◁ₘ i.hom)) := by
      rw [← μ_natural_right]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (functor.map (x ◁ₘ i.hom))
  exact ⟨inferInstanceAs (IsIso ((a.map ⊗ₘ b.map) ≫ μ functor x y))⟩

def inducedMap (a : Comparison X x) (b : Comparison Y y) [Invertible b] (f : x ⟶ y) :
    X ⟶ Y :=
  a.map ≫ functor.map f ≫ inv b.map

def CompatibleMap (a : Comparison X x) (b : Comparison Y y) (u : X ⟶ Y)
    (fam : ∀ i, x.obj i ⟶ y.obj i) : Prop :=
  ∃ f : x ⟶ y, f.app = fam ∧ u ≫ b.map = a.map ≫ functor.map f

namespace CompatibleMap

variable {u : X ⟶ Y} {fu : ∀ i, x.obj i ⟶ y.obj i}

lemma inducedMap (a : Comparison X x) (b : Comparison Y y) [Invertible b] (f : x ⟶ y) :
    CompatibleMap a b (Realization.inducedMap a b f) f.app :=
  ⟨f, rfl, by rw [Realization.inducedMap, assoc, assoc, IsIso.inv_hom_id, comp_id]⟩

lemma unique [Invertible b] (h : CompatibleMap a b u fu)
    {v fv} (k : CompatibleMap a b v fv)
    (e : ∀ i, fu i = fv i) : u = v := by

  obtain ⟨f, rfl, p⟩ := h
  obtain ⟨g, rfl, q⟩ := k
  rw [←cancel_mono b.map, p, q, NatTrans.ext (funext e)]

lemma square (f : x ⟶ y) (h : CompatibleMap a b u f.app) :
    u ≫ b.map = a.map ≫ functor.map f := by
  obtain ⟨g, e, p⟩ := h
  rw [p, NatTrans.ext e]

lemma weakEq [Invertible a] [Invertible b] (h : CompatibleMap a b u fu)
    (wf : ∀ i, WeakEq (fu i)) : WeakEq u := by
  obtain ⟨f, rfl, p⟩ := h
  rw [←(WeakEq.iso b.map).left, p]
  exact (WeakEq.iso _).comp (homotopical (f := f) wf)

lemma adjust (h : CompatibleMap a b u fu)
    {v fv} (bot : u = v) (top : ∀ i, fu i = fv i) :
    CompatibleMap a b v fv := by rwa [←bot,← funext top]

lemma identity (a : Comparison X x) : CompatibleMap a a (𝟙 _) (fun _ => 𝟙 _) :=
  ⟨𝟙 _, rfl, by rw [id_comp, functor.map_id, comp_id]⟩

lemma seq (h : CompatibleMap a b u fu) {v fv} (k : CompatibleMap b c v fv) :
    CompatibleMap a c (u ≫ v) (fun i => fu i ≫ fv i) := by
  obtain ⟨f, rfl, p⟩ := h
  obtain ⟨g, rfl, q⟩ := k
  exact ⟨f ≫ g, rfl, by rw [assoc, q, ←assoc, p, assoc, functor.map_comp]⟩

lemma constantMap (u : X ⟶ Y) :
    CompatibleMap (Realization.constantComparison X) (Realization.constantComparison Y) u
      (fun _ => u) :=
  ⟨(ice).map u, rfl, constantIn_map _⟩

lemma map (f : x ⟶ y) :
    CompatibleMap (identityComparison x) (identityComparison y) (functor.map f) f.app :=
  ⟨f, rfl, (comp_id _).trans (id_comp _).symm⟩

lemma pair (h : CompatibleMap a b u fu) {v fv} (k : CompatibleMap c d v fv) :
    CompatibleMap (tensorComparisonMap a c) (tensorComparisonMap b d) (u ⊗ₘ v)
      (fun i => fu i ⊗ₘ fv i) := by
  obtain ⟨f, rfl, p⟩ := h
  obtain ⟨g, rfl, q⟩ := k
  refine ⟨f ⊗ₘ g, rfl, ?_⟩
  dsimp only [tensorComparisonMap]
  rw [tensorHom_comp_tensorHom_assoc, p, q, ←tensorHom_comp_tensorHom, assoc, μ_natural, assoc]

lemma tensorRight (h : CompatibleMap a b u fu) (c : Comparison Z z) :
    CompatibleMap (tensorComparisonMap a c) (tensorComparisonMap b c) (u ▷ₘ _)
      (fun i => fu i ▷ₘ _) :=
  (h.pair (identity c)).adjust (tensorHom_id ..) fun _ => tensorHom_id ..

lemma tensorLeft (h : CompatibleMap a b u fu) (c : Comparison Z z) :
    CompatibleMap (tensorComparisonMap c a) (tensorComparisonMap c b) (_ ◁ₘ u)
      (fun i => _ ◁ₘ fu i) :=
  ((identity c).pair h).adjust (id_tensorHom ..) fun _ => id_tensorHom ..

lemma of_tensorConstant (X Y : BigradedDG.Morita.DGAlgebra) :
    CompatibleMap (tensorComparisonMap (Realization.constantComparison X)
        (Realization.constantComparison Y)) (Realization.constantComparison (X ⊗ Y)) (𝟙 _)
      (fun _ => 𝟙 _) := by
  refine ⟨μ (ice) X Y, rfl, ?_⟩
  dsimp only [tensorComparisonMap, Realization.constantComparison]
  rw [id_comp, constantIn_tensor, assoc]

lemma to_tensorConstant (X Y : BigradedDG.Morita.DGAlgebra) :
    CompatibleMap (Realization.constantComparison (X ⊗ Y)) (tensorComparisonMap
        (Realization.constantComparison X) (Realization.constantComparison Y)) (𝟙 _)
      (fun _ => 𝟙 _) := by
  refine ⟨Functor.OplaxMonoidal.δ (ice) X Y, rfl, ?_⟩
  dsimp only [tensorComparisonMap, Realization.constantComparison]
  rw [id_comp, constantIn_tensor, assoc, assoc, ←functor.map_comp, Functor.Monoidal.μ_δ,
      functor.map_id, comp_id]

lemma constantComparisonPair (u : X ⟶ Y ⊗ Z) :
    CompatibleMap (Realization.constantComparison X) (tensorComparisonMap
        (Realization.constantComparison Y) (Realization.constantComparison Z)) u (fun _ => u) :=
  ((constantMap u).seq (to_tensorConstant ..)).adjust (comp_id _) fun _ => comp_id _

lemma tensorConstraint (x y : SimplicialAlgebra) :
    CompatibleMap (tensorComparisonMap (identityComparison x) (identityComparison y))
      (identityComparison (x ⊗ y))
      (μ functor x y) (fun _ => 𝟙 _) := by
  refine ⟨𝟙 _, rfl, ?_⟩
  dsimp only [tensorComparisonMap, identityComparison]
  rw [functor.map_id, id_tensorHom_id, id_comp]

lemma unit (a : Comparison X x) :
    CompatibleMap (Realization.constantComparison (𝟙_ BigradedDG.Morita.DGAlgebra)) a (unitMap _)
      (fun _ => unitMap _) :=
  ⟨{ app := fun _ => unitMap _
     naturality := fun _ _ _ => InitialUnit.uniq .. }, rfl, InitialUnit.uniq ..⟩

lemma braid (a : Comparison X x) (b : Comparison Y y) :
    CompatibleMap (tensorComparisonMap a b) (tensorComparisonMap b a) (β_ _ _).hom
      (fun _ => (β_ _ _).hom) := by
  refine ⟨(β_ x y).hom, rfl, ?_⟩
  dsimp only [tensorComparisonMap]
  rw [assoc, Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]

lemma alpha (a : Comparison X x) (b : Comparison Y y) (c : Comparison Z z) :
    CompatibleMap (tensorComparisonMap (tensorComparisonMap a b) c)
      (tensorComparisonMap a (tensorComparisonMap b c))
      (α_ _ _ _).hom (fun _ => (α_ _ _ _).hom) := by
  refine ⟨(α_ x y z).hom, rfl, ?_⟩
  dsimp only [tensorComparisonMap]
  monoidal_diagram_light +full R => [associativity functor x y z]

lemma back (a : Comparison X x) (b : Comparison Y y) (c : Comparison Z z) :
    CompatibleMap (tensorComparisonMap a (tensorComparisonMap b c))
      (tensorComparisonMap (tensorComparisonMap a b) c)
      (α_ _ _ _).inv (fun _ => (α_ _ _ _).inv) := by
  refine ⟨(α_ x y z).inv, rfl, ?_⟩
  dsimp only [tensorComparisonMap]
  monoidal_diagram_light +full R => [associativity_inv functor x y z]

lemma interchange (a : Comparison X x) (b : Comparison Y y) (c : Comparison Z z)
    (d : Comparison W w) :
    CompatibleMap (tensorComparisonMap (tensorComparisonMap a b) (tensorComparisonMap c d))
      (tensorComparisonMap (tensorComparisonMap a c) (tensorComparisonMap b d))
      (tensorμ _ _ _ _) (fun _ => tensorμ _ _ _ _) :=
  (alpha _ _ _).seq <|
    ((back _ _ _).tensorLeft _).seq <|
      (((braid _ _).tensorRight _).tensorLeft _).seq <|
        ((alpha _ _ _).tensorLeft _).seq (back _ _ _)

lemma leftUnitor (a : Comparison X x) :
    CompatibleMap a (tensorComparisonMap (Realization.constantComparison
          (𝟙_ BigradedDG.Morita.DGAlgebra)) a)
      (λ_ _).inv (fun _ => (λ_ _).inv) := by
  refine ⟨(λ_ x).inv, rfl, ?_⟩
  dsimp only [tensorComparisonMap, Realization.constantComparison]
  rw [InitialUnit.uniq (constantIn _) (ε functor)]
  monoidal_diagram_light +full [left_unitality_inv functor x]

lemma rightUnitor (a : Comparison X x) :
    CompatibleMap a (tensorComparisonMap a (Realization.constantComparison
          (𝟙_ BigradedDG.Morita.DGAlgebra)))
      (ρ_ _).inv (fun _ => (ρ_ _).inv) := by
  refine ⟨(ρ_ x).inv, rfl, ?_⟩
  dsimp only [tensorComparisonMap, Realization.constantComparison]
  rw [InitialUnit.uniq (constantIn _) (ε functor)]
  monoidal_diagram_light +full [right_unitality_inv functor x]

lemma rightInclusion (a : Comparison X x) (b : Comparison Y y) :
    CompatibleMap b (tensorComparisonMap a b) (inRight _ _) (fun _ => inRight _ _) :=
  (leftUnitor _).seq ((unit _).tensorRight _)

end CompatibleMap

end

end OAI.CategoryTheory.HorizontalBar.Realization
