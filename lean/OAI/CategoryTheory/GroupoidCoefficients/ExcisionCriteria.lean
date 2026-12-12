import OAI.CategoryTheory.GroupoidCoefficients.EssentialSurjectivity
import OAI.CategoryTheory.GroupoidCoefficients.FreeFactors

/-!
Sufficient conditions for Beck–Chevalley on a free groupoid pushout, using extensions by leaves.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory DG OAI.Geometry.Skein.EnhancedSewing

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {X Y Z T : PresentedGroupoid}

/-- `Y` has one new leaf edge from each new vertex, and no further generators. -/
structure LeafExtension (F : X.V ⥤ Y.V) where
  φ : X.E → Y.E
  preservesGenerators : PreservesGenerators F φ
  L : Type
  newEdge : L → Y.E
  edges : Bijective (Sum.elim φ newEdge)
  vertices : Bijective (Sum.elim F.obj (Y.src ∘ newEdge))
  inner : L → X.V
  tgt (l) : Y.tgt (newEdge l) = F.obj (inner l)

namespace LeafVertices

variable {U : Type} [Groupoid.{0} U] {F : X.V ⥤ U} [F.IsEquivalence] (W : LeafVertices F)

def enlargedGroupoid : PresentedGroupoid :=
  ⟨U, W.extend X.generators, W.extend_free X.free⟩

abbrev inclusion (W : LeafVertices F) : X.V ⥤ W.enlargedGroupoid.V := F

def leafExtension : LeafExtension W.inclusion where
  φ := Sum.inl
  preservesGenerators := ⟨fun _ => rfl, fun _ => rfl, fun e => by
    show F.map _ = 𝟙 _ ≫ F.map (X.edge e) ≫ 𝟙 _
    simp⟩
  L := W.L
  newEdge := Sum.inr
  edges := by
    have eq : Sum.elim Sum.inl Sum.inr = (id : X.E ⊕ W.L → _) := by funext x; cases x <;> rfl
    exact eq.symm ▸ Function.bijective_id
  vertices := W.cover
  inner := W.inner
  tgt _ := rfl

end LeafVertices

namespace SquareIndexing
variable {i : X.V ⥤ Y.V} {j : X.V ⥤ Z.V} {u : Y.V ⥤ T.V} {v : Z.V ⥤ T.V}
    (s : SquareIndexing i j u v)

abbrev nw : PresentedGroupoid := ⟨InducedGroupoid s.x, _, s.fX⟩

abbrev ne : PresentedGroupoid := ⟨InducedGroupoid s.y, _, s.fL⟩

abbrev sw : PresentedGroupoid := ⟨InducedGroupoid s.z, _, s.fR⟩

abbrev se : PresentedGroupoid := ⟨InducedGroupoid s.t, _, s.fT⟩

abbrev north : s.nw.V ⥤ s.ne.V := (mapIndices i s.x s.y s.hi).functor

abbrev west  : s.nw.V ⥤ s.sw.V := (mapIndices j s.x s.z s.hj).functor

abbrev east  : s.ne.V ⥤ s.se.V := (mapIndices u s.y s.t s.hu).functor

abbrev south : s.sw.V ⥤ s.se.V := (mapIndices v s.z s.t s.hv).functor

theorem preservesGenerators_north : PreservesGenerators s.north Empty.elim :=
  ⟨fun e => Empty.elim e, fun e => Empty.elim e, fun e => Empty.elim e⟩

theorem preservesGenerators_east : PreservesGenerators s.east Sum.inl :=
  ⟨fun _ => rfl, fun _ => rfl, fun e => by
    change _ = 𝟙 _ ≫ s.east.map (s.ne.edge e) ≫ 𝟙 _
    simp⟩

theorem preservesGenerators_south : PreservesGenerators s.south Sum.inr :=
  ⟨fun _ => rfl, fun _ => rfl, fun e => by
    change _ = 𝟙 _ ≫ s.south.map (s.sw.edge e) ≫ 𝟙 _
    simp⟩

end SquareIndexing

namespace GroupoidSystem
open DG.DGCat

structure ExcisionCriteria (D : GroupoidSystem S) (B : GroupSplitting h S R) : Prop where
  fullyFaithfulOnLeaves {X Y : PresentedGroupoid} (F : X.V ⥤ Y.V) (l : LeafExtension F) :
    QuasiFullyFaithful (D.mapCategory B F)
  squareIndexing {X Y Z T : PresentedGroupoid} {i : X.V ⥤ Y.V} {j : X.V ⥤ Z.V}
    {u : Y.V ⥤ T.V} {v : Z.V ⥤ T.V}
    (s : SquareIndexing i j u v) (e : i ⋙ u = j ⋙ v) :
    BeckChevalley (D.mapCategory B s.north) (D.mapCategory B s.west)
      (D.mapCategory B s.east) (D.mapCategory B s.south)

namespace ExcisionCriteria
variable {D : GroupoidSystem S} {B : GroupSplitting h S R} (t : D.ExcisionCriteria B)
include t

theorem inj (F : X.V ⥤ Y.V) [F.IsEquivalence] (i : Function.Injective F.obj) :
    QuasiFullyFaithful (D.mapCategory B F) := by
  let W := LeafVertices.complement F i
  let G : W.enlargedGroupoid.V ⥤ Y.V := 𝟭 _
  have := D.iso_mapCategory B G ⟨𝟭 _, rfl, rfl⟩
  have a := t.fullyFaithfulOnLeaves W.inclusion W.leafExtension
  change QuasiFullyFaithful (D.mapCategory B (W.inclusion ⋙ G))
  rw [mapCategory_comp]
  exact a.comp (dk_iso (D.mapCategory B G)).1

theorem dk (r : D.PreservesEssSurj B) (F : X.V ⥤ Y.V) [F.IsEquivalence] :
    DKEquivalence (D.mapCategory B F) := by
  refine ⟨?_, r F⟩
  let i := Sum.elim F.obj id
  let f : X.V ⥤ InducedGroupoid i :=
    { obj := Sum.inl
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }
  let g : Y.V ⥤ InducedGroupoid i :=
    { obj := Sum.inr
      map a := a
      map_id _ := rfl
      map_comp _ _ := rfl }
  have hi : Function.Injective g.obj := Sum.inr_injective
  have hf : f.IsEquivalence :=
    ⟨⟨fun e => F.map_injective e⟩, ⟨F.map_surjective⟩,
      (meetsComponents_iff f).mp fun x =>
        ((meetsComponents_iff F).mpr inferInstance) (i x)⟩
  have hg : g.IsEquivalence :=
    ⟨⟨fun e => e⟩, ⟨fun a => ⟨a, rfl⟩⟩,
      (meetsComponents_iff g).mp (fun x => ⟨i x, ⟨show i x ⟶ i x from 𝟙 _⟩⟩)⟩
  let W := LeafVertices.complement g hi
  let f' : X.V ⥤ W.enlargedGroupoid.V := f
  let p : W.enlargedGroupoid.V ⥤ Y.V := toAmbient i
  have : f'.IsEquivalence := hf
  have : W.inclusion.IsEquivalence := hg
  have mg : DKEquivalence (D.mapCategory B W.inclusion) :=
    ⟨t.fullyFaithfulOnLeaves _ W.leafExtension, r _⟩
  have mp : QuasiFullyFaithful (D.mapCategory B p) := by
    refine QuasiFullyFaithful.right ?_ mg.morita
    rw [← D.mapCategory_comp]
    change QuasiFullyFaithful (D.mapCategory B (𝟭 Y.V))
    rw [mapCategory_id]; exact (dk_iso _).1
  change QuasiFullyFaithful (D.mapCategory B (f' ⋙ p))
  rw [mapCategory_comp]
  exact (t.inj f' Sum.inl_injective).comp mp

theorem hasExcision (r : D.PreservesEssSurj B) : D.HasExcision B where
  preservesEssSurj := r
  dk _ _ F := t.dk r F
  bc {X Y Z T i j u v} w := by
    obtain ⟨s⟩ := w.squareIndexing
    let a : s.nw.V ⥤ X.V := toAmbient s.x
    let b : s.ne.V ⥤ Y.V := toAmbient s.y
    let c : s.sw.V ⥤ Z.V := toAmbient s.z
    let d : s.se.V ⥤ T.V := toAmbient s.t
    have : a.IsEquivalence := s.eX
    have : b.IsEquivalence := s.eY
    have : c.IsEquivalence := s.eZ
    have : d.IsEquivalence := s.eT
    have small := t.squareIndexing s w.comm
    refine (BeckChevalley.morita_iff small.sq ?_ (t.dk r a).morita (t.dk r b).morita
      (t.dk r c).morita (t.dk r d).morita ?_ ?_ ?_ ?_).mp small
    · exact ⟨by rw [← mapCategory_comp, ← mapCategory_comp, w.comm]⟩
    all_goals rw [← mapCategory_comp, ← mapCategory_comp]
    · exact congrArg (D.mapCategory B) (mapIndices_toAmbient i s.x s.y s.hi)
    · exact congrArg (D.mapCategory B) (mapIndices_toAmbient j s.x s.z s.hj)
    · exact congrArg (D.mapCategory B) (mapIndices_toAmbient u s.y s.t s.hu)
    · exact congrArg (D.mapCategory B) (mapIndices_toAmbient v s.z s.t s.hv)

end ExcisionCriteria
end GroupoidSystem

end

end OAI.CategoryTheory.GroupoidCoefficients
