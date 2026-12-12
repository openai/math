import OAI.CategoryTheory.DG.MarkedComparison
import OAI.CategoryTheory.DG.SingletonDecomposition
import OAI.Geometry.ExoticSphere.Charge.SewingData

/-!
Compatible singleton comparisons assemble the generating families in a tensor product of categories.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG Charge.Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open _root_.OAI.Geometry.ExoticSphere.Incidence (Seam Slot)
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

structure BasedEquivalence (S T : Morita.BundledCategory) (vac : S) (empty : T) where
  k : S.underlying.indexed ⟶ T.underlying.indexed
  dk : MarkedDG.DKEquivalence k
  eq : k.obj vac = empty

namespace BasedEquivalence

variable {S T : Morita.BundledCategory} {vac : S} {empty : T} (i : BasedEquivalence S T vac empty)

abbrev obj : S → T := i.k.obj

abbrev op : S ⥤ₕ T := ⟨i.k.obj, i.k.rep⟩

theorem ff : i.op.underlying.FullyFaithful := by
  suffices MarkedDG.QuasiFullyFaithful i.k.rep.markedMap from this
  rw [MarkedDG.rep_marked]
  exact i.dk.qff

theorem like {x y : S} :
    T.Isomorphic (i.obj x) (i.obj y) ↔ S.Isomorphic x y :=
  ⟨.lift i.ff, .map i.op⟩

theorem orthogonal_iff {x y : S} :
    T.Orthogonal (i.obj x) (i.obj y) ↔ S.Orthogonal x y :=
  ⟨.reflect i.ff, .send i.ff⟩

theorem via {x y : S} :
    T.DiagonalRetract (i.obj x) (i.obj y) ↔ S.DiagonalRetract x y :=
  Morita.BundledCategory.DiagonalRetract.map_iff i.op i.ff

theorem cover (y : T) : ∃ x, T.Isomorphic (i.obj x) y := by
  obtain ⟨x, _, h⟩ := i.dk.cover y
  exact ⟨x, ⟨h.iso.symm⟩⟩

theorem gen : T.Generates i.obj := by
  rw [Morita.BundledCategory.generates_iff]
  intro y
  obtain ⟨x, e⟩ := i.cover y
  exact Morita.BundledCategory.BuiltFrom.isomorphic (.of ⟨x, rfl⟩) e

theorem generates {Ix : Type*} (g : Ix → S) (h : S.Generates g) :
    T.Generates (fun a => i.obj (g a)) :=
  h.transOp i.op i.gen

theorem reflects {Ix : Type*} (g : Ix → S) (h : T.Generates (fun a => i.obj (g a))) :
    S.Generates g := by
  rw [Morita.BundledCategory.generates_iff]
  intro x
  apply (Morita.BundledCategory.BuiltFrom.map_iff i.op i.ff).mp
  exact (h.builtFrom _).mono (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩)

end BasedEquivalence

def RealizesAction (X : SplitDiagram (TermContext SignedColor) DGCat)
    (x y : ContextPresentation SignedColor)
    {S T : Morita.BundledCategory}
    (sx : S → (X.obj x.ctx).Obj) (sy : T → (X.obj y.ctx).Obj)
    {f : (x.sum y).toInputs ⟶ x.toInputs} (hf : Inputs.Total f)
    (act : (S.tensorProduct T) → S) : Prop :=
  ∀ (a : S) (b : T), ∃ z,
    ((X.obj x.ctx).bundled.tensorProduct (X.obj y.ctx).bundled).Isomorphic
      ((X.splitSum x y).obj z) (sx a, sy b) ∧
    (X.obj x.ctx).bundled.Isomorphic
      ((X.totalMap (x.sum y) x hf).obj z) (sx (act (a, b)))

theorem isomorphic_map {A B : DGCat} (f : A ⟶ B) {x y} (h : A.bundled.Isomorphic x y) :
    B.bundled.Isomorphic (f.obj x) (f.obj y) := h.map (DGCat.quasiFunctor f)

open MonoidalCategory in
private theorem descends {A B C : DGCat} (f : A ⟶ B ⊗ C) (ff : DGCat.QuasiFullyFaithful f)
    {x y u v}
    (a : B.bundled.Isomorphic (f.obj x).1 u) (b : C.bundled.Isomorphic (f.obj x).2 v)
    (h : (B.bundled.tensorProduct C.bundled).Isomorphic (f.obj y) (u, v)) :
      A.bundled.Isomorphic x y :=
  .lift (F := DGCat.quasiFunctor f) ((DGCat.qff_iff_quasiFunctor f).mp ff)
    (show (B.bundled.tensorProduct C.bundled).Isomorphic (f.obj x) (f.obj y) from
      .trans ⟨a.some.tensor b.some⟩ h.symm)

theorem RealizesAction.at_like
    {X : SplitDiagram (TermContext SignedColor) DGCat} {x y : ContextPresentation SignedColor}
    {S T : Morita.BundledCategory}
    {sx : S → (X.obj x.ctx).Obj} {sy : T → (X.obj y.ctx).Obj}
    {f : (x.sum y).toInputs ⟶ x.toInputs} {hf : Inputs.Total f}
    {act : (S.tensorProduct T) → S}
    (h : RealizesAction X x y sx sy hf act) (r : X.FullyFaithfulSurjSplits)
    (a : S) (b : T) (z)
    (ha : (X.obj x.ctx).bundled.Isomorphic ((X.splitSum x y).obj z).1 (sx a))
    (hb : (X.obj y.ctx).bundled.Isomorphic ((X.splitSum x y).obj z).2 (sy b)) :
    (X.obj x.ctx).bundled.Isomorphic
      ((X.totalMap (x.sum y) x hf).obj z) (sx (act (a, b))) := by
  obtain ⟨w, k, p⟩ := h a b
  apply Morita.BundledCategory.Isomorphic.trans _ p
  apply isomorphic_map
  exact descends (X.splitSum x y) (r (x.cuts y)).1 ha hb k

structure ActionComparison (F : CollarData H b pin P)
    (Y : SplitDiagram (TermContext Color) DGCat) where
  splitSurjective : Y.FullyFaithfulSurjSplits
  band : BasedEquivalence F.annular.category ((GluingSquare.signedColor Y).obj ctx⟦.band⟧).bundled F.annular.unit
    (Y.distinguishedObj ctx⟦.band⟧)
  vertexComparison (i : Incidence.Seam) : BasedEquivalence (F.v i).category ((GluingSquare.signedColor Y).obj ctx⟦vertex i⟧).bundled (F.v i).unit
    (Y.distinguishedObj ctx⟦.vertex i⟧)
  step (t : TorusMatrix) (x : F.annular.category) :
    ((GluingSquare.signedColor Y).obj ctx⟦.band⟧).bundled.Isomorphic
      (((GluingSquare.signedColor Y).totalMap (atom .band) (atom .band) (VertexActions.total_step t)).obj (band.obj x))
      (band.obj ((F.annular.through t).act.obj x))
  stack :
    RealizesAction (S := F.annular.category) (T := F.annular.category)
      (GluingSquare.signedColor Y) (atom .band) (atom .band) band.obj band.obj
      VertexActions.total_stack F.annular.stack.act.obj
  merge (i : Incidence.Seam) (d : IncidentSlots i) :
    RealizesAction (S := (F.v i).category) (T := F.annular.category)
      (GluingSquare.signedColor Y) (atom (vertex i)) (atom .band) (vertexComparison i).obj band.obj
      (VertexActions.total_merge (vertex i) d) ((F.v i).collar d).act.obj

structure AmbientComparison (Y : SplitDiagram (TermContext Color) DGCat) (m : Bool)
    (S : Morita.BundledCategory) (vac : S) where
  ambient : BasedEquivalence S (Y.obj ctx⟦.ambient m⟧).bundled vac (Y.distinguishedObj ctx⟦.ambient m⟧)

  dense : (Y.obj ctx⟦.ambient m⟧).bundled.Generates (GluingSquare.fromVertices Y m).obj

/-- Orthogonality test. -/
def GeneratorsCompatible (Y : SplitDiagram (TermContext Color) DGCat) (m : Bool) : Prop :=
  ∀ (I : Type) (g : I → (Y.obj (GluingSquare.Incidences' m).ctx).Obj),
    (Y.obj (GluingSquare.Incidences' m).ctx).bundled.Generates g →
    Pairwise (fun i j => (Y.obj (GluingSquare.Incidences' m).ctx).bundled.Orthogonal (g i) (g j)) →
    ∀ x y,
      (∀ i, (Y.obj (GluingSquare.Vertices' m).ctx).bundled.Orthogonal x
          ((GluingSquare.toVertices Y m).obj (g i)) ∨
        (Y.obj GluingSquare.Bands'.ctx).bundled.Orthogonal ((GluingSquare.toSlots Y m).obj (g i)) y) →
      (Y.obj ctx⟦.ambient m⟧).bundled.Orthogonal ((GluingSquare.fromVertices Y m).obj x)
        ((GluingSquare.fromSlots Y m).obj y)

def HasGeneratingFamily (Y : SplitDiagram (TermContext Color) DGCat) (m : Bool) : Prop :=
  ∃ (I : Type) (g : I → (Y.obj (GluingSquare.Incidences' m).ctx).Obj) (zero : I),
    (Y.obj (GluingSquare.Incidences' m).ctx).bundled.Generates g ∧
    Pairwise (fun i j => (Y.obj (GluingSquare.Incidences' m).ctx).bundled.Orthogonal (g i) (g j)) ∧
    g zero = Y.distinguishedObj (GluingSquare.Incidences' m).ctx ∧
    ∀ i, i ≠ zero →
      (Y.obj (GluingSquare.Vertices' m).ctx).bundled.Orthogonal (Y.distinguishedObj _)
        ((GluingSquare.toVertices Y m).obj (g i)) ∨
      (Y.obj GluingSquare.Bands'.ctx).bundled.Orthogonal ((GluingSquare.toSlots Y m).obj (g i))
        (Y.distinguishedObj _)

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace SlotAction

open OAI.CategoryTheory.DG _root_.CategoryTheory

structure SegalReplacement (X : SplitDiagram (TermContext Color) DGCat) where
  Y : SplitDiagram (TermContext Color) DGCat
  f : X ⟶ Y
  weakEquivalence : WeakEq f
  fullyFaithfulSurjSplits : Y.FullyFaithfulSurjSplits
  perfectClosed (c : Color) : (Y.obj ctx⟦c⟧).bundled.IsComplete

class HasSegalReplacements : Prop where
  realize (X : SplitDiagram (TermContext Color) DGCat) (h : X.Segal) : Nonempty (SegalReplacement X)

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG Charge.Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open _root_.OAI.Geometry.ExoticSphere.Incidence (Seam Slot)
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

variable {ι : Type} {S T : ι → Morita.BundledCategory} {U : Morita.BundledCategory}

structure TensorDecomposition (S : ι → Morita.BundledCategory) (U : Morita.BundledCategory) where
  factors : ι → Morita.BundledCategory
  projection (i : ι) : U → factors i
  axes : Morita.BundledCategory.ProductDecomposition projection
  empty (i : ι) : S i
  basepoint (i : ι) : factors i
  app (i : ι) : BasedEquivalence (S i) (factors i) (empty i) (basepoint i)

namespace TensorDecomposition
variable (k : TensorDecomposition S U)

def tensorObject (x : ∀ i, S i) : U :=
  (k.axes.onto (fun i => (k.app i).obj (x i))).choose

theorem projection_tensorObject (x : ∀ i, S i) (i) :
    k.projection i (k.tensorObject x) = (k.app i).obj (x i) :=
  (k.axes.onto _).choose_spec _

theorem like_tensorObject (a : U) (x : ∀ i, S i)
    (h : ∀ i, (k.factors i).Isomorphic (k.projection i a) ((k.app i).obj (x i))) :
    U.Isomorphic a (k.tensorObject x) :=
  k.axes.isomorphic (fun i => by rw [k.projection_tensorObject]; exact h i)

theorem tensorObject_like (a : U) (x : ∀ i, S i)
    (h : ∀ i, k.projection i a = (k.app i).obj (x i)) :
    U.Isomorphic (k.tensorObject x) a :=
  (k.like_tensorObject a x (fun i => by rw [h]; exact .refl _ _)).symm

theorem like {x y : ∀ i, S i}
    (h : ∀ i, (S i).Isomorphic (x i) (y i)) :
    U.Isomorphic (k.tensorObject x) (k.tensorObject y) :=
  k.like_tensorObject _ _ (fun i => by rw [k.projection_tensorObject]; exact (k.app i).like.mpr (h i))

theorem orthogonal_of_factor (x y : ∀ i, S i) (i : ι) (h : (S i).Orthogonal (x i) (y i)) :
    U.Orthogonal (k.tensorObject x) (k.tensorObject y) := by
  apply k.axes.orthogonal i
  rw [k.projection_tensorObject, k.projection_tensorObject]
  exact (k.app i).orthogonal_iff.mpr h

theorem via {x y : ∀ i, S i}
    (h : ∀ i, (S i).DiagonalRetract (x i) (y i)) :
    U.DiagonalRetract (k.tensorObject x) (k.tensorObject y) := by
  apply k.axes.diagonalRetract
  intro i
  rw [k.projection_tensorObject, k.projection_tensorObject]
  exact (k.app i).via.mpr (h i)

theorem compatible {p : ∀ i, S i → Prop} {x : ∀ i, S i}
    (h : ∀ i, (S i).DiagonalGenerated (x i) (p i)) :
    U.DiagonalGenerated (k.tensorObject x) (fun a => ∃ y, (∀ i, p i (y i)) ∧ a =
        k.tensorObject y) := by
  have h' : ∀ i, (k.factors i).DiagonalGenerated (k.projection i (k.tensorObject x))
      (fun a => ∃ y, p i y ∧ a = (k.app i).obj y) := by
    intro i
    rw [k.projection_tensorObject]
    exact (h i).map (k.app i).op
  apply (k.axes.diagonalGenerated h').trans
  intro a ha
  choose y hy e using ha
  exact (k.like_tensorObject a y (fun i => by rw [e]; exact .refl _ _)).diagonalRetract.use
    ⟨y, hy, rfl⟩

theorem gen {Xi : ι → Type*} (g : ∀ i, Xi i → S i)
    (gen : ∀ i, (S i).Generates (g i)) :
    U.Generates (fun x : ∀ i, Xi i => k.tensorObject (fun i => g i (x i))) :=

  k.axes.generates (fun i x => (k.app i).obj (g i x))
    (fun i => (k.app i).generates (g i) (gen i))
    _ (fun _ i => by rw [k.projection_tensorObject]; exact .refl _ _)

end TensorDecomposition

namespace ActionComparison

variable (c : ActionComparison F Y)

include c in
theorem splitSurjectiveSignedColor : (GluingSquare.signedColor Y).FullyFaithfulSurjSplits :=
  c.splitSurjective.pull GluingSquare.rename.preservesSlots.toPreservesCuts

abbrev ContextCategory (Y : SplitDiagram (TermContext Color) DGCat)
    (x : ContextPresentation SignedColor) :=
  ((GluingSquare.signedColor Y).obj x.ctx).bundled

abbrev chosenTensor (Y : SplitDiagram (TermContext Color) DGCat)
    (x : ContextPresentation SignedColor) :
    ContextCategory Y x :=
  Y.distinguishedObj (x.post VertexColor.color).ctx

abbrev singletonFactors (x : ContextPresentation SignedColor) (W : x.ι → Morita.BundledCategory)
    (vac : ∀ i, W i)
    (k : ∀ i, BasedEquivalence (W i) ((GluingSquare.signedColor Y).obj ctx⟦x.color i⟧).bundled
      (vac i) (Y.distinguishedObj ctx⟦(x.color i).color⟧)) : TensorDecomposition W (ContextCategory Y x) where
  factors i := ((GluingSquare.signedColor Y).obj ctx⟦x.color i⟧).bundled
  projection := (GluingSquare.signedColor Y).componentAt x
  axes := c.splitSurjectiveSignedColor.axes x
  empty := vac
  basepoint i := Y.distinguishedObj ctx⟦(x.color i).color⟧
  app := k

theorem projection_chosenTensor (Y : SplitDiagram (TermContext Color) DGCat)
    (x : ContextPresentation SignedColor) (i) :
    (GluingSquare.signedColor Y).componentAt x i (chosenTensor Y x) =
      Y.distinguishedObj ctx⟦(x.color i).color⟧ :=
  (Y.componentAt_recast GluingSquare.changeOfColors x i (chosenTensor Y x)).symm.trans
    (Y.componentAt_distinguishedObj (x.post VertexColor.color) i)

theorem like_chosenTensor (x : ContextPresentation SignedColor) (W : x.ι → Morita.BundledCategory)
    (vac : ∀ i, W i)
    (k : ∀ i, BasedEquivalence (W i) ((GluingSquare.signedColor Y).obj ctx⟦x.color i⟧).bundled
      (vac i) (Y.distinguishedObj ctx⟦(x.color i).color⟧)) :
    (ContextCategory Y x).Isomorphic ((c.singletonFactors x W vac k).tensorObject vac)
      (chosenTensor Y x) := by

  apply TensorDecomposition.tensorObject_like
  intro i
  have e : (GluingSquare.signedColor Y).componentAt x i (chosenTensor Y x) = (k i).obj (vac i) :=
    (projection_chosenTensor Y x i).trans (k i).eq.symm
  exact e

abbrev verticesEquiv (m : Bool) :
    TensorDecomposition (fun i : SlotAction.live m => (F.v i).category)
      (ContextCategory Y (GluingSquare.Vertices m)) :=
  c.singletonFactors (GluingSquare.Vertices m) _ _ (fun i => c.vertexComparison i)

abbrev incidencesEquiv (m : Bool) :
    TensorDecomposition (fun _ : SlotAction.Incidence m => F.annular.category)
      (ContextCategory Y (GluingSquare.Incidences m)) :=
  c.singletonFactors (GluingSquare.Incidences m) _ _ (fun _ => c.band)

abbrev slotsEquiv :
    TensorDecomposition (fun _ : ExoticSphere.Incidence.Slot => F.annular.category)
      (ContextCategory Y GluingSquare.Bands) :=
  c.singletonFactors GluingSquare.Bands _ _ (fun _ => c.band)

theorem chosenTensorL (m : Bool) :
    (ContextCategory Y (GluingSquare.Vertices m)).Isomorphic
      ((c.verticesEquiv m).tensorObject (fun i => (F.v i).unit))
        (chosenTensor Y (GluingSquare.Vertices m)) :=
  c.like_chosenTensor ..

theorem chosenTensorA (m : Bool) :
    (ContextCategory Y (GluingSquare.Incidences m)).Isomorphic
      ((c.incidencesEquiv m).tensorObject (fun _ => F.annular.unit))
        (chosenTensor Y (GluingSquare.Incidences m)) :=
  c.like_chosenTensor ..

theorem chosenTensorT :
    (ContextCategory Y GluingSquare.Bands).Isomorphic
      (c.slotsEquiv.tensorObject (fun _ => F.annular.unit)) (chosenTensor Y GluingSquare.Bands) :=
  c.like_chosenTensor ..

end ActionComparison
end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG Charge.Collar _root_.CategoryTheory
open Decomposition Skein.EnhancedSewing AnnularWords Manifold.TorusGluing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open _root_.OAI.Geometry.ExoticSphere.Incidence (Seam Slot)
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {Y : SplitDiagram (TermContext Color) DGCat} {m : Bool}

structure ProductCover {ι : Type} (W : ι → Morita.BundledCategory) (S : Morita.BundledCategory)
    (vac : S) where
  U : Morita.BundledCategory
  V : Morita.BundledCategory
  decomposition : TensorDecomposition W U
  action : U ⥤ₕ V
  empty : V
  comparison : BasedEquivalence S V vac empty

namespace ProductCover

variable {ι : Type} {W : ι → Morita.BundledCategory} {S : Morita.BundledCategory} {vac : S}
  (p : ProductCover W S vac)

def send (x : ∀ i, W i) : S :=
  (p.comparison.cover (p.action.obj (p.decomposition.tensorObject x))).choose

theorem like (x : ∀ i, W i) :
    p.V.Isomorphic (p.comparison.obj (p.send x)) (p.action.obj (p.decomposition.tensorObject x)) :=
  (p.comparison.cover _).choose_spec

theorem match_read (x : ∀ i, W i) (a : p.U)
    (h : ∀ i, (p.decomposition.factors i).Isomorphic (p.decomposition.projection i a)
        ((p.decomposition.app i).obj (x i))) :
    p.V.Isomorphic (p.comparison.obj (p.send x)) (p.action.obj a) :=
  (p.like x).trans ((p.decomposition.like_tensorObject a x h).symm.map p.action)

theorem alike {x y : ∀ i, W i} (h : ∀ i, (W i).Isomorphic (x i) (y i)) :
    S.Isomorphic (p.send x) (p.send y) :=
  p.comparison.like.mp <|
    (p.like x).trans (((p.decomposition.like h).map p.action).trans (p.like y).symm)

theorem vacant (x : ∀ i, W i) (a : p.U)
    (h : p.U.Isomorphic (p.decomposition.tensorObject x) a) (e : p.action.obj a = p.empty) :
    S.Isomorphic (p.send x) vac := by
  have l := (p.like x).trans (h.map p.action)
  rw [e] at l
  apply p.comparison.like.mp
  have k : p.comparison.obj vac = _ := p.comparison.eq
  rw [k]; exact l

theorem via {x y : ∀ i, W i} (h : ∀ i, (W i).DiagonalRetract (x i) (y i)) :
    S.DiagonalRetract (p.send x) (p.send y) :=
  p.comparison.via.mp <|
    (p.like x).diagonalRetract.trans (((p.decomposition.via h).map p.action).trans
        (p.like y).symm.diagonalRetract)

theorem compatible {q : ∀ i, W i → Prop} {x : ∀ i, W i}
    (h : ∀ i, (W i).DiagonalGenerated (x i) (q i)) :
    S.DiagonalGenerated (p.send x)
      (fun s => ∃ y, (∀ i, q i (y i)) ∧ s = p.send y) := by
  apply (Morita.BundledCategory.DiagonalGenerated.map_iff p.comparison.op p.comparison.ff).mp
  apply (p.like x).diagonalRetract.retractOfShifts_next
  apply ((p.decomposition.compatible h).map p.action).trans
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact (p.like y).symm.diagonalRetract.use ⟨_, ⟨y, hy, rfl⟩, rfl⟩

theorem dense (gen : p.V.Generates p.action.obj)
    (Xi : ι → Type*) (g : ∀ i, Xi i → W i) (h : ∀ i, (W i).Generates (g i)) :
    S.Generates (fun x : ∀ i, Xi i => p.send (fun i => g i (x i))) := by

  apply p.comparison.reflects
  rw [Morita.BundledCategory.generates_iff]
  intro z
  apply (((p.decomposition.gen g h).transOp p.action gen).builtFrom z).bind
  rintro _ ⟨x, rfl⟩
  exact Morita.BundledCategory.BuiltFrom.isomorphic (.of ⟨x, rfl⟩) (p.like (fun i => g i (x i)))

end ProductCover

namespace ActionComparison
variable {S : Morita.BundledCategory} {vac : S}
variable (c : ActionComparison F Y) (v : AmbientComparison Y m S vac)

abbrev Box (Y : SplitDiagram (TermContext Color) DGCat) (m : Bool) :=
  (Y.obj ctx⟦.ambient m⟧).bundled

def vertexTensor :
    ProductCover (fun i : SlotAction.live m => (F.v i).category) S vac where
  U := ContextCategory Y (GluingSquare.Vertices m)
  V := Box Y m
  decomposition := c.verticesEquiv m
  action := DGCat.quasiFunctor (GluingSquare.fromVertices Y m)
  empty := Y.distinguishedObj _
  comparison := v.ambient

def slotTensor :
    ProductCover (fun _ : ExoticSphere.Incidence.Slot => F.annular.category) S vac where
  U := ContextCategory Y GluingSquare.Bands
  V := Box Y m
  decomposition := c.slotsEquiv
  action := DGCat.quasiFunctor (GluingSquare.fromSlots Y m)
  empty := Y.distinguishedObj _
  comparison := v.ambient

def tuple (x : ∀ i : SlotAction.live m, (F.v i).category) : S :=
  (c.vertexTensor v).send x

theorem dense (I : SlotAction.live m → Type)
    (g : ∀ i, I i → (F.v i).category) (gen : ∀ i : SlotAction.live m, (F.v i).category.Generates
        (g i)) :
    S.Generates (fun x : ∀ i, I i => c.tuple v (fun i => g i (x i))) :=
  (c.vertexTensor v).dense v.dense I g gen

theorem tuple_witness_signedColor (x : ∀ i : SlotAction.live m, (F.v i).category)
    (z : ContextCategory Y (GluingSquare.Vertices m))
    (h : ∀ i : SlotAction.live m, ((GluingSquare.signedColor Y).obj ctx⟦vertex
          i⟧).bundled.Isomorphic
      ((GluingSquare.signedColor Y).componentAt (GluingSquare.Vertices m) i z)
      ((c.vertexComparison i).obj (x i))) :
    (Box Y m).Isomorphic (v.ambient.obj (c.tuple v x)) ((GluingSquare.fromVertices Y m).obj z) :=
  (c.vertexTensor v).match_read x z h

theorem tuple_unit :
    S.Isomorphic (c.tuple v (fun i => (F.v i).unit)) vac := by
  have e :
      (GluingSquare.fromVertices Y m).obj (chosenTensor Y (GluingSquare.Vertices m)) =
        Y.distinguishedObj ctx⟦.ambient m⟧ :=
    Y.map_distinguishedObj ((GluingSquare.Vertices' m).act (GluingSquare.Ambient m) (GluingSquare.total_glueVertices m))
  exact (c.vertexTensor v).vacant _ (chosenTensor Y (GluingSquare.Vertices m)) (c.chosenTensorL m) e

theorem tuple_like (x y : ∀ i : SlotAction.live m, (F.v i).category)
    (h : ∀ i : SlotAction.live m, (F.v i).category.Isomorphic (x i) (y i)) :
    S.Isomorphic (c.tuple v x) (c.tuple v y) :=
  (c.vertexTensor v).alike h

theorem tuple_compatible {q : ∀ i : SlotAction.live m, (F.v i).category → Prop}
    {x : ∀ i : SlotAction.live m, (F.v i).category}
    (h : ∀ i : SlotAction.live m, (F.v i).category.DiagonalGenerated (x i) (q i)) :
    S.DiagonalGenerated (c.tuple v x) (fun a => ∃ y, (∀ i, q i (y i)) ∧ a = c.tuple v y) :=
  (c.vertexTensor v).compatible h

end ActionComparison
end SlotAction

end

end OAI.Geometry.ExoticSphere
