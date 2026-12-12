import OAI.CategoryTheory.DG.LabelReflection
import OAI.Geometry.Skein.SpatialAlgebra.Restriction

/-!
Reversing chamber orientations acts on diagrams of spatial operations.
-/

/-! Reflection of spatial casts across orientation reversal of chambers. -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.CylinderMovie
open OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {P Q : Topology.Prism} {M N : Geometry.Manifold.Collars.CollaredPiece 2}
variable {b : Background h M} {c : Background h N} {a a' : Geometry.Skein.SpatialAlgebra.Color
    (Geometry.Skein.SpatialAlgebra.allSignatures h) P}

namespace Geometry.Skein.SpatialAlgebra.InverseReflection
open Manifold.Cutting

abbrev OrientationChoice :=
  (M : Manifold.Collars.CollaredPiece 2) → Orientation.Field M.body.inner.domain

def givenOrientation : OrientationChoice := fun M => M.cell.orientation

def twiceReversed : OrientationChoice := fun M => M.cell.orientation.neg.neg

lemma twiceReversed_eq : twiceReversed = givenOrientation :=
  funext fun _ => Manifold.TangentOrientation.AtlasOrientation.neg_neg _

def reorient (r : OrientationChoice) (M : Manifold.Collars.CollaredPiece 2) :
    Manifold.Collars.CollaredPiece 2 :=
  { M with cell := { M.cell with orientation := r M } }

variable (r : OrientationChoice)

def background (b : Background h M) : Background h (reorient r M) :=
  ⟨b.boundary, b.phases, b.regularBackground, b.trivialAtInfinity, b.collar⟩

def raw (x : Undecorated b) : Undecorated (background r b) :=
  ⟨x.w, x.neat, x.collar, x.relCompact⟩

def unraw (x : Undecorated (background r b)) : Undecorated b :=
  ⟨x.w, x.neat, x.collar, x.relCompact⟩

def act (x : DecoratedTangle b) : DecoratedTangle (background r b) :=
  ⟨raw r x.tangle, x.phase, x.compatible, x.trivialAtInfinity, x.collar⟩

def unact (x : DecoratedTangle (background r b)) : DecoratedTangle b :=
  ⟨unraw r x.tangle, x.phase, x.compatible, x.trivialAtInfinity, x.collar⟩

def place (s : r = givenOrientation) (f : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    Manifold.Collars.OrientedEmbedding (reorient r M).inside (reorient r N).inside :=
  ⟨f.f, by subst r; exact f.preservesOrientation, f.inj⟩

variable {ι : Type}

def op (s : r = givenOrientation) {R : ι → Manifold.Collars.CollaredPiece 2}
    {d : ∀ i, Background h (R i)}
    (f : Insertion d b) : Insertion (fun i => background r (d i)) (background r b) where
  placements i := place r s (f.placements i)
  disjoint_ranges := f.disjoint_ranges
  insertRaw a := raw r (f.insertRaw (fun i => unraw r (a i)))
  pull_insertRaw _ i := f.pull_insertRaw _ i
  insertRaw_eq_off _ _ := f.insertRaw_eq_off _ _
  gauges := f.gauges
  gaugeOn := f.gaugeOn
  insert a := act r (f.insert (fun i => unact r (a i)))
  underlying_insert _ := congrArg (raw r) (f.underlying_insert _)
  pull_insert _ i := f.pull_insert _ i
  insert_eq_off _ _ := f.insert_eq_off _ _

def color (_s : r = givenOrientation) (a : Color (allSignatures h) P) : Color (allSignatures h) P :=
  ⟨_, fun p => background r (a.signature p), fun _ => trivial, by subst r;exact a.pp⟩

def operation (s : r = givenOrientation) {u : ι → Color (allSignatures h) P}
    (z : Operation u a) : Operation (fun i => color r s (u i)) (color r s a) :=
  ⟨z.used, plainOperationFamily (fun p => op r s (z.op p)) (by subst r; exact z.operationFamily.pp)⟩

open Index

def index (s : r = givenOrientation) (x : Index (allSignatures h)) : Index (allSignatures h) :=
  atCell ⟨_, fun i => color r s (x.colors i)⟩

def map (s : r = givenOrientation) {x y : Index (allSignatures h)} (f : x ⟶ y) :
    index r s x ⟶ index r s y :=
  ⟨_, ⟨fun i => operation r s (operations f i), disjointUses f⟩⟩

lemma index_eq (s : r = givenOrientation) (x : Index (allSignatures h)) : index r s x = x := by
  subst r;rfl

lemma map_eq (s : r = givenOrientation) {x y : Index (allSignatures h)} (f : x ⟶ y) :
    map r s f =
      eqToHom (index_eq r s x) ≫ f ≫ eqToHom (index_eq r s y).symm := by
  subst r
  exact ((id_comp _).trans (comp_id f)).symm

lemma color_eq (s : r = givenOrientation) (a : Color (allSignatures h) P) :
    color r s a = a := by subst r;rfl

lemma background_eq (s : r = givenOrientation) (b : Background h M) :
    (⟨_,background r b⟩ : Σ M', Background h M') = ⟨_,b⟩ := by subst r;rfl

end Geometry.Skein.SpatialAlgebra.InverseReflection

open OAI.Geometry.Skein.SpatialAlgebra.InverseReflection in
lemma Geometry.Skein.SpatialAlgebra.minus_sq (h : PhaseMode) :
    Geometry.Skein.SpatialAlgebra.minus h ⋙ Geometry.Skein.SpatialAlgebra.minus h = 𝟭 _ :=
  CategoryTheory.Functor.ext (index_eq twiceReversed twiceReversed_eq)
    (fun _ _ f => map_eq twiceReversed twiceReversed_eq f)

open OAI.Geometry.Skein.SpatialAlgebra.InverseReflection in
lemma Geometry.Skein.SpatialAlgebra.Color.minus_minus (a : Geometry.Skein.SpatialAlgebra.Color
      (Geometry.Skein.SpatialAlgebra.allSignatures h) P) :
    a.minus.minus = a :=
  color_eq twiceReversed twiceReversed_eq a

open OAI.Geometry.Skein.SpatialAlgebra.InverseReflection in
lemma Geometry.Skein.SpatialAlgebra.background_minus_minus (b : Background h M) :
    (⟨_, b.opposite.opposite⟩ : Σ M', Background h M') = ⟨_, b⟩ :=
  background_eq twiceReversed twiceReversed_eq b

def Geometry.Skein.SpatialAlgebra.reversal (h : PhaseMode) :
    CutInvolution (Geometry.Skein.SpatialAlgebra.Index (Geometry.Skein.SpatialAlgebra.allSignatures
          h)) :=
  ⟨Geometry.Skein.SpatialAlgebra.minus h, (Geometry.Skein.SpatialAlgebra.tight_minus
        h).toPreservesCuts, Geometry.Skein.SpatialAlgebra.minus_sq h⟩

def Geometry.Skein.SpatialAlgebra.renameMinus (h : PhaseMode) :
    Relabelling (Geometry.Skein.SpatialAlgebra.minus h) where
  go n i := (n i).minus
  nat _ _ := rfl

/-- Cast involution. -/
abbrev Geometry.Skein.SpatialAlgebra.reflect (h : PhaseMode) :
    InvolutionData (Geometry.Skein.SpatialAlgebra.GlobalDiagram h) :=
  opInvolution.diagramInvolution (Geometry.Skein.SpatialAlgebra.reversal h)

/-- Reflection structure on a cast. -/
abbrev Geometry.Skein.SpatialAlgebra.Mirror (F : Geometry.Skein.SpatialAlgebra.GlobalDiagram h) :=
  (Geometry.Skein.SpatialAlgebra.reflect h).Equivariant F

abbrev Geometry.Skein.SpatialAlgebra.dimBetween (h : PhaseMode) :
    (Geometry.Skein.SpatialAlgebra.reflect .bare).Intertwiner
      (Geometry.Skein.SpatialAlgebra.reflect h) (Geometry.Skein.SpatialAlgebra.dimPull h) :=
  opInvolution.pullBetween (Geometry.Skein.SpatialAlgebra.reversal h)
    (Geometry.Skein.SpatialAlgebra.reversal .bare) (Geometry.Skein.SpatialAlgebra.tight_dim
      h).toPreservesCuts (Geometry.Skein.SpatialAlgebra.dim_minus h).symm

variable {F : Geometry.Skein.SpatialAlgebra.GlobalDiagram h}
  {G : Geometry.Skein.SpatialAlgebra.GlobalDiagram .bare}

/-- Mirror symmetry across erasing map. -/
abbrev Geometry.Skein.SpatialAlgebra.ForgetPhase.Symmetric
    (e : Geometry.Skein.SpatialAlgebra.ForgetPhase F G) (u : Geometry.Skein.SpatialAlgebra.Mirror F)
    (v : Geometry.Skein.SpatialAlgebra.Mirror G) :=
  u.Intertwines ((Geometry.Skein.SpatialAlgebra.dimBetween h).fixed v) e

section
universe u u' u'' v v' v''
variable {J : Type u} [Category.{v} J] [HasProjections J] {i : CutInvolution J}
variable {K : Type u'} [Category.{v'} K] [HasProjections K] {k : CutInvolution K}
variable {A : J ⥤ K}
variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]
variable {t : MonoidalInvolution C} {F : SplitDiagram J C} {G : SplitDiagram K C}

lemma CategoryTheory.DG.InvolutionData.Equivariant.equivariant_pull_iff
    (p : PreservesCuts A) (e : A ⋙ k.swap = i.swap ⋙ A)
    (u : (t.diagramInvolution i).Equivariant F) (v : (t.diagramInvolution k).Equivariant G)
    (f : F ⟶ p.pullObj G) :
    u.Intertwines ((t.pullBetween i k p e).fixed v) f ↔
    ∀ x, f.app x ≫ v.component (A.obj x) ≫ eqToHom (congrArg
        (fun Q => t.R.obj (G.obj (CategoryTheory.Functor.obj Q x))) e) =
      u.component x ≫ t.R.map (f.app _) := by
  simp only [u.equivariant_component_iff, InvolutionData.Equivariant.component_pull]

end

lemma Geometry.Skein.SpatialAlgebra.ForgetPhase.symmetric_iff
    (e : Geometry.Skein.SpatialAlgebra.ForgetPhase F G) (u : Geometry.Skein.SpatialAlgebra.Mirror F)
    (v : Geometry.Skein.SpatialAlgebra.Mirror G) :
    e.Symmetric u v ↔
    ∀ x, e.app x ≫ v.component ((Geometry.Skein.SpatialAlgebra.dim h).obj x) =
      u.component x ≫ opp.map (e.app ((Geometry.Skein.SpatialAlgebra.minus h).obj x)) :=
  InvolutionData.Equivariant.equivariant_pull_iff (i := Geometry.Skein.SpatialAlgebra.reversal h)
    (k := Geometry.Skein.SpatialAlgebra.reversal .bare)
    (Geometry.Skein.SpatialAlgebra.tight_dim h).toPreservesCuts
      (Geometry.Skein.SpatialAlgebra.dim_minus h).symm u v e

namespace Geometry.Skein.SpatialAlgebra.Mirror

variable (u : Mirror F)

abbrev image : Mirror (labelledDiagram F) :=
  u.labelledDiagram (renameMinus h)

def headwise (a : Color (allSignatures h) P) :
    (fiber F a).toCategory ⟶ opp.obj (fiber F a.minus).toCategory :=
  liftToInduced (A := opp.obj ((labelledDiagram F).obj (singleton a.minus))) ObjectFamily.singleton
    (enterFiber F a ≫ u.image.component _) ObjectFamily.minus (fun _ => rfl)

@[reassoc] lemma fiber_enter (a : Color (allSignatures h) P) :
    u.headwise a ≫ opp.map (enterFiber F a.minus) =
      enterFiber F a ≫ u.image.component (singleton a) := rfl

instance (a : Color (allSignatures h) P) : IsIso (u.headwise a) := by
  have : IsIso (u.headwise a ≫ opp.map (enterFiber F a.minus)) := by
    rw [fiber_enter]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (opp.map (enterFiber F a.minus))

@[reassoc] lemma image_map {x y : Index (allSignatures h)} {f : x ⟶ y} (hf : Active f) :
    (labelledDiagram F).map hf ≫ u.image.component y =
      u.image.component x ≫ opp.map ((labelledDiagram F).map ((tight_minus h).active hf)) :=
  u.image.component_map hf

@[reassoc] lemma fiber_unary (f : SpatialAlgebra.Unary a a') :
    fiberUnary F f ≫ u.headwise a' =
      u.headwise a ≫ opp.map (fiberUnary F f.minus) := by
  rw [← cancel_mono (opp.map (enterFiber F a'.minus)), assoc, fiber_enter,
    fiberUnary_enter_assoc, image_map,
    assoc, ← opp.map_comp, fiberUnary_enter, opp.map_comp, fiber_enter_assoc]
  simp only [minus_toArrow]

@[reassoc] lemma fiber_pull (a : Color (allSignatures h) P) (r : Q ⟶ P) :
    fiberPull F a r ≫ u.headwise (a.pull r) =
      u.headwise a ≫ opp.map (fiberPull F a.minus r) := by
  erw [← cancel_mono (opp.map (enterFiber F (a.pull r).minus)), assoc, fiber_enter,
    fiberPull_enter_assoc, image_map,
    assoc, ← opp.map_comp, fiberPull_enter, opp.map_comp, fiber_enter_assoc]
  simp only [step_minus]

private lemma transfer {I : Sort*} (m : I → I)
    (A B : I → DGCat)
    (f : ∀ i, A i ⟶ opp.obj (A (m i)))
    (g : ∀ i, B i ⟶ opp.obj (B (m i)))
    (k : ∀ i, A i ⟶ B i) [∀ i, IsIso (k i)]
    (s : ∀ i, f i ≫ opp.map (k (m i)) = k i ≫ g i)
    (i) (e : i = m (m i))
    (t : g i ≫ opp.map (g (m i)) = opInvolution.step _ ≫
      eqToHom (congrArg (fun x => opp.obj (opp.obj (B x))) e)) :
    f i ≫ opp.map (f (m i)) = opInvolution.step _ ≫
      eqToHom (congrArg (fun x => opp.obj (opp.obj (A x))) e) := by
  have se := s i =≫ opp.map (g (m i))
  rw [assoc, assoc, t] at se
  have n (j : I) (a : i = j) :
      k i ≫ opInvolution.step _ ≫
        eqToHom (congrArg (fun x => opp.obj (opp.obj (B x))) a) =
      opInvolution.step _ ≫ eqToHom (congrArg (fun x => opp.obj (opp.obj (A x))) a) ≫
        opp.map (opp.map (k j)) := by
    cases a
    exact opInvolution.natural (k i)
  rw [← cancel_mono (opp.map (opp.map (k (m (m i))))), assoc,
    ← opp.map_comp, s, opp.map_comp, se, n _ e, assoc]

@[reassoc] lemma fiber_sq (a : Color (allSignatures h) P) :
    u.headwise a ≫ opp.map (u.headwise a.minus) = opInvolution.step _ ≫
      eqToHom (congrArg (fun x => opp.obj (opp.obj (fiber F x).toCategory))
        a.minus_minus.symm) :=
  transfer Color.minus (fun x => (fiber F x).toCategory)
    (fun x => (labelledDiagram F).obj (singleton x))
    u.headwise (fun x => u.image.component (singleton x))
    (enterFiber F) u.fiber_enter a a.minus_minus.symm
    (u.image.component_sq (singleton a))

def flip (b : Background h M) :
    (actual F b).toCategory ⟶ opp.obj (actual F b.opposite).toCategory :=
  liftToInduced (A := opp.obj (fiber F (vertex b.opposite)).toCategory) ofObject
    (toVertexFiber F b ≫ u.headwise (vertex b))
    DecoratedTangle.opposite (fun _ => rfl)

@[reassoc] lemma flip_enter (b : Background h M) :
    u.flip b ≫ opp.map (toVertexFiber F b.opposite) =
      toVertexFiber F b ≫ u.headwise (vertex b) := rfl

instance (b : Background h M) : IsIso (u.flip b) := by
  have : IsIso (u.flip b ≫ opp.map (toVertexFiber F b.opposite)) := by
    rw [flip_enter]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (opp.map (toVertexFiber F b.opposite))

@[reassoc] lemma flip_push (f : PhasedTangle.Unary b c) :
    push F f ≫ u.flip c =
      u.flip b ≫ opp.map (push F f.opposite) := by
  erw [← cancel_mono (opp.map (toVertexFiber F c.opposite)), assoc, flip_enter,
    push_enter_assoc, fiber_unary,
    assoc, ← opp.map_comp, push_enter, opp.map_comp, flip_enter_assoc]
  rfl

@[reassoc] lemma flip_sample (a : Color (allSignatures h) P) (p : P) :
    sample F a p ≫ u.flip (a.signature p) =
      u.headwise a ≫ opp.map (sample F a.minus p) := by
  erw [← cancel_mono (opp.map (toVertexFiber F (a.signature p).opposite)), assoc, flip_enter,
    sample_enter_assoc, fiber_pull,
    assoc, ← opp.map_comp, sample_enter]

@[reassoc] lemma flip_sq (b : Background h M) :
    u.flip b ≫ opp.map (u.flip b.opposite) = opInvolution.step _ ≫
      eqToHom (congrArg (fun x : Σ M, Background h M => opp.obj (opp.obj (actual F x.2).toCategory))
        (background_minus_minus b).symm) :=
  transfer (fun x : Σ M, Background h M => ⟨_, x.2.opposite⟩)
    (fun x => (actual F x.2).toCategory)
    (fun x => (fiber F (vertex x.2)).toCategory)
    (fun x => u.flip x.2) (fun x => u.headwise (vertex x.2))
    (fun x => toVertexFiber F x.2) (fun x => u.flip_enter x.2)
    ⟨_, b⟩ (background_minus_minus b).symm (u.fiber_sq (vertex b))

end Geometry.Skein.SpatialAlgebra.Mirror

namespace Geometry.Skein.SpatialAlgebra.ForgetPhase.Symmetric

variable {u : Mirror F} {v : Mirror G} {e : ForgetPhase F G}

lemma labelledDiagram (w : e.Symmetric u v) :
    e.globalDiagramDim.Symmetric u.image v.image :=
  u.equivariant_send v (tight_dim h).toPreservesCuts (dim_minus h).symm e w
    (renameMinus h) (renameMinus .bare) (renameDim h)

@[reassoc] lemma ray (w : e.Symmetric u v) (x : Index (allSignatures h)) :
    e.app x ≫ v.component ((dim h).obj x) =
      u.component x ≫ opp.map (e.app ((minus h).obj x)) :=
  (e.symmetric_iff u v).mp w x

@[reassoc] lemma image (w : e.Symmetric u v) (x : Index (allSignatures h)) :
    e.diagramArrow x ≫ v.image.component ((dim h).obj x) =
      u.image.component x ≫ opp.map (e.diagramArrow ((minus h).obj x)) :=
  w.labelledDiagram.ray x

@[reassoc] lemma headwise (w : e.Symmetric u v) (a : Color (allSignatures h) P) :
    e.fiberArrow a ≫ v.headwise a.dim =
      u.headwise a ≫ opp.map (e.fiberArrow a.minus) := by
  erw [← cancel_mono (opp.map (enterFiber G a.dim.minus)), assoc,
    v.fiber_enter, e.fiberArrow_enter_assoc, w.image,
    assoc, ← opp.map_comp, e.fiberArrow_enter, opp.map_comp, u.fiber_enter_assoc]

@[reassoc] lemma flip (w : e.Symmetric u v) (b : Background h M) :
    e.forgetPhase b ≫ v.flip b.forget =
      u.flip b ≫ opp.map (e.forgetPhase b.opposite) := by
  erw [← cancel_mono (opp.map (toVertexFiber G b.forget.opposite)), assoc,
    v.flip_enter, e.forgetPhase_enter_assoc, w.headwise,
    assoc, ← opp.map_comp, e.forgetPhase_enter, opp.map_comp, u.flip_enter_assoc]

end Geometry.Skein.SpatialAlgebra.ForgetPhase.Symmetric

lemma Geometry.Skein.SpatialAlgebra.mirror_bare (v : Geometry.Skein.SpatialAlgebra.Mirror G) :
    (Geometry.Skein.SpatialAlgebra.forgetPhaseBare G).Symmetric v v := by
  refine ((Geometry.Skein.SpatialAlgebra.forgetPhaseBare G).symmetric_iff _ _).mpr (fun x => ?_)
  obtain ⟨x, rfl⟩ : ∃ x', (Geometry.Skein.SpatialAlgebra.dim .bare).obj x' = x :=
    ⟨_, Geometry.Skein.SpatialAlgebra.dim_bare_obj x⟩
  erw [Geometry.Skein.SpatialAlgebra.forgetPhaseBare_app, id_comp,
      Geometry.Skein.SpatialAlgebra.forgetPhaseBare_app G
      ((Geometry.Skein.SpatialAlgebra.minus .bare).obj x),
    opp.map_id, comp_id]
  rfl

/-- Reflection structure on a pair of spatial casts and their erasing arrow. -/
structure Geometry.Skein.SpatialAlgebra.PhasePair.Reflection
    (S : Geometry.Skein.SpatialAlgebra.PhasePair) where
  mirror (h : PhaseMode) : Geometry.Skein.SpatialAlgebra.Mirror (S.globalDiagram h)
  symmetry : S.forgetPhase.Symmetric (mirror .lifted) (mirror .bare)

namespace Geometry.Skein.SpatialAlgebra.PhasePair.Reflection
variable {S : PhasePair} (R : S.Reflection)

lemma symmetric (h : PhaseMode) :
    (S.erasing h).Symmetric (R.mirror h) (R.mirror .bare) := by
  cases h
  · exact mirror_bare (R.mirror .bare)
  · exact R.symmetry

@[reassoc] lemma flip_forgetPhase (b : Background h M) :
    S.forgetPhaseBackground b ≫ (R.mirror .bare).flip b.forget =
      (R.mirror h).flip b ≫ opp.map (S.forgetPhaseBackground b.opposite) :=
  (R.symmetric h).flip b

end Geometry.Skein.SpatialAlgebra.PhasePair.Reflection

end

end OAI
