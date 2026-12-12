import OAI.CategoryTheory.DG.SimplicialCurvature.TwistedSystem
import OAI.Geometry.Skein.WeightedTangle.Realization.BareOperations

/-!
Twisted comparisons preserving the zero potential induce an embedding of constant arrows compatible
with the disk comparisons.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {X Y : Labels} {d : Prop}
variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {b : WeightedTangle.Boundary M} {s : WeightedTangle.Site M}
variable {L : Fin 0 → Manifold.Collars.CollaredPiece 2}

open OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved

universe u v w'
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {U : SectionSystem.{w} J} {V : SectionSystem.{w'} J} {x : J}
variable {G : SplitDiagram J DGCat}

def negative (g : SegalCondition G) : PartialComparison G (sections g) where
  Good _ := True
  empty_mem := fun _ => trivial
  app _ := 𝟙 _
  natural _ _ _ := rfl
  entry {x} z _ _ := by
    let := (HasObjectLabels.unique_obj G z).some
    exact Subsingleton.elim (α := (G.obj x).Obj) ..

private lemma noSingle (z : IsEmpty (Slot x)) : IsEmpty (UnaryProjection x) := by
  constructor
  intro i; obtain ⟨s, _⟩ := (UnaryProjection.at_bijective x).surjective i
  exact z.false s

private lemma same (z : IsEmpty (Slot x)) (e g : U.LiftedObject x) :
    U.objectVal e = U.objectVal g := by
  have := noSingle z
  obtain ⟨s, rfl, rfl, _⟩ := U.liftArrows e g (fun i => isEmptyElim i)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  rw [← U.arrowVal_dst, U.blank s z]; rfl

namespace PartialComparison

variable (f : PartialComparison G U)

def post (c : SystemMap false (𝟭 J) U V) :
    PartialComparison G V where
  Good := f.Good
  empty_mem := f.empty_mem
  app k := f.app k ≫ c.app _
  natural hx hy ha := by
    rw [Category.assoc, ← Category.assoc, f.natural hx hy, Category.assoc,
      c.natural]
    rfl
  entry {x} z n g := by
    have := noSingle z
    obtain ⟨e, _⟩ := U.liftObjects (x := x) (fun i => isEmptyElim i)
    rw [same z g (c.castLiftedObject e), c.cast_objectVal, ← f.entry z n e]
    rfl

variable (B : TwistedSystem U)

def base : PartialComparison G B.baseSystem := f.post B.lift

def applyTwist (hot : B.Compatible)
    (dim : ∀ {x}, IsEmpty (Slot x) → (B.curvedFiber x).P.IsZero) :
    PartialComparison G B.twistSystem where
  Good x := f.Good x ∧ (B.curvedFiber x).P.IsZero
  empty_mem z := ⟨f.empty_mem z, dim z⟩
  app k := (f.base B).app k.1 ≫ k.2.entry false
  natural hx hy ha := by
    rw [Category.assoc, ← Category.assoc,
      (f.base B).natural hx.1 hy.1, Category.assoc]
    exact congrArg (_ ≫ ·) ((B.activeMap ha).sends.func_entry hx.2 hy.2 false).symm
  entry {x} z n e := by
    have k : ((f.base B).app (f.empty_mem z)).obj n =
        TwistedObject.obj (B.twistSystem.objectVal e) :=
      ((f.base B).entry z n (B.reduction.castLiftedObject e)).trans (B.reduction.cast_objectVal e)
    change Potential.bare (dim z) _ = _
    rw [k]
    exact (weight_zero (hot.blank z e) _).symm

end PartialComparison

open SpatialAlgebra

variable {G₀ G : GlobalDiagram .bare}
variable (i : G₀ ⟶ G) (g : SegalCondition (inversePower.obj G))

def bareComparison : BareToWeighted G₀ (sections g) :=
  (BareComparison.negative g).pre (inversePower.map i)

lemma bareComparison_ready : (bareComparison i g).DefinedWithoutPorts :=
  fun _ _ => trivial

variable {g}
variable {B : TwistedSystem (sections g)}

structure TrivialWithoutPorts (B : TwistedSystem S) : Prop where
  validTwist : B.Compatible
  forgetWeights (x : SiteContexts) (h : HasNoPorts x) : (B.curvedFiber x).P.IsZero

variable (w : TrivialWithoutPorts B)

/-- Twisted exposure of a bare cast. -/
def twistedComparison : BareToWeighted G₀ B.twistSystem :=
  (bareComparison i g).applyTwist B w.validTwist (fun z => w.forgetWeights _
      (hasNoPorts_of_empty z))

lemma twistedComparison_ready : (twistedComparison i w).DefinedWithoutPorts :=
  fun x h => ⟨trivial, w.forgetWeights x h⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

namespace OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {X Y : Labels} {d : Prop}
variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {b : WeightedTangle.Boundary M} {s : WeightedTangle.Site M}
variable {L : Fin 0 → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.lazyProjDelta false

open OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved

variable {V : DGCat ⥤ DGCat} {H : WithPotential ⥤ WithPotential}

def PreservesZeroPotential (r : TwistComparison V H) : Prop :=
  ∀ (A : WithPotential) (p : A.P.IsZero), ∃ q : (H.obj A).P.IsZero,
    q.entry false ≫ r.twisted.app A = r.base.app A ≫ V.map (p.entry false)

lemma preservesZeroPotential_ordinary : PreservesZeroPotential TwistComparison.identity :=
  fun _ p => ⟨p, rfl⟩

lemma preservesZeroPotential_retro : PreservesZeroPotential TwistComparison.opposite :=
  fun _ p => ⟨p.opposite, WithPotential.oppositeTw_entry false p⟩

lemma preservesZeroPotential_scale (k : ℂˣ) : PreservesZeroPotential (TwistComparison.scale k) := by
  have : IsIso (WithPotential.sigmaTw k false) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun _ => inferInstance
  intro A p
  refine ⟨p.scale _, ?_⟩
  change (p.scale _).entry false ≫
    (asIso (WithPotential.sigmaTw k false)).inv.app A ≫ 𝟙 _ = p.entry false
  erw [← WithPotential.sigmaTw_entry k false p, Category.comp_id,
    Category.assoc, (asIso (WithPotential.sigmaTw k false)).hom_inv_id_app,
    Category.comp_id]

lemma PreservesZeroPotential.square {r : TwistComparison V H} (h : PreservesZeroPotential r)
    {A B : WithPotential} (u : A ⟶ H.obj B)
    (p : A.P.IsZero) (q : B.P.IsZero) :
    p.entry false ≫ twist.map u ≫ r.twisted.app B =
      (u.hom ≫ r.base.app B) ≫ V.map (q.entry false) := by
  obtain ⟨t, e⟩ := h B q
  erw [← Category.assoc, u.sends.func_entry p t false,
    Category.assoc, e, Category.assoc]

universe u u' v v' w'
variable {r : Bool}
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {S : SectionSystem.{w} J} {T : SectionSystem.{w'} K}
  {B : TwistedSystem S} {C : TwistedSystem T}
  {R : TwistComparison (variance r) H}

variable {g : J ⥤ K} (f : TwistedSystem.Map r g R B C)

lemma lift_app (j) :
    B.entry j ≫ f.baseMap.app j = f.sourceMap.app j ≫ (variance r).map (C.entry _) := by
  cases r <;> exact congrArg (fun c => SystemMap.app c j) (eq_of_heq f.lift_square)

abbrev constantEmbedding (B : TwistedSystem S) {j} (p : (B.curvedFiber j).P.IsZero) :
    S.dgFiber j ⟶ B.twistSystem.dgFiber j :=
  B.entry j ≫ p.entry false

lemma constantEmbedding_square (h : PreservesZeroPotential R)
    (j) (p : (B.curvedFiber j).P.IsZero) (q : (C.curvedFiber (g.obj j)).P.IsZero) :
    constantEmbedding B p ≫ f.twistMap.app j =
      f.sourceMap.app j ≫ (variance r).map (constantEmbedding C q) := by
  have k : p.entry false ≫ f.twistMap.app j =
      f.baseMap.app j ≫ (variance r).map (q.entry false) :=
    h.square (f.app j) p q
  unfold constantEmbedding
  rw [Category.assoc, k, ← Category.assoc, lift_app, Category.assoc, (variance r).map_comp]

lemma constantEmbedding_natural (h : PreservesZeroPotential R) {A D : DGCat}
    (j) (p : (B.curvedFiber j).P.IsZero) (q : (C.curvedFiber (g.obj j)).P.IsZero)
    (u : A ⟶ S.dgFiber j) (v : D ⟶ T.dgFiber (g.obj j))
    (a : A ⟶ (variance r).obj D)
    (k : u ≫ f.sourceMap.app j = a ≫ (variance r).map v) :
    (u ≫ constantEmbedding B p) ≫ f.twistMap.app j =
      a ≫ (variance r).map (v ≫ constantEmbedding C q) := by
  rw [Category.assoc, constantEmbedding_square f h j p q,
    ← Category.assoc, k, Category.assoc, (variance r).map_comp v]

end

end OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison
