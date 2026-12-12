import OAI.CategoryTheory.DG.ProjectorLift.Telescope
import OAI.Geometry.ExoticSphere.EasternComparison.RestrictedGluing

/-!
A pointed map lifts through the telescope of the matching idempotent and commutes with its
projection.
-/

/-! ## Splicing a pointed map -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace Charge.ExteriorSewing

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
open _root_.CategoryTheory OAI.CategoryTheory.DG EasternComparison

variable {X Y Z : PointedCategory}

abbrev BasedKernel (X Y : PointedCategory) :=
  Morita.PointedBimodule X.A Y.A X.basepoint Y.basepoint

structure PointedMap (p p' : KernelClass X Y) where
  source : BasedKernel X Y
  target : BasedKernel X Y
  src : source.kernelClass = p
  tgt : target.kernelClass = p'
  path : Morita.PointedMap source target

variable {p p' : KernelClass X Y}

namespace PointedMap

def append (k : PointedMap p p') (q : KernelClass Y Z) :
    PointedMap (p ≫ᶜ q) (p' ≫ᶜ q) :=
  ⟨_, _, by rw [KernelClass.comp_eq,k.src,q.rep_eq],
    by rw [KernelClass.comp_eq,k.tgt,q.rep_eq], k.path.append q.rep⟩

def prepend (k : PointedMap p p') (q : KernelClass Z X) :
    PointedMap (q ≫ᶜ p) (q ≫ᶜ p') :=
  ⟨_, _, by rw [KernelClass.comp_eq,k.src,q.rep_eq],
    by rw [KernelClass.comp_eq,k.tgt,q.rep_eq], k.path.prepend q.rep⟩

def turn (k : PointedMap p p') : PointedMap p.transpose p'.transpose :=
  ⟨_, _, by rw [KernelClass.transpose_eq,k.src], by rw [KernelClass.transpose_eq,k.tgt],
    k.path.op⟩

def face {p p' : KernelClass X atObjectUnit} (k : PointedMap p p') :
    PointedMap p.oppositeModule p'.oppositeModule :=
  k.turn.prepend _

def toMap (k : PointedMap p p') (c c' : BasedKernel X Y)
    (s : c.kernelClass = p) (t : c'.kernelClass = p') : Morita.PointedMap c c' :=
  ((((KernelClass.eq_iff.mp (s.trans k.src.symm)).some).toPointedMap).trans k.path).trans
    ((KernelClass.eq_iff.mp (k.tgt.trans t.symm)).some.toPointedMap)

end PointedMap

section Column

open OAI.CategoryTheory.DG.DGModule OAI.CategoryTheory.DG.BimoduleGraph
variable {A : DGCat} {i : A.Obj} {E E' : DGModule A}
variable {x : PureMark (E.C i)} {x' : PureMark (E'.C i)}

def basedModule (E : DGModule A) (x : PureMark (E.C i)) :
    BasedKernel (pointed A i) atObjectUnit :=
  ⟨col E, x.scalarComponent, x.gr⟩

def PreservesClass (k : PointedMap (markedClass E x) (markedClass E' x')) :
    {d : DerivedHom E E' // DerivedHom.mapModuleH d x.val = x'.val} :=
  let f := k.toMap (basedModule E x) (basedModule E' x') rfl rfl
  ⟨(colDg_bij.2 f.map.derivedHom).choose, by
    rw [←sp_col, (colDg_bij.2 f.map.derivedHom).choose_spec]
    exact (PureMark.eq_scalarComponent _ _ _).2 ((Morita.Zigzag.derivedHom_cohomology ..).trans f.map_point)⟩

def inducedMap (d : DerivedHom E E') (h : DerivedHom.mapModuleH d x.val = x'.val) :
    PointedMap (markedClass E x) (markedClass E' x') where
  source := basedModule E x
  target := basedModule E' x'
  src := rfl
  tgt := rfl
  path := ⟨(derivedColumn d).zigzag, ((derivedColumn d).zigzag_h _).trans
    ((PureMark.eq_scalarComponent _ _ _).1 ((sp_col d _).trans h))⟩

end Column

variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V}
  {e : V → ℤ} {X W Y : PointedAction A v}

abbrev PreservesSection (F G : MarkedKernel X Y) :=
  {f : F.segalKernel ⟶ G.segalKernel // SegalRep.mapH f F.mark.val = G.mark.val}

variable {T : MarkedPairing e X Y}

def sectionMap {P Q : RepresentedKernel T} (k : PointedMap P.moduleClass Q.moduleClass) :
    PreservesSection P.kernel Q.kernel :=
  ⟨T.homEquiv P.comparison Q.comparison (PreservesClass k), (P.reads_iff Q _).mp
      (PreservesClass k).2⟩

def ofSectionMap {P Q : RepresentedKernel T} (f : PreservesSection P.kernel Q.kernel) :
    PointedMap P.moduleClass Q.moduleClass :=
  inducedMap ((T.homEquiv P.comparison Q.comparison).symm f.1) <|
    (P.reads_iff Q _).mpr (by rw [Equiv.apply_symm_apply]; exact f.2)

variable {H : MarkedPairing e X W} {G : MarkedPairing e W Y}
  (s : W.moduleDiagram.Segal) (T : MarkedPairing e X Y)

def sewnModule (F : RepresentedKernel H) (L : RepresentedKernel G) : RepresentedKernel T :=
  T.represent (KernelGluing.glue s F.kernel L.kernel)

def sewnMap {F F' : RepresentedKernel H} (L : RepresentedKernel G)
    (k : PointedMap F.moduleClass F'.moduleClass) :
    PointedMap (sewnModule s T F L).moduleClass (sewnModule s T F' L).moduleClass :=
  ofSectionMap ⟨SegalKernel.horizComp s (𝟙 _) (sectionMap k).1,
    (SegalKernel.mapVertexClass_horizComp s _ _ L.kernel.markedComponent
        F.kernel.markedComponent).trans
      (congrArg₂ (SegalKernel.pairVertexClasses s) (SegalKernel.mapVertexClass_id _) (sectionMap k).2)⟩

end Charge.ExteriorSewing

end

end OAI.Geometry.ExoticSphere

/-! ## At the projector -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace Charge.ExteriorSewing

open _root_.CategoryTheory _root_.CategoryTheory.Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.ProjectorLift

variable {A B : PointedCategory}

attribute [local irreducible] Morita.Bimodule.comp

structure IdempotentLift (v : KernelClass A B) (k : KernelClass A A)
    (x : KernelClass B atObjectUnit) where
  kernel : BasedKernel A A
  model : k = kernel.kernelClass
  unit : DerivedHom A.A.diagonal kernel.bimodule
  mark : DerivedHom.fiberH unit (A.A.diagonalUnit A.basepoint) = kernel.point
  post : IsIso (DerivedHom.append unit kernel.bimodule)
  pre : IsIso (DerivedHom.prepend kernel.bimodule unit)
  projected : Morita.Bimodule B.A Morita.scalarAlgebra
  projection : DerivedHom x.rep.bimodule projected
  comparison : DerivedHom (v.rep.bimodule ⊚ projected) (kernel.bimodule ⊚ v.rep.bimodule ⊚ x.rep.bimodule)
  iso : IsIso comparison
  apply : DerivedHom.prepend v.rep.bimodule projection ≫ comparison =
    (tensorUnitMap unit).app (Ho.of (v.rep.bimodule ⊚ x.rep.bimodule))

abbrev PreservesGenerator (v : KernelClass A B) :=
  BimoduleClass.HasAcyclicAdjoint (BimoduleClass.forgetMark v)

open OAI.CategoryTheory.DG.DerivedHom

def idempotentLift {v : KernelClass A B} (h : PreservesGenerator v)
    (k : KernelClass A A) (hk : k.Projector) (x : KernelClass B atObjectUnit) :
    IdempotentLift v k x :=
  Classical.choice <| by
    obtain ⟨W, ⟨a⟩, vanish⟩ := h v.rep.bimodule (congrArg BimoduleClass.forgetMark v.rep_eq)
    rw [← congrArg BimoduleClass.forgetMark v.rep_eq] at vanish
    obtain ⟨P, u, p, g, m, ha, hp, hk⟩ := projector_data k hk
    obtain ⟨Y, b, f, w⟩ := lift a (sums_prepending v.rep.bimodule)
      (exact_prepending v.rep.bimodule) (exact_prepending P)
      (tensorUnitMap u) (tensorUnitMap_app_iso u ha) (tensorUnitMap_map_iso u hp)
      (fun y => vanish (BimoduleClass.mk P) (BimoduleClass.mk y.obj))
      (Ho.of x.rep.bimodule)
    exact ⟨⟨_, hk, u, m, ha, hp, Y.obj, b, f.hom, inferInstance, w⟩⟩

namespace IdempotentLift

variable {v : KernelClass A B} {k : KernelClass A A} {x : KernelClass B atObjectUnit}
variable (t : IdempotentLift v k x)

def result : BasedKernel B atObjectUnit :=
  ⟨t.projected, _, (fiberH t.projection).map_degree x.rep.point_degree⟩

def pointedMap : PointedMap x t.result.kernelClass :=
  ⟨x.rep, t.result, x.rep_eq, rfl, t.projection.zigzag, t.projection.zigzag_h _⟩

attribute [local irreducible] tensorUnitMap

lemma restriction_eq :
    v ≫ᶜ t.result.kernelClass = k ≫ᶜ v ≫ᶜ x := by
  have := t.iso
  have g :
      v.rep.kernelClass ≫ᶜ t.result.kernelClass =
        t.kernel.kernelClass ≫ᶜ v.rep.kernelClass ≫ᶜ x.rep.kernelClass := by
    rw [← KernelClass.comp_eq, ← KernelClass.comp_eq, ← KernelClass.comp_eq]
    apply eq_of_markedIso ((v.rep.comp t.result).point_degree)
      ((t.kernel.comp (v.rep.comp x.rep)).point_degree)
      t.comparison
    change fiberH t.comparison (v.rep.point ⋈ fiberH t.projection x.rep.point) = _
    rw [← prepend_barPair, ←fiberH_comp, t.apply, tensorUnitMap_h, t.mark]
  rw [v.rep_eq, x.rep_eq, ← t.model] at g
  exact g

end IdempotentLift
end Charge.ExteriorSewing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace Charge.ExteriorSewing

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.DG EasternComparison

variable {S T : PointedCategory}

/-- A projected coefficient. -/
structure ProjectedRestriction (x : KernelClass T atObjectUnit) (p : KernelClass S T)
    (a : KernelClass S atObjectUnit) where
  target : KernelClass T atObjectUnit
  map : PointedMap x target
  restriction_eq : p ≫ᶜ target = a

variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V} {ε : V → ℤ}
  {X W Y : PointedAction A v}
  {H : MarkedPairing ε X W} {G : MarkedPairing ε W Y} {Z : MarkedPairing ε X Y}

def ModuleRealization (T : MarkedPairing ε X Y) (c : KernelClass T.targetPointed atObjectUnit) :
    {L : RepresentedKernel T // L.moduleClass = c} :=
  ⟨_, (T.exists_representation c).choose_spec⟩

lemma sewing_compatible (s : W.moduleDiagram.Segal) (F : RepresentedKernel H)
    (L : RepresentedKernel G) :
    (KernelGluing.composition s X Y).CompatibleComposition F L (sewnModule s Z F L) := rfl

def sewnRestriction {M : PointedCategory} (s : W.moduleDiagram.Segal) (Z : MarkedPairing ε X Y)
    (m : KernelClass M W.pointedCategory) (r : KernelClass W.pointedCategory M)
    (rm : r ≫ᶜ m = KernelClass.unit _)
    (u : KernelClass W.pointedCategory H.targetPointed) (pu : H.RepresentsComparison u)
    (p : KernelClass Y.pointedCategory Z.targetPointed) (pp : Z.RepresentsComparison p)
    (F : RepresentedKernel H) (L : RepresentedKernel G)
    (permit : PreservesGenerator (m ≫ᶜ u))
    (k : KernelClass M M) (hk : k.Projector) :
    ProjectedRestriction (sewnModule s Z F L).moduleClass p
      (L.kernel.bimoduleClass ≫ᶜ r ≫ᶜ k ≫ᶜ m ≫ᶜ F.kernel.bimoduleClass ≫ᶜ
          X.pointedCategory.basepointEvaluation) := by
  let t := idempotentLift permit k hk F.moduleClass
  let R := ModuleRealization H t.result.kernelClass
  let g : PointedMap F.moduleClass R.val.moduleClass := by rw [R.property]; exact t.pointedMap
  refine ⟨_, sewnMap s Z L g, ?_⟩
  rw [pp, ComposeKernel.fitting_factorization (sewing_compatible ..), KernelClass.assoc, ← pu, ← pu,
      R.property]
  congr 1
  rw [← KernelClass.assoc m, ←t.restriction_eq, ←KernelClass.assoc, ←KernelClass.assoc, rm,
      KernelClass.unit_compose]

variable {H' : H.RestrictedPairing} {G' : G.RestrictedPairing} {Z' : Z.RestrictedPairing}
variable (i : Comparison H H') (j : Comparison G G') (ℓ : Comparison Z Z')

attribute [local irreducible] sewnModule RepresentedKernel.moduleClass MarkedKernel.bimoduleClass
  KernelClass.compose

def iteratedRestriction {M : PointedCategory} (s : W.moduleDiagram.Segal)
    (m : KernelClass M W.pointedCategory) (r : KernelClass W.pointedCategory M)
    (rm : r ≫ᶜ m = KernelClass.unit _)
    (u : KernelClass W.pointedCategory H'.targetPointed) (pu : H'.RepresentsComparison u)
    (p : KernelClass Y.pointedCategory Z'.targetPointed) (pp : Z'.RepresentsComparison p)
    {F : RepresentedKernel H} {L : RepresentedKernel G} {O : RepresentedKernel Z}
    (g : (KernelGluing.composition s X Y).CompatibleComposition F L O)
    (permit : PreservesGenerator (m ≫ᶜ u))
    (k : KernelClass M M) (hk : k.Projector) :
    ProjectedRestriction (ℓ.pointedMap.kernel ≫ᶜ O.moduleClass) p
      (L.kernel.bimoduleClass ≫ᶜ r ≫ᶜ k ≫ᶜ m ≫ᶜ F.kernel.bimoduleClass ≫ᶜ
          X.pointedCategory.basepointEvaluation) := by
  let D := ModuleRealization H' (i.pointedMap.kernel ≫ᶜ F.moduleClass)
  let E := ModuleRealization G' (j.pointedMap.kernel ≫ᶜ L.moduleClass)
  have a :=
    ComposeKernel.fitting_twin i j ℓ restrictionProperties
      (KernelGluing.compositionCompatible s X Y) g
    (sewing_compatible (Z := Z') (RestrictPoint.segal_row _ _ s) D.val E.val) D.property E.property
  have f₁ :=
    restrictionProperties.preservesKernelClass
      ((i.compatibleClasses_iff _ _ restrictionProperties.reflectsIso).mp D.property)
  have f₂ :=
    restrictionProperties.preservesKernelClass
      ((j.compatibleClasses_iff _ _ restrictionProperties.reflectsIso).mp E.property)
  unfold Comparison.CompatibleClasses at a
  rw [← a, ← f₁, ← f₂]
  let sol :=
    sewnRestriction (W := W.restrictPoint) (H := H') (G := G') (RestrictPoint.segal_row _ _ s) Z' m
      r rm u pu p pp D.val E.val permit k hk
  exact sol

open Skein.EnhancedSewing Decomposition Sweep ExteriorAction

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
variable {r : HeightSplitting} {P : SeamDecomposition r} {b : BarDecomposition P}
  {c : CapDecomposition b}
variable {s : Detection.SewnEvaluation Q} {e : EastCharts c} {σ : Width.PageRows R e}
  {β : Width.PageLocalization s e σ}
variable {D : Morita.DGAlgebra} {port : DerivedHom (slotAlgebra R r) D}
  {stand : DerivedHom D (negativeAlgebra R r)}

abbrev NegativeRestriction (w : CompatibleFactorization β port stand)
    (k : KernelClass (pointedMatch R r) (pointedMatch R r)) :=
  ProjectedRestriction ((pointedAlgebraMap stand).kernel ≫ᶜ (Morita.atEndLeft
        (westModule β)).kernelClass) (pointedAlgebraMap port).kernel
    (w.guest ≫ᶜ k ≫ᶜ w.host)

def negativeRestriction {m : PointedFunctor (pointedMatch R r) W.pointedCategory}
    {t : PointedFunctor (chamberCategory R (slotChamber r)) Y.pointedCategory}
    {z : PointedFunctor (negativeCategory R r) Z.targetPointed}
    (g : RestrictedGluing (Z := Z) m t z H G port stand)
    (h : GluingData (Z := Z) β m t z H G)
    (permit : PreservesGenerator (m.kernel ≫ᶜ g.u))
    (k : KernelClass (pointedMatch R r) (pointedMatch R r)) (hk : k.Projector) :
    NegativeRestriction (g.compatibleFactorization h) k := by
  let a :=
    iteratedRestriction g.host g.guest g.composite h.segal m.kernel m.rightAdjoint h.adjoint_comp
    g.u g.realizesHost g.p g.realizesComposite h.comp_eq permit k hk
  refine ⟨g.factoringKernel ≫ᶜ a.target, ?_, ?_⟩
  · rw [← evaluationL, h.realizesGluedMark, ← KernelClass.assoc _ z.kernel, ← KernelClass.assoc,
        g.factors_through, KernelClass.assoc]
    exact a.map.prepend _
  · rw [← KernelClass.assoc, g.factorization]
    simp only [KernelClass.assoc, a.restriction_eq, RestrictedGluing.compatibleFactorization]

open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

structure RightProjection {B : Morita.DGAlgebra}
    (board : Morita.AlgebraMorphismClass (slotAlgebra R r).op B) (alight :
        Morita.AlgebraMorphismClass B (positiveAlgebra R r))
    (β : Width.PageLocalization s e σ) (f : KernelClass (alg (slotAlgebra R r)) atObjectUnit) where
  module : KernelClass atObjectUnit (alg B)
  map : PointedMap ((rightCapModule β).kernelClass ≫ᶜ alight.asPointedFunctor.rightAdjoint) module
  restriction_eq : module ≫ᶜ board.asPointedFunctor.rightAdjoint = oppositeRight f

variable {k : KernelClass (pointedMatch R r) (pointedMatch R r)}

def transposeProjection {w : CompatibleFactorization β port stand} (f : NegativeRestriction w k)
    {B : Morita.DGAlgebra} (align : D.op = B)
    (board : Morita.AlgebraMorphismClass (slotAlgebra R r).op B) (alight :
        Morita.AlgebraMorphismClass B (positiveAlgebra R r))
    (hb : board = align ▸ DerivedBimodule.quasiFunctorClass (DerivedHom.opp port))
    (ha : alight ≫ₜ (viewVac s r).algebraClass = align ▸ DerivedBimodule.quasiFunctorClass
        (DerivedHom.opp stand)) :
    RightProjection board alight β (w.guest ≫ᶜ k ≫ᶜ w.host) := by
  subst B
  refine ⟨f.target.oppositeModule, ?_, ?_⟩
  · rw [oppositeKernel_eq, KernelClass.assoc, ← PointedFunctor.rightAdjoint_compose,
        ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.asPointedFunctor_comp, ha,
      ← pointedAlgebraMap_face]
    exact f.map.face
  · rw [hb, CompatibleFactorization.pageAction_eq]
    exact (pointedAlgebraMap_face _ _).symm.trans (congrArg KernelClass.oppositeModule
        f.restriction_eq)

abbrev ExteriorProjection {d : BoundaryMap R r} (a : CapProjection β d)
    (k : KernelClass (pointedMatch R r) (pointedMatch R r)) :=
  RightProjection a.bcFactorization.fromSlotAlgebra a.bcFactorization.toBoundary β
    (a.cap ≫ᶜ k ≫ᶜ a.barModule)

def exteriorProjection {w : CompatibleFactorization β port stand} (f : NegativeRestriction w k)
    {d : BoundaryMap R r} (p : BcFactorization d) (align : D.op = p.intermediateTarget)
    (hb : p.fromSlotAlgebra = align ▸ DerivedBimodule.quasiFunctorClass (DerivedHom.opp port))
    (ha : p.toBoundary ≫ₜ (viewVac s r).algebraClass = align ▸ DerivedBimodule.quasiFunctorClass
        (DerivedHom.opp stand)) :
    ExteriorProjection (w.comparisonData p align hb ha) k :=
  transposeProjection f align _ _ hb ha

end Charge.ExteriorSewing

end

end OAI.Geometry.ExoticSphere
