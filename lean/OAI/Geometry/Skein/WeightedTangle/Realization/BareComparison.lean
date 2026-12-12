import OAI.Geometry.Skein.WeightedTangle.DiskComparison
import OAI.Geometry.Skein.WeightedTangle.Realization.BareOperations
import OAI.Geometry.Skein.WeightedTangle.Realization.InputLayouts

/-!
Evaluation of bare operations commutes with filling contexts and pushing the comparison arrows
forward.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

open scoped OAI.CategoryTheory.BigradedDG.Morita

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
open scoped OAI.CategoryTheory.DG.GrassmannH
set_option backward.isDefEq.lazyProjDelta false

section
variable {A B : DGCat} (f : A ⟶ B)
    {x y : A.Obj} {s t : B.Obj} {m n : BundledGrassmannHom B}

abbrev pass :
    Morita.CohomologyMap (A.bundled.homComplex x y) (B.bundled.homComplex (f.obj x) (f.obj y)) :=
  .ofMap (f.map x y)

def mapConjugate (p : IsoFromTo m (f.obj x) s) (q : IsoFromTo n (f.obj y) t) :
    Morita.CohomologyMap (A.bundled.homComplex x y) (B.bundled.homComplex s t) :=
  (Morita.CohomologyMap.atLeft (Morita.IndexedCategory.compPair ..) q.gr).comp
    ((Morita.CohomologyMap.atRight (Morita.IndexedCategory.compPair ..) p.symm.gr).comp (pass f))

lemma pen_pass (u : BarGluing.DGHom A x y) :
    (fieldGraph f).mapCohomology u = pass f u :=
  Morita.toQuasiFunctor_cohomology (toFun f) x y u

lemma mapConjugate_naturality (p : IsoFromTo m (f.obj x) s) (q : IsoFromTo n (f.obj y) t)
    (v : GrassmannHomH A x y) :
    CommSquare ((BundledGrassmannHom.put v).map f) (.put (GrassmannH.map (mapConjugate f p q) v)) m
      n := by
  obtain ⟨b, h⟩ :=
    CommSquare.fill_bottom (u := ((BundledGrassmannHom.put v).map f)) p.invertible p.src q.src
  suffices BundledGrassmannHom.put (GrassmannH.map (mapConjugate f p q) v) = b by rw [this]; exact h
  rw [h.bottom_formula p.invertible]
  conv_rhs =>
    rw [← p.symm.plain_val, ← q.plain_val, ← BundledGrassmannHom.assoc,
      BundledGrassmannHom.map_put, BundledGrassmannHom.plain, BundledGrassmannHom.plain, BundledGrassmannHom.put_compTotal, BundledGrassmannHom.put_compTotal]
  rw [mapConjugate, GrassmannH.map_comp, GrassmannH.map_comp,
    ← GrassmannH.post_pure_left _ q.gr, ← GrassmannH.post_pure_right _ _ p.symm.gr]
  rfl

variable {g : A.Obj → B.Obj} {b : A.Obj → BundledGrassmannHom B}
  (r : ∀ x, IsoFromTo (b x) (f.obj x) (g x))

def functorConjugate : Morita.QuasiFunctor A.bundled.underlying B.bundled.underlying g :=
  MarkedDG.relabel (fieldGraph f) g (fun x => (r x).iso)

lemma functorConjugate_h (u : BarGluing.DGHom A x y) :
    (functorConjugate f r).mapCohomology u = mapConjugate f (r x) (r y) u := by

  change _ = (r y).iso.val ⋄ pass f u ⋄ (r x).iso.inv
  rw [← pen_pass]
  apply ((functorConjugate f r).universal _ _).injective
  dsimp only
  rw [Morita.QuasiFunctor.lift_mark]
  dsimp only [functorConjugate, MarkedDG.relabel]
  rw [Morita.rightAction_assoc, Morita.CohomologyIso.inv_val_mul, ←Morita.rightAction_assoc,
      Morita.QuasiFunctor.lift_mark, Morita.actions_commute]

end

namespace PartialComparison

variable {G : GlobalDiagram .bare}
variable {f : BareToWeighted G S}

variable (r : f.DefinedWithoutPorts) (q : OperationEvaluation E d)
variable {x y z : DecoratedTangle b}

def mapHom : Morita.CohomologyMap ((actual G b).homComplex x y)
    (E.interpretation.complex (ClosedTerm.weightZero X x) (ClosedTerm.weightZero X y)) :=
  mapConjugate (f.composite _ (r.weightZero x)) (f.image q x _) (f.image q y _)

def comparisonFunctor (b : WeightedTangle.Boundary M) (h) :
    Morita.QuasiFunctor (actual G b) (E.interpretation.category (.weightZero b h)).underlying
      (fun x => E.eval (ClosedTerm.weightZero X x)) :=
  functorConjugate (f.composite _ (r.ok b h)) (fun x => f.image q x _)

lemma comparisonFunctor_h (u : (actual G b).cohomHom x y) :
    (comparisonFunctor r q b ⟨x⟩).mapCohomology u = mapHom r q u :=
  functorConjugate_h ..

lemma mapHom_one (x : DecoratedTangle b) :
    mapHom r q ((actual G b).one x) =
      E.interpretation.one (ClosedTerm.weightZero X x) := by
  rw [← comparisonFunctor_h]
  exact Morita.QuasiFunctor.mapCohomology_one ..

lemma mapHom_mul (u : (actual G b).cohomHom y z)
    (v : (actual G b).cohomHom x y) :
    mapHom r q (u ⋄ v) = mapHom r q u ⋄ mapHom r q v := by
  rw [← comparisonFunctor_h, ← comparisonFunctor_h, ← comparisonFunctor_h]
  exact Morita.QuasiFunctor.mapCohomology_mul ..

abbrev rightBundledHom (x y : DecoratedTangle b) (v : GrassmannH ((actual G b).homComplex x y)) :=
  (BundledGrassmannHom.put (A := (actual G b).toCategory) v).map (f.composite _ (r.weightZero x))

lemma mapHom_naturality (v : GrassmannH ((actual G b).homComplex x y)) :
    CommSquare (rightBundledHom r x y v) (.put (GrassmannH.map (mapHom r q) v))
      (bareValue q x) (bareValue q y) :=
  mapConjugate_naturality _ (f.image q x _) (f.image q y _) _

lemma mapHom_dot (u : (actual G b).cohomHom x y) (i) :
    CommSquare (rightBundledHom r x y (Grassmann.monomial i u))
      (.put (Grassmann.monomial i (mapHom r q u)))
      (bareValue q x) (bareValue q y) := by
  rw [← GrassmannH.map_monomial]
  exact mapHom_naturality ..

end PartialComparison

namespace Coefficients
variable {A B : DGCat} {x y : A.Obj}

abbrev put (u : BarGluing.DGHom A x y) (i : Grassmann.Support) : BundledGrassmannHom A :=
  BundledGrassmannHom.put (Grassmann.monomial i u)

lemma put_run (f : A ⟶ B) (u : BarGluing.DGHom A x y) (i) :
    (put u i).map f = put (pass f u) i := by
  rw [put, BundledGrassmannHom.map_put, put, ← GrassmannH.map_monomial]; rfl

open OAI.CategoryTheory.DG.Grassmann in
lemma put_test {u v : BarGluing.DGHom A x y} (e : ∀ i, put u i = put v i) : u = v := by
  have k (i) : parityProj i u = parityProj i v := by
    have h := congrArg (coeff i) (BundledGrassmannHom.put_injective (e i))
    rwa [coeff_monomial, ite_eq_left rfl, coeff_monomial, ite_eq_left rfl] at h
  have l (x : BarGluing.DGHom A x y) : parityProj ∅ x + parityProj {0} x = x := by
    rw [parityProj_apply, parityProj_apply, paritySign_empty, paritySign_singleton]
    module
  exact (l u).symm.trans (by rw [k, k, l])

variable {s : WeightedTangle.Site M}

abbrev functorialAction (u : Arrow E.interpretation s) (i : Grassmann.Support) :
    BundledGrassmannHom (categoryAt S s) :=
  put (x := E.eval u.src) (y := E.eval u.tgt) u.val i

lemma functorialAction_test {u v : Arrow E.interpretation s} (p : u.src = v.src) (q : u.tgt = v.tgt)
    (e : ∀ i, functorialAction u i = functorialAction v i) : u = v := by
  cases u; cases v; cases p; cases q
  exact congrArg _ (put_test e)

end Coefficients

end

end OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

/-! Moving captured arrows along black motion. -/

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
open scoped OAI.CategoryTheory.DG.GrassmannH
set_option backward.isDefEq.lazyProjDelta false

namespace PartialComparison
variable {G : GlobalDiagram .bare} {f : BareToWeighted G S} (r : f.DefinedWithoutPorts)
variable {t : P → WeightedTangle.Boundary M} {x y : ∀ p, DecoratedTangle (t p)}
variable (a : DecoratedTanglePlot x) (b : DecoratedTanglePlot y)

abbrev bareFamily : SiteFamily P :=
  ⟨_, _, .weightZero a⟩

abbrev nullaryCertificate : ObjectFamily (bareFamily a).asPlot.showColor :=
  ⟨x, a⟩

def emptyLabels (E : TermEvaluation S X) :
    MovingPresentation E (bareFamily a) (fun p => ClosedTerm.weightZero X (x p)) where
  finiteLabels := ⟨0, _, voidInputContext, fun i => Fin.elim0 i⟩
  op := evaluatedArrow _ (.weightZero a) (fun p => finite_at_weightZero (x p))
  shape p := constantSweep_join (finite_at_weightZero (x p)) _
  entry := blankEntry S voidInputContext
  inputs i := Fin.elim0 i
  up := nilUp

lemma face_emptyLabels (q : OperationEvaluation E True) (p) :
    (PartialComparison.emptyLabels a E).atFace q p = bareValue q (x p) :=
  opIso_nullaryValue q (finite_at_weightZero _) _ ((PartialComparison.emptyLabels a E).shape p) ..

include r
lemma bareFamily_test : f.test (bareFamily a) := r _ fun _ _ => rfl

lemma pool_emptyLabels :
    (PartialComparison.emptyLabels a E).value = (f.comparisonAt (bareFamily a)
        (bareFamily_test r a)).obj (nullaryCertificate a) := by
  rw [MovingPresentation.value, MovingPresentation.contextMap, S.push_comp]
  have e : underlyingFamily (g := bareFamily a) (.weightZero a) = nullaryCertificate a :=
    ObjectFamily.ext fun _ => RegularTangle.all_weightZero _
  rw [← e]
  exact f.exposes_evaluatedArrow (.weightZero a) (fun _ => finite_at_weightZero _) _ _

variable {q : OperationEvaluation E True} {D : RestrictedTransport E.interpretation True}

abbrev phaseHom :=
  (fiber G (bareFamily a).asPlot.showColor).cohomHom (nullaryCertificate a) (nullaryCertificate b)

def compareComponent (u : phaseHom (G := G) a b) (i : Grassmann.Support) :=
  (Coefficients.put (A := (fiber G (bareFamily a).asPlot.showColor).toCategory)
    (x := nullaryCertificate a) (y := nullaryCertificate b) u i).map (f.comparisonAt _ (bareFamily_test r a))

abbrev restrictArrow (p : P) (u : phaseHom (G := G) a b) :
    (actual G (t p)).cohomHom (x p) (y p) :=
  stepMap (F := G) (x := nullaryCertificate a) (y := nullaryCertificate b) p u

omit r in
private lemma sample_coefficients {c : Color (allSignatures .bare) P} {x y : ObjectFamily c}
    (u : (fiber G c).cohomHom x y) (i) (p : P) :
    (Coefficients.put (A := (fiber G c).toCategory) (x := x) (y := y) u i).map (sample G c p) =
      Coefficients.put (A := (actual G (c.signature p)).toCategory) (x := x.get p) (y := y.get p)
        (stepMap (F := G) (x := x) (y := y) p u) i :=
  Coefficients.put_run (A := (fiber G c).toCategory) (x := x) (y := y) (sample G c p) u i

lemma compareComponent_face (u : phaseHom (G := G) a b) (i : Grassmann.Support) (p : P) :
    (compareComponent r a b u i).map (face S (bareFamily a) p) =
      rightBundledHom r (x p) (y p) (Grassmann.monomial i (restrictArrow (G := G) a b p u)) := by
  rw [compareComponent, ← BundledGrassmannHom.map_comp]
  erw [← f.sample_composite (bareFamily a) p _ (r.weightZero (x p)), BundledGrassmannHom.map_comp]
  rw [sample_coefficients]
  rfl

lemma compareComponent_face_square (q : OperationEvaluation E True) (p : P)
    (u : phaseHom (G := G) a b) (i : Grassmann.Support) :
    CommSquare ((compareComponent r a b u i).map (face S (bareFamily a) p))
      (E.bundledHom (.weightZero X (x p)) (.weightZero X (y p))
        (Grassmann.monomial i (mapHom r q (x := x p) (y := y p) (restrictArrow (G := G) a b p u))))
      ((PartialComparison.emptyLabels a E).atFace q p) ((PartialComparison.emptyLabels b E).atFace q
          p) := by
  rw [face_emptyLabels, face_emptyLabels, compareComponent_face]
  exact mapHom_dot r q (x := x p) (y := y p) (restrictArrow (G := G) a b p u) i

lemma transport (apt : q.Apt D) (p z : P) (u : phaseHom (G := G) a b) :
    D.move (.weightZero X a p z) (.weightZero X b p z)
      (mapHom r q (restrictArrow (G := G) a b p u)) =
      mapHom r q (restrictArrow (G := G) a b z u) := by
  apply Coefficients.put_test
  intro i
  have k :=
    apt.evaluationTransport (s := bareFamily a) (.weightZero X a p z) (.weightZero X b p z)
      (PartialComparison.emptyLabels a E) (PartialComparison.emptyLabels b E)
    (compareComponent r a b u i) (by rw [pool_emptyLabels r]; rfl) (by rw [pool_emptyLabels r]; rfl)
    (Grassmann.monomial i (mapHom r q (restrictArrow (G := G) a b p u))) (compareComponent_face_square r a b q p u i)
  rw [GrassmannH.map_monomial] at k
  exact k.unique_bottom (compareComponent_face_square r a b q z u i)
    ((PartialComparison.emptyLabels a E).isoFromTo q z).invertible

omit r in
lemma shift_restrictArrow (s : IsLocal G) (p z : P) (u : phaseHom (G := G) a b) :
    (bareTheory s).move a b p z (restrictArrow (G := G) a b p u) =
      restrictArrow (G := G) a b z u :=
  bareTheory_move s (x := nullaryCertificate a) (y := nullaryCertificate b) p z u

lemma move_mapHom (s : IsLocal G) (apt : q.Apt D) (p z : P)
    (u : (actual G (t p)).cohomHom (x p) (y p)) :
    D.move (.weightZero X a p z) (.weightZero X b p z)
      (mapHom r q u) = mapHom r q ((bareTheory s).move a b p z u) := by
  obtain ⟨v, e⟩ := (stepMap_bij s (nullaryCertificate a) (nullaryCertificate b) p).2 u
  change restrictArrow (G := G) a b p v = u at e
  rw [← e, shift_restrictArrow]
  exact transport r a b apt p z v

end PartialComparison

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
open scoped OAI.CategoryTheory.DG.GrassmannH
set_option backward.isDefEq.lazyProjDelta false

section
variable {I : Type} {a : I → Color (allSignatures .bare) Topology.Prism.unit}
  {o : Color (allSignatures .bare) Topology.Prism.unit}

lemma test {W V : Operation a o} (d : W.used = V.used)
    (l : ∀ i h k, (W.op Topology.Prism.unit.point).placements ⟨i, h⟩ =
        (V.op Topology.Prism.unit.point).placements ⟨i, k⟩)
    (x : ∀ i, DecoratedTangle ((a i).signature Topology.Prism.unit.point))
    (e : (W.op Topology.Prism.unit.point).insert (fun i => x i) =
        (V.op Topology.Prism.unit.point).insert (fun i => x i)) : W = V := by
  rcases W with ⟨u, m⟩; rcases V with ⟨v, n⟩; cases d
  refine congrArg (Operation.mk u) (OperationFamily.ext (fun p => ?_) (by funext i p; rfl))
  rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]
  exact Insertion.insertionSample_ext (funext fun i => l i i.prop i.prop) (fun i => x i) e

end

abbrev inversePowerOne (s : WeightedTangle.Site M) (_ : Fin 1) : WeightedTangle.Site M := s

private lemma unit_injective : Function.Injective (fun _ : Unit => (0 : Fin 1)) :=
  injective_of_subsingleton _

section
variable {t : WeightedTangle.Site N}
  (A : RegularOp (fun _ : Unit => t) s) (dry : WeightedTangle.FiniteNonzeroFibers A.profile)

abbrev mono : StationaryOp (inversePowerOne t) s :=
  StationaryOp.resolvedTangle unit_injective A dry

lemma mono_mem : 0 ∈ (mono A dry).dom :=
  StationaryOp.resolvedTangle_mem (t := inversePowerOne t) unit_injective A dry ()

lemma mono_join (x : Fin 1 → ClosedTerm X True t) :
    (mono A dry).join x = Context.fill (Term.pure X A) (x 0) :=
  StationaryOp.resolvedTangle_join (t := inversePowerOne t) unit_injective A dry x

lemma mono_partialContext (x : Fin 1 → ClosedTerm X True t) :
    (mono A dry).partialContext x ⟨0, mono_mem A dry⟩ = Term.pure X A :=
  (StationaryOp.resolvedTangle_partialContext (t := inversePowerOne t) unit_injective A dry x
      ()).trans
    (Term.test_partialSubstitution _ _ _ _ rfl rfl).symm

lemma mono_project :
    Realization.project.totalMap.map (mono A dry).arrow = (vertexUnary A.pack).toArrow := by
  refine Index.ext rfl ?_
  intro i
  change Fin 1 at i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim ..
  let v (_ : Fin 1) := vertex t.boundary
  change PartialOp.operationFamily (mono A dry) = (vertexUnary A.pack).atInput v 0
  refine test ?_ ?_ (fun _ => t.viable_sig.some) ?_
  · apply Set.ext
    intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim ..
    exact iff_of_true (mono_mem A dry) (Unary.mem_atInput ..)
  · intro i h k
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim ..
    exact (StationaryOp.resolvedTangle_pack_e (t := inversePowerOne t) unit_injective A dry
        ()).trans
      (congrArg Leg.embedding (Unary.leg_atInput (u := v) 0 (vertexUnary A.pack) _)).symm
  · exact StationaryOp.resolvedTangle_pack_act (t := inversePowerOne t) unit_injective A dry _

lemma mono_active : Active (mono A dry).arrow :=
  StationaryOp.active _ fun i => Subsingleton.elim 0 i ▸ mono_mem A dry

lemma slotHom_inversePowerOne (b : S.LiftedArrow (inputContext (inversePowerOne t))) :
    slotHom S b 0 = S.arrowVal b := by
  rw [slotHom, slotAt, Families.slotAt_unique (P := Topology.Prism.unit) (.const t), S.send_id]

variable {q : OperationEvaluation E d} {W : ContextAction E.interpretation}

lemma mono_valid (valid : q.Valid W)
    {x y : ClosedTerm X True t} {e g : S.LiftedObject (inputContext (inversePowerOne t))} {u v}
    (h : E.Up d (fun _ => x) e (fun _ => u))
    (k : E.Up d (fun _ => y) g (fun _ => v))
    {b : BundledGrassmannHom (categoryAt S t)} {z}
    (leg : CommSquare b (E.bundledHom x y z) u v) :
    CommSquare (b.map (S.activeMap (mono_active A dry)))
      (E.bundledHom _ _ (GrassmannH.map (W.act (Term.pure X A)) z))
      (q.opIso (mono A dry) (fun _ => x) e (fun _ => u))
      (q.opIso (mono A dry) (fun _ => y) g (fun _ => v)) := by
  obtain ⟨s, rfl, rfl, r⟩ := lift_inputs S (inversePowerOne t) e g (fun _ => b)
    (fun _ => leg.topLeft.symm.trans (h.leg _).src)
    (fun _ => leg.topRight.symm.trans (k.leg _).src)
  obtain rfl := r 0
  have w := valid (mono A dry) ⟨_, mono_mem A dry⟩
    (fun _ ne => (ne (Subsingleton.elim ..)).elim)
    s h k (fun _ ne => (ne (Subsingleton.elim ..)).elim) z leg
  rw [S.send_arrowVal s (mono_active A dry), mono_partialContext] at w
  rw [slotHom_inversePowerOne]
  exact w

end

variable {b : WeightedTangle.Boundary M} {a : WeightedTangle.Boundary N}
variable (dom : Nonempty (DecoratedTangle a)) (cod : Nonempty (DecoratedTangle b))
  (p : PhasedTangle.Unary a b) (big : NondegenerateInputs (fun _ : Unit => N) M)

abbrev singleton : RegularOp (fun _ : Unit => Site.weightZero a dom) (.weightZero b cod) :=
  RegularOp.weightZero _ _ p big

lemma weightZero_finiteTransport {w} (h : WeightZero w) :
    WeightedTangle.FiniteNonzeroFibers (M := M) w := by
  intro c n
  rw [h c n, support_zero]
  exact finite_empty

lemma singleton_finiteTransport :
    WeightedTangle.FiniteNonzeroFibers (BareComparison.singleton dom cod p big).profile :=
  weightZero_finiteTransport (RegularOp.weightZero_weightZero _ _ _ _)

/-- Realization of a black unary. -/
abbrev unary :=
  mono _ (singleton_finiteTransport dom cod p big)

lemma unary_project :
    Realization.project.totalMap.map (unary dom cod p big).arrow = (vertexUnary p).toArrow := by
  rw [unary, mono_project, BareComparison.singleton, RegularOp.pack_weightZero]

abbrev unary_context (X : Labels) : Context X True (.weightZero a dom) (.weightZero b cod) :=
  Term.weightZero X _ _ p big

abbrev applyOp (x : DecoratedTangle a) : DecoratedTangle b := p.insert (fun _ => x)

lemma applyOp_fill (x : DecoratedTangle a) :
    (unary_context dom cod p big X).fill (.weightZero X x) =
      ClosedTerm.weightZero X (applyOp p x) :=
  Term.plug_weightZero _ big (fun _ => x)

lemma applyOp_join (x : DecoratedTangle a) :
    (unary dom cod p big).join (fun _ => ClosedTerm.weightZero X x) =
      ClosedTerm.weightZero X (applyOp p x) :=
  (mono_join _ _ _).trans (applyOp_fill ..)

abbrev bareEntry (x : DecoratedTangle a) (S : SectionSystem.{w} SiteContexts) :=
  nullaryEntry (v := inversePowerOne (.weightZero a ⟨x⟩)) (fun _ => .weightZero x)
    (fun _ => finite_at_weightZero x) S

lemma bareEntry_up (q : OperationEvaluation E d) (x : DecoratedTangle a) :
    E.Up d (fun _ => ClosedTerm.weightZero X x) (bareEntry x S) (fun _ => bareValue q x) :=
  loaded (v := inversePowerOne (.weightZero a ⟨x⟩)) q (fun _ => .weightZero x)
    (fun _ => finite_at_weightZero x)

lemma applyOp_opIso (q : OperationEvaluation E d) (x : DecoratedTangle a) :
    q.opIso (unary dom cod p big) (fun _ => ClosedTerm.weightZero X x)
      (bareEntry x S) (fun _ => bareValue q x) = bareValue q (applyOp p x) :=
  nullaryEntry_opIso q (fun _ => .weightZero x) (fun _ => finite_at_weightZero x)
    (unary dom cod p big) (finite_at_weightZero _) (applyOp_join ..)

namespace PartialComparison
variable {G : GlobalDiagram .bare} {f : BareToWeighted G S}
  (r : f.DefinedWithoutPorts) {q : OperationEvaluation E d} {W : ContextAction E.interpretation}
    {x y : DecoratedTangle a}

lemma rightBundledHom_run (i) (u : (actual G a).cohomHom x y) :
    (rightBundledHom r x y (Grassmann.monomial i u)).map (S.activeMap
        (mono_active _ (singleton_finiteTransport dom cod p big))) =
      rightBundledHom r (applyOp p x) (applyOp p y)
        (Grassmann.monomial i (pass (x := x) (y := y) (push G p) u)) := by
  rw [rightBundledHom, ← BundledGrassmannHom.map_comp,
      ← f.push_composite p _ (r.ok b cod) _ (unary_project dom cod p big), BundledGrassmannHom.map_comp]
  exact congrArg (BundledGrassmannHom.map · (f.composite _ (r.ok b cod)))
    (Coefficients.put_run (A := (actual G a).toCategory) (B := (actual G b).toCategory) (x := x) (y := y) (push G p) u i)

abbrev comparisonArrow (q : OperationEvaluation E d) (u : (actual G a).cohomHom x y) :=
  E.interpretation.arrow (.weightZero X x) (.weightZero X y) (mapHom r q u)

lemma push_mapHom (s : IsLocal G) (valid : q.Valid W)
    (u : (actual G a).cohomHom x y) :
    W.applyContext (unary_context dom cod p big X) (comparisonArrow r q u) =
      comparisonArrow r q (((bareTheory s).unary p).mapCohomology u) := by
  change _ = comparisonArrow r q ((fieldGraph (push G p)).mapCohomology u)
  rw [pen_pass]
  apply Coefficients.functorialAction_test (applyOp_fill ..) (applyOp_fill ..)
  intro i
  have h := mono_valid _ (singleton_finiteTransport dom cod p big) valid
    (bareEntry_up q x) (bareEntry_up q y) (mapHom_dot r q u i)
  rw [rightBundledHom_run, applyOp_opIso, applyOp_opIso, GrassmannH.map_monomial] at h
  exact h.unique_bottom (mapHom_dot r q _ i)
    (f.image q _ (r.ok b cod)).invertible

end PartialComparison

end

end OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison
