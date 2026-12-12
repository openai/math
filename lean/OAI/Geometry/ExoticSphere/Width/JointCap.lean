import OAI.CategoryTheory.BigradedDG.BarLocalization
import OAI.Geometry.ExoticSphere.Excision.ProductEvaluation
import OAI.Geometry.ExoticSphere.Width.PageSeries
import OAI.Geometry.Skein.SeamGrammar.GluingSquare

/-!
The page denominators satisfy the Ore condition and act compatibly with sewing. Localize the module
of the joint cap along these denominators.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Width.JointCap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence Sweep Decomposition Skein.EnhancedSewing
  Manifold.Gluing Manifold.Cutting
open PageSeries

section

variable {I X Y X' Y' Z : Type}
  {D : Morita.IndexedCategory X} {E : Morita.IndexedCategory Y} {D' : Morita.IndexedCategory X'}
    {E' : Morita.IndexedCategory Y'}
  {B : Morita.IndexedCategory Z} {A : Morita.IndexedCategory I}
  {i : X × Y → Z} {j : X' × Y' → Z} {s : I × Y' → Y}
  {L : Morita.QuasiFunctor (D ⊠ E) B i} {L' : Morita.QuasiFunctor (D' ⊠ E') B j}
  {act : Morita.QuasiFunctor (A ⊠ E') E s}

def onRight (D : Morita.IndexedCategory X) (E : Morita.IndexedCategory Y) (x : X) (y : Y) :
    Morita.CohomologyEnd E y →* Morita.CohomologyEnd (D ⊠ E) (x, y) where
  toFun a := tensorIdLeft D E x a.val
  map_one' := rfl
  map_mul' a b := by
    change tensorIdLeft D E x (a.val ⋄ b.val) =
      (D ⊠ E).mul (tensorIdLeft D E x a.val) (tensorIdLeft D E x b.val)
    exact (congrArg (fun u => Morita.crossProduct u (a.val ⋄ b.val))
        (Morita.id_cohomComp _).symm).trans
      (Morita.TensorFractions.crossProduct_mul _ _ _ _ (.inr Morita.TensorFractions.pure_one)).symm

lemma grade {x y} {z : E.cohomHom y y} (g : Morita.Homogeneous 0 z) :
    Morita.Homogeneous 0 (tensorIdLeft D E x z) :=
  (D.one_degree _).crossProduct_zero g

lemma commutesLocally_air {x x' y y'} {z : E.cohomHom y y} {w : E.cohomHom y' y'}
    (h : E.LocallyNilpotentCommutator z w) (g : Morita.Homogeneous 0 w) :
    (D ⊠ E).LocallyNilpotentCommutator (tensorIdLeft D E x z) (tensorIdLeft D E x' w) :=
  Morita.TensorFractions.locallyNilpotent_crossProduct
    (fun _ => ⟨1, by change _ - _ = 0; rw [Morita.id_cohomComp, Morita.cohomComp_id, sub_self]⟩)
    h Morita.TensorFractions.pure_one ⟨0, g⟩

lemma commutesLocally_pair (k : ActionSquare L L' act)
    (z : ∀ y, E.cohomHom y y) (w : ∀ y, E'.cohomHom y y)
    (gz : ∀ y, Morita.Homogeneous 0 (z y)) (gw : ∀ y, Morita.Homogeneous 0 (w y))
    (nz : ∀ y y', E.LocallyNilpotentCommutator (z y) (z y')) (nw : ∀ y y',
        E'.LocallyNilpotentCommutator (w y) (w y'))
    (move : ∀ a y, act.mapCohomology₂ (A.one a) (w y) = z _)
    (x y x' y') :
    B.LocallyNilpotentCommutator
      (L.mapCohomology (tensorIdLeft D E x (z y)))
      (L'.mapCohomology (tensorIdLeft D' E' x' (w y'))) := by
  refine locallyNilpotentDifference_mate k.square k.exact_square
    (fun u => tensorIdLeft _ _ u.1 (tensorIdLeft _ _ u.2.1 (w u.2.2)))
    (fun _ => grade (grade (gw _))) (grade (gz _)) (grade (gw _))
    (fun _ _ => commutesLocally_air (commutesLocally_air (nw _ _) (gw _)) (grade (gw _))) ?_ ?_
  · rintro ⟨_, _, _⟩
    rw [k.rightAction_tensorId _ _ _ _ (gw _), move]
    exact commutesLocally_air (nz _ _) (gz _)
  · rintro ⟨_, _, _⟩
    rw [k.leftAction_tensorId _ _ _ _ (gw _)]
    exact commutesLocally_air (nw _ _) (gw _)

end

variable {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
  {D E : Manifold.Collars.OrientedBody b}

abbrev Labels (D E : Manifold.Collars.OrientedBody b) :=
  Σ p : PhasedPoints .lifted b, PhasedTangle (endAt D p) × PhasedTangle (endAt E p)

def linked (c : Gluing) (s : Manifold.Collars.OrientedCut Y D E)
    (l : Labels D E) := c.join s l.1 l.2.1 l.2.2

abbrev SignalRows (R : PhasedCategories) (E : Manifold.Collars.OrientedBody b) :=
  ∀ p : PhasedPoints .lifted b, PageDenominators (R.C (endAt E p))

variable {R : PhasedCategories} {c : Gluing} {s : Manifold.Collars.OrientedCut Y D E}

def Stable (σ : SignalRows R E) : Prop :=
  ∀ {u : PhasedSite .lifted} {p q : PhasedPoints .lifted b} (t : BinaryOp u (endAt E q)
      (endAt E p)),
    (∀ y ∉ Set.range E.manifold.innerCollar, t.rightEmbedding.f y = y) →
    ∀ a y d, (R.binaryOp t).mapCohomology₂ ((R.C _).one a) ((σ q).data y d).val =
      ((σ p).data (t.obj a y) d).val

def joinedAction (c : Gluing) (s : Manifold.Collars.OrientedCut Y D E) (σ : SignalRows R E)
    (l : Labels D E) : PolynomialRing →* Morita.CohomologyEnd (R.closedCategory .lifted Y)
      (linked c s l) :=
  ((c.gluingFunctor R s l.1).onEnd l.2).toMonoidHom.comp <|
    (onRight _ _ l.2.1 l.2.2).comp ((σ l.1).data l.2.2).toMonoidHom

def actionFamily (c : Gluing) (s : Manifold.Collars.OrientedCut Y D E) (σ : SignalRows R E)
    (d : PolynomialRing) : Morita.EndFamily ((R.closedCategory .lifted Y).restrict (linked c s)) :=
  fun l => (joinedAction c s σ l d).val

def DegreeZero (σ : SignalRows R E) :=
  ∀ p y d, Denominator d → Morita.Homogeneous 0 ((σ p).data y d).val

private lemma image_ore {I J : Type} {B : Morita.IndexedCategory I} {f : J → I}
    (m : ∀ j, PolynomialRing →* Morita.CohomologyEnd B (f j))
    (g : ∀ d, Denominator d → ∀ j, Morita.Homogeneous 0 (m j d).val)
    (n : ∀ d, Denominator d → ∀ i j, B.LocallyNilpotentCommutator (m i d).val (m j d).val) :
    Morita.OreSystem (A := B.restrict f) ((fun d j => (m j d).val) '' {d | Denominator d}) where
  one_mem := ⟨1, denominator_one, funext fun l => map_one (m l)⟩
  mul_mem := by
    rintro _ _ ⟨d, h, rfl⟩ ⟨d', h', rfl⟩
    exact ⟨_, denominator_mul h h', funext fun l => map_mul (m l) d d'⟩
  comm := by
    rintro _ _ ⟨d, _, rfl⟩ ⟨d', _, rfl⟩
    exact funext fun l => ((Commute.all d d').map (m l)).eq
  degree := by rintro _ ⟨d,h,rfl⟩; exact ⟨0,g d h⟩
  locallyNilpotent := by rintro _ ⟨d,h,rfl⟩; exact n d h

lemma joinedAction_eq (c : Gluing) (s : Manifold.Collars.OrientedCut Y D E) (σ : SignalRows R E)
    (l : Labels D E) (d) :
    (joinedAction c s σ l d).val =
    (c.gluingFunctor R s l.1).mapCohomology (tensorIdLeft _ _ l.2.1 (((σ l.1).data l.2.2) d).val) :=
      rfl

lemma actionFamily_ore (bks : ∀ p q, CollarAction R c s p q)
    {σ : SignalRows R E} (stable : Stable σ) (tuned : DegreeZero σ) :
    Morita.OreSystem (actionFamily c s σ '' {d | Denominator d}) := by
  refine image_ore (joinedAction c s σ) ?_ ?_
  · intro d h l
    rw [joinedAction_eq]
    exact (c.gluingFunctor R s l.1).mapCohomology.map_degree (grade (tuned _ _ _ h))
  · rintro d h ⟨p, x, y⟩ ⟨q, x', y'⟩
    rw [joinedAction_eq, joinedAction_eq]
    let k := bks p q
    exact commutesLocally_pair k.square
      (fun a => ((σ p).data a d).val) (fun a => ((σ q).data a d).val)
      (fun _ => tuned _ _ _ h) (fun _ => tuned _ _ _ h)
      ((σ p).locallyNilpotent d) ((σ q).locallyNilpotent d)
      (fun _ _ => stable _ k.fixes_complement _ _ d) x y x' y'

end Width.JointCap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.JointCap
open Sweep Decomposition Skein.EnhancedSewing Skein.SweepTrace Manifold.Gluing Manifold.Cutting
  OAI.Algebra.BigradedComplex
open PageSeries

def PreservesInsertion (R : PhasedCategories) : Prop :=
  ∀ {u s t : PhasedSite .lifted} (d : BinaryOp u s t) (a : PhasedTangle u),
    ∃ p : UnaryOp s t, p.embedding.f = d.rightEmbedding.f ∧
      ∃ e : ∀ x, d.obj a x = p.obj x,
        ∀ x (v : (R.C s).cohomHom x x),
          (R.binaryOp d).mapCohomology₂ ((R.C _).one a) v =
            Eq.ndrec (motive := fun y => (R.C t).cohomHom y y) ((R.one p).mapCohomology v)
              (e x).symm

namespace TwoGenerators
open Decomposition.Bars Decomposition.Bars.PuncturedTorus

abbrev unionOfAnnuli : TopologicalSpace.Opens surfaceInterior.X :=
  ⟨⋃ b, Set.range (generatorAnnulus b).f,
    isOpen_iUnion fun b =>
      (SmoothStructure.LocalDiffeo.isOpenEmbedding (generatorAnnulus b).pos.regular (generatorAnnulus b).inj).isOpen_range⟩

abbrev commonDomain := surfaceInterior.restrict unionOfAnnuli

def includePatch : C(commonDomain.X, surfaceInterior.X) := ⟨Subtype.val, continuous_subtype_val⟩

lemma ok : commonDomain.atlas.LocalDiffeo surfaceInterior.atlas includePatch :=
  surfaceInterior.atlas.localDiffeoAt_inclusion _

private lemma keeps (b z) : axis b z ∈ unionOfAnnuli :=
  Set.mem_iUnion.mpr ⟨b, (z, 0), ab_axis b z⟩

private def basepoint : commonDomain.X :=
  ⟨Bars.basepoint, by change origin ∈ unionOfAnnuli; rw [← axis_antipode false]; exact keeps _ _⟩

private def generator (b : Bool) : Path TwoGenerators.basepoint TwoGenerators.basepoint where
  toFun t := ⟨generatorPath b anglePath t, keeps _ _⟩
  continuous_toFun := (generatorPath b anglePath).continuous.subtype_mk _
  source' := Subtype.ext (generatorPath b anglePath).source
  target' := Subtype.ext (generatorPath b anglePath).target

private lemma both_map (p q : Skein.SweepTrace.PathClass TwoGenerators.basepoint
      TwoGenerators.basepoint) :
    (p.trans q).map includePatch =
      (p.map includePatch).trans (q.map includePatch) := by
  induction p using Quotient.inductionOn
  induction q using Quotient.inductionOn
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans ..)

private def wordLoop (w : SignedWord Bool) :
    Skein.SweepTrace.PathClass TwoGenerators.basepoint basepoint :=
  Skein.SweepTrace.evaluate (fun b => .mk (TwoGenerators.generator b)) w

lemma wordLoop_eq (w) :
    (wordLoop w).map includePatch = Skein.SweepTrace.evaluate PuncturedTorus.generator w := by
  induction w with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨b, s⟩
    unfold wordLoop
    rw [Skein.SweepTrace.evaluate, Skein.SweepTrace.evaluate, both_map]
    cases s
    · exact congrArg (fun x => (PuncturedTorus.generator b).symm.trans x) ih
    · exact congrArg (fun x => (PuncturedTorus.generator b).trans x) ih

lemma clear (z : Circle) (x : commonDomain.X) :
    handlePage.body.inner.f (z, includePatch x) ∉ Set.range handlePage.body.collar.map := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨b, ⟨y, w⟩, rfl⟩ := Set.mem_iUnion.mp hx
  exact generator_outside_collar b (z, y) w

end TwoGenerators

variable {P : TangleCategories} {L : PhaseLift P} {s t : PhasedSite .lifted}

open TwoGenerators

lemma strips_preserveInsertion (D : SweepHypotheses L) (G : StripFamily loopPair s)
    (H : StripFamily loopPair t)
    (p : UnaryOp s t)
    (eq : ∀ i z x, p.embedding.f ((G.strip i).f (z, includePatch x)) =
      (H.strip i).f (z, includePatch x))
    (a : PhasedTangle s) (v : PolynomialRing) :
    (L.phased.one p).mapCohomology ((G.signalRow D).data a v).val =
      ((H.signalRow D).data (p.obj a) v).val := by
  apply G.transport
  intro i r
  let c := (G.strip i).pull ok Subtype.val_injective
  have fuse : D.bareSweep.trace c a.tangle (wordLoop r.word) =
      D.bareSweep.trace (G.strip i) a.tangle (Skein.SweepTrace.evaluate Bars.PuncturedTorus.generator r.word) := by
    rw [D.bareSweep.restrict c (G.strip i) includePatch (fun _ _ => rfl), wordLoop_eq]
    rfl
  change Algebra.LaurentSeriesAtInfinity.mapAlg _ (D.bareSweep.trace (G.strip i) a.tangle
      (Skein.SweepTrace.evaluate Bars.PuncturedTorus.generator r.word)) = _
  rw [← fuse, D.bareSweep.push p.underlying c (H.strip i) includePatch (eq i), wordLoop_eq]
  rfl

variable {b : OpenManifold 2} {E : Manifold.Collars.OrientedBody b}
    (sits : Manifold.Collars.CollaredDecomposition pageInterior ⟨_, E⟩) (D : SweepHypotheses L)

private lemma degreeZero_seed {seed : LoopGenerators} (G : StripFamily seed s)
    (x : PhasedTangle s) (d) (h : Denominator d) :
    CategoryTheory.BigradedDG.Morita.Homogeneous 0 ((G.signalRow D).data x d).val := by
  rw [show (G.signalRow D).data = (G.gradedRows D).row from rfl]
  exact row_graded (n := 0) (G.gradedRows D) x h.1

private lemma grading_criterion (G : ∀ p : PhasedPoints .lifted b, StripFamily loopPair
      (endAt E p)) :
    DegreeZero (pageRowsOfStrips D G) :=
  fun p => degreeZero_seed D (G p)

lemma degreeZero_pageRows : DegreeZero (pageRows sits D) := by
  unfold pageRows
  exact grading_criterion D (stripFamilies sits)

private lemma cast_end {I : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    (f : ∀ i, A.cohomHom i i)
    {i j} (e : i = j) :
    Eq.ndrec (motive := fun k => A.cohomHom k k) (f i) e = f j :=
  by cases e; rfl

lemma stable_pageRows (low : PreservesInsertion L.phased) : Stable (pageRows sits D) := by
  intro u p q t fixes a x v
  obtain ⟨d, emb, e, h⟩ := low t a
  rw [h]
  have plant :
      (L.phased.one d).mapCohomology ((pageRows sits D q).data x v).val =
        ((pageRows sits D p).data (d.obj x) v).val := by
    apply strips_preserveInsertion
    intro i z y
    rw [emb]
    apply fixes
    rintro ⟨⟨k, c⟩, eq⟩
    have eq' : sits.point (.inl i) (Bars.handlePage.body.inner.f (z, includePatch y)) =
        E.manifold.collar.map (k, toHalf c) :=
      (sits.interior_eq _ _).trans ((congrArg E.manifold.inner.f eq.symm).trans (E.manifold.map_innerCollar _))
    obtain ⟨w, hw, _⟩ := (sits.point_meets ..).mp eq'
    exact clear z y ⟨_, hw.symm⟩
  rw [plant]
  exact cast_end (fun y => ((pageRows sits D p).data y v).val) (e x).symm

end Width.JointCap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Width.JointCap
open PageSeries Sweep Decomposition Skein.EnhancedSewing Manifold.Gluing Manifold.Cutting
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

variable {K : Skein.BallOperations} {R : PhasedCategories}
  {A : Skein.CylinderMovie.CylinderAlgebra .lifted}
variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b} (e : EastCharts c)

lemma preservesInsertion (H : PhasedComparison R A) : PreservesInsertion R :=
  fun d a => ⟨d.slotR a, rfl, fun _ => rfl, fun _ v => H.freezeR d a v⟩

lemma dense (H : PhasedComparison R A) {c : Gluing} (rig : c.PreservesSeam)
    {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b} {Y}
      (s : Manifold.Collars.OrientedCut Y L M) :
    RetractDense (R.closedCategory .lifted Y) (linked c s) := by
  intro x
  obtain ⟨p, l, m, ⟨j⟩⟩ := rig.exists_path_join s x
  exact ⟨⟨p, l, m⟩, _, _, (H.transportIso j).inverse_laws.2⟩

end Width.JointCap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Width.JointCap.Fractions

section
open OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG

variable {I J K D : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

def extendFamily (fr : Morita.FractionCalculus) {f : I → J} (g : RetractDense B f)
    {S : Set D} (d : D → Morita.EndFamily (B.restrict f)) (ore : Morita.OreSystem (d '' S))
    (P : Morita.Bimodule B C) :
    {z : BimoduleExtension P // ∀ i, z.Localizes S (i := f i) (fun s => (d s i).val)} := by
  have ff : (B.inclusion f).FullyFaithful := fun _ _ => by
    rw [funext (B.inclusion_apply f)]
    exact Function.bijective_id
  let ℓ := fr.localize _ ore
  let w := BimoduleExtension.ofAdjunction ((B.inclusion f).bimodule ⊚ P) ℓ.map.rightAdjointData
  refine ⟨BimoduleExtension.extend (B.inclusion f).rightAdjointData ff g w, fun i => ?_⟩
  have wet :=
    BimoduleExtension.localizes_of_image w d i (BimoduleExtension.ofAdjunction_localizes _ _
        (fr.bimoduleFractions ℓ.isLocalization) i)
  have h := BimoduleExtension.extend_localizes ff g w wet (r := (B.inclusion f).rightAdjointData)
  rwa [funext (fun s => B.inclusion_apply f (d s i).val)] at h

def restrictMap (F : Morita.DGFunctor A B) {P Q : Morita.Bimodule B C} (d : Morita.DerivedMap P Q) :
    {D : Morita.DerivedMap (P.resL F) (Q.resL F) //
      ∀ i k (x : (P.resL F).cohomology i k), D.cohomMap x = d.cohomMap (i := F.obj i) x} := by
  refine ⟨((P.asRestriction F).toDerivedMap.trans (d.prepend _)).trans
    (Q.asRestriction F).symm.toDerivedMap, fun i k x => ?_⟩
  rw [Morita.Zigzag.trans_cohomMap, Morita.Zigzag.trans_cohomMap,
      Morita.Zigzag.toDerivedMap_cohomMap, Morita.Zigzag.toDerivedMap_cohomMap,
      Morita.Bimodule.asRestriction_h, Morita.Zigzag.prepend_barPairing]
  let y : (Q.resL F).cohomology i k := d.cohomMap (i := F.obj i) x
  exact (congrArg ((Q.asRestriction F).symm.cohomMap (i := i) (j := k))
    (Q.asRestriction_h F y).symm).trans (Morita.Zigzag.symm_apply _ y)

end

open Skein.EnhancedSewing Decomposition

section
open OAI.Algebra.BigradedComplex

/-- Reflection of a change. -/
def restrictModuleMap {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J}
    {f : I → J} (v : CategoryTheory.BigradedDG.Morita.OppositeAdjunction A B f)
      {P Q : CategoryTheory.BigradedDG.Morita.LeftModule B}
      (d : CategoryTheory.BigradedDG.Morita.DerivedMap P Q) :
    {D : CategoryTheory.BigradedDG.Morita.DerivedMap (v.pullRight P) (v.pullRight Q) //
      ∀ i (x : P.cohomology (f i) ()), D.cohomMap (v.pullClass P x) = v.pullClass Q (d.cohomMap x)} := by
  let t := restrictMap (CategoryTheory.BigradedDG.Morita.scalarAlgebra.op.scalar ()) d.op
  let g :
      CategoryTheory.BigradedDG.Morita.DerivedMap (CategoryTheory.BigradedDG.Morita.oppositeModule
          P) (CategoryTheory.BigradedDG.Morita.oppositeModule Q) := t.val
  have h (j) (x : P.cohomology j ()) :
      g.cohomMap (CategoryTheory.BigradedDG.Morita.oppositeClass P x) =
        CategoryTheory.BigradedDG.Morita.oppositeClass Q (d.cohomMap x) :=
    (t.property () j _).trans (d.op_cohomMap x)
  refine ⟨g.append _, fun i x => ?_⟩
  change (g.append _).cohomMap (CategoryTheory.BigradedDG.Morita.oppositeClass P x ⋈
      v.rightAdjoint.generator i) = _
  rw [CategoryTheory.BigradedDG.Morita.Zigzag.append_barPairing, h]
  rfl

end

def PasteRestriction {R : PhasedCategories} (u : Sewing R) :=
  ∀ {b : Manifold.Gluing.OpenManifold 2} {L M N : Manifold.Collars.OrientedBody b}
    {YL YR Y : Manifold.Collars.OrientedManifold 3}
    (s : CutTriple YL YR Y L M N)
    {left left' : CategoryTheory.BigradedDG.Morita.LeftModule (R.closedCategory .lifted YL)}
    (right : CategoryTheory.BigradedDG.Morita.LeftModule (R.closedCategory .lifted YR))
    (d : CategoryTheory.BigradedDG.Morita.DerivedMap left left'),
    {D : CategoryTheory.BigradedDG.Morita.DerivedMap (u.sewModules s left right).paste
        (u.sewModules s left' right).paste //
      ∀ {p : PhasedPoints .lifted b} l n m x y,
        D.cohomMap ((u.sewModules s left right).pairing (p := p) l n m x y) =
          (u.sewModules s left' right).pairing l n m (d.cohomMap x) y}

section
open Skein.SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory

def pasteRestriction {D : PhasePair} {m : D.Reflection} (C : Skein.SeamAction.SewingOperations m) :
    PasteRestriction C.sewing := by
  intro b L M N YL YR Y v A A' B d
  let r := C.sewingAction .lifted
  refine ⟨DerivedHom.zigzag (r.vertical v d.derivedHom (𝟙 (Ho.of B))), ?_⟩
  intro p l n u x y
  change (DerivedHom.zigzag (r.vertical v d.derivedHom (𝟙 (Ho.of B)))).cohomMap
    ((r.compositeModule v A B).pairing l n u x y) =
    (r.compositeModule v A' B).pairing l n u (d.cohomMap x) y
  rw [DerivedHom.zigzag_h, r.vertical_h, d.derivedHom_cohomology, DerivedHom.fiberH_id]

end

open PageSeries Sweep Manifold.Gluing Manifold.Cutting
  OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b} (e : EastCharts c)

lemma localizedRestriction {K : Skein.BallOperations} {R : PhasedCategories}
    {Q : FilmEvaluation K R} (s : Detection.SewnEvaluation Q)
    (z : BimoduleExtension (s.barModule e)) (σ : PageRows R e)
    (wet : ∀ i, z.Localizes {d | Denominator d} (i := linked s.sewing.gluing e.barCharts.cut i)
      (fun d => (actionFamily s.sewing.gluing e.barCharts.cut σ d i).val)) :
    LocalizesBar s e σ z.map :=
  fun p x y => wet ⟨p, x, y⟩ ()

attribute [local irreducible] extendFamily restrictModuleMap

def localizedPaste {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
    (s : Detection.SewnEvaluation Q)
    (ps : PasteRestriction s.sewing) (σ : PageRows R e) (z : BimoduleExtension (s.barModule e))
    (rinsed : LocalizesBar s e σ z.map) : PageLocalization s e σ := by
  let n := ps (s.polygonGluing r).toCutTriple (s.capModule e) z.map
  let v := restrictModuleMap (s.reverseBoundary r) n.val
  exact ⟨z.target, z.map, rinsed, n.val, n.property, v.val, v.property⟩

/-- Joint cap change. -/
def jointCap {K : Skein.BallOperations} {P : TangleCategories} {L : PhaseLift P}
    {Q : FilmEvaluation K L.phased}
    {A : Skein.CylinderMovie.CylinderAlgebra .lifted}
    (s : Detection.SewnEvaluation Q) (fr : CategoryTheory.BigradedDG.Morita.FractionCalculus)
      (ps : PasteRestriction s.sewing)
    (H : PhasedComparison L.phased A) (rig : s.sewing.gluing.PreservesSeam)
    (bks : ∀ p q, Nonempty (CollarAction L.phased s.sewing.gluing e.barCharts.cut p q))
    (w : Manifold.Collars.CollaredDecomposition pageInterior e.barCharts.page.toCollaredPiece)
      (D : SweepHypotheses L) :
    PageLocalization s e (pageRows w D) := by
  let z := extendFamily fr (dense H rig e.barCharts.cut) _
    (actionFamily_ore (fun p q => (bks p q).some)
      (stable_pageRows w D (preservesInsertion H)) (degreeZero_pageRows w D)) (s.barModule e)
  exact localizedPaste e s ps _ z.val (localizedRestriction e s z.val _ z.property)

end Width.JointCap.Fractions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Width

namespace JointCap

theorem equatorComparison :
    ∀ p q, Nonempty (CollarAction Excision.phaseLift.phased Excision.sewingEvaluations.sewing.gluing
        Excision.easternProductCharts.barCharts.cut p q) :=
  Skein.Collar.ComparisonSpan.curves
    (Excision.Pasting.sewingModel.sewingAction .lifted).modelComparison Excision.Chamber.reflection
    (Excision.Chamber.enhancedModel.segalClasses .lifted)
      (Excision.Pasting.dualityModel .lifted).satisfiesExcision Excision.easternProductCharts.barCharts.cut

end JointCap

def jointCapChange :
    PageLocalization Excision.sewingEvaluations Excision.easternProductCharts pageSeries :=
  JointCap.Fractions.jointCap (L := Excision.phaseLift) Excision.easternProductCharts
    Excision.sewingEvaluations CategoryTheory.BigradedDG.moduleLocalization
    (JointCap.Fractions.pasteRestriction Excision.Pasting.sewingModel)
    (Excision.Chamber.reflection.cylinderRealization .lifted) Skein.SeamAction.gluingSystem_rigid
      JointCap.equatorComparison PageSeries.stripPlacements PageSeries.sweepHypotheses

end Width

end

end OAI.Geometry.ExoticSphere
