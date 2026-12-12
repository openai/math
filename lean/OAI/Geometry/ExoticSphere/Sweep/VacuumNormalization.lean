import OAI.Geometry.ExoticSphere.Holonomy.SheetEvaluation
import OAI.Geometry.ExoticSphere.Sweep.BendHomotopy
import OAI.Geometry.ExoticSphere.Sweep.RingBounds
import OAI.Geometry.Skein.SolidTorus.PolarCoordinates
import OAI.Geometry.Skein.SweepTrace
import OAI.Geometry.Skein.WeightedTangle.DiskComparison

/-!
A filling of the vacuum aperture fixes the scalar in the comparison of the graph and the torus
trace.
-/

/-! ## Filling test fixes the scalar -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open _root_.OAI.Geometry.ExoticSphere.Sweep.Decomposition Skein Skein.TangleCategory Skein.FramedFamily
open Holonomy Skein.EnhancedSewing Skein.SweepTrace AnnularWords

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace VacuumNormalization
variable {R : PhasedCategories} {K : BallOperations} {b : CylinderOps}

abbrev torusSite := nil .bare models.torus.cylinder

abbrev emptyWire : EnhancedSewing.PhasedTangle torusSite := EnhancedSewing.emptyTangle

abbrev Film := PhasedFilm K emptyWire emptyWire

abbrev cell (Q : FilmEvaluation K R) (pos : Bool) : (R.C torusSite).cohomHom emptyWire emptyWire :=
  Q.eval (bareSheet models K pos)

theorem cell_grade (Q : FilmEvaluation K R) (pos : Bool) :
    Morita.Homogeneous 0 (cell Q pos) :=
  (singleSheet_bareSheet _ _ pos).degree_zero ▸ Q.degree _

variable {P : TangleCategories} (L : PhaseLift P) (F : SweepTrace.Sweep P)

/-- Scalar relation in erasure. -/
def Ratio {s : PhasedSite .bare} {x : EnhancedSewing.PhasedTangle s} {U : OpenManifold 2}
    (w : (L.phased.C s).cohomHom x x) (c : ℂ)
    (strip : CircleFamily s.site U) {i : U.X} (g : PathClass i i) : Prop :=
  (L.drop s).mapCohomology w = c • (F.trace strip x.tangle g 0).val

variable {L F}

theorem Ratio.push {s t : PhasedSite .bare} {x : EnhancedSewing.PhasedTangle s}
    {U V : OpenManifold 2}
    {w : (L.phased.C s).cohomHom x x} {c : ℂ} {a : CircleFamily s.site U} {i : U.X}
      {g : PathClass i i}
    (h : Ratio L F w c a g)
    (p : UnaryOp s t) (z : CircleFamily t.site V) (r : C(U.X, V.X))
    (e : ∀ y u, p.embedding.f (a.f (y, u)) = z.f (y, r u)) :
    Ratio L F ((L.phased.one p).mapCohomology w) c z (g.map r) := by
  unfold Ratio at *
  erw [← Morita.QuasiFunctor.compose_h, (L.forget_unary p).map, Morita.QuasiFunctor.compose_h, h]
  have k := congrArg (fun s => (s 0).val) (F.push p.underlying a z r e x.tangle g)
  exact (map_smul (P.one p.underlying).mapCohomology.toLinearMap c _).trans
    (congrArg (c • ·) k)

/-- After contraction, the ray forces a definite scalar. -/
theorem Ratio.forced {s : PhasedSite .bare} {x : EnhancedSewing.PhasedTangle s} {U : OpenManifold 2}
    {w : (L.phased.C s).cohomHom x x} {c : ℂ} {a : CircleFamily s.site U} {i : U.X}
    (h : Ratio L F w c a (.refl i)) :
    w = (c * 2) • (L.phased.C s).one x := by
  apply (L.bare s x x).injective
  unfold Ratio at h
  rw [F.refl_eq_two] at h
  rw [h, mul_smul, map_smul, map_smul, Morita.QuasiFunctor.mapCohomology_one]
  rw [← one_add_one_eq_two (R := Algebra.LaurentSeriesAtInfinity _)]
  rw [two_smul ℂ]
  rfl

section Rotate
open Manifold.Surface

/-- Rotate surface, preserving depth. -/
def quarterTurn : Manifold.Collars.OrientedEmbedding models.torus models.torus where
  f z := (z.2, z.1⁻¹)
  inj _ _ e := Prod.ext (inv_injective (congrArg Prod.snd e)) (congrArg Prod.fst e)
  preservesOrientation := by
    have p :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
            Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation)
          (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
            Manifold.Orientation.circleOrientation).neg Prod.swap := by
      have h :=
        Manifold.Orientation.positive_swap Manifold.Orientation.circleOrientation
          Manifold.Orientation.circleOrientation
      simp only [mul_one, Nat.not_even_one, ↓reduceIte] at h
      exact h
    have b :=
      (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).prod
        Manifold.Orientation.negative_reflect_circ.negL
    rw [Manifold.Orientation.rightFirst_neg_right] at b
    exact p.comp b

theorem quarterTurn_surjective : Surjective quarterTurn.onCylinder.f :=
  fun z => ⟨((z.1.2⁻¹, z.1.1), z.2), Prod.ext (Prod.ext rfl (inv_inv _)) rfl⟩

open AnnularWords.TorusSheets

private theorem turns_frame {a : Film (K := K)} {pos : Bool} (s : SingleSheet a pos) :
    TangleCategory.pullFrame spacetime (B := spacetime) (Prod.map quarterTurn.onCylinder.f id) a.diagram.w =
      a.diagram.w := by
  let f : spacetime.X → spacetime.X := Prod.map quarterTurn.onCylinder.f id
  have g (z) : LocalDiffeoAt spacetime spacetime f z :=
    PhasedFilm.place_here quarterTurn.onCylinder _
  have probe_eq : normalCoords ∘ f = normalCoords := rfl
  obtain ⟨m, s, _⟩ := realizesSheets_singleSheet s
  apply FramesSheets.unique _ s.framesSheets
  refine ⟨fun z => ((g z).supp_iff.trans (s.framesSheets.support_eq _)), ?_⟩
  intro z i h v
  have du : normalTangent (derivAt spacetime spacetime f z v) = normalTangent v := by
    rw [← d_normalCoords (f z), ← d_normalCoords z]
    exact DFunLike.congr_fun
      (((smooth_normalCoords _).d_comp (g z).smoothAt).symm.trans (congrArg (fun k => derivAt spacetime (vec Rect) k z) probe_eq)) v
  exact (du ▸ (s.framesSheets.normal_frame (f z) i h (derivAt spacetime spacetime f z v)))

private abbrev castMovie {x y : EnhancedSewing.PhasedTangle torusSite} (e : x = y)
    (a : PhasedFilm K y y) :
    PhasedFilm K x x := e ▸ a

private theorem castMovie_surface {x y : EnhancedSewing.PhasedTangle torusSite} (e : x = y)
    (a : PhasedFilm K y y) :
    (castMovie e a).toPhasedDiagram = a.toPhasedDiagram := by
  subst y; rfl

private theorem castMovie_ratio {x y : EnhancedSewing.PhasedTangle torusSite} (e : x = y)
    (a : PhasedFilm K y y)
    {c : ℂ} {U : OpenManifold 2} {s : CircleFamily torusSite.site U} {i : U.X} {g : PathClass i i}
    {Q : FilmEvaluation K L.phased} :
    Ratio L F (Q.eval (castMovie e a)) c s g → Ratio L F (Q.eval a) c s g := by
  subst y; exact id

private theorem turns_realizesMovie {a : Film (K := K)} {pos : Bool} (h : SingleSheet a pos)
    (p : UnaryOp torusSite torusSite) (e : p.obj emptyWire = emptyWire) (slot : p.embedding =
        quarterTurn.onCylinder) :
    p.ActsOnFilms a (castMovie e a) := by
  refine ⟨?_, ?_⟩
  · rw [PhasedFilm.IsPart, castMovie_surface, slot]
    have z := compatiblePhase_bare_iff.mp a.compatiblePhase
    refine ⟨⟨?_, turns_frame h⟩, by rw [z]; rfl⟩
    unfold Filling.Sends
    rw [h.1]
    exact .nil
  · rw [slot, quarterTurn_surjective.range_eq, compl_univ]
    exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩

end Rotate

abbrev tube := torusEmbedding models torusSite.site.p

abbrev axis (D : ProductChart) :
    CircleFamily (nil .bare D.cylinder).site D.surface.toOpenManifold :=
  ⟨D.chart.f, D.chart.preservesOrientation.regular, D.chart.inj⟩

def flip : C(AnnularWords.annulusModel.X, torus.surface.X) where
  toFun z := (z.1⁻¹, z.2)
  continuous_toFun := continuous_fst.inv.prodMk continuous_snd

private theorem rotate
    {Q : FilmEvaluation K L.phased} {pos : Bool} {c : ℂ} {i : AnnularWords.annulusModel.X}
      {g : PathClass i i}
    (h : Ratio L F (cell Q pos) c tube g) :
    Ratio L F (cell Q pos) c (VacuumNormalization.axis torus) (g.map flip) := by
  let p : UnaryOp torusSite torusSite :=
    L.phased.emptyBoundaryOps.one .bare _ _ quarterTurn.onCylinder
  have e : p.obj emptyWire = emptyWire := L.phased.emptyBoundaryOps.unary_empty ..
  have slot : p.embedding = quarterTurn.onCylinder :=
    (L.phased.emptyBoundaryOps.unary_supported ..).1
  apply castMovie_ratio e
  rw [Q.eval_unary p _ _ (turns_realizesMovie (singleSheet_bareSheet ..) p e slot)]
  exact h.push p (VacuumNormalization.axis torus) flip (by rw [slot]; intros; rfl)

def meridianDisk : DirectEmbedding torus disk :=
  DirectEmbedding.straight torus Holonomy.disk (SolidTorus.annPolar.comp SolidTorus.diskToSquare)

private theorem fills
    {Q : FilmEvaluation K L.phased} {pos : Bool} {c : ℂ} {i : AnnularWords.annulusModel.X}
      {g : PathClass i i}
    (h : Ratio L F (cell Q pos) c tube g) :
    (L.phased.one (meridianDisk.unaryOperation L.phased .bare)).mapCohomology (cell Q pos) =
      (c * 2) • (L.phased.emptyBoundaryCategory .bare Holonomy.disk.cylinder).one
        ((meridianDisk.unaryOperation L.phased .bare).obj emptyWire) := by
  let p := meridianDisk.unaryOperation L.phased .bare
  let r : C(torus.surface.X, Holonomy.disk.surface.X) := ⟨meridianDisk.base, meridianDisk.cont⟩
  have slot : p.embedding = meridianDisk.toCylinderPlacement := (L.phased.emptyBoundaryOps.unary_supported ..).1
  have k := (rotate h).push p (VacuumNormalization.axis Holonomy.disk) r (fun y u => by
    rw [slot]
    exact into_frame torus Holonomy.disk _ (y, u))
  let : ContractibleSpace Band :=
    (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨_, (0 : Band).prop⟩
  let : SimplyConnectedSpace Holonomy.disk.surface.X :=
    inferInstanceAs (SimplyConnectedSpace (Band × Band))
  rw [show (g.map flip).map r = .refl _ from Subsingleton.elim ..] at k
  exact k.forced

section

variable {Q : FilmEvaluation K L.phased} {D : AnnularModelAt L.phased b models .bare}

/-- Property of cells used in vacuum tests. -/
def Normalized (L : PhaseLift P) (F : SweepTrace.Sweep P) (Q : FilmEvaluation K L.phased) : Prop :=
  ∀ {pos : Bool} {c : ℂ} {i : AnnularWords.annulusModel.X} {g : PathClass i i},
    Ratio L F (cell Q pos) c tube g → c = 1

theorem normalized (A : HolonomyReader D) (chart_decomposable : torus.Decomposable) (sheet : SheetRule Q A) :
    Normalized L F Q := by
  intro pos c i g h
  let x := Configuration.vac D torus
  let y := Configuration.pushforward meridianDisk x
  let ρ := trivialLocalSystem Holonomy.disk.surface.X
  have e := A.map_embedding chart_decomposable disk_decomposable meridianDisk ρ x x (cell Q pos)
  erw [VacuumNormalization.fills h, map_smul, A.map_id disk_decomposable ρ y,
      sheet _ _ pos (singleSheet_bareSheet ..)] at e
  have p : (meridianDisk.pull ρ).transport ⟦meridian⟧ = 1 := rfl
  have t : (if pos then (1 : GL₂).inv else (1 : GL₂).val).trace = 2 := by
    split <;> simp [BasisIndex]
  rw [p, t] at e
  have k : c * 2 = 2 := by
    let i : x.word.cols := fun _ => 0
    have v := congrArg (fun m : RepHom x.word x.word => m i i) e
    simpa using v
  exact mul_left_inj' (two_ne_zero' ℂ) |>.mp (k.trans (one_mul _).symm)

theorem holonomy {D : ∀ h, AnnularModelAt L.phased b models h} (A : SheetEvaluation Q D) :
    Normalized L F Q :=
  normalized _ A.chart_decomposable A.sheets

end

/-- Vacuum identity in raw H. -/
def VacuumAgreement (L : PhaseLift P) (F : SweepTrace.Sweep P) (Q : FilmEvaluation K L.phased) :=
  ∀ (pos : Bool),
    (L.drop torusSite).mapCohomology (cell Q pos) =
      (F.trace tube emptyWire.tangle (if pos then generator.symm else generator) 0).val

lemma VacuumAgreement.twin {Q : FilmEvaluation K L.phased} (r : VacuumAgreement L F Q)
    (p : PhasedFilm K (models.empty .lifted) (models.empty .lifted)) (h : OppositeSheets p) :
    (L.drop torusSite).mapCohomology (Q.eval (forgetPhase p)) =
      (F.torusTrace models torusSite.site.p emptyWire.tangle 0).val := by
  have k (g : PathClass ((1, 0) : AnnularWords.annulusModel.X) (1, 0)) :=
    F.integral tube emptyWire.tangle (fun _ => rfl) g
  have e : F.torusTrace models torusSite.site.p emptyWire.tangle 0 = _ :=
    (k generator).mul_add (k generator.symm)
  rw [h.factor Q true, Morita.QuasiFunctor.mapCohomology_mul, e]
  erw [r false, r true]
  rfl

theorem VacuumAgreement.vac {c : FilmComposition K} {z : Placements K} {a : DiskCategories c z}
    {S : DiskExtension a} {L : PhaseLift S.categories} {Q : GeometricRepresentation S L}
    {F : SweepTrace.Sweep S.categories} {D : ∀ h, AnnularModelAt L.phased b models h}
    (r : VacuumAgreement L F Q.eval_phasedFilm)
    (H : AnnularWords.TorusModel Q.eval_phasedFilm ⟨models, D⟩)
    (v : NoCompactInteriorComponent models.torus.cylinder)
    (T : SweepSystem L.phased b models)
    (rolls : LiftsTorusTrace L F T) :
    T.mode 0 0 = H.pin.val := by
  apply L.inj v (models.empty .lifted) (models.empty .lifted)
  exact ((rolls 0 0).trans (r.twin _ H.oppositeSheets).symm).trans
    ((Q.erase (forgetPhase H.mark.movie)).trans (Q.erase H.mark.movie).symm)

end VacuumNormalization
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open _root_.OAI.Geometry.ExoticSphere.Sweep.Decomposition Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle
  Skein.WeightedTangle Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

open Skein.SpatialAlgebra VacuumNormalization Skein.SweepTrace
local notation "Y" => AnnularWords.models.torus.cylinder
local notation "vacuumTangle" => WeightedTangle.emptyTangle Y

abbrev VacuumHom (S : PhasePair) :=
  ((bareTheory (S.isLocal .bare)).dg (emptyBoundary Y)).cohomHom vacuumTangle vacuumTangle

variable {S : PhasePair}

open _root_.CategoryTheory OAI.CategoryTheory.DG in
lemma drop_vacuum (R : S.Reflection)
    (v : (R.diskAction.C torusSite).cohomHom emptyWire emptyWire) :
    (R.drop torusSite).mapCohomology v = v := by
  have k : S.forgetPhaseBackground (emptyBoundary Y) =
      𝟙 (S.on (emptyBoundary Y)).toCategory :=
    S.forgetPhaseBackground_forget (emptyBoundary Y)
  have m : (S.lower torusSite).map emptyWire emptyWire = _ :=
    DGCat.on_congr k (a := vacuumTangle) (b := vacuumTangle) rfl rfl rfl rfl
  have n : (S.lower torusSite).map emptyWire emptyWire =
      ((S.on (emptyBoundary Y)).homComplex vacuumTangle vacuumTangle).id := m
  erw [PhasePair.Reflection.drop, fieldGraph, Morita.toQuasiFunctor_cohomology]
  change mapH ((S.lower torusSite).map emptyWire emptyWire) v = _
  erw [n, mapH_id]
  rfl

variable [HasMovieOperations] {O : OrdinaryTheory} {K : BallOperations}

def vacuumCoeff (F : SweepTrace.Sweep S.places) (pos : Bool) : VacuumHom S :=
  (F.trace VacuumNormalization.tube emptyWire.tangle (if pos then generator.symm else generator)
      0).val

local instance tor_compact : CompactSpace AnnularWords.models.torus.X :=
  inferInstanceAs (CompactSpace (Circle × Circle))

structure VacuumComparison (B : WeightedTangle.MovieEvaluation K O) (F : SweepTrace.Sweep S.places)
    (R : DenseEmbedding (bareTheory (S.isLocal .bare)) O) where
  vacuumValue : Bool → VacuumHom S
  value_eq (g : FramedInsertion.Graph AnnularWords.models.torus.toOpenManifold) :
    B.evaluate (vacuumMovie K g) = R.mapArrow (vacuumValue (faceSign g))
  grade pos : Morita.Homogeneous 0 (vacuumValue pos)
  ratio (pos : Bool) (c : ℂ) :
    vacuumValue pos = c • vacuumCoeff F pos → c = 1

namespace VacuumComparison

variable {B : WeightedTangle.MovieEvaluation K O} {F : SweepTrace.Sweep S.places}
    {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}
    (C : VacuumComparison B F R)
    {g : FramedInsertion.Graph AnnularWords.models.torus.toOpenManifold} {l r : OpenUnit}

lemma vacuumValue_ne (pos) : C.vacuumValue pos ≠ 0 :=
  fun z => zero_ne_one (C.ratio pos 0 (z.trans (zero_smul _ _).symm))

lemma value_eq_eq (i : MovieInterval g l r) :
    i.reduce.mark B = R.mapArrow (C.vacuumValue (faceSign g)) :=
  (i.mark B).trans (C.value_eq g)

include C

lemma mark_grade (i : MovieInterval g l r) :
    (i.reduce.mark B).grade 0 := by
  rw [C.value_eq_eq i]
  exact R.grade_mapArrow (C.grade _)

lemma mark_ne (i : MovieInterval g l r) :
    (i.reduce.mark B).val ≠ 0 := by
  rw [C.value_eq_eq i]
  exact fun z => C.vacuumValue_ne _ ((R.embedding_bij _ _).injective
    (z.trans (map_zero R.map.toLinearMap).symm))

lemma vacuum_evaluation (i : MovieInterval g l r) {c : ℂ}
    (e : i.reduce.mark B = c • R.mapArrow (vacuumCoeff F (faceSign g))) :
    c = 1 ∧ C.vacuumValue (faceSign g) = vacuumCoeff F (faceSign g) := by
  rw [C.value_eq_eq i, ← BareEmbedding.mapArrow_smul] at e
  have k := R.mapArrow_inj _ _ e
  obtain rfl := C.ratio _ c k
  exact ⟨rfl, k.trans (one_smul ℂ _)⟩

def AgreesOnVacuum := ∀ pos, C.vacuumValue pos = vacuumCoeff F pos

end VacuumComparison

variable {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}
    {B : WeightedTangle.MovieEvaluation K O} {F : SweepTrace.Sweep S.places}
    {Z : S.Reflection} {v : Z.GaugeDecomposition}
    {Q : EnhancedSewing.FilmEvaluation K Z.diskAction} {P : GradedEvaluation Q}

def CompatibleOnVacuum (R : DenseEmbedding (bareTheory (S.isLocal .bare)) O)
    (B : WeightedTangle.MovieEvaluation K O) (P : GradedEvaluation Q) :=
  ∀ a : WireMovie K emptyWire emptyWire, B.evaluate a = R.mapArrow (P.evaluate a)

def vacuumComparison (p : CompatibleOnVacuum R B P) (s : Normalized (Z.reflectionData v) F Q) :
    VacuumComparison B F R where
  vacuumValue := cell Q
  value_eq g := by rw [p,vacuumMovie_evaluate]
  grade := cell_grade Q
  ratio pos c eq :=
    s (pos := pos) (g := if pos then generator.symm else generator) ((drop_vacuum Z _).trans eq)

lemma agreesOnVacuum_vacuumAgreement {p : CompatibleOnVacuum R B P}
    {s : Normalized (Z.reflectionData v) F Q}
    (l : (vacuumComparison p s).AgreesOnVacuum) :
    VacuumAgreement (Z.reflectionData v) F Q :=
  fun pos => (drop_vacuum Z _).trans (l pos)

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

/-! Detect degrees and non-vanishing of bends by the vacuum test. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open _root_.OAI.Geometry.ExoticSphere.Sweep.Decomposition Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle
  Skein.WeightedTangle Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

open FramedRing (ann tor)
open Sweep (Window ColoredLink)
open Skein.SpatialAlgebra Skein.SweepTrace

private lemma degree_unique {X : Cochain} {d e : Degree} {z : Morita.Cohomology X}
    (p : Morita.Homogeneous d z) (q : Morita.Homogeneous e z) (n : z ≠ 0) : d = e := by
  rw [← X.coh.cx.mem_component.mp p, ← X.coh.cx.mem_component.mp q] at n
  exact by_contradiction fun i => n (X.coh.cx.proj_orthogonal _ _ _ i)

lemma grade_crossing {N : Manifold.Collars.CollaredPiece 2} {X : Labels} {C : Interpretation X}
    {W : FunctorialAction C} {G : Prop} (D : Transport W G)
    {Y : Manifold.Collars.OrientedManifold 2} {e f : Window N Y.cylinder} {b : MarkedSurface Y}
    (s : AvoidsMarks b e) (t : AvoidsMarks b f)
    (x : BackgroundPath X G b) {u v : Arrow C (vac N)} {d a : Degree}
    (p : u.grade d) (q : v.grade a) :
    (crossing D s t x u v).grade (a + d) :=
  Arrow.grade_mul (add_zero a ▸ Arrow.grade_mul (W.grade_applyContext (t.vacuumInsertionContext X) q)
      (D.grade_transportId x) :
      (entry W t v * D.transportId x).grade a)
    (W.grade_applyContext (s.vacuumInsertionContext X) p)

attribute [local instance] tor_compact

open PosedTrace (nil stripSite IntegralBend)

variable [HasMovieOperations] {O : OrdinaryTheory} {T : TwistedTheory O} {W : CollisionTransport T}
    {K : BallOperations} {B : Graph.MovieEvaluation K O}
    {b : MarkedSurface tor} {g : FramedInsertion.Graph tor.toOpenManifold}
    {sg : AdmissibleGraph b g}
    {S : PhasePair} {F : SweepTrace.Sweep S.places}
    {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}
    (C : VacuumComparison B.toMovieEvaluation F R)
    {e f : Window ann.cylinder tor.cylinder} {s : AvoidsMarks b e} {t : AvoidsMarks b f}
    {w : Topology.Prism.interval → FrameField tor.cylinder}

namespace ComputesTrace

variable {u v : Arrow T.integral stripSite}
include C

lemma opposed (h : ComputesTrace B W sg s t w u v)
    {d a : Degree} (p : u.grade d) (q : v.grade a) :
    a = -d := by
  obtain ⟨y, _, z⟩ := h.evaluate_clean
  obtain ⟨_, _, i⟩ := snap_movieInterval g
  have cross : (i.reduce.mark B.toMovieEvaluation).grade (a+d) := by
    rw [i.mark B.toMovieEvaluation, ← z]
    exact T.reduction.grade_mapArrow (grade_crossing _ _ _ y p q)
  exact (neg_eq_of_add_eq_zero_left
    (degree_unique cross (C.mark_grade i) (C.mark_ne i))).symm

lemma levels (h : ComputesTrace B W sg s t w u v) :
    ∃ q : ℤ, u.grade (0, q) ∧ v.grade (0, -q) := by
  obtain ⟨⟨_, q⟩, z, p⟩ := h.homDegreeZero
  cases z
  obtain ⟨_, _, k⟩ := h.exitDegreeZero
  refine ⟨q, p, ?_⟩
  rw [h.opposed C p k] at k
  exact k

lemma birth_ne (h : ComputesTrace B W sg s t w u v) :
    u.val ≠ 0 := by
  obtain ⟨a, m, k⟩ := h.exitDegreeZero
  intro z
  rw [h.opposed C (show Morita.Homogeneous (1, 0) u.val from z.symm ▸ Morita.Homogeneous.zero)
      k] at m
  exact (by decide : -(1 : ℤ) ≠ 0) m

lemma death_ne (h : ComputesTrace B W sg s t w u v) :
    v.val ≠ 0 := by
  obtain ⟨a, m, k⟩ := h.homDegreeZero
  intro z
  have n := congrArg Prod.fst
    (h.opposed C k (show Morita.Homogeneous (1, 0) v.val from z.symm ▸ Morita.Homogeneous.zero))
  rw [Prod.fst_neg, m, neg_zero] at n
  exact one_ne_zero (α := ℤ) n

lemma total_grade (h : ComputesTrace B W sg s t w u v) :
    (sg.total B W).grade 0 := by
  obtain ⟨x, _, z⟩ := h.evaluate
  obtain ⟨q, p, k⟩ := h.levels C
  rw [← z, ← neg_add_cancel ((0, q) : Degree)]
  exact grade_crossing _ _ _ x (T.localization.grade_mapArrow p) (T.localization.grade_mapArrow k)

lemma integralBends (h : ComputesTrace B W sg s t w u v) {x : ClosedTerm T.labels True stripSite}
    (birth : u.tgt = x) (death : v.src = x)
    (n : SlopeAndRay.HoldsAfterReduction T (nil T.labels) x ∧ SlopeAndRay.HoldsAfterReduction T x
        (nil T.labels)) :
    IntegralBend (nil T.labels) x u ∧ IntegralBend x (nil T.labels) v := by
  have ur : u.Route (nil T.labels) x := ⟨h.bendEndpoints.start, birth⟩
  have vr : v.Route x (nil T.labels) := ⟨death, h.bendEndpoints.finish⟩
  obtain ⟨q, p, k⟩ := h.levels C
  have m := n.1.q_nonneg ur (h.birth_ne C) p
  have i := n.2.q_nonneg vr (h.death_ne C) k
  obtain rfl : q = 0 := by omega
  exact ⟨n.1.integralBend ur p (h.birth_ne C), n.2.integralBend vr k (h.death_ne C)⟩

end ComputesTrace

include C in
lemma AdmitsTrace.total_grade (h : AdmitsTrace B W sg s t w) :
    (sg.total B W).grade 0 :=
  let ⟨_, _, k⟩ := h
  k.total_grade C

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
