import OAI.Geometry.ExoticSphere.Annulus.DiskGenerators
import OAI.Geometry.ExoticSphere.Sweep.IntegralLift
import OAI.Geometry.Skein.FramedCurve.NormalFrames
import OAI.Geometry.Skein.WeightedTangle.DiskComparison

/-!
Rotate planar conormal frames to a common position and apply the Künneth formula to obtain
concentration in the required degrees.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PlanarIsotopy

open Skein.FramedCurve
local notation "I" => Topology.Prism.interval

variable {M : Manifold.Collars.CollaredPiece 2}

def rescalePlane (r t : ℝ) : PlaneEnd :=
  planeEnd (pair (1-t, -t*r)) (pair (t*r, 1-t))

lemma rescalePlane_bij {r : ℝ} (hr : r ≠ 0) (t) : Bijective (rescalePlane r t) := by
  apply bij_planeEnd
  have h := wedge_det (rescalePlane r t) firstUnit secondAxis
  rw [rescalePlane, planeEnd_firstAxis, planeEnd_secondAxis, show wedge firstUnit secondAxis =
      1 from wedge_one, mul_one] at h
  unfold rescalePlane
  rw [← h]
  change (1-t)*(1-t) - (-t*r)*(t*r) ≠ 0
  by_cases ht : t = 0
  · subst t; norm_num
  apply ne_of_gt
  nlinarith [sq_nonneg (1-t), sq_pos_of_ne_zero (mul_ne_zero ht hr)]

lemma smoothAt_rescalePlane (r t) : SmoothAt R planeEndSpace (rescalePlane r) t := by
  apply smoothAt_planeEnd <;> apply smoothAt_pack
  all_goals apply smoothAt_of_global
  all_goals apply ContDiff.contMDiff; fun_prop

lemma rescalePlane_zero (r) : rescalePlane r 0 = 1 := by
  unfold rescalePlane
  apply planeEnd_ext
  · rw [planeEnd_firstAxis, neg_zero, zero_mul, sub_zero]; rfl
  · rw [planeEnd_secondAxis, zero_mul, sub_zero]; rfl

lemma rescalePlane_one (r) : rescalePlane r 1 (pair (0, r)) = pair (r*r, 0) := by
  simp only [rescalePlane, planeEnd_apply, pair_fst, pair_snd, zero_smul, zero_add, one_mul,
      sub_self]
  rw [← map_smul]
  exact congrArg pair (Prod.ext rfl (mul_zero r))

section
variable {r : ℝ} (hr : r ≠ 0)
include hr

abbrev bend (r : ℝ) {n : ℕ} {A : OpenManifold n} (w : Frame A) (t : ℝ) : Frame A :=
  adjust w (fun _ => rescalePlane r t)

private lemma bend_supp {n : ℕ} {A : OpenManifold n} (w : Frame A) (t : ℝ) :
    TangleCategory.support (bend r w t) = TangleCategory.support w :=
  supp_adjust (fun _ _ => rescalePlane_bij hr _)

omit hr in
private lemma bend_zero {n : ℕ} {A : OpenManifold n} (w : Frame A) :
    bend r w 0 = w := by unfold bend; simp only [rescalePlane_zero,adjust_one]

variable {σ : WeightedTangle.Boundary M}

private lemma boundary (σ : WeightedTangle.Boundary M) :
    ∃ c : ℝ → WeightedTangle.Boundary M, (fun t => BoundaryFrame (c t)) =
      bend r (BoundaryFrame σ) := by
  have := M.orientedBoundary.hausdorff
  have (t : ℝ) : ∃ a : WeightedTangle.Boundary M, BoundaryFrame a = bend r (BoundaryFrame σ) t := by
    have nice x : RegularFrameAt M.bd (bend r (BoundaryFrame σ) t) x :=
      adjust_frameRegularity (fun _ _ => rescalePlane_bij hr _) (regularFrameAt_spot _ _)
        (fun _ => ⟨_, smoothAt_const (rescalePlane r t), .rfl⟩)
    obtain ⟨p, e⟩ := mk_spot nice (by rw [bend_supp hr]; exact spot_compact _)
    exact ⟨unphasedBackground M p, e⟩
  choose c hc using this
  exact ⟨c, funext hc⟩

private lemma proper (x : DecoratedTangle σ) :
    ProperFamily R M univ (bend r (BoundaryFrame σ)) (bend r (frame x)) := by
  have f : ProperFamily R M univ (fun _ => BoundaryFrame σ) (fun _ => frame x) :=
    constant_tangle x.tangle
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact adjust_family (P := R) (w := fun _ => BoundaryFrame σ) (L := rescalePlane r ∘
        Prod.fst) f.bd (fun _ _ => rescalePlane_bij hr _)
      (fun _ _ => ⟨_, (smoothAt_rescalePlane r _).comp smoothAt_fst, .rfl⟩)
  · exact fun _ hz =>
      adjust_frameRegularityAt (P := R) (w := fun _ => frame x) (L := rescalePlane r ∘ Prod.fst) (fun _ _ => rescalePlane_bij hr _) hz (f.inner _ hz)
        (fun _ => ⟨_, (smoothAt_rescalePlane r _).comp smoothAt_fst, .rfl⟩)
  · obtain ⟨k, h, e⟩ := f.compact
    refine ⟨k, h, fun t ht => ?_⟩
    rw [bend_supp hr]
    exact e t ht
  · obtain ⟨δ, h⟩ := f.collar
    exact ⟨δ, fun t ht x hx => congrArg ((rescalePlane r t).comp ·) (h _ ht x hx)⟩

private lemma into (x : DecoratedTangle σ) {c : ℝ → WeightedTangle.Boundary M}
    (e : (fun t => BoundaryFrame (c t)) = bend r (BoundaryFrame σ)) :
    ∃ u : ∀ t, DecoratedTangle (c t), (fun t => frame (u t)) = bend r (frame x) ∧
      DecoratedTangleFamilyOn R univ u := by
  have f := proper hr x
  rw [← e] at f
  refine ⟨fun t => unphasedDecoratedTangle (c t) (ofRegularFrameAt (w := bend r (frame x) t)
    (fun y => (f.inner (t, y) trivial).slice trivial)
    (by obtain ⟨_, h⟩ := f.collar; exact ⟨_, h t trivial⟩)
    (by obtain ⟨_,h,a⟩ := f.compact; exact ⟨_,h,a t trivial⟩)),
    rfl, DecoratedTangleFamilyOn.of_unphased f⟩

end

section
variable {σ : WeightedTangle.Boundary Manifold.Collars.planeCylinder}

def IsPositivelyFramed {σ : WeightedTangle.Boundary Manifold.Collars.planeCylinder}
    (x : DecoratedTangle σ) :
    Prop :=
  ∀ z ∈ TangleCategory.support (frame x), (pair.symm z.1.val).2 = 0 ∧
    0 < frame x z (pair (0, 1), 0) 0 ∧ frame x z (pair (0, 1), 0) 1 = 0

private lemma flagged {x : DecoratedTangle σ} {r : ℝ} (h : PlanarFrame r x) {z}
    (hz : z ∈ TangleCategory.support (frame x)) :
    (pair.symm z.1.val).2 = 0 ∧ frame x z (pair (0, 1), 0) = pair (0, r) := by
  obtain ⟨u, e, g⟩ := h
  have i : interiorCoords z ∈ TangleCategory.support u :=
    (interiorCoords_localDiffeoAt z).supp_iff.mp (show z ∈ TangleCategory.support (core u) from e.symm ▸ hz)
  obtain ⟨l, b⟩ := g _ (interiorCoords_mem z) i
  have j : MapsTangent Manifold.Collars.planeDisk.toOpenManifold z.1 (pair (0, 1))
      Sheet Subtype.val (pair (0, 1)) :=
    ⟨(plate_localDiffeoAt _).smoothAt, DFunLike.congr_fun (d_chart_self (A := Manifold.Collars.planeDisk.toOpenManifold) _) _⟩
  have n := mapsTangent_id Box z (pair (0, 1), 0)
  have nb : MapsTangent Box z (pair (0, 1), 0) PortSpace interiorCoords (pair (0, 1), 0) :=
    (n.fst.comp j).pair (n.snd.comp (band_mapsTangent _))
  refine ⟨l, ?_⟩
  rw [← e]
  change u (interiorCoords z) (derivAt Box PortSpace interiorCoords z _) = _
  exact nb.deriv_eq.symm ▸ b

private lemma planarIsotopy {σ' : WeightedTangle.Boundary Manifold.Collars.planeCylinder}
    {x : DecoratedTangle σ} {y : DecoratedTangle σ'} {r : ℝ}
    (hr : r ≠ 0) (h : PlanarFrame r x) (g : frame y = bend r (frame x) 1) :
    PlanarIsotopy.IsPositivelyFramed y := by
  unfold PlanarIsotopy.IsPositivelyFramed
  rw [g, bend_supp hr]
  intro z hz
  obtain ⟨l, b⟩ := flagged h hz
  refine ⟨l, ?_⟩
  change 0 < rescalePlane r 1 (frame x z _) 0 ∧ rescalePlane r 1 (frame x z _) 1 = 0
  rw [b, rescalePlane_one]
  exact ⟨mul_self_pos.mpr hr, rfl⟩

private lemma smoothFamily {c : ℝ → WeightedTangle.Boundary Manifold.Collars.planeCylinder}
    {x : ∀ t, DecoratedTangle (c t)}
    (h : DecoratedTangleFamilyOn R univ x) :
    DecoratedTanglePlot (fun t : I => x t.val) :=
  have g : SmoothChangeOn (vec (I).E) R (I).s univ id :=
    ⟨fun _ _ => trivial, fun _ _ => ⟨_, smoothAt_id, .rfl⟩⟩
  (h.reparam g).family.plot

lemma turn {x y : DecoratedTangle σ} {r : ℝ} (hr : r ≠ 0)
    (hx : PlanarFrame r x) (hy : PlanarFrame r y) :
    ∃ (c : I → WeightedTangle.Boundary Manifold.Collars.planeCylinder) (u v : ∀ t,
        DecoratedTangle (c t)), DecoratedTanglePlot u ∧ DecoratedTanglePlot v ∧
      c 0 = σ ∧ frame (u 0) = frame x ∧ frame (v 0) = frame y ∧
      PlanarIsotopy.IsPositivelyFramed (u 1) ∧ PlanarIsotopy.IsPositivelyFramed (v 1) := by
  obtain ⟨c, e⟩ := boundary hr σ
  obtain ⟨u, g, j⟩ := into hr x e
  obtain ⟨v, h, k⟩ := into hr y e
  exact ⟨_, _, _, smoothFamily j, smoothFamily k,
    Background.unphased_ext (spot_ext ((congrFun e 0).trans (bend_zero _))),
    (congrFun g 0).trans (bend_zero _), (congrFun h 0).trans (bend_zero _),
    planarIsotopy hr hx (congrFun g 1), planarIsotopy hr hy (congrFun h 1)⟩

end

open Skein.Cylinder Skein.SignedDisk

lemma up_eq : SignedDisk.vertical = pair (0, 1) := by
  ext i; fin_cases i <;> simp [SignedDisk.vertical, pair_fst, pair_snd]

private lemma keyed {e : Cylinder.Boundary .bare Manifold.Collars.planeDisk}
    (x : ExtendedDecoration e)
    (h : PlanarIsotopy.IsPositivelyFramed x.act)
    (p : PhasedTangle.Boundary .bare Manifold.Collars.planeDisk.toOpenManifold)
    (d : Band) (k : ∀ z, x.field (z, d.val) =
      gaugePull (infiniteCylinder Manifold.Collars.planeDisk) Prod.fst 1 p.field (z, d.val)) :
    Nonempty (Ordered p.points) := by
  have at_frame (z : Manifold.Collars.planeDisk.X) :
      frame x.act (z, d) = (p.points.w z).comp (ContinuousLinearMap.fst ..) := by
    have g :
        x.field.frame (bandIncl (z, d)) = pullFrame (infiniteCylinder Manifold.Collars.planeDisk)
          Prod.fst p.points.w (bandIncl (z, d)) :=
      congrArg Fiber.frame (k z)
    calc
      _ = pullFrame Box bandIncl (pullFrame (infiniteCylinder Manifold.Collars.planeDisk) Prod.fst p.points.w) (z, d) := by
        change (x.field.frame (bandIncl (z, d))).comp _ = _
        rw [g]; rfl
      _ = pullFrame Box Prod.fst p.points.w (z, d) :=
        ((bandIncl_here (z, d)).smoothAt.pullFrame_comp smoothAt_fst p.points.w)
      _ = _ := by
        change pullFrame (Manifold.Collars.planeDisk.toOpenManifold.prod openBand) Prod.fst
          p.points.w (z, d) = _
        erw [pullFrame_eq, d_fst]
  have bb (z : Manifold.Collars.DiskPoint) (hz : z ∈ p.points.sites) :
      z.val 1 = 0 ∧ 0 < p.points.atSite z hz SignedDisk.vertical 0 ∧
        p.points.atSite z hz SignedDisk.vertical 1 = 0 := by
    have a : z ∈ TangleCategory.support p.points.w := by rw [spot_support]; exact hz
    have t : (z, d) ∈ TangleCategory.support (frame x.act) := by
      intro g
      rw [at_frame] at g
      exact a (DFunLike.ext _ _ fun v => DFunLike.congr_fun g (v, 0))
    have m := h (z, d) t
    rw [at_frame] at m
    erw [FramedPoints.w, dite_eq_left hz] at m
    rw [up_eq]
    exact m
  let s : Finset Manifold.Collars.DiskPoint := p.points.sites
  have inj {z z' : Manifold.Collars.DiskPoint} (hz : z ∈ s) (hz' : z' ∈ s)
      (m : yc z = yc z') : z = z' := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact m
    · exact (bb z hz).1.trans (bb z' hz').1.symm
  let f := s.image yc
  choose w m q using (fun i => Finset.mem_image.mp (f.orderEmbOfFin_mem rfl i))
  refine ⟨⟨_, w, ?_, ?_, fun x hx => (bb x hx).2⟩⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i, ei⟩ : yc x ∈ range (f.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem _ (show x ∈ s from hx)
      exact ⟨i, inj (m i) hx ((q i).trans ei)⟩
    · rintro ⟨i, rfl⟩
      exact m i
  · intro i j lt
    rw [comp_apply, comp_apply, q i, q j]
    exact (f.orderEmbOfFin rfl).strictMono lt

lemma IsPositivelyFramed.exists_boundaryKeys {σ : WeightedTangle.Boundary Manifold.Collars.planeCylinder}
    {x : DecoratedTangle σ} (h : PlanarIsotopy.IsPositivelyFramed x) :
    ∃ p q : OrderedConfig, σ = (Boundary.bare p.config q.config).signature := by
  obtain ⟨e, rfl⟩ := Boundary.signature_surjective (Y := Manifold.Collars.planeDisk) σ
  obtain ⟨t, rfl⟩ := (ExtendedDecoration.equiv e).surjective x
  obtain ⟨b, pos, small, k⟩ := t.constantEnds
  obtain ⟨s⟩ := keyed t h e.src ⟨-b, by constructor <;> linarith⟩
    (fun _ => k.west _ le_rfl)
  obtain ⟨r⟩ := keyed t h e.tgt ⟨b, by constructor <;> linarith⟩
    (fun _ => k.east _ le_rfl)
  exact ⟨⟨e.s, s⟩, ⟨e.t, r⟩, congrArg Boundary.signature (Boundary.bare_ext rfl rfl)⟩

end PlanarIsotopy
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
open Decomposition Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle
  Skein.WeightedTangle Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

open OAI.CategoryTheory.DG Skein.SpatialAlgebra
open _root_.CategoryTheory MonoidalCategory

namespace PlanarConcentrationLemmas

/-- Chain pure on first axis. -/
def Concentrated (A : Cochain) :=
  ∀ (d : Degree), d.1 ≠ 0 → ∀ x : Morita.Cohomology A, Morita.Homogeneous d x → x = 0

variable {A B : Cochain}

lemma concentrated_iff (i : Morita.CohomologyMap A B) (f : Bijective i) :
    Concentrated A ↔ Concentrated B := by
  constructor
  · intro h d hd y g
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [h d hd x (i.reflects_degree f.1 g), map_zero]
  · intro h d hd x g
    exact f.injective ((h d hd _ (i.graded g)).trans (map_zero i).symm)

lemma Concentrated.both (a : Concentrated A) (b : Concentrated B) : Concentrated (tensor A B) := by
  intro d hd z g
  refine Morita.Kunneth.fixedDegree_induction (· = 0) rfl ?_ ?_ z g
  · intro x y _ _ ex ey
    rw [ex, ey, add_zero]
  · intro u v x y gx gy e
    by_cases h : u.1 = 0
    · rw [b v (by intro k; exact hd (by rw [e, Prod.fst_add, h, k, add_zero])) y gy,
        map_zero]
    · rw [a u h x gx, map_zero]
      rfl

abbrev HomConcentrated (X : MarkedDG) (x y : X.Obj) :=
  Concentrated (X.dg.homComplex x y)

lemma homConcentrated_iff {X Y : MarkedDG} (f : X ⟶ Y) (ff : MarkedDG.QuasiFullyFaithful f) (x y) :
    HomConcentrated X x y ↔ HomConcentrated Y (MarkedDG.objectLabels.map f x)
      (MarkedDG.objectLabels.map f y) :=
  concentrated_iff f.map (ff x y)

lemma homConcentrated_iso {X Y : MarkedDG} (f : X ⟶ Y) [IsIso f] (x y) :
    HomConcentrated X x y ↔ HomConcentrated Y (MarkedDG.objectLabels.map f x)
      (MarkedDG.objectLabels.map f y) :=
  homConcentrated_iff _ (MarkedDG.qff_of_iso f) x y

section
variable {I : Type} [Finite I] {X : I → MarkedDG}
    (b : IndexedTensor X) (x y : ∀ i, (X i).Obj)

lemma homConcentrated_satchel (h : ∀ i, HomConcentrated (X i) (x i) (y i))
    (s : Set I) (hs : s.Nonempty) :
    HomConcentrated (b.diagram.obj s)
      ((b.input (F := MarkedDG.objectLabels) x).get s)
      ((b.input (F := MarkedDG.objectLabels) y).get s) := by
  induction s using (wellFounded_lt (α := Set I)).induction with
  | h s ih =>
    obtain ⟨i, hi⟩ := hs
    have a :
        HomConcentrated (b.diagram.obj {i})
          ((b.input (F := MarkedDG.objectLabels) x).get {i})
          ((b.input (F := MarkedDG.objectLabels) y).get {i}) := by
      rw [b.get_singleton, b.get_singleton _ i, b.input_var, b.input_var]
      exact (homConcentrated_iso ..).mp (h i)
    by_cases n : (s \ {i}).Nonempty
    · let p := DisjointUnion.singleton hi
      have := b.strong p
      apply (homConcentrated_iso (b.diagram.decompose p) _ _).mpr
      rw [LaxLabels.Input.decompose, LaxLabels.Input.decompose]
      exact Concentrated.both a (ih _ (sdiff_singleton_ssubset.mpr hi) n)
    · rw [show s = {i} from subset_antisymm
        (fun z hz => by_contra fun g => n ⟨z, hz, g⟩)
        (singleton_subset_iff.mpr hi)]
      exact a

lemma concentrated_of_fullyFaithful_tensor [Nonempty I] {Y : MarkedDG} (q : Multimap X Y)
    (f : MarkedDG.QuasiFullyFaithful q.hom)
    (h : ∀ i, HomConcentrated (X i) (x i) (y i)) :
    HomConcentrated Y (q.obj x) (q.obj y) :=
  (homConcentrated_iff q.hom f (Multimap.tensorObject X x) (Multimap.tensorObject X y)).mp
    (homConcentrated_satchel (IndexedTensor.choose X) x y h univ univ_nonempty)

end

variable {F : GlobalDiagram .bare} (w : IsLocal F)

def PlanarConcentration (F : GlobalDiagram .bare) : Prop :=
  ∀ {σ : WeightedTangle.Boundary Manifold.Collars.planeCylinder} (x y : DecoratedTangle σ),
    PlanarIsotopy.IsPositivelyFramed x → PlanarIsotopy.IsPositivelyFramed y →
    Concentrated ((actual F σ).homComplex x y)

include w in
lemma of_planarFrame (h : PlanarConcentrationLemmas.PlanarConcentration F)
    {σ : WeightedTangle.Boundary Manifold.Collars.planeCylinder} {x y : DecoratedTangle σ} {r : ℝ}
    (hr : r ≠ 0) (hx : PlanarFrame r x) (hy : PlanarFrame r y) :
    Concentrated ((actual F σ).homComplex x y) := by
  obtain ⟨c, u, v, m, n, rfl, ex, ey, hx', hy'⟩ := PlanarIsotopy.turn hr hx hy
  rw [← DecoratedTangle.unphased_ext (tangle_ext ex), ← DecoratedTangle.unphased_ext
      (tangle_ext ey)]
  let P := Topology.Prism.interval
  let d := stageColor (P := P) m.background
  let i : ObjectFamily d := ⟨u, m⟩
  let j : ObjectFamily d := ⟨v, n⟩
  exact (concentrated_iff _ (stepMap_bij w i j 0)).mp
    ((concentrated_iff _ (stepMap_bij w i j 1)).mpr (h _ _ hx' hy'))

include w in
lemma of_planarPair (h : PlanarConcentrationLemmas.PlanarConcentration F)
    (s : CoverGeneratedLocal F)
    {M : Manifold.Collars.CollaredPiece 2} {σ : WeightedTangle.Boundary M} {x y : DecoratedTangle σ}
      (a : PlanarPair x y) :
    Concentrated ((actual F σ).homComplex x y) := by
  obtain ⟨I, _, _, g, b, f, k, x, y, rfl, rfl, p⟩ := a
  have cover (z) : ∃ i, z ∈ range (f.placements i).f := by
    obtain ⟨i, q, e⟩ := g.core.cover z
    exact ⟨i, q, by rw [k.bulk]; exact e⟩
  change HomConcentrated (actual F σ).indexed (f.insert x) (f.insert y)
  rw [← w.extendedAction_obj, ← w.extendedAction_obj]
  exact concentrated_of_fullyFaithful_tensor _ _ _ (s.extendedAction_ff w _ cover) (fun i => by
    obtain ⟨r, hr, hx, hy⟩ := p i
    exact of_planarFrame w h hr hx hy)

lemma clear (h : PlanarConcentrationLemmas.PlanarConcentration F) (s : CoverGeneratedLocal F)
    {O : OrdinaryTheory} (T : DenseEmbedding (bareTheory w) O) : Graph.PlanarConcentration O :=
  fun {_ σ x y} g d hd =>
    (concentrated_iff _ (T.ff σ ⟨x⟩ x y)).mp (of_planarPair w h s g) d hd.ne

open Annulus.ParallelCores.PlanarLines Skein.SignedDisk

private lemma label (Q : DiskCalibration w)
    (p q : OrderedConfig) (x : BoundaryTangle p.config q.config)
      (h : PlanarIsotopy.IsPositivelyFramed x) :
    ∃ b, (Q.webModel p q).models x b := by
  have versor : PageCuts.zaxis = (FramedInsertion.pair (0, 1), 0) :=
    Prod.ext (Manifold.SupportedIsotopy.axes.toEquiv.symm_apply_eq.mpr rfl) rfl
  have a : PlanarProjection x.tangle.w :=
    ⟨zero_clear (fun z m => (h z m).1), fun z m => by rw [versor]; exact (h z m).2⟩
  let u : DiskTangle p q := toBasedTangle x
  obtain ⟨b, sett, -⟩ := (Q.pool.planar _ ((planarProjection_iff u).mp a).1).1
  exact ⟨b, Q.label x a b sett⟩

lemma planarConcentration (Q : DiskCalibration w) :
    PlanarConcentrationLemmas.PlanarConcentration F := by
  intro σ x y hx hy
  obtain ⟨p, q, rfl⟩ := hx.exists_boundaryKeys
  obtain ⟨_, ⟨u⟩⟩ := label w Q p q x hx
  obtain ⟨_, ⟨v⟩⟩ := label w Q p q y hy
  exact fun _ n _ g => by_contra fun e =>
    n (((Q.webModel p q).gradedWebIso u v).discreteChain g e)

end PlanarConcentrationLemmas

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
