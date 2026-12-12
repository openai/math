import OAI.Geometry.ExoticSphere.SectorGrading
import OAI.Geometry.Skein.Khovanov.LinkLabels

/-!
Two parallel circles admit a crossingless diagram. Their labels identify with two-by-two matrices,
with the two dots acting by left and right multiplication.
-/

/-!
## The 2-circle Khovanov calculation

Usual 1,X coordinate on the first.
-/

namespace OAI.Geometry.Skein.Khovanov

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

open DiskReading
open Sector.Meridian.Transport
namespace TwoCircles
open Sector.Meridian.Transport.CorePair
variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} {C : Cube G n} (T : NormalizedCube C)
  (Q : n = 0) (w : Bool ≃ Orbit (C.permutation ∅))
  (a b : ℂ) (u : a*a = 1) (v : b*b = 1)

abbrev Index2 := Fin 2

abbrev BasisIndex := Index2 × Index2

def bitEquiv : Bool ≃ Index2 where
  toFun b := if b then 1 else 0
  invFun s := decide (s = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def index : (Bool→ Bool) ≃ BasisIndex :=
  twoVals.trans (Equiv.prodCongr bitEquiv ((Equiv.mk Bool.not Bool.not (fun x => by cases x <;> rfl)
          (fun x => by cases x <;> rfl)).trans bitEquiv))

lemma index_eq (p : BasisIndex) :
    index.symm p true = bitEquiv.symm p.1 ∧ index.symm p false = (!bitEquiv.symm p.2) := ⟨rfl, rfl⟩

def labelEquiv := (Equiv.arrowCongr w.symm (Equiv.refl Bool)).trans index

lemma lookup (p : BasisIndex) (b) : (labelEquiv w).symm p (w b) = index.symm p b := by
  unfold labelEquiv; rw [Equiv.symm_trans_apply]

  simp
-- Only resolution. Σ coherent.
private lemma unique_resolution (x : Resolution n) (p : n = 0) : x=∅ := by
  subst n; exact Subsingleton.elim _ _

include Q in
private lemma all : Function.Bijective (Sigma.mk (β := C.StateLabel) (∅ : Resolution n)) :=
  ⟨sigma_mk_injective, by rintro ⟨p, y⟩; obtain rfl : p=∅ := unique_resolution p Q; exact ⟨y, rfl⟩⟩

def port := Equiv.ofBijective _ (all Q (C := C))

def basisState (p : BasisIndex) : C.State := port Q ((labelEquiv w).symm p)

def stateEquiv : BasisIndex ≃ C.State := (labelEquiv w).symm.trans (port Q)

-- Functions ↔ matrices.

def sign' (p : BasisIndex) : ℂ := (if p.1 = 1 then a else 1)*(if p.2 = 0 then b else 1)

include u v in
lemma sign_eq (p : BasisIndex) : sign' a b p * sign' a b p = 1 := by
  unfold sign'; split_ifs <;> grind

def matrixEquiv : NormalizedCube.Space C ≃ₗ[ℂ] MatTwo where
  toFun s := Matrix.of fun i j => sign' a b (i, j) * s (basisState Q w (i, j))
  invFun z x := sign' a b ((stateEquiv Q w).symm x)* z ((stateEquiv Q w).symm x).1 ((stateEquiv Q w).symm x).2
  left_inv := by
    intro z; funext x; obtain ⟨q, rfl⟩ := (stateEquiv Q w).surjective x; dsimp only; rw [Equiv.symm_apply_apply]; rw [Matrix.of_apply, ← mul_assoc, sign_eq a b u v, one_mul]; rfl
  right_inv z := by
    ext x y; change sign' a b (x, y) * (sign' a b ((stateEquiv Q w).symm (stateEquiv Q w (x, y)))* _) = z x y
    erw [Equiv.symm_apply_apply]; rw [← mul_assoc, sign_eq a b u v, one_mul]
  map_add' x y := Matrix.ext (fun i j => mul_add ..)
  map_smul' r x := Matrix.ext fun i j => mul_left_comm ..

lemma gDegree (t : T.framingShift = 0) (x : BasisIndex) :
    T.gr (basisState Q w x) = (0, quantumWeight x.1 - quantumWeight x.2) := by
  rcases x with ⟨i, j⟩; rw [T.no_shifts Q t]
  let q := (labelEquiv w).symm (i, j); change (0,∑ i, Frobenius.quantumDegree (q i)) = (_, _); refine Prod.ext rfl ?_
  change ∑ i, Frobenius.quantumDegree (q i) = _
  rw [← w.sum_comp (fun x => Frobenius.quantumDegree (q x)), Fintype.sum_bool]; unfold q; rw [lookup, lookup]; fin_cases i <;> fin_cases j <;> rfl

variable (k : G)

lemma dot_entry {p : Bool} (t : w p = orbit (C.permutation ∅) k) (c d) :
    C.dotMatrix k (basisState Q w c) (basisState Q w d) = if index.symm c p = true ∧
      index.symm d p = false ∧ index.symm c (!p) = index.symm d (!p) then 1 else 0 := by
  rw [show C.dotMatrix k (basisState Q w c) (basisState Q w d) = OrbitLabels.dot
      (C.permutation ∅) k 0 ((labelEquiv w).symm c) ((labelEquiv w).symm d) from
    Matrix.ext_iff.mpr (C.dot_step k ∅) ((labelEquiv w).symm c) ((labelEquiv w).symm d)]
  unfold OrbitLabels.dot; rw [OrbitLabels.singleFactor_apply, ← t]
  have h :
      (∀ j, j ≠ w p → (labelEquiv w).symm c j = (labelEquiv w).symm d j) ↔
        (index.symm c (!p) = index.symm d (!p)) := by
    rw [← lookup w c, ← lookup w d]; refine ⟨fun h => h _ (w.injective.ne (Bool.not_ne_self p)), fun e z m => ?_⟩
    obtain ⟨v, rfl⟩ := w.surjective z; exact Bool.eq_not_of_ne (w.injective.ne_iff.mp m) ▸ e
  simp only [lookup, Frobenius.dot_bit]; split_ifs <;> grind

lemma dot_apply {p : Bool} (t : w p = orbit (C.permutation ∅) k) (x : BasisIndex)
    (g : NormalizedCube.Space C) :
    (NormalizedCube.dotOp C k g) (basisState Q w x)=∑ i : Fin 2, ∑ j : Fin 2,
      (if index.symm x p = true ∧ index.symm (i, j) p = false ∧ index.symm x (!p) =
        index.symm (i, j) (!p) then (1 : ℂ) else 0)*g (basisState Q w (i, j)) := by
  unfold NormalizedCube.dotOp; rw [Matrix.toLin'_apply]; change ∑ j, C.dotMatrix k (basisState Q w x) j*g j = _; rw [← (stateEquiv Q w).sum_comp (fun j => _*g j), Fintype.sum_prod_type]
  change ∑ i : Index2, ∑ j : Index2, (C.dotMatrix k (basisState Q w x) (basisState Q w (i, j)))* _ = _; simp_rw [dot_entry Q w k t]; rfl

include u v
lemma dot_left (t : w true = orbit (C.permutation ∅) k) (x : NormalizedCube.Space C) :
    matrixEquiv Q w a b u v (a • NormalizedCube.dotOp C k x) =
      loweringMatrix* matrixEquiv Q w a b u v x := by
  ext i j
  change _* (a * NormalizedCube.dotOp C k x _) = (loweringMatrix * _) i j
  rw [dot_apply Q w k t]; unfold loweringMatrix; rw [Matrix.mul_apply]; change _ = ∑ z : Index2, _*(sign' a b (z, j)*x (basisState Q w _))
  have W : b*b = 1 := v
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, sign', index_eq, show bitEquiv.symm 0 = false from rfl, show bitEquiv.symm 1 = true from rfl]
  all_goals grind

lemma dot_right (t : w false = orbit (C.permutation ∅) k) (x : NormalizedCube.Space C) :
    matrixEquiv Q w a b u v (b • NormalizedCube.dotOp C k x) =
      matrixEquiv Q w a b u v x*loweringMatrix := by
  ext i j
  change _* (b * NormalizedCube.dotOp C k x _) = (_*loweringMatrix) i j
  rw [dot_apply Q w k t]; unfold loweringMatrix; rw [Matrix.mul_apply]; change _=∑ z : Index2, (sign' a b (i, z)* x (basisState Q w _))* _
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, sign', index_eq, show bitEquiv.symm 0 = false from rfl, show bitEquiv.symm 1 = true from rfl]
  all_goals grind

lemma matrixEquiv_basis (i j : Index2) :
    matrixEquiv Q w a b u v (NormalizedCube.basis C (basisState Q w (i, j))) =
      sign' a b (i, j) • Matrix.single i j 1 := by
  ext x y; rw [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  change sign' a b (x, y) * _ = _
  split_ifs with g
  · obtain ⟨rfl, rfl⟩ := g; simp [NormalizedCube.basis]
  change _ * (NormalizedCube.basis C (stateEquiv Q w (i, j))) (stateEquiv Q w (x, y)) = _
  have q := (stateEquiv Q w).injective.ne (show (i, j) ≠ (x, y) from mt Prod.mk.inj g)
  simp [NormalizedCube.basis, Ne.symm q]

def homologyEquiv := (T.homologyEquiv Q).trans (matrixEquiv Q w a b u v)

lemma single_mem_grade (t : T.framingShift = 0) (i j : Index2) :
    (homologyEquiv T Q w a b u v).symm (Matrix.single i j 1) ∈ LinearMap.range
      (DirectSum.lof ℂ Bidegree T.homology (0, quantumWeight i-quantumWeight j)) := by
  let p := basisState Q w (i, j)
  have z := gDegree T Q w t (i, j); change T.gr p = (0, quantumWeight i-quantumWeight j) at z; rw [← z]
  refine ⟨sign' a b (i, j) • T.toClass (T.basisCycle Q p), (homologyEquiv T Q w a b u v).injective
      ?_⟩
  rw [LinearEquiv.apply_symm_apply, _root_.map_smul, _root_.map_smul]; change _ • matrixEquiv Q w a b u v (T.fromHomology Q _) = _
  rw [T.fromHomology_toClass]; change _ • matrixEquiv Q w a b u v (NormalizedCube.basis C (basisState Q w (i, j))) = _
  rw [matrixEquiv_basis, ← mul_smul, sign_eq a b u v, one_smul]

lemma positive (t : w true = orbit (C.permutation ∅) k) (x : T.totalHomology) :
    homologyEquiv T Q w a b u v (a • T.totalDot k x) = loweringMatrix *
      homologyEquiv T Q w a b u v x := by
  unfold homologyEquiv; rw [LinearEquiv.trans_apply, _root_.map_smul, T.homologyEquiv_dot Q]; exact dot_left Q w a b u v k t _

lemma negative (t : w false = orbit (C.permutation ∅) k) (x : T.totalHomology) :
    homologyEquiv T Q w a b u v (b • T.totalDot k x) = homologyEquiv T Q w a b u v
      x *loweringMatrix := by
  unfold homologyEquiv; rw [LinearEquiv.trans_apply, _root_.map_smul, T.homologyEquiv_dot Q]; exact dot_right Q w a b u v k t _

end TwoCircles

end

end OAI.Geometry.Skein.Khovanov

namespace OAI.Geometry.Skein.Khovanov.ParallelLink

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

open RegularProjection DiskReading DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc
  PlanarDiagram PlanarDiagram.ColumnSubdivision PlanarDiagram.ColumnSubdivision.Resolution
  PlanarDiagram.ColumnSubdivision.Resolution.Framing RadialCoordinates
open SeparatingCut
open Sector.Meridian.Transport Sector.Meridian.Transport.AxisChart
open Sector.Meridian hiding PhasedBoundaryLink
open Sector.Meridian.PhasedBoundaryLink Sector.Meridian.Transport.AxisChart.MeridianDots
open ProductCharts (axes)
variable {R : ℝ} (u : OppositeFramings.outRadius < R) (P : AxisChart) (t : P.Planar)

abbrev Link (u : OppositeFramings.outRadius < R) (P : AxisChart) := P.rimLink (corePair u)

def level (b : Bool) (x : Circle) : DiagramSpace := (radialCoordinates (x, locus b))

abbrev radius (b) := Real.exp (ParallelTori.axis 0 b)

lemma level_at (b : Bool) (x : Circle) : level b x = (radius b • (x : ℂ), 0) := by
  change radialTube _ = _; unfold radialTube; simp [radius, locus, parallelPoint, ParallelTori.coord]

@[simp] lemma level_norm (b : Bool) (x : Circle) : ‖XY (level b x)‖ = radius b := by
  rw [level_at]; simp [radius]

lemma continuous_level (b : Bool) : Continuous (level b) := by
  simp_rw [funext (level_at b)]; exact ((continuous_const (y := radius b) (X := Circle)).smul (continuous_subtype_val (p := fun z : ℂ => z ∈ Metric.sphere (0 : ℂ) 1))).prodMk continuous_const

private lemma disjoint_levels (b : Bool) : Disjoint (range (level b)) (range (level (!b))) := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨v, rfl⟩ ⟨x, p⟩; have h := congrArg (fun x => ‖XY x‖) p; simp only [level_norm] at h
  cases b; exacts [(core_radii_order.2.ne h.symm).elim, (core_radii_order.2.ne h).elim]

lemma chart_apply_level {f : SphereChart} (_p : f.source = univ)
    (d : (P.embedding : OpenSolidTorus→ThreeSphere) = (radialCoordinates.trans f)) (x : Circle)
    (b : Bool) :
    f (level b x) = P.corePoint b x :=
  (congrFun d _).symm

def linkChart {f : SphereChart} (p : f.source = univ)
    (d : (P.embedding : OpenSolidTorus→ ThreeSphere) = (radialCoordinates.trans f)) :
    LinkChart (ParallelLink.Link u P) where
  f := f
  source_eq_univ := p
  covers_support z h := by rw [ParallelLink.Link,P.support_corePair] at h; rcases h with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rw [← chart_apply_level _ p d] <;> exact f.mem_target (by simp [p])

lemma level_complete {f : SphereChart} (p : f.source = univ)
    (d : (P.embedding : OpenSolidTorus→ThreeSphere) = (radialCoordinates.trans f)) :
    (linkChart u P p d).drawing.support = range (level true)∪ range (level false) := by
  ext x; rw [LinkChart.drawing_mem]; change f x ∈ (ParallelLink.Link u P).sheet.support ↔ _
  unfold ParallelLink.Link; rw [P.support_corePair]; constructor
  · rintro (⟨t,h⟩|⟨t,h⟩) <;> rw [← chart_apply_level _ p d] at h
    · exact Or.inl ⟨t, f.injOn_source (p.symm ▸ Set.mem_univ _) (p.symm ▸ Set.mem_univ _) h⟩
    exact Or.inr ⟨t, f.injOn_source (p.symm ▸ Set.mem_univ _) (p.symm ▸ Set.mem_univ _) h⟩
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩) <;> rw [chart_apply_level _ p d]; exacts [Or.inl ⟨t,rfl⟩, Or.inr ⟨t,rfl⟩]

def atTwo : ℝ→L[ℝ] Euclidean 2 :=
  axes.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)

private lemma tangent_stereocyl (x : OpenSolidTorus) :
    tangent radialCoordinates x (0, atTwo 1) = verticalVector := by
  let f (z : ℝ) := x.2+atTwo z
  let d (z : ℝ) : OpenSolidTorus := (x.1, f z)
  let a := tangent radialCoordinates x
  have e : d 0=x := by simp [d,f]
  have g : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, SolidTorusModel) d 0 := by
    have v : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 2)) d 0 :=
      mdifferentiableAt_const.prodMk (contDiff_const.add
          atTwo.contDiff|>.contMDiff.mdifferentiableAt (n:=∞) (by simp))
    rw [modelWithCornersSelf_prod]; exact v
  have L : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, SolidTorusModel) d 0 (1 : ℝ) = (0, atTwo 1) := by
    have m : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) f 0 :=
      mdifferentiableAt_iff_differentiableAt.mpr ((contDiff_const.add atTwo.contDiff).differentiable
          (n:=∞) (by simp) 0)
    have t :=
      mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Euclidean 1)) (g := f)
        (f := fun _ => x.1) mdifferentiableAt_const m
    rw [← modelWithCornersSelf_prod] at t; rw [mfderiv_const, mfderiv_eq_fderiv] at t; refine (DFunLike.congr_fun t (1 : ℝ)).trans ?_
    refine Prod.ext rfl ?_
    change fderiv ℝ f 0 1 = _
    rw [(show HasFDerivAt f (0+atTwo) 0 from (hasFDerivAt_const ..).add atTwo.hasFDerivAt).fderiv,
        zero_add]
  have h (z : ℝ) : axes (f z)=axes x.2+(0,z) := by rw [show f z=x.2+_ from rfl,map_add]; exact congrArg (fun v=> axes x.2+v) (axes.apply_symm_apply (0,z))
  let m := radialCoordinates x
  have t : radialCoordinates ∘ d = (fun x : ℝ => m)+ContinuousLinearMap.inr ℝ ℂ ℝ := by
    funext z; change (Real.exp (axes (f z)).1 • _, (axes (f z)).2) = _
    rw [h]; apply Prod.ext; change Real.exp (_+(0 : ℝ)) • _ = m.1+0; simp only [add_zero]; rfl; rfl
  have j :=
    mfderiv_comp 0 (radialCoordinates.mdifferentiableAt (by simp) (show d 0 ∈
          radialCoordinates.source from trivial)) g
  have T : fderiv ℝ (radialCoordinates ∘ d) 0=ContinuousLinearMap.inr ℝ ℂ ℝ := by rw [t]; exact ((hasFDerivAt_const (𝕜:=ℝ) m (0:ℝ)).add (ContinuousLinearMap.inr ℝ ℂ ℝ).hasFDerivAt).fderiv.trans (zero_add _)
  have k : ∀ v : ℝ, (ContinuousLinearMap.inr ℝ ℂ ℝ) v = (tangent radialCoordinates x) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SolidTorusModel) d 0 v) := by rw [mfderiv_eq_fderiv,T,e] at j; exact DFunLike.congr_fun j
  rw [← L]; exact (k 1).symm

lemma frame_level {f : SphereChart} (p : f.source = univ)
    (d : (P.embedding : OpenSolidTorus→ThreeSphere) = (radialCoordinates.trans f))
    (x : Circle) (b : Bool) : (linkChart u P p d).drawing.frame (level b x) verticalVector =
      basisOn b (atTwo 1) := by
  have v := tangent_congr P.embedding (x := (x, locus b)) _ (Eventually.of_forall (congrFun d)); rw [tangent_trans radialCoordinates f (show (x, locus b) ∈ (radialCoordinates.trans f).source from ⟨trivial, p.symm ▸ Set.mem_univ _⟩)] at v
  change (((ParallelLink.Link u P).sheet.pushforward f.symm).frame _) _ = _; rw [FramedSubmanifold.pushforward_frame _ _ (show level b x ∈ f.source from p.symm ▸ Set.mem_univ _)]
  have h := P.corePoint_frame u x b (0, atTwo 1); rw [← chart_apply_level _ p d, v, ContinuousLinearMap.comp_apply, tangent_stereocyl] at h; exact h

lemma subset_of_preconnected {E : Type} [TopologicalSpace E] (X P Q : Set E) (v : X ⊆ P∪Q)
    (e : Disjoint P Q) (p : IsClosed P) (q : IsClosed Q) (x : E) (m : x ∈ X) (n : x ∈ P)
    (r : IsPreconnected X) :
    X ⊆ P :=
  Topology.OrientedCurve.ArcCover.subset_of_preconnected x m n r (fun y m k => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (q.isOpen_compl.mem_nhds (show y ∈ Qᶜ from fun h => disjoint_left.mp e k h))] with z d b
    exact (v d).resolve_right b) (fun y _ h => mem_nhdsWithin_of_mem_nhds (p.isOpen_compl.mem_nhds h))

lemma chart_trivial {f : SphereChart} (p : f.source = univ)
    (d : (P.embedding : OpenSolidTorus→ThreeSphere) = (radialCoordinates.trans f)) :
    (linkChart u P p d).TrivialDiagram := by
  let c := linkChart u P p d; let K := c.drawing.support; have h := level_complete u P p d
  change K = _ at h
  have a : InjOn XY K := by
    rw [h]; rintro _ (⟨x,rfl⟩|⟨x,rfl⟩) _ (⟨y,rfl⟩|⟨y,rfl⟩) m
    all_goals refine Prod.ext m ?_; rw [level_at, level_at]
  have t b v : frameVector c.drawing (level b v) = complexEquiv (basisOn b (atTwo 1)) :=
    congrArg _ (frame_level u P p d v b)
  have L : atTwo 1 ≠ 0 := fun m => one_ne_zero (α := ℝ) (by
    have L : (axes (atTwo 1)).2 = 1 := congrArg Prod.snd (axes.apply_symm_apply (0, 1)); rw [m, map_zero] at L; exact L.symm)
  have live b x : frameVector c.drawing (level b x) ≠ 0 :=
    t b x ▸ complexEquiv.map_ne_zero_iff.mpr ((basisOn b).map_ne_zero_iff.mpr L)
  have compact b : IsClosed (range (level b)) := (isCompact_range (continuous_level b)).isClosed
  refine ⟨a, c.regular_of_injective a (fun x i => ?_), ?_⟩
  · change x∈K at i; rw [h] at i; rcases i with ⟨x,rfl⟩|⟨x,rfl⟩; exacts [live true x,live false x]
  intro S i B x X y Y
  have r b : S⊆range (level b)∪range (level (!b)) := by cases b; rw [union_comm]; exact i.trans h.subset; exact i.trans h.subset
  have a b (p : x ∈ range (level b)) : frameVector c.drawing x = frameVector c.drawing y := by
    have H := subset_of_preconnected _ _ _ (r b) (disjoint_levels b) (compact b) (compact (!b)) x X p B Y; obtain ⟨x, rfl⟩ := p; obtain ⟨y, rfl⟩ := H; rw [t, t]
  have h' : x ∈ range (level true)∪range (level false) := h ▸ i X
  exact h'.elim (a true) (a false)

include t in
theorem trivial_diagram (B : Khovanov.Diagram (ParallelLink.Link u P)) :
    B.chart.TrivialDiagram := by
  obtain ⟨f, i, d⟩ := t; exact B.prefersTrivialDiagram (linkChart u P i d) (chart_trivial u P i d)

lemma continuous_circle (b : Bool) : Continuous (P.corePoint b) :=
  (continuous_iff_continuousAt.mpr (fun x : OpenSolidTorus => P.embedding.continuousAt
        (P.total.symm ▸ Set.mem_univ x))).comp (continuous_id.prodMk continuous_const)

lemma isClosed_circle (b) : IsClosed (Set.range (P.corePoint b)) :=
  (isCompact_range (continuous_circle P b)).isClosed

lemma disjoint_circles (b : Bool) :
    Disjoint (range (P.corePoint b)) (range (P.corePoint (!b))) := by

  apply Set.disjoint_left.mpr; rintro _ ⟨x, rfl⟩ ⟨y, h⟩; have v := P.embedding.injOn_source (x₁ := (y, locus (!b))) (x₂ := (x, locus b)) (P.total.symm ▸ mem_univ _) (P.total.symm ▸ mem_univ _) h
  exact parallelPoint_ne (Bool.not_ne_self _) (Subtype.ext (congrArg Prod.snd v))

end

end OAI.Geometry.Skein.Khovanov.ParallelLink

namespace OAI.Geometry.Skein.Khovanov.ParallelLink

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

open RegularProjection DiskReading DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc
  PlanarDiagram PlanarDiagram.ColumnSubdivision PlanarDiagram.ColumnSubdivision.Resolution
  PlanarDiagram.ColumnSubdivision.Resolution.Framing RadialCoordinates
open SeparatingCut
open Sector.Meridian.Transport Sector.Meridian.Transport.AxisChart
  Sector.Meridian.Transport.CorePair
variable {R : ℝ} (u : OppositeFramings.outRadius < R) (P : AxisChart) (t : P.Planar)
variable (F : DiagramChoice)
set_option quotPrecheck false
local notation "K" => Link u P
local notation "T" => (F K)
local notation "J" => Diagram.normalizedCube T
local notation "E" => Diagram.projection T

private lemma circle_mem_support (v : Bool) (x : Circle) :
    P.corePoint v x ∈ (ParallelLink.Link u P).sheet.support :=
  P.core_subset u v (mem_range_self x)

def side (b : Bool) : (F (ParallelLink.Link u P)).Component :=
  Diagram.componentAt T (P.corePoint b 1) (circle_mem_support u P b 1)

lemma circle_mem_component (p : (F (ParallelLink.Link u P)).Component) (v : Bool) (x : Circle) :
    P.corePoint v x ∈ Diagram.componentSet (F (ParallelLink.Link u P)) p ↔ p = side u P F v := by
  have h : P.corePoint v x ∈ Diagram.componentSet T (side u P F v) :=
    Diagram.preconnected_subset T (P.corePoint v 1) (circle_mem_support u P v 1) (P.core_subset u v)
      (mem_range_self _) (P.core_preconnected v) _ (mem_range_self x)
  exact ⟨fun p => Diagram.same_componentSet T p h, fun p => p ▸ h⟩

lemma side_neq (x : Bool) : side u P F x ≠ side u P F (!x) := by
  intro g; let V := (F K|>.componentSet (side u P F x))
  have h : V ⊆ range (P.corePoint x) ∪ range (P.corePoint (!x)) := by
    apply Set.Subset.trans (Diagram.componentSet_sub T _); unfold ParallelLink.Link; rw [P.support_corePair]; cases x; exact (Set.union_comm ..).subset; exact Subset.rfl
  let i := disjoint_circles P x
  have d : V ⊆ range (P.corePoint x) :=
    subset_of_preconnected V _ _ h i (isClosed_circle ..) (isClosed_circle ..)
    (P.corePoint x 1) ((circle_mem_component ..).2 rfl) (mem_range_self _) (Diagram.componentSet_pre T (side u P F x))
  exact Set.disjoint_left.mp i (d ((circle_mem_component ..).2 g)) (mem_range_self (1 : Circle))

def componentEquiv : Bool ≃ ((F (ParallelLink.Link u P)).Component) :=
  Equiv.ofBijective (side u P F) ⟨fun x y m =>
  of_not_not fun j => side_neq u P F x ((by rw [← Bool.eq_not_of_ne (Ne.symm j)]; exact m) : _), fun x => by
    obtain ⟨y, h⟩ := Diagram.componentSet_nonempty T x; have v := Diagram.componentSet_sub T x h; rw [ParallelLink.Link, P.support_corePair] at v
    rcases v with ⟨y,rfl⟩|⟨y,rfl⟩; exacts [⟨true,((circle_mem_component ..).1 h).symm⟩, ⟨false,((circle_mem_component ..).1 h).symm⟩]⟩

local notation "tt" => Diagram.crossingCount_zero T (trivial_diagram u P t T)
local notation "sp" => (componentEquiv u P F).trans (Resolution.componentEquiv E tt ∅).symm
local notation "bS" => side u P F
include t in
lemma componentEquiv_leg (b : Bool) :
    sp b = orbit ((cube E).permutation ∅) (selectFlag E (F.representative (bS b))) := by
  apply (Resolution.componentEquiv E tt _).injective; rw [componentEquiv_port]
  exact ((Resolution.componentEquiv E tt _).apply_symm_apply _).trans
    (F.orbit_representative (bS b)).symm

variable (G : F.BallOperations) (s : F.ComponentSigns)

local notation "f" => F.sign s

def slots : MatrixModel R u (F.labels G) (F.gl₂Dot G s) P := {
  coordinates := TwoCircles.homologyEquiv J tt sp _ _ (F.sign_flip s (bS true))
    (F.sign_flip s (bS false))
  homogeneous_units := by
    intro i j; exact TwoCircles.single_mem_grade J tt sp (f (bS true)) (f (bS false)) (F.sign_flip s (bS true)) (F.sign_flip s (bS false)) (Diagram.framingShift_zero T (trivial_diagram u P t T)) i j
  left_dot := by
    intro x; rw [DiagramChoice.totalDot_eq_signed F G s ((circle_mem_component u P F _ true 1).mpr rfl)]
    exact TwoCircles.positive J tt sp _ _ (F.sign_flip s (bS true)) (F.sign_flip s (bS false)) _
      (componentEquiv_leg u P t F true) x
  right_dot := by
    intro x; rw [DiagramChoice.totalDot_eq_signed F G s ((circle_mem_component u P F _ false 1).mpr rfl)]
    exact TwoCircles.negative J tt sp _ _ (F.sign_flip s (bS true)) (F.sign_flip s (bS false)) _ (componentEquiv_leg u P t F false) x }

end

end OAI.Geometry.Skein.Khovanov.ParallelLink

/-! ## Comparison for ordinary labels in physical disk diagrams -/

namespace OAI.Geometry.Skein.Khovanov

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix BigOperators DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
noncomputable section

open DiskReading DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection
  PlanarDiagram PlanarDiagram.ColumnSubdivision PlanarDiagram.ColumnSubdivision.Resolution
  PlanarDiagram.ColumnSubdivision.Resolution.Framing DiagramChoice
open EulerShift
variable (F : DiagramChoice) (G : DiagramChoice.BallOperations F)

namespace VacuumNormalization

lemma zeroShift : ballShift BallOperations.emptyDiagram = 0 := by
  unfold ballShift; have t : ballSurface BallOperations.emptyDiagram=∅ := by simp [BallOperations.emptyDiagram,ballSurface,Diagram.empty,PuncturedSurface.exteriorSurface,Diagram.closedSheet,FramedSubmanifold.empty]

  rw [t, (Topology.AlexanderSpanier.hasEuler_empty (X := (∅ : Set AmbientSpace))).2, neg_zero]

lemma ordinaryGrade_empty : ordinaryGrade BallOperations.emptyDiagram 0 = 0 := by
  simp [ordinaryGrade, zeroShift, outputDegree]

def Normalized :=
  G.enclose BallOperations.emptyDiagram 0 (Diagram.vacuumVal (labels F G)) ≍ EmptyLink.unitClass
    (F FramedLink.empty)

def goodVacuum (t : Normalized F G) : (F.labels G).VacuumAxioms where
  shift_zero := zeroShift
  unitLabel := EmptyLink.unitClass _
  unit_eval := t
  exists_smul_unitLabel := EmptyLink.span _
  subsingleton_of_ne_zero := fun j p => EmptyLink.homology_subsingleton _ j p

end VacuumNormalization

end

end OAI.Geometry.Skein.Khovanov
