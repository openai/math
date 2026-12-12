import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import OAI.Geometry.ExoticSphere.Holonomy.MotionAndErasure
import OAI.Geometry.Skein.BallIsotopy.Germ

/-!
Isotopies align finitely many positive disk germs and move disjoint disk embeddings through smooth
families.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
  Skein.FramedFamily
set_option backward.isDefEq.respectTransparency false

namespace DiskIsotopy

abbrev complexPlane : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := smoothPlane
  orientation := Manifold.Orientation.complexOrientation
  hausdorff := inferInstanceAs (T2Space ℂ)
  secondCountable := inferInstanceAs (SecondCountableTopology ℂ)

abbrev lineToBand : ℝ ≃ Band where
  toFun x := ⟨Real.tanh x, Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  invFun x := Real.artanh x.val
  left_inv := Real.artanh_tanh
  right_inv x := Subtype.ext (Real.tanh_artanh x.property)

lemma pos_lineToBand :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.bandOrientation lineToBand := by
  apply Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
  change Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
    Manifold.Orientation.realOrientation Real.tanh
  rw [show Real.tanh = _ from funext Real.tanh_eq_sinh_div_cosh]
  apply Manifold.Orientation.positive_real (Real.contDiff_sinh.div Real.contDiff_cosh
      (fun x => (Real.cosh_pos x).ne'))
  intro x
  rw [((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').deriv]
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
  exact one_div_pos.mpr <| pow_pos (Real.cosh_pos x) _

abbrev diskChart : Disk.X ≃ ℂ :=
  (Equiv.prodCongr lineToBand.symm lineToBand.symm).trans <|
    (Equiv.prodComm ..).trans Complex.equivRealProdCLM.symm.toEquiv

lemma pos_chart :
    Manifold.Orientation.PreservesOrientation Disk.orientation
      Manifold.Orientation.complexOrientation diskChart := by
  have p := pos_lineToBand.inverse lineToBand.left_inv lineToBand.surjective
  exact ((p.prod p).comp (Manifold.Orientation.positive_swap_tail_head ..)).comp
    Manifold.Orientation.positive_complex

def toPlane : Manifold.Collars.OrientedEmbedding Disk complexPlane :=
  ⟨diskChart, pos_chart, diskChart.injective⟩

def ofPlane : Manifold.Collars.OrientedEmbedding complexPlane Disk :=
  ⟨diskChart.symm, pos_chart.inverse diskChart.left_inv diskChart.surjective,
    diskChart.symm.injective⟩

lemma toPlane_zero : toPlane.f (0, 0) = 0 := by
  change Complex.equivRealProdCLM.symm (Real.artanh 0, Real.artanh 0) = _
  rw [Real.artanh_zero]
  exact map_zero _

open Skein Skein.BallIsotopy Manifold.IsotopyExtension

open Manifold.TangentOrientation

lemma local_move {f : ℂ → ℂ}
    (p : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation f 0)
    {U : Set ℂ} (i : f 0 ∈ interior U) :
    IsotopicNear U {(0 : ℂ)} (affineMap (f 0) LinearMap.id) f := by
  obtain ⟨C, h, e⟩ := p.regular
  have g : f =ᶠ[𝓝 (0 : ℂ)] C :=
    by filter_upwards [C.open_source.mem_nhds h] with x hx using e hx
  have q := p.germ g
  have det := (Orientation.map_eq_iff_det_pos Complex.basisOneI.orientation
    (AtlasOrientation.derivativeEquiv q.regular).toLinearEquiv (by simp)).mp q.preserves
  rw [g.eq_of_nhds] at i ⊢
  obtain ⟨K, hk, hs, M, a⟩ := isotopicNear_translation (C := C) h i det
  refine ⟨K, hk, hs, M, ?_⟩
  rintro _ rfl
  exact (a 0 rfl).trans g.symm

lemma move_avoiding {f g : ℂ → ℂ}
    (p : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation f 0)
    (q : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation g 0)
    {s : Set ℂ} (hs : s.Finite) (a : f 0 ∉ s) (b : g 0 ∉ s) :
    IsotopicNear sᶜ {(0 : ℂ)} f g := by
  have op := hs.isClosed.isOpen_compl
  have conn := hs.countable.isPathConnected_compl_of_one_lt_rank (by simp)
  exact ((local_move p (interior_maximal Subset.rfl op a)).symm.trans
    (translations_isotopicNear op conn.isConnected.isPreconnected a b)).trans (local_move q (interior_maximal Subset.rfl op b))

structure Isotopy (S : Manifold.Collars.OrientedManifold 2) where
  step : ℝ → Manifold.Collars.OrientedEmbedding S S
  start : step 0 = .refl _
  smooth : ∀ z, SmoothAt (R.prod S.toOpenManifold) S.toOpenManifold (fun p => (step p.1).f p.2) z

def Isotopy.refl (S : Manifold.Collars.OrientedManifold 2) : DiskIsotopy.Isotopy S where
  step _ := .refl _
  start := rfl
  smooth _ := smoothAt_snd

def Isotopy.comp {S : Manifold.Collars.OrientedManifold 2} (a b : DiskIsotopy.Isotopy S) :
    DiskIsotopy.Isotopy S where
  step t := (a.step t).comp (b.step t)
  start := by rw [a.start,b.start]; rfl
  smooth z := (b.smooth _).comp (smoothAt_fst.pair (a.smooth z))

def Isotopy.ofSlide {s : Set ℂ} (M : Manifold.SupportedIsotopy.Family ℂ s) :
    DiskIsotopy.Isotopy complexPlane where
  step t := {
    f := M.step t
    inj := (M.step t).injective
    preservesOrientation := Manifold.Orientation.PreservesOrientation.along (P := R) (u := Manifold.Orientation.complexOrientation) (v := Manifold.Orientation.complexOrientation)
       (fun t => (M.step t : ℂ → ℂ)) (isPreconnected_univ (α := ℝ))
      (fun t _ x => M.smooth.contMDiffAt)
      (fun t _ => (M.step t).isLocalDiffeomorph)
      (mem_univ 0) (mem_univ t) (by rw [M.starts]; exact Manifold.Orientation.PreservesOrientation.identity _)
  }
  start := Manifold.Collars.OrientedEmbedding.ext_fun <| by change (M.step 0 : ℂ → ℂ) = _; rw [M.starts]; rfl
  smooth := smoothAt_of_global M.smooth

def Isotopy.onDisk (a : DiskIsotopy.Isotopy complexPlane) : DiskIsotopy.Isotopy Disk where
  step t := (toPlane.comp (a.step t)).comp ofPlane
  start := by rw [a.start]; exact Manifold.Collars.OrientedEmbedding.ext_fun (funext diskChart.left_inv)
  smooth z := (LocalDiffeoAt.smoothAt (ofPlane.preservesOrientation.regular _)).comp
    ((a.smooth _).comp (smoothAt_fst.pair ((LocalDiffeoAt.smoothAt (toPlane.preservesOrientation.regular _)).comp smoothAt_snd)))

variable {ι : Type}

lemma match_germs_on_plane (f g : ι → Manifold.Collars.OrientedEmbedding complexPlane complexPlane)
    (a : Injective (fun i => (f i).f 0))
    (b : Injective (fun i => (g i).f 0)) (s : Finset ι) :
    ∃ r : DiskIsotopy.Isotopy complexPlane, ∀ i ∈ s,
      (r.step 1).f ∘ (f i).f =ᶠ[𝓝 (0 : ℂ)] (g i).f := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Isotopy.refl _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r, er⟩ := ih
    let B : Set ℂ := (fun j => (g j).f 0) '' (s : Set ι)
    have m : (r.step 1).f ((f i).f 0) ∉ B := by
      rintro ⟨j, hj, e⟩
      exact hi ((a ((r.step 1).inj ((er j hj).eq_of_nhds.trans e))) ▸ (show j ∈ s from hj))
    have n : (g i).f 0 ∉ B := by
      rintro ⟨j, hj, e⟩
      exact hi ((b e) ▸ (show j ∈ s from hj))
    obtain ⟨K, cp, bk, M, move⟩ := move_avoiding
      (((f i).comp (r.step 1)).preservesOrientation.pointwise 0)
      ((g i).preservesOrientation.pointwise 0) (s.finite_toSet.image _) m n
    refine ⟨r.comp (.ofSlide M), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact move _ rfl
    · have miss : (g j).f 0 ∈ Kᶜ := fun h => bk h ⟨j, hj, rfl⟩
      filter_upwards [er j hj,
        (g j).embedding.continuous.continuousAt
          (cp.isClosed.isOpen_compl.mem_nhds miss)] with x e h
      exact (congrArg (M.step 1) e).trans (M.off 1 h)

def onPlane (f : Manifold.Collars.OrientedEmbedding Disk Disk) :
    Manifold.Collars.OrientedEmbedding complexPlane complexPlane :=
  ofPlane.comp (f.comp toPlane)

lemma center_inj (f : ι → Manifold.Collars.OrientedEmbedding Disk Disk)
    (a : Pairwise fun i j => Disjoint (range (f i).f) (range (f j).f)) :
    Injective (fun i => (onPlane (f i)).f 0) := by
  intro i j h
  by_contra n
  have e : (f i).f (ofPlane.f 0) = (f j).f (ofPlane.f 0) := toPlane.inj h
  exact Set.disjoint_right.mp (a n) (mem_range_self _) ⟨_, e⟩

lemma match_germs_on_disk [Finite ι] (f g : ι → Manifold.Collars.OrientedEmbedding Disk Disk)
    (a : Pairwise fun i j => Disjoint (range (f i).f) (range (f j).f))
    (b : Pairwise fun i j => Disjoint (range (g i).f) (range (g j).f)) :
    ∃ r : DiskIsotopy.Isotopy Disk, ∀ i,
      (r.step 1).f ∘ (f i).f =ᶠ[𝓝 (0, 0)] (g i).f := by
  let := Fintype.ofFinite ι
  obtain ⟨r, er⟩ := match_germs_on_plane (onPlane ∘ f) (onPlane ∘ g)
    (center_inj f a) (center_inj g b) Finset.univ
  refine ⟨r.onDisk, fun i => ?_⟩
  have t : Tendsto toPlane.f (𝓝 (0, 0)) (𝓝 0) := by
    rw [← toPlane_zero]
    exact toPlane.embedding.continuous.continuousAt
  filter_upwards [t.eventually (er i (Finset.mem_univ _))] with x e
  have inv (x) : ofPlane.f (toPlane.f x) = x := diskChart.left_inv x
  change (r.step 1).f (toPlane.f ((f i).f (ofPlane.f (toPlane.f x)))) =
    toPlane.f ((g i).f (ofPlane.f (toPlane.f x))) at e
  rw [inv] at e
  exact (congrArg ofPlane.f e).trans (inv _)

end DiskIsotopy

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
  Skein.FramedFamily
open unitInterval
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

namespace DiskEmbeddings

section compress

abbrev Radius := Set.Ioc (0 : ℝ) 1

def scaleBand (a : I) (x : Band) : Band := ⟨a.val * x.val, by
  obtain ⟨h, k⟩ := a.property
  obtain ⟨n, m⟩ := x.property
  rcases h.eq_or_lt with e|e
  · rw [← e]
    norm_num
  · constructor <;> nlinarith⟩

def scale (a : I) : Disk.X → Disk.X :=
  Prod.map (scaleBand a) (scaleBand a)

lemma scale_one (x : Disk.X) : scale 1 x = x :=
  Prod.ext (Subtype.ext (one_mul _)) (Subtype.ext (one_mul _))

lemma scale_zero (x : Disk.X) : scale 0 x = (0, 0) :=
  Prod.ext (Subtype.ext (zero_mul _)) (Subtype.ext (zero_mul _))

abbrev rad (a : Radius) : I := ⟨a.val, a.prop.1.le, a.prop.2⟩

lemma pos_scaleBand (a : Radius) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation (scaleBand (rad a)) :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp
    (Manifold.Orientation.positive_real (f := fun x => a.val * x) (contDiff_const.mul contDiff_id)
      (fun x => by rw [((hasDerivAt_id' x).const_mul a.val).deriv]; simpa using a.prop.1)))

lemma inj_scaleBand (a : Radius) : Injective (scaleBand (rad a)) :=
  fun _ _ h => Subtype.ext (mul_left_cancel₀ a.prop.1.ne' (congrArg Subtype.val h))

def scaling (a : Radius) : Manifold.Collars.OrientedEmbedding Disk Disk :=
  ⟨scale (rad a), (pos_scaleBand a).prod (pos_scaleBand a), (inj_scaleBand a).prodMap
      (inj_scaleBand a)⟩

variable {n : ℕ} {P : OpenManifold n} {a : P.X → I} {x : P.X}

lemma smooth_scaleBand {b : P.X → Band} (h : SmoothAt P R (fun z => (a z).val) x)
    (k : SmoothAt P openBand b x) :
    SmoothAt P openBand (fun z => scaleBand (a z) (b z)) x := by
  let w (z) := scaleBand (a z) (b z)
  have v : SmoothAt P R (Subtype.val ∘ w) x :=
    h.mul ((LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)).comp k)
  let r : LocalDiffeoAt openBand R Subtype.val (w x) :=
    Manifold.Orientation.positive_band_val.regular _
  exact (r.localDiffeoAt_inv.smoothAt.comp v).congr <|
    (v.continuous.eventually r.right).mono fun _ e => Subtype.val_injective e

lemma smooth_scale {b : P.X → Disk.X} (h : SmoothAt P R (fun z => (a z).val) x)
    (k : SmoothAt P Disk.toOpenManifold b x) :
    SmoothAt P Disk.toOpenManifold (fun z => scale (a z) (b z)) x :=
  (smooth_scaleBand h k.fst).pair (smooth_scaleBand h k.snd)

lemma dist_scaleBand_le (a : I) (y : Band) : dist (scaleBand a y) 0 ≤ a.val := by
  change dist (a.val * y.val) 0 ≤ _
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg a.prop.1]
  exact mul_le_of_le_one_right a.prop.1 (abs_lt.mpr y.prop).le

lemma dist_scale_le (a : I) (y : Disk.X) :
    @dist (Band × Band) _ (scale a y) (0, 0) ≤ a.val :=
  max_le (dist_scaleBand_le a y.1) (dist_scaleBand_le a y.2)

lemma exists_scaling_of_eventually {p : Disk.X → Prop} (h : ∀ᶠ y in 𝓝 (0, 0), p y) :
    ∃ a : Radius, ∀ y, p ((scaling a).f y) := by
  obtain ⟨d, hd, b⟩ := Metric.mem_nhds_iff.mp
    (show {y | p y} ∈ 𝓝 ((0,0) : Band × Band) from h)
  let a : Radius := ⟨min (d/2) 1, by positivity, min_le_right ..⟩
  have ha : a.val < d := (min_le_left ..).trans_lt (by linarith)
  exact ⟨a, fun y => b ((dist_scale_le (rad a) y).trans_lt ha)⟩

def shrinkRadius (a : Radius) (t : I) : Radius :=
  ⟨(1 - t.val) + t.val * a.val, by
    obtain ⟨x, y⟩ := a.prop
    obtain ⟨l, m⟩ := t.prop
    constructor
    · nlinarith
    · nlinarith⟩

lemma shrinkRadius_one (a : Radius) : shrinkRadius a 1 = a :=
  Subtype.ext (by simp [shrinkRadius])

lemma scaling_shrinkRadius_zero (a : Radius) (y) : (scaling (shrinkRadius a 0)).f y = y := by
  have : rad (shrinkRadius a 0) = 1 := Subtype.ext (by simp [shrinkRadius])
  change scale _ _ = _
  rw [this, scale_one]

end compress

section route

abbrev Embedding := DirectEmbedding disk disk

def plane (p : Embedding) : Manifold.Collars.OrientedEmbedding Disk Disk :=
  ⟨p.base, by have h := p.orientation; rw [p.direct] at h; exact h, p.inj⟩

def angle (p : Embedding) : ℝ :=
  (Circle.exp_surjective (p.phaseFactor (0, 0))⁻¹).choose

def contractPhase (p : Embedding) (t : I) (y : Disk.X) : Circle :=
  p.phaseFactor (scale (unitInterval.symm t) y) * Circle.exp (t.val * angle p)

lemma contractPhase_zero (p : Embedding) (y) : contractPhase p 0 y = p.phaseFactor y := by
  simp [contractPhase, scale_one]

lemma contractPhase_one (p : Embedding) (y) : contractPhase p 1 y = 1 := by
  have : Circle.exp (angle p) = _ := (Circle.exp_surjective (p.phaseFactor (0, 0))⁻¹).choose_spec
  simp [contractPhase, scale_zero, this]

variable {n : ℕ} {P : OpenManifold n} {x : P.X} {t : P.X → I}

lemma smooth_prod {f g : P.X → Circle}
    (h : SmoothAt P smoothCircle f x) (k : SmoothAt P smoothCircle g x) :
    SmoothAt P smoothCircle (fun z => f z * g z) x :=
  (circle_mul_smooth _).comp (h.pair k)

lemma smooth_contractPhase (p : Embedding) {y : P.X → Disk.X}
    (h : SmoothAt P R (fun z => (t z).val) x) (k : SmoothAt P Disk.toOpenManifold y x) :
    SmoothAt P smoothCircle (fun z => contractPhase p (t z) (y z)) x :=
by
  unfold contractPhase
  apply smooth_prod
  · exact (p.smooth_phaseFactor _).comp
      (smooth_scale (a := fun z => unitInterval.symm (t z)) ((smoothAt_const (B := R) (1 : ℝ)).sub h) k)
  · exact (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_circ.regular _)).comp
      (h.mul (smoothAt_const (B := R) (angle p)))

def shrinkAndMove (r : DiskIsotopy.Isotopy Disk) (a : Radius) (p : Embedding) (t : I) : Embedding :=
  let b := ((scaling (shrinkRadius a t)).comp (plane p)).comp (r.step t.val)
  ⟨ofBasePhase false b.f b.preservesOrientation b.inj (contractPhase p t)
    (fun _ => smooth_contractPhase p (t := fun _ => t) (smoothAt_const _) smoothAt_id), rfl⟩

lemma shrinkAndMove_base (r : DiskIsotopy.Isotopy Disk) (a : Radius) (p : Embedding) (t : I) (y) :
    (shrinkAndMove r a p t).base y =
      (r.step t.val).f (p.base ((scaling (shrinkRadius a t)).f y)) := rfl

lemma embedding_ext {p q : Embedding} (h : p.place.f = q.place.f) : p = q := by
  have e := FiberEmbedding.ext (p.direct.trans q.direct.symm) h
  cases p; cases q; cases e; rfl

lemma shrinkAndMove_zero (r : DiskIsotopy.Isotopy Disk) (a : Radius) (p : Embedding) :
    shrinkAndMove r a p 0 = p := by
  apply embedding_ext
  funext z
  apply Prod.ext
  · change contractPhase p 0 z.2 * _ = _
    rw [p.phase, p.direct, contractPhase_zero]
    rfl
  · change (shrinkAndMove _ _ _ _).base z.2 = _
    rw [shrinkAndMove_base, scaling_shrinkRadius_zero, show (0 : I).val = 0 from rfl, r.start]
    exact (p.base_eq z.1 z.2).symm

abbrev diskBundle := (total Disk).toOpenManifold

lemma smooth_shrinkAndMove
    (r : DiskIsotopy.Isotopy Disk) (a : Radius) (p : Embedding)
    (h : SmoothAt P R (fun z => (t z).val) x)
    {y : P.X → diskBundle.X} (k : SmoothAt P diskBundle y x) :
    SmoothAt P diskBundle (fun z => (shrinkAndMove r a p (t z)).place.f (y z)) x := by
  have ra : SmoothAt P R (fun z => (rad (shrinkRadius a (t z))).val) x :=
    ((smoothAt_const (B := R) (1 : ℝ)).sub h).add (h.mul (smoothAt_const (B := R) a.val))
  have zm := smooth_scale (a := fun z => rad (shrinkRadius a (t z))) ra k.snd
  have flight := (LocalDiffeoAt.smoothAt ((plane p).preservesOrientation.regular _)).comp zm
  have land := (r.smooth _).comp (h.pair flight)
  exact (smooth_prod (smooth_contractPhase p h k.snd) k.fst).pair land

lemma shrinkAndMove_one (r : DiskIsotopy.Isotopy Disk) (a : Radius) (p : Embedding) (y) :
    (shrinkAndMove r a p 1).place.f y =
      (y.1, (r.step 1).f (p.base ((scaling a).f y.2))) := by
  change (contractPhase p 1 y.2 * y.1, (shrinkAndMove _ _ _ _).base y.2) = _
  rw [contractPhase_one, one_mul, shrinkAndMove_base, shrinkRadius_one]
  rfl

lemma disjoint_images
    (r : DiskIsotopy.Isotopy Disk) (a : Radius) (p q : Embedding) (t : I)
    (d : Disjoint (range p.base) (range q.base)) :
    Disjoint (range (shrinkAndMove r a p t).base) (range (shrinkAndMove r a q t).base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  rw [shrinkAndMove_base, shrinkAndMove_base] at e
  exact Set.disjoint_left.mp d (mem_range_self _) ⟨_, (r.step _).inj e⟩

end route

def transition (s : ℝ) : I :=
  ⟨Real.smoothTransition (3*s), Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma transition_zero : transition 0 = 0 :=
  Subtype.ext (Real.smoothTransition.zero_of_nonpos (show (3 : ℝ)*0 ≤ 0 by norm_num))

lemma transition_one (s : ℝ) (h : 1/3 ≤ s) : transition s = 1 :=
  Subtype.ext (Real.smoothTransition.one_of_one_le (show 1 ≤ 3*s by linarith))

lemma transition_smooth (s : ℝ) : SmoothAt R R (fun t => (transition t).val) s :=
  smoothAt_of_global (A := R) (B := R) (f := fun t => (transition t).val)
    (show ContDiff ℝ ∞ (fun t => (transition t).val) from
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff s

def interpolate (r : DiskIsotopy.Isotopy Disk) (a : Radius) (p q : Embedding) (s : ℝ) : Embedding :=
  if s < 1/2 then shrinkAndMove r a p (transition s)
  else shrinkAndMove (.refl _) a q (transition (1-s))

lemma interpolate_smooth (r : DiskIsotopy.Isotopy Disk) (a : Radius) (p q : Embedding)
    (h : ∀ y, (r.step 1).f (p.base ((scaling a).f y)) = q.base ((scaling a).f y))
    (x) :
    SmoothAt (R.prod diskBundle) diskBundle (fun z => (interpolate r a p q z.1).place.f z.2) x := by
  let fst (z : (R.prod diskBundle).X) : ℝ := z.1
  have ct : Tendsto fst (𝓝 x) (𝓝 (fst x)) :=
    continuous_fst.continuousAt
  by_cases l : fst x < 1/2
  · refine (smooth_shrinkAndMove r a p (t := fun z => transition (fst z))
      ((transition_smooth x.1).comp smoothAt_fst) smoothAt_snd).congr ?_
    filter_upwards [ct (gt_mem_nhds l)] with z hz
    rw [interpolate, ite_eq_left (show fst z < 1/2 from hz)]
  refine (smooth_shrinkAndMove (.refl _) a q (t := fun z => transition (1-fst z))
    ((transition_smooth _).comp ((smoothAt_const (B := R) (1 : ℝ)).sub smoothAt_fst)) smoothAt_snd).congr ?_
  filter_upwards [ct (lt_mem_nhds (by linarith : (1 : ℝ)/3 < x.1))] with z hz
  change 1/3 < fst z at hz
  unfold interpolate
  change _ = (if fst z < 1/2 then shrinkAndMove r a p (transition (fst z)) else _).place.f _
  split
  · rw [transition_one _ (by linarith), transition_one _ hz.le, shrinkAndMove_one,
        shrinkAndMove_one, h]
    rfl
  · rfl

variable {ι : Type}

theorem smoothFamilyOn [Finite ι] (p q : ι → Embedding)
    (hp : Pairwise fun i j => Disjoint (range (p i).base) (range (p j).base))
    (hq : Pairwise fun i j => Disjoint (range (q i).base) (range (q j).base)) :
    ∃ f : ι → I → Embedding, (∀ i, f i 0 = p i) ∧ (∀ i, f i 1 = q i) ∧
      (∀ t, Pairwise fun i j => Disjoint (range (f i t).base) (range (f j t).base)) ∧
      ∀ i, SmoothFamilyOn R (f i) := by
  obtain ⟨r, e⟩ := DiskIsotopy.match_germs_on_disk (plane ∘ p) (plane ∘ q) hp hq
  have h : ∀ᶠ y in 𝓝 ((0, 0) : Disk.X), ∀ i,
      (r.step 1).f ((p i).base y) = (q i).base y :=
    eventually_all.mpr e
  obtain ⟨a, h⟩ := exists_scaling_of_eventually h
  refine ⟨fun i t => interpolate r a (p i) (q i) t.val, fun i => ?_, fun i => ?_,
    fun t i j n => ?_, fun i => ?_⟩
  · change interpolate _ _ _ _ 0 = _
    rw [interpolate, ite_eq_left (by norm_num : (0 : ℝ) < 1/2), transition_zero, shrinkAndMove_zero]
  · change interpolate _ _ _ _ 1 = _
    rw [interpolate, ite_eq_right (by norm_num : ¬ (1 : ℝ) < 1/2), sub_self, transition_zero,
        shrinkAndMove_zero]
  · dsimp only [interpolate]
    split
    · exact disjoint_images _ _ _ _ _ (hp n)
    · exact disjoint_images _ _ _ _ _ (hq n)
  · exact SmoothFamily.smoothFamilyOn (fun x _ => (interpolate_smooth r a _ _
          (fun y => h y i) x).smoothGermWithin)

end DiskEmbeddings

theorem directEmbedding_smoothFamilyOn (p q : DirectEmbedding disk disk) :
    ∃ f : I → DirectEmbedding disk disk, f 0 = p ∧ f 1 = q ∧ SmoothFamilyOn R f := by
  obtain ⟨f, g, h, _, k⟩ := DiskEmbeddings.smoothFamilyOn (fun _ : Unit => p) (fun _ => q)
    (fun _ _ n => (n rfl).elim) (fun _ _ n => (n rfl).elim)
  exact ⟨f (), g (), h (), k ()⟩

theorem splitDirectEmbedding_smoothFamilyOn (p q : SplitDirectEmbedding disk disk disk) :
    ∃ f : I → SplitDirectEmbedding disk disk disk, f 0 = p ∧ f 1 = q ∧
      SmoothFamilyOn R (fun t => (f t).l) ∧ SmoothFamilyOn R (fun t => (f t).r) := by
  let pair (e : SplitDirectEmbedding disk disk disk) (i : Bool) := if i then e.r else e.l
  have hp (e) : Pairwise fun i j =>
      Disjoint (range (pair e i).base) (range (pair e j).base) := by
    rintro (_|_) (_|_) n
    · exact (n rfl).elim
    · exact e.disjointImages
    · exact e.disjointImages.symm
    · exact (n rfl).elim
  obtain ⟨f, g, h, d, k⟩ := DiskEmbeddings.smoothFamilyOn (pair p) (pair q) (hp p) (hp q)
  have ex {x y : SplitDirectEmbedding disk disk disk} (a : x.l = y.l) (b : x.r = y.r) : x = y := by
    cases x; cases y; cases a; cases b; rfl
  exact ⟨fun t => ⟨f false t, f true t, d t (by decide)⟩, ex (g false) (g true),
    ex (h false) (h true), k false, k true⟩

end Holonomy

end

end OAI.Geometry.ExoticSphere
