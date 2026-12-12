import OAI.Geometry.ExoticSphere.Diagram.LocalExchange
import OAI.Geometry.Skein.TorusSlopes.SlopeLinks

/-!
Diagonal coordinates and periodic height bumps give a local chart for a crossing of slopes of
determinant one.
-/

namespace OAI.Geometry.Skein.TorusSlopes.CrossingResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Charge.Collar Manifold.TorusGluing Manifold.Gluing Manifold.Cutting
open Manifold.Surface hiding logPolar
open ExoticSphere.Decomposition FramedFamily FramedCurve Set Function Filter _root_.Topology
  ExoticSphere.Diagram
open scoped ContDiff

section Spin

lemma spin_add (x y : ℝ) : spin (x+y) = spin x * spin y := by
  simp [spin, mul_add]

lemma spin_neg (x : ℝ) : spin (-x) = (spin x)⁻¹ := by
  simp [spin]

lemma spin_zero : spin 0 = 1 := by simp [spin]

lemma spin_sub (x y : ℝ) : spin (x-y) = spin x / spin y := by
  rw [sub_eq_add_neg, spin_add, spin_neg, div_eq_mul_inv]

lemma spin_close {x y} (h : |x-y| < 1) (e : spin x = spin y) : x = y := by
  obtain ⟨m, rfl⟩ := spin_eq.mp e
  have : |m| < 1 := by exact_mod_cast (show |(m:ℝ)| < 1 by simpa using h)
  have : m = 0 := by rw [abs_lt] at this; omega
  simp [this]

lemma spin_cover (a : ℝ) (z : Circle) : ∃ t ∈ Icc a (a+1), spin t = z := by
  apply image_mono Ioc_subset_Icc_self
  rw [spin_period.image_Ioc one_pos]
  exact image_subset_range _ _ (spin_bij.surjOn (mem_univ z))

lemma on_circle (a : ℝ) (f : ℝ → ℝ) (sf : ContDiff ℝ ∞ f)
    (e : f =ᶠ[𝓝 a] (fun x => f (x+1))) :
    ∃ g, smoothCircle.atlas.SmoothMap R.atlas g ∧ ∀ t ∈ Icc a (a+1), g (spin t) = f t := by
  let F := fun x => f (x+a)
  have eF : F =ᶠ[𝓝 0] (fun x => F (x+1)) := by
    have ct : Tendsto (fun x => x+a) (𝓝 0) (𝓝 a) := by
      have h : Tendsto (fun x => x+a) (𝓝 0) (𝓝 (0+a)) :=
        (continuous_id'.add continuous_const).tendsto 0
      rwa [zero_add] at h
    filter_upwards [ct.eventually e] with x hx
    dsimp [F]
    rw [hx]
    ring_nf
  obtain ⟨G, hG⟩ := spin_loop F eF
  let g := fun z => G (z / spin a)
  have eq (t) (ht : t ∈ Icc a (a+1)) : f =ᶠ[𝓝 t] g ∘ spin := by
    have ct : Tendsto (fun x => x-a) (𝓝 t) (𝓝 (t-a)) :=
      (continuous_id'.sub continuous_const).tendsto t
    have hm : t-a ∈ seg := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [ct.eventually (hG (t-a) hm)] with x hx
    simpa [F, spin_sub] using hx
  refine ⟨g, ?_, fun t ht => (eq t ht).eq_of_nhds.symm⟩
  apply SmoothAt.global
  intro z
  obtain ⟨t, ht, rfl⟩ := spin_cover a z
  have S : SmoothAt R R (g ∘ spin) t :=
    (smoothAt_of_global (A := R) (B := R) sf.contMDiff t).congr (eq t ht)
  have H : LocalDiffeoAt R smoothCircle spin t := spin_here t
  have E : H.inv (spin t) = t := H.left.eq_of_nhds
  exact ((show SmoothAt R R (g ∘ spin) (H.inv (spin t)) by rw [E]; exact S).comp H.localDiffeoAt_inv.smoothAt).congr
    (H.right.fun_comp g)

end Spin

def bump : ContDiffBump (0 : ℝ) := ⟨1/16, 1/8, by norm_num, by norm_num⟩

lemma bump_zero : CrossingResolution.bump 0 = 1 := CrossingResolution.bump.one_of_mem_closedBall (by
  rw [Metric.mem_closedBall, dist_self]; change (0 : ℝ) ≤ 1/16; norm_num)

lemma bump_out {t} (ht : 1/8 ≤ |t|) : CrossingResolution.bump t = 0 :=
  CrossingResolution.bump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)

def bumpHeight (t : ℝ) := CrossingResolution.bump t / 16

lemma smooth_bumpHeight : ContDiff ℝ ∞ bumpHeight :=
  CrossingResolution.bump.contDiff.div_const _

lemma bumpHeight_bounds (t) : 0 ≤ bumpHeight t ∧ bumpHeight t ≤ 1/16 :=
  ⟨div_nonneg CrossingResolution.bump.nonneg (by norm_num),
      div_le_div_of_nonneg_right CrossingResolution.bump.le_one (by norm_num)⟩

lemma bumpHeight_zero : bumpHeight 0 = 1/16 := by rw [bumpHeight, bump_zero]

lemma bumpHeight_out {t} (ht : 1/8 ≤ |t|) : bumpHeight t = 0 := by
  rw [bumpHeight, bump_out ht, zero_div]

private lemma bump_circ_exists : ∃ f, smoothCircle.atlas.SmoothMap R.atlas f ∧
    ∀ t, |t| ≤ 1/2 → f (spin t) = bumpHeight t := by
  obtain ⟨f, s, h⟩ := on_circle (-(1/2)) bumpHeight smooth_bumpHeight (by
    filter_upwards [Ioo_mem_nhds (show -(3/4 : ℝ) < -(1/2) by norm_num)
      (show -(1/2:ℝ)< -(1/4) by norm_num)] with t ht
    rcases ht with ⟨l, r⟩
    rw [bumpHeight_out (t := t) (by linarith [neg_le_abs t]),
      bumpHeight_out (t := t+1) (by linarith [le_abs_self (t+1)])])
  refine ⟨f, s, fun t ht => h t ?_⟩
  rw [abs_le] at ht
  exact ⟨ht.1, by linarith [ht.2]⟩

def periodicBump : Circle → ℝ := bump_circ_exists.choose

lemma smooth_periodicBump : smoothCircle.atlas.SmoothMap R.atlas periodicBump :=
  bump_circ_exists.choose_spec.1

lemma periodicBump_spin (t) (ht : |t| ≤ 1/2) : periodicBump (spin t) = bumpHeight t :=
  bump_circ_exists.choose_spec.2 t ht

lemma spin_cover_abs (z : Circle) : ∃ t, |t| ≤ 1/2 ∧ spin t = z := by
  obtain ⟨t, ⟨l, r⟩, rfl⟩ := spin_cover (-(1/2)) z
  exact ⟨t, abs_le.mpr ⟨l, by linarith⟩, rfl⟩

lemma periodicBump_bounds (z) : 0 ≤ periodicBump z ∧ periodicBump z ≤ 1/16 := by
  obtain ⟨t, ht, rfl⟩ := spin_cover_abs z
  rw [periodicBump_spin t ht]
  exact bumpHeight_bounds _

lemma periodicBump_one : periodicBump 1 = 1/16 := by
  rw [← spin_zero, periodicBump_spin 0 (by norm_num), bumpHeight_zero]

def smoothedAbs (t : ℝ) := Real.sqrt (t^2 + CrossingResolution.bump t / 256)

private lemma smoothedAbs_aux (t) : 0 < t^2 + CrossingResolution.bump t / 256 := by
  by_cases h : t = 0
  · rw [h, bump_zero]; norm_num
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h)
    (div_nonneg CrossingResolution.bump.nonneg (by norm_num))

lemma smoothedAbs_pos (t) : 0 < smoothedAbs t :=
  Real.sqrt_pos.2 (smoothedAbs_aux _)

lemma smoothedAbs_out {t} (ht : 1/8 ≤ |t|) : smoothedAbs t = |t| := by
  rw [smoothedAbs, bump_out ht, zero_div, add_zero, Real.sqrt_sq_eq_abs]

lemma smooth_smoothedAbs : ContDiff ℝ ∞ smoothedAbs :=
  ((contDiff_id.pow 2).add (CrossingResolution.bump.contDiff.div_const _)).sqrt
    (fun t => (smoothedAbs_aux t).ne')

lemma smoothedAbs_bound {t} (ht : |t| ≤ 1/8) : smoothedAbs t < 3/16 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3/16)).mpr
  rw [abs_le] at ht
  nlinarith [ht.1, ht.2, show CrossingResolution.bump t ≤ 1 from CrossingResolution.bump.le_one]

lemma smoothedAbs_max (t) : smoothedAbs t ≤ max |t| (3/16) := by
  rcases le_total (1/8) |t| with h|h
  · rw [smoothedAbs_out h]
    exact le_max_left ..
  exact (smoothedAbs_bound h).le.trans (le_max_right ..)

private def smoothedFold (t : ℝ) := smoothedAbs t + 1 - smoothedAbs (t - 1) - t

private lemma smoothedFold_left {t} (ht : t ≤ 1/2) : smoothedFold t = smoothedAbs t := by
  rw [smoothedFold, smoothedAbs_out (t := t - 1) (by linarith [neg_le_abs (t-1)]),
    abs_of_neg (by linarith)]
  ring

private lemma smoothedFold_right {t} (ht : 1/2 ≤ t) : smoothedFold t = 1 - smoothedAbs (t - 1) := by
  rw [smoothedFold, smoothedAbs_out (t := t) (by linarith [le_abs_self t]),
    abs_of_pos (by linarith)]
  ring

private lemma contDiff_smoothedFold : ContDiff ℝ ∞ smoothedFold :=
  ((smooth_smoothedAbs.add contDiff_const).sub
    (smooth_smoothedAbs.comp (contDiff_id.sub contDiff_const))).sub contDiff_id

private lemma exists_circle_smoothedFold :
    ∃ g : Circle → ℝ, smoothCircle.atlas.SmoothMap R.atlas g ∧
      ∀ t ∈ Icc (-(1/4) : ℝ) (-(1/4)+1), g (spin t) = smoothedFold (2*t) := by
  apply on_circle (-(1/4)) (fun t => smoothedFold (2*t))
    (contDiff_smoothedFold.comp (contDiff_const.mul contDiff_id))
  filter_upwards [Ioo_mem_nhds (show -(3/8 : ℝ) < -(1/4) by norm_num)
    (show -(1/4:ℝ)< -(1/8) by norm_num)] with t ht
  rcases ht with ⟨l, r⟩
  rw [smoothedFold_left (by linarith : 2*t ≤ 1/2),
    smoothedFold_right (by linarith : 1/2 ≤ 2*(t+1)),
    smoothedAbs_out (t := 2*t) (by linarith [neg_le_abs (2*t)]),
    smoothedAbs_out (t := 2*(t+1)-1) (by linarith [le_abs_self (2*(t+1)-1)]),
    abs_of_neg (by linarith), abs_of_pos (by linarith)]
  ring

def periodicProfile : Circle → ℝ := exists_circle_smoothedFold.choose

lemma smooth_periodicProfile : smoothCircle.atlas.SmoothMap R.atlas periodicProfile :=
  exists_circle_smoothedFold.choose_spec.1

lemma periodicProfile_spin {t : ℝ} (ht : |t| ≤ 1/2) : periodicProfile (spin (t/2)) = smoothedAbs t := by
  rw [abs_le] at ht
  rw [periodicProfile, exists_circle_smoothedFold.choose_spec.2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    show 2*(t/2)=t by ring, smoothedFold_left ht.2]

lemma periodicProfile_spin' {t : ℝ} (ht : |t| ≤ 1/2) :
    periodicProfile (spin ((t+1)/2)) = 1 - smoothedAbs t := by
  rw [abs_le] at ht
  rw [periodicProfile, exists_circle_smoothedFold.choose_spec.2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    show 2*((t+1)/2)=t+1 by ring, smoothedFold_right (by linarith [ht.1]),add_sub_cancel_right]

lemma spin_two (z : Circle) : ∃ t : ℝ, |t| ≤ 1/2 ∧
    (z = spin (t/2) ∨ z = spin ((t+1)/2)) := by
  obtain ⟨u, ⟨l, r⟩, rfl⟩ := spin_cover (-(1/4)) z
  rcases le_total u (1/4) with h|h
  · exact ⟨2*u, abs_le.mpr ⟨by linarith, by linarith⟩,
      Or.inl (congrArg spin (by ring))⟩
  · exact ⟨2*u-1, abs_le.mpr ⟨by linarith, by linarith⟩,
      Or.inr (congrArg spin (by ring))⟩

lemma periodicProfile_bounds (z) : 0 < periodicProfile z ∧ periodicProfile z < 1 := by
  obtain ⟨t, ht, e⟩ := spin_two z
  have l := smoothedAbs_pos t
  have r : smoothedAbs t < 1 := (smoothedAbs_max t).trans_lt (max_lt
    (ht.trans_lt (by norm_num)) (by norm_num))
  rcases e with rfl|rfl
  · rw [periodicProfile_spin ht]; exact ⟨l, r⟩
  · rw [periodicProfile_spin' ht]; exact ⟨by linarith, by linarith⟩

/-! ## Diagonal chart -/

def angleCoordinates (p : Base) : Angles :=
  (spin ((p.1+p.2)/2), spin ((p.1-p.2)/2))

lemma positive_angleCoordinates :
    Manifold.Orientation.PreservesOrientation planeOrientation
      ExoticSphere.AnnularWords.models.torus.orientation angleCoordinates := by
  let f (t : ℝ) := spin (t/2)
  have hf :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.circleOrientation f :=
    (Manifold.Orientation.positive_real (f := fun t => t/2) (by fun_prop) (by intro; norm_num)).comp spin_positive
  let g (z : Angles) :=
    (z.1 ^ (1 : ℤ) * z.2 ^ (1 : ℤ), z.1 ^ (1 : ℤ) * z.2 ^ (-1 : ℤ))
  have hg :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
        Manifold.Orientation.torusOrientation.neg g := by
    have h := Manifold.Orientation.TorusMap.signed 1 1 1 (-1) (by norm_num)
    rw [Manifold.Orientation.withSign_no _ (by norm_num : ¬ (0 : ℤ) < 1*(-1)-1*1)] at h
    exact h
  rw [ExoticSphere.AnnularWords.models.torus_dir', show angleCoordinates = g ∘ Prod.map f f by
    funext p
    simp [angleCoordinates, g, f, add_mul, sub_mul, spin_add, spin_sub, div_eq_mul_inv]]
  exact (hf.leftProd hf).comp hg

lemma cast_safe {t : ℝ} (ht : t ∈ Band) : (ExoticSphere.AnnularWords.toBand t).val = t := by
  rw [ExoticSphere.AnnularWords.toBand, dite_eq_left ht]

lemma safe_zero : ExoticSphere.AnnularWords.toBand 0 = 0 :=
  Subtype.ext (cast_safe ⟨by norm_num, by norm_num⟩)

lemma safe_germ {t : ℝ} (ht : t ∈ Band) :
    Subtype.val ∘ ExoticSphere.AnnularWords.toBand =ᶠ[𝓝 t] id :=
  mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ h => cast_safe h

lemma safe_pos {t : ℝ} (ht : t ∈ Band) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      Manifold.Orientation.bandOrientation ExoticSphere.AnnularWords.toBand t :=
  (Manifold.Orientation.positive_band_val.pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.realOrientation).pointwise t).germ (safe_germ ht).symm)

lemma safe_smoothAt {t : ℝ} (ht : t ∈ Band) :
    SmoothAt R openBand ExoticSphere.AnnularWords.toBand t :=
  LocalDiffeoAt.smoothAt (safe_pos ht).regular

lemma d_safe {t : ℝ} (ht : t ∈ Band) :
    derivAt R openBand ExoticSphere.AnnularWords.toBand t = ContinuousLinearMap.id ℝ ℝ := by
  have e := (localDiffeoAt_band _).smoothAt.d_comp (safe_smoothAt ht)
  rw [d_congr (safe_germ ht), d_id, d_band] at e
  exact e.symm

def localChart : Solid → thickenedTorus.X :=
  Prod.map angleCoordinates ExoticSphere.AnnularWords.toBand

lemma positive_localChart (p : Solid) (hp : p.2 ∈ Band) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation thickenedTorus.orientation
      localChart p := by
  rw [Manifold.Collars.cylinder_orientation]
  exact (positive_angleCoordinates.pointwise _).prod (safe_pos hp)

lemma d_localChart (p : Solid) (hp : p.2 ∈ Band) :
    derivAt ambientSpace thickenedTorus.toOpenManifold localChart p vertical =
      verticalVector 1 := by
  have a := smoothAt_fst (A := floorPlane) (B := R) (z := p)
  have b := smoothAt_snd (A := floorPlane) (B := R) (z := p)
  have hf : SmoothAt floorPlane smoothTorus angleCoordinates p.1 :=
    LocalDiffeoAt.smoothAt (positive_angleCoordinates.pointwise _).regular
  have hg := safe_smoothAt hp
  have e := (hf.comp a).d_pair (hg.comp b)
  rw [hf.d_comp a, hg.d_comp b, d_fst, d_snd, d_safe hp] at e
  change derivAt ambientSpace thickenedTorus.toOpenManifold localChart p = _ at e
  rw [e]
  exact Prod.ext (map_zero (derivAt floorPlane smoothTorus angleCoordinates p.1)) rfl

def Small (r : ℝ) (p : Solid) : Prop :=
  |p.1.1| ≤ r ∧ |p.1.2| ≤ r ∧ |p.2| ≤ r

lemma Small.mono {p r s} (h : Small r p) (e : r ≤ s) : Small s p :=
  ⟨h.1.trans e, h.2.1.trans e, h.2.2.trans e⟩

lemma Small.band {p} (h : Small (1/2) p) : p.2 ∈ Band :=
  abs_lt.mp (h.2.2.trans_lt (by norm_num))

lemma angleCoordinates_add (p : Base) :
    (angleCoordinates p).1 * (angleCoordinates p).2 = spin p.1 := by
  simp only [angleCoordinates, ← spin_add]
  exact congrArg spin (by ring)

lemma angleCoordinates_sub (p : Base) :
    (angleCoordinates p).1 / (angleCoordinates p).2 = spin p.2 := by
  simp only [angleCoordinates, ← spin_sub]
  exact congrArg spin (by ring)

lemma localChart_inj {p q} (hp : Small (1/4) p) (hq : Small (1/2) q)
    (e : localChart p = localChart q) :
    p = q := by
  have close {x y : ℝ} (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/2) : |x - y| < 1 := by
    rw [abs_le] at hx hy
    rw [abs_lt]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have f : angleCoordinates p.1 = angleCoordinates q.1 := congrArg Prod.fst e
  refine Prod.ext (Prod.ext (spin_close (close hp.1 hq.1) ?_)
    (spin_close (close hp.2.1 hq.2.1) ?_)) ?_
  · rw [← angleCoordinates_add, ← angleCoordinates_add, f]
  · rw [← angleCoordinates_sub, ← angleCoordinates_sub, f]
  · have hp' : Small (1/2) p := hp.mono (by norm_num)
    rw [← cast_safe hp'.band, ← cast_safe hq.band]
    exact congrArg Subtype.val (congrArg Prod.snd e)

end

end OAI.Geometry.Skein.TorusSlopes.CrossingResolution
