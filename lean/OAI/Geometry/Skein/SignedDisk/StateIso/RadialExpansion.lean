import OAI.Geometry.ExoticSphere.CollarCut
import OAI.Geometry.Skein.CylinderMovie.TangleEnds
import OAI.Geometry.Skein.SignedDisk.ConeMovie
import OAI.Geometry.Skein.SignedDisk.StateIso.Transport
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Rescaling

/-!
A radial diffeomorphism expands the movie cylinder into Euclidean space while preserving the outer
cone.
-/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory FramedFamily

open scoped ContDiff InnerProductSpace

structure RadialProfile where
  profile : ℝ → ℝ
  smooth : ContDiff ℝ ∞ profile
  down : Antitone profile
  lo : ∀ s, 0 ≤ profile s
  hi : ∀ s, profile s ≤ 1
  base : 0 < profile 0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace RadialProfile
variable (g : RadialProfile)

def run (x : E) : E := (g.profile (‖x‖ ^ 2))⁻¹ • x

lemma expand (x : E) (hx : 0 < g.profile (‖x‖ ^ 2)) : ‖x‖ ≤ ‖g.run x‖ := by
  rw [run, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hx).mpr (g.hi _))

lemma smul {x : E} (hx : 0 < g.profile (‖x‖ ^ 2)) :
    g.profile (‖x‖ ^ 2) • g.run x = x := smul_inv_smul₀ hx.ne' x

private def excess (x : E) (s : ℝ) := s - g.profile s ^ 2 * ‖x‖ ^ 2

omit [InnerProductSpace ℝ E] in
private lemma strict (x : E) : StrictMono (g.excess x) := by
  intro s t h
  unfold excess; linarith only [h, (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (g.lo _) (g.down h.le) 2) (sq_nonneg ‖x‖))]

private lemma zero {x : E} (hx : 0 < g.profile (‖x‖ ^ 2)) :
    g.excess (g.run x) (‖x‖ ^ 2) = 0 := by
  rw [excess, ← mul_pow, ← Real.norm_of_nonneg hx.le, ← norm_smul, g.smul hx, sub_self]

lemma inj {x y : E} (hx : 0 < g.profile (‖x‖ ^ 2)) (hy : 0 < g.profile (‖y‖ ^ 2))
    (e : g.run x = g.run y) : x = y := by
  have zx := g.zero hx
  rw [e] at zx
  exact (g.smul hx).symm.trans (by
    rw [(g.strict _).injective (zx.trans (g.zero hy).symm), e, g.smul hy])

lemma surj (y : E) : ∃ x, 0 < g.profile (‖x‖ ^ 2) ∧ g.run x = y := by
  have c : Continuous (g.excess y) :=
    continuous_id.sub ((g.smooth.continuous.pow 2).mul continuous_const)
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (sq_nonneg ‖y‖) c.continuousOn
    (show 0 ∈ Icc _ _ from ⟨sub_nonpos.mpr (by positivity), sub_nonneg.mpr
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (g.lo _) (g.hi _)))⟩)
  rw [excess, sub_eq_zero] at hs
  have p : 0 < g.profile s := (g.lo _).lt_of_ne' (by
    intro h
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hs
    exact g.base.ne' (hs ▸ h))
  refine ⟨g.profile s • y, ?_⟩
  rw [run, norm_smul, Real.norm_of_nonneg p.le, mul_pow, ← hs]
  exact ⟨p, inv_smul_smul₀ p.ne' _⟩

lemma derivative {x : E} (hx : 0 < g.profile (‖x‖ ^ 2)) (v : E) :
    fderiv ℝ g.run x v = (g.profile (‖x‖ ^ 2))⁻¹ • v +
      ((-deriv g.profile (‖x‖ ^ 2) / g.profile (‖x‖ ^ 2) ^ 2) * (2 * ⟪x, v⟫_ℝ)) • x := by
  have e := (((g.smooth.differentiable (by simp) _).hasDerivAt.inv hx.ne').comp_hasFDerivAt
    x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul (hasFDerivAt_id (𝕜 := ℝ) x)
  have h : HasFDerivAt g.run _ x := e
  rw [h.fderiv]
  simp

lemma pos {x v : E} (hx : 0 < g.profile (‖x‖ ^ 2)) (hv : v ≠ 0) :
    0 < ⟪fderiv ℝ g.run x v, v⟫_ℝ := by
  rw [g.derivative hx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← mul_assoc, mul_assoc _ (⟪x, v⟫_ℝ), ← sq]
  have : 0 ≤ -deriv g.profile (‖x‖ ^ 2) := neg_nonneg.mpr g.down.deriv_nonpos
  positivity

lemma contDiffAt {x : E} (hx : 0 < g.profile (‖x‖ ^ 2)) :
    ContDiffAt ℝ ∞ g.run x :=
  ((g.smooth.comp (contDiff_norm_sq ℝ)).contDiffAt.inv hx.ne').smul contDiffAt_id

lemma here [FiniteDimensional ℝ E] {n} (h : Module.finrank ℝ E = n)
    {x : E} (hx : 0 < g.profile (‖x‖ ^ 2)) :
    LocalDiffeoAt (.self E h) (.self E h) (g.run (E := E)) x := by
  have hsmooth : SmoothAt (.self E h) (.self E h) (g.run (E := E)) x := by
    rw [smoothAt_self_iff]
    exact ((g.smooth.comp (contDiff_norm_sq ℝ)).continuous.continuousAt.eventually
      (eventually_gt_nhds hx)).mono fun _ => g.contDiffAt
  refine hsmooth.localDiffeoAt_inj ?_ rfl
  rw [d_self]
  change Injective (fderiv ℝ g.run x)
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  exact (g.pos hx hne).ne' (by rw [hv, inner_zero_left])

lemma deriv_pos {x : ℝ} (hx : 0 < g.profile (‖x‖ ^ 2)) : 0 < deriv g.run x := by
  have h := g.pos hx (v := (1 : ℝ)) one_ne_zero
  rw [Real.inner_apply, mul_one] at h
  exact h

lemma strictMonoOn {s : Set ℝ} (cs : Convex ℝ s) (h : ∀ x ∈ s, 0 < g.profile (‖x‖ ^ 2)) :
    StrictMonoOn g.run s := strictMonoOn_of_deriv_pos cs
  (fun x hx => (g.contDiffAt (h x hx)).continuousAt.continuousWithinAt)
  fun x hx => g.deriv_pos (h x (interior_subset hx))

end RadialProfile

def expansionProfile (r : OpenUnit) : RadialProfile where
  profile s := Real.smoothTransition ((1 - s)/(1 - r.val^2))
  smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
  down := by
    have hr : 0 < 1 - r.val^2 := by nlinarith [r.prop.1,r.prop.2]
    intro s t h
    exact Real.smoothTransition.monotone (by gcongr)
  lo _ := Real.smoothTransition.nonneg _
  hi _ := Real.smoothTransition.le_one _
  base := Real.smoothTransition.pos_of_pos (div_pos (by norm_num) (by
    nlinarith [r.prop.1, r.prop.2]))

namespace expansionProfile

variable (r : OpenUnit)

private lemma dpos : 0 < 1 - r.val^2 := by nlinarith [r.prop.1, r.prop.2]

omit [InnerProductSpace ℝ E] in
lemma pos (x : E) : 0 < (expansionProfile r).profile (‖x‖ ^ 2) ↔ ‖x‖ < 1 := by
  constructor
  · contrapose!
    intro h
    exact le_of_eq <| Real.smoothTransition.zero_of_nonpos
      ((div_le_iff₀ (dpos r)).mpr (by nlinarith))
  · intro h
    exact Real.smoothTransition.pos_of_pos (div_pos (by nlinarith [norm_nonneg x]) (dpos r))

lemma core {x : E} (hx : ‖x‖ ≤ r.val) : (expansionProfile r).run x = x := by
  have h : (expansionProfile r).profile (‖x‖ ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (dpos r)).mpr
      (by nlinarith [norm_nonneg x]))
  rw [RadialProfile.run, h, inv_one, one_smul]

end expansionProfile

variable {n m : ℕ} {A : OpenManifold n} {B : OpenManifold m}

def promote (f : A.X → B.X) (hf : ∀ x, LocalDiffeoAt A B f x) (bij : Bijective f) :
    Diffeo A B :=
  let e := Equiv.ofBijective f bij
  { toEquiv := e
    contMDiff_toFun := SmoothAt.global (fun x => (hf x).smoothAt)
    contMDiff_invFun := SmoothAt.global (by
      intro y
      obtain ⟨x, rfl⟩ := bij.2 y
      apply LocalDiffeoAt.smoothAt
      apply (hf x).of_left
      exact Eventually.of_forall e.symm_apply_apply) }

def ballToSpace [FiniteDimensional ℝ E] (r : OpenUnit) (dim : Module.finrank ℝ E = m)
    (j : A.X → E) (hj : ∀ x, LocalDiffeoAt A (.self E dim) j x) (hi : Injective j)
    (hr : ∀ y, y ∈ range j ↔ ‖y‖ < 1) :
    Diffeo A (.self E dim) :=
  have pos x := (expansionProfile.pos r _).mpr ((hr _).mp ⟨x, rfl⟩)
  promote ((expansionProfile r).run (E := E) ∘ j) (fun x => ((expansionProfile r).here dim
        (pos x)).comp (hj x))
    ⟨fun _ _ h => hi ((expansionProfile r).inj (pos _) (pos _) h), fun y => by
      obtain ⟨x, hx, he⟩ := (expansionProfile r).surj (E := E) (y : E)
      obtain ⟨z, rfl⟩ := (hr _).mpr ((expansionProfile.pos r x).mp hx)
      exact ⟨z, he⟩⟩

end

end OAI.Geometry.Skein.SignedDisk.StateIso

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory FramedFamily

open Manifold.TangentOrientation

abbrev ballInclusion : ball.X → AmbientSpace := Subtype.val

abbrev ballInterior : OpenManifold 4 := ball.toOpenManifold

abbrev Space : Manifold.Collars.OrientedManifold 4 where
  toOpenManifold := TangleCategory.Euclidean 4
  orientation := standard
  hausdorff := inferInstanceAs (T2Space AmbientSpace)
  secondCountable := inferInstanceAs (SecondCountableTopology AmbientSpace)

lemma ballInclusion_here (x) : LocalDiffeoAt ballInterior Space.toOpenManifold ballInclusion x :=
  localDiffeoAt_val (A := Space.toOpenManifold) ⟨disk 4, Metric.isOpen_ball⟩ x

lemma ballInclusion_local : ballInterior.atlas.LocalDiffeo Space.atlas ballInclusion :=
  ballInclusion_here

lemma ballInclusion_lin (x) :
    derivAt ballInterior Space.toOpenManifold ballInclusion x = .id ℝ AmbientSpace := by
  have h : x ∈ chartDomain ballInterior.atlas.I x := mem_extChartAt_source _
  have k := (toChart_eq_mfderiv h).symm
  rw [toChart, transition_self] at k
  exact k

lemma ballInclusion_wind (x) :
    (Manifold.Orientation.pullOrientation ballInclusion_local standard).field x =
      standardOrientation 4 := by
  change (map (AtlasOrientation.derivativeEquiv (ballInclusion_local x)) 4).symm
    (standardOrientation 4) = _
  have k :
      AtlasOrientation.derivativeEquiv (ballInclusion_local x) =
        ContinuousLinearEquiv.refl ℝ AmbientSpace :=
    DFunLike.ext _ _ (fun v => DFunLike.congr_fun (ballInclusion_lin x) v)
  rw [k, Equiv.symm_apply_eq]
  exact (map_id _).symm

abbrev OrientedBall : Manifold.Collars.OrientedManifold 4 where
  toOpenManifold := ballInterior
  orientation := Manifold.Orientation.copyOrientation (Manifold.Orientation.pullOrientation ballInclusion_local standard) (fun _ => standardOrientation 4) ballInclusion_wind
  hausdorff := inferInstanceAs (T2Space (disk 4))
  secondCountable := inferInstanceAs (SecondCountableTopology (disk 4))

lemma ballInclusion_positive :
    Manifold.Orientation.PreservesOrientation OrientedBall.orientation standard ballInclusion := by
  change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.copyOrientation _ _
      ballInclusion_wind) standard ballInclusion
  rw [Manifold.Orientation.copyOrientation_eq]
  exact Manifold.Orientation.positive_pullOrientation ballInclusion_local standard

def radialDiffeo : Diffeo ballInterior Space.toOpenManifold :=
  ballToSpace ⟨1/2, by norm_num⟩ Space.atlas.dim ballInclusion ballInclusion_here
    Subtype.val_injective
    (by
      change ∀ y, y ∈ range (Subtype.val : disk 4 → AmbientSpace) ↔ _
      simp [disk])

lemma positive_of_positiveAt {A : OpenManifold 4} {u : Orientation.Field A}
    (f : Diffeo A Space.toOpenManifold) (x)
    (h : Manifold.Orientation.PreservesOrientationAt u standard f x) :
      Manifold.Orientation.PreservesOrientation u standard f := by
  have c : IsPreconnected (univ : Set A.X) := by
    have d := (isPreconnected_univ (α := AmbientSpace)).image f.symm f.symm.continuous.continuousOn
    rwa [image_univ, show range (f.symm : AmbientSpace → A.X) = univ from
      range_eq_univ.mpr f.symm.surjective] at d
  exact Manifold.Orientation.positive_of (fun _ => h.extend c (fun z _ => localDiffeoAt_diffeo f z)
      trivial trivial)

lemma radialDiffeo_eq (x : ballInterior.X) (hx : ‖ballInclusion x‖ ≤ 1/2) :
    radialDiffeo x = ballInclusion x :=
  expansionProfile.core ⟨1/2, by norm_num⟩ hx

lemma radialDiffeo_pos :
    Manifold.Orientation.PreservesOrientation OrientedBall.orientation standard radialDiffeo := by
  let o : ballInterior.X := ⟨(0 : AmbientSpace), Metric.mem_ball_self (by norm_num)⟩
  apply positive_of_positiveAt radialDiffeo o
  apply (ballInclusion_positive.pointwise o).germ
  filter_upwards [((ballInclusion_here o).continuous.norm.eventually
    (eventually_lt_nhds (show ‖(0 : AmbientSpace)‖ < 1/2 by norm_num)))] with y hy
  exact (radialDiffeo_eq y hy.le).symm

lemma ballInclusion_lt (x : ballInterior.X) : ‖ballInclusion x‖ < 1 := by
  rw [← dist_zero_right]
  exact x.prop

lemma radialDiffeo_radial (x : ballInterior.X) :
    ∃ c : ℝ, 0 < c ∧ radialDiffeo x = c • ballInclusion x :=
  ⟨_, inv_pos.mpr ((expansionProfile.pos ⟨1/2, by norm_num⟩ _).mpr (ballInclusion_lt x)), rfl⟩

lemma radialDiffeo_norm (x : ballInterior.X) :
    ‖ballInclusion x‖ ≤ ‖(radialDiffeo x : AmbientSpace)‖ :=
  RadialProfile.expand _ _ ((expansionProfile.pos ⟨1/2, by norm_num⟩ _).mpr (ballInclusion_lt x))

section Cone

variable {n : ℕ} {A : OpenManifold n} (L : FramedLink)
open RadialCoordinates

abbrev cone : Frame Space.toOpenManifold := L.cone.frame

lemma cone_tip : cone L (0 : AmbientSpace) = 0 :=
  L.cone.frame_zero_off_support _ L.zero_not_mem_cone

private lemma via_dir {f : A.X → AmbientSpace} {x}
    (hf : SmoothAt A Space.toOpenManifold f x) (ne : f x ≠ 0) :
    pullFrame A f (cone L) x = (L.sheet.frame ((direction ∘ f) x)).comp
      (mfderiv A.atlas.I (𝓡 3) (direction ∘ f) x) := by
  rw [pullFrame_eq, cone, ConeMovie.frame_dir L _ ne,
    mfderiv_comp _ ((smooth_direction ne).mdifferentiableAt (by simp)) hf.diff]
  rfl

private lemma dir_radial (x : AmbientSpace) (c : ℝ) (hc : 0 < c) :
    direction (c • x) = direction x := by
  by_cases h : x = 0
  · rw [h, smul_zero]
  · apply Subtype.ext
    rw [direction_val (smul_ne_zero hc.ne' h), direction_val h, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv_rev, mul_smul, inv_smul_smul₀ hc.ne']

lemma radial {f g : A.X → AmbientSpace}
    (hf : ∀ x, SmoothAt A Space.toOpenManifold f x)
    (hg : ∀ x, SmoothAt A Space.toOpenManifold g x)
    (h : ∀ x, ∃ c : ℝ, 0 < c ∧ f x = c • g x) :
    pullFrame A f (cone L) = pullFrame A g (cone L) := by
  have e : direction ∘ f = direction ∘ g := funext fun x => by
    obtain ⟨c, p, r⟩ := h x
    exact (congrArg _ r).trans (dir_radial _ c p)
  funext x
  obtain ⟨c, p, r⟩ := h x
  by_cases k : g x = 0
  · rw [pullFrame_eq, pullFrame_eq, r, k, smul_zero, cone_tip]; rfl
  · rw [via_dir L (hf _) (r ▸ smul_ne_zero p.ne' k), via_dir L (hg _) k, e]

abbrev restrictedCone : Frame ballInterior := pullFrame ballInterior ballInclusion (cone L)

lemma radialDiffeo_cone : pullFrame ballInterior radialDiffeo (cone L) = restrictedCone L :=
  StateIso.radial _ (fun x => (localDiffeoAt_diffeo radialDiffeo x).smoothAt)
    (fun x => (ballInclusion_here x).smoothAt) radialDiffeo_radial

end Cone

def zoom (c : OpenUnit) : Diffeo Space.toOpenManifold Space.toOpenManifold :=
  ((Units.mk0 c.val c.prop.1.ne') • ContinuousLinearEquiv.refl ℝ AmbientSpace).toDiffeomorph

lemma zoom_eq (c : OpenUnit) (x : AmbientSpace) : zoom c x = c.val • x := rfl

lemma zoom_cone (L : FramedLink) (c : OpenUnit) :
    pullFrame Space.toOpenManifold (zoom c) (cone L) = cone L := by
  exact (radial _ (fun x => (localDiffeoAt_diffeo (zoom c) x).smoothAt) (fun _ => smoothAt_id)
    (fun _ => ⟨_, c.prop.1, rfl⟩)).trans (pullFrame_id _)

lemma similarity_pos (f : Diffeo Space.toOpenManifold Space.toOpenManifold)
    (c : ℝ) (hc : 0 < c)
    (h : ∀ x, fderiv ℝ (f : AmbientSpace → AmbientSpace) x =
        c • ContinuousLinearMap.id ℝ AmbientSpace) :
    Manifold.Orientation.PreservesOrientation standard standard f := by
  refine ⟨(localDiffeoAt_diffeo f), fun x => ?_⟩
  let e := (AtlasOrientation.derivativeEquiv (localDiffeoAt_diffeo f x)).toLinearEquiv
  change Orientation.map (Fin 4) e (standardOrientation 4) = standardOrientation 4
  have k : e.toLinearMap = c • LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    have t : derivAt Space.toOpenManifold Space.toOpenManifold f x = _ :=
      (d_self Space.atlas.dim Space.atlas.dim _ _).trans (h x)
    exact DFunLike.congr_fun t y
  rw [Orientation.map_eq_iff_det_pos _ _ (by rw [Fintype.card_fin]; exact Space.atlas.dim.symm), k, LinearMap.det_smul,
    LinearMap.det_id]
  positivity

lemma zoom_pos (c : OpenUnit) :
    Manifold.Orientation.PreservesOrientation standard standard (zoom c) :=
  similarity_pos _ _ c.prop.1 fun _ =>
    (c.val • ContinuousLinearMap.id ℝ AmbientSpace).hasFDerivAt.fderiv

def move (v : AmbientSpace) : Diffeo Space.toOpenManifold Space.toOpenManifold where
  toFun x := v + x
  invFun x := -v + x
  left_inv x := neg_add_cancel_left v x
  right_inv x := add_neg_cancel_left v x
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

lemma move_pos (v : AmbientSpace) :
    Manifold.Orientation.PreservesOrientation standard standard (move v) := by
  apply similarity_pos _ 1 one_pos
  intro x
  rw [one_smul]
  exact ((hasFDerivAt_id (𝕜 := ℝ) (x : AmbientSpace)).const_add v).fderiv

lemma small_zoom {s : Set AmbientSpace} (hs : IsCompact s) :
    ∀ᶠ c in atBot, ∀ x ∈ s, ‖(zoom c x : AmbientSpace)‖ < 1/2 := by
  obtain ⟨b, hb⟩ := (hs.image continuous_norm).bddAbove
  have p : 0 < 1/2 / max b 1 := by positivity
  obtain ⟨d, d0, hd⟩ := exists_between (lt_min p one_pos)
  filter_upwards [eventually_lt_atBot (⟨d, d0, (lt_min_iff.mp hd).2⟩ : OpenUnit)] with c hc x hx
  rw [zoom_eq, norm_smul, Real.norm_of_nonneg c.prop.1.le]
  have h : ‖x‖ ≤ max b 1 := (hb (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_left h c.prop.1.le).trans_lt <|
    (lt_div_iff₀ (by positivity)).mp ((show c.val < d from hc).trans (lt_min_iff.mp hd).1)

def ConicalOutside (L : FramedLink) (w : Frame Space.toOpenManifold) : Prop :=
  ∀ x : AmbientSpace, 1/2 ≤ ‖x‖ → w x = cone L x

variable {L : FramedLink} {w : Frame Space.toOpenManifold}

lemma conicalOutside (h : w =ᶠ[cocompact AmbientSpace] cone L) :
    ∀ᶠ c in atBot, ConicalOutside L (send (zoom c) w) := by
  obtain ⟨s, hs, i⟩ := mem_cocompact.mp h
  filter_upwards [small_zoom hs] with c hc x hx
  obtain ⟨x, rfl⟩ := (zoom c).surjective x
  apply (localDiffeoAt_diffeo (zoom c) x).cancel.mp
  rw [return_send, zoom_cone]
  exact i (fun xs => hx.not_gt (hc x xs))

lemma radialDiffeo_symm_near {x : AmbientSpace} (hx : ‖x‖ < 1/2) :
    ballInclusion ∘ radialDiffeo.symm =ᶠ[𝓝 x] id := by
  filter_upwards [continuous_norm.continuousAt.eventually (eventually_lt_nhds hx)] with y hy
  have n := radialDiffeo_norm (radialDiffeo.symm y)
  rw [radialDiffeo.apply_symm_apply] at n
  exact (radialDiffeo_eq _ (n.trans hy.le)).symm.trans (radialDiffeo.apply_symm_apply y)

lemma ConicalOutside.ballInclusion_eq (h : ConicalOutside L w) :
    pullFrame ballInterior ballInclusion w = pullFrame ballInterior radialDiffeo w := by
  funext x
  rcases lt_or_ge ‖ballInclusion x‖ (1/2) with hx|hx
  · apply pullFrame_germ
    filter_upwards [((ballInclusion_here x).continuous.norm.eventually (eventually_lt_nhds hx))]
      with y hy using (radialDiffeo_eq y hy.le).symm
  · calc
      _ = pullFrame ballInterior ballInclusion (cone L) x := pullFrame_mono (h _ hx)
      _ = pullFrame ballInterior radialDiffeo (cone L) x := congrFun (radialDiffeo_cone L).symm x
      _ = _ := pullFrame_mono (h _ (hx.trans (radialDiffeo_norm x))).symm

lemma ConicalOutside.frame {K : BallOperations} (h : ConicalOutside L w)
    {D : BallOperation K L} {a : TangleCategory.Filling K ball} (r : TangleCategory.Represents D a)
    (e : a.w = pullFrame ballInterior radialDiffeo w) : (D.d.surface.frame :
        Frame Space.toOpenManifold) = w := by
  funext x
  by_cases hx : x ∈ disk 4
  · exact (ballInclusion_here ⟨x, hx⟩).cancel.mp
      (congrFun (r.1.symm.trans (e.trans h.ballInclusion_eq.symm)) _)
  · have : 1 ≤ ‖(x : AmbientSpace)‖ := by rwa [disk,Metric.mem_ball,dist_zero_right,not_lt] at hx
    exact (D.d.outer_collar x hx).eq_of_nhds.trans (h x (by linarith)).symm

end

end OAI.Geometry.Skein.SignedDisk.StateIso

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

abbrev BoxPoints := Manifold.Collars.DiskPoint × Band

abbrev BoxInterior : OpenManifold 3 := ⟨BoxPoints, Manifold.Collars.planeCylinder.inside.atlas⟩

abbrev CylinderPoints := BoxPoints × OpenUnit

abbrev SmoothCylinder : OpenManifold 4 :=
  ⟨CylinderPoints, (CylinderMovie.cylinder Manifold.Collars.planeCylinder).atlas⟩

abbrev OrientedCylinder : Manifold.Collars.OrientedManifold 4 :=
  ⟨SmoothCylinder, (CylinderMovie.cylinder Manifold.Collars.planeCylinder).orientation⟩

abbrev boxCoords : BoxInterior.X → Projection.Space := TangleCategory.boxChart.map

abbrev cylinderCoords : CylinderPoints → SpaceTime := TangleCategory.cylinderChart.map

abbrev euclideanCoords : CylinderPoints → AmbientSpace := euclideanEquiv ∘ cylinderCoords

abbrev MovieSpace : OpenManifold 4 :=
  ⟨SpaceTime, SmoothStructure.self SpaceTime
      (by simp [SpaceTime, Projection.Space, TransversePlane])⟩

abbrev TangleSpace : OpenManifold 3 :=
  ⟨Projection.Space, SmoothStructure.self Projection.Space
      (by simp [Projection.Space, TransversePlane])⟩

lemma boxCoords_here (x) : LocalDiffeoAt BoxInterior TangleSpace boxCoords x :=
  TangleCategory.boxChart.here x

lemma cylinderCoords_here (x) : LocalDiffeoAt SmoothCylinder MovieSpace cylinderCoords x :=
  TangleCategory.cylinderChart.here x

def coordinateDiffeo : Diffeo MovieSpace StateIso.Space.toOpenManifold :=
  euclideanEquiv.toDiffeomorph

lemma coordinateDiffeo_d (x) :
    derivAt MovieSpace StateIso.Space.toOpenManifold coordinateDiffeo x =
      euclideanEquiv.toContinuousLinearMap :=
  (d_self MovieSpace.atlas.dim StateIso.Space.atlas.dim _ _).trans euclideanEquiv.hasFDerivAt.fderiv

lemma euclideanCoords_here (x) :
    LocalDiffeoAt SmoothCylinder StateIso.Space.toOpenManifold euclideanCoords x :=
  (localDiffeoAt_diffeo coordinateDiffeo _).comp (cylinderCoords_here x)

section Basis
open Module

abbrev stdB (n : ℕ) : Basis (Fin n) ℝ (Skein.Euclidean n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private abbrev tri := Manifold.Orientation.RightFirst.frame (stdB 2) Manifold.Orientation.realBasis

private abbrev quad := Manifold.Orientation.RightFirst.frame tri Manifold.Orientation.realBasis

private lemma tri_dir (x : BoxInterior.X) :
    Manifold.Collars.planeCylinder.inside.orientation.field x = tri.orientation := by
  change -(Orientation.extend Manifold.Collars.planeDisk.atlas.dim
      (Manifold.Collars.planeDisk.orientation.field x.1)) = _
  rw [TangleCategory.d_plateCoords, ← Manifold.Orientation.RightFirst.mul_real]
  exact Manifold.Orientation.RightFirst.mul_frame _ _ _ _

private lemma quad_dir (x : CylinderPoints) :
    OrientedCylinder.orientation.field x = quad.orientation := by
  change -(Orientation.extend BoxInterior.atlas.dim
      (Manifold.Collars.planeCylinder.inside.orientation.field x.1)) = _
  rw [tri_dir, ← Manifold.Orientation.RightFirst.mul_real]
  exact Manifold.Orientation.RightFirst.mul_frame _ _ _ _

private lemma tri0 : tri 0 = ((0 : Skein.Euclidean 2), 1) := by
  have h : Manifold.Orientation.realBasis 0 = 1 := by simp [Manifold.Orientation.realBasis]
  exact (Manifold.Orientation.RightFirst.frame_right _ _ 0).trans (congrArg (Prod.mk _) h)

private lemma tri1 : tri 1 = (stdB 2 0, 0) := Manifold.Orientation.RightFirst.frame_left _ _ 0

private lemma tri2 : tri 2 = (stdB 2 1, 0) := Manifold.Orientation.RightFirst.frame_left _ _ 1

private lemma quad0 : quad 0 = (((0 : Skein.Euclidean 2), 0), 1) := by
  have h : Manifold.Orientation.realBasis 0 = 1 := by simp [Manifold.Orientation.realBasis]
  exact (Manifold.Orientation.RightFirst.frame_right _ _ 0).trans (congrArg (Prod.mk _) h)

private lemma quad1 : quad 1 = (tri 0, 0) := Manifold.Orientation.RightFirst.frame_left _ _ 0

private lemma quad2 : quad 2 = (tri 1, 0) := Manifold.Orientation.RightFirst.frame_left _ _ 1

private lemma quad3 : quad 3 = (tri 2, 0) := Manifold.Orientation.RightFirst.frame_left _ _ 2

private lemma sends_basis (i : Fin 4) :
    euclideanEquiv (TangleCategory.cylinderChart.tangentEquiv (quad i)) = stdB 4 i := by
  apply euclideanEquiv.symm.injective
  rw [euclideanEquiv.symm_apply_apply]
  let value : ((Skein.Euclidean 2 × ℝ) × ℝ) → SpaceTime := fun ((u, x), t) => (t, x, u 0, u 1)
  let read : AmbientSpace → SpaceTime := fun x => (x 0, x 1, x 2, x 3)
  change value (quad i) = read (stdB 4 i)
  fin_cases i <;>
    simp [value, read, quad0, quad1, quad2, quad3, tri0, tri1, tri2, stdB]

end Basis

lemma euclideanCoords_d (x) :
    derivAt SmoothCylinder StateIso.Space.toOpenManifold euclideanCoords x =
      euclideanEquiv.toContinuousLinearMap.comp
        TangleCategory.cylinderChart.tangentEquiv.toContinuousLinearMap := by
  change derivAt SmoothCylinder StateIso.Space.toOpenManifold (coordinateDiffeo ∘
      cylinderCoords) x = _
  rw [(localDiffeoAt_diffeo coordinateDiffeo _).smoothAt.d_comp (cylinderCoords_here x).smoothAt,
      coordinateDiffeo_d,
    show derivAt SmoothCylinder MovieSpace cylinderCoords x = _ from TangleCategory.cylinderChart.jet x]

lemma euclideanCoords_pos :
    Manifold.Orientation.PreservesOrientation OrientedCylinder.orientation standard
      euclideanCoords := by
  refine ⟨euclideanCoords_here, fun x => ?_⟩
  rw [Manifold.TangentOrientation.AtlasOrientation.PreservesAt, quad_dir,
      Manifold.Orientation.RightFirst.shift_basis]
  change _ = (stdB 4).orientation
  refine congrArg _ (DFunLike.ext _ _ (fun i => ?_))
  rw [Module.Basis.map_apply]
  exact (DFunLike.congr_fun (euclideanCoords_d x) (quad i)).trans (sends_basis i)

def productDiffeo (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    Diffeo ((vec E).prod (vec F)) (vec (E × F)) where
  toEquiv := Equiv.refl (E × F)
  contMDiff_toFun := SmoothAt.global fun _ => TangleCategory.smooth_vecPair.mpr smoothAt_id
  contMDiff_invFun := SmoothAt.global fun _ => TangleCategory.smooth_vecPair.mp smoothAt_id

def base (r : OpenUnit) : Diffeo BoxInterior TangleSpace :=
  let d := ballToSpace r (Module.finrank_self ℝ) (A := openBand) Subtype.val
    (TangleCategory.band.here) Subtype.val_injective <| by
      intro x
      change x ∈ range (Subtype.val : Band → ℝ) ↔ _
      rw [Subtype.range_val, Real.norm_eq_abs, abs_lt]
      rfl
  let u :=
    ballToSpace (E := Skein.Euclidean 2) r (Manifold.Collars.euclidean 2).atlas.dim
      (A := Manifold.Collars.planeDisk.toOpenManifold) Subtype.val
    TangleCategory.plate_here Subtype.val_injective <| by
      intro x
      change x ∈ range (Subtype.val : Manifold.Collars.DiskPoint → Skein.Euclidean 2) ↔ _
      simp [disk]
  ((((u.trans TangleCategory.planeEquiv.toDiffeomorph).prodCongr d).trans
    (Diffeomorph.prodComm ..)).trans (productDiffeo ℝ TransversePlane))

def thickness (z : BoxPoints) : ℝ := max ‖z.1.val‖ ‖z.2.val‖

lemma supportedInside (z : BoxPoints) : thickness z < 1 := by
  have : ‖z.1.val‖ < 1 := by rw [← dist_zero_right]; exact z.1.prop
  exact max_lt this (abs_lt.mpr z.2.prop)

lemma thickness_ct : Continuous thickness := by unfold thickness; fun_prop

lemma base_core {r : OpenUnit} {z : BoxPoints} (hz : thickness z ≤ r.val) :
    base r z = boxCoords z := by
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hz
  exact Prod.ext (expansionProfile.core r h₂) (congrArg TangleCategory.planeEquiv
      (expansionProfile.core r h₁))

lemma base_near {r : OpenUnit} {z : BoxPoints} (hz : thickness z < r.val) :
    base r =ᶠ[𝓝 z] boxCoords :=
  (thickness_ct.continuousAt.eventually (eventually_lt_nhds hz)).mono fun _ h => base_core h.le

lemma thickness_bound {s : Set BoxPoints} (hs : IsCompact s) :
    ∀ᶠ r : OpenUnit in atTop, ∀ z ∈ s, thickness z < r.val := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨z, _, hz⟩ := hs.exists_isMaxOn hne thickness_ct.continuousOn
  obtain ⟨b, hb, b1⟩ := exists_between (max_lt zero_lt_one (supportedInside z))
  obtain ⟨b0, zb⟩ := max_lt_iff.mp hb
  exact (eventually_ge_atTop (⟨b, b0, b1⟩ : OpenUnit)).mono fun _ hr _ hy =>
    (lt_of_le_of_lt (hz hy) zb).trans_le hr

def center : BoxPoints := (⟨0, Metric.mem_ball_self (by norm_num)⟩, ⟨0, by norm_num [Band]⟩)

lemma thickness_center : thickness center = 0 := by simp [thickness, center]

lemma boxCoords_center : boxCoords center = 0 := Prod.ext rfl (map_zero TangleCategory.planeEquiv)

abbrev emptyTangle : ClosedTangle := SignedDisk.emptyTangle

open PhasedTangle in
lemma smallScale (a : ClosedTangle) : ∀ᶠ x in cocompact BoxPoints, a.w x = 0 := by
  have e :=
    (unphasedDecoratedTangle (unphasedBackground Manifold.Collars.planeCylinder _) a).agree
      (unphasedDecoratedTangle _ StateIso.emptyTangle)
  exact e.mono fun _ h => congrArg Fiber.frame h

lemma compact (a : ClosedTangle) :
    IsCompact (TangleCategory.support (a.w : TangleCategory.Frame BoxInterior)) := by
  obtain ⟨s, hs, k⟩ := mem_cocompact.mp (smallScale a)
  exact hs.of_isClosed_subset a.relCompact.1
    (fun _ h => by_contradiction fun n => h (k n))

open CylinderMovie
variable {K : BallOperations} {a b : ClosedTangle} {w v : TangleCategory.Frame SmoothCylinder}

lemma endCollars (s : Films K a b) : TangleEnds a b s.val.w :=
  ((surfaceMovie_iff _).mp s.prop).2

lemma zero_cocompact (h : TangleEnds a b w) :
    ∀ᶠ z in cocompact BoxPoints, ∀ t, w (z, t) = 0 := by
  filter_upwards [h.off, smallScale a] with z hz e t
  rw [hz, constantFrame_eq]
  dsimp only
  rw [e]
  rfl

def SupportedInside (r : OpenUnit) (w : TangleCategory.Frame SmoothCylinder) :=
  ∀ x ∈ TangleCategory.support w, thickness x.1 < r.val

lemma supportedInside_film (s : Films K a b) : ∀ᶠ r in atTop, SupportedInside r s.val.w := by
  obtain ⟨_, hs, i⟩ := mem_cocompact.mp (zero_cocompact (endCollars s))
  exact (thickness_bound hs).mono (fun _ k x hx =>
    k x.1 (by_contradiction fun m => hx (i m x.2)))

lemma endCollars_iff (h : TangleEnds a b w) :
    TangleEnds a b v ↔ v =ᶠ[cocompact CylinderPoints] w := by
  constructor
  · intro g
    exact three_ends.mpr
      ⟨(g.initialSlice.and h.initialSlice).mono fun _ p x => (p.1 x).trans (p.2 x).symm,
      (g.finalSlice.and h.finalSlice).mono fun _ p x => (p.1 x).trans (p.2 x).symm,
      (g.off.and h.off).mono fun _ p x => (p.1 x).trans (p.2 x).symm⟩
  · intro e
    obtain ⟨l, r, f⟩ := three_ends.mp e
    exact ⟨(l.and h.initialSlice).mono fun _ p x => (p.1 x).trans (p.2 x),
      (r.and h.finalSlice).mono fun _ p x => (p.1 x).trans (p.2 x),
      (f.and h.off).mono fun _ p x => (p.1 x).trans (p.2 x)⟩

end

end OAI.Geometry.Skein.SignedDisk.StateIso
