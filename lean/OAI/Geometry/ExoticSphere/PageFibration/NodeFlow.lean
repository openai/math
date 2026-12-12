import OAI.Geometry.Manifold.PlanarMulticurve.PeripheralCircles
import OAI.Geometry.Skein.FramedFamily.AngularVelocity

/-!
Smooth radial profiles define oriented rotations for a flow chart near a node.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff

open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Manifold.PlanarIsotopy
  Pages.PlanarCurves Skein.FramedCurve

section
open Real

private theorem slope_exp {x : ℝ} (hx : 0 < x) : 0 < deriv expNegInvGlue x := by
  have derivative := (((hasDerivAt_id' x).inv hx.ne').neg).exp
  have near : expNegInvGlue=ᶠ[𝓝 x]fun t => exp (-(t⁻¹)) :=
    (lt_mem_nhds hx : ∀ᶠ t : ℝ in 𝓝 x, 0 < t).mono fun t h => by
      simp only [expNegInvGlue];exact ite_eq_right h.not_ge
  rw [(derivative.congr_of_eventuallyEq near).deriv]
  exact mul_pos (Real.exp_pos _) (neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num) (pow_pos hx _)))

lemma transition_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < deriv smoothTransition x := by
  have next : 0 < 1-x := sub_pos.mpr hx.2
  have differentiable (r : ℝ) : DifferentiableAt ℝ expNegInvGlue r :=
    (expNegInvGlue.contDiff (n := (1 : ℕ))).differentiable (by simp) r
  have reverse := (differentiable (1-x)).hasDerivAt.comp x
    ((hasDerivAt_const (𝕜 := ℝ) x (1 : ℝ)).sub (hasDerivAt_id' x))
  erw [((differentiable x).hasDerivAt.div ((differentiable x).hasDerivAt.add reverse)
    (smoothTransition.pos_denom x).ne').deriv]
  apply div_pos _ (pow_pos (smoothTransition.pos_denom x) 2)
  change 0 < deriv _ x*(_+expNegInvGlue (1-x))-_*(deriv _ x+_*((0 : ℝ)-1))
  nlinarith only [mul_pos (slope_exp hx.1) (expNegInvGlue.pos_of_pos next),
    mul_pos (expNegInvGlue.pos_of_pos hx.1) (slope_exp next)]

/-- Smooth easing, from 0 to 1 on [-1/2,1/2]. -/
def ramp (s : ℝ) := smoothTransition (s+1/2)

lemma ramp_smooth : ContDiff ℝ ∞ ramp :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma ramp_zero {s : ℝ} (hs : s ≤ -(1/2)) : ramp s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma ramp_one {s : ℝ} (hs : 1/2 ≤ s) : ramp s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma ramp_mem (s : ℝ) : ramp s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma ramp_deriv {s : ℝ} (hs : s ∈ Ioo (-(1/2) : ℝ) (1/2)) :
    0 < deriv ramp s := by
  unfold ramp; rw [deriv_comp_add_const]
  exact transition_deriv ⟨by linarith [hs.1], by linarith [hs.2]⟩

end

/-- Speed of node twist (per full positive time) on Q side. -/
def twist (k : Bool) : ℝ := if k then 1 else 1/2

structure PageSuspension (k : Bool) (W : Manifold.Collars.OrientedManifold 3) where
  M : PageCharts
  f : ℂ × ℝ → W.X
  pos : ∀ {p}, p ∈ Pages.PlanarCurves.puncturedPlane 3 → ∀ t,
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst Manifold.Orientation.complexOrientation Manifold.Orientation.realOrientation) W.orientation f (p, t)
  inj : ∀ {p q}, p ∈ Pages.PlanarCurves.puncturedPlane 3 → q ∈ Pages.PlanarCurves.puncturedPlane 3 → ∀ {t u : ℝ}, |t-u| < 1 →
    f (p, t) = f (q, u) → p = q ∧ t = u
  shift_P : ∀ {z}, z ∈ twicePuncturedDisk → ‖z‖ ≤ radiusAtHeight false (-1) → ∀ t,
    f (M.map false z, t+1) = f (M.map false z, t)
  shift_Q : ∀ {z}, z ∈ twicePuncturedDisk → ‖z‖ ≤ radiusAtHeight true 1 → ∀ t,
    f (M.map true z, t+1) = f (M.map true (if k then z else -z), t)
  shift_seamChart : ∀ y {s : ℝ}, s ∈ Icc (-3 : ℝ) 3 → ∀ t,
    f (M.centralAnnulus (y, s), t+1) = f (M.centralAnnulus (spin (twist k * ramp s) * y, s), t)

namespace PageSuspension
variable {k : Bool} {W : Manifold.Collars.OrientedManifold 3} (S : PageSuspension k W) {t : ℝ}
  {z : ℂ}

/-- Chosen slab placement, with z-scaling 1/4. -/
def emb : Manifold.Collars.OrientedEmbedding (page 3).cylinder.inside W where
  f p := S.f (p.1.1, p.2.val / 4)
  preservesOrientation := by
    have p :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (fun t : ℝ => t / 4) :=
      Manifold.Orientation.positive_real (by fun_prop) (fun _ => by simp)
    rw [show (page 3).cylinder.inside.orientation = Manifold.Orientation.rightFirst
        (page 3).orientation
        Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _]
    exact Manifold.Orientation.positive_of fun x =>
      (((positive_val 3).prod (Manifold.Orientation.positive_band_val.comp p)).pointwise x).comp (S.pos x.1.2 _)
  inj := by
    intro p q e
    have h : |p.2.val / 4 - q.2.val / 4| < 1 := by
      have ⟨a, b⟩ := p.2.prop
      have ⟨c, d⟩ := q.2.prop
      rw [abs_lt]; constructor <;> linarith
    have ⟨a, b⟩ := S.inj p.1.2 q.1.2 h e
    exact Prod.ext (Subtype.ext a) (Subtype.ext (by linarith))

open Classical in

/-- Witness to the unit positive shift. -/
def turn (p : ℂ) : ℂ :=
  if h : ∃ q ∈ Pages.PlanarCurves.puncturedPlane 3, S.f (p, 1) = S.f (q, 0) then h.choose else p

private lemma turn_unique {p q} (hq : q ∈ Pages.PlanarCurves.puncturedPlane 3)
    (h : ∀ t, S.f (p, t+1) = S.f (q, t)) : S.turn p = q := by
  have a : S.f (p,1) = S.f (q,0) := by simpa using h 0

  have g : ∃ r ∈ Pages.PlanarCurves.puncturedPlane 3, S.f (p, 1) = S.f (r, 0) := ⟨_, hq, a⟩
  rw [turn, dite_eq_left g]
  exact (S.inj g.choose_spec.1 hq (by norm_num) (g.choose_spec.2.symm.trans a)).1

lemma turn_P (hz : z ∈ twicePuncturedDisk) (l : ‖z‖ ≤ radiusAtHeight false (-1)) :
    S.turn (S.M.map false z) = S.M.map false z :=
  S.turn_unique (S.M.sub _ hz) (S.shift_P hz l)

private lemma twicePuncturedDisk_turn (k : Bool) (hz : z ∈ twicePuncturedDisk) :
    (if k then z else -z) ∈ twicePuncturedDisk := by
  rcases k with _|_
  · change -z ∈ twicePuncturedDisk
    exact ⟨by simpa using hz.1,
      fun e => hz.2.2 (neg_injective e),
      fun e => hz.2.1 (neg_eq_iff_eq_neg.mp e)⟩
  · exact hz

private lemma norm_turn (k : Bool) (z : ℂ) : ‖(if k then z else -z)‖ = ‖z‖ := by
  cases k <;> simp

lemma turn_Q (hz : z ∈ twicePuncturedDisk) (l : ‖z‖ ≤ radiusAtHeight true 1) :
    S.turn (S.M.map true z) = S.M.map true (if k then z else -z) :=
  S.turn_unique (S.M.sub _ (twicePuncturedDisk_turn k hz)) (S.shift_Q hz l)

private lemma big {s : ℝ} (h : s ∈ Icc (-3 : ℝ) 3) : s ∈ Icc (-4 : ℝ) 4 :=
  Icc_subset_Icc (by norm_num) (by norm_num) h

lemma turn_seamChart (y : Circle) {s : ℝ} (hs : s ∈ Icc (-3 : ℝ) 3) :
    S.turn (S.M.centralAnnulus (y, s)) = S.M.centralAnnulus (spin (twist k * ramp s) * y, s) :=
  S.turn_unique (S.M.centralAnnulus_mem _ (big hs)) (S.shift_seamChart y hs)

private lemma page_induction {P : ℂ → Prop} {p} (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3)
    (a : ∀ z ∈ twicePuncturedDisk, ‖z‖ ≤ radiusAtHeight false (-1) →
      S.M.height (S.M.map false z) < -1 → P (S.M.map false z))
    (b : ∀ z ∈ twicePuncturedDisk, ‖z‖ ≤ radiusAtHeight true 1 →
      1 < S.M.height (S.M.map true z) → P (S.M.map true z))
    (c : ∀ s ∈ Icc (-3 : ℝ) 3, s ∈ Ioo (-3 : ℝ) 3 → ∀ y, P (S.M.centralAnnulus (y, s))) : P p := by
  by_cases l : S.M.height p < -1
  · obtain ⟨z, hz, rfl⟩ := S.M.reach_p hp (by linarith)
    exact a z hz ((S.M.radiusAtHeight_test_p hz _).mpr l.le) l
  by_cases h : 1 < S.M.height p
  · obtain ⟨z, hz, rfl⟩ := S.M.reach_q hp (by linarith)
    exact b z hz ((S.M.radiusAtHeight_test_q hz (by norm_num)).mpr h.le) h
  have m : S.M.height p ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
  obtain ⟨y, e⟩ := S.M.centralAnnulus_reach hp (big (Ioo_subset_Icc_self m))
  rw [←e]
  exact c _ (Ioo_subset_Icc_self m) m _

lemma shift {p} (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) (t) :
    S.f (p, t+1) = S.f (S.turn p, t) := by
  refine S.page_induction (P := fun p => S.f (p, t+1) = S.f (S.turn p, t)) hp ?_ ?_ ?_
  · intro z hz l _
    rw [S.turn_P hz l]; exact S.shift_P hz l t
  · intro z hz l _
    rw [S.turn_Q hz l]; exact S.shift_Q hz l t
  · intro s hs _ y
    rw [S.turn_seamChart y hs]; exact S.shift_seamChart y hs t

lemma turn_mem {p} (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) :
    S.turn p ∈ Pages.PlanarCurves.puncturedPlane 3 := by
  refine S.page_induction (P := fun p => S.turn p ∈ Pages.PlanarCurves.puncturedPlane 3) hp ?_ ?_ ?_
  · intro z hz l _
    rw [S.turn_P hz l]; exact S.M.sub _ hz
  · intro z hz l _
    rw [S.turn_Q hz l]; exact S.M.sub _ (twicePuncturedDisk_turn k hz)
  · intro s hs _ y
    rw [S.turn_seamChart y hs]; exact S.M.centralAnnulus_mem _ (big hs)

lemma bij :
    BijOn S.turn (Pages.PlanarCurves.puncturedPlane 3) (Pages.PlanarCurves.puncturedPlane 3) := by
  refine ⟨fun _ hp => S.turn_mem hp, ?_, ?_⟩
  · intro p hp q hq e
    have f : S.f (p,0+1) = S.f (q,0+1) := by rw [S.shift hp,S.shift hq,e]
    exact (S.inj hp hq (by norm_num) f).1
  intro p hp
  refine S.page_induction (P := fun p => p ∈ S.turn '' Pages.PlanarCurves.puncturedPlane 3) hp ?_ ?_
    ?_
  · exact fun z hz l _ => ⟨_, S.M.sub _ hz, S.turn_P hz l⟩
  · intro z hz l _
    refine ⟨_, S.M.sub true (twicePuncturedDisk_turn k hz), ?_⟩
    rw [S.turn_Q (twicePuncturedDisk_turn k hz) (by rwa [norm_turn])]
    split <;> simp
  · intro s hs _ y
    refine ⟨_, S.M.centralAnnulus_mem ((spin (twist k * ramp s))⁻¹ * y) (big hs), ?_⟩
    rw [S.turn_seamChart _ hs, mul_inv_cancel_left]

lemma turn_fixed {p} (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) (h : S.M.height p ≤ -1) :
    S.turn p = p := by
  obtain ⟨z, hz, rfl⟩ := S.M.reach_p hp (by linarith)
  exact S.turn_P hz ((S.M.radiusAtHeight_test_p hz _).mpr h)

lemma turn_pos {p} (hp : p ∈ Pages.PlanarCurves.puncturedPlane 3) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      Manifold.Orientation.complexOrientation S.turn p := by
  refine S.page_induction (P := Manifold.Orientation.PreservesOrientationAt
      Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation S.turn) hp ?_
    ?_ ?_
  · intro z hz _ l
    refine ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.complexOrientation).pointwise _).germ ?_
    have k := S.M.sub false hz
    filter_upwards [(open_puncturedPlane _).mem_nhds k,
      (S.M.height_continuous k).eventually (gt_mem_nhds l)] with q hq h
    exact (S.turn_fixed hq (le_of_lt h)).symm
  · intro z hz _ l
    have r :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
          Manifold.Orientation.complexOrientation (fun w : ℂ => if k then w else -w) := by
      cases k
      · simpa using Manifold.Orientation.positive_complex_mul (by norm_num : (-1 : ℂ) ≠ 0)
      · exact Manifold.Orientation.PreservesOrientation.identity _
    refine (S.M.oriented true hz).of_comp_right
      (((r.pointwise z).comp (S.M.oriented true (twicePuncturedDisk_turn k hz))).germ ?_)
    have h := (S.M.height_continuous (S.M.sub true hz)).comp
      (LocalDiffeoAt.continuous (S.M.oriented true hz).regular)
    filter_upwards [twicePuncturedDisk_open.mem_nhds hz, h.eventually (lt_mem_nhds l)] with w hw h
    exact (S.turn_Q hw ((S.M.radiusAtHeight_test_q hw (by norm_num)).mpr (le_of_lt h))).symm
  · intro s hs is y
    have a : SmoothAt R R (fun s : ℝ => twist k * ramp s) s :=
      smoothAt_of_global (A := R) (B := R) (f := fun s : ℝ => twist k * ramp s) (contDiff_const.mul ramp_smooth).contMDiff s
    have b : SmoothAt (smoothCircle.prod R) smoothCircle
        (fun q : Circle × ℝ => spin (twist k * ramp q.2) * q.1) (y, s) :=
      ((a.comp (x := (y, s)) (f := Prod.snd) (A := smoothCircle.prod R) smoothAt_snd).wrap).mulCirc smoothAt_fst
    have r :=
      (Manifold.Orientation.positiveAt_skew_left b ((Manifold.Orientation.positive_rotation
              (spin (twist k * ramp s))).pointwise y)
      ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation).pointwise s)).neg
    refine (S.M.centralAnnulus_oriented y (big hs)).of_comp_right
      ((r.comp (S.M.centralAnnulus_oriented _ (big hs))).germ ?_)
    have nh : ∀ᶠ q : Circle × ℝ in 𝓝 (y, s), q.2 ∈ Ioo (-3 : ℝ) 3 :=
      continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds is)
    filter_upwards [nh] with q hq
    exact (S.turn_seamChart _ (Ioo_subset_Icc_self hq)).symm

end PageSuspension
end PageFibration

end

end OAI.Geometry.ExoticSphere
