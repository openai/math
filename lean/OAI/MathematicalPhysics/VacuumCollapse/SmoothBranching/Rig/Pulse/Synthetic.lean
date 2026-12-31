module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Raw

/-!
# Operators in pulse frames

Using coframes `S`, with tensor slots measured in the corresponding frame:
* `Lin`, `Quad` — linear and quadratic reduced errors.
* `Op` — full error, retaining the gauge fixed by the background.
* `Gauge` — gauge covector.

The background need not be exact. We exclude its own error from `Op`.

`Anchored` relates these coordinates to a general chart (in particular, to
the physical operators). `Warp` is between two charts with coframes, so
the change of slots is a spatial rotation (or reflection). Both are germ
hypotheses. We use such changes to go between cone and plane coordinates,
to rescale, and to rotate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Render Cyl _root_.Matrix _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10

abbrev Co := X → M

def ground (S : Co) : Fabric :=
  fun x => bg (S x)

def up (S : Co) : VField :=
  fun x => vert (S x)

def dress (S : Co) (f : Fabric) : Fabric :=
  fun x => action (S x) *ᵥ f x

def Lin (S : Co) (f : Fabric) : Fabric :=
  fun x => decode (S x) *ᵥ (rawLin (ground S) (dress S f) x +
    rawFix (ground S) (up S) (dress S f) x)

def Quad (S : Co) (f : Fabric) : Fabric :=
  fun x => decode (S x) *ᵥ rawQuad (ground S) (dress S f) x

def Op (S : Co) (f : Fabric) : Fabric :=
  fun x => decode (S x) *ᵥ (rawEin (ground S + dress S f) x - rawEin (ground S) x +
    rawFix (ground S) (up S) (dress S f) x)

def Gauge (S : Co) (f : Fabric) : VField :=
  fun x => (S x)⁻¹ᵀ *ᵥ rawC (ground S) (up S) (dress S f) x

/-- Convenient regularity at a point for operator identities. -/
structure Sound (S : Co) (x : X) : Prop where
  cd : ContDiffAt ℝ 3 S x
  det : (S x).det ≠ 0

/-- Nonsingularity of the perturbed metric, in frame slots. -/
def PlaysHere (h : H) : Prop := (mat (mink + h)).det ≠ 0

variable {S T R L : Co} {φ Y : VField} {g h f : Fabric} {a : ℝ} {x : X} {n : ℕ∞ω}

lemma dress_cd (hs : ContDiffAt ℝ n S x) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (dress S f) x :=
  (action_cd hs).matrix_mulVec hf

lemma Sound.nhds (hs : Sound S x) : ∀ᶠ z in 𝓝 x, Sound S z := by
  filter_upwards [hs.cd.eventually (by decide),
    hs.cd.continuousAt.matrix_det.eventually_ne hs.det] with y hc hd using ⟨hc,hd⟩

lemma Sound.two (hs : Sound S x) : ContDiffAt ℝ 2 S x :=
  hs.cd.of_le (by decide)

lemma Sound.g_cd (hs : Sound S x) : ContDiffAt ℝ 3 (ground S) x :=
  smooth_bg hs.cd

lemma Sound.up_cd (hs : Sound S x) : ContDiffAt ℝ 3 (up S) x :=
  smooth_vert hs.cd hs.det

lemma Sound.ready (hs : Sound S x) : ReadyRaw (ground S) (up S) x where
  cd := hs.g_cd.of_le (by decide)
  cdY := hs.up_cd.of_le (by decide)
  lor := lorentz_bg hs.det
  time := (bil_vert hs.det).trans_lt neg_one_lt_zero

lemma Sound.total (hs : Sound S x) (hp : PlaysHere (f x)) :
    (mat (ground S x + dress S f x)).det ≠ 0 := by
  rw [ground,dress,bg,← mulVec_add,action_eq]
  exact det_ne_mat_pullMat hs.det hp

lemma dress_smul (S : Co) (a : ℝ) (f : Fabric) : dress S (a • f) = a • dress S f :=
  funext fun y => mulVec_smul _ a (f y)

lemma dress_add (S : Co) (f h : Fabric) : dress S (f+h) = dress S f + dress S h :=
  funext fun _ => mulVec_add ..

structure Anchor (g : Fabric) (Y : VField) (a : ℝ) (φ : VField) (L S : Co) (x : X) : Prop where
  det : (L x).det ≠ 0
  pull : pull (mat (g (φ x))) (L x) = eta 4
  pole : L x *ᵥ e₀ = Y (φ x)
  map : L x * S x = a • jacmat φ x

structure Anchored (g : Fabric) (Y : VField) (a : ℝ) (φ : VField) (L S : Co) (x : X) : Prop where
  switch : Switch a φ x
  near : ∀ᶠ z in 𝓝 x, Anchor g Y a φ L S z

def Matches (φ : VField) (L : Co) (x : X) (f h : Fabric) : Prop :=
  ∀ᶠ z in 𝓝 x, f z = action (L z) *ᵥ h (φ z)

namespace Anchored

variable (ha : Anchored g Y a φ L S x)
include ha

lemma here : Anchor g Y a φ L S x := ha.near.self_of_nhds

lemma nhds : ∀ᶠ z in 𝓝 x, Anchored g Y a φ L S z := by
  filter_upwards [ha.switch.nhds,eventually_eventually_nhds.mpr ha.near]
    with z hs h using ⟨hs,h⟩

lemma sdet : (S x).det ≠ 0 := by
  apply right_ne_zero_of_mul (a := (L x).det)
  rw [← det_mul,ha.here.map,det_smul]
  exact mul_ne_zero (pow_ne_zero _ ha.switch.ne) ha.switch.det

lemma pull_dress (hm : Matches φ L x f h) : Pull a φ x (dress S f) h := by
  filter_upwards [ha.near,hm] with z he hm
  rw [dress, hm, mulVec_mulVec, ← action_mul, he.map, action_smul, smul_mulVec]
  rfl

lemma pull_ground : Pull a φ x (ground S) g :=
  ha.pull_dress (f := fun _ => mink) (ha.near.mono fun _ he => (action_frame he.pull).symm)

lemma jac : jacmat φ x = a⁻¹ • (L x * S x) := by
  rw [ha.here.map,inv_smul_smul₀ ha.switch.ne]

lemma pins : Pins φ x (up S) Y := by
  filter_upwards [ha.nhds] with z ha
  refine ⟨a⁻¹, inv_ne_zero ha.switch.ne, ?_⟩
  rw [ha.jac,smul_mulVec,← mulVec_mulVec,up,mul_vert ha.sdet,ha.here.pole]

lemma transfer :
    decode (S x) * weigh (jacmat φ x) = (a^2)⁻¹ • decode (L x)⁻¹ := by
  rw [ha.jac,weigh_smul (inv_ne_zero ha.switch.ne),inv_pow,weigh_mul,Matrix.mul_smul,
    decode,mul_assoc,← mul_assoc (weigh _),← weigh_mul,mul_inv_mat ha.sdet,weigh_one,
    one_mul,decode,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.here.det)]

lemma gauge_transfer :
    (S x)⁻¹ᵀ * (jacmat φ x)ᵀ = a⁻¹ • (L x)ᵀ := by
  rw [ha.jac,transpose_smul,Matrix.mul_smul, ← transpose_mul,mul_assoc,mul_inv_mat ha.sdet,
    mul_one]

variable [CovarianceAPI] (hm : Matches φ L x f h)
  (hr : ReadyRaw g Y (φ x)) (hh : ContDiffAt ℝ 2 h (φ x))
include hm hr hh

lemma lin :
    Lin S f x = (a^2)⁻¹ • (decode (L x)⁻¹ *ᵥ (rawLin g h (φ x) + rawFix g Y h (φ x))) := by
  rw [Lin,(raw_variation_pull ha.switch ha.pull_ground (ha.pull_dress hm) hr.cd hh hr.det).1,
    rawFix_pull ha.switch ha.pull_ground (ha.pull_dress hm) ha.pins hr hh,← mulVec_add,
    mulVec_mulVec,ha.transfer,smul_mulVec]

lemma quad :
    Quad S f x = (a^2)⁻¹ • (decode (L x)⁻¹ *ᵥ rawQuad g h (φ x)) := by
  rw [Quad,(raw_variation_pull ha.switch ha.pull_ground (ha.pull_dress hm) hr.cd hh hr.det).2,
    mulVec_mulVec,ha.transfer,smul_mulVec]

lemma op (hd : (mat (g (φ x) + h (φ x))).det ≠ 0) :
    Op S f x = (a^2)⁻¹ • (decode (L x)⁻¹ *ᵥ
      (rawEin (g+h) (φ x) - rawEin g (φ x) + rawFix g Y h (φ x))) := by
  rw [Op,rawEin_pull ha.switch (ha.pull_ground.add (ha.pull_dress hm)) (hr.cd.add hh) hd,
    rawEin_pull ha.switch ha.pull_ground hr.cd hr.det,
    rawFix_pull ha.switch ha.pull_ground (ha.pull_dress hm) ha.pins hr hh,← mulVec_sub,
    ← mulVec_add, mulVec_mulVec,ha.transfer,smul_mulVec]

lemma gauge :
    Gauge S f x = a⁻¹ • ((L x)ᵀ *ᵥ rawC g Y h (φ x)) := by
  rw [Gauge,rawC_pull ha.switch ha.pull_ground (ha.pull_dress hm) ha.pins hr hh,
    mulVec_mulVec,ha.gauge_transfer,smul_mulVec]

omit hm hr hh [CovarianceAPI] in
private lemma restore {u v : H} (c : ℝ) (he : u = (a^2)⁻¹ • (decode (L x)⁻¹ *ᵥ v)) :
    c^2 • v = (c*a)^2 • (encode (L x)⁻¹ *ᵥ u) := by
  rw [he, mulVec_smul,mulVec_mulVec,encode_decode (det_inv_ne ha.here.det),one_mulVec,
    mul_pow,mul_smul,smul_inv_smul₀ (pow_ne_zero _ ha.switch.ne)]

variable (hx : φ x ≠ 0)
include hx

lemma to_P :
    P g Y h (φ x) = (rad (φ x)*a)^2 • (encode (L x)⁻¹ *ᵥ Lin S f x) :=
  (physical_P hx hr hh).trans (ha.restore _ (ha.lin hm hr hh))

lemma to_quad :
    Pulse.quad g h (φ x) = (rad (φ x)*a)^2 • (encode (L x)⁻¹ *ᵥ Quad S f x) :=
  (physical_quad hx hr.det h).trans (ha.restore _ (ha.quad hm hr hh))

lemma to_F (hd : (mat (g (φ x) + h (φ x))).det ≠ 0) :
    F g Y h (φ x) = (rad (φ x)*a)^2 • (encode (L x)⁻¹ *ᵥ Op S f x) :=
  (physical_F hx hr hh).trans (ha.restore _ (ha.op hm hr hh hd))

lemma to_C :
    gaugeC (panel g Y) h (φ x) = (rad (φ x)*a) • ((L x)⁻¹ᵀ *ᵥ Gauge S f x) := by
  rw [physical_C hx hr hh,ha.gauge hm hr hh,mulVec_smul,mulVec_mulVec,
    ← transpose_mul,mul_inv_mat ha.here.det,transpose_one, one_mulVec,
    mul_smul, smul_inv_smul₀ ha.switch.ne]

end Anchored

structure Spatial (U : M) : Prop where
  det : U.det ≠ 0
  fixed : U *ᵥ e₀ = e₀
  mink : bg U = mink

namespace Spatial

variable {U : M}

lemma orth (h : Spatial U) : Uᵀ * U = 1 := by
  have hv : vert U = e₀ :=
    (EAlg.mv_inj h.det) ((mul_vert h.det).trans h.fixed.symm)
  have hp := plus_bg h.det
  rw [h.mink,hv,plus_mink,pull,mul_one] at hp
  exact hp.symm

lemma one : Spatial 1 := by
  constructor
  · rw [det_one]; exact one_ne_zero
  · rw [one_mulVec]
  · rw [bg,action_one,one_mulVec]

lemma turn : Spatial turn4 := by
  constructor
  · have h := congrArg Matrix.det turn4_orth
    rw [det_mul,det_one] at h
    exact right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  · exact turn4_time
  · rw [bg,action_mulVec,mat_mink,turn4_eta]; rfl

end Spatial

structure Warp (S T R : Co) (a : ℝ) (φ : VField) (x : X) : Prop where
  switch : Switch a φ x
  near : ∀ᶠ z in 𝓝 x, Spatial (R z) ∧ R z * S z = a • (T (φ z) * jacmat φ z)

def relFrame (T R : Co) (φ : VField) : Co :=
  fun x => (T (φ x))⁻¹ * R x

lemma rel_mul (ht : Sound T (φ x)) (R : Co) :
    T (φ x) * relFrame T R φ x = R x := by
  rw [relFrame,← mul_assoc,mul_inv_mat ht.det,one_mul]

lemma Matches.dressed (hm : Matches φ R x f h) (hs : ContinuousAt φ x)
    (ht : Sound T (φ x)) :
    Matches φ (relFrame T R φ) x f (dress T h) := by
  filter_upwards [hm,hs.eventually ht.nhds] with y hm ht
  rw [dress,mulVec_mulVec, ← action_mul,rel_mul ht,hm]

namespace Warp

variable (hw : Warp S T R a φ x)
include hw

lemma anchored (ht : Sound T (φ x)) :
    Anchored (ground T) (up T) a φ (relFrame T R φ) S x where
  switch := hw.switch
  near := by
    filter_upwards [hw.near,hw.switch.cd.continuousAt.eventually ht.nhds] with y hy ht
    constructor
    · rw [relFrame,det_mul]
      exact mul_ne_zero (det_inv_ne ht.det) hy.1.det
    · rw [← mat_action,ground, ← bg_mul,rel_mul ht,hy.1.mink,mat_mink]
    · rw [relFrame,← mulVec_mulVec,hy.1.fixed]; rfl
    · rw [relFrame,mul_assoc,hy.2, Matrix.mul_smul, ← mul_assoc,inv_mul_mat ht.det,one_mul]

lemma spatial : Spatial (R x) := hw.near.self_of_nhds.1

lemma decode_rel (ht : Sound T (φ x)) :
    decode (relFrame T R φ x)⁻¹ = action (R x) * decode (T (φ x)) := by
  rw [relFrame,Matrix.mul_inv_rev, inv_eq_left_inv hw.spatial.orth,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.det),
    decode_rotate,transpose_transpose]
  rw [transpose_transpose]
  exact mul_eq_one_comm.mp hw.spatial.orth

variable [CovarianceAPI] (hm : Matches φ R x f h) (ht : Sound T (φ x))
    (hh : ContDiffAt ℝ 2 h (φ x))
include hm ht hh

lemma lin :
    Lin S f x = (a^2)⁻¹ • (action (R x) *ᵥ Lin T h (φ x)) := by
  rw [(hw.anchored ht).lin (hm.dressed hw.switch.cd.continuousAt ht) ht.ready
    (dress_cd ht.two hh), hw.decode_rel ht, ← mulVec_mulVec]; rfl

lemma quad :
    Quad S f x = (a^2)⁻¹ • (action (R x) *ᵥ Quad T h (φ x)) := by
  rw [(hw.anchored ht).quad (hm.dressed hw.switch.cd.continuousAt ht) ht.ready
    (dress_cd ht.two hh), hw.decode_rel ht, ← mulVec_mulVec]; rfl

lemma op (hp : PlaysHere (h (φ x))) :
    Op S f x = (a^2)⁻¹ • (action (R x) *ᵥ Op T h (φ x)) := by
  rw [(hw.anchored ht).op (hm.dressed hw.switch.cd.continuousAt ht) ht.ready
    (dress_cd ht.two hh) (ht.total hp), hw.decode_rel ht, ← mulVec_mulVec]; rfl

lemma gauge :
    Gauge S f x = a⁻¹ • ((R x)ᵀ *ᵥ Gauge T h (φ x)) := by
  rw [(hw.anchored ht).gauge (hm.dressed hw.switch.cd.continuousAt ht) ht.ready
    (dress_cd ht.two hh), relFrame, transpose_mul, ← mulVec_mulVec]; rfl

end Warp

/-! ### Rescaling -/

section

variable {c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
  (he : S =ᶠ[𝓝 x] (fun y => a • T (c • y)))
include ha hc he

lemma warp_rescale : Warp S T 1 (a/c) (fun y => c • y) x where
  switch := {
    ne := div_ne_zero ha hc
    cd := (contDiffAt_const (c := c)).smul contDiffAt_id
    det := by
      rw [jac_rescale,det_smul,det_one,mul_one]
      exact pow_ne_zero _ hc
  }
  near := by
    filter_upwards [he] with y he
    refine ⟨Spatial.one, ?_⟩
    rw [jac_rescale, Matrix.mul_smul,mul_one,smul_smul, div_mul_cancel₀ _ hc,Pi.one_apply,
      one_mul]
    exact he

variable [CovarianceAPI] (hm : f =ᶠ[𝓝 x] (fun y => h (c • y))) (ht : Sound T (c • x))
    (hh : ContDiffAt ℝ 2 h (c • x))
include hm ht hh

lemma lin_rescale :
    Lin S f x = (c/a)^2 • Lin T h (c • x) := by
  rw [(warp_rescale ha hc he).lin _ ht hh, Pi.one_apply, action_one, one_mulVec,
    ← inv_pow,inv_div]
  simpa only [Matches,Pi.one_apply,action_one,one_mulVec, EventuallyEq] using hm

lemma Quad_rescale :
    Quad S f x = (c/a)^2 • Quad T h (c • x) := by
  rw [(warp_rescale ha hc he).quad _ ht hh, Pi.one_apply, action_one, one_mulVec,
    ← inv_pow,inv_div]
  simpa only [Matches,Pi.one_apply,action_one,one_mulVec,EventuallyEq] using hm

lemma op_rescale (hp : PlaysHere (h (c • x))) :
    Op S f x = (c/a)^2 • Op T h (c • x) := by
  rw [(warp_rescale ha hc he).op _ ht hh hp, Pi.one_apply, action_one, one_mulVec,
    ← inv_pow,inv_div]
  simpa only [Matches,Pi.one_apply,action_one,one_mulVec,EventuallyEq] using hm

lemma gauge_rescale :
    Gauge S f x = (c/a) • Gauge T h (c • x) := by
  rw [(warp_rescale ha hc he).gauge _ ht hh, Pi.one_apply, transpose_one, one_mulVec,inv_div]
  simpa only [Matches,Pi.one_apply,action_one,one_mulVec,EventuallyEq] using hm

end

/-! ### Locality -/

section
variable {g' : Fabric} {Y' : VField}

lemma rawC_congr (hg : g =ᶠ[𝓝 x] g') (hy : Y =ᶠ[𝓝 x] Y') (hf : f =ᶠ[𝓝 x] h) :
    rawC g Y f x = rawC g' Y' h x := by
  have he : binder g Y f =ᶠ[𝓝 x] binder g' Y' h := by
    filter_upwards [hg,hy,hf] with z hg hy hf
    simp only [binder,hg,hy,hf]
  rw [rawC,rawC,j1_congr he,j1_congr hg,hg.eq_of_nhds,hy.eq_of_nhds]

lemma rawFix_congr (hg : g =ᶠ[𝓝 x] g') (hy : Y =ᶠ[𝓝 x] Y') (hf : f =ᶠ[𝓝 x] h) :
    rawFix g Y f x = rawFix g' Y' h x := by
  have he : rawC g Y f =ᶠ[𝓝 x] rawC g' Y' h := by
    filter_upwards [hg.eventuallyEq_nhds,hy.eventuallyEq_nhds,hf.eventuallyEq_nhds]
      with z hg hy hf using rawC_congr hg hy hf
  rw [rawFix,rawFix,rawZ,rawZ,j1_congr he,j1_congr hg,hg.eq_of_nhds,hy.eq_of_nhds]

end

lemma ground_congr (hs : S =ᶠ[𝓝 x] T) :
    ground S =ᶠ[𝓝 x] ground T :=
  hs.mono fun _ e => congrArg bg e

lemma up_congr (hs : S =ᶠ[𝓝 x] T) :
    up S =ᶠ[𝓝 x] up T :=
  hs.mono fun _ e => congrArg vert e

lemma dress_congr (hs : S =ᶠ[𝓝 x] T) (hf : f =ᶠ[𝓝 x] h) :
    dress S f =ᶠ[𝓝 x] dress T h := by
  filter_upwards [hs,hf] with z hs hf
  rw [dress,dress,hs,hf]

lemma lin_congr (hs : S =ᶠ[𝓝 x] T) (hf : f =ᶠ[𝓝 x] h) :
    Lin S f x = Lin T h x := by
  rw [Lin,Lin, rawFix_congr (ground_congr hs) (up_congr hs) (dress_congr hs hf),
    rawLin,rawLin,j2_congr (ground_congr hs),j2_congr (dress_congr hs hf), hs.eq_of_nhds]

lemma Quad_congr (hs : S =ᶠ[𝓝 x] T) (hf : f =ᶠ[𝓝 x] h) :
    Quad S f x = Quad T h x := by
  rw [Quad,Quad,rawQuad,rawQuad,j2_congr (ground_congr hs),j2_congr (dress_congr hs hf),
    hs.eq_of_nhds]

lemma op_congr (hs : S =ᶠ[𝓝 x] T) (hf : f =ᶠ[𝓝 x] h) :
    Op S f x = Op T h x := by
  simp only [Op, rawEin]
  rw [rawFix_congr (ground_congr hs) (up_congr hs) (dress_congr hs hf),
    j2_congr (ground_congr hs),
    j2_congr ((ground_congr hs).add (dress_congr hs hf)), hs.eq_of_nhds]

lemma gauge_congr (hs : S =ᶠ[𝓝 x] T) (hf : f =ᶠ[𝓝 x] h) :
    Gauge S f x = Gauge T h x := by
  rw [Gauge,Gauge, rawC_congr (ground_congr hs) (up_congr hs) (dress_congr hs hf),
    hs.eq_of_nhds]

/-! ### Linearity -/

lemma rawC_smul (g : Fabric) (Y : VField) (a : ℝ) (f : Fabric) :
    rawC g Y (a • f) = a • rawC g Y f := by
  have he : binder g Y (a • f) = a • binder g Y f := funext fun y =>
    mulVec_smul (B (g y) (Y y)) a (f y)
  funext x; rw [rawC, he, j1_smul, dvg_smul,mulVec_smul]; rfl

lemma killing_smul (G : Jet1 H) (a : ℝ) (v : Jet1 X) :
    killing G (a • v) = a • killing G v := by
  simp only [killing,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,mulVec_smul,
    smul_sub,Finset.smul_sum]

lemma rawFix_smul (g : Fabric) (Y : VField) (a : ℝ) (f : Fabric) :
    rawFix g Y (a • f) = a • rawFix g Y f := by
  funext x; rw [rawFix,rawZ,rawC_smul,j1_smul,killing_smul,mulVec_smul]; rfl

lemma lin_smul (S : Co) (a : ℝ) (f : Fabric) :
    Lin S (a • f) = a • Lin S f := by
  funext x
  rw [Lin, dress_smul,rawFix_smul,rawLin,j2_smul,map_smul,Pi.smul_apply,← smul_add,mulVec_smul]
  rfl

lemma gauge_smul (S : Co) (a : ℝ) (f : Fabric) :
    Gauge S (a • f) = a • Gauge S f := by
  funext x; rw [Gauge, dress_smul, rawC_smul,Pi.smul_apply,mulVec_smul]; rfl

lemma Quad_smul (S : Co) (a : ℝ) (f : Fabric) :
    Quad S (a • f) = a^2 • Quad S f := by
  funext x; rw [Quad, dress_smul, rawQuad,j2_smul,quadJet_smul,mulVec_smul]; rfl

lemma rawC_add (hr : ReadyRaw g Y x)
    (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) :
    rawC g Y (f+h) x = rawC g Y f x + rawC g Y h x := by
  have he : binder g Y (f+h) = binder g Y f + binder g Y h :=
    funext fun z => mulVec_add _ (f z) (h z)
  rw [rawC,he,j1_add ((hr.binder_cd hf).of_le (by decide))
    ((hr.binder_cd hh).of_le (by decide)),dvg_add,mulVec_add]; rfl

lemma killing_add (G : Jet1 H) (v w : Jet1 X) :
    killing G (v+w) = killing G v + killing G w := by
  simp only [killing,Prod.fst_add,Prod.snd_add,Pi.add_apply,mulVec_add,
    Finset.sum_add_distrib]
  abel

lemma rawFix_add (hr : ReadyRaw g Y x)
    (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) :
    rawFix g Y (f+h) x = rawFix g Y f x + rawFix g Y h x := by
  have he : rawC g Y (f+h) =ᶠ[𝓝 x] rawC g Y f + rawC g Y h := by
    filter_upwards [hr.nhds,hf.eventually (by decide),hh.eventually (by decide)]
      with y hr hf hh using rawC_add hr hf hh
  rw [rawFix,rawZ,j1_congr he,j1_add (hr.C_cd hf) (hr.C_cd hh),killing_add,mulVec_add]; rfl

lemma lin_add (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) :
    Lin S (f+h) x = Lin S f x + Lin S h x := by
  have hf := dress_cd hs.two hf
  have hh := dress_cd hs.two hh
  rw [Lin,dress_add,rawFix_add hs.ready hf hh,rawLin,j2_add hf hh,map_add,
    add_add_add_comm,mulVec_add]; rfl

lemma gauge_add (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) :
    Gauge S (f+h) x = Gauge S f x + Gauge S h x := by
  rw [Gauge,dress_add,rawC_add hs.ready (dress_cd hs.two hf) (dress_cd hs.two hh),mulVec_add]; rfl

lemma lin_zero (S : Co) : Lin S 0 = 0 := by simpa using lin_smul S 0 0

lemma Quad_zero (S : Co) : Quad S 0 = 0 := by simpa using Quad_smul S 0 0

lemma gauge_zero (S : Co) : Gauge S 0 = 0 := by simpa using gauge_smul S 0 0

lemma op_zero (S : Co) : Op S 0 = 0 := by
  have he : dress S 0 = 0 := by simpa using dress_smul S 0 0
  have hf : rawFix (ground S) (up S) 0 = 0 := by simpa using rawFix_smul (ground S) (up S) 0 0
  funext x
  simp only [Op,he,add_zero,sub_self,hf,Pi.zero_apply,mulVec_zero]

lemma sound_one (x : X) : Sound 1 x :=
  ⟨contDiffAt_const,by simp⟩

lemma ground_one : ground 1 = (fun _ => mink) := by
  funext x
  simp only [ground,bg,Pi.one_apply,action_one,one_mulVec]

lemma up_one : up 1 = (fun _ => e₀) := by
  funext x
  simp only [up,vert,Pi.one_apply,inv_one,one_mulVec]

lemma dress_one (f : Fabric) : dress 1 f = f := by
  funext x
  simp only [dress,Pi.one_apply,action_one,one_mulVec]

attribute [irreducible] Lin Op Quad Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
