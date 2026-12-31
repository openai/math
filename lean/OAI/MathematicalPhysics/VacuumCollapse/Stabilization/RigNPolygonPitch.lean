module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNPolygonDawn
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RigNPolygonDance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePlacement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

/-!
# Background and pitch of a polygon

We work in chamber coordinates, in which the echoes are shifts. The
placement basis and `Dance.Extra` give a periodic background suitable
for short sailing near the center.

We also need precise control of frequency gain on short legs (Nb5).
Normalize using the basis clock, here pulled to a field Z. Its
deformation on null vectors vanishes on axis, so frequency change
across a leg of size d near axis is O(d(distance-to-axis + d)).

Finally, we establish the coordinate and change-of-chart estimates
near the axis, including the restriction that any null chord between
such points must be short, and a lens bound for wick legs obtained
from the flight bounds.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Branching.Rig.Shop
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set Filter Matrix SmoothBranching.Cyl SmoothBranching.Bichar SmoothBranching.Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Station -/

class Console where
  table : Placement.Basis ℝ
  order : ℕ
  asym : ℕ
  cut : ℝ

section
open SmoothBranching.Extensions SmoothBranching.Rig.Shop.Extensions Stabilization
variable [Console]

export Console (table asym)

instance radio : Radio := ⟨gi ∘ table.g, Cyl.shift table.hall.period⟩

class Tuned : Prop where
  num : 12 ≤ Console.order
  keys : table.Good Console.order asym
  extra : Dance.Extra asym Console.cut table.g table.Y
  domain : table.K ∈ 𝓝 0

export Tuned (num keys extra domain)

def GoodKey (θ : ℝ) := table.K ∈ 𝓝 θ

lemma GoodKey.mem {θ} (h : GoodKey θ) : θ ∈ table.K := mem_of_mem_nhds h

omit [Console] in
lemma post_post (a b x) : post a (post b x) = post (b + a) x := by
  rw [post, post, add_assoc, ←tx_add, add_zero]; rfl

omit [Console] in
lemma post_echo {E : Type} {f : V 4 → E} {p}
    (h : ∀ x, f (post p x) = f x) (k : ℤ) (x) :
    f (post ((k : ℝ) * p) x) = f x := by
  have he : Function.Periodic (fun t => f (post t x)) p := fun a => by dsimp only; rw [←post_post, h]
  have hz : post 0 x = x := by simp [post]
  simpa only [zero_add, zsmul_eq_mul, hz] using he.zsmul k 0

section
variable [Tuned]

lemma zeroKey : GoodKey 0 := domain

lemma near_key {θ : Hy ℝ} (h : θ ↝ₛ 0) : Ev (GoodKey θ) :=
  h.mem (eventually_eventually_nhds.mpr domain)

lemma round (t) : IsRound (hub t) (tx 1 0) 0.0001 := extra.round t

namespace GoodKey

variable {θ : ℝ} (h : GoodKey θ)
include h

lemma m_echo (k x) : M θ (post (cycleShift k) x) = M θ x :=
  post_echo ((keys.reg _ h.mem).echo.back .i) k x

lemma shift (k) : Bichar.shift (cycleShift k) (M θ) = M θ :=
  funext (h.m_echo k)

lemma fabric : TendsCOn 12 (𝓝 θ) table.g (table.g θ) Cyl.X := by
  rw [←nhdsWithin_eq_nhds.mpr h]
  exact keys.g.of_le num θ h.mem

lemma clock : Clock Console.order table.hall.period (met (table.g θ)) (table.Y θ) :=
  keys.clock _ h.mem

lemma y_tends : TendsCOn 2 (𝓝 θ) table.Y (table.Y θ) Cyl.X := by
  rw [←nhdsWithin_eq_nhds.mpr h]
  exact keys.Y.of_le (show 2 ≤ _ from (by decide : 2 ≤ 12).trans num) θ h.mem

lemma m_tends (x) : TendsCAt 12 (𝓝 θ) M (M θ) x :=
  tendsCOn_back (by decide: (12 : ℕ∞ω) ≤ ∞) h.fabric .i x trivial

lemma m_tends2 (x) : TendsCAt 2 (𝓝 θ) M (M θ) x :=
  (h.m_tends x).of_le (by decide)

lemma base : Cyl.Base (table.g θ) := (keys.damped _ h.mem).base

lemma live : Cyl.Live (table.g θ) :=
  h.base.good.live (h.fabric.contDiffOn.of_le (by decide))

end GoodKey

instance : OnAir where
  loop_pos := Cyl.shift_pos (Int.natCast_pos.mpr keys.hall.pos)
  chart := by
    obtain ⟨E, i, j, k, z, f, hz, he, hf⟩ := extra.disk
    refine ⟨⟨E, fun u => gi (f u), z, hz, fun t => ?_, ?_⟩⟩
    · have cd : ContDiffAt ℝ 2 (fun y => gi (f y.1) y.2) (z 0, tx t 0) := by
        have hl : (2 : ℕ∞ω) ≤ ∞ := by decide
        have hs := contDiffAt_snd (𝕜 := ℝ) (n := 2) (p := (z 0, tx t (0 : V 3)))
        have h₁ := contDiffAt_fst.prodMk (hs.shopAt ((contDiff_place .i).of_le hl).contDiffAt)
        have h₂ := h₁.shopAt ((hf _ (place_ne .i _)).of_le (by decide))
        have h₃ := h₂.shopAt EAlg.mat.contDiff.contDiffAt
        have h₄ := hs.shopAt ((contDiff_frame .i).of_le hl).contDiffAt
        exact (h₄.matrix_transpose.matrix_mul h₃).matrix_mul h₄
      have hv : IsRound (gi (f (z 0)) (tx t 0)) (tx 1 0) 0.0001 := by
        rw [← show table.g 0 = f (z 0) from he.self_of_nhds]
        exact round t
      have hc := cd.continuousAt.tendsto
      refine ⟨cd, ?_⟩
      filter_upwards [hc.eventually_sliced hv.sliced (.of_forall (fun _ => back_symm ..)),
        (hc.matrix_elem 0 0).eventually (gt_mem_nhds hv.vertical)] with y hy hq using ⟨hy, hq⟩
    · filter_upwards [eventually_eventually_nhds.mpr domain, he] with θ hθ he
      intro k
      exact (GoodKey.shift hθ k).trans (congrArg gi he)

end

/-! ## Pulling back the clock -/

open Real (exp exp_neg exp_add exp_pos)

section
omit [Console]

def slice (x : V 4) := tx 0 (sp x)

lemma slice_ax (t) : slice (tx t 0) = 0 := by simp [slice]

lemma slice0 (x) : slice x 0 = 0 := rfl

def sliceL : V 4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp ((0 : V 4 →L[ℝ] ℝ).prod (spCLM 3))

lemma frame_in {x : V 4} (hx : x ∈ inside) (v) :
    frame .i x *ᵥ v = v - v 0 • slice x := by
  rw [inside_frame hx, slice, ←tx_smul, mul_zero]
  symm
  nth_rw 1 [←tx_sp v]
  rw [←tx_sub, sub_zero]

lemma inside_ax (t) : tx t 0 ∈ inside :=
  inside_117 (by rw [sp_tx, rad_zero]; norm_num)

lemma frame_axv (t v) : frame .i (tx t 0) *ᵥ v = v := by
  rw [frame_in (inside_ax t), slice_ax, smul_zero, sub_zero]

lemma frame_ax (t) : frame .i (tx t 0) = 1 :=
  Matrix.ext_of_mulVec_single fun i => by rw [frame_axv, one_mulVec]

lemma ph_ax (t) : ofI (tx t 0) = tx (qTime t) 0 := by
  rw [inside_place (inside_ax t), tx_zero, sp_tx, smul_zero]

lemma ph_in (x) : ofI x ∈ Cyl.X := place_ne .i _

lemma qNeg (t) : qTime t < 0 := neg_neg_of_pos (exp_pos _)

lemma dph_ax (t v) : fderiv ℝ ofI (tx t 0) v = exp (-t) • v := by
  have he := frame_axv t v
  rw [frame, scaleLog, tx_zero, Ch.sgn, neg_one_mul, neg_neg,
    Matrix.smul_mulVec, jacmat_mulVec] at he
  rw [exp_neg, eq_inv_smul_iff₀ (exp_pos _).ne']
  exact he

end

lemma m_ax (θ t) : M θ (tx t 0) = met (table.g θ) (ofI (tx t 0)) := by
  change pull _ (frame _ _) = _
  rw [frame_ax, pull_one]

def weight (θ : ℝ) (x : V 4) : V 4 :=
  exp (x 0) • table.Y θ (ofI x)

/-- Chamber clock. -/
def Z (θ : ℝ) (x : V 4) : V 4 :=
  weight θ x + weight θ x 0 • slice x

lemma z_ax (θ t) : Z θ (tx t 0) = exp t • table.Y θ (ofI (tx t 0)) := by
  rw [Z, slice_ax, smul_zero, add_zero]; rfl

lemma z_in {x} (hx : x ∈ inside) (θ) :
    exp (-(x 0)) • (frame .i x *ᵥ Z θ x) = table.Y θ (ofI x) := by
  rw [frame_in hx, Z, Pi.add_apply, Pi.smul_apply, slice0, smul_zero, add_zero,
    add_sub_cancel_right, weight, exp_neg, inv_smul_smul₀ (exp_pos _).ne']

namespace GoodKey

variable [Tuned] {θ : ℝ} (h : GoodKey θ)
include h

lemma weight_once (x) :
    weight θ (post (-Radio.loop) x) = weight θ x := by
  have hp : exp Radio.loop = (2 : ℝ) ^ (table.hall.period : ℤ) :=
    exp_shift _
  have he : table.Y θ (ofI (post (-Radio.loop) x)) =
      exp Radio.loop • table.Y θ (ofI x) := by
    change table.Y θ (place .i (x + tx (-Radio.loop) 0)) = _
    rw [place_shift, Ch.sgn, neg_one_mul, neg_neg, hp]
    exact h.clock.echo _ (ph_in _)
  rw [weight, post_time, he, smul_smul, ←exp_add, add_assoc, neg_add_cancel, add_zero, weight]

lemma z_echo (k x) : Z θ (post (cycleShift k) x) = Z θ x := by
  have hw := post_echo h.weight_once (-k) x
  rw [Int.cast_neg, neg_mul_neg] at hw
  rw [Z, slice, post_sp, cycleShift, hw]; rfl

lemma weight_tends (x) : TendsCAt 2 (𝓝 θ) weight (weight θ) x := by
  have h₁ := ((contDiff_ofI.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.tendsCAt).andThen
    (h.y_tends _ (ph_in x))
  have h₂ : ContDiffAt ℝ 2 (fun x : V 4 => exp (x 0)) x :=
    contDiffAt_id.shopTick.exp
  exact h₂.tendsCAt.smul h₁

lemma z_tends (x) : TendsCAt 2 (𝓝 θ) Z (Z θ) x :=
  (h.weight_tends x).add (((h.weight_tends x).apply 0).smul sliceL.contDiff.contDiffAt.tendsCAt)

end GoodKey

section
omit [Console]

def erect (G : Mat 4 4) : V 4 :=
  (Real.sqrt (-G 0 0))⁻¹ • Shop.up

lemma Plumb.hurdle {G} (h : Plumb G) : 0 < Real.sqrt (-G 0 0) :=
  Real.sqrt_pos.mpr (neg_pos.mpr h.vert)

lemma Plumb.erect_pos {G} (h : Plumb G) : 0 < erect G 0 := by
  rw [erect, Pi.smul_apply, up0, smul_eq_mul, mul_one]
  exact inv_pos.mpr h.hurdle

lemma Plumb.erect_unit {G} (h : Plumb G) : bil G (erect G) (erect G) = -1 := by
  rw [erect, bil_smul_left, bil_smul_right, Shop.up, bil_single, ←mul_assoc,
    ←sq, inv_pow, Real.sq_sqrt (neg_nonneg.mpr h.vert.le),
    inv_neg, neg_mul, inv_mul_cancel₀ h.vert.ne]

lemma Plumb.erect_pitch {G} (h : Plumb G) {p} (hp : p ≠ 0) :
    0 < wav G p ⬝ᵥ erect G := by
  rw [erect, dotProduct_smul, Shop.up, dotProduct_single, mul_one]
  exact mul_pos (inv_pos.mpr h.hurdle) (h.wav_pos hp)

lemma up_tx : Shop.up = tx 1 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [Shop.up]

lemma slice_split (x) : x = (x 0) • Shop.up + slice x := by
  rw [up_tx, ←tx_smul, mul_one, smul_zero, slice, ←tx_add, add_zero, zero_add, tx_sp]

end

lemma z_center [Tuned] (t) : Z 0 (tx t 0) = erect (hub t) := by
  rw [z_ax, hub, m_ax, ph_ax, extra.centered _ (qNeg _), erect, up_tx,
    ←tx_smul, ←tx_smul, qTime, neg_neg, mul_one, smul_zero, smul_zero,
    div_eq_mul_inv, ←mul_assoc, ←exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ## Vanishing Lie deformation -/

omit [Console] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.HasDerivAt.shopTick {z : ℝ → V 4} {t v} (h : HasDerivAt z v t) :
    HasDerivAt (fun r => z r 0) (v 0) t :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h

omit [Console] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.HasDerivAt.shopDf {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : ℝ → E} {t v} (h : HasDerivAt z v t) {f : E → F} {x}
    (df : DifferentiableAt ℝ f x) (he : z t = x := by rfl) :
    HasDerivAt (fun r => f (z r)) (fderiv ℝ f x v) t := by
  subst x; exact df.hasFDerivAt.comp_hasDerivAt t h

omit [Console] in
lemma curve (x v : V 4) : ∃ z : ℝ → V 4, z 0 = x ∧ HasDerivAt z v 0 :=
  ⟨fun r => x + r • v, by simp, by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x⟩

omit [Console] in
lemma dph {z : ℝ → V 4} {t v} (hz : HasDerivAt z v 0) (he : z 0 = tx t 0) :
    HasDerivAt (fun r => ofI (z r)) (exp (-t) • v) 0 := by
  rw [←dph_ax]; exact hz.shopDf (contDiff_ofI.differentiable (by simp) _) he

namespace GoodKey

variable [Tuned] {θ : ℝ} (h : GoodKey θ)
include h

lemma Dz (x) : DifferentiableAt ℝ (Z θ) x :=
  (h.z_tends x).contDiffAt.differentiableAt (by decide)

lemma Dz_ax (t v) : fderiv ℝ (Z θ) (tx t 0) v =
    v 0 • Z θ (tx t 0) + fderiv ℝ (table.Y θ) (ofI (tx t 0)) v
      + Z θ (tx t 0) 0 • slice v := by
  obtain ⟨z, he, hz⟩ := curve (tx t 0) v
  apply (hz.shopDf (h.Dz _) he).unique
  have hy := (h.y_tends _ (ph_in (tx t 0))).contDiffAt.differentiableAt (by decide)
  have hw := hz.shopTick.exp.smul ((dph hz he).shopDf hy (congrArg ofI he))
  have hs : HasDerivAt (fun r => slice (z r)) (slice v) 0 :=
    sliceL.hasFDerivAt.comp_hasDerivAt _ hz
  rw [he, tx_zero, map_smul, smul_smul, ←exp_add, add_neg_cancel, Real.exp_zero,
    one_smul, mul_comm, mul_smul] at hw
  change HasDerivAt (fun r => weight θ (z r)) _ 0 at hw
  have hd := hw.add (hw.shopTick.smul hs)
  rw [z_ax]
  rw [he, slice_ax, smul_zero] at hd
  rw [add_comm (v 0 • _)]
  rw [add_zero] at hd
  exact hd

lemma Dm_ax (t w) : bil (fderiv ℝ (M θ) (tx t 0) (Z θ (tx t 0))) w w =
    bil (fderiv ℝ (met (table.g θ)) (ofI (tx t 0)) (table.Y θ (ofI (tx t 0)))) w w
      - 2 * bil (M θ (tx t 0)) w (w 0 • slice (Z θ (tx t 0))) := by
  obtain ⟨z, he, hz⟩ := curve (tx t 0) (Z θ (tx t 0))
  have hm := hz.shopDf ((h.m_tends2 _).contDiffAt.differentiableAt (by decide)) he
  have hd := hm.bil (hasDerivAt_const _ w) (hasDerivAt_const _ w)
  rw [bil_zero_left, bil_zero_right, add_zero, add_zero] at hd
  apply hd.unique
  have hp := dph hz he
  rw [z_ax, exp_neg, inv_smul_smul₀ (exp_pos _).ne'] at hp
  have hg := hp.shopDf
    ((h.live _ (ph_in _)).cd.differentiableAt (by decide)) (congrArg ofI he)
  have hf : HasDerivAt (fun r => frame .i (z r) *ᵥ w)
      (-(w 0 • slice (Z θ (tx t 0)))) 0 := by
    have hs := ((sliceL.hasFDerivAt.comp_hasDerivAt _ hz).const_smul (w 0)).const_sub w
    apply hs.congr_of_eventuallyEq
    filter_upwards [hz.continuousAt.eventually (inside_open.mem_nhds (he.symm ▸ inside_ax t))]
      with r hr using frame_in hr _
  have hk := hg.bil hf hf
  rw [he, frame_axv, bil_comm (met_symm ..) (-_), bil_neg_right,
    ←m_ax, add_assoc, ←two_mul, mul_neg, ←sub_eq_add_neg] at hk
  exact hk.congr_of_eventuallyEq (.of_forall fun _ => bil_pull ..)

lemma lie (t) {w} (hw : bil (M θ (tx t 0)) w w = 0) :
    bil (fderiv ℝ (M θ) (tx t 0) (Z θ (tx t 0))) w w
      + 2 * bil (M θ (tx t 0)) w (fderiv ℝ (Z θ) (tx t 0) w) = 0 := by
  have he : ∀ y : V 4, bil (M θ (tx t 0)) w y =
      y 0 * bil (M θ (tx t 0)) w Shop.up + bil (M θ (tx t 0)) w (slice y) := fun y => by
    nth_rw 1 [slice_split y]; rw [bil_add_right, bil_smul_right]
  rw [h.Dm_ax, h.Dz_ax, bil_add_right, bil_add_right, bil_smul_right,
    bil_smul_right, bil_smul_right, he (Z _ _)]
  have hd := (h.clock.center _ (qNeg t)).2 w
  rw [←ph_ax, ←m_ax] at hd
  linear_combination hd hw + 2 * Z θ (tx t 0) 0 * hw - 2 * Z θ (tx t 0) 0 * (he w)

end GoodKey

/-! ## Frequency and rate -/

def pitch (θ : ℝ) (x : V 4) (p : V 3) : ℝ :=
  wav (M θ x) p ⬝ᵥ Z θ x

def rate (θ : ℝ) (x : V 4) (p : V 3) : ℝ :=
  let w := tang (M θ x) p
  aff (M θ x) p / 2 *
    (bil (fderiv ℝ (M θ) x (Z θ x)) w w + 2 * bil (M θ x) w (fderiv ℝ (Z θ) x w))

namespace GoodKey

variable [Tuned] {θ : ℝ} (h : GoodKey θ)
include h

lemma pitch_echo (k x p) : pitch θ (post (cycleShift k) x) p = pitch θ x p := by
  rw [pitch, h.m_echo, h.z_echo]; rfl

lemma rate_ax (t) {p} (hp : p ≠ 0) : rate θ (tx t 0) p = 0 := by
  have hm : Sliced (M θ (tx t 0)) := by
    rw [m_ax]; exact (h.live _ (ph_in _)).sliced
  unfold rate
  dsimp only
  rw [h.lie _ (tang_null hm hp), mul_zero]

lemma pitch_dt {s t e} (he : Lives (M θ) s e t) :
    HasDerivAt (fun r => pitch θ (tx r (ray (M θ) s e r).1) (ray (M θ) s e r).2)
      (rate θ (tx t (ray (M θ) s e t).1) (ray (M θ) s e t).2) t := by
  have hd := he.deriv_cov.dotProduct (he.base_deriv.shopDf (h.Dz _))
  unfold cov at hd
  rw [pushCov_dot he.finish.1 he.finish.2, wav_dot he.finish.1.sliced he.finish.2, hamVar] at hd
  unfold rate
  dsimp only
  convert! hd using 1
  ring

lemma rate_echo (k x p) : rate θ (post (cycleShift k) x) p = rate θ x p := by
  have hD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : V 4 → E} (he : ∀ y, f (post (cycleShift k) y) = f y) :
      fderiv ℝ f (post (cycleShift k) x) = fderiv ℝ f x := by
    rw [post, ←fderiv_comp_add_right]
    unfold post at he
    rw [funext he]
  rw [rate, h.m_echo, h.z_echo, hD (h.m_echo k), hD (h.z_echo k)]; rfl

lemma rate_tends {x p} (hm : Sliced (M θ x)) (hp : p ≠ 0) :
    TendsCAt 1 (𝓝 θ) (fun φ => Function.uncurry (rate φ)) (Function.uncurry (rate θ)) (x, p) := by
  have hs : TendsCAt 1 (𝓝 θ) (fun _ => Prod.fst) Prod.fst (x, p) :=
    contDiffAt_fst.tendsCAt
  have ht := hs.andThen ((h.m_tends2 x).of_le (by decide))
  have hz := hs.andThen ((h.z_tends x).of_le (by decide))
  have hD := hs.andThen ((h.m_tends2 x).fderiv_right le_rfl)
  have hd := hs.andThen ((h.z_tends x).fderiv_right le_rfl)
  have hc := ht.prodMk contDiffAt_snd.tendsCAt
  have hw := hc.post (cd_tang hm hp)
  have ha := hc.post ((cd_aff hm hp).div_const 2)
  have he (y : Mat 4 4 × V 4 × V 4) :
      ContDiffAt ℝ 1 (fun z => bil z.1 z.2.1 z.2.2) y :=
    contDiffAt_fst.bil contDiffAt_snd.fst contDiffAt_snd.snd
  have h₁ := ((hD.clm_apply hz).prodMk (hw.prodMk hw)).post (he _)
  have h₂ := (ht.prodMk (hw.prodMk (hd.clm_apply hw))).post (he _)
  have h₃ : TendsCAt 1 (𝓝 θ) (fun _ _ => (2 : ℝ)) (fun _ => 2) (x, p) :=
    contDiffAt_const.tendsCAt
  exact ha.mul (h₁.add (h₃.mul h₂))

lemma cont_z (x) : ContinuousAt (Function.uncurry Z) (θ, x) := by
  rw [ContinuousAt, nhds_prod_eq]
  exact (h.z_tends x).tendsto

lemma cont_m (x) : ContinuousAt (Function.uncurry M) (θ, x) := by
  rw [ContinuousAt, nhds_prod_eq]
  exact (h.m_tends2 x).tendsto

end GoodKey

/-! ## Estimates -/

section
omit [Console]

@[elab_without_expected_type]
lemma Close.tends {E F A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : Hy ℝ} {x y : Hy E} {a : E}
    {L : Filter A} {θ : Hy A} {f : A → E → F} {g : E → F}
    (h : x ≋[d] y) (hx : x ↝ₛ a) (hy : y ↝ₛ a) (hθ : Near L θ)
    (hf : TendsCAt 1 L f g a) : f θ x ≋[d] f θ y := by
  obtain ⟨R, hR, ha⟩ := hf.approximatesLinear zero_lt_one
  have hm := Metric.closedBall_mem_nhds a hR
  apply Close.trans (y := f θ y + fderiv ℝ g a (x - y)) _
    ((h.clm (fderiv ℝ g a)).like (.of_forall (by intro; rw [map_sub]; abel)))
  apply Close.tighten h.est
  filter_upwards [hx.mem hm, hy.mem hm, hθ.ev ha] with i hi hj he
  have hp := he _ hj _ hi
  rw [one_mul] at hp
  rwa [←sub_sub]

end

variable [Tuned] {θ d : Hy ℝ} {x y : Hy (V 4)} {p q : Hy (V 3)} {t : ℝ}

lemma Here.z (hx : Here x t) (hθ : θ ↝ₛ 0) : Z θ x ↝ₛ erect (hub t) := by
  obtain ⟨n, hx⟩ := hx
  rw [←z_center]
  apply ((hθ.prodMk hx).map_nhds (zeroKey.cont_z _)).congr
  filter_upwards [near_key hθ] with i hi
  change Z θ _ = _
  rw [←hi.z_echo n, post_neg_post]

lemma Central.z_close (hx : Central x) (hθ : θ ↝ₛ 0)
    (hd : d ≺ 1) (he : x ≋[d] y) : Z θ x ≋[d] Z θ y := by
  obtain ⟨t, n, hx⟩ := hx.here
  have hc := he.postV (-cycleShift n)
  apply (hc.tends hx (hc.near hx hd) hθ ((zeroKey.z_tends _).of_le (by decide))).congr
  · filter_upwards [near_key hθ] with i hi; rw [←hi.z_echo n, post_neg_post]
  · filter_upwards [near_key hθ] with i hi; rw [←hi.z_echo n, post_neg_post]

omit [Console] [Tuned] in
lemma pitch_map {G} (h : Sliced G) {p} (hp : p ≠ 0) (v) :
    ContDiffAt ℝ 1 (fun y => wav y.1.1 y.1.2 ⬝ᵥ y.2) ((G, p), v) :=
  ((contDiffAt_fst (p := ((G, p), v))).shopAt (cd_wav h hp)).dotProduct contDiffAt_snd

lemma Here.pitch {a} (hx : Here x t) (hθ : θ ↝ₛ 0) (hp : p ↝ₛ a) (ha : a ≠ 0) :
    pitch θ x p ↝ₛ wav (hub t) a ⬝ᵥ erect (hub t) :=
  (((hx.m_look hθ).prodMk hp).prodMk (hx.z hθ)).map_nhds
    (pitch_map (plumb t).sliced ha _).continuousAt

lemma Central.pitch_good (hx : Central x) (hθ : θ ↝ₛ 0) (hp : ‖p‖ ≐ 1) :
    pitch θ x p ≐ 1 ∧ Ev (0 < pitch θ x p) := by
  obtain ⟨t, hx⟩ := hx.here
  obtain ⟨a, hp, ha⟩ := near_app hp
  have hn := hx.pitch hθ hp ha
  have he := (plumb t).erect_pitch ha
  exact ⟨hn.shA he.ne', hn.ev_pos he⟩

lemma Central.pitch_close (hx : Central x) (hθ : θ ↝ₛ 0) (hp : ‖p‖ ≐ 1)
    (hd : d ≺ 1) (he : x ≋[d] y) (hq : p ≋[d] q) :
    pitch θ x p ≋[d] pitch θ y q := by
  obtain ⟨t, ht⟩ := hx.here
  obtain ⟨a, hp, ha⟩ := near_app hp
  have hc := ((hx.m_close hθ hd he .rfl).pair hq).pair (hx.z_close hθ hd he)
  have hn := ((ht.m_look hθ).prodMk hp).prodMk (ht.z hθ)
  exact hc.cd hn (hc.near hn hd) (pitch_map (plumb t).sliced ha _)

lemma Central.rate_bound (hx : Central x) (hθ : θ ↝ₛ 0) (hp : ‖p‖ ≐ 1) :
    rate θ x p ≲ ‖sp x‖ := by
  have hd : ‖sp x‖ ≺ 1 := near0.mp hx
  obtain ⟨a, hp, ha⟩ := near_app hp
  obtain ⟨t, n, hx⟩ := hx.here
  let y : Hy (V 4) := post (-cycleShift n) x
  have hc : y ≋[‖sp x‖] tx (y 0) 0 := by
    have hs : sp x ≋[‖sp x‖] 0 := Close.at_zero.mpr Bound.rfl
    apply ((Close.refl (y 0)).txV hs).congr _ (.of_forall (by intro; rfl))
    exact .of_forall (by intro; rw [← post_sp (-cycleShift n) x]; exact tx_sp y)
  have hu := hx.prodMk hp
  have hv := hc.pair (Close.refl p)
  have hg := hv.tends hu (hv.near hu hd) hθ (zeroKey.rate_tends (plumb t).sliced ha)
  refine (Bound.of_ev_eq ?_).trans hg.val
  filter_upwards [near_key hθ, hp.ev_ne (.const 0) ha] with i hi hn
  dsimp only [Function.uncurry, y]
  rw [hi.rate_ax _ hn, sub_zero, ←hi.rate_echo n (post _ _), post_neg_post]

def land (g : Met) (x : V 4) (d : ℝ) (p : V 3) : V 4 :=
  tx (x 0 + d) (fly g x d p).1

lemma GoodKey.pitch_step {θ} (h : GoodKey θ) {x d p} (hd : 0 < d) (hk : air (M θ) x d p) :
    ∃ e ∈ Icc 0 d, pitch θ (land (M θ) x d p) (fly (M θ) x d p).2 - pitch θ x p =
      d * rate θ (land (M θ) x e p) (fly (M θ) x e p).2 := by
  have hg (t : ℝ) (ht : t ∈ Icc 0 d) : HasDerivAt
      (fun e => pitch θ (land (M θ) x e p) (fly (M θ) x e p).2)
      (rate θ (land (M θ) x t p) (fly (M θ) x t p).2) t := by
    have hu : x 0 + t ∈ uIcc (x 0) (x 0 + d) :=
      Icc_subset_uIcc ⟨le_add_of_nonneg_right ht.1, by gcongr; exact ht.2⟩
    have hl := h.pitch_dt (Lives.sub hk hu)
    exact hl.comp_const_add (x 0) t
  obtain ⟨e, he, hp⟩ := exists_hasDerivAt_eq_slope _ _ hd
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  have hz : land (M θ) x 0 p = x := by rw [land, fly_zero, add_zero, tx_sp]
  rw [sub_zero, hz, fly_zero] at hp
  refine ⟨e, Ioo_subset_Icc_self he, ?_⟩
  rw [hp, mul_div_cancel₀ _ hd.ne']

namespace Ticket
open SmoothBranching.Rig.Shop.Ticket
variable (k : Ticket θ x d p)
include k

lemma land_close : land (M θ) x d p ≋[d] x := by
  have ht : x 0 + d ≋[d] x 0 :=
    Close.origin.like (.of_forall (by intro; abel))
  exact (ht.txV k.fly_close.fst).trans (.of_eq (.of_forall (tx_sp _)))

lemma land_center : Central (land (M θ) x d p) := by
  obtain ⟨t, ht⟩ := k.center.here
  exact (ht.close k.land_close.symm k.short.sh0).center

lemma land_weight : ‖(fly (M θ) x d p).2‖ ≐ 1 := by
  obtain ⟨a, hp, ha⟩ := near_app k.weight
  exact (k.fly_close.snd.symm.near hp k.short.sh0).shS ha

lemma pitch_stable (hd : Ev (0 < d)) :
    pitch θ (land (M θ) x d p) (fly (M θ) x d p).2
      ≋[d * (‖sp x‖+|d|)] pitch θ x p := by
  have he : Ev (∃ e ∈ Icc 0 d,
      pitch θ (land (M θ) x d p) (fly (M θ) x d p).2 - pitch θ x p =
        d * rate θ (land (M θ) x e p) (fly (M θ) x e p).2) := by
    filter_upwards [near_key k.tune, hd, k.flight] with i hi hj hk using hi.pitch_step hj hk
  obtain ⟨e, he⟩ := ev_exists.mp he
  have he' : e ≲ d := Bound.of_le (he.mono fun h => h.1.1) (he.mono fun h => h.1.2)
  have j : Ticket θ x e p :=
    {k with short := near_zero_iff.mpr (he'.trans_strict k.short.sh0)}
  rw [Close.real]
  apply (Bound.of_ev_eq (he.mono fun h => h.2)).trans
  apply Bound.rfl.mul
  apply (j.land_center.rate_bound k.tune j.land_weight).trans
  rw [←Close.at_zero]
  apply Close.trans (j.land_close.spV.mono (he'.trans (by ugrow [])))
  rw [Close.at_zero]
  ugrow []

end Ticket

end

/-! ## Near-axis coordinate conversions

Event distances in the chamber are comparable to relative distances
in the Cartesian chart. -/

open Real (exp exp_add exp_neg exp_pos)

def depth (x : V 4) := exp (-(x 0))

lemma depth_pos (x) : 0 < depth x := exp_pos _

lemma ofI_post (t x) : ofI (post t x) = exp (-t) • ofI x := by
  rw [←neg_one_mul t]
  exact place_shift .i _ _

section

variable {x y : Hy (V 4)} {d : Hy ℝ}

namespace Central
open SmoothBranching.Rig.Shop.Central

lemma close (hx : Central x) (he : x ≋[d] y) (hd : d ≺ 1) : Central y :=
  he.spV.near hx hd

lemma look (hx : Central x) : post (-(x 0)) x ↝ₛ 0 := by
  have h := (Near.const (0 : ℝ)).shTx hx
  have e (z) : tx 0 (sp z) = post (-(z 0)) z := by
    symm; rw [←tx_sp (post _ _), post_time, post_sp, add_neg_cancel]
  simpa using h.congr (.of_forall (e _))

lemma rad_sp (hx : Central x) : SmoothBranching.rad (sp x) ↝ₛ 0 := by
  simpa using Near.map_nhds hx continuous_rad.continuousAt

lemma in_inside (hx : Central x) : Ev (x ∈ inside) := by
  filter_upwards [hx.rad_sp.mem (Iic_mem_nhds (by norm_num : (0 : ℝ)<0.117))] with i hi using inside_117 hi

lemma ofI_look (hx : Central x) :
    (depth x)⁻¹ • ofI x ↝ₛ ofI 0 := by
  apply (hx.look.map_nhds contDiff_ofI.continuous.continuousAt).congr
  exact .of_forall (by intro; rw [ofI_post, depth, exp_neg, exp_neg, inv_inv])

lemma radius (hx : Central x) : rad (ofI x) ≐ depth x := by
  have hr := (hx.ofI_look.map_nhds continuous_rad.continuousAt).shA
    (rad_pos_iff.mpr (ph_in 0)).ne'
  have he : Ev (rad ((depth x)⁻¹ • ofI x) * depth x = rad (ofI x)) :=
    .of_forall (by
      intro
      rw [rad_smul, abs_of_pos (inv_pos.mpr (depth_pos _)), mul_right_comm,
        inv_mul_cancel₀ (depth_pos _).ne', one_mul])
  ugrow [hr, he]

lemma cabin (hx : Central x) {R : ℝ} (hR : 0 < R) : Ev (ofI x ∈ cavity R) := by
  filter_upwards [hx.in_inside, hx.rad_sp.mem (gt_mem_nhds hR)] with i hi hr
  rw [inside_place hi]
  refine ⟨qNeg _, ?_⟩
  rw [sp_tx, rad_smul, tx_zero, qTime, abs_neg, abs_of_pos (exp_pos _), mul_comm R]
  exact mul_lt_mul_of_pos_left hr (exp_pos _)

lemma ofI_close (hx : Central x) (he : x ≋[d] y) (hd : d ≺ 1) :
    ofI x ≋[depth x * d] ofI y := by
  have hc := he.postV (-(x 0))
  have hi := hc.cd hx.look (hc.near hx.look hd)
    (contDiff_ofI.contDiffAt.of_le (by decide))
  have hk (u v : V 4) : depth u • ofI (post (-(u 0)) v) = ofI v := by
    rw [ofI_post, smul_smul, depth, ←exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  exact (hi.scale (Bound.refl (depth x))).congr (.of_forall (hk ..)) (.of_forall (hk ..))

lemma inv_close {z : Hy (V 4)} (hx : Central x) (he : ofI x ≋[depth x * d] z)
    (hd : d ≺ 1) : x ≋[d] toI z ∧ Ev (ofI (toI z) = z) := by
  have hk : (depth x)⁻¹ • ofI x ≋[d] (depth x)⁻¹ • z :=
    (he.scale Bound.rfl).mono (Bound.of_ev_eq (.of_forall (inv_mul_cancel_left₀ (depth_pos _).ne' _)))
  have hn := hk.near hx.ofI_look hd
  have hg (u v : V 4) (hv : (depth u)⁻¹ • v ∈ domI) :
      post (u 0) (toI ((depth u)⁻¹ • v)) = toI v ∧ ofI (toI v) = v := by
    have h : ofI (post (u 0) (toI ((depth u)⁻¹ • v))) = v := by
      rw [ofI_post, ofI_toI hv, ← show depth u = exp (-(u 0)) from rfl, smul_inv_smul₀ (depth_pos u).ne']
    have e := congrArg toI h
    rw [toI_ofI] at e
    exact ⟨e, by rwa [←e]⟩
  have ho := isOpen_domI.mem_nhds (ofI_mem 0)
  constructor
  · have hi := hk.cd hx.ofI_look hn ((contDiffAt_toI (ofI_mem 0)).of_le (by decide))
    apply (hi.postV (x 0)).congr
    · filter_upwards [hx.ofI_look.mem ho] with i hi; rw [(hg _ _ hi).1, toI_ofI]
    · filter_upwards [hn.mem ho] with i hi using (hg _ _ hi).1
  · filter_upwards [hn.mem ho] with i hi using (hg _ _ hi).2

lemma around {z : Hy (V 4)} (hx : Central x)
    (hz : Ev (Around d (ofI x) z)) (hd : d ≺ 1) :
    x ≋[d] toI z ∧ Ev (ofI (toI z) = z) := by
  have he : z ≋[d * rad (ofI x)] ofI x := Close.tighten Bound.rfl hz
  exact hx.inv_close (he.symm.mono (by ugrow [hx.radius])) hd

end Central
end

/-! ## Chords

Null links within the inner chamber chart. A chord with both ends near
axis is short; here we use the basis and the physical/chamber
change of coordinates. -/

def Hit (g : Met) (U : Set (V 4)) (x : V 4) (p : V 3) (y : V 4) : Prop :=
  Through g U (x 0) (sp x, p) (y 0) ∧ (ray g (x 0) (sp x, p) (y 0)).1 = sp y

def Chord (g : Met) (x y : V 4) : Prop :=
  x 0 ≤ y 0 ∧ ∃ p, Hit g inside x p y

lemma Chord.link {g x y} (h : Chord g x y) : Link g x y :=
  ⟨h.1, h.2.imp fun _ hp => ⟨hp.1.lives, hp.2⟩⟩

namespace Hit

variable {g : Met} {U W : Set (V 4)} {x y : V 4} {p : V 3}
variable (h : Hit g U x p y)
include h

lemma start : x ∈ U := by simpa using h.1.start

lemma finish : y ∈ U := by simpa only [h.2, tx_sp] using h.1.finish

lemma nz : p ≠ 0 := h.1.lives.start.2

lemma mono (hW : U ⊆ W) : Hit g W x p y := ⟨h.1.mono hW, h.2⟩

lemma uniq {z : V 4} (h' : Hit g W x p z) (he : y 0 = z 0) : y = z := by
  have ha := h.2
  rw [he, h'.2] at ha
  exact (tx_sp y).symm.trans ((congr (congrArg tx he) ha.symm).trans (tx_sp z))

lemma smul {r : ℝ} (hr : 0 < r) : Hit g U x (r • p) y := by
  unfold Hit
  rw [show (sp x, r • p) = rescale r (sp x, p) from rfl,
    through_rescale hr, ray_rescale hr]
  exact h

lemma rev : Hit g U y (ray g (x 0) (sp x, p) (y 0)).2 x := by
  rw [Hit, ←h.2]
  exact ⟨h.1.rev, congrArg Prod.fst h.1.lives.back⟩

end Hit

lemma chord_shift (t g x y) :
    Chord (Bichar.shift t g) x y ↔ Chord g (post t x) (post t y) := by
  have he (z) : z ∈ inside ↔ z + tx t 0 ∈ inside := by
    simp only [inside, mem_ofPred, sp_add, sp_tx, add_zero]
  simp only [Chord, Hit, through_shift t he, ray_shift, post_time, post_sp, add_le_add_iff_right]

lemma Hit.phys [ChangeAPI] {g : Fabric} (hg : Cyl.Live g) {x y p}
    (h : Hit (gi g) inside x p y) :
    Hit (met g) (ofI '' inside) (ofI x) p (ofI y) := by
  have hw : Hit (met g) (ofI '' inside) (ofI x) (exp (x 0) • p) (ofI y) := by
    rw [Hit, inside_place h.start, inside_place h.finish, tx_zero, tx_zero, sp_tx, sp_tx,
      show (exp (-(x 0)) • sp x, exp (x 0) • p) = resize (x 0) (sp x, p) from rfl]
    refine ⟨(through_resize hg Subset.rfl).mpr h.1, ?_⟩
    rw [ray_resize hg Subset.rfl h.1, resize, h.2]
  have hi := hw.smul (inv_pos.mpr (exp_pos (x 0)))
  rwa [inv_smul_smul₀ (exp_pos _).ne'] at hi

lemma ofI_image_sub : ofI '' inside ⊆ Cyl.X := by
  rintro _ ⟨x, _, rfl⟩; exact ph_in _

variable [Console] [Tuned]

def Phys (θ : ℝ) := met (table.g θ)

lemma GoodKey.ph_hit [ChangeAPI] {θ x y p} (h : GoodKey θ)
    (hk : Hit (M θ) inside x p y) :
    Hit (Phys θ) Cyl.X (ofI x) p (ofI y) :=
  (hk.phys h.live).mono ofI_image_sub

lemma GoodKey.chord_loop {θ} (h : GoodKey θ) (k x y) :
    Chord (M θ) (post (cycleShift k) x) (post (cycleShift k) y) ↔ Chord (M θ) x y := by
  rw [←chord_shift, h.shift]

variable {θ d : Hy ℝ} {x y : Hy (V 4)} {p : Hy (V 3)}

omit [Console] [Tuned] in
lemma ph_time {x : V 4} (hx : x ∈ inside) :
    ofI x 0 = qTime (x 0) := by rw [inside_place hx, tx_zero]

lemma phys_short (hθ : θ ↝ₛ 0) (hx : Central x) (hy : Central y)
    (he : Ev (Hit (Phys θ) Cyl.X (ofI x) p (ofI y))) : lag x y ↝ₛ 0 := by
  let b : Hy ℝ := ((ofI x 0) - (ofI y 0)) / rad (ofI x)
  have hb : b ↝ₛ 0 := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR, h⟩ := keys.short (ε / 2) (half_pos hε)
    filter_upwards [near_key hθ, hx.cabin hR, hy.cabin hR, he] with i hi hc hd hk
    have hp := h θ hi.mem _ hc _ _ hk.1
    unfold Phys at hk
    rw [Flight.pos, hk.2, tx_sp] at hp
    have hr := rad_pos_iff.mpr (ph_in x)
    rw [dist_zero_right, Real.norm_eq_abs]
    dsimp only [b]
    rw [abs_div, abs_of_pos hr, abs_sub_comm]
    exact ((div_le_iff₀ hr).mpr (hp hd)).trans_lt (half_lt_self hε)
  have hr : rad (ofI x) / depth x ↝ₛ rad (ofI 0) := by
    apply (hx.ofI_look.map_nhds continuous_rad.continuousAt).congr
    exact .of_forall (by intro; rw [rad_smul, abs_of_pos (inv_pos.mpr (depth_pos x)),
      div_eq_mul_inv, mul_comm])

  have he' : depth y / depth x ↝ₛ 1 := by
    have hv := (hb.mul hr).add (.const 1)
    rw [zero_mul, zero_add] at hv
    apply hv.congr
    filter_upwards [hx.in_inside, hy.in_inside] with i hi hj
    dsimp only [b]
    have hn := (rad_pos_iff.mpr (ph_in x)).ne'
    rw [ph_time hi, ph_time hj, ←mul_div_assoc, div_mul_cancel₀ _ hn]
    change (-depth x - -depth y) / depth x + 1 = _
    rw [sub_div, neg_div, neg_div, div_self (depth_pos x).ne']
    abel
  have hl := (he'.map_nhds (Real.continuousAt_log one_ne_zero)).neg
  rw [Real.log_one, neg_zero] at hl
  apply hl.congr
  exact .of_forall (by
    intro
    rw [Real.log_div (depth_pos _).ne' (depth_pos _).ne', depth, depth,
      Real.log_exp, Real.log_exp, lag]; abel)

lemma fleeting [ChangeAPI] (hθ : θ ↝ₛ 0) (hx : Central x) (hy : Central y)
    (he : Ev (Chord (M θ) x y)) : Fleeting θ x y := by
  refine ⟨hθ, hx, ?_, he.mono fun h => h.link⟩
  obtain ⟨p, hp⟩ := ev_exists.mp (he.mono fun h => h.2)
  apply phys_short (p := p) hθ hx hy
  filter_upwards [near_key hθ, hp] with i hi hj using hi.ph_hit hj

lemma Ticket.hit (k : Ticket θ x d p) {U : Hy (Set (V 4))}
    (hU : ∀ z : Hy (V 4), Central z → Ev (z ∈ U)) :
    Ev (Hit (M θ) U x p (land (M θ) x d p)) := by
  have hu : Ev (∀ t ∈ uIcc (x 0) (x 0 + d), tx t (ray (M θ) (x 0) (sp x, p) t).1 ∈ U) := by
    ship (t ht)
    have hb : t - x 0 ≲ d := by
      apply Bound.of_at 1
      filter_upwards [ht] with i hi
      rw [one_mul, ←Real.dist_eq, ←show (x 0 + d) - x 0 = d by abel, ←Real.dist_eq]
      rw [dist_comm _ (x 0), dist_comm (_+_) (x 0)]
      exact Real.dist_left_le_of_mem_uIcc hi
    have hk : Ticket θ x (t - x 0) p :=
      {k with short := near_zero_iff.mpr (hb.trans_strict k.short.sh0)}
    simpa only [land, fly, add_sub_cancel] using hU _ hk.land_center
  filter_upwards [hu, k.flight] with i hi hj
  rw [Hit, land, tx_zero, sp_tx]
  exact ⟨⟨hj, hi⟩, rfl⟩

lemma Ticket.inner (k : Ticket θ x d p) :
    Ev (Hit (M θ) inside x p (land (M θ) x d p)) :=
  k.hit fun _ h => h.in_inside

lemma chamber_hit [ChangeAPI] (hθ : θ ↝ₛ 0) (hx : Central x) (hy : Central y)
    (he : Ev (Hit (Phys θ) Cyl.X (ofI x) p (ofI y))) :
    Ev (Hit (M θ) inside x p y) := by
  have hp := he.mono fun h => h.nz
  let q : Hy (V 3) := ‖p‖⁻¹ • p
  have k : Ticket θ x (lag x y) q := by
    have hq : Ev (‖q‖ = 1) := by
      filter_upwards [hp] with i hi
      rw [show q = ‖p‖⁻¹ • p from rfl, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
    exact ⟨hθ, hx, phys_short hθ hx hy he, by ugrow [hq]⟩
  filter_upwards [he, k.inner, hy.in_inside, near_key hθ] with i hi hj hk hkey
  have hn := norm_pos_iff.mpr hi.nz
  have hm := hj.smul hn
  have hr : ‖p‖ • q = p := smul_inv_smul₀ hn.ne' _
  rw [hr] at hm
  have hu := (hkey.ph_hit hm).uniq hi (by
    rw [ph_time hm.finish, ph_time hk, land, tx_zero, lag, add_sub_cancel])
  have hv := congrArg toI hu
  rw [toI_ofI, toI_ofI] at hv
  rwa [hv] at hm

/-! ## Lens estimate -/

section
omit [Console] [Tuned]

def foot (g : Met) (x : V 4) (p : V 3) (t : ℝ) (w : V 3) : V 3 :=
  (phaseD (ray g) (x 0) (sp x, p) t (0, w)).1

lemma Hit.foot_dt {g : Met} {U x y p} (h : Hit g U x p y)
    {j : ℝ → V 3} {w} (hd : HasDerivAt j w 0) (he : j 0 = p) :
    HasDerivAt (fun u => (ray g (x 0) (sp x, j u) (y 0)).1) (foot g x p (y 0) w) 0 := by
  subst p
  have hk := (hasDerivAt_const 0 (sp x)).prodMk hd
  have hq := phaseD_deriv h.1.lives.cd1
  change HasFDerivAt _ _ ((fun t => (sp x, j t)) 0) at hq
  have ht := hq.comp_hasDerivAt 0 hk
  exact deriv_fst ht

lemma Hit.dil [ChangeAPI] {g : Fabric} (hg : Cyl.Live g)
    {x y p} (h : Hit (gi g) inside x p y) (w) {c : ℝ} (hc : 0 < c) :
    foot (met g) (ofI x) (c • p) (ofI y 0) (c • w) =
      depth y • foot (gi g) x p (y 0) w := by
  let j := fun u : ℝ => p + u • w
  have hz : j 0 = p := by simp [j]
  have hd : HasDerivAt j w 0 := by
    simpa [j] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  apply (((h.phys hg).smul hc).foot_dt (hd.const_smul c)
    (congrArg (c • ·) hz)).unique
  apply ((h.foot_dt hd hz).const_smul _).congr_of_eventuallyEq
  have he : Tendsto (fun u => (x 0, (sp x, j u), y 0)) (𝓝 0) (𝓝 (x 0, (sp x, p), y 0)) := by
    rw [← hz]
    exact tendsto_const_nhds.prodMk_nhds ((tendsto_const_nhds.prodMk_nhds
      hd.continuousAt.tendsto).prodMk_nhds tendsto_const_nhds)
  filter_upwards [he.eventually (h.1.eventually inside_open)] with u hu
  let z := tx (y 0) (ray (gi g) (x 0) (sp x, j u) (y 0)).1
  have hv : Hit (gi g) inside x (j u) z := ⟨hu, (sp_tx ..).symm⟩
  have hr := ((hv.phys hg).smul hc).2
  rw [inside_place hv.finish, tx_zero, sp_tx] at hr
  dsimp only [z] at hr
  rw [tx_zero, sp_tx, ←ph_time h.finish] at hr
  exact hr

lemma depth_le {x} (hx : x ∈ inside) : depth x ≤ rad (ofI x) := by
  have h := (norm_le_pi_norm (ofI x) 0).trans (norm_le_rad _)
  rwa [ph_time hx, qTime, norm_neg, Real.norm_of_nonneg (exp_pos _).le] at h

lemma ofI_image_work {c : ℝ} (hc : 0 ≤ c) :
    ofI '' inside ⊆ Flight.work c := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨ph_in x, le_trans ?_ hc⟩
  rw [ph_time hx]
  exact div_nonpos_of_nonpos_of_nonneg (qNeg _).le (rad_nonneg _)

lemma age_window {x y} (hx : x ∈ inside) (hy : y ∈ inside) (hle : x 0 ≤ y 0) :
    let a := Flight.age (ofI x) (ofI y 0)
    a ∈ Icc 0 1 ∧ lag x y ≤
      (2 * exp (lag x y) * (rad (ofI x) / depth x)) * a := by
  dsimp only
  let r := rad (ofI x)
  have hr : 0 < r := rad_pos_iff.mpr (ph_in _)
  rw [Flight.age, ph_time hx, ph_time hy,
    abs_of_nonneg (sub_nonneg.mpr (qTime_strictMono.monotone hle))]
  let u := (depth x - depth y) / r
  have hp : 0 ≤ u :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))) hr.le
  have hu : u ≤ 1 := (div_le_one hr).mpr
    ((sub_le_self _ (depth_pos _).le).trans (depth_le hx))
  have hp1 : 0 < 1 + u := by positivity
  have hp2 := Real.log_nonneg (show 1 ≤ 1 + u from le_add_of_nonneg_right hp)
  have hu2 : 1 + u ≤ 2 := by linarith only [hu]
  rw [qTime, qTime, neg_sub_neg]
  refine ⟨⟨hp2, (Real.log_le_sub_one_of_pos hp1).trans (by linarith only [hu])⟩, ?_⟩
  have hb : u ≤ 2 * Real.log (1 + u) := calc
    u = (1 + u) * (1 - (1 + u)⁻¹) := by rw [mul_sub, mul_inv_cancel₀ hp1.ne', mul_one]; abel
    _ ≤ (1 + u) * Real.log (1 + u) := by
      gcongr; exact Real.one_sub_inv_le_log_of_pos hp1
    _ ≤ _ := by gcongr
  have hd : exp (lag x y) * depth y = depth x := by
    rw [depth, depth, ←exp_add, lag]; congr 1; abel
  have hd0 := depth_pos x
  calc
    lag x y ≤ exp (lag x y) - 1 := le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
    _ = exp (lag x y) * (r / depth x) * u := by
      unfold u; field_simp; linear_combination hd
    _ ≤ exp (lag x y) * (r / depth x) * (2 * Real.log (1 + u)) := by gcongr
    _ = 2* exp (lag x y) * (r / depth x) * Real.log (1 + u) := by ring

lemma Hit.lens [ChangeAPI] {g : Fabric} (hg : Cyl.Live g)
    {S : ℕ} {c C R} (he : Dance.Clear S c C R g) (hc : 0 ≤ c) (hC : 1 ≤ C)
    {x y p} (h : Hit (gi g) inside x p y) (hle : x 0 ≤ y 0)
    (hx : ofI x ∈ cavity R) (hp : |dir p 2| ≤ 0.9)
    {w} (hw : p ⬝ᵥ w = 0) :
    Flight.age (ofI x) (ofI y 0) * ‖w‖ ≤
      (rad p * Flight.cost C (Flight.rate S) (ofI x) (ofI y 0)) *
        ‖foot (gi g) x p (y 0) w‖ := by
  let b := (rad p * rad (ofI x))⁻¹
  have hpx := rad_pos_iff.mpr h.nz
  have hr := mul_pos hpx (rad_pos_iff.mpr (ph_in x))
  have hb : 0 < b := inv_pos.mpr hr
  have hs : Dance.Start R .future (ofI x) (b • p) := by
    refine ⟨hx, ?_, ?_⟩
    · rw [rad_smul, abs_of_pos hb, mul_assoc, inv_mul_cancel₀ hr.ne']
    · rw [dir_smul hb]; exact fun _ => hp
  have hi := (((h.phys hg).smul hb).mono (ofI_image_work hc))
  have hj : Flight.Segment c (met g) .future (ofI x) (b • p) (ofI y 0) := by
    refine ⟨?_, hi.1⟩
    rw [ph_time h.finish, ph_time h.start]
    exact mul_nonneg zero_le_one (sub_nonneg.mpr (qTime_strictMono.monotone hle))
  have hl := (he.cone hs).lens _ hj (b • w)
    (by rw [smul_dotProduct, dotProduct_smul, hw, smul_zero, smul_zero])
  have hage := (age_window h.start h.finish hle).1.2
  rw [min_eq_right hage, norm_smul, Real.norm_of_nonneg hb.le, Flight.pos, hi.2, tx_sp,
    ←foot, h.dil hg w hb, norm_smul, Real.norm_of_nonneg (depth_pos _).le] at hl
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left ?_ ?_)) hpx.le)
  · rw [←mul_assoc, ←mul_assoc, ←mul_assoc, show _ * b = 1 from mul_inv_cancel₀ hr.ne', one_mul, mul_comm]
  · rw [mul_comm]
    exact (div_le_iff₀ (rad_pos_iff.mpr (ph_in y))).mpr
      (mul_le_mul_of_nonneg_left (depth_le h.finish) (norm_nonneg _))
  · exact mul_nonneg (zero_le_one.trans hC) (exp_pos _).le

end

lemma lens_bound [ChangeAPI] (hc : 0 ≤ Console.cut) (hθ : θ ↝ₛ 0) (hx : Central x)
    (hp : ‖p‖ ≲ 1) (hd : lag x y ≲ 1) (hle : Ev (x 0 ≤ y 0)) (ha : Ev (|dir p 2| ≤ 0.9))
    (he : Ev (Hit (M θ) inside x p y)) {w : Hy (V 3)} (hw : Ev (p ⬝ᵥ w = 0)) :
    lag x y * ‖w‖ ≲ ‖foot (M θ) x p (y 0) w‖ := by
  obtain ⟨C, hC, R, hR, hg⟩ := extra.clear
  let a : Hy ℝ := Flight.age (ofI x) (ofI y 0)
  have hv : Ev (a ∈ Icc 0 1 ∧ lag x y ≤
      2 * exp (lag x y) * (rad (ofI x) / depth x) * a) := by
    filter_upwards [hle, he] with i hi hj using age_window hj.start hj.finish hi
  have hr : a * ‖w‖ ≲ (rad p * (C * exp (Flight.rate asym * a)))*
      ‖foot (M θ) x p (y 0) w‖ := by
    apply Bound.of_le (hv.mono fun h => mul_nonneg h.1.1 (norm_nonneg _))
    filter_upwards [near_key hθ, hθ.ev hg, hx.cabin hR, hle, ha, he, hw] with i hi g r l m e w₁
    exact e.lens hi.live g hc hC l r m w₁
  obtain ⟨_, h₁⟩ := near_shadow hp
  have hp' := (h₁.map_nhds continuous_rad.continuousAt).shR
  obtain ⟨_, _, h₂⟩ := near_of_isCompact isCompact_Icc hv.left
  have hcost := ((Near.const (Flight.rate asym)).mul h₂).map_nhds
    Real.continuous_exp.continuousAt
  have hl : lag x y ≲ a := by
    have hh : ‖lag x y‖ ≲ 1 := hd.abs
    obtain ⟨_, h₃⟩ := near_shadow hh
    have hd' := (h₃.map_nhds Real.continuous_exp.continuousAt).shR
    apply (Bound.of_le (hle.mono fun h => sub_nonneg.mpr h) hv.right).trans
    ugrow [hx.radius, hd']
  apply (hl.mul (Bound.refl _)).trans
  apply hr.trans
  ugrow [hp', hcost.shR]

end Branching.Rig.Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
