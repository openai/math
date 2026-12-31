module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Border
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryPinDevicePlot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Applying the cyclic border to trapped rays

Proofs of the near-tangency trichotomy and its consequences.

`Border` provides an Xd2-type argument of center reduction for
abstract periodic strips. Here we take the strip steps to be the corrected
projective flights, and supply the change of variables to the actual ray
flow on trapped orbits. Covectors are normalized *after* correction.
At each seam choose a reference phase (used to fix the gauge and drift)
from actual trapping, if any. The frozen limit assumption for the Wrap
theorem then gives, by trapping compactness:

* the entire trapped set fits inside a very thin tube around the reference;
* the strip is coherent there.

So the Loop results apply: at most one upper ray, and a neutral one forces
full pin tangency, despite the weak comparisons.

Finally we give the sign test for detuning devices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

noncomputable section
open SmoothBranching.Extensions
set_option autoImplicit false

section
namespace Border
open Bichar _root_.Filter Function _root_.Set Topology

variable {g : Met} {c : Corr} {s t : ℝ} {x : Phase}

/-! ## Steps and the lift -/

/-- Corrected negative tautological pairing for a single seam, with
unit normalization imposed on the corrected momentum. -/
def form (c : Corr) (s : ℝ) (y : Phase) : Phase →L[ℝ] ℝ :=
  (rad y.2)⁻¹ • -tautB (c.undress s y)

def ratio (g : Met) (c : Corr) (s t : ℝ) (x : Phase) :=
  rad (cRay g c s x t).2 / rad x.2

lemma dress_cd (h : c.Regular 1 (tx s x.1)) (hx : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (c.dress s) x :=
  (h.cd_dress hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma undress_cd (h : c.Regular 1 (tx s x.1)) (hx : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (c.undress s) x :=
  (h.cd_undress hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma freeze_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Phase → ℝ → E} (h : ContDiffAt ℝ 1 (inputs f) (s, x, t)) :
    ContDiffAt ℝ 1 (fun y => f s y t) x :=
  h.comp x (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma form_eval (c : Corr) (s : ℝ) (x v : Phase) :
    form c s x v = (rad x.2)⁻¹ * -taut (c.undress s x) v := rfl

lemma undress_normed (h : c.Fiber (tx s x.1)) (hx : x.2 ≠ 0) :
    c.undress s (normed (c.dress s x)) = rescale (rad (c.dress s x).2)⁻¹ x := by
  have hpos := rad_pos_iff.mpr (h.dress_ne hx)
  rw [normed, Corr.Fiber.undress_rescale _ (inv_nonneg.mpr hpos.le), h.undress_dress]
  exact h

lemma dressed_form (h : c.Fiber (tx s x.1)) (hx : x.2 ≠ 0) (v : Phase) :
    form c s (normed (c.dress s x)) v = (rad (c.dress s x).2)⁻¹ * -taut x v := by
  rw [form_eval, rad_normed (h.dress_ne hx), inv_one, one_mul, undress_normed h hx]
  simp [taut, rescale, smul_dotProduct]

lemma tautFst {f g : Phase → Phase} (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : (fun y => (f y).1) = (fun y => (g y).1)) (z v : Phase) :
    taut z (fderiv ℝ f x v) = taut z (fderiv ℝ g x v) := by
  have h := congrArg (fderiv ℝ · x) he
  rw [fderiv.fst (hf.differentiableAt one_ne_zero),
    fderiv.fst (hg.differentiableAt one_ne_zero)] at h
  exact congrArg (fun d : Phase →L[ℝ] V 3 => z.2 ⬝ᵥ d v) h

lemma rad_cd (hx : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun y : Phase => rad y.2) x :=
  (contDiffAt_rad hx).comp x contDiffAt_id.snd

lemma form_cd (h : c.Regular 1 (tx s x.1)) (hx : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (form c s) x :=
  ((rad_cd hx).inv (rad_pos_iff.mpr hx).ne').smul
    ((tautB.contDiff.contDiffAt.comp _ (undress_cd h hx)).neg)

lemma regular (hx : x.2 ≠ 0) (hs : c.Regular 1 (tx s x.1))
    (hl : Lives g s (c.undress s x) t)
    (ht : c.Regular 1 (tx t (pcRay g c s x t).1)) {v : Phase}
    (hv : 0 < form c t (pcRay g c s x t) v) :
    Regular (fun y => pcRay g c s y t) (ratio g c s t) (form c s) (form c t) v x := by
  let f := fun y => ray g s y t
  let U := c.undress s
  have hf : (f (U x)).2 ≠ 0 := hl.finish.2
  have ht' : c.Regular 1 (tx t (f (U x)).1) := ht
  have hm : (cRay g c s x t).2 ≠ 0 := ht'.fiber.dress_ne hf
  have hp : (pcRay g c s x t).2 ≠ 0 := rad_pos_iff.mp (by rw [pcRay, rad_normed hm]; exact one_pos)
  have hfd : ContDiffAt ℝ 1 f (U x) := freeze_cd hl.cd1
  have hud : ContDiffAt ℝ 1 U x := undress_cd hs hx
  have hfd' := hfd.comp _ hud
  have hmd : ContDiffAt ℝ 1 (fun y => cRay g c s y t) x := (dress_cd ht' hf).comp x hfd'
  have hpd : ContDiffAt ℝ 1 (fun y => pcRay g c s y t) x :=
    (cd_normed hm).comp x (f := fun y => cRay g c s y t) hmd
  have hpos := rad_pos_iff.mpr hx
  have hmpos := rad_pos_iff.mpr hm
  refine ⟨hpd, form_cd hs hx, form_cd ht hp,
    ((rad_cd hm).comp x (f := fun y => cRay g c s y t) hmd).div (rad_cd hx) hpos.ne',
    div_pos hmpos hpos, hv, ?_⟩
  intro w
  have hd : ∀ z, form c t (pcRay g c s x t) z =
      (rad (cRay g c s x t).2)⁻¹ * -taut (f (U x)) z := dressed_form ht'.fiber hf
  have he : ∀ z, taut (f (U x)) (fderiv ℝ f (U x) z) = taut (U x) z := hl.taut_ray
  rw [form_eval, ratio, hd, tautFst hpd hfd' rfl,
    fderiv_comp _ (hfd.differentiableAt one_ne_zero) (hud.differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, he, tautFst hud contDiffAt_id rfl,
    fderiv_id, ContinuousLinearMap.id_apply]
  change _ * -taut (U x) w = _
  field_simp

/-- Corrected raw momentum at the end of a leg from time zero. -/
def raw (g : Met) (c : Corr) (t : ℝ) (x : Phase) := c.dress t (ray g 0 x t)

def up (g : Met) (c : Corr) (t : ℝ) (x : Phase) := normed (raw g c t x)

def mass (g : Met) (c : Corr) (t : ℝ) (x : Phase) := rad (raw g c t x).2 / rad x.2

def down (c : Corr) (t : ℝ) (y : Phase) := normed (c.undress t y)

structure Leg (g : Met) (c : Corr) (t : ℝ) (x : Phase) : Prop where
  lives : Lives g 0 x t
  regular : c.Regular 1 (tx t (ray g 0 x t).1)

namespace Leg
variable (h : Leg g c t x)
include h

lemma ne : (raw g c t x).2 ≠ 0 := h.regular.fiber.dress_ne h.lives.finish.2

lemma pos : 0 < rad (raw g c t x).2 := rad_pos_iff.mpr h.ne

lemma start : 0 < rad x.2 := rad_pos_iff.mpr h.lives.start.2

lemma back : c.undress t (up g c t x) = rescale (rad (raw g c t x).2)⁻¹ (ray g 0 x t) :=
  undress_normed h.regular.fiber h.lives.finish.2

lemma left : down c t (up g c t x) = pRay g 0 x t := by
  rw [down, h.back, normed_rescale (inv_pos.mpr h.pos)]
  rfl

lemma right : normed (c.dress t (pRay g 0 x t)) = up g c t x :=
  h.regular.fiber.dress_normed

lemma advance (hs : Leg g c s x) : cRay g c s (up g c s x) t =
    rescale (rad (raw g c s x).2)⁻¹ (raw g c t x) := by
  have hp := inv_pos.mpr hs.pos
  rw [cRay, hs.back, ray_rescale hp, hs.lives.comp h.lives, h.regular.fiber.dress_rescale hp.le]
  rfl

lemma step (hs : Leg g c s x) : pcRay g c s (up g c s x) t = up g c t x := by
  rw [pcRay, h.advance hs, normed_rescale (inv_pos.mpr hs.pos)]
  rfl

lemma ratio_mul (hs : Leg g c s x) :
    ratio g c s t (up g c s x) * mass g c s x = mass g c t x := by
  have hp := hs.pos
  rw [ratio, h.advance hs, up, rad_normed hs.ne, div_one]
  simp only [rescale, rad_smul, abs_of_pos (inv_pos.mpr hp), mass]
  field_simp

lemma cd : ContDiffAt ℝ 1 (raw g c t) x :=
  (dress_cd h.regular h.lives.finish.2).comp x
    (f := fun z => ray g 0 z t) (freeze_cd h.lives.cd1)

lemma diffUp : DifferentiableAt ℝ (up g c t) x :=
  ((cd_normed h.ne).comp x h.cd).differentiableAt one_ne_zero

lemma diffMass : DifferentiableAt ℝ (mass g c t) x :=
  (((rad_cd h.ne).comp x h.cd).div (rad_cd h.lives.start.2)
    h.start.ne').differentiableAt one_ne_zero

lemma diffDown : DifferentiableAt ℝ (down c t) (up g c t x) := by
  have hr : c.Regular 1 (tx t (up g c t x).1) := h.regular
  have hne : (up g c t x).2 ≠ 0 := rad_pos_iff.mp (by rw [up, rad_normed h.ne]; exact one_pos)
  exact ((cd_normed (hr.fiber.undress_ne hne)).comp _ (undress_cd hr hne)).differentiableAt
    one_ne_zero

lemma eventually : ∀ᶠ y in 𝓝 x, Leg g c t y := by
  have ha : Tendsto (fun y => ((0:ℝ), y, t)) (𝓝 x) (𝓝 (0, x, t)) :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  have hb : Tendsto (fun y => tx t (ray g 0 y t).1) (𝓝 x) (𝓝 (tx t (ray g 0 x t).1)) :=
    continuousAt_const.tx (freeze_cd h.lives.cd1).continuousAt.fst
  filter_upwards [ha.eventually h.lives.eventually, hb.eventually h.regular.eventually] with _ hy hy'
  exact ⟨hy, hy'⟩

end Leg

lemma down_period {P : ℝ} (hc : c.shift P = c) : down c 0 = down c P := by
  nth_rw 1 [← hc]
  funext y
  simp only [down, Corr.shift_undress, zero_add]

lemma Leg.full (hc : c.shift t = c) (h : Leg g c t x) :
    mass g c 0 (pRay g 0 x t) = mass g c t x * mult g 0 x t := by
  unfold mass
  have hp := inv_pos.mpr h.lives.rad_pos
  nth_rw 1 [← hc]
  rw [raw, ray_self, Corr.shift_dress, zero_add, h.lives.rad_pRay, div_one, pRay, normed,
    h.regular.fiber.dress_rescale hp.le]
  simp only [rescale, rad_smul, abs_of_pos hp, raw, mult]
  field_simp [h.start.ne', h.lives.rad_pos.ne']

lemma up_period {P : ℝ} (hg : shift P g = g) (hc : c.shift P = c) (hP : Leg g c P x)
    (h : Leg g c (t+P) x) : up g c t (pRay g 0 x P) = up g c (t+P) x := by
  have hp := inv_pos.mpr hP.lives.rad_pos
  nth_rw 1 [← hg]
  nth_rw 1 [← hc]
  rw [up, raw, Corr.shift_dress, ray_shift, zero_add, pRay, normed.eq_1 (ray g 0 x P), ray_rescale hp,
    hP.lives.comp h.lives, h.regular.fiber.dress_rescale hp.le, normed_rescale hp]
  rfl

/-! ## Assembling the strip -/
def time (L : ℝ) (i : ℤ) : ℝ := i * L

def refPhase (g : Met) (K : Set (V 3)) : Phase := Classical.epsilon (Trapped g K)

def drift (z : Phase) : Phase := (-z.2, 0)

def rayStep (g : Met) (K : Set (V 3)) (c : Corr) (s t : ℝ) : Step Phase where
  F x := pcRay g c s x t
  gain := ratio g c s t
  contact := form c s
  ref := refPhase (shift s g) K
  drift := drift (refPhase (shift s g) K)
  gauge := -tautB (refPhase (shift s g) K)

def rayStrip (g : Met) (K : Set (V 3)) (c : Corr) (L : ℝ) (n : ℕ) (r : ℝ) : Strip Phase where
  step i := rayStep g K c (time L i) (time L (i+1))
  n := n
  radius := r

def rayLift (g : Met) (c : Corr) (L : ℝ) : Lift where
  phase x i := up g c (time L i) x
  mass i := mass g c (time L i)
  down := down c 0

variable {K : Set (V 3)} {L P r : ℝ} {n : ℕ}

lemma rayStep_shift (a : ℝ) : rayStep (shift a g) K (c.shift a) s t =
    rayStep g K c (s + a) (t + a) := by
  simp only [rayStep, pcRay_shift, shift_shift]
  congr 1
  · funext x
    simp only [ratio, cRay_shift]
  · funext x
    simp only [form, Corr.shift_undress]

lemma time_zero (L : ℝ) : time L 0 = 0 := by simp [time]

lemma time_add (L : ℝ) (i j : ℤ) : time L (i+j) = time L i + time L j := by simp [time, add_mul]

lemma period (hP : time L n = P) (hg : shift P g = g) (hc : c.shift P = c) :
    Periodic (rayStrip g K c L n r).step n := by
  intro i
  change rayStep _ _ _ (time _ _) (time _ _) = _
  rw [add_right_comm i, time_add, time_add _ (i+1), hP, ← rayStep_shift, hg, hc]
  rfl

lemma lifted (hP : time L n = P) (hg : shift P g = g) (hc : c.shift P = c)
    (hx : rad x.2 = 1) (hl : ∀ i, Leg g c (time L i) x)
    (ht : ∀ i, (rayStrip g K c L n r).InTube i (up g c (time L i) x))
    (hb : (rad (c.dress 0 x).2)⁻¹ ≤ 2) :
    (rayLift g c L).GoodAt (rayStrip g K c L n r) g P x := by
  subst P
  have h0 : Leg g c 0 x := time_zero L ▸ hl 0
  refine ⟨ht, (freeze_cd (hl n).lives.p_cd1).differentiableAt one_ne_zero,
    (freeze_cd (hl n).lives.mult_cd1).differentiableAt one_ne_zero, fun i => (hl i).diffUp,
    fun i => (hl i).diffMass, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (fun i => div_pos (hl i).pos (hl i).start), (hl n).lives.mult_pos, ?_⟩
  · change DifferentiableAt ℝ (down c 0) (up g c (time L n) x)
    rw [down_period hc]
    exact (hl n).diffDown
  · change down c 0 (up g c (time L 0) x) = x
    rw [time_zero, h0.left, pRay, ray_self, normed_eq hx]
  · filter_upwards [(hl n).eventually] with z hz
    change _ = down c 0 (up g c (time L n) z)
    rw [down_period hc, hz.left]
  · apply Eventually.of_forall
    intro z
    change (ray g 0 z (time L 0)).1 = z.1
    rw [time_zero, ray_self]
  · intro i
    filter_upwards [(hl i).eventually, (hl (i+1)).eventually] with z hs ht'
    exact ht'.step hs
  · intro i
    filter_upwards [(hl i).eventually, (hl (i+1)).eventually] with z hs ht'
    exact (ht'.ratio_mul hs).symm
  · intro i
    filter_upwards [(hl n).eventually, (hl (i+n)).eventually] with z hs ht'
    change up g c (time L (i+n)) z = _
    rw [time_add] at ht' ⊢
    exact (up_period hg hc hs ht').symm
  · filter_upwards [(hl n).eventually] with z hz
    change mass g c (time L 0) _ = _
    rw [time_zero]
    exact hz.full hc
  · have hp : 0 < rad (c.dress 0 x).2 := by simpa only [raw, ray_self] using h0.pos
    refine ⟨_, ⟨inv_pos.mpr hp, hb⟩, fun v => ?_⟩
    have hf : c.Fiber (tx 0 x.1) := by simpa only [ray_self] using h0.regular.fiber
    change form c (time L 0) (up g c (time L 0) x) v = _
    rw [time_zero, up, raw, ray_self]
    exact dressed_form hf h0.lives.start.2 v

def frame (g : Met) (P : ℝ) (x : Phase) : Frame Phase where
  a := -tautB x
  v := drift x
  A := phaseD (pRay g) 0 x P
  B := -fderiv ℝ (fun z => mult g 0 z P) x

lemma frameHyper (h : Tangency g P K x) : (frame g P x).Hyper := by
  constructor
  · change 0 < -(x.2 ⬝ᵥ -x.2)
    rw [dotProduct_neg, neg_neg, ← rad_sq, h.unit, one_pow]
    exact one_pos
  · intro u
    change -taut x (phaseD _ _ _ _ u) = -taut x u
    have hh := h.toRoot.taut_d u
    rw [h.neutral, one_mul] at hh
    exact congrArg Neg.neg hh
  · intro u hu ha
    exact h.side u hu fun i => neg_eq_zero.mp (ha i)
  · obtain ⟨u, hu⟩ := h.center
    exact ⟨u, show -taut x u = 1 by rw [hu.pair, neg_neg], hu.fixed, neg_pos.mpr hu.sign⟩

end Border
end

section
open Border Bichar _root_.Filter Function _root_.Set Topology Ultra

variable {G : Met} {T : ℝ} {K : Set (V 3)}

lemma Setup.maps (h : Setup G T K) : MapsTo (Loop.ret G T) (Loop.traps G K) (Loop.traps G K) := by
  intro x (hx : Trapped G K x)
  change Trapped G K (pRay G 0 x T)
  simpa only [h.period] using hx.shifted_impl T

lemma Setup.surj (h : Setup G T K) : SurjOn (Loop.ret G T) (Loop.traps G K) (Loop.traps G K) := by
  intro x (hx : Trapped G K x)
  have hp : shift (-T) G = G := by simpa using shift_int_multiple h.period (-1)
  have hz := hx.shifted_impl (-T)
  rw [hp] at hz
  refine ⟨_, hz, ?_⟩
  unfold Loop.ret
  nth_rw 1 [← hp]
  rw [pRay_shift, zero_add, add_neg_cancel, (hx.goes _).p_back, normed_eq hx.unit]

lemma Setup.trapCompact (h : Setup G T K) : IsCompact (Loop.traps G K) := by
  apply IsSeqCompact.isCompact
  intro x hx
  have ho : IsOpen {z | Bichar.Regular G z} := isOpen_iff_mem_nhds.mpr
    fun z hz => Bichar.Regular.eventually hz
  have hb : Ev (Trapped G K (x UIdx.index)) := .of_forall (hx _)
  obtain ⟨y, hy, hn⟩ := Limits.trapped_limit_impl h.compact
    (fun _ hz => h.regular _ hz) (lite_self ho (by exact fun _ hz => hz)) hb
  refine ⟨y, hy, ?_⟩
  have hi : Tendsto @UIdx.index uf atTop := tendsto_atTop.mpr Ultra.Frame.index_large
  apply MapClusterPt.tendsto_subseq
  have hm : map (x ∘ @UIdx.index) uf ≤ map x atTop := by
    rw [← map_map]
    exact map_mono hi
  exact (NeBot.mono inferInstance (le_inf hn hm))

/-! ## Frozen comparisons -/

variable {g : Hy Met} {c : Hy Corr} {L P : Hy ℝ} {e : Phase}

namespace RefLimit
open Ultra.Extensions
variable (h : RefLimit g L c K G T e)
include h

lemma move (k : ℤ) : RefLimit (shift (time L k) g) L (c.shift (time L k)) K G T e := by
  have hp : shift (time T k) G = G := shift_int_multiple h.setup.period k
  have he : pRay G 0 e (time T k) = e := (h.tangency.toRoot.int_multiple h.setup.period k).fixed
  have ht : Near (𝓝 (time T k)) (time L k) := tendsto_const_nhds.mul h.tends
  refine ⟨h.setup, h.tangency, h.tends, ?_, ?_⟩
  · obtain ⟨U, hU, hl⟩ := h.lite
    have hv := hl.shift ht
    rw [hp] at hv
    refine ⟨_, fun z hz => ?_, hv⟩
    change z + tx (time T k) 0 ∈ U
    exact hU ((cage_add_tx _ _).mp hz)
  · obtain ⟨U, hU, hl⟩ := h.plus
    have hv := hl.shift ht
    rw [hp] at hv
    refine ⟨_, fun t => ?_, hv⟩
    rw [← hp, through_shift (U := shiftRegion _ U) (W := U) _ (fun _ => Iff.rfl), zero_add, ← he]
    exact (hU _).p_iff.mpr (hU _)
variable {x : Hy Phase}

lemma trap (hx : Ev (Trapped g K x)) : Near (𝓝 e) x := by
  obtain ⟨_, hU, hl⟩ := h.lite
  obtain ⟨y, hy, hn⟩ := Limits.trapped_limit_impl h.setup.compact hU hl hx
  rwa [← h.tangency.uniq _ hy]

lemma inside {t : Hy ℝ} (hx : Ev (Trapped g K x)) (ht : Ev (t ∈ Icc 0 L)) :
    Ev ((pRay g 0 x t).1 ∈ interior K) := by
  obtain ⟨T', hT'⟩ := exists_gt T
  have hb : Ev (t ∈ Icc 0 T') :=
    (ht.and (h.tends.eventually (gt_mem_nhds hT'))).mono fun h => ⟨h.1.1, h.1.2.trans h.2.le⟩
  obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_near hb
  obtain ⟨_, hU, hl⟩ := h.lite
  have hn := Limits.near_pRay hl ((h.tangency.stays s).mono hU)
    tendsto_const_nhds (h.trap hx) hs
  exact hn.fst.eventually (isOpen_interior.mem_nhds (h.tangency.enclosed.pos_mem s))

lemma ne : e.2 ≠ 0 := (h.tangency.toTrapped.goes 0).start.2

lemma input : TendsCAt 1 uf (fun _ y => ((0:ℝ), y, L)) (fun y => (0, y, T)) e :=
  (tendsCAt_const tendsto_const_nhds).prodMk (tendsCAt_id.prodMk (tendsCAt_const h.tends))

lemma pc : TendsCAt 1 uf (fun _ x => pcRay g c 0 x L) (fun x => pRay G 0 x T) e := by
  obtain ⟨_, hU, hp⟩ := h.plus
  exact h.input.andThen (hp.proj (0, e, T) (hU T))

lemma rate : TendsCAt 1 uf (fun _ => ratio g c 0 L) (fun x => (mult G 0 x T)⁻¹) e := by
  obtain ⟨_, hU, hp⟩ := h.plus
  have hr : TendsCAt 1 uf (fun _ x => cRay g c 0 x L) (fun x => ray G 0 x T) e :=
    h.input.andThen (hp.full (0, e, T) (hU T))
  simp only [mult, inv_div]
  exact (hr.andThen (rad_cd (hU T).lives.finish.2).tendsCAt).div
    (rad_cd h.ne).tendsCAt (rad_pos_iff.mpr h.ne).ne'

lemma derivative : fderiv ℝ (fun x => (mult G 0 x T)⁻¹) e = (frame G T e).B := by
  have hn : mult G 0 e T ≠ 0 := by rw [h.tangency.neutral]; exact one_ne_zero
  have hd := (hasDerivAt_inv hn).comp_hasFDerivAt e (h.tangency.toTrapped.m_hfd T)
  simpa [h.tangency.neutral, frame, dContactFactor] using! hd.fderiv

end RefLimit

/-- One frozen comparison at a seam. -/
structure Seam (g : Hy Met) (K : Set (V 3)) (c : Hy Corr) (L : Hy ℝ)
    (i : Hy ℤ) (G : Met) (T : ℝ) (e : Phase) : Prop where
  lim : RefLimit (shift (time L i) g) L (c.shift (time L i)) K G T e
  trap : Ev (∃ x, Trapped g K x)

namespace Seam
variable {i : Hy ℤ} (h : Seam g K c L i G T e) {x : Hy Phase}
include h

lemma move (k : ℤ) : Seam g K c L (i+k) G T e := by
  refine ⟨?_, h.trap⟩
  simpa only [time_add, shift_shift, Corr.shift_shift, add_comm] using h.lim.move k

lemma ref : Near (𝓝 e) (refPhase (shift (time L i) g) K) :=
  h.lim.trap (h.trap.mono fun ⟨_, hx⟩ => Classical.epsilon_spec ⟨_, hx.shifted_impl _⟩)

lemma follows (hx : Ev (Trapped g K x)) : Near (𝓝 e) (pRay g 0 x (time L i)) :=
  h.lim.trap (hx.mono fun h => h.shifted_impl _)

lemma regular (hx : Near (𝓝 e) x) : Ev (c.Regular 1 (tx (time L i) x.1)) := by
  obtain ⟨_, hU, hp⟩ := h.lim.plus
  have hz : ContinuousAt (fun y : Phase => tx 0 y.1) e :=
    continuousAt_const.tx continuousAt_id.fst
  have hb := (tendsto_id.prodMk (hz.tendsto.comp hx)).eventually
    (hp.corr.eventually_regular _ (hU 0).start)
  simpa only [Function.comp_apply, id_eq, Corr.regular_shift, tx_shift, zero_add] using! hb

lemma dress (hx : Near (𝓝 e) x) : Near (𝓝 e) (c.dress (time L i) x) := by
  obtain ⟨_, hU, hp⟩ := h.lim.plus
  simpa only [Corr.shift_dress, zero_add] using!
    hp.corr.tendsto_dress (hU 0).start h.lim.ne tendsto_const_nhds hx

lemma undress (hx : Near (𝓝 e) x) : Near (𝓝 e) (c.undress (time L i) x) := by
  obtain ⟨_, hU, hp⟩ := h.lim.plus
  simpa only [Corr.shift_undress, zero_add] using!
    hp.corr.tendsto_undress (hU 0).start h.lim.ne tendsto_const_nhds hx

lemma norm (hx : Near (𝓝 e) x) : Near (𝓝 1) ((rad x.2)⁻¹) := by
  have hn := (rad_cd h.lim.ne).continuousAt.tendsto.comp hx
  rw [h.lim.tangency.unit] at hn
  simpa using! hn.inv₀ one_ne_zero

lemma leg (hx : Ev (Trapped g K x)) : Ev (Leg g c (time L i) x) :=
  (hx.and (h.regular (h.follows hx))).mono fun ⟨hx, hr⟩ => ⟨hx.goes _, hr⟩

lemma upNear (hx : Ev (Trapped g K x)) : Near (𝓝 e) (up g c (time L i) x) := by
  have hn := (cd_normed (n := 1) h.lim.ne).continuousAt.tendsto.comp (h.dress (h.follows hx))
  rw [normed_eq h.lim.tangency.unit] at hn
  exact hn.congr' ((h.leg hx).mono fun h => h.right)

lemma contact (hx : Near (𝓝 e) x) : Near (𝓝 (-tautB e)) (form c (time L i) x) := by
  have hn := (h.norm hx).smul ((tautB.continuous.tendsto e).comp (h.undress hx)).neg
  rw [one_smul] at hn
  exact hn

omit h in
lemma add_one (a : ℤ) (b : ℝ) : time b (a+1) = b + time b a := by
  rw [time_add, add_comm]; simp [time]

lemma lives (hx : Near (𝓝 e) x) :
    Ev (Lives g (time L i) (c.undress (time L i) x) (time L (i+1))) := by
  obtain ⟨_, hU, hp⟩ := h.lim.plus
  have hn := tendsto_const_nhds (x := (0:ℝ)) |>.prodMk_nhds ((h.undress hx).prodMk_nhds h.lim.tends)
  have hh : Ev (Lives (shift (time L i) g) 0 (c.undress (time L i) x) L) :=
    (tendsto_id.prodMk hn).eventually (hp.lives (0, e, T) (hU T))
  simpa only [lives_shift, zero_add, add_one] using hh

lemma pc : TendsCAt 1 uf (fun _ x => pcRay g c (time L i) x (time L (i+1)))
    (fun x => pRay G 0 x T) e := by
  simpa only [pcRay_shift, zero_add, add_one] using h.lim.pc

lemma rate : TendsCAt 1 uf (fun _ => ratio g c (time L i) (time L (i+1)))
    (fun x => (mult G 0 x T)⁻¹) e := by
  have hb := h.lim.rate
  unfold ratio at hb ⊢
  simpa only [cRay_shift, zero_add, add_one] using hb

lemma driftNear : Near (𝓝 (drift e)) (drift (refPhase (shift (time L i) g) K)) :=
  h.ref.snd.neg.prodMk_nhds tendsto_const_nhds

variable {r : Hy ℝ} {n : Hy ℕ}

lemma step (hx : Near (𝓝 e) x) : Ev ((rayStrip g K c L n r).Regular i x) := by
  have h₁ := h.move 1
  have hf : Near (𝓝 e) (pcRay g c (time L i) x (time L (i+1))) := by
    have hb := h.pc.tendsto.comp (tendsto_id.prodMk hx)
    rw [h.lim.tangency.fixed] at hb
    exact hb
  have hd := (h₁.contact hf).clm_apply h₁.driftNear
  have hp := hd.eventually (lt_mem_nhds (frameHyper h.lim.tangency).pos)
  filter_upwards [hx.snd.eventually (eventually_ne_nhds h.lim.ne),
    h.regular hx, h.lives hx, h₁.regular hf, hp]
    with _ hn hs hl ht hv using Border.regular hn hs hl ht hv

lemma tube (hr : Near (𝓝 0) r) (hx : Ev ((rayStrip g K c L n r).InTube i x)) :
    Near (𝓝 e) x := by
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hx.mono fun hb => (dist_triangle _ _ _).trans (add_le_add_left hb _)) (by
      simpa using! hr.add (tendsto_iff_dist_tendsto_zero.mp h.ref)))

lemma nearFrame (hr : Near (𝓝 0) r) :
    Strip.NearFrame (rayStrip g K c L n r) i (frame G T e) := by
  constructor
  · exact ((tautB.continuous.tendsto e).comp h.ref).neg
  · exact h.driftNear
  · intro x hx
    have hh := (h.pc.tendsto_fderiv le_rfl).comp (tendsto_id.prodMk (h.tube hr hx))
    exact hh
  · intro x hx
    exact h.contact (h.tube hr hx)
  · intro x hx
    have hh := (h.rate.tendsto_fderiv le_rfl).comp (tendsto_id.prodMk (h.tube hr hx))
    rw [h.lim.derivative] at hh
    exact hh

end Seam

/-! ## Wrap up -/

structure Wrapped (g : Hy Met) (P : Hy ℝ) (K : Set (V 3)) (c : Hy Corr) (L : Hy ℝ) (n : Hy ℕ)
    : Prop extends Wrap g P K c L where
  time_eq : Ev (time L n = P)
  trap : Ev (∃ x, Trapped g K x)

namespace Wrapped

variable {n : Hy ℕ} (h : Wrapped g P K c L n)
include h

lemma seam (i : Hy ℤ) : ∃ G T e, Seam g K c L i G T e := by
  obtain ⟨_, _, _, hl⟩ := h.frozen i
  exact ⟨_, _, _, hl, h.trap⟩

lemma pos : Ev (0 < L) := by
  obtain ⟨_, _, _, hl⟩ := h.frozen 0
  exact hl.tends.eventually (lt_mem_nhds hl.setup.pos)

lemma coherent {r : Hy ℝ} (hr : Near (𝓝 0) r) (hp : Ev (0 < r)) :
    Strip.Coherent (rayStrip g K c L n r) where
  radius := hp
  count := by
    filter_upwards [h.setup, h.time_eq] with _ hs ht
    change 0 < n
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, Nat.cast_zero, time_zero] at ht
    exact hs.pos.ne ht
  period := by
    filter_upwards [h.setup, h.time_eq, h.period] with _ hs ht hp using Border.period ht hs.period hp
  regular := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_, _, _, hs⟩ := h.seam i
    exact hs.step (hs.tube hr hx)
  frozen i := by
    obtain ⟨_, _, _, hs⟩ := h.seam i
    exact ⟨_, frameHyper hs.lim.tangency, fun k => (hs.move k).nearFrame hr⟩

lemma leg : Ev (∀ x, Trapped g K x → ∀ i, Leg g c (time L i) x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun i => ?_
  obtain ⟨_, _, _, hs⟩ := h.seam i
  exact hs.leg hx

lemma bound : Ev (∀ x, Trapped g K x → (rad (c.dress 0 x).2)⁻¹ ≤ 2) := by
  obtain ⟨_, _, _, hs⟩ := h.seam 0
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hb := hs.norm (hs.dress (hs.follows hx))
  simp only [time_zero] at hb
  filter_upwards [hx, hb.eventually (gt_mem_nhds one_lt_two)] with _ hx hl
  rw [hx.at_zero] at hl
  exact hl.le

lemma enclosed : Ev (∀ x, Trapped g K x → Trapped g (interior K) x) := by
  have hi : Ev (∀ i, ∀ x, Trapped (shift (time L i) g) K x → ∀ u ∈ Icc 0 L,
      (pRay (shift (time L i) g) 0 x u).1 ∈ interior K) := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨_, _, _, hs⟩ := h.seam i
    exact hs.lim.inside hx hu
  filter_upwards [hi, h.pos] with _ hi hp x hx
  refine ⟨hx.unit, fun t => ⟨hx.goes t, fun s _ => (cage_tx _ _).mpr ?_⟩⟩
  obtain ⟨i, hb⟩ := (existsUnique_add_zsmul_mem_Ico hp s 0).exists
  have ht : s - time L (-i) ∈ Icc 0 L := by
    simpa [time, zsmul_eq_mul] using Ico_subset_Icc_self hb
  have hn := hi (-i) _ (hx.shifted_impl _) _ ht
  rw [pRay_shift, zero_add, sub_add_cancel, (hx.goes _).p_comp (hx.goes _)] at hn
  exact hn

/-- An absolute-value, hence monotone, variant of tightness. -/
def margin (g : Met) (K : Set (V 3)) (c : Corr) (L C r : ℝ) : Prop :=
  ∀ x y, Trapped g K x → Trapped g K y → ∀ i : ℤ,
    let X := up g c (time L i) x
    let Y := up g c (time L i) y
    let R := refPhase (shift (time L i) g) K
    dist X R + C * |(-tautB R) (Y - X)| < r

lemma marginStd {r : ℝ} (hr : 0 < r) (C : ℝ) : Ev (margin g K c L C r) := by
  refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_imp.mpr fun hx =>
    ev_imp.mpr fun hy => ev_forall.mpr fun i => ?_
  obtain ⟨_, _, e, hs⟩ := h.seam i
  have hX := hs.upNear hx
  have hY := hs.upNear hy
  have hg : Near (𝓝 (-tautB e)) (-tautB (refPhase (shift (time L i) g) K)) :=
    ((tautB.continuous.tendsto e).comp hs.ref).neg
  have hn := (hX.dist hs.ref).add (((hg.clm_apply (hY.sub hX)).abs).const_mul C)
  rw [dist_self, sub_self, map_zero, abs_zero, mul_zero, add_zero] at hn
  exact hn.eventually (gt_mem_nhds hr)

lemma radius : ∃ r : Hy ℝ, Near (𝓝 0) r ∧ Ev (0 < r) ∧ ∀ C : ℝ, Ev (margin g K c L C r) := by
  obtain ⟨m, hm, hb⟩ := overspill (fun k => margin g K c L k (1 / (k+1:ℝ)))
    (fun k => h.marginStd (by positivity) k)
  refine ⟨1 / (m+1:ℝ), tendsto_one_div_add_atTop_nhds_zero_nat.comp hm,
    .of_forall (by intro; positivity), fun C => ?_⟩
  have hl := (tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop C)
  filter_upwards [hb, hl] with _ hb hl x y hx hy i
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right hl (abs_nonneg _)) _)
    (hb x y hx hy i)

lemma loop : ∃ C : ℝ, 0 < C ∧ Ev (∃ S J, Lift.LoopOK J S g P K C) := by
  obtain ⟨r, hr, hp, hm⟩ := h.radius
  obtain ⟨C, hC, hv⟩ := (h.coherent hr hp).valid
  refine ⟨C, hC, ?_⟩
  filter_upwards [hv, hm C, h.leg, h.setup, h.period, h.time_eq, h.enclosed, h.bound]
    with _ hv hm hl hs hc ht he hb
  refine ⟨_, rayLift g c L, hv, hs.trapCompact, hs.maps, hs.surj, he,
    fun _ hx => hx.taut_d, ?_, ?_⟩
  · intro x hx
    apply lifted ht hs.period hc hx.unit (hl _ hx) _ (hb _ hx)
    intro i
    have hy := hm x x hx hx i
    simp only [sub_self, map_zero, abs_zero, mul_zero, add_zero] at hy
    exact hy.le
  · intro x y hx hy i
    exact lt_of_le_of_lt
      (add_le_add_right (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le) _)
      (hm x y hx hy i)

end Wrapped

lemma loop (h : Wrap g P K c L) :
    ∃ C : ℝ, 0 < C ∧ Ev ((∃ x, Trapped g K x) → ∃ S J, Lift.LoopOK J S g P K C) := by
  by_cases he : Ev (∃ x, Trapped g K x)
  · obtain ⟨n, hn⟩ := ev_exists.mp h.periods
    have hw : Wrapped g P K c L n := ⟨h, by simpa [time] using hn, he⟩
    obtain ⟨_, hp, hl⟩ := hw.loop
    exact ⟨_, hp, ev_imp.mpr fun _ => hl⟩
  · exact ⟨1, one_pos, ev_imp.mpr fun hx => (he hx).elim⟩

public theorem makeWrapAPI : WrapAPI where
  crossing {g P K} _ _ h := by
    obtain ⟨_, _, hl⟩ := loop h
    filter_upwards [hl] with _ hl
    by_cases he : ∃ x, Trapped g K x
    · obtain ⟨_, _, hh⟩ := hl he
      exact hh.crossing
    · exact .inl fun ⟨_, hx⟩ => he ⟨_, hx.toTrapped⟩
  order h := by
    obtain ⟨C, hp, hl⟩ := loop h
    refine ⟨C * 2, by positivity, ?_⟩
    filter_upwards [hl] with _ hl x y hx hy
    obtain ⟨_, _, hh⟩ := hl ⟨y, hy⟩
    exact hh.order hx hy
  exists_root h := by
    obtain ⟨_, _, hl⟩ := loop h
    filter_upwards [hl] with _ hl he
    obtain ⟨_, _, hh⟩ := hl he
    exact hh.exists_root he
  hyper h := by
    obtain ⟨_, _, hl⟩ := loop h
    filter_upwards [hl] with _ hl x hx
    obtain ⟨_, _, hh⟩ := hl ⟨_, hx.toTrapped⟩
    exact hh.hyper hx

end

/-!
# Sign test (Xa1.3)

Critical point method: similarly shoot for varying frequency gain.
As gain passes one the shot drift has an ordinary quadratic maximum,
by contact. Thus one can detect clearance, tangency, splitting,
and the size of splitting, all by the reading.
-/

section
namespace Device

open Bichar _root_.Set _root_.Filter Topology Ultra

/-- Local curvature factor as a function of frequency gain.
At unit gain, this is the shape. -/
def curve (D : Device) (g : Met) (P k : ℝ) : ℝ :=
  taut (D.shot g P k).1 (deriv (D.shot g P) k).1 /
    ((D.shot g P k).1.2 ⬝ᵥ D.dir) / k

variable {D : Device} {K : Set (V 3)}

section

variable {g : Met} {P k : ℝ}

lemma Armed.drift_deriv (h : D.Armed g P k (cage K)) (hk : 0 < k) :
    HasDerivAt (fun x => (D.shot g P x).2) ((1 - k) * D.curve g P k) k := by
  suffices (1 - k) * D.curve g P k = (deriv (D.shot g P) k).2 by
    rw [this]
    exact h.deriv_shot.snd
  apply mul_left_cancel₀ h.sign.ne
  rw [h.stationary hk, curve]
  field_simp [h.sign.ne]

lemma Armed.drift_root [RootsAPI] (h : D.Armed g P k (cage K))
    (hs : Setup g P K) (hk : 1 ≤ k) (hd : (D.shot g P k).2 = 0) :
    Up g P K (D.shot g P k).1 := by
  have hk' := lt_of_lt_of_le one_pos hk
  refine ⟨Root.of_shot hs.pos hs.period (h.path.mono interior_subset)
    ((h.p_target hk').trans (target_of_zero hd)), ?_⟩
  rw [h.mult_target hk']
  exact inv_le_one_of_one_le₀ hk

structure Crest (D : Device) (g : Met) (P : ℝ) (K : Set (V 3)) (a b : ℝ) : Prop where
  pos : 0 < a
  left : a < 1
  right : 1 < b
  armed : ∀ k ∈ Icc a b, D.Armed g P k (cage K)
  shape : ∀ k ∈ Icc a b, 0 < D.curve g P k

namespace Crest

variable {a b : ℝ} (h : D.Crest g P K a b)
include h

lemma cont : ContinuousOn (D.shot g P) (Icc a b) :=
  fun k hk => (h.armed k hk).cd_freq.continuousAt.continuousWithinAt

lemma slope (k : ℝ) (hk : k ∈ Icc a b) :
    HasDerivAt (fun x => (D.shot g P x).2) ((1 - k) * D.curve g P k) k :=
  (h.armed k hk).drift_deriv (h.pos.trans_le hk.1)

lemma inc : StrictMonoOn (fun k => (D.shot g P k).2) (Icc a 1) := by
  have hs : Icc a 1 ⊆ Icc a b := Icc_subset_Icc le_rfl h.right.le
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (h.cont.snd.mono hs)
  intro k hk
  have hk' := hs (interior_subset hk)
  rw [interior_Icc] at hk
  rw [(h.slope k hk').deriv]
  exact mul_pos (sub_pos.mpr hk.2) (h.shape _ hk')

lemma dec : StrictAntiOn (fun k => (D.shot g P k).2) (Icc 1 b) := by
  have hs : Icc 1 b ⊆ Icc a b := Icc_subset_Icc h.left.le le_rfl
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (h.cont.snd.mono hs)
  intro k hk
  have hk' := hs (interior_subset hk)
  rw [interior_Icc] at hk
  rw [(h.slope k hk').deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hk.1) (h.shape _ hk')

lemma peak (hk : k ∈ Icc a b) : (D.shot g P k).2 ≤ D.read g P := by
  rcases le_total k 1 with hl|hr
  · exact h.inc.monotoneOn ⟨hk.1,hl⟩ ⟨h.left.le,le_rfl⟩ hl
  · exact h.dec.antitoneOn ⟨le_rfl,h.right.le⟩ ⟨hr,hk.2⟩ hr

lemma expand (hk : k ∈ Ioc 1 b) :
    ∃ c ∈ Ioo 1 k, D.read g P - (D.shot g P k).2 = (k-1)^2 * D.curve g P c / 2 := by
  have hs : Icc 1 k ⊆ Icc a b := Icc_subset_Icc h.left.le hk.2
  obtain ⟨c,hc,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hk.1 (h.cont.snd.mono hs)
    (fun x hx => h.slope x (hs (Ioo_subset_Icc_self hx)))
    (fun x => (x-1)^2) (fun x => 2*(x-1)) (by fun_prop) (by
      intro x _
      simpa using ((hasDerivAt_id' x).sub_const 1).fun_pow 2)
  refine ⟨c,hc,?_⟩
  apply mul_left_cancel₀ (sub_pos.mpr hc.1).ne'
  unfold read
  linear_combination eq / 2

lemma signed [RootsAPI] (hs : Setup g P K) (hc : Crossing g P K)
    (hb : (D.shot g P b).2 < 0)
    (he : (∃ x, Trapped g K x) → ∃ x, Root g P K x)
    (hr : ∀ x, Root g P K x →
      (mult g 0 x P)⁻¹ ∈ Icc a b ∧ D.shot g P (mult g 0 x P)⁻¹ = (x,0)) :
    D.Signed g P K where
  neg hneg hn := by
    obtain ⟨x,hx⟩ := he hn
    obtain ⟨hk,eq⟩ := hr x hx
    have hle := h.peak hk
    rw [eq] at hle
    exact hneg.not_ge hle
  zero hz := by
    have ha := h.armed 1 ⟨h.left.le,h.right.le⟩
    apply (hc.cases_up (ha.drift_root hs le_rfl hz)).resolve_left
    exact fun hs => hs.lt.ne ((ha.mult_target one_pos).trans inv_one)
  pos hp := by
    have s := Icc_subset_Icc h.left.le (le_refl b)
    obtain ⟨k,hk,hd⟩ := intermediate_value_Icc' h.right.le (h.cont.snd.mono s) ⟨hb.le,hp.le⟩
    have hk' : 1 < k := hk.1.lt_of_ne (by rintro rfl; exact hp.ne' hd)
    have ha := h.armed k (s hk)
    have hm := ha.mult_target (one_pos.trans hk')
    have hlt : mult g 0 (D.shot g P k).1 P < 1 := hm.trans_lt (inv_lt_one_of_one_lt₀ hk')
    have hs := (hc.cases_up (ha.drift_root hs hk.1 hd)).resolve_right (fun ht => hlt.ne ht.neutral)
    refine ⟨_,hs,?_,?_,?_,?_⟩ <;> rw [hm, inv_inv]
    · exact fun _ hj => h.armed _ (Icc_subset_Icc h.left.le hk.2 hj)
    · exact h.cont.mono (Icc_subset_Icc h.left.le hk.2)
    · exact fun _ hj => hd ▸ h.dec ⟨hj.1,hj.2.le.trans hk.2⟩ hk hj.2
    · exact Prod.ext rfl hd

end Crest

end

structure Scene (D : Device) (g : Hy Met) (P : Hy ℝ) (K : Set (V 3))
    (g₀ : Met) (P₀ : ℝ) (e : Phase) (U : Set (V 4)) : Prop where
  center : D.Centered g₀ P₀ (cage K) e
  base : Setup g₀ P₀ K
  tangent : Tangency g₀ P₀ K e
  setup : Ev (Setup g P K)
  time : Tendsto @P uf (𝓝 P₀)
  cage_sub : cage K ⊆ U
  plus : Plus uf @g (fun _ => Corr.unit) g₀ U

namespace Scene

variable {g : Hy Met} {P : Hy ℝ} {g₀ : Met} {P₀ : ℝ} {e : Phase} {U : Set (V 4)}
  (h : D.Scene g P K g₀ P₀ e U)
include h

lemma scope : D.Endpoints (cage K) g₀ P₀ uf @g @P :=
  h.center.toArmed.of_plus (interior_subset.trans h.cage_sub) h.plus h.time

lemma freq : TendsCAt 1 uf (fun [_i : UIdx] => D.shot g P) (D.shot g₀ P₀) 1 :=
  h.scope.freq h.center.toArmed

lemma positive : 0 < D.shape g₀ P₀ :=
  h.center.pos_shape h.tangent

lemma curvature {k : Hy ℝ} (hk : Tendsto @k uf (𝓝 1)) :
    Tendsto (fun [_i : UIdx] => D.curve g P k) uf (𝓝 (D.shape g₀ P₀)) := by
  have hs := (h.freq.tendsto_apply hk).fst_nhds.snd_nhds
  have hd := ((h.freq.deriv_right (m := 0) (by simp)).tendsto_apply hk).fst_nhds.fst_nhds
  simpa only [div_one] using! ((hs.dotProduct hd).div
    (hs.dotProduct tendsto_const_nhds) h.center.sign.ne).div hk one_ne_zero

lemma uniform :
    ∃ r : ℝ, 0 < r ∧ Ev (0 < 1 - r ∧
      ∀ k ∈ Icc (1-r) (1+r), D.Armed g P k (cage K) ∧ D.shape g₀ P₀ / 2 < D.curve g P k) := by
  apply Tracking.underspill
  intro r hr
  have hl : Tendsto (fun [_i : UIdx] => 1 - r) uf (𝓝 1) := by
    simpa using hr.tendsto.const_sub 1
  have hu : Tendsto (fun [_i : UIdx] => 1 + r) uf (𝓝 1) := by
    simpa using hr.tendsto.const_add 1
  refine ev_and.mpr ⟨hl.eventually (lt_mem_nhds one_pos), ev_forall.mpr fun k => ?_⟩
  rw [ev_imp]
  intro hk
  have hk' : Tendsto @k uf (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hk.mono fun h => h.1) (hk.mono fun h => h.2)
  exact ev_and.mpr ⟨(h.scope.stable h.center.toArmed hk').armed,
    (h.curvature hk').eventually (lt_mem_nhds (half_lt_self h.positive))⟩

lemma crest :
    ∃ a b : ℝ, a < 1 ∧ 1 < b ∧ Ev (D.Crest g P K a b ∧ (D.shot g P b).2 < 0) := by
  obtain ⟨r,hr,hc⟩ := h.uniform
  let a := 1-r
  let b := 1+r
  have ha : a < 1 := sub_lt_self _ hr
  have hb : 1 < b := lt_add_of_pos_right _ hr
  refine ⟨a,b,ha,hb,?_⟩
  have hz : Tendsto (fun [_i : UIdx] => D.read g P) uf (𝓝 0) := by
    rw [← h.center.read_zero]
    exact (h.freq.tendsto_apply tendsto_const_nhds).snd_nhds
  have hd := half_pos h.positive
  have hm := sq_pos_of_pos (sub_pos.mpr hb)
  filter_upwards [hc, hz.eventually (gt_mem_nhds (half_pos (mul_pos hm hd)))]
    with i hi hi'
  have hh : D.Crest g P K a b :=
    ⟨hi.1,ha,hb,fun k hk => (hi.2 k hk).1, fun k hk => hd.trans (hi.2 k hk).2⟩
  refine ⟨hh, sub_lt_sub_iff_left (D.read g P) |>.mp ?_⟩
  obtain ⟨c,hc,eq⟩ := hh.expand ⟨hb,le_rfl⟩
  rw [eq, sub_zero]
  exact hi'.trans ((div_lt_div_iff_of_pos_right zero_lt_two).mpr
    (mul_lt_mul_of_pos_left (hi.2 c ⟨ha.le.trans hc.1.le,hc.2.le⟩).2 hm))

lemma through (t : ℝ) : Through g₀ U 0 e t := (h.tangent.stays t).mono h.cage_sub

lemma trapped {x : Hy Phase} (hx : Ev (Trapped g K x)) :
    Near (𝓝 e) x := by
  obtain ⟨y,hy,hxy⟩ := Limits.trapped_limit_impl h.base.compact h.cage_sub h.plus.toLite hx
  cases h.tangent.uniq y hy
  exact hxy

lemma gain {x : Hy Phase} (hx : Ev (Root g P K x)) :
    Tendsto (fun [_i : UIdx] => (mult g 0 x P)⁻¹) uf (𝓝 1) := by
  have hm := (Limits.near_mult h.plus.toLite (h.through P₀) (si := 0) tendsto_const_nhds
    (h.trapped (x := x) (hx.mono fun h => h.toTrapped)) h.time).tendsto
  rw [h.tangent.neutral] at hm
  simpa only [inv_one] using! hm.inv₀ one_ne_zero

lemma last {x : Hy Phase} (hx : Ev (Root g P K x)) :
    Ev (D.shot g P (mult g 0 x P)⁻¹ = (x,0)) := by
  have hb : D.ball ∈ 𝓝 (e,0) := by
    rw [← Prod.ext (show (D.shot g₀ P₀ 1).1 = (e, (0:ℝ)).1 from h.center.state_eq)
      h.center.read_zero]
    exact mem_interior_iff_mem_nhds.mp h.center.inside
  have hx' := (h.trapped (x := x) (hx.mono fun h => h.toTrapped)).tendsto
  filter_upwards [hx, (h.scope.stable h.center.toArmed (h.gain hx)).armed,
    (hx'.prodMk_nhds tendsto_const_nhds) hb] with i hi ha hb
  exact (ha.unique (x,0) hb (D.residual_root hi)).symm

lemma wrap : Wrap g P K Corr.unit P where
  setup := h.setup
  period := Ev.of_forall rfl
  periods := Ev.of_forall ⟨1,by simp⟩
  frozen i := by
    have hp := h.plus.congr (gi' := fun [_i : UIdx] => shift (i * P) g)
      (h.setup.mono fun hs => (shift_int_multiple hs.period i).symm) .rfl
    exact ⟨g₀,P₀,e,h.base,h.tangent,h.time,⟨U,h.cage_sub,hp.toLite⟩,⟨U,h.through,hp⟩⟩

lemma signed [RootsAPI] [WrapAPI] : Ev (D.Signed g P K) := by
  obtain ⟨a,b,ha,hb,hc⟩ := h.crest
  have hr : Ev (∀ x, Root g P K x →
      (mult g 0 x P)⁻¹ ∈ Icc a b ∧ D.shot g P (mult g 0 x P)⁻¹ = (x,0)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_and.mpr
      ⟨h.gain hx (Icc_mem_nhds ha hb), h.last hx⟩
  filter_upwards [hc,h.setup,h.wrap.crossing,h.wrap.exists_root,hr] with i hc hs hw he hr
  exact hc.1.signed hs hw hc.2 he hr

lemma drift {k : Hy ℝ} (hk : Tendsto @k uf (𝓝 1)) (hk' : Ev (1 < k))
    (hd : Ev ((D.shot g P k).2 = 0)) :
    Tendsto (fun [_i : UIdx] => (k - 1) / Real.sqrt (D.read g P)) uf
      (𝓝 (Real.sqrt (2 / D.shape g₀ P₀))) := by
  obtain ⟨a,b,ha,hb,hc⟩ := h.crest
  have : Ev (∃ c ∈ Ioo 1 k, D.read g P = (k-1)^2 * (D.curve g P c / 2)) := by
    filter_upwards [hc, hk', hd, hk.eventually (gt_mem_nhds hb)] with i hc h1 hd h2
    obtain ⟨c,hc,eq⟩ := hc.1.expand ⟨h1,h2.le⟩
    exact ⟨c,hc,by rwa [hd, sub_zero, mul_div_assoc] at eq⟩
  obtain ⟨c,hc⟩ := ev_exists.mp this
  have hc' : Tendsto @c uf (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hk (hc.mono fun h => h.1.1.le) (hc.mono fun h => h.1.2.le)
  apply (tendsto_const_nhds.div (h.curvature hc') h.positive.ne').sqrt.congr'
  filter_upwards [hc,hk'] with i hc hk
  change Real.sqrt (2 / _) = _
  have hn := sub_pos.mpr hk
  rw [hc.2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le,
    div_mul_eq_div_mul_one_div, div_self hn.ne', one_mul, one_div,
    ← Real.sqrt_inv, inv_div]

lemma offset {x : Hy Phase} (hx : Ev (Split g P K x)) :
    let v := Real.sqrt (2 / D.shape g₀ P₀) • D.axis g₀ P₀
    taut e v < 0 ∧
      Tendsto (fun [_i : UIdx] => (Real.sqrt (D.read g P))⁻¹ • (x - D.state g P)) uf (𝓝 v) := by
  constructor
  · rw [← h.center.state_eq, taut, Prod.smul_fst, dotProduct_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (div_pos zero_lt_two h.positive))
      (((div_pos_iff.mp h.positive).resolve_left fun h₁ => h.center.sign.not_gt h₁.2).1)
  let k : Hy ℝ := (mult g 0 x P)⁻¹
  have hr := hx.mono fun h => h.toRoot
  have hk : Tendsto @k uf (𝓝 1) := h.gain hr
  have hk' : Ev (1 < k) := hx.mono fun h =>
    (one_lt_inv₀ (h.stays _).lives.mult_pos).mpr h.lt
  have he : Ev (D.shot g P k = (x,0)) := h.last hr
  have hd := h.drift hk hk' (he.mono fun h => congrArg Prod.snd h)
  have ht : Tendsto (fun [_i : UIdx] => k - 1) uf (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hk.sub_const 1,
      hk'.mono fun h => (sub_pos.mpr h).ne'⟩
  have hm := (h.freq.tendsto_slope tendsto_const_nhds
    (w := 1) tendsto_const_nhds ht).fst_nhds
  apply (hd.smul hm).congr'
  filter_upwards [he,hk'] with i he hk
  rw [Prod.smul_fst, smul_smul, smul_eq_mul, mul_one, add_sub_cancel 1 k, he,
    div_mul_eq_mul_div, mul_inv_cancel₀ (sub_pos.mpr hk).ne', one_div]
  rfl

end Scene

end Device
end

public section

theorem makeSignAPI [WrapAPI] : SignAPI where
  signed hD hs₀ ht hs hP _ hU hg := by
    let := roots_api
    exact Device.Scene.signed ⟨hD,hs₀,ht,hs,hP,hU,hg⟩
  offset_limit hD hs₀ ht hs hP _ hU hg := Device.Scene.offset ⟨hD,hs₀,ht,hs,hP,hU,hg⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Pin.makeSignAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Pin.makeWrapAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin
