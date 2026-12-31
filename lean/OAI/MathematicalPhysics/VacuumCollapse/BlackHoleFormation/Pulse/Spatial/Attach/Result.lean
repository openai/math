module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SecantTool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.ReduceResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.WingBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Attach.Asymptotic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.FocusScale
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Reduce.Sources

/-!
# Attach the chest to the spatial end: assembly

Prepare the inputs to the normalized theorem: a critical profile for
each wing; left collar and Scri fields for the past wing. Verify their
bounds. And convert the theorem's output estimates to AP.

Also, thanks to persistence of the weighted estimates to all orders for
a single solution through the past wing, the asymptotic just computed on
Scri lets us apply the radial theorem for the echo.

The operator in the conclusion does not depend on the size and price
in paired comparisons. Once we fix aperture, regularity budget and target
angular momentum, it's just a function from incoming chests to solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Attach

set_option autoImplicit false

noncomputable section
open SmoothBranching

open AP Set Filter AP.Scri SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Combine incoming solutions with both critical profiles
(the future one by flip). -/
def prepare (A : ℝ) (c : Chest) : Sent :=
  let f := critical A c
  ⟨⟨collar A c, rail A c, Profile.critical f⟩, Profile.critical (Profile.flip f)⟩

theorem Ready.ok [KP.ModelTheory] [Seeley.Theory]
    {A : ℝ} {c : Chest} (h : Ready A c) :
    Sent.Ok A (prepare A c) :=
  ⟨h.seed (Profile.good h.datum), Profile.good h.datum.flip, Profile.flip_critical h.datum⟩

/-! ## Scri input -/

section
open SmoothBranching.Ultra.Extensions

variable {A : ℝ} {a : Hy (V 3)} {d α : Hy ℝ} {k : ℕ}
  {c : Hy (Bool → Chest)} {p : Hy Pt}

open Reduce

theorem insert {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (Bool → Sky → F)} (hf : Stable d k α blue f)
    (ht : Ev (0 ≤ p.t)) (hr : Ev p.Regular) (n : ℕ) {m : ℕ} (hm : m ≤ 16 * n) :
    Twin d k (α * σ p.t ^ m) (fun i z => Real.exp (-z.t) ^ n • f i (Real.exp (-z.t), z.q)) p := by
  obtain ⟨q, hq, hqn⟩ := near_regular hr
  have hy : Ev (Real.exp (-p.t) ∈ Icc (0 : ℝ) 1) :=
    ht.mono fun ht => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  obtain ⟨y, hy₀, hyn⟩ := isCompact_Icc.exists_near hy
  have j := hf.jet (x₀ := (y, q)) ⟨hy₀.1, hq⟩ (hyn.prodMk hqn)
    ((hy.mono fun h => h.1).and (hqn.ev (eventually_ne_nhds hq)))
  have jy := jet_weight_zero (k := k) (p := p) 16
  rw [show weight 0 16 = fun z => Real.exp (-z.t) from funext weight_16] at jy
  have b : σ p.t ^ 16 ≲ 1 := by simpa using decay ht (Nat.zero_le 16)
  have jq : JetAt .base k 1 Pt.q p :=
    .of_clm (L := ContinuousLinearMap.snd ℝ (ℝ × ℝ) Q)
      (Budget.bound_base.mpr (.const _)) (Budget.bound_base.mpr (AuxJet.near_fin hqn))
  have i := j.comp_right (r := fun z : Pt => (Real.exp (-z.t), z.q))
    (AuxJet.centered ((jy.mono (Budget.bound_base.mpr b)).prodMk jq))
  have jn := jet_weight_zero (k := k) (p := p) (16 * n)
  have e : weight 0 (16 * n) = fun z => Real.exp (-z.t) ^ n := funext fun z => by
    rw [weight_zero, pow_mul, ← weight_zero, weight_16]
  rw [e] at jn
  exact ((Twin.single jn).smul i).mono (((decay ht hm).mul (.refl α)).trans
    (.of_ev_eq (.of_forall (mul_comm ..))))

variable [KP.ModelTheory]

theorem Load.rim [Seeley.Theory] (h : Load A a d (k + 3) α c)
    (hp : Ev (Wing.past.domain A p)) (hr : Ev p.Regular) (hx : Ev (p.x = 0)) :
    Twin d k (α * σ p.t ^ 16) (fun i y => connErr a (rail A (c i)) (p.freeze y)) p ∧
    Twin d k (α * σ p.t ^ 31)
      (fun i y => Entropy.control .past (weylErr a (Profile.critical (critical A (c i)))
        (rail A (c i)) (p.freeze y))) p := by
  have ht : Ev (0 ≤ p.t) := hp.mono fun hp => Real.one_le_exp_iff.mp
    (((by norm_num : (1 : ℝ) ≤ 3).trans h.large).trans hp.1)
  have l := insert h.leading ht hr 1 (by decide : 16 ≤ _)
  simp only [pow_one] at l
  refine ⟨(l.add (insert h.rest ht hr 3 (by decide))).congr ?_,
    (insert h.light ht hr 2 (by decide)).congr ?_⟩
  all_goals
    intro i
    filter_upwards [h.ready, hp, hx] with _ h hp hx
    filter_upwards [continuousAt_snd.eventually_ne hp.2.2] with z hz
  · exact ((h i).residual a (p.freeze z) hx hz).1
  · exact ((h i).residual a (p.freeze z) hx hz).2

theorem Ready.deep {c : Chest} (h : Ready A c) (ht : Near atTop p.t) (hr : Ev p.Regular) :
    JetAt .base k (σ p.t ^ 30)
      (fun z => Real.exp (-z.t) ^ 3 • rest A c (Real.exp (-z.t), z.q)) p := by
  simpa only [one_mul] using (insert ((h.load (k := k + 3) 0).rest)
    (ht.ev (eventually_ge_atTop 0)) hr 3 (show 30 ≤ _ by decide)).left

end

/-! ## Moving conormal estimates between AP and cylinder variables -/

section
open AuxJet

/- `Spatial.Pt.zoom` is the same map as `AP.Pt.lens`, on a copy of the point space
where we think of the second coordinate as x instead of w. -/

variable {p : Hy AP.Pt} {p₀ : AP.Pt} {d α : Hy ℝ} {k : ℕ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Conormal estimates pull back by a smooth map that scales the
boundary defining function by a nonvanishing factor. -/
theorem lens {f : Hy (Bool → AP.Pt → F)}
    (hn : Near (𝓝 p₀) p) (g : AP.Pt → AP.Pt) (u : AP.Pt → ℝ)
    (hw : ∀ z, (g z).w = z.w * u z)
    (hg : ContDiffAt ℝ k g p₀) (hu : ContDiffAt ℝ k u p₀) (hne : u p₀ ≠ 0)
    (h : Twin d k α (fun i z => f i ((g p).lens z)) (g p)) :
    Twin d k α (fun i z => f i (g (p.lens z))) p := by
  let via (y z : AP.Pt) : AP.Pt :=
    let z' := y.lens z
    (((g z').v, (1 + z.w - y.w) * (u z' / u y) - 1 + (g y).w), (g z').u)
  have center (y : AP.Pt) (hy : u y ≠ 0) : via y y = g y := by
    dsimp only [via]
    rw [AP.Pt.lens_self, div_self hy, add_sub_cancel_right, mul_one, sub_self, zero_add]
  have cl : ContDiffAt ℝ k (Function.uncurry AP.Pt.lens) (p₀, p₀) :=
    AP.Pt.contDiff_lens.contDiffAt
  have ce : Function.uncurry AP.Pt.lens (p₀, p₀) = p₀ := AP.Pt.lens_self _
  have cd : ContDiffAt ℝ k (Function.uncurry via) (p₀, p₀) := by
    have a := (show ContDiffAt _ _ g _ from ce.symm ▸ hg).comp _ cl
    have b := (show ContDiffAt _ _ u _ from ce.symm ▸ hu).comp _ cl
    exact (a.fst.fst.prodMk
      (((((contDiffAt_const.add contDiffAt_snd.fst.snd).sub contDiffAt_fst.fst.snd).mul
        (b.div (hu.comp _ contDiffAt_fst) hne)).sub contDiffAt_const).add
        (hg.comp _ contDiffAt_fst).fst.snd)).prodMk a.snd
  have ne := hn.ev (hu.continuousAt.eventually_ne hne)
  apply (precomp h (ne.mono (center _)) (centered (near_param hn hn cd))).congr
  intro i
  filter_upwards [ne] with _ ne
  refine .of_forall fun z => congrArg (f i) (Prod.ext (Prod.ext rfl ?_) rfl)
  change (g _).w = (g p).w *
    (1 + ((1 + z.w - p.w) * (u (p.lens z) / u p) - 1 + (g p).w) - (g p).w)
  rw [add_sub_assoc, add_sub_cancel_right, add_sub_cancel, hw, hw]
  change p.w * (1 + z.w - p.w) * _ = _
  rw [mul_mul_mul_comm p.w (u p), mul_div_cancel₀ _ ne]

open Reduce

/-! ### Input: the overlapping collar

All variables stay bounded, including t itself (the left edge is at a
fixed time). Just convert conormal estimates via a boundary map. -/

def dest (A : ℝ) (p : Pt) : AP.Pt := toChest A p.ap

theorem Load.band {A : ℝ} {a : Hy (V 3)} {d α : Hy ℝ} {c : Hy (Bool → Chest)}
    {k n : ℕ} {H : Hy (Bool → Crit)} (h : Load A a d n α c) (hk : k ≤ n)
    (hh : Estimate.O α (critCost d k H))
    {p : Hy Pt} (hp : Ev (Wing.past.band A p)) (hr : Ev p.Regular) :
    Twin d k (α * σ p.t ^ Wing.past.h)
      (fun i y => connErr a (collar A (c i)) (p.zoom y)) p ∧
    Twin d k (α * σ p.t ^ Wing.past.κ)
      (fun i y => weylErr a (H i) (collar A (c i)) (p.zoom y)) p := by
  have ha : 0 < A := lt_of_lt_of_le (by norm_num) h.large
  obtain ⟨z, tI, w, hn⟩ := near_small (hp.mono fun hp => ((Wing.past_band_iff ha).mp hp).1)
    (hp.mono fun hp => hp.1.2.1) hr
  have cd : ContDiffAt ℝ k (dest A) z :=
    (((contDiffAt_ap z).fst.fst.add contDiffAt_const).prodMk (contDiffAt_ap z).fst.snd).prodMk
      (contDiffAt_ap z).snd
  have ce : ContDiffAt ℝ k (fun y : Pt => Real.exp (-y.t)) z :=
    contDiffAt_fst.fst.neg.exp
  have j := (h.slab (toChest_mem h.large ((Wing.past_band_iff ha).mpr ⟨tI, w⟩))
    (hn.map_nhds cd.continuousAt)
    (hp.mono fun hp => toChest_mem h.large hp)).of_le hk
  have t := lens hn (dest A) _ (fun _ => rfl) cd ce (Real.exp_ne_zero _) j
  have cl : ContDiffAt ℝ k (fun y : Pt => State.zoomL (Real.exp y.t)) z :=
    (State.contDiffAt_zoomL (Real.exp_pos _).ne').comp z contDiffAt_fst.fst.exp
  have e := (Twin.single (.of_near cl hn)).clm_apply t
  simp only [one_mul] at e
  simp_rw [Pi.sub_apply, map_sub, State.zoomL_apply] at e
  have j : Twin d k α (fun i y => cyl (collar A (c i)) (p.zoom y) - cyl (lk a) (p.zoom y)) p := e
  have g := small_zoom hn ((Twin.single (.of_near ce hn)).smul
    (critCost_iff.mp hh p (hp.mono fun hp => hp.1.2) hr))
  simp only [one_mul] at g
  exact ⟨j.fst.mono (small_bound hn _), (j.snd.sub g).mono (small_bound hn _)⟩

/-! ### Output: return to fixed zooms

Interior estimates and profile bounds are in cylinder variables.
Pass back to AP at any comparable but fixed scale. -/

variable {r : Hy ℝ}

theorem pull (hn : Near (𝓝 p₀) p) (hp : 0 < p₀.v) {f : Hy (Bool → Pt → F)}
    (h : Twin d k α (fun i z => f i ((place r p).zoom z)) (place r p)) :
    Twin d k α (fun i z => f i (place r (p.lens z))) p := by
  -- Compose with the time translation, which commutes with zoom,
  -- and with fromAP.
  apply lens (f := fun i z => f i (tick r z)) hn fromAP AP.Pt.v
    (fun z => mul_comm ..) (contDiffAt_fromAP hp) contDiffAt_fst.fst hp.ne'
  have j : JetAt .base k 1 id (fromAP p) :=
    .of_near contDiffAt_id (hn.map_nhds (contDiffAt_fromAP (k := k) hp).continuousAt)
  exact h.comp_right (r := tick r) (tick_jet r j)

theorem depth_weight (vp : 0 < p₀.v) (hn : Near (𝓝 p₀) p)
    (hw : Ev (0 < p.w)) :
    1 ≲ p.w ^ (-(5 / 4) : ℝ) ∧
    (place r p).x ^ (-(5 / 4) : ℝ) ≲ p.w ^ (-(5 / 4) : ℝ) := by
  have v : p.v ^ (-(5 / 4) : ℝ) ≲ 1 :=
    near_real (hn.fst.fst.map_nhds (continuousAt_id.rpow_const (Or.inl vp.ne')))
  have w : p.w ^ (5 / 4 : ℝ) ≲ 1 :=
    near_real (hn.fst.snd.map_nhds (continuousAt_id.rpow_const (Or.inr (by norm_num))))
  constructor
  · apply (w.mul (.refl (p.w ^ (-(5 / 4) : ℝ)))).congr _ (.of_forall (one_mul _))
    exact hw.mono fun h => by rw [← Real.rpow_add h, add_neg_cancel, Real.rpow_zero]
  · apply (v.mul (.refl (p.w ^ (-(5 / 4) : ℝ)))).congr _ (.of_forall (one_mul _))
    filter_upwards [hn.fst.fst.ev_pos vp, hw] with _ hv hw
    rw [← Real.mul_rpow hv.le hw.le]
    rfl

theorem focus_cmp {r : ℝ} (hr : 0 < r) (s : Raw) (a : V 3) {y : AP.Pt} (hy : 0 < y.v) :
    (focus r s y).conn - (baseline r a y).conn = Conn.zoomL y.v⁻¹ (connErr a s (place r y)) ∧
    (focus r s y).psi - (baseline r a y).psi = psiZoomL y.v⁻¹
      ((cyl s (place r y)).psi - (cyl (lk a) (place r y)).psi) := by
  have e : baseline r a y = focus r (lk a) y := by
    rw [focus, lk, KP.model_zoom _ _ hr.ne', mul_one]
    rfl
  simp only [e, focus, ← cyl_place _ hr hy, connErr, map_sub, State.zoom_conn, State.zoom_psi,
    and_self]

variable {a : Hy (V 3)} {s : Hy (Bool → Raw)}
variable {A : ℝ} {w : Wing} {H : Hy (Bool → Crit)}

theorem xrange : w.range ⊆ Icc (0 : ℝ) (7 / 5) := by
  cases w
  · exact subset_rfl
  · exact fun x hx => ⟨hx.1.le, hx.2.trans (by norm_num)⟩

theorem focusNear
    (hcrit : Estimate.O α (critCost d k H))
    (h : Estimate.O α (interiorCost w (w.domain A) a d k H s)) :
    FocusNear k w A a d α s := by
  intro r p h1 p₀ pos hn hs hx hw hu
  have vp : Ev (0 < p.v) := hn.fst.fst.ev_pos pos
  have hr := h1.mono (zero_lt_one.trans_le ·)
  have domain : Ev (w.domain A (place r p)) := by
    filter_upwards [hr, vp, hs, hx, hu] with _ hr vp hs hx hu
    exact ⟨hs.trans_eq (place_v hr vp).symm, hx,
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu.1)⟩
  have work : Ev (place r p).Work :=
    domain.mono fun h => ⟨xrange h.2.1, h.2.2⟩
  have depth : Ev (0 < (place r p).x) := by
    filter_upwards [vp, hw] with _ vp hw
    exact mul_pos vp hw

  obtain ⟨hc, hp⟩ := interiorCost_iff.mp h (place r p) domain hu depth
  have hc₀ := critCost_iff.mp hcrit (place r p) work hu
  have wt (j : ℕ) (hj : 8 ≤ j) :
      σ (place r p).t ^ j ≲ r ^ (-(1 / 2) : ℝ) := by
    have : (8 : ℝ) ≤ j := by exact_mod_cast hj
    exact sigma_decay (t := Real.log p.v) h1
      (hn.fst.fst.map_nhds (Real.continuousAt_log pos.ne')) (by linarith only [this])

  -- Focus component maps are uniformly bounded on jets.
  have hv : ContDiffAt ℝ k (fun q => q.v⁻¹) p₀ := contDiffAt_fst.fst.inv pos.ne'
  have well : Ev (∀ᶠ z in 𝓝 p, 0 < (p.lens z).v) :=
    vp.mono fun h => continuousAt_fst.fst.eventually (lt_mem_nhds h)
  constructor
  · have j : Twin d k 1 (fun _ q => Conn.zoomL q.v⁻¹) p :=
      .single (.of_near ((Conn.contDiffAt_zoomL (inv_ne_zero pos.ne')).comp p₀ hv) hn)
    have c := j.clm_apply (pull hn pos hc)
    simp only [one_mul] at c
    apply (c.mono (.mul (.refl _) (wt _ (by cases w <;> decide)))).congr
    exact fun i => (hr.and well).mono fun h => h.2.mono fun _ hz => (focus_cmp h.1 _ _ hz).1
  -- In Weyl, also recover the critical part.
  obtain ⟨wx0, wx⟩ := depth_weight (r := r) pos hn hw
  let b : Hy ℝ := (α * r ^ (-(1 / 2) : ℝ)) * p.w ^ (-(5 / 4) : ℝ)
  have we : α * (σ (place r p).t ^ w.κ * (place r p).x ^ w.maxVPower) ≲ b := by
    simp only [← mul_assoc]
    refine .mul (.mul (.refl _) (wt _ (by cases w <;> decide))) ?_
    cases w
    · simpa only [Wing.maxVPower, Real.rpow_zero] using wx0
    · exact wx
  have wc : σ (place r p).t ^ 16 * α ≲ b := by
    apply (Bound.of_ev_eq (.of_forall (mul_comm ..))).trans
    simpa only [mul_one] using (Bound.mul (Bound.refl α) (wt 16 (by decide))).mul wx0
  have c := ((Twin.single (jet_weight_zero 16)).smul hc₀).mono wc
  have q := small_zoom hn (c.comp_right (r := place r)
    (tick_jet r (.of_near (contDiffAt_fromAP pos) hn)))
  have y := (pull hn pos (hp.mono we)).add q
  simp only [show Pt.zoom = AP.Pt.lens from rfl, weight_16, weylErr, sub_add_cancel] at y
  have j : Twin d k 1 (fun _ q => psiZoomL q.v⁻¹) p :=
    .single (.of_near ((contDiffAt_psiZoomL (inv_ne_zero pos.ne')).comp p₀ hv) hn)
  have e := j.clm_apply y
  simp only [one_mul] at e
  apply e.congr
  exact fun i => (hr.and well).mono fun h => h.2.mono fun _ hz => (focus_cmp h.1 _ _ hz).2

end

/-! ## Assembly -/

variable {A : ℝ}

theorem Load.cost [KP.ModelTheory] [Seeley.Theory]
    {a : Hy (V 3)} {d α : Hy ℝ} {c : Hy (Bool → Chest)} {K : ℕ}
    (h : Load A a d (2 * (K + 1) + 3) α c) :
    Estimate.O α (seedCost .past A a d K (fun i => (prepare A (c i)).seed)) ∧
    Estimate.O α (critCost d K (fun i => (prepare A (c i)).crit)) := by
  have j := h.critical.of_le (Nat.le_succ _)
  have f : Estimate.O α (critCost d K (fun i => Profile.critical (critical A (c i)))) :=
    critCost_iff.mpr fun _ => Profile.jet j
  refine ⟨seedCost_iff.mpr ⟨f, ?_, fun _ _ => h.band (by omega) f⟩,
    critCost_iff.mpr fun _ => Profile.jet (Profile.stable_flip j)⟩
  intro p hp hr hx
  obtain ⟨t, u⟩ := h.rim hp hr hx
  exact ⟨t.of_le (by omega), u.of_le (by omega)⟩

namespace Ready

variable {c : Chest}

theorem fits (hpos : 0 < A) {W : Wings} (ok : Wings.Ok A W)
    (ext : Extends .past A (prepare A c).seed (W.raw .past)) :
    Wings.Fits A c W where
  toOk := ok
  collar _ hp := ext.band _ hp
  scri v q hv hq := by
    have eq := Real.exp_log (hpos.trans_le hv)
    let p : Pt := ((Real.log v, 0), q)
    have hp : Wing.past.domain A p :=
      ⟨hv.trans eq.ge, ⟨le_rfl, show (0 : ℝ) ≤ 7 / 5 by norm_num⟩, hq⟩
    have e : p.ap = ((v, 0), q) := by simp only [p, Pt.ap, Pt.x, Pt.t, Pt.q, eq, zero_mul]
    have hd := ext.foot p hp rfl
    rw [e] at hd
    exact hd

variable [KP.ModelTheory] [Seeley.Theory] (h : Ready A c)
include h

theorem exact_scri {u : Raw} (a : V 3)
    (ext : Extends .past A (prepare A c).seed u)
    (p : Pt) (ht : Real.log A ≤ p.t) (hq : p.q ≠ 0) :
    scriErr a u (c.finalCharge A) p =
      Real.exp (-p.t) ^ 3 • rest A c (Real.exp (-p.t), p.q) := by
  let z : Pt := ((p.t, 0), p.q)
  have hz : Wing.past.domain A z :=
    ⟨(Real.log_le_iff_le_exp h.pos).mp ht, ⟨le_rfl, show (0 : ℝ) ≤ 7 / 5 by norm_num⟩, hq⟩
  have ce : connErr a u z = connErr a (rail A c) z := by
    rw [connErr, connErr, cyl, ext.foot z hz rfl]; rfl
  have e : (fun q => (c.finalCharge A q).1) =ᶠ[𝓝 p.q] finalS A c.S :=
    (eventually_ne_nhds hq).mono fun _ hz => congrArg Prod.fst (h.charge hz)
  rw [scriErr, ce, (h.residual a z rfl hq).1, Radial.shear_congr e]
  exact add_sub_cancel_left _ _

theorem sense {u : Raw} {a : V 3}
    (ext : Extends .past A (prepare A c).seed u)
    (cost : ∀ k, PastCost A a (prepare A c).seed u k) :
    Sense A a u (c.finalCharge A) where
  works := ext.works
  smooth := h.charge_smooth
  interior k := by
    have e : Profile.critical (Radial.datum (c.finalCharge A)) = Profile.critical (critical A c) :=
      Profile.critical_ext fun q hq => by simp [Radial.datum, h.charge hq]
    rw [e]
    exact cost k
  scri _ p ht hr := by
    apply (h.deep ht hr).congr
    filter_upwards [ht.ev (eventually_gt_atTop (Real.log A)), hr] with _ ht hr
    have hq : p.q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hr.1)
    filter_upwards [continuousAt_fst.fst.eventually (le_mem_nhds ht),
      continuousAt_snd.eventually_ne hq] with z ht hq
    exact h.exact_scri a ext z ht hq

end Ready

theorem smaller {k K : ℕ} {α d : Hy ℝ} {H : Hy (Bool → Crit)}
    (h : k ≤ K) (hc : Estimate.O α (critCost d K H)) :
    Estimate.O α (critCost d k H) :=
  critCost_iff.mpr fun p hp pr => (critCost_iff.mp hc p hp pr).of_le h

theorem lower {k m : ℕ} {w : Wing} {a : Hy (V 3)} {d α : Hy ℝ}
    {u : Hy (Bool → Raw)} (hk : k ≤ m)
    (h : FocusNear m w A a d α u) : FocusNear k w A a d α u := by
  intro r p hr p₀ h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨j, j'⟩ := h r p hr p₀ h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨j.of_le hk, j'.of_le hk⟩

/-- Standard extraction for single chests. -/
theorem extract {n : ℕ} (P : V 3 → Chest → Prop)
    (h : ∀ {a : Hy (V 3)} {α : Hy ℝ}, BaseRegime a 1 α →
      ∀ {c : Hy Chest}, Ev (Enter n A a 1 α (fun _ => c)) → Ev (P a c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, ‖a‖ ^ 2 ≤ δ → ∀ c : Chest,
      c.Late ∞ (7 * A) → Chest.Near n (7 * A) c (Chest.target a) δ → P a c := by
  have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a, ‖a‖ ^ 2 ≤ δ → ∀ c : Chest,
      c.Late ∞ (7 * A) → Chest.Near n (7 * A) c (Chest.target a) δ → P a c := by
    rw [eventually_iff_near]
    intro α hn
    simp only [ev_forall, ev_imp]
    intro a ha c hc he
    have hp : Ev (0 < α) := hn.mem self_mem_nhdsWithin
    apply h ⟨.of_forall ⟨zero_lt_one, le_rfl⟩, hp,
      near_zero_iff.mp (hn.mono nhdsWithin_le_nhds),
      .of_le (.of_forall (sq_nonneg _)) ha⟩
    filter_upwards [hc, he, hp] with _ hc he hp
    exact ⟨fun _ => hc, fun _ => he, Chest.Near.self.weaken (by simpa using hp.le)⟩
  exact ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and this).exists

theorem single_cost {e : Estimate} (h : ∃ B, e.holds B) :
    Estimate.O 1 e := by
  obtain ⟨B, h⟩ := h
  exact ⟨B, .of_forall (by rintro _; simpa using h)⟩

public theorem apiProvider [KP.ModelTheory] [NormalTheory]
    [ContinuationTheory] [Seeley.Theory] [NiceProvider] [Entropy.Theory] :
    Spatial.API where
  solve := by
    refine ⟨Radial.receiver, fun k => ?_⟩
    filter_upwards [eventually_ge_atTop 3, NormalTheory.solve (k + 64)] with A ha hn
    obtain ⟨K, hK, F, R, hF⟩ := hn
    let n := 2 * (K + 1) + 3
    have hn : K ≤ n := by unfold n; omega

    -- Combine the prepared bounds and the normalized result once;
    -- each conclusion uses the relevant subset.
    have result := fun {a : Hy (V 3)} {d α : Hy ℝ} (base : BaseRegime a d α)
        {c : Hy (Bool → Chest)} (enter : Ev (Enter n A a d α c)) =>
      have L := load ha base enter
      have valid := L.ready
      have pre := L.cost
      have solve := hF base (s := fun i => prepare A (c i))
        (valid.mono fun h i => (h i).ok) pre.1 pre.2
      have fits := (solve.1.and solve.2.2.1).mono fun h i =>
        Ready.fits (lt_of_lt_of_le (by norm_num) ha) (h.1 i) (h.2 i)
      And.intro fits (And.intro (smaller hK (seedCost_iff.mp pre.1).1)
        (And.intro (smaller hK pre.2) solve.2))
    have hk : k ≤ k + 64 := Nat.le_add_right _ _
    refine ⟨n, fun a c => F a (prepare A c), hk.trans (hK.trans hn), ?_, ?_, ?_⟩
    · intro a d α base c enter
      obtain ⟨fits, r, s, -, -, p, q, m⟩ := result base enter
      refine ⟨fits, lower hk (focusNear r p), lower hk (focusNear s q), ?_⟩
      simp only [seamCost, Estimate.o_all, ev_and, and_imp, Estimate.o_jet] at m
      exact fun y hy hr => (m y hy hr).of_le hk
    · apply NiceProvider.nice (R := R) (k := k + 64) ha (by omega)
      intro a d α base c enter
      obtain ⟨fits, r, s, b, -, p, q, -⟩ := result base enter
      exact ⟨fits, b, _, _, r, s, p, q⟩
    · apply extract
      intro a α base c enter
      obtain ⟨-, -, -, -, ext, ⟨C, p⟩, -⟩ := result base enter
      filter_upwards [enter, ext, p] with _ enter ext p
      have v : Ready A c := ⟨ha, enter.late false⟩
      have persist := persist ha v.ok.seed (ext false) (fun _ => (v.load a).cost.1)
        (show 64 ≤ k + 64 by omega) (single_cost ⟨_, p⟩)
      have hs := v.sense (ext false) persist
      refine ⟨hs.smooth, ?_⟩
      exact fun k => Radial.hears hs k _
  thin {A c c' W W'} hA h h' hs {b} hb he p hp hx := by
    refine ContinuationTheory.thin ((by norm_num : (1 : ℝ) ≤ 3).trans hA)
      (h.works _) (h'.works _) (h.equiv _) (h'.equiv _) (h.safe _) (h'.safe _)
      ?_ b ?_ p hp hx
    · intro p hp hz
      have ap : p.ap = ((Real.exp p.t, 0), p.q) := by rw [Pt.ap, hz, zero_mul]
      rw [ap, h.scri _ _ hp.1 hp.2.2, h'.scri _ _ hp.1 hp.2.2]
      exact resumed_eq hs (fun q hq => he _ (anchor_mem hA hq) hb) _ hp.2.2
    · intro p hp hx
      rw [h.collar p hp, h'.collar p hp]
      exact he _ (toChest_mem hA hp) (toChest_wall hA hp hb hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Attach
