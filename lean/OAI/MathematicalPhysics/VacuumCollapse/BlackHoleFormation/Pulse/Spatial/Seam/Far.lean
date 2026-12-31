module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Track
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Recipe
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Residual
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Delay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Far geometry and reference estimates

Far out on the seam, we control the reference data and model,
in particular the gauge mismatch (`Far.residual_jet`).
`Far.in_harbor` verifies safety margins after the change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped AP.Reg SmoothBranching.Ultra.Grow

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

attribute [local ap_reg] ContDiffAt.log

open AP hiding Pt
open AP.Bundle

/-! ## Geometry of the reference leg: prices and limits

All estimates use ordinary cylinder derivatives in the displayed coordinates,
including angle. At points `p` tending out along the seam with
(x,q)→(x₀,u), q need not be normalized, only with nonzero limit.
The currency at p is `toll p` = exp(-15t/16). It pays e.g. for m=exp(-t) and tm.

Both ratio and gauge of the reference transition are priced at that scale
relative to flat values. The angle also; spin enters the transition.
The reference dashes safely into the interior past port, as do all
infinitesimal perturbations we will need.
-/

section Far
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.RealArith

open SmoothBranching.Ultra Set

def toll (p : Pt) := σ p.t ^ 15

lemma toll_pos (p) : 0 < toll p := pow_pos (Real.exp_pos _) _

/-- Far out the cylinder, with x limiting to the work interval. -/
structure Far (p : Hy Pt) (x : ℝ) (u : Q) : Prop where
  late : Near atTop p.t
  nx : Near (𝓝 x) p.x
  nu : Near (𝓝 u) p.q
  xv : x ∈ Ioo (0 : ℝ) (7 / 5)
  uv : u ≠ 0

/-- Spin in the small regime. -/
structure SmallAxis (a : Hy (V 3)) (α : Hy ℝ) : Prop where
  pos : Ev (0 < α)
  small : α ≺ 1
  axis : ‖a‖ ^ 2 ≲ α

variable {p q : Hy Pt} {A α : Hy ℝ} {a : Hy (V 3)} {x : ℝ} {u : Q} {k : ℕ}

lemma toll_shift (p q : Pt) : toll q = σ (q.t - p.t) ^ 15 * toll p := by
  rw [toll, toll, ← mul_pow]
  unfold σ
  rw [← Real.exp_add, ← add_div, neg_sub, sub_add_eq_add_sub, add_neg_cancel, zero_sub]

/-- Change of currency for a time shift. -/
lemma toll_move {d : ℝ} (h : Near (𝓝 d) (q.t - p.t)) : toll q ≲ toll p := by
  have c : Continuous σ := by unfold σ; fun_prop
  have hb := AuxJet.near_real ((h.map_nhds c.continuousAt).pow 15)
  ugrow [hb, show Ev (toll q = σ (q.t - p.t) ^ 15 * toll p) from .of_forall (toll_shift ..)]

lemma late_move {d : ℝ} (hp : Near atTop p.t) (h : Near (𝓝 d) (q.t - p.t)) :
    Near atTop q.t := by
  simpa only [Near, sub_add_cancel] using h.tendsto.add_atTop hp.tendsto

lemma regular_angle (hr : Ev p.Regular) : ∃ u ≠ (0 : Q), Near (𝓝 u) p.q := by
  obtain ⟨u, hu⟩ := exists_near_of_norm_le (C := 2) (x := p.q) (hr.mono fun h => h.2)
  have h : 1 / 2 ≤ ‖u‖ := (Near.const _).le hu.norm (hr.mono fun h => h.1)
  exact ⟨u, norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h), hu⟩

lemma port_late (hA : Near atTop A) (hp : Ev (Port A p)) : Near atTop p.t := by
  refine near_atTop.mpr fun c => ?_
  filter_upwards [hp, near_atTop.mp hA (Real.exp c)] with _ hp hc
  exact Real.exp_le_exp.mp (hc.trans hp.t.le)

lemma port_far (hA : Near atTop A) (hp : Ev (Port A p)) (hr : Ev p.Regular) :
    ∃ x u, Far p x u := by
  obtain ⟨u, h0, hu⟩ := regular_angle hr
  obtain ⟨x, ⟨lo, hi⟩, hx⟩ := isCompact_Icc.exists_near (x := p.x)
    (hp.mono fun hp => Ioo_subset_Icc_self hp.x)
  exact ⟨x, u, port_late hA hp, hx, hu, ⟨lt_of_lt_of_le (by norm_num) lo,
    lt_of_le_of_lt hi (by norm_num)⟩, h0⟩

lemma runway_far (hA : Near atTop A) (hp : Ev (Runway A p)) (hr : Ev p.Regular) :
    ∃ x u, Far p x u :=
  port_far hA (hp.mono fun hp => hp.port_here) hr

lemma SmallAxis.price (h : SmallAxis a α) : ‖a‖ ≲ Real.sqrt α := by
  ugrow [h.axis, h.pos]

lemma SmallAxis.vis (h : SmallAxis a α) : Visible k (fun _ => a) p 0 :=
  J.visible (JetAt.const (Budget.bound_base.mpr h.price)) (by ugrow [h.small])

lemma SmallAxis.neg (h : SmallAxis a α) : SmallAxis (-a) α :=
  ⟨h.pos, h.small, by simpa only [norm_neg] using h.axis⟩

lemma Visible.of_jet_sub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Hy E} {f g : Hy (E → F)} {v : F}
    (hg : Visible k g p v) (hf : J k α (fun z => f z - g z) p) (hs : α ≺ 1) :
    Visible k f p v := by
  simpa only [sub_add_cancel, zero_add] using (hf.visible hs).add hg

namespace Far

variable (h : Far p x u)
include h

lemma vx : Visible k Pt.x p x := Center.id.fst.snd.visible h.nx
lemma vu : Visible k Pt.q p u := Center.id.snd.visible h.nu

lemma close (hq : Close q p) : Far q x u :=
  ⟨late_move h.late hq.fst.fst, hq.fst.snd.near_left h.nx, hq.snd.near_left h.nu, h.xv, h.uv⟩

lemma work : Ev (∀ᶠ z in 𝓝 p, z.x ∈ Ioo (0 : ℝ) (7 / 5) ∧ z.q ≠ 0) := by
  filter_upwards [h.nx.open isOpen_Ioo h.xv, h.nu.ev_ne (.const _) h.uv] with _ hx hu
  filter_upwards [(continuous_fst.snd.continuousAt (x := p)).eventually (isOpen_Ioo.mem_nhds hx),
    continuous_snd.continuousAt.eventually_ne hu]
  exact fun _ => And.intro

lemma radius (hr : Ev (Runway A p)) : x ∈ Icc (94 / 100) (101 / 100) :=
  h.nx.closed isClosed_Icc (hr.mono fun hr => Ioo_subset_Icc_self hr.x)

lemma sigma : σ p.t ≺ 1 := by
  have ht : Near atTop (p.t / 16) := h.late.tendsto.atTop_div_const (by norm_num)
  apply near_zero_iff.mp
  simpa only [σ, neg_div] using ht.map Real.tendsto_exp_neg_atTop_nhds_zero

lemma small : toll p ≺ 1 := by
  unfold toll
  ugrow [h.sigma]

lemma eps (hs : SmallAxis a α) : α * toll p ≺ 1 := by ugrow [h.small, hs.small]

lemma t_big : 1 ≲ p.t := .of_le (.of_forall zero_le_one) (near_atTop.mp h.late _)

lemma delay_price : p.t * mass p ≲ toll p := by
  have ht : p.t ≲ (σ p.t)⁻¹ := by
    apply Bound.of_at 16
    filter_upwards [near_atTop.mp h.late 0] with _ ht
    rw [σ, ← Real.exp_neg, neg_div, neg_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg ht]
    rarith [Real.add_one_le_exp (p.t / 16)]
  have hm : Ev (mass p = σ p.t ^ 16) := .of_forall (by
    intro _
    rw [mass, σ, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring)
  unfold toll
  ugrow [ht, hm]

lemma mass_price : mass p ≲ toll p := by ugrow [h.delay_price, h.t_big]

lemma time_jet : J k p.t Pt.t p := by
  have hv : ‖p.t‖ ≲ p.t := by simp only [Real.norm_eq_abs]; ugrow []
  have e : Center k Pt.t p := Center.id.fst.fst
  simpa only [sub_add_cancel] using (e.jet.weaken h.t_big).add (.const (Budget.bound_base.mpr hv))

omit h in
lemma mass_self : J k (mass p) mass p := by
  have e : Center k Pt.t p := Center.id.fst.fst
  have hv : Visible k (fun z => z.t - p.t) p 0 := ⟨e.jet, by
    simp only [sub_self]; exact .const _⟩
  have hj := (hv.map (fun r => Real.exp (-r)) (by ap_reg)).jet.const_smul (.refl (mass p))
  simp only [mul_one, smul_eq_mul, mass, ← Real.exp_add, neg_sub, ← add_sub_assoc,
    neg_add_cancel, zero_sub] at hj
  exact hj

lemma mass_jet : J k (toll p) mass p := mass_self.weaken h.mass_price

lemma vm : Visible k mass p 0 := h.mass_jet.visible h.small

lemma delay_jet : J k (toll p) (fun z => z.t * mass z) p :=
  J.weaken (h.time_jet.mul mass_self (.const k)) h.delay_price

lemma w_jet : J k (toll p) (fun z => z.ap.w) p := by
  have a := h.vx.jet.mul h.mass_jet (.const k)
  simp only [one_mul] at a
  exact a

lemma red_jet : J k (toll p) (fun z => red z - 1 / 2) p :=
  h.w_jet.neg.congr (.of_forall (.of_forall fun z => by
    dsimp only; rw [red_eq]; ring))

lemma vred : Visible k red p (1 / 2) :=
  (Visible.const (1 / 2)).of_jet_sub h.red_jet h.small

lemma basic : Ev (∀ᶠ z in 𝓝 p, (0 < z.x ∧ z.q ≠ 0) ∧ 0 < red z) := by
  have hp := h.vred (k := 0)
  filter_upwards [h.work, hp.near.ev_pos (by norm_num), hp.jet.cd] with _ hw hr hc
  filter_upwards [hw, hc.continuousAt.eventually (lt_mem_nhds hr)] with z hw hr
  exact ⟨⟨hw.1.1, hw.2⟩, hr⟩

end Far

def flatR (x : ℝ) := 2 / x - 1

lemma flatR_mul (hx : x ≠ 0) : flatR x * x = 2 - x := by
  rw [flatR, sub_mul, div_mul_cancel₀ _ hx, one_mul]

lemma flatR_one : flatR 1 = 1 := by norm_num [flatR]

private def rErr (y : ℝ × ℝ × ℝ) :=
  4 * (Real.log ((1 - 2 * y.1 * y.2.1) / y.1) * y.2.1 + y.2.2)

private lemma rErr_cd (hx : x ≠ 0) : ContDiffAt ℝ ∞ rErr (x, 0) := by
  unfold rErr; ap_reg
  · exact hx
  · exact div_ne_zero (by simp) hx

private lemma refR_eq {p : Pt} (hx : 0 < p.x) (hr : 0 < red p) :
    refR p - flatR p.x = rErr (p.x, mass p, p.t * mass p) := by
  have hw : 0 < 1 - 2 * p.x * mass p := by
    rw [red_eq, ap_w] at hr
    rarith [hr]
  have e : Real.log ((1 - 2 * p.ap.w) / p.ap.w) =
      Real.log ((1 - 2 * p.x * mass p) / p.x) + p.t := by
    rw [ap_w, ← mul_assoc, ← div_div, Real.log_div (div_pos hw hx).ne' (mass_ne p),
      mass, Real.log_exp, sub_neg_eq_add]
  rw [refR, refV, Handoff.delay, e, ap_w, flatR, sub_mul, add_mul, ← div_div,
    div_mul_cancel₀ _ (mass_ne p), show p.ap.v * mass p = 1 from size_mass _]
  dsimp only [rErr]
  ring

def mirror (p : Pt) : Pt := ((p.t + Real.log (flatR p.x), 2 - p.x), p.q)

lemma mirror_cut {p : Pt} (hx : p.x = 1) : mirror p = p := by
  unfold mirror
  rw [hx, flatR_one, Real.log_one, add_zero, show (2 : ℝ) - 1 = 1 by norm_num]
  exact Prod.ext (Prod.ext rfl hx.symm) rfl

lemma Lit.ref_gap {p : Pt} (h : Lit p) (a) :
    (reference a p).t - p.t = Real.log (refR p) := by
  rw [← h.ratio_ref a, ratio, Real.log_exp]

namespace Far

variable (h : Far p x u)
include h

lemma flat_pos : 0 < flatR x := by
  rw [← mul_pos_iff_of_pos_right h.xv.1, flatR_mul h.xv.1.ne']
  rarith [h.xv.2]

lemma vflat : Visible k (fun z => flatR z.x) p (flatR x) :=
  h.vx.map flatR (by unfold flatR; ap_reg; exact h.xv.1.ne')

lemma refR_jet : J k (toll p) (fun z => refR z - flatR z.x) p := by
  refine (h.vx.vanish (h.mass_jet.prodMk h.delay_jet) h.small _ (rErr_cd h.xv.1.ne')
    (.of_forall fun _ => by simp [rErr])).congr ?_
  filter_upwards [h.basic] with _ hb
  filter_upwards [hb] with z hz
  exact refR_eq hz.1.1 hz.2

lemma vr : Visible k refR p (flatR x) := h.vflat.of_jet_sub h.refR_jet h.small

lemma lights : Ev (∀ᶠ z in 𝓝 p, Lit z) := by
  have hv := h.vr (k := 0)
  filter_upwards [h.basic, hv.jet.cd, hv.near.ev_pos h.flat_pos] with _ hb hc hp
  filter_upwards [hb, hc.continuousAt.eventually (lt_mem_nhds hp)] with z hz hr
  exact ⟨hz.1.1, hz.1.2, hz.2, (refR_pos_iff _).mp hr⟩

lemma lit : Ev (Lit p) := h.lights.mono fun hl => hl.self_of_nhds

lemma angle (ha : SmallAxis a α) :
    J k (toll p) (fun z => (reference a z).q - z.q) p := by
  refine (ha.vis.prod h.vu).vanish h.w_jet h.small
    (fun y => rotLift y.1.1 (Handoff.turn y.2) y.1.2 - y.1.2) ?_ ?_
  · ap_reg [contDiffAt_rotLift, Handoff.cd_turn]; norm_num
  · exact .of_forall fun _ => by simp [Handoff.turn, rotLift_zero]

lemma time_gap (a : Hy (V 3)) :
    J k (toll p) (fun z => (reference a z).t - z.t - Real.log (flatR z.x)) p := by
  refine (h.vr.mapSub h.vflat h.refR_jet Real.log
    (by ap_reg; exact h.flat_pos.ne')).congr ?_
  filter_upwards [h.lights] with _ hl
  filter_upwards [hl] with z hz
  rw [hz.ref_gap]

lemma radius_gap (a : Hy (V 3)) :
    J k (toll p) (fun z => (reference a z).x - (2 - z.x)) p := by
  have hm := h.refR_jet.mul h.vx.jet (.const k)
  simp only [mul_one] at hm
  refine hm.congr ?_
  filter_upwards [h.lights] with _ hl
  filter_upwards [hl] with z hz
  rw [ref_x, sub_mul, flatR_mul hz.x.ne']

lemma mirror_jet (ha : SmallAxis a α) :
    J k (toll p) (fun z => reference a z - mirror z) p := by
  have ht : J k (toll p) (fun z => (reference a z).t - (z.t + Real.log (flatR z.x))) p := by
    simpa only [sub_sub] using h.time_gap (k := k) a
  exact (ht.prodMk (h.radius_gap a)).prodMk (h.angle ha)

lemma shift_t (a : Hy (V 3)) :
    Visible k (fun z => (reference a z).t - z.t) p (Real.log (flatR x)) :=
  (h.vflat.map Real.log (by ap_reg; exact h.flat_pos.ne')).of_jet_sub (h.time_gap a) h.small

lemma shift_x (a : Hy (V 3)) :
    Visible k (fun z => (reference a z).x) p (2 - x) :=
  (h.vx.map (2 - ·) (by ap_reg)).of_jet_sub (h.radius_gap a) h.small

lemma shift_q (ha : SmallAxis a α) :
    Visible k (fun z => (reference a z).q) p u :=
  h.vu.of_jet_sub (h.angle ha) h.small

lemma ref_center (ha : SmallAxis a α) : Center k (reference a) p := by
  have ht : Center k (fun z => (reference a z).t) p := by
    have hh : Center k Pt.t p := Center.id.fst.fst
    simpa only [sub_add_cancel] using (h.shift_t a).center.add hh
  exact (ht.prod (h.shift_x a).center).prod (h.shift_q ha).center

lemma after_time (hq : Close q (reference a p)) :
    Near (𝓝 (Real.log (flatR x))) (q.t - p.t) := by
  have ht : Close q.t (reference a p).t := hq.fst.fst
  simpa only [zero_add, sub_add_sub_cancel] using
    Near.add ht (h.shift_t (k := 0) a).near

lemma after (ha : SmallAxis a α) (hr : Ev (Runway A p)) (hq : Close q (reference a p)) :
    Far q (2 - x) u := by
  obtain ⟨xl, xr⟩ := h.radius hr
  exact ⟨late_move h.late (h.after_time hq),
    hq.fst.snd.near_left (h.shift_x (k := 0) a).near,
    hq.snd.near_left (h.shift_q (k := 0) ha).near,
    ⟨by rarith [xr], by rarith [xl]⟩, h.uv⟩

lemma harbor_time (hr : Ev (Runway A p)) (hq : Close q (reference a p)) :
    Ev (|q.t - p.t| < 1 / 4) := by
  obtain ⟨xl, xr⟩ := h.radius hr
  refine (h.after_time hq).open (s := {x | |x| < 1 / 4})
    (isOpen_lt continuous_id.abs continuous_const) ?_
  change |Real.log (flatR x)| < _
  rw [abs_lt]
  constructor
  · refine lt_of_lt_of_le ?_ (Real.one_sub_inv_le_log_of_pos h.flat_pos)
    rw [lt_sub_comm, inv_eq_one_div, div_lt_iff₀ h.flat_pos,
      ← mul_lt_mul_iff_left₀ h.xv.1, mul_assoc, flatR_mul h.xv.1.ne']
    rarith [xr]
  · refine lt_of_le_of_lt (Real.log_le_sub_one_of_pos h.flat_pos) ?_
    rw [sub_lt_iff_lt_add, ← mul_lt_mul_iff_left₀ h.xv.1, flatR_mul h.xv.1.ne']
    rarith [xl]

lemma in_harbor (ha : SmallAxis a α) (hr : Ev (Runway A p)) (hq : Close q (reference a p)) :
    Ev (q ∈ harbor p) := by
  have f := h.after ha hr hq
  have hu := norm_pos_iff.mpr h.uv
  obtain ⟨xl, xr⟩ := h.radius hr
  have hm : 2 - x ∈ Ioo (93 / 100) (11 / 10) := ⟨by rarith [xr], by rarith [xl]⟩
  filter_upwards [h.harbor_time hr hq, f.nx.open isOpen_Ioo hm,
    (h.nu.norm.div (.const 2) (by norm_num)).ev_lt f.nu.norm (half_lt_self hu),
    f.nu.norm.ev_lt ((Near.const 2).mul h.nu.norm) (by rarith [hu])] with _ ht hx hl hu
  have ht' : q.t ∈ Icc (p.t - 1 / 4) (p.t + 1 / 4) := by
    obtain ⟨l, r⟩ := abs_lt.mp ht
    exact ⟨by rarith [l], by rarith [r]⟩
  exact ⟨⟨ht', Ioo_subset_Icc_self hx⟩, hl.le, hu.le⟩

lemma in_port (ha : SmallAxis a α) (hr : Ev (Runway A p)) (hq : Close q (reference a p)) :
    Ev (Port A q) := by
  filter_upwards [hr, h.in_harbor ha hr hq] with _ hr hm
  exact hr.harbor_in hm

end Far

lemma runway_lit (hA : Near atTop A) : Ev (∀ p, Runway A p → Lit p) := by
  have hreg : Ev (∀ p, Runway A p → p.Regular → Lit p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hr => ev_imp.mpr fun hg => ?_
    obtain ⟨_, _, h⟩ := runway_far hA hr hg
    exact h.lit
  exact hreg.mono fun h => (runway_strip A).induct (fun p hp hr _ => (h p hp hr).turn)

end Far

/-! ## Pricing spin and the gauge mismatch

After removing large translations, the model ingredients are bounded
with known limits. The reference gauge differs from flat at the
`toll` scale. And by first-order matching, the gauge mismatch
is quadratic in the spin kernel — hence costs at most α × toll².

These two prices are exactly what we need; in particular we will
not compare either exact metric to Schwarzschild at the mismatch price.
-/

section ModelPrice

open SmoothBranching.Ultra

variable {α : Hy ℝ} {p : Hy Pt} {a : Hy (V 3)} {x : ℝ} {u : Q} {k : ℕ}

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma J.of_eval [FiniteDimensional ℝ F] {x : Hy E} {f : Hy (E → F →L[ℝ] G)}
    (h : ∀ v : F, J k α (fun z => f z v) x) : J k α f x := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let T := (e.arrowCongr (ContinuousLinearEquiv.refl ℝ G)).trans
    (ContinuousLinearEquiv.piRing _)
  have ht : J k α (fun z => T (f z)) x := JetAt.pi (fun _ => h _)
  exact (ht.map T.symm.toContinuousLinearMap).congr
    (.of_forall (.of_forall fun z => (T.symm_apply_apply _).symm))

private lemma flat_of_first {m : E × F → G} {v : E}
    (hm : ContDiffAt ℝ ∞ m (v, 0))
    (h : ∀ b : F, m (v, 0) = 0 ∧ HasDerivAt (fun t : ℝ => m (v, t • b)) 0 0) :
    m (v, 0) = 0 ∧ ∀ b : F, fderiv ℝ m (v, 0) (0, b) = 0 := by
  refine ⟨(h 0).1, fun b => ?_⟩
  have hd : HasDerivAt (fun t : ℝ => (v, t • b)) (0, b) 0 :=
    (hasDerivAt_const ..).prodMk (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const b)
  exact ((hm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by simp)).unique (h b).2

end

namespace Far
open scoped AP.CR

variable (h : Far p x u)
include h

lemma spin_small (ha : SmallAxis a α) : Real.sqrt α * toll p ≺ 1 := by
  ugrow [ha.small, h.small]

omit h in
lemma spin_pay (ha : SmallAxis a α) : Real.sqrt α * toll p ≲ toll p := by
  ugrow [ha.small]

lemma kh_jet (ha : SmallAxis a α) :
    J k (Real.sqrt α * toll p) (kh a) p := by
  have ha' : J k (Real.sqrt α) (fun z => axis a z.q) p :=
    h.vu.vanish (.const (Budget.bound_base.mpr ha.price)) (by ugrow [ha.small])
      (fun y => axis y.2 y.1) (by ap_reg; exact h.uv)
      (.of_forall fun v => by simpa using axis_smul 0 0 v)
  have hh := (h.mass_jet.mul h.vm.jet (.const k)).smul ha' (.const k)
  suffices J k (Real.sqrt α * toll p) (fun z => (mass z * mass z) • axis a z.q) p from
    this.congr (.of_forall (.of_forall fun _ => by rw [kh, spinPair, sq]))
  exact J.weaken hh (by ugrow [])

lemma vk (ha : SmallAxis a α) : Visible k (kh a) p 0 :=
  (h.kh_jet ha).visible (h.spin_small ha)

lemma bias_jet (ha : SmallAxis a α) :
    J k (Real.sqrt α * toll p) (refB a) p :=
  h.vx.vanish (h.kh_jet ha) (h.spin_small ha) (fun y => bias y.1 y.2)
    (by ap_reg) (.of_forall fun _ => by simp [bias])

lemma vb (ha : SmallAxis a α) : Visible k (refB a) p 0 :=
  (h.bias_jet ha).visible (h.spin_small ha)

lemma vphase (ha : SmallAxis a α) :
    Visible k (phaseAt a) p (phase (1 / 2) x 0) :=
  (h.vred.prod (h.vx.prod (h.vk ha))).map (fun y => phase y.1 y.2.1 y.2.2)
    (by ap_reg; norm_num)

lemma gauge_jet (ha : SmallAxis a α) :
    J k (toll p) (fun z => referenceG a z - gauss (1 / 2) 0) p := by
  have hb : J k (toll p) (fun z => refB a z - 0) p := by
    simpa only [sub_zero] using (h.bias_jet ha).weaken (spin_pay ha)
  exact (h.vred.prod (h.vb ha)).mapSub (.const (1 / 2, 0)) (h.red_jet.prodMk hb)
    (fun y => gauss y.1 y.2) (by ap_reg; norm_num)

lemma vg (ha : SmallAxis a α) : Visible k (referenceG a) p (gauss (1 / 2) 0) :=
  (Visible.const _).of_jet_sub (h.gauge_jet ha) h.small

lemma vconn (ha : SmallAxis a α) :
    Visible k (modelConn a) p (linC 0 x 0) :=
  (h.vm.prod (h.vx.prod (h.vk ha))).map (fun y => linC y.1 y.2.1 y.2.2) (by ap_reg)

lemma vforms (ha : SmallAxis a α) :
    Visible k (fun z => (modelCode a z).1) p (encode x u (linC 0 x 0)) := by
  simp only [modelForms]
  exact (h.vx.prod (h.vu.prod (h.vconn ha))).map (fun y => encode y.1 y.2.1 y.2.2)
    (by ap_reg; exact ⟨h.xv.1.ne', h.uv⟩)

omit h in
private lemma psi_zero (x) : (lin 0 x 0).psi = 0 := by apring

lemma psi_jet (ha : SmallAxis a α) :
    J k (toll p) (fun z => (modelState a z).psi) p :=
  h.vx.vanish (h.mass_jet.prodMk ((h.kh_jet ha).weaken (spin_pay ha))) h.small
    (fun y => (lin y.2.1 y.1 y.2.2).psi) (by ap_reg) (.of_forall psi_zero)

attribute [local irreducible] mismatch residual

/-- Gauge mismatch is quadratic. -/
lemma residual_jet (ha : SmallAxis a α) :
    J k (α * toll p ^ 2) (residual a) p := by
  suffices hh : ∀ d : Pt, J k (α * toll p ^ 2) (fun z =>
      (((residual a z).1.1 d, (residual a z).1.2 d), (residual a z).2)) p from
    ((J.of_eval fun d => (hh d).fst.fst).prodMk
      (J.of_eval fun d => (hh d).fst.snd)).prodMk (hh 0).snd
  intro d
  let M (y : (ℝ × ℝ × Line) × KH) := mismatch y.1.1 y.1.2.1 y.1.2.2 y.2
  have hc (y : ℝ × ℝ × Line) (hx : y.2.1 ≠ 0) (hg : 0 < gap y.1 y.2.1) :
      ContDiffAt ℝ ∞ M (y, 0) := by
    unfold M; ap_reg; exact ⟨hx, hg⟩
  have hv := (h.vx.prod (h.vu (k := k))).map (fun y => line y.1 y.2 d) (by ap_reg; exact h.uv)
  let y : ℝ × ℝ × Line := (0, x, line x u d)
  have hx : y.2.1 ≠ 0 := h.xv.1.ne'
  have hg : 0 < gap y.1 y.2.1 := by norm_num [gap, y]
  have hh := (h.vm.prod (h.vx.prod hv)).vanish_sq (h.kh_jet ha) (h.spin_small ha) M
    (hc y hx hg) (by
      have cc : ContinuousAt (fun z => gap z.1 z.2.1) y := by unfold gap; fun_prop
      filter_upwards [(continuous_snd.fst.continuousAt (x := y)).eventually_ne hx,
        cc.eventually (lt_mem_nhds hg)] with z hx hg
      exact flat_of_first (hc z hx hg) fun b => first_mismatch z.2.2 b hx hg)
  refine (hh.weaken (by ugrow [ha.pos])).congr ?_
  filter_upwards [h.lights] with _ hl
  filter_upwards [hl] with z hz
  exact hz.residual_at a d

lemma residual_bound (ha : SmallAxis a α) :
    J k (α * toll p) (residual a) p :=
  (h.residual_jet ha).weaken (by ugrow [h.small])

lemma boost_gap (ha : SmallAxis a α) :
    J k (α * toll p)
      (fun z => boost (red z) (reference a z).x (modelConn a (reference a z)) - red z) p := by
  have hr := (h.vred (k := k)).map (fun r => 5 / 3 * (1 - r⁻¹)) (by ap_reg; norm_num)
  have re := (h.bias_jet ha (k := k)).map Complex.reCLM
  have im := (h.bias_jet ha (k := k)).map Complex.imCLM
  have sq := (re.mul re (.const k)).add (im.mul im (.const k))
  refine (J.weaken (hr.jet.mul sq (.const k)) (by ugrow [ha.pos, h.small])).congr ?_
  filter_upwards [h.lights] with _ hl
  filter_upwards [hl] with z hz
  rw [hz.ref_boost, add_sub_cancel_left]
  rfl

end Far

end ModelPrice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
