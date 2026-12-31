module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Single tube estimate

In the framework of Assembly (`Ticket`): given m, the smoothing of
a trial wave v, construct a correction in one tube. Aim at
`Desk.Local`. Then apply Assembly (including Smooth) for our final
general parametrix result `fix`, used by Mend and TrainAPI.

Strategy:
* In aligned coordinates (tube q; see Chart), integrate along the
  rays: `feed` reads off the RHS from m; `primitive` integrates it.
  `glow` is the result in the original coordinates. Multiply it by
  the high frequency phase-variation field B and cut off to q,
  obtaining our `repair`.
* Standard geometry first (hypotheses `Stage`): support, regularity,
  transport equation.
* Then nonstandard analysis including symbol hypotheses (`Ride`),
  angular estimate, L² accounting between domains. Use the transport
  equation plus algebra of Burst to kill the large potential term.
* `single_tube`: help ourselves to the chart when the tube is wide
  enough; otherwise no correction needed.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance
open ER Wave Set MeasureTheory Filter
open scoped Topology

variable {K : Scale}

/-- Clip upper time only in the estimate, not in the construction
of fields (which are defined through the last face of the slab). -/
def cabin (d : Desk) (q : Tube) : Box :=
  ⟨q.lo, run q.hi (min (q.hi 0) d.t)⟩

theorem in_cabin {d : Desk} {q : Tube} {z} :
    z ∈ (cabin d q).set ↔ z ∈ q.box ∧ z 0 ≤ d.t := by
  change (q.lo ≤ z ∧ z ≤ run _ _) ↔ (q.lo ≤ z ∧ z ≤ q.hi) ∧ _
  simp only [Pi.le_def, Fin.forall_fin_succ (n := 3), run, X.cons_zero, le_min_iff,
    X.cons_succ, X.tail]
  tauto

section
variable {q : Tube} (r : Rect q) {x : X 4}
include r

theorem Rect.unpack (hx : x ∈ q.image) :
    q.coord x ∈ q.box ∧ q.param (q.coord x) = x ∧ q.coord x 0 = x 0 := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [r.left hz]
  exact ⟨hz, rfl, (r.time z hz).symm⟩

theorem Rect.cabin {d : Desk} (hx : x ∈ q.image) (ht : x 0 ≤ d.t) :
    q.coord x ∈ (Proof.cabin d q).set := by
  obtain ⟨hz, _, he⟩ := r.unpack hx
  exact in_cabin.mpr ⟨hz, by rwa [he]⟩

end

/-! ## The construction -/
/-!
The `door` factors allow smooth cut-and-paste and integration
by parts on the cabin. The chart has margins such that they are
1 on the set of interest. `launch` is a different story:
if a packet might have to be launched when m is nonzero, we taper
in time. Then transport is inexact, but the hypotheses make the
packet field extremely small in this transition.
-/

def gate (a b : ℝ) (i : Fin 4) (z : X 4) :=
  Real.smoothTransition (a * (z i - b) - 1)

def door (d : Desk) (q : Tube) (i : Fin 3) (z : X 4) :=
  gate (8*d.H) (q.lo i.succ) i.succ z *
    gate (-(8*d.H)) (q.hi i.succ) i.succ z

open Classical in
def launch (d : Desk) (q : Tube) : X 4 → ℝ :=
  if d.shore ∨ q.lo 0 < d.a then fun _ => 1 else gate 2 (q.lo 0) 0

def cutoff (d : Desk) (q : Tube) (z : X 4) :=
  launch d q z * ∏ i, door d q i z

def instrument (p : Packet) (x) :=
  ((2 : ℝ)⁻¹ * (speed p x)⁻¹) • mic p x

def readout (d : Desk) (p : Packet) (q : Tube) (z : X 4) : Ten ℝ →L[ℝ] ℝ :=
  cutoff d q z • instrument p (q.param z)

def feed (d : Desk) (p : Packet) (q : Tube) (m : TenF) (z) :=
  readout d p q z (m (q.param z))

def primitive (d : Desk) (p : Packet) (q : Tube) (m : TenF) :=
  damp 0 (q.lo 0) (feed d p q m)

def glow (d : Desk) (p : Packet) (q : Tube) (m : TenF) :=
  primitive d p q m ∘ q.coord

def repair (d : Desk) (p : Packet) (q : Tube) (m : TenF) (k : ℝ) :=
  q.image.indicator (Flash.lamp p k (glow d p q m))

theorem gate_zero {a b i} {z : X 4} (h : z i = b) :
    gate a b i =ᶠ[𝓝 z] 0 := by
  have hc : Continuous (fun y : X 4 => a * (y i-b)-1) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (ge_mem_nhds (by simp [h] : a*(z i-b)-1 < 0))]
    with y hy
  exact Real.smoothTransition.zero_of_nonpos hy

theorem gate_one {a b i} {z : X 4} (h : 2 ≤ a * (z i - b)) :
    gate a b i z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-! ## Geometry -/

structure Stage (d : Desk) (p : Packet) (q : Tube) (m : TenF) (k : ℝ) : Prop
    extends d.Entry k, d.Line k p, Chart p d.H q where
  clear : d.Clear k m
  reader : COn 3 (Proof.readout d p q) q.box
  coords : COn 2 q.coord q.image
  params : COn 3 q.param q.box
  field : COn 2 (p.B k) (d.D ∩ p.image)
  swiftly : ∀ x ∈ p.image, Proof.speed p x ≠ 0
  rim : d.shore → ∀ z ∈ q.box, Cyl.rad (q.param z) = d.R → pd 0 (Cyl.rad ∘ q.param) z < 0

namespace Stage
open StableAttractors.Extensions
variable {d : Desk} {p : Packet} {q : Tube} {m : TenF} {k : ℝ}
  (h : Stage d p q m k) {z x : X 4}
include h

theorem off_floor (hx : x ∈ p.image) (ht : x 0 ≤ d.t) (hf : x ∉ d.floor) :
    m =ᶠ[𝓝 x] 0 := by
  rcases lt_or_ge (x 0) d.a with hlt | hge
  · exact h.clear.early x (hlt.trans (lt_add_of_pos_right _ (inv_pos.mpr h.kpos)))
  have ho : x ∉ Cyl.tube d.R := fun hh => hf ⟨⟨hge, ht⟩, hh⟩
  have hs : d.shore := by
    by_contra hs
    exact ho ((h.surgery hs).2.2 hx)
  exact h.clear.support (h.shore hs) x ht (lt_of_not_ge ho).le

theorem param_facts (hz : z ∈ (cabin d q).set) :
    q.param z ∈ p.image ∧ q.param z 0 ≤ d.t := by
  obtain ⟨hz, ht⟩ := in_cabin.mp hz
  exact ⟨h.sub ⟨z, hz, rfl⟩, by rwa [h.time z hz]⟩

theorem feed_reg : COn 3 (feed d p q m) (cabin d q).set := by
  intro z hz
  obtain ⟨hx, ht⟩ := h.param_facts hz
  have hm : CAt 3 m (q.param z) := by
    by_cases hf : q.param z ∈ d.floor
    · exact h.clear.reg _ hf
    exact contDiffAt_const.congr_of_eventuallyEq (h.off_floor hx ht hf)
  have hz' := (in_cabin.mp hz).1
  exact (h.reader _ hz').clm_apply (hm.comp _ (h.params _ hz'))

theorem feed_zero (hz : z ∈ q.box) (hm : m =ᶠ[𝓝 (q.param z)] 0) :
    feed d p q m =ᶠ[𝓝 z] 0 := by
  filter_upwards [(h.param _ hz).continuousAt.eventually hm] with y hy
  simp [feed, hy]

theorem start_feed (hz : z ∈ (cabin d q).set) (he : z 0 = q.lo 0) :
    feed d p q m =ᶠ[𝓝 z] 0 := by
  have hb := (in_cabin.mp hz).1
  obtain ⟨hx, ht⟩ := h.param_facts hz
  by_cases hv : d.shore ∨ q.lo 0 < d.a
  · apply h.feed_zero hb
    apply h.off_floor hx ht
    rintro ⟨ht', hr⟩
    have et := (h.time z hb).trans he
    rcases hv with hs | hearly
    · exact ((h.enters hs).outside _ hx (et.trans h.start)).not_ge hr
    · exact (et.trans_lt hearly).not_ge ht'.1
  · filter_upwards [gate_zero (a := 2) he] with y hy
    simp [feed, readout, cutoff, launch, hv, hy]

omit h in
theorem side_feed (i : Fin 3)
    (he : z i.succ = q.lo i.succ ∨ z i.succ = q.hi i.succ) :
    feed d p q m =ᶠ[𝓝 z] 0 := by
  have hd : door d q i =ᶠ[𝓝 z] 0 := by
    rcases he with he | he
    · filter_upwards [gate_zero (a := 8*d.H) he] with y hy
      simp [door, hy]
    · filter_upwards [gate_zero (a := -(8*d.H)) he] with y hy
      simp [door, hy]
  filter_upwards [hd] with y hy
  have hh : ∏ i, door d q i y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hy
  simp [feed, readout, cutoff, hh]

theorem adm_feed : Admissible (cabin d q) (feed d p q m) where
  reg := h.feed_reg
  start _ := h.start_feed
  sides _ _ i he := side_feed i he

theorem adm_primitive : Admissible (cabin d q) (primitive d p q m) := h.adm_feed.damped 0

theorem glow_reg (hx : x ∈ q.image) (ht : x 0 ≤ d.t) :
    CAt 2 (glow d p q m) x :=
  ((h.adm_primitive.reg _ (h.toRect.cabin hx ht)).lower (by decide)).comp _ (h.coords _ hx)

/-! Packing the correction into the tube: the primitive vanishes
near spatial sides and initial face. Treat the terminal face
separately (field dark there). -/

theorem vanishes (hx : x ∈ q.image) (hv : primitive d p q m =ᶠ[𝓝 (q.coord x)] 0) :
    Flash.lamp p k (glow d p q m) =ᶠ[𝓝 x] 0 ∧ repair d p q m k =ᶠ[𝓝 x] 0 := by
  have h₁ : Flash.lamp p k (glow d p q m) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(h.coord _ hx).continuousAt.eventually hv] with y hy
    change primitive d p q m (q.coord y) • p.B k y = 0
    simp [hy]
  refine ⟨h₁, ?_⟩
  filter_upwards [h₁] with y hy
  by_cases he : y ∈ q.image
  · exact (indicator_of_mem he _).trans hy
  · exact indicator_of_notMem he _

theorem outside (hx : x ∉ q.image) : repair d p q m k =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.toRect.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact indicator_of_notMem hy _

theorem patch (hx : x ∈ q.image) (ht : x 0 ≤ d.t) (he : x 0 ≠ q.hi 0) :
    repair d p q m k =ᶠ[𝓝 x] Flash.lamp p k (glow d p q m) := by
  obtain ⟨hz, hb, ht'⟩ := h.toRect.unpack hx
  by_cases hv : primitive d p q m =ᶠ[𝓝 (q.coord x)] 0
  · obtain ⟨ha, hb⟩ := h.vanishes hx hv
    exact hb.trans ha.symm
  have hi : q.coord x ∈ interior q.box := by
    rw [Tube.box, ← pi_univ_Icc, interior_pi_set finite_univ]
    intro i _
    simp only [interior_Icc]
    have hm : q.coord x i ≠ q.lo i ∧ q.coord x i ≠ q.hi i := by
      have c := h.toRect.cabin hx ht
      cases i using Fin.cases with
      | zero => exact ⟨mt (h.adm_primitive.start _ c) hv, by rwa [ht']⟩
      | succ i =>
        have e := mt (h.adm_primitive.sides _ c i) hv
        exact not_or.mp e
    exact ⟨(hz.1 i).lt_of_ne hm.1.symm, (hz.2 i).lt_of_ne hm.2⟩
  have hm := h.toRect.interior hi
  rw [hb] at hm
  filter_upwards [hm] with y hy
  exact indicator_of_mem hy _

theorem end_zero (hx : x ∈ q.image) (ht : x 0 ≤ d.t) (he : x 0 = q.hi 0) :
    repair d p q m k =ᶠ[𝓝 x] 0 ∧ kick p k x = 0 := by
  rw [h.finish] at he
  have hs : d.shore := by
    by_contra hs
    exact ((h.surgery hs).2.1.not_ge (by rwa [← he]))
  obtain ⟨r, hr, hh⟩ := (h.enters hs).ends
  rw [← he] at hr
  refine ⟨?_, (dark (hh x (h.sub hx) hr.le)).2⟩
  filter_upwards [(continuous_apply 0).continuousAt.eventually (le_mem_nhds hr)] with y hy
  by_cases hm : y ∈ q.image
  · rw [repair, indicator_of_mem hm]
    change glow d p q m y • p.B k y = 0
    rw [(dark (hh y (h.sub hm) hy)).1, smul_zero]
  exact indicator_of_notMem hm _

theorem repair_reg : COn 2 (repair d p q m k) d.D := by
  intro x hx
  have ht := (h.area hx).1.2
  by_cases hm : x ∈ q.image
  · by_cases he : x 0 = q.hi 0
    · exact contDiffAt_const.congr_of_eventuallyEq (h.end_zero hm ht he).1
    · exact ((h.glow_reg hm ht).smul (h.field x ⟨hx, h.sub hm⟩)).congr_of_eventuallyEq
        (h.patch hm ht he)
  exact contDiffAt_const.congr_of_eventuallyEq (h.outside hm)

/-! Rim support in the shore case: the rays point inward, so for a
point outside, the ray stayed outside all along. -/

theorem protect (ht : x 0 ≤ d.t) (hx : x 0 < d.a + k⁻¹ ∨ d.shore ∧ d.R ≤ Cyl.rad x) :
    repair d p q m k =ᶠ[𝓝 x] 0 := by
  by_cases hout : x ∉ q.image
  · exact h.outside hout
  have hm := not_not.mp hout
  refine (h.vanishes hm ?_).2
  obtain ⟨hz, he, ht'⟩ := h.toRect.unpack hm
  set z := q.coord x
  apply damp_zero
  intro t ht₀
  rw [uIcc_of_le (hz.1 0)] at ht₀
  have hg r (hr : r ∈ Icc t (z 0)) : run z r ∈ q.box :=
    Box.run (b := ⟨q.lo, q.hi⟩) hz (mem_uIcc_of_le (ht₀.1.trans hr.1) hr.2)
  have hzt := hg t ⟨le_rfl, ht₀.2⟩
  have ht₁ : q.param (run z t) 0 ≤ x 0 := by
    rw [h.time _ hzt, ← ht']; exact ht₀.2
  apply h.feed_zero hzt
  rcases hx with hx | ⟨hs, hx⟩
  · exact h.clear.early _ (ht₁.trans_lt hx)
  refine h.clear.support (h.shore hs) _ (ht₁.trans ht) ?_
  let f := (Cyl.rad ∘ q.param) ∘ run z
  have hend : d.R ≤ f (z 0) := by
    have he' : run z (z 0) = z := by simp [run]
    simpa [f, he', show q.param z = x from he] using hx
  change d.R ≤ f t
  rcases ht₀.2.eq_or_lt with ht | ht
  · exact ht.symm ▸ hend
  refine le_of_not_gt fun hlow => hend.not_gt (OneWay.down ht ?_ ?_ hlow.le)
  · intro r hr
    apply ContinuousAt.continuousWithinAt
    have hc : Continuous (run z) := continuous_id.xcons continuous_const
    exact (Cyl.continuous_rad.continuousAt.comp
      (h.param _ (hg r hr)).continuousAt).comp hc.continuousAt
  · intro r hr hr'
    refine ⟨_, h.rim hs _ (hg r hr) hr', ?_⟩
    have hpos : 0 < Cyl.rad (q.param (run z r)) := by
      change Cyl.rad (q.param (run z r)) = d.R at hr'
      rw [hr']; exact zero_lt_one.trans_le h.input.radius.1
    exact ((Cyl.rad_cAt hpos).diff1.comp _ (h.param _ (hg r hr)).diff1).along_time

theorem payee : d.Payee k (repair d p q m k) :=
  ⟨h.repair_reg, fun _ ht he => h.protect ht (.inl he),
    fun hs _ ht hr => h.protect ht (.inr ⟨hs, hr⟩)⟩

/-! The transport identity. -/

theorem open_door (hx : x ∈ q.image) (hm : p.margin x d.H⁻¹) (i) :
    door d q i (q.coord x) = 1 := by
  obtain ⟨ha, hb⟩ := (h.cover x (h.sub hx) hm).2 i
  have he : 2 = (8*d.H)*(2*step d.H) := by
    have hp := h.pos
    unfold step; field_simp
  have hp : 0 ≤ 8*d.H := mul_nonneg (by norm_num) h.pos.le
  have h₁ : gate (8*d.H) (q.lo i.succ) i.succ (q.coord x) = 1 :=
    gate_one (he.le.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr ha) hp))
  rw [door, h₁, one_mul]
  apply gate_one
  rw [neg_mul, ← mul_neg, neg_sub]
  exact he.le.trans (mul_le_mul_of_nonneg_left (le_sub_comm.mp hb) hp)

theorem full (hx : x ∈ d.D ∩ q.image) (hi : ¬ ‖kick p k x‖ ≤ k⁻¹ ^ 2) :
    cutoff d q (q.coord x) = 1 := by
  have hm : p.margin x d.H⁻¹ := by
    by_contra hn
    rw [(dark (h.models.sides x ⟨hx.1, h.sub hx.2⟩ hn)).2, norm_zero] at hi
    exact hi (sq_nonneg _)
  rw [cutoff, Finset.prod_eq_one (fun _ _ => h.open_door hx.2 hm _), mul_one]
  unfold launch
  split
  · rfl
  next he =>
    rw [h.start] at he ⊢
    push Not at he
    have hbeg := (h.surgery he.1).1.resolve_left (not_lt.mpr he.2)
    have ht : p.lo 0 + 1 < x 0 := by
      by_contra! ht
      exact hi ((hbeg x ⟨hx.1, h.sub hx.2⟩ ht _).bound [Sum.inr (), Sum.inr ()] (by simp))
    apply gate_one
    rw [(h.toRect.unpack hx.2).2.2]
    linarith only [ht]

theorem transport (hx : x ∈ d.D ∩ q.image) :
    ‖kick p k x‖ ≤ k⁻¹ ^ 2 ∨
    2 * (cone p x).bil (grad4 (glow d p q m) x) (xi p x) = mic p x (m x) := by
  refine or_iff_not_imp_left.mpr fun hi => ?_
  have hz := h.toRect.cabin hx.2 (h.area hx.1).1.2
  obtain ⟨hb, he, -⟩ := h.toRect.unpack hx.2
  have hn := h.swiftly _ (h.sub hx.2)
  have ht := h.toChart.transport hb ((h.adm_primitive.reg _ hz).diff (by decide)) (by rwa [he])
  rw [he] at ht
  have hd : pd 0 (primitive d p q m) (q.coord x) = feed d p q m (q.coord x) := by
    simpa [cabin, primitive] using damp_eq 0 (fun r hr => h.feed_reg _ (Box.run hz hr))
  rw [glow, ht, hd, feed, readout, h.full hx hi, he, one_smul, instrument]
  simp only [smul_apply, smul_eq_mul]
  field_simp

end Stage

/-! ## Estimates in the cabin -/

structure Ride (K : Scale) (d : ℋ Desk) (p : ℋ Packet) (q : ℋ Tube) (m : ℋ TenF) : Prop
    extends Ticket K d p where
  atlas : Atlas K p d.H q
  clear : Ev (d.Clear K.val m)

variable {d : ℋ Desk} {p : ℋ Packet} {q : ℋ Tube} {m : ℋ TenF} {x z : ℋ (X 4)}
/-- Quiet sides (a narrow tube may consist entirely of these);
also used at the final face in the shore case. -/
theorem Ticket.quiet (t : Ticket K d p) :
    Ev (∀ x ∈ d.D ∩ p.image, ¬ p.margin x d.H⁻¹ ∨ kick p K.val x = 0 →
      ‖d.e x‖ ≤ gain K.val * ‖d.v x‖) := by
  refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun hm => saved (Ev.all (norm_nonneg _)) ?_
  refine ((t.flash hx).quiet (v := d.v) (by dominance) (Flash.quiet_kick ?_)).congr ?_
  · evt [t.line, hx, hm] with l hx hm
    have hz := hm.elim (fun h => (dark (l.models.sides x hx h)).2) id
    rw [hz, norm_zero]; positivity
  · evt [t.line, hx] with l hx; exact (l.error x hx).symm

namespace Ride

variable (h : Ride K d p q m)
include h

omit h in
theorem gate_sym {a b : ℋ ℝ} (i) (ha : K.g.Dom a 1) : K.g.Sym 4 (gate a b i) z 1 1 := by
  have hl : K.g.Drift 4 (fun y => a * y i) z 1 1 := by
    refine Gauge.Drift.of_linear (a • (ContinuousLinearMap.proj i : X 4 →L[ℝ] ℝ)) ?_
    intro j
    change K.g.Dom (a * axis (X 4) j i) (1*1)
    dominance
  apply Gauge.Drift.smoothTransition
  apply Gauge.Drift.sub _ (.const 1)
  simp only [mul_sub]
  exact hl.sub (.const _)

theorem cutoff_sym : K.g.Sym 4 (cutoff d q) z 1 1 := by
  have hl : K.g.Sym 4 (launch d q) z 1 1 := by
    by_cases hl : Ev (d.shore ∨ q.lo 0 < d.a)
    · refine (Gauge.Sym.fixed 1).congr ?_
      evt [hl] with h; simp [launch, h]
    · refine (gate_sym (b := q.lo 0) 0 (show K.g.Dom (2 : ℋ ℝ) 1 by dominance)).congr ?_
      evt [Ev.not_iff.mpr hl] with h
      rw [launch, ite_eq_right h]
  have hd (i) : K.g.Sym 4 (door d q i) z 1 1 := by
    have ha : K.g.Dom (8*d.H) 1 := by dominance only [h.overhead]
    unfold door
    simpa using (gate_sym _ ha).mul (gate_sym _ ha.neg)
  unfold cutoff
  simpa using hl.mul (Gauge.Sym.prod Finset.univ (s := 1) (fun i _ => hd i))

theorem instrument_sym (hx : Ev (x ∈ p.image)) :
    K.g.Sym 4 (instrument p) x 1 1 := by
  unfold instrument
  simpa using ((Gauge.Sym.fixed ((2 : ℝ)⁻¹)).mul (h.optics.invspeed_sym hx)).smul
    (h.optics.mic_sym hx)

theorem readout_sym (hz : Ev (z ∈ q.box)) : K.g.Sym 4 (readout d p q) z 1 1 := by
  unfold readout
  simpa only [one_mul, Function.comp_def] using h.cutoff_sym.smul
    ((h.instrument_sym (h.atlas.point hz)).comp (h.atlas.param z hz).fits_one)

theorem stage : Ev (Stage d p q m K.val) := by
  have hr : Ev (COn 3 (readout d p q) q.box) :=
    Ev.forall_imp.mpr fun _ hz => (h.readout_sym hz).uc 3 (by decide)
  have hc : Ev (COn 2 q.coord q.image) :=
    Ev.forall_imp.mpr fun _ hx => (h.atlas.coord _ hx).uc 2 (by decide)
  have hp : Ev (COn 3 q.param q.box) :=
    Ev.forall_imp.mpr fun _ hz => (h.atlas.param _ hz).uc 3 (by decide)
  have hf : Ev (COn 2 (p.B K.val) (d.D ∩ p.image)) :=
    Ev.forall_imp.mpr fun _ hx => (h.flash hx).B_reg
  have hs : Ev (∀ x ∈ p.image, speed p x ≠ 0) :=
    Ev.forall_imp.mpr fun _ hx => (h.optics.swift hx).ne_zero
  have hi : Ev (d.shore → ∀ z ∈ q.box, Cyl.rad (q.param z) = d.R → pd 0 (Cyl.rad ∘ q.param) z < 0) :=
    Ev.imp_iff.mpr fun hs => h.atlas.inward h.optics
      (h.valid.mono fun h => zero_lt_one.trans_le h.input.radius.1)
      ((h.line.and hs).mono fun h => h.1.enters h.2)
  evt [h.valid, h.line, h.atlas.chart, h.clear, hr, hc, hp, hf, hs, hi] with h l a e r c p f s i
  exact ⟨h, l, a, e, r, c, p, f, s, i⟩

theorem panel : Patch K d.w (cabin d q) (grid p q) where
  length := by
    refine ⟨d.H, h.overhead, ?_⟩
    evt [h.stage] with h
    refine ⟨h.overhead, ?_, h.rate.1⟩
    change min (q.hi 0) d.t - q.lo 0 ≤ d.H
    rw [h.start, h.finish]
    exact (sub_le_sub (min_le_left _ _) le_rfl).trans h.models.optical.length
  reg := Ev.forall_imp.mpr fun _ hz =>
    (h.atlas.grid_sym h.optics (hz.mono fun hz => (in_cabin.mp hz).1)).uc 1 (by decide)
  shape := Ev.forall_imp.mpr fun _ hz =>
    (h.atlas.grid_good h.optics (hz.mono fun hz => (in_cabin.mp hz).1)).1
  cost z hz := by
    have hz := hz.mono fun hz => (in_cabin.mp hz).1
    have hg := h.atlas.grid_sym h.optics hz
    obtain ⟨hs, hp⟩ := h.atlas.grid_good h.optics hz
    exact ⟨hg.val, (sym_pd_unit (k := 2) hg 0).val, (hp.screen hs).1, (hp.screen hs).2.1⟩

omit h in
theorem grad_dom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} (hf : K.g.Drift 4 f x 1 1) : K.g.Dom (grad4 f x) 1 :=
  (grad_sym (n := 3) hf).val

omit h in
theorem hes_dom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} (hf : K.g.Drift 4 f x 1 1) : K.g.Dom (hes4 f x) 1 :=
  .pi fun i => .pi fun j =>
    (sym_pd_unit (k := 2) ((grad_sym (n := 3) hf).clm (.proj j)) i).val

/-!
The charge of the feed is pointwise controlled by the fee at the
corresponding point (from the floor), via compatibility of the
principal symbols up to 1/k. Transfer L² taking account of coordinate
change and zero region. Apply the angular estimate.
-/

theorem point_feed (hz : Ev (z ∈ q.box)) (hx : Ev (q.param z ∈ d.floor))
    {c : ℋ ℝ} (hc : K.g.Dom (d.fee K.val m (q.param z)) c) :
    Charged K (grid p q z) (feed d p q m) z c := by
  have hm := (fee_dom hc).1
  have hp := h.atlas.param z hz
  have hp₂ := hp.uc 2 (by decide)
  have hm₂ : Ev (CAt 2 m (q.param z)) := by
    evt [h.clear, hx] with h hx; exact (h.reg _ hx).lower (by decide)
  have ha := h.compat _ (hx.and (h.atlas.point hz))
  have hm' : Charged K (cone p (q.param z)) m (q.param z) c :=
    {hm with princ := hm.principal_dom ha}
  have hg := (h.atlas.grid_sym h.optics hz).val
  have hc' := hm'.comp hm₂ hp₂ (grad_dom hp) (hes_dom hp) hg
    ((h.atlas.chart.and hz).mono fun h => h.1.toRect.grid_back h.2 p)
  have hr := h.readout_sym hz
  exact hc'.app (hr.uc 2 (by decide)) ((hm₂.and hp₂).mono fun h => h.1.comp _ h.2)
    hr.val (grad_dom hr.drift) (hes_dom hr.drift) hg

theorem share : Budget K d.w (d.floor ∩ p.image) (d.fee K.val m) (d.share K.val m p) :=
  Budget.self
    (h.line.mono fun h => (room_compact ..).inter h.compact)
    (h.stage.mono fun h => (h.toEntry.fee_cts h.clear).mono inter_subset_left)

omit h in
theorem ratio (he : Ev (x 0 = z 0)) : K.g.Dom (d.w.val x / d.w.val z) 1 := by
  apply (Gauge.Dom.refl (a := (1 : ℋ ℝ))).congr
  evt [he] with he
  simp [Weight.val, he, Real.exp_ne_zero]

def pit (d : Desk) (q : Tube) :=
  q.box ∩ (q.param ⁻¹' d.floor)

theorem pit_zone : Ev (IsCompact (pit d q)) := by
  evt [h.stage] with h
  have hc := Rect.compact_box q
  exact hc.of_isClosed_subset (h.param.continuousOn.preimage_isClosed_of_isClosed
    hc.isClosed (room_compact ..).isClosed) inter_subset_left

theorem pull_share : Budget K d.w (pit d q) (d.fee K.val m ∘ q.param) (d.share K.val m p) := by
  apply h.share.pull (Q := q.coord) h.pit_zone
  · exact h.stage.mono fun h => h.param.continuousOn.mono inter_subset_left
  · exact h.stage.mono fun h z hz => ⟨hz.2, h.sub ⟨z, hz.1, rfl⟩⟩
  · exact h.stage.mono fun h _ hz => h.left hz.1
  · exact h.stage.mono fun h _ hz => h.toRect.dc hz.1
  · exact fun z hz => grad_dom (h.atlas.coord _ (hz.mono fun hz => ⟨z, hz.1, rfl⟩))
  · intro z hz; apply ratio
    evt [h.stage, hz] with h hz; exact (h.time _ hz.1).symm

omit h in
theorem charge_zero {x : X 4} {k : ℝ} {A : Mat 4} {u : X 4 → ℝ}
    (he : u =ᶠ[𝓝 x] 0) : charge k A u x = 0 := by
  have hd : grad4 u x = 0 := funext fun i => (pd_congr i he).trans (pd_const ..)
  have hh : hes4 u x = 0 := funext fun i => funext fun j =>
    (pds_congr [i, j] he).trans (pds_zero _)
  simp [charge, principal, he.eq_of_nhds, hd, hh]

def fare (d : Desk) (p : Packet) (q : Tube) (m : TenF) (k : ℝ) (z) :=
  charge k (grid p q z) (primitive d p q m) z

theorem cabin_budget :
    Budget K d.w (cabin d q).set (fare d p q m K.val) (d.share K.val m p) := by
  apply h.panel.angular_gain (h.stage.mono (·.adm_feed))
  have hc : Ev (ContinuousOn (fun z => charge K.val (grid p q z) (feed d p q m) z)
      (cabin d q).set) := by
    evt [h.stage, h.panel.reg] with h hg
    exact charge_cts hg.continuousOn (h.feed_reg.lower (by decide))
  have hs : Ev (pit d q ⊆ (cabin d q).set) := by
    evt [h.stage] with h
    exact fun z hz => in_cabin.mpr ⟨hz.1, by rw [← h.time _ hz.1]; exact hz.2.1.2⟩
  refine (h.pull_share.test ((hc.and hs).mono fun h => h.1.mono h.2) ?_).extend
    (by evt []; exact Box.compact _) hs ?_ hc
  · intro z hz
    exact (h.point_feed (hz.mono (·.1)) (hz.mono (·.2))
      (by simp only [Function.comp_apply]; dominance)).total
  · evt [h.stage] with h
    intro z hz hno
    obtain ⟨hx, ht⟩ := h.param_facts hz
    exact charge_zero (h.feed_zero (in_cabin.mp hz).1
      (h.off_floor hx ht (fun hx => hno ⟨(in_cabin.mp hz).1, hx⟩)))

/-! ## Back in spacetime -/

def core (d : Desk) (q : Tube) := d.D ∩ q.image

theorem compact : Ev (IsCompact (core d q)) :=
  h.stage.mono fun h => h.toEntry.compact.inter h.toRect.compact

theorem sub : Ev (core d q ⊆ d.D ∩ p.image) :=
  h.stage.mono fun h => inter_subset_inter_right d.D h.sub

theorem coord_mem (hx : Ev (x ∈ core d q)) : Ev (q.coord x ∈ (cabin d q).set) := by
  evt [h.stage, hx] with h hx
  exact h.toRect.cabin hx.2 (h.area hx.1).1.2

/-- Transfer the budget for the primitive back to spacetime. -/
theorem return_fare :
    Budget K d.w (core d q) (fare d p q m K.val ∘ q.coord) (d.share K.val m p) := by
  apply h.cabin_budget.pull (Q := q.param) h.compact
  · evt [h.stage] with h; exact h.coord.continuousOn.mono inter_subset_right
  · exact Ev.forall_imp.mpr fun _ => h.coord_mem
  · evt [h.stage] with h; exact fun _ hx => (h.toRect.unpack hx.2).2.1
  · evt [h.stage] with h; exact fun _ hx => h.toRect.dp (h.toRect.unpack hx.2).1
  · intro x hx
    exact grad_dom (h.atlas.param _ ((h.coord_mem hx).mono fun h => (in_cabin.mp h).1))
  · intro x hx; apply ratio
    evt [h.stage, hx] with h hx; exact (h.toRect.unpack hx.2).2.2.symm

theorem glow_charge (hx : Ev (x ∈ core d q)) {c : ℋ ℝ}
    (hc : K.g.Dom (fare d p q m K.val (q.coord x)) c) :
    Charged K (cone p x) (glow d p q m) x c := by
  have hz := h.coord_mem hx
  have hi : Ev (x ∈ p.image) := by
    evt [h.stage, hx] with h hx; exact h.sub hx.2
  have hd := h.atlas.coord x (hx.mono (·.2))
  refine (Charged.of_total hc).comp ?_ (hd.uc 2 (by decide))
    (grad_dom hd) (hes_dom hd) (h.optics.strong hi).bd ?_
  · evt [h.stage, hz] with h hz; exact (h.adm_primitive.reg _ hz).lower (by decide)
  · evt [h.stage, hx] with h hx; rw [grid, (h.toRect.unpack hx.2).2.1]

omit h in
private theorem max_norm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ‖max (a-b) c‖ ≤ ‖a+c‖ := by
  rw [Real.norm_of_nonneg (hc.trans (le_max_right ..)), Real.norm_of_nonneg (add_nonneg ha hc)]
  exact max_le ((sub_le_self _ hb).trans (le_add_of_nonneg_right hc)) (le_add_of_nonneg_left ha)

theorem debt_dom (hx : Ev (x ∈ core d q)) {c : ℋ ℝ}
    (hg : K.g.Dom (fare d p q m K.val (q.coord x)) c)
    (hf : K.g.Dom (d.fee K.val m x) c) :
    K.g.Dom (d.debt K.val (repair d p q m K.val) x) (size K.val * c) := by
  have hi := (h.sub.and hx).mono fun h => h.1 h.2
  have flash := h.flash hi
  obtain ⟨_, hv, hm⟩ := fee_dom hf
  by_cases he : Ev (x 0 = q.hi 0)
  · refine Gauge.Dom.zero.congr ?_
    evt [h.stage, hx, hi, he, h.quiet] with h hx hi he hq
    obtain ⟨hz, hu⟩ := h.end_zero hx.2 (h.area hx.1).1.2 he
    exact (Desk.debt_zero h.kpos hz (hq _ hi (.inr hu))).symm
  · have hr : Ev (CAt 2 (glow d p q m) x) := by
      evt [h.stage, hx] with h hx; exact h.glow_reg hx.2 (h.area hx.1).1.2
    have hy := h.glow_charge hx hg
    have hr₁ := flash.cancel hr hy hv hm ((h.stage.and hx).mono fun h => h.1.transport h.2)
    have hr₂ := (show K.g.Dom K.val⁻¹ K.val⁻¹ from .refl).mul (flash.lamp_first hr hy).norm
    refine (hr₁.norm.add (hr₂.trans (by dominance))).mono_left ?_
    evt [h.stage, hx, hi, Ev.not_iff.mpr he] with h hx hi he
    rw [Desk.debt_congr (h.patch hx.2 (h.area hx.1).1.2 he), Desk.debt, h.error x hi]
    exact max_norm (norm_nonneg _) (mul_nonneg (gain_pos h.kpos).le (norm_nonneg _))
      (mul_nonneg (inv_nonneg.mpr h.kpos.le) (norm_nonneg _))

theorem core_budget :
    Budget K d.w (core d q) (d.debt K.val (repair d p q m K.val))
      (size K.val * d.share K.val m p) := by
  have hsub : Ev (core d q ⊆ d.floor ∩ p.image) :=
    h.stage.mono fun h => inter_subset_inter h.area h.sub
  have hj := h.return_fare.norm.add (h.share.mono h.compact hsub).norm
  refine (hj.mul (size K.val)).test ?_ ?_
  · evt [h.stage] with h; exact (h.toEntry.debt_cts h.repair_reg).mono inter_subset_left
  intro x hx
  simp only [Function.comp_apply]
  exact (h.debt_dom hx (c := ‖fare d p q m K.val (q.coord x)‖ + ‖d.fee K.val m x‖)
    (by dominance) (by dominance)).trans (by dominance)

theorem local_estimate : Ev (d.Local K.val m p) := by
  have hc := saved (Ev.all (Weight.nonneg ..)) h.core_budget.bound
  evt [h.stage, hc, h.sub, h.quiet] with h hc hs hq
  refine ⟨_, h.payee, fun _ hx => h.outside (fun h' => hx (h.sub h')), ?_⟩
  refine le_trans (d.w.shrink ?_ hs ?_).symm.le ((le_abs_self _).trans hc)
  · exact (h.toEntry.compact.inter h.toLine.compact).measurableSet
  · intro x hx hx'
    have hm : x ∉ q.image := fun hm => hx' ⟨hx.1, hm⟩
    exact Desk.debt_zero h.kpos (h.outside hm) (hq x hx (.inl fun m => hm (h.cover x hx.2 m).1))

end Ride

theorem single_tube (t : Ticket K d p) (hc : Ev (d.Clear K.val m)) :
    Ev (d.Local K.val m p) := by
  by_cases hw : Ev (Wide p d.H)
  · obtain ⟨q, hq⟩ := t.optics.hasChart hw
    exact Ride.local_estimate (q := q) ⟨t, hq, hc⟩
  evt [Ev.not_iff.mpr hw, t.valid, t.line, t.quiet] with hw h l hq
  refine ⟨0, ⟨fun _ _ => contDiffAt_const, fun _ _ _ => .rfl, fun _ _ _ _ => .rfl⟩,
    fun _ _ => .rfl, ?_⟩
  refine (d.w.congr (h.compact.inter l.compact) ?_).trans_le
    (d.w.zero.trans_le (mul_nonneg (gain_pos h.kpos).le (d.w.nonneg ..)))
  intro x hx
  refine Desk.debt_zero h.kpos .rfl (hq x hx (.inl fun hm => hw fun i => ?_))
  obtain ⟨ha, hb⟩ := hm i
  linarith only [ha, hb, inv_pos.mpr h.pos]

/-- General correction theorem, in nonstandard form. -/
public theorem fix {ps : ℋ (Finset Packet)}
    (h : Ev (d.ListOK K.val ps)) (ho : K.g.Dom d.H 1)
    (ha : ∀ x : ℋ (X 4), Ev (x ∈ d.hall K.val) → K.g.Sym 1 d.A x 1 1)
    (hc : ∀ p : ℋ Packet, Ev (p ∈ ps) →
      ∀ x : ℋ (X 4), Ev (x ∈ d.floor ∩ p.image) → K.g.Dom (cone p x - d.A x) K.val⁻¹) :
    Ev (d.Fixed K.val ps) := by
  have he := h.mono (·.toEntry)
  obtain ⟨m, hm, hb⟩ := Smooth.mollify (scene_good he ho ha)
  have hl : Ev (∀ p ∈ ps, d.Local K.val m p) := by
    refine Ev.forall_imp.mpr fun p hp => single_tube ⟨he, ho, ?_, hc p hp⟩ hm
    evt [h, hp]; exact h.line p hp
  have tiny : Ev (gain K.val * d.w.N d.floor (d.fee K.val m) + gain K.val * d.H ≤ 1/10) := by
    dominance only [hb.bound, ho, gainMag K]
  evt [h, hm, hl, tiny]
  exact h.fixed hm hl tiny

/-- A nonstandard estimate allowing any subpower loss holds uniformly
even with some positive loss exponent. -/
public theorem uniform {P : ℝ → ℝ → Prop}
    (h : ∀ (K : Scale) (H : ℋ ℝ), Overhead K H → Ev (P K.val H)) :
    ∃ δ > (0 : ℝ), ∃ k₀ : ℝ, ∀ k ≥ k₀, ∀ H ∈ Icc 2 (k ^ δ), P k H := by
  by_contra! hn
  have hh (n : ℕ) := hn ((n+2 : ℝ)⁻¹) (by positivity) (n+2)
  choose k hk H hH hf using hh
  have ht (c : ℝ) : Ev (c ≤ Cur.n + (2 : ℝ)) := by
    obtain ⟨n, hn⟩ := exists_nat_ge c
    evt [Ev.le_n n] with h
    exact hn.trans ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (by norm_num)))
  let K : Scale := {
    val := k Cur.n
    one_lt := lt_of_lt_of_le (by linarith only [Nat.cast_nonneg (α := ℝ) Cur.n]) (hk _)
    large c := (ht c).mono fun h => h.trans (hk _) }
  have ho : Overhead K (H Cur.n) := by
    refine ⟨Ev.all (le_trans (by norm_num) (hH _).1), fun ε he => ?_⟩
    evt [ht ε⁻¹] with he'
    have hle := (inv_le_comm₀ he (by positivity)).mp he'
    rw [Real.norm_of_nonneg ((show (0 : ℝ) ≤ 2 by norm_num).trans (hH _).1), abs_one, mul_one]
    exact (hH _).2.trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le hle)
  have hp := h K _ ho
  exact (Ev.not_iff.mp (Ev.all (hf _))) hp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof
