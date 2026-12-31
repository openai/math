module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.HeightLimit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.Collapse
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.Lens
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.TransferShift

/-!
# Contact transfer
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Optics.Transfer
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Control of the arrivals from a contact cap

We use any one *first* arrival (e.g., towards the initial direction
of contact, using that direction as a generator label at starting time)
to set the time origin. All other earliest arrivals
are within bounded time of that arrival. All paths realizing
any such arrival come from visible sources, and when they cross
a section at large (fixed) negative translated time, they all
cross near the horizon. The angular delay estimate gives
concentration there, while we also know the radial gap to
within bounded factors.
-/

structure Contact (H C : ℝ) where
  b : Backdrop
  f : V 3 → ℝ
  n : V 3
  r : ℝ
  small : r ∈ Ioo 0 (1/10)
  valid : b.Valid 0 1
  height : b.h.Good b.g b.m C
  good : b.cyl.Good 6 100
  delay : b.Delay H
  edge : b.cyl.Edge 6 f
  unit : rad n = 1
  vis : ∃ m, rad m = 1 ∧ f m < b.h (0, m)
  close : ∀ m, rad m = 1 → f m < b.h (0, m) →
    dist m n + (b.h (0, m) - f m) < r
  lat : ∀ t, 0 ≤ t → |Model.spin b.m.final ⬝ᵥ b.D t n| ≤ rad (Model.spin b.m.final) / 2

namespace Contact
variable {H C : ℝ} (v : Contact H C)

abbrev cap := v.b.cyl.cap v.f
abbrev Front := v.b.cyl.Front v.cap
abbrev gap := v.b.h.gap
abbrev K := v.b.K

def S := v.b.cyl.cut v.cap 0 v.n
def refPoint := v.b.cyl.face 0 v.S v.n

abbrev shift := v.b.cyl.shift v.S
abbrev src := later v.S ⁻¹' v.cap

lemma time_ref : v.refPoint 0 = v.S := rfl

section
variable [Cyl.API]

lemma source : v.b.cyl.Source v.cap := v.edge.source v.good

lemma access : ∃ T, ∀ z ∈ v.b.cyl.dom, T ≤ z 0 → z ∈ v.b.cyl.future v.cap := by
  obtain ⟨m, hm, hf⟩ := v.vis
  have h := v.edge.mem_cap v.good hm
  obtain ⟨T, hT⟩ := v.delay.access h.1 (v.source.positive _ h) (by
    rw [Height.gap, v.edge.ang_edgePt v.good hm, v.edge.x_edgePt v.good hm]
    exact sub_pos.mpr hf)
  exact ⟨T, fun z hz e => ⟨_, h, v.good.causal_of_chron (hT z hz e)⟩⟩

omit [Cyl.API] in
private lemma full_aux {c : Cyl} {s : Set (V 4)} (h : c.Good 6 100) (T : ℝ)
    (ha : ∀ z ∈ c.dom, T ≤ z 0 → z ∈ c.future s) : c.Full s := by
  intro t ht m hm
  have hm' := h.up (le_max_left t T) ht
  exact ⟨max t T, hm', ha _ (h.face_mem hm' hm) (le_max_right ..)⟩

lemma reference : v.Front v.refPoint := by
  obtain ⟨T, hT⟩ := v.access
  exact (full_aux v.good T hT _ v.edge.time _ v.unit).front v.good v.source v.edge.time v.unit

lemma full [Lor.PathCalc] : v.shift.Full v.src := by
  obtain ⟨T, hT⟩ := v.access
  refine full_aux (v.good.shift _) (T - v.S) fun z hz h => (Cyl.future_shift ..).mpr ?_
  exact hT _ ((Cyl.later_mem ..).mpr hz) (sub_le_iff_le_add.mp h)

end

variable {A P Q Q' : V 4}
open Real

lemma height_low {t} (ht : 0 ≤ t) (m : V 3) : 1/4 ≤ v.b.h (t, m) :=
  le_trans (by norm_num) (v.height.range ((show (-0.01:ℝ) < 0 by norm_num).trans_le ht)).1.le

lemma front_gap (hq : v.Front Q) : 1/4 ≤ v.gap Q := by
  rw [gap, Height.gap, hq.x_eq, sub_zero]
  exact v.height_low hq.mem.1 _

lemma front_pos (hq : v.Front Q) : 0 < v.gap Q := lt_of_lt_of_le (by rarith) (v.front_gap hq)

lemma before_pos (hc : v.b.cyl.Causal P Q) (hq : 0 < v.gap Q) : 0 < v.gap P := by
  by_contra! h
  exact (hq.trans_le (v.delay.inside hc h)).not_ge
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h)

lemma start (ha : A ∈ v.cap) (hp : 0 < v.gap A) :
    v.gap A ≤ v.r ∧ 1/100 ≤ x A ∧ rad (ang A - v.n) ≤ √3 * v.r := by
  rw [gap, Height.gap, ha.2.1] at hp ⊢
  have hr := rad_ang (ha.1.2.2.trans_lt wallX_lt_two)
  have h := v.close _ hr (ha.2.2.trans_lt (sub_pos.mp hp))
  rw [dist_eq_norm] at h
  have hb : v.b.h (0, ang A) - x A ≤ v.r := by
    rarith [h, ha.2.2, norm_nonneg (ang A - v.n)]
  refine ⟨hb, ?_, (rad_le _).trans ?_⟩
  · rarith [hb, v.small.2, v.height_low le_rfl (ang A)]
  · push_cast
    exact mul_le_mul_of_nonneg_left (by rarith [h, ha.2.2, hp]) (sqrt_nonneg _)

include v in
lemma pos : 0 < H := one_pos.trans_le v.delay.one_le

lemma leg (hc : v.b.cyl.Causal P Q) (hq : 0 < v.gap Q) :
    log (v.gap Q) ≤ log (v.gap P) + (v.K (Q 0) - v.K (P 0)) + H := by
  have hp := v.before_pos hc hq
  refine (Real.log_le_log hq (v.delay.outside hc hp.le)).trans ?_
  rw [Real.log_mul (mul_ne_zero v.pos.ne' (exp_pos _).ne') hp.ne',
    Real.log_mul v.pos.ne' (exp_pos _).ne', Real.log_exp]
  rarith [Real.log_le_sub_one_of_pos v.pos]

lemma lower (hc : v.b.cyl.Causal P Q) (hq : v.Front Q) :
    -(5*H) ≤ log (v.gap P) + (v.K (Q 0) - v.K (P 0)) := by
  have h := Real.log_le_log (by rarith) (v.front_gap hq)
  rw [one_div, Real.log_inv] at h
  rarith [h, Real.log_le_sub_one_of_pos (by rarith : (0:ℝ)<4),
    v.leg hc (v.front_pos hq), v.delay.one_le]

lemma upper (ha : A ∈ v.cap) (hp : 0 < v.gap A) (hq : v.Front Q) :
    log (v.gap A) + (v.K (Q 0) - v.K (A 0)) ≤ H := by
  by_contra! h
  exact hq.not_chron ⟨_, ha, v.delay.sharp ha.1 hq.mem (v.start ha hp).2.1 hp (by rarith [h])⟩

lemma spread (hq : v.Front Q) (hq' : v.Front Q') :
    v.K (Q 0) - v.K (Q' 0) ≤ 6*H := by
  obtain ⟨A, ha, hc⟩ := hq'.reached
  rarith [v.upper ha (v.before_pos hc (v.front_pos hq')) hq, v.lower hc hq']

lemma spread_time (hq : v.Front Q) (hq' : v.Front Q') :
    Q 0 - Q' 0 ≤ 48*H := by
  rcases le_total (Q 0) (Q' 0) with h|h
  · rarith [h, v.pos]
  · rarith [(v.delay.increment h).1, v.spread hq hq']

variable [Cyl.API]

lemma bound [Lor.PathCalc] (hq : v.shift.Front v.src Q) : |Q 0| ≤ 48*H := by
  have h := (Cyl.front_shift ..).mp hq
  have h₁ : (Q 0 + v.S) - v.S ≤ _ := v.spread_time h v.reference
  have h₂ : v.S - (Q 0 + v.S) ≤ _ := v.spread_time v.reference h
  rw [abs_le]
  exact ⟨by rarith [h₂], by rarith [h₁]⟩

lemma late : -(5*H) ≤ log v.r + v.S := by
  obtain ⟨A, ha, hc⟩ := v.reference.reached
  have hp := v.before_pos hc (v.front_pos v.reference)
  have h := v.lower hc v.reference
  rw [ha.2.1, time_ref] at h
  have hS : 0 ≤ v.S := v.reference.mem.1
  rarith [h, Real.log_le_log hp (v.start ha hp).1, (v.delay.increment hS).2]

lemma window (hf : P ∈ v.b.cyl.future v.cap) (hq : v.Front Q) (hc : v.b.cyl.Causal P Q) :
    let δ := v.K v.S - v.K (P 0)
    v.gap P ∈ Icc (Real.exp (-(11*H) - δ)) (Real.exp (11*H - δ)) ∧
    rad (ang P - v.b.D (P 0) v.n) ^ 2 ≤
      H * ((√3 * v.r) ^ 2 + Real.exp (H - δ)) := by
  dsimp only
  obtain ⟨A, ha, hc₁⟩ := hf
  have hp := v.before_pos hc (v.front_pos hq)
  have hA := v.before_pos hc₁ hp
  have hu := v.upper ha hA v.reference
  rw [time_ref] at hu
  refine ⟨⟨(Real.le_log_iff_exp_le hp).mp ?_, (Real.log_le_iff_le_exp hp).mp ?_⟩,
    (v.delay.angular hc₁ hp.le v.unit).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) v.pos.le)⟩
  · have hs := v.spread hq v.reference
    rw [time_ref] at hs
    rarith [hs, v.lower hc hq]
  · rarith [v.leg hc₁ hp, hu, v.pos]
  · rw [ha.2.1, v.delay.D_zero]
    exact pow_le_pow_left₀ (rad_nonneg _) (v.start ha hA).2.2 _
  · rw [← Real.log_le_iff_le_exp (mul_pos (exp_pos _) hA),
      Real.log_mul (exp_pos _).ne' hA.ne', Real.log_exp]
    rarith [hu]

end Contact

/-!
## Transfer in a contact limit

Work at positive contact radii tending to zero, with nonzero limiting
spin. Fixing the section offset and passing to this limit gives a
sharp radial asymptotic: we can work with the final surface gravity
of the limit (the clock on the section-to-arrival interval limits
to that of the limiting equilibrium). Thus we get gates of the form
required in `Collapse`.
-/

namespace Contact
open SmoothBranching.Extensions
open Real Passage
variable {H C : ℝ}

def center (v : Contact H C) (L : ℝ) := v.b.D (v.S - L) v.n
def incr (v : Contact H C) (L : ℝ) := v.K v.S - v.K (v.S - L)
def gapAt (v : Contact H C) (L : ℝ) (P : V 4) := v.b.h (v.S - L, ang P) - x P

lemma slot [Cyl.API] [Lor.PathCalc] (v : Contact H C) {L : ℝ} {P : V 4}
    (hs : Section v.shift v.src L P) :
    v.gapAt L P ∈ Icc (exp (-(11*H) - v.incr L)) (exp (11*H - v.incr L)) ∧
    rad (ang P - v.center L)^2 ≤ H * ((√3 * v.r)^2 + exp (H - v.incr L)) := by
  obtain ⟨ht, hp, Q, hq, hc⟩ := hs
  have h := v.window ((Cyl.future_shift ..).mp hp)
    ((Cyl.front_shift ..).mp hq) ((Cyl.causal_shift ..).mp hc)
  have ht : later v.S P 0 = v.S - L := by rw [time_later, ht, add_comm, sub_eq_add_neg]
  dsimp only [gap, Height.gap] at h
  rw [ht, x_later, ang_later] at h
  exact h

variable {ι : Type} {d : Passage} {u : Ultrafilter ι} {v : ι → Contact H C}
variable (hr : Tendsto (fun i => (v i).r) u (𝓝[>] 0))
  (hp : Tendsto (fun i => (v i).b.m.final) u (𝓝 d.p))

include hr
variable [Cyl.API]

lemma diverge : Tendsto (fun i => (v i).S) u atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [hr.eventually (tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-(5*H) - t)))] with i hi
  rarith [hi, (v i).late]

lemma deep (L : ℝ) : Tendsto (fun i => (v i).S - L) u atTop :=
  tendsto_atTop_add_const_right _ (-L) (diverge hr)

include hp

lemma limit_incr {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (fun i => (v i).incr L) u (𝓝 (d.κ * L)) := by
  have ht := deep hr L
  have he := ((tendsto_decay.comp ht).const_mul (H * L))
  rw [mul_zero] at he
  have hk := (Model.contDiffAt_kappa d.hp).continuousAt.tendsto.comp hp
  refine (hk.mul_const L).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he)
  filter_upwards [ht.eventually (eventually_ge_atTop 0)] with i hi
  have h := (v i).delay.late hi (sub_le_self _ hL)
  rw [sub_sub_cancel] at h
  rw [dist_comm, Real.dist_eq]
  exact h

lemma limit_gap (L : ℝ) {Ps : ι → V 4} {P : V 4} (hP : Tendsto Ps u (𝓝 P)) :
    Tendsto (fun i => (v i).gapAt L (Ps i)) u (𝓝 (d.h - x P)) :=
  (Backdrop.tendsto_height (.of_forall fun i => (v i).valid)
    (.of_forall fun i => (v i).height) d.hp hp (deep hr L)).sub
    ((continuous_x.tendsto _).comp hP)

lemma limit_center (L : ℝ) :
    ∃ m, d.Belt m ∧ Tendsto (fun i => (v i).center L) u (𝓝 m) := by
  have ht := (deep hr L).eventually (eventually_ge_atTop 0)
  obtain ⟨m, hm, hm'⟩ : ∃ m, rad m = 1 ∧ Tendsto (fun i => (v i).center L) u (𝓝 m) :=
    (isCompact_rad_eq 1).ultrafilter_le_nhds' (u.map _)
      (ht.mono fun i hi => ((v i).delay.bij_D hi).mapsTo (v i).unit)
  refine ⟨m, ⟨hm, ?_⟩, hm'⟩
  have ha := (Model.contDiff_spin.continuous.tendsto _).comp hp
  have h : |d.a ⬝ᵥ m| ≤ rad d.a / 2 :=
    le_of_tendsto_of_tendsto (ha.dotProduct hm').abs
      (((continuous_rad.tendsto _).comp ha).div_const 2)
      (ht.mono fun i => (v i).lat _)
  rcases (rad_nonneg d.a).eq_or_lt with he|he
  · simp only [pole, rad_eq_zero.mp he.symm, dir_zero, zero_dotProduct, abs_zero]
    rarith
  rw [pole, dir, smul_dotProduct, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr he), inv_mul_le_iff₀ he, mul_one_div]
  exact h

omit hr hp [Cyl.API] in
private lemma shrinks (d : Passage) (c : ℝ) :
    Tendsto (fun L => exp (c - d.κ * L)) atTop (𝓝 0) := by
  refine tendsto_exp_atBot.comp (tendsto_atBot.2 fun t => ?_)
  exact ((tendsto_id.const_mul_atTop d.κpos).eventually
    (eventually_ge_atTop (c - t))).mono fun _ => sub_le_comm.mp

variable [Lor.PathCalc]

lemma gate {L : ℝ} (hL : 0 ≤ L) (hl : exp (11*H - d.κ * L) < d.h)
    {m} (hm : Tendsto (fun i => (v i).center L) u (𝓝 m))
    {Ps : ι → V 4} {P : V 4} (hP : Tendsto Ps u (𝓝 P))
    (hs : ∀ᶠ i in u, Section (v i).shift (v i).src L (Ps i)) :
    d.Gate L (11*H) m (√(H * exp (H - d.κ * L))) P := by
  have slot := hs.mono fun i => (v i).slot
  have hg := limit_gap hr hp L hP
  have he (c) := ((limit_incr hr hp hL).const_sub c).rexp
  have low := le_of_tendsto_of_tendsto (he _) hg (slot.mono fun _ h => h.1.1)
  have high := le_of_tendsto_of_tendsto hg (he _) (slot.mono fun _ h => h.1.2)
  have pos := (exp_pos _).trans_le low
  have hx := sub_pos.mp pos
  refine ⟨tendsto_nhds_unique_of_eventuallyEq
    (((continuous_apply 0).tendsto P).comp hP) tendsto_const_nhds
    (hs.mono fun _ h => h.1),
    ⟨by rarith [high, hl], hx⟩, ?_, ?_⟩
  · rw [abs_le, ← sub_le_iff_le_add, ← le_sub_iff_add_le]
    exact ⟨(le_log_iff_exp_le pos).mpr low, (log_le_iff_le_exp pos).mpr high⟩
  · have ha := (differentiableAt_ang (hx.trans
      (Model.band_lt (Model.xPlus_mem d.hp)))).continuousAt.tendsto.comp hP
    have hl := ((continuous_rad.tendsto _).comp (ha.sub hm)).pow 2
    have h := hr.mono_right nhdsWithin_le_nhds
    have hb := (((h.const_mul (√3)).pow 2).add (he H)).const_mul H
    rw [mul_zero, sq, zero_mul, zero_add] at hb
    exact le_sqrt_of_sq_le (le_of_tendsto_of_tendsto hl hb (slot.mono fun _ h => h.2))

lemma transfer (hw : d.h < wallX) (hl : d.σ.Lens d.p' d.pole)
    (ht : Cyl.Tends 6 100 u (fun i => (v i).shift) d.left) :
    ∀ᶠ i in u, (v i).b.cyl.Gap (v i).cap := by
  choose m belt center using limit_center hr hp
  suffices h : d.Collapse u (fun i => (v i).shift) (fun i => (v i).src)
      (48*H) (11*H) m (fun L => √(H * exp (H - d.κ * L))) from
    h.gap.mono fun _ => (Cyl.gap_shift ..).mp
  refine ⟨hw, hl, ht, .of_forall fun i => (v i).source.shift _, .of_forall fun i => (v i).full,
    .of_forall fun i _ => (v i).bound, ?_, .of_forall belt, ?_, ?_⟩
  · intro t
    filter_upwards [(diverge hr).eventually (eventually_ge_atTop (-t))] with i hi P h
    have h : P 0 + (v i).S = 0 := h.2.1
    rarith [hi, h]
  · simpa only [mul_zero, sqrt_zero] using ((shrinks d H).const_mul H).sqrt
  · filter_upwards [eventually_ge_atTop 0,
      (shrinks d (11*H)).eventually (gt_mem_nhds d.hpos)] with L hL hl _ _
      using gate hr hp hL hl (center L)

end Contact

/-!
## Contact transfer: proof of the API

Apply the limit result where the possible final parameters are
restricted to a compact set of slow spinning lens models.
-/

open Kerr.Model Backdrop

private def Usable (p : V 4) : Prop :=
  ∃ d : Passage, d.p = p ∧ d.h < wallX ∧ d.σ.Lens d.p' d.pole

private lemma usable [Lor.PathCalc] [Cyl.API] [Split.Law] :
    ∀ᶠ p in 𝓝 (0 : V 4), spin p ≠ 0 → Usable p := by
  obtain ⟨σ, hσ⟩ := lens
  have hs := (continuous_norm.tendsto (0 : V 4)).eventually (gt_mem_nhds zero_small)
  have hw : xPlus 0 < wallX := by rw [xPlus_zero, wallX]; rarith
  filter_upwards [hs, tendsto_normalize.eventually hs, tendsto_normalize.eventually hσ,
    (contDiffAt_xPlus zero_small).continuousAt.eventually (gt_mem_nhds hw)]
    with p hp hp' hl hw ha
  let d : Passage := ⟨σ, p, hp, hp'⟩
  refine ⟨d, rfl, hw, ?_⟩
  have hm := inv_pos.mpr d.mpos
  have ha' : spin d.p' ≠ 0 := d.spin'.symm ▸ smul_ne_zero hm.ne' ha
  rw [Passage.pole, ← dir_smul hm, ← d.spin']
  exact hl d.mass' ha'

private lemma uniform [Lor.PathCalc] [Cyl.API] {S : Set (V 4)} (hc : IsCompact S)
    (hS : ∀ p ∈ S, Usable p) {D : Set Backdrop} (hg : ScriRegime D) (H C : ℝ) :
    ∃ r ∈ Ioo (0:ℝ) (1/10), ∀ v : Contact H C,
      v.r = r → v.b ∈ D → v.b.m.final ∈ S → v.b.cyl.Gap v.cap := by
  by_contra! h
  obtain ⟨r, _, hr, hr'⟩ := exists_seq_strictAnti_tendsto' (by rarith : (0:ℝ)<1/10)
  choose v he hv hS' hbad using fun i => h _ (hr i)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hz : Tendsto (fun i => (v i).r) u (𝓝[>] 0) := by
    rw [funext he]
    exact (tendsto_nhdsWithin_iff.mpr ⟨hr', .of_forall fun i => (hr i).1⟩).mono_left
      (Ultrafilter.of_le _)
  obtain ⟨p, hp, ht⟩ : ∃ p ∈ S, Tendsto (fun i => (v i).b.m.final) u (𝓝 p) :=
    hc.ultrafilter_le_nhds' (u.map (fun i => (v i).b.m.final))
      (show ∀ᶠ i in u, (v i).b.m.final ∈ S from .of_forall hS')
  obtain ⟨d, rfl, hw, hl⟩ := hS p hp
  have hc := hg.late (.of_forall hv) (Contact.diverge hz) ht
  obtain ⟨i, hi⟩ := (Contact.transfer hz ht hw hl hc).exists
  exact hbad i hi

/-- Latitude control relative to the final spin; also a lower bound
on its size in terms of backdrop error. -/
private def Equatorial (b : Backdrop) : Prop :=
  b.ε ≤ rad (spin b.m.final) ∧
    ∀ n, rad n = 1 → |dir (spin b.p) ⬝ᵥ n| ≤ 1/8 →
      ∀ t, 0 ≤ t → |spin b.m.final ⬝ᵥ b.D t n| ≤ rad (spin b.m.final) / 2

private lemma latitude (H : ℝ) : ∀ᶠ b in spinning, b.Delay H → Equatorial b := by
  have hδ : (0:ℝ) < (4*(|H|+3))⁻¹ := inv_pos.mpr (by rarith [abs_nonneg H])
  filter_upwards [eventually_spin 0 hδ] with b hb hd
  have h := hb.spin
  rw [le_inv_mul_iff₀ (by rarith [abs_nonneg H]),
    abs_of_pos (one_pos.trans_le hd.one_le)] at h
  have he : rad (spin b.m.final - spin b.p) ≤ 2 * b.ε := by
    rw [spin, spin, ← sp_sub]
    exact (rad_spin_le _).trans (mul_le_mul_of_nonneg_left hb.settles.final_near zero_le_two)
  have hf := rad_sub_rad_le (spin b.p) (spin b.m.final)
  rw [rad_sub_comm] at hf
  refine ⟨by rarith [hb.pos, hd.one_le * hb.pos, h, he, hf], fun n hn hl t ht => ?_⟩
  have href := mul_le_mul_of_nonneg_left hl (rad_nonneg (spin b.p))
  conv_lhs at href =>
    rw [← abs_of_nonneg (rad_nonneg _), ← abs_mul, ← smul_eq_mul,
      ← smul_dotProduct, rad_smul_dir]
  have hlat := hd.latitude ht hn
  rw [dotProduct_sub] at hlat
  have hdot := abs_dotProduct_le (spin b.m.final - spin b.p) (b.D t n)
  have hrad : rad (b.D t n) = 1 := (hd.bij_D ht).mapsTo hn
  rw [sub_dotProduct, hrad, mul_one] at hdot
  rw [abs_le]
  constructor <;>
    rarith [abs_le.mp href, abs_le.mp hlat, abs_le.mp hdot, h, he, hf, rad_nonneg (spin b.p)]

public theorem proof [Lor.PathCalc] [Cyl.API] [Split.Law]
    [HorizonAPI] [DelayAPI] [ScriAPI] : API where
  contact := by
    obtain ⟨H, hH⟩ := DelayAPI.delay
    obtain ⟨C, _, hC⟩ := eventually_horizon
    obtain ⟨D, hD, hg⟩ := ScriAPI.regime
    obtain ⟨S, ⟨hS, hc⟩, hu⟩ := (compact_basis_nhds _).eventually_iff.mp usable
    have h : ∀ᶠ b in spinning, b ∈ D ∧ b.m.final ∈ S ∧ b.Valid 0 1 ∧
        b.h.Good b.g b.m C ∧ b.cyl.Good 6 100 ∧ b.Delay H ∧ Equatorial b := by
      filter_upwards [spinning_le hD, spinning_le (tendsto_final hS),
        spinning_le (eventually_valid 0 one_pos), spinning_le hC,
        spinning_le ScriAPI.regular, spinning_le hH, latitude H]
        with b hD hS hv hh hg hd he using ⟨hD, hS, hv, hh, hg.1, hd, he hd⟩
    refine ⟨_, h, fun ε hε => ?_⟩
    have hc' : IsCompact (S ∩ {p | ε ≤ rad (spin p)}) :=
      hc.inter_right (isClosed_le continuous_const
        (continuous_rad.comp contDiff_spin.continuous))
    obtain ⟨r, hr, hr'⟩ := uniform hc' (fun _ hp =>
      hu hp.1 (rad_pos_iff.mp (hε.trans_le hp.2))) hg H C
    refine ⟨r, hr.1, ?_⟩
    rintro b ⟨hb, hS, hv, hh, hg, hd, hs, he⟩ hε f hf hvis n hn hl hclose
    exact hr' ⟨b, f, n, r, hr, hv, hh, hg, hd, hf, hn, hvis, hclose, he _ hn hl⟩
      rfl hb ⟨hS, hε.trans hs⟩

end Optics.Transfer
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Optics.Transfer.proof
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
