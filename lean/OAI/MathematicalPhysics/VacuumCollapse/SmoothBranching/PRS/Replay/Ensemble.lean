module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Pierce
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Roll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Good
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj

/-!
# The replay ensemble

Proves `Replay.API`. Retard, window, roll; analyze the readings; run
the circuit; play emissions; combine.

Replay smooth pulses solving the chamber equation (PRS III.E, IV.C).
Long volleys would make the feedback kernels difficult to use. Instead
we window with the **same taper squared** as in the finite circuit and
the WKB forcing. The commutator error is negligible because the twist
envelope there has outrun the wave growth. Furthermore it is supported
on transition stripes; hence the equations will be exact in the lens
diamonds and where we take the border observation.

We also play external (twisted) forcing, splitting it up into
pulses so as to replay it by the same procedure.

The performance hall analyzes what constitutes the readings and drive,
with finite echo formulas. Then we synchronize the windows. Finally
we play the circuit and check the resulting fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Stab.Laser Stab.Port.Control Ultra Signal
open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Superposition -/

/-- Play `f` with response `w` and residual `E`. -/
structure Plays (d : ℝ) (z : ℂ) (P : Forecast) (f w E : CF) : Prop where
  wave : Interlace d z w
  eqn (v : ℂ) : Shard.act P (w v) = f v + E v
  off (x : V 4) : ¬ Stripe (x 0) → ∀ v, E v x = 0

structure Sound (Ω : Scale) (d : Hy ℝ) (z : Hy ℂ) (P : Hy Forecast)
    (B : Hy ℝ) (f w E : Hy CF) : Prop where
  plays : Ev (Plays d z P f w E)
  wave : Knitted Ω d z 1 w
  error : Knitted Ω d z (Real.exp (-B)) E

lemma wave_cd2 {u : Wave} (h : ContDiff ℝ ∞ u) {x : V 4} :
    ContDiffAt ℝ 2 u x :=
  h.contDiffAt.of_le (by decide)

namespace Plays

variable {d : ℝ} {z : ℂ} {P : Forecast} {f w E f' w' E' : CF}

lemma zero : Plays d z P 0 0 0 :=
  ⟨Interlace.zero, fun v => by rw [Cx.zero_apply, Shard.act_zero, add_zero], fun _ _ _ => rfl⟩

lemma smul (h : Plays d z P f w E) (c : ℂ) :
    Plays d z P (c • f) (c • w) (c • E) :=
  ⟨h.wave.smul c, fun _ => h.eqn _, fun x hx _ => h.off x hx _⟩

lemma add (h : Plays d z P f w E) (h' : Plays d z P f' w' E') :
    Plays d z P (f + f') (w + w') (E + E') := by
  refine ⟨h.wave.add h'.wave, fun v => ?_, fun x hx v => ?_⟩
  · rw [Cx.add_apply, Cx.add_apply, Cx.add_apply, add_add_add_comm, ← h.eqn, ← h'.eqn]
    exact funext fun _ => Shard.act_add P (wave_cd2 (h.wave.cd v)) (wave_cd2 (h'.wave.cd v))
  · rw [Cx.add_apply, Pi.add_apply, h.off x hx, h'.off x hx, add_zero]

lemma sum {ι : Type*} {s : Finset ι} {f w E : ι → CF}
    (h : ∀ i ∈ s, Plays d z P (f i) (w i) (E i)) :
    Plays d z P (∑ i ∈ s, f i) (∑ i ∈ s, w i) (∑ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Plays

namespace Sound

variable {Ω : Scale} {d B : Hy ℝ} {z : Hy ℂ} {P : Hy Forecast} {f w E f' w' E' : Hy CF}

lemma smul (h : Sound Ω d z P B f w E) {c : Hy ℂ} (hc : ‖c‖ ≲[Ω.sub] 1) :
    Sound Ω d z P B (c • f) (c • w) (c • E) :=
  ⟨h.plays.mono (fun hi => hi.smul c), h.wave.smul hc, h.error.smul hc⟩

lemma add (h : Sound Ω d z P B f w E) (h' : Sound Ω d z P B f' w' E') :
    Sound Ω d z P B (f + f') (w + w') (E + E') :=
  ⟨(h.plays.and h'.plays).mono (fun hi => hi.1.add hi.2),
    h.wave.add h'.wave, h.error.add h'.error⟩

lemma congr (h : Sound Ω d z P B f w E) (hf : Ev (f = f')) (hw : Ev (w = w')) (hE : Ev (E = E')) :
    Sound Ω d z P B f' w' E' := by
  refine ⟨?_, h.wave.congr hw, h.error.congr hE⟩
  filter_upwards [h.plays, hf, hw, hE] with i hi hf hw hE
  rwa [← hf, ← hw, ← hE]

lemma sum {ι : Type*} [Nonempty ι] {s : Hy (Finset ι)} {f w E : Hy (ι → CF)}
    (hs : Nat.cast s.card ≲[Ω.sub] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ s) → Sound Ω d z P B (f i) (w i) (E i)) :
    Sound Ω d z P B (∑ i ∈ s, f i) (∑ i ∈ s, w i) (∑ i ∈ s, E i) := by
  have e : Ev (∀ i ∈ s, Plays d z P (f i) (w i) (E i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).plays
  exact ⟨e.mono (fun hi => Plays.sum hi),
    Knitted.sum hs fun i hi => (h i hi).wave,
    Knitted.sum hs fun i hi => (h i hi).error⟩

end Sound

/-! ## Roll a solution -/

section

lemma act_sum (P : Forecast) {ι : Type*} {s : Finset ι} {w : ι → Wave} {x : V 4}
    (h : ∀ i ∈ s, ContDiffAt ℝ 2 (w i) x) :
    Shard.act P (∑ i ∈ s, w i) x = ∑ i ∈ s, Shard.act P (w i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Shard.act_zero, Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    have hh : ∀ i ∈ s, ContDiffAt ℝ 2 (w i) x :=
      fun _ hj => h _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Shard.act_add _ (h _ (Finset.mem_insert_self i s)), ih hh]
    rw [Finset.sum_fn]
    exact ContDiffAt.sum hh

variable {d : ℝ} {P : Forecast}

lemma act_echo (hp : ∀ x, P (x + tx d 0) = P x) (k : ℤ) (w : Wave) (x : V 4) :
    Shard.act P (w ∘ echo d k) x = Shard.act P w (echo d k x) :=
  (Shard.act_congr (periodic_echo hp x k).symm .rfl).trans (Shard.act_translate ..)

variable {z : ℂ} {a b : ℝ} {g w e : Wave}

lemma Parcel.expand (h : Parcel a b w) {x : V 4} {s : Finset ℤ}
    (hs : Tray d a b (x 0) s) (v : ℂ) :
    roll d z w v x = ∑ l ∈ s, (v * z ^ (-l)).re • w (echo d l x) :=
  roll_eq (fun _ hl => of_not_not fun hn => hl (hs.mem_self (h.span _ hn))) v

lemma roll_plays (hd : 0 < d) (hz : z ≠ 0) (hp : ∀ x, P (x + tx d 0) = P x)
    (hg : Parcel a b g) (hw : Parcel a b w) (he : Parcel a b e)
    (h : Shard.act P w = g + e)
    (hoff : ∀ x : V 4, ¬ Stripe (x 0) → ∀ l : ℤ, e (echo d l x) = 0) :
    Plays d z P (roll d z g) (roll d z w) (roll d z e) := by
  refine ⟨hw.interlace hd hz, fun v => funext fun x => ?_, fun x hx => roll_none (hoff x hx)⟩
  obtain ⟨s, hs⟩ := Tray.exists_tray hd a b (x 0)
  rw [Shard.act_congr rfl (hw.near_roll hs v), act_sum]
  · rw [Pi.add_apply, hg.expand hs, he.expand hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Shard.act_smul, Pi.smul_apply, act_echo hp, h, Pi.add_apply, smul_add]
  · exact fun l _ => (wave_cd2 (hw.cd.comp (echo_cd d l))).const_smul (v * z ^ (-l)).re

lemma patch_plays (hd : 0 < d) (hz : z ≠ 0) (hp : ∀ x, P (x + tx d 0) = P x)
    (hg : Band.Patch d g) (hw : Band.Patch d w) (h : Shard.act P w = g) :
    Plays d z P (roll d z g) (roll d z w) 0 := by
  rw [← roll_zero (d := d) (z := z)]
  exact roll_plays hd hz hp hg.parcel hw.parcel (Band.Patch.zero _).parcel
    (by rw [h, add_zero]) (fun _ _ _ => rfl)

lemma Confined.act (h : Confined w) (P : Forecast) : Confined (Shard.act P w) :=
  fun _ hx => closure_minimal h
    (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)
    (Shard.tsupport_act P w (subset_closure hx))

end

/-! ## Window and discrepancy -/

/-- Windowed pulse. -/
def mask (k : ℤ) (g : Wave) : Wave :=
  fun x => veil k (x 0) ^ 2 • g x

/-- Right edge of window transition. -/
def edge (k : ℤ) : ℝ := Cyl.shift k + 0.01

def fringe (P : Forecast) (k : ℤ) (g u : Wave) : Wave :=
  Shard.act P (mask k u) - mask k g

section
variable {P : Forecast} {k : ℤ} {g u : Wave} {x : V 4}

lemma mask_left (hx : x 0 ≤ Cyl.shift k) : mask k g x = g x := by
  rw [mask, veil_one hx, one_pow, one_smul]

lemma mask_right (hx : edge k ≤ x 0) : mask k g x = 0 := by
  rw [mask, veil_zero hx, sq, mul_zero, zero_smul]

lemma mask_off (hg : g x = 0) : mask k g x = 0 := by rw [mask, hg, smul_zero]

lemma mask_zero : mask k 0 = 0 :=
  funext fun _ => mask_off rfl

lemma mask_parcel (k : ℤ) (hg : Watch 0 g) : Parcel 0 (edge k) (mask k g) := by
  constructor
  · exact (((veil_cd k).comp (contDiff_apply ℝ ℝ 0)).pow 2).smul hg.smooth
  · exact fun y hy => hg.supp y fun e => hy (mask_off e)
  · intro y hy
    exact ⟨le_of_not_gt fun e => hy (mask_off (hg.past _ e.le)),
      le_of_not_gt fun e => hy (mask_right e.le)⟩

lemma fringe_left (h : Shard.act P u = g) (hx : x 0 < Cyl.shift k) :
    fringe P k g u x = 0 := by
  have eu : mask k u =ᶠ[𝓝 x] u :=
    ((continuous_apply 0).continuousAt.eventually (eventually_lt_nhds hx)).mono
      fun _ hy => mask_left hy.le
  rw [fringe, Pi.sub_apply, Shard.act_congr rfl eu, mask_left hx.le, h, sub_self]

lemma fringe_parcel (hP : ContDiff ℝ ∞ P) (k : ℤ) (hg : Watch 0 g) (hu : Watch 0 u) :
    Parcel 0 (edge k) (fringe P k g u) := by
  have pu := mask_parcel k hu
  have pg := mask_parcel k hg
  constructor
  · refine ContDiff.sub ?_ pg.cd
    exact contDiff_iff_contDiffAt.mpr fun _ =>
      Shard.act_cd hP.contDiffAt pu.cd.contDiffAt (by decide)
  · intro y hy
    by_cases he : mask k g y = 0
    · rw [fringe, Pi.sub_apply, he, sub_zero] at hy
      exact pu.support.act P y hy
    exact pg.support y he
  · intro y hy
    by_contra e
    rw [fringe, Pi.sub_apply, Shard.act_congr rfl (pu.off e), Shard.act_zero,
      (pg.off e).eq_of_nhds, sub_self] at hy
    exact hy rfl

lemma Stripe.of_echo {d : ℝ} (ht : ∃ n, Cyl.shift n = d) {l : ℤ}
    (h : Stripe (echo d l x 0)) : Stripe (x 0) := by
  obtain ⟨n, rfl⟩ := ht
  have e := h.add (-(l * n))
  rwa [Cyl.shift_neg, Cyl.shift_mul, echo_time, add_neg_cancel_right] at e

lemma window_plays {d : ℝ} {z : ℂ} (hd : 0 < d) (hz : z ≠ 0)
    (ht : ∃ n, Cyl.shift n = d)
    (hP : ContDiff ℝ ∞ P) (hp : ∀ x, P (x + tx d 0) = P x)
    (k : ℤ) (hg : Watch 0 g) (hu : Watch 0 u) (h : Shard.act P u = g) :
    Plays d z P (roll d z (mask k g)) (roll d z (mask k u)) (roll d z (fringe P k g u)) := by
  have he := fringe_parcel hP k hg hu
  refine roll_plays hd hz hp (mask_parcel k hg) (mask_parcel k hu) he
    (by rw [fringe, add_sub_cancel]) ?_
  intro x hx l
  by_contra e
  exact hx (Stripe.of_echo ht (l := l)
    ⟨k, le_of_not_gt fun hlt => e (fringe_left h hlt), (he.span _ e).2⟩)

end

/-! ## Bounds through a window -/

section
variable {b : Budget} {a : Hy ℝ} {x : Hy (V 4)}

lemma veil_time (k : Hy ℤ) (x : Hy (V 4)) :
    AllJetAt b 1 (fun y : V 4 => veil k (y 0)) x := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  intro j
  have cd (n : ℤ) : ContDiff ℝ j (veil n) :=
    (veil_cd n).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨.of_forall (((cd k).comp L.contDiff).contDiffAt), ?_⟩
  exact Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..))
    (.of_forall (jnorm_comp_clm L (cd k).contDiffAt)))
    (.mul_left (.const _) (b.of_bound (veil_bound j k (x 0))))

lemma mask_bound {w : Hy Wave} (k : Hy ℤ) (hw : AllJetAt b a w x) :
    AllJetAt b a (mask k w) x := by
  have v := veil_time (b := b) k x
  unfold mask
  simpa only [sq, one_mul] using (v.mul v).smul hw

lemma act_bound {P : Hy Forecast} {w : Hy Wave}
    (hp : AllJetAt b 1 P x) (hw : AllJetAt b a w x) :
    AllJetAt b a (Shard.act P w) x := by
  have j : AllJetAt b a (WJ.j2 w) x :=
    (hw.prodMk (AllJetAt.pi fun i : Fin 4 => hw.pd i)).prodMk
      (AllJetAt.pi fun i : Fin 4 => AllJetAt.pi fun j : Fin 4 => (hw.pd j).pd i)
  have h := hp.bilinear (WJ.LC.residL (Fin 10) ℝ) j
  simp only [one_mul] at h
  exact h

end

/-! ## Scale assumptions -/

/-- Logarithmic rate of twist. -/
def rise (d : ℝ) (z : ℂ) : ℝ := Real.log ‖z‖ / d

lemma rise_spec {d c : ℝ} {z : ℂ} (hd : 0 < d) (hc : 0 ≤ c)
    (hz : Real.exp (c * d) ≤ ‖z‖) :
    Slope d z (rise d z) ∧ c ≤ rise d z := by
  have hp : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz
  have h : c ≤ rise d z := (le_div_iff₀ hd).mpr ((Real.le_log_iff_exp_le hp).mpr hz)
  refine ⟨⟨hd, hc.trans h, ?_⟩, h⟩
  rw [rise, div_mul_cancel₀ _ hd.ne', Real.exp_log hp]

/-- Assumptions to play pulses in a chamber.
`B` is a lower bound on all window lengths. -/
structure Studio (Ω : Scale) (d : Hy ℝ) (z : Hy ℂ) (P : Hy Forecast) (B : Hy ℝ) : Prop where
  day : Ev (1 ≤ d)
  ticks : Ev (∃ n, Cyl.shift n = d)
  coeffs : Tame Ω.sub P
  periodic : Ev (∀ x, P (x + tx d 0) = P x)
  twist : ‖z‖ ≲[Ω.sub] 1
  retarded : ∃ (j : Hy ℕ) (speed : Hy ℝ),
    Near atTop j ∧ Ev (Volley j speed P) ∧ Ev (1 ≤ speed) ∧
    Ev (Real.exp (2 * speed * d) ≤ ‖z‖)
  lower : Ev (d + 1 ≤ B)
  upper : B ≲[Ω.sub] 1
  tail : Real.exp (-B) ≺[Ω.poly] 1

/-- Source assumptions including bounds through the window. -/
structure Cue (Ω : Scale) (B : Hy ℝ) (k : Hy ℤ) (g : Hy Wave) : Prop where
  length : Ev (B ≤ Cyl.shift k)
  limit : edge k ≲[Ω.sub] 1
  watch : Ev (Watch 0 g)
  jets (x : Hy (V 4)) : Ev (x 0 ∈ Icc 0 (edge k)) → AllJetAt Ω.sub 1 g x

/-- Play one cue. -/
def pulse (d : ℝ) (z : ℂ) (P : Forecast) (k : ℤ) (g : Wave) : CF :=
  roll d z (mask k (volley P 0 g))

def miss (d : ℝ) (z : ℂ) (P : Forecast) (k : ℤ) (g : Wave) : CF :=
  roll d z (fringe P k g (volley P 0 g))

/-! ## Studio estimates -/

namespace Studio

variable {Ω : Scale} {d B : Hy ℝ} {z : Hy ℂ} {P : Hy Forecast} {k : Hy ℤ} {g : Hy Wave}

lemma duration (h : Studio Ω d z P B) : d ≲[Ω.sub] 1 :=
  Budget.Bound.trans (.of_le
    (h.day.mono fun hd => zero_le_one.trans hd)
    (h.lower.mono fun hd => le_trans (le_add_of_nonneg_right zero_le_one) hd)) h.upper

lemma strong (h : Studio Ω d z P B) :
    Ev (Slope d z (rise d z) ∧ 2 ≤ rise d z) := by
  obtain ⟨_, _, -, -, hp, he⟩ := h.retarded
  filter_upwards [h.day, hp, he] with i hd hp he
  obtain ⟨s, l⟩ := rise_spec (one_pos.trans_le hd) (by positivity) he
  exact ⟨s, (le_mul_of_one_le_right (by norm_num) hp).trans l⟩

lemma slope (h : Studio Ω d z P B) : Ev (Slope d z (rise d z)) :=
  h.strong.left

lemma rolled (h : Studio Ω d z P B) {w : Hy Wave}
    (hp : Ev (Band.Patch d w)) (hw : Tame Ω.sub w) :
    Knitted Ω d z 1 (roll d z w) :=
  knit_patch h.slope h.day h.twist h.duration hp fun j x => (hw.jets x j).bound

lemma patch (h : Studio Ω d z P B) {w : Hy Wave}
    (hg : Ev (Band.Patch d g)) (hw : Ev (Band.Patch d w)) (ht : Tame Ω.sub w)
    (he : Ev (Shard.act P w = g)) :
    Sound Ω d z P B (roll d z g) (roll d z w) 0 := by
  refine ⟨?_, h.rolled hw ht, Knitted.zero⟩
  filter_upwards [h.slope, h.periodic, hg, hw, he] with i s hp hg hw he
  exact patch_plays s.pos s.ne hp hg hw he

lemma fires (h : Studio Ω d z P B) :
    Ev (∀ g, Watch 0 g → Watch 0 (volley P 0 g) ∧ Shard.act P (volley P 0 g) = g) := by
  obtain ⟨_, _, -, hv, -⟩ := h.retarded
  filter_upwards [hv] with i hv g hg
  exact ⟨hv.works hg, hv.eqn hg⟩

lemma volley_exp {s t d : ℝ} {z : ℂ} (hd : 1 ≤ d) (ht : 0 ≤ t)
    (hs : 1 ≤ s) (he : Real.exp (2 * s * d) ≤ ‖z‖) :
    Real.exp (s * (1 + t - 0)) ≤ ‖z‖ * Real.exp (rise d z * t / 2) := by
  obtain ⟨-, hl⟩ := rise_spec (one_pos.trans_le hd) (by positivity) he
  rw [sub_zero, mul_add, mul_one, Real.exp_add]
  refine mul_le_mul ((Real.exp_le_exp.mpr ?_).trans he)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (norm_nonneg _)
  · exact (show s ≤ 2 * s by linarith only [hs]).trans
      (le_mul_of_one_le_right (by positivity) hd)
  · linarith only [mul_le_mul_of_nonneg_right hl ht]

lemma volley_bound (h : Studio Ω d z P B) (hg : Cue Ω B k g) {x : Hy (V 4)}
    (hx : Ev (x 0 ∈ Icc 0 (edge k))) :
    AllJetAt Ω.sub (Real.exp (rise d z * x 0 / 2)) (volley P 0 g) x := by
  obtain ⟨j, s, hj, hv, hs, he⟩ := h.retarded
  intro m
  constructor
  · filter_upwards [hg.watch, hv] with i hg hv
    exact (hv.works hg).smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hc, hp, hC⟩ := Ω.sub.uniform (α := V 4)
    (fun y => y 0 ∈ Icc 0 (edge k)) (jnorm (m + 60000) g) (fun _ => 1)
    (fun y hy => (hg.jets y hy _).bound)
  have hm : Ev (m ≤ j) := hj (eventually_ge_atTop m)
  refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
    ((h.twist.mul_left .rfl).mul_right (Ω.sub.bound_one.mpr hc))
  filter_upwards [h.day, hx, hg.watch, hs, he, hv, hm, hp, hC] with i hd hx hg hs he hv hm hp hC
  refine (hv.bound hm hg hx.1 ?_).trans
    (mul_le_mul_of_nonneg_right (volley_exp hd hx.1 hs he) hp.le)
  intro y hy
  simpa only [abs_of_nonneg (jnorm_nonneg ..), abs_one, mul_one] using hC y
    ⟨hy.1, hy.2.trans hx.2⟩

lemma fringe_bound (h : Studio Ω d z P B) (hg : Cue Ω B k g) {x : Hy (V 4)}
    (hx : Ev (x 0 ∈ Icc 0 (edge k))) :
    AllJetAt Ω.sub (Real.exp (-B) * Real.exp (rise d z * x 0))
      (fringe P k g (volley P 0 g)) x := by
  by_cases he : Ev (Cyl.shift k ≤ x 0)
  · have b : 1 ≲[Ω.sub] Real.exp (rise d z * x 0 / 2) := by
      refine .of_le (.of_forall zero_le_one) ?_
      filter_upwards [hx, h.slope] with i hx s
      exact Real.one_le_exp (div_nonneg (mul_nonneg s.up hx.1) zero_le_two)
    have a := act_bound (h.coeffs.jets x) (mask_bound k (h.volley_bound hg hx))
    refine (a.sub (mask_bound k ((hg.jets x hx).mono b))).mono
      (.of_le (.of_forall (Real.exp_pos _).le) ?_)
    filter_upwards [hx, he, hg.length, h.strong] with i hx he hl s
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [he, hl, mul_le_mul_of_nonneg_right s.2 hx.1]
  · apply AllJetAt.zero.congr
    filter_upwards [h.fires, hg.watch, ev_not.mpr he] with i hv hg he
    exact ((continuous_apply 0).continuousAt.eventually
      (eventually_lt_nhds (lt_of_not_ge he))).mono
      fun _ hy => fringe_left (hv _ hg).2 hy

/-- The estimated pulse. Its residual is on the stripes, exponentially small there
on a fundamental slab (up to the budget). -/
lemma sound (h : Studio Ω d z P B) (hg : Cue Ω B k g) :
    Sound Ω d z P B (roll d z (mask k g)) (pulse d z P k g) (miss d z P k g) := by
  constructor
  · filter_upwards [h.slope, h.ticks, h.coeffs.cd, h.periodic, hg.watch, h.fires]
      with i s ht hP hp hg hv
    exact window_plays s.pos s.ne ht hP hp k hg (hv _ hg).1 (hv _ hg).2
  · refine knit_roll h.slope h.day h.twist hg.limit ?_ ?_
    · filter_upwards [hg.watch, h.fires] with i hg hv
      exact mask_parcel k (hv _ hg).1
    · intro j x hx
      refine (mask_bound k (h.volley_bound hg hx) j).bound.trans
        (.of_le (.of_forall (Real.exp_pos _).le) ?_)
      filter_upwards [hx, h.slope] with i hx s
      rw [one_mul, Real.exp_le_exp]
      exact half_le_self (mul_nonneg s.up hx.1)
  · refine knit_roll h.slope h.day h.twist hg.limit ?_
      (fun j _ hx => (h.fringe_bound hg hx j).bound)
    filter_upwards [h.coeffs.cd, hg.watch, h.fires] with i hP hg hv
    exact fringe_parcel hP k hg (hv _ hg).1

end Studio

/-! ## Splitting external forcing into real pulses -/

/-- Partition-of-unity cut of external forcing. -/
def cut (n : ℤ) (f : CF) (v : ℂ) : Wave :=
  fun x => (veil n (x 0) - veil 0 (x 0)) • f v x

section
variable {d : ℝ} {n : ℤ} {f : CF} {z : ℂ}

lemma cut_zero (n : ℤ) (v : ℂ) : cut n 0 v = 0 :=
  funext fun _ => smul_zero _

lemma cut_watch (hd : 1 ≤ d) (hn : Cyl.shift n = d)
    (hf : Interlace d z f) (v : ℂ) : Watch 0 (cut n f v) := by
  constructor
  · exact (((veil_cd n).sub (veil_cd 0)).comp (contDiff_apply ℝ ℝ 0)).smul (hf.cd v)
  · intro x hx
    rw [cut, veil_one, veil_one, sub_self, zero_smul]
    · rwa [Cyl.shift_zero]
    · rw [hn]; exact hx.trans (zero_le_one.trans hd)
  · intro x hx
    exact hf.support v x (fun h => hx (by rw [cut, h, smul_zero]))

lemma cut_parcel (hd : 1 ≤ d) (hn : Cyl.shift n = d)
    (hf : Interlace d z f) (v : ℂ) : Parcel 0 (edge n) (cut n f v) := by
  have h := cut_watch hd hn hf v
  refine ⟨h.smooth, h.supp, fun x hx => ⟨le_of_not_gt (fun e => hx (h.past _ e.le)), ?_⟩⟩
  refine le_of_not_gt fun e => hx ?_
  rw [cut, veil_zero e.le, veil_zero, sub_self, zero_smul]
  rw [Cyl.shift_zero]
  exact le_trans (add_le_add_left (hn.symm ▸ zero_le_one.trans hd) _) e.le

lemma cut_mask (hd : 1 ≤ d) (hn : Cyl.shift n = d)
    (hf : Interlace d z f) {k : ℤ} (hk : edge n ≤ Cyl.shift k) (v : ℂ) :
    mask k (cut n f v) = cut n f v := by
  funext x
  by_cases hx : cut n f v x = 0
  · exact (mask_off hx).trans hx.symm
  exact mask_left (((cut_parcel hd hn hf v).span x hx).2.trans hk)

lemma cut_roll_two (hd : 1 ≤ d) (hn : Cyl.shift n = d)
    (hf : Interlace d z f) {x : V 4} (hx : x 0 ∈ Ico 0 d) (u v : ℂ) :
    roll d z (cut n f u) v x =
      (1 - veil 0 (x 0)) • (v.re • f u x) +
      veil 0 (x 0) • ((v * z⁻¹).re • f u (x + tx d 0)) := by
  have h0 : cut n f u x = (1 - veil 0 (x 0)) • f u x := by
    rw [cut, veil_one (hn.symm ▸ hx.2.le)]
  have h1 : cut n f u (echo d 1 x) = veil 0 (x 0) • f u (x + tx d 0) := by
    have h : veil n (x 0 + d) = veil 0 (x 0) := by
      simpa only [zero_add, hn] using veil_add 0 n (x 0)
    rw [cut, echo_time, Int.cast_one, one_mul, h]
    rw [veil_zero (k := 0) (t := x 0 + d), sub_zero, echo_one]
    rw [Cyl.shift_zero]; linarith only [hx.1, hd]
  rw [roll_eq (s := {0, 1}), Finset.sum_pair (by decide), echo_zero, neg_zero, zpow_zero,
    mul_one, zpow_neg_one, h0, h1, smul_comm v.re, smul_comm (v * z⁻¹).re]
  intro l hl
  by_contra he
  have hb := (cut_parcel hd hn hf u).span _ he
  rw [echo_time, edge, hn] at hb
  have dp := one_pos.trans_le hd
  have lo : (-1 : ℝ) < l := by
    apply (mul_lt_mul_iff_left₀ dp).mp
    linarith only [hx.2, hb.1]
  have hi : (l : ℝ) < 2 := by
    apply (mul_lt_mul_iff_left₀ dp).mp
    linarith only [hx.1, hd, hb.2]
  have : -1 < l ∧ l < 2 := by exact_mod_cast And.intro lo hi
  rw [Finset.mem_insert, Finset.mem_singleton] at hl
  omega

lemma cut_reconstruct (hd : 1 ≤ d) (hn : Cyl.shift n = d) (hz : z ≠ 0)
    (hf : Interlace d z f) :
    roll d z (cut n f 1) + Complex.I • roll d z (cut n f (-Complex.I)) = f := by
  have dp := one_pos.trans_le hd
  refine Interlace.ext_fundamental
    (((cut_parcel hd hn hf 1).interlace dp hz).add
      (((cut_parcel hd hn hf _).interlace dp hz).smul Complex.I)) hf dp hz ?_
  have e (u : ℂ) (y : V 4) :
      u.re • f 1 y + (u * Complex.I).re • f (-Complex.I) y = f u y := by
    rw [Complex.mul_I_re, neg_smul, ← sub_eq_add_neg]
    exact congrFun (f.formula u).symm y
  intro v x hx
  rw [Cx.add_apply, Cx.smul_apply, Pi.add_apply, cut_roll_two hd hn hf hx,
    cut_roll_two hd hn hf hx, add_add_add_comm, mul_right_comm v Complex.I z⁻¹,
    ← smul_add, ← smul_add, e, e, hf.twist, mul_assoc, inv_mul_cancel₀ hz,
    mul_one, ← add_smul, sub_add_cancel, one_smul]

end

/-! ## Play external forcing -/

namespace Studio

variable {Ω : Scale} {d B : Hy ℝ} {z : Hy ℂ} {P : Hy Forecast} {f : Hy CF}

lemma envelope_short (h : Studio Ω d z P B) (hf : Twined Ω d z f)
    (v : Hy ℂ) (hv : ‖v‖ ≲[Ω.sub] 1) {x : Hy (V 4)} (hx : Ev (x 0 ≤ d + d)) :
    AllJetAt Ω.sub 1 (f v) x := by
  intro j
  refine ⟨?_, (hf.envelope h.slope j v x hv).trans ?_⟩
  · filter_upwards [hf.interlace] with i hi
    exact (hi.cd v).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  refine Budget.Bound.trans (.of_le (.of_forall (Real.exp_pos _).le) ?_)
    (h.twist.mul_left h.twist)
  filter_upwards [h.slope, hx] with i s hx
  rw [← s.eqn, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left hx s.up

lemma cut_jet (h : Studio Ω d z P B) (hf : Twined Ω d z f) {n : Hy ℤ}
    (hn : Ev (Cyl.shift n = d)) (v : ℂ) (x : Hy (V 4)) :
    AllJetAt Ω.sub 1 (cut n f v) x := by
  by_cases hx : Ev (x 0 ∈ Icc 0 (edge n))
  · have hx' : Ev (x 0 ≤ d + d) := by
      filter_upwards [hx, hn, h.day] with i hx hn hd
      apply hx.2.trans
      rw [edge, hn]
      exact add_le_add le_rfl ((by norm_num : (0.01 : ℝ) ≤ 1).trans hd)
    exact (((veil_time n x).sub (veil_time 0 x)).smul
      (h.envelope_short hf v (.const _) hx')).mono (.const _)
  · apply AllJetAt.zero.congr
    filter_upwards [ev_not.mpr hx, h.day, hn, hf.interlace] with i hx hd hn hf
    exact (cut_parcel hd hn hf v).off hx

lemma window_exists (h : Studio Ω d z P B) :
    ∃ k : Hy ℤ, Ev (B ≤ Cyl.shift k) ∧ edge k ≲[Ω.sub] 1 := by
  have p : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : Hy ℤ := ⌈B / Real.log 2⌉
  have e : Ev (B ≤ Cyl.shift k) :=
    .of_forall ((div_le_iff₀ p).mp (Int.le_ceil _))
  refine ⟨k, e, Budget.Bound.add ?_ (.const 0.01)⟩
  refine Budget.Bound.trans (.of_le ?_ ?_) (h.upper.add (.const (Real.log 2)))
  · filter_upwards [h.day, h.lower, e] with i hd hl he
    exact le_trans (by positivity) (hl.trans he)
  · filter_upwards with i
    have u : (k : ℝ) ≤ B / Real.log 2 + 1 := (Int.ceil_lt_add_one _).le
    refine (mul_le_mul_of_nonneg_right u p.le).trans_eq ?_
    rw [add_mul, div_mul_cancel₀ _ p.ne', one_mul]

/-- Play external forcing by two real cues and superposition. -/
lemma external (h : Studio Ω d z P B) (hf : Twined Ω d z f) :
    ∃ w E : Hy CF, Sound Ω d z P B f w E ∧ Ev (f = 0 → w = 0) := by
  obtain ⟨n, hn⟩ := ev_exists.mp h.ticks
  obtain ⟨k, hk, hl⟩ := h.window_exists
  have hc (v : ℂ) : Cue Ω B k (cut n f v) := by
    refine ⟨hk, hl, ?_, fun x _ => h.cut_jet hf hn v x⟩
    filter_upwards [h.day, hn, hf.interlace] with i hd hn hf
    exact cut_watch hd hn hf v
  have s := (h.sound (hc 1)).add
    ((h.sound (hc (-Complex.I))).smul (c := Complex.I) (.const _))
  refine ⟨_, _, s.congr ?_ (.of_forall rfl) (.of_forall rfl), ?_⟩
  · filter_upwards [h.day, h.lower, hn, hk, h.slope, hf.interlace]
      with i hd hb hn hk hs hf
    have hlen : edge n ≤ Cyl.shift k := by
      rw [edge, hn]
      exact le_trans (add_le_add le_rfl (by norm_num)) (hb.trans hk)
    rw [cut_mask hd hn hf hlen, cut_mask hd hn hf hlen, cut_reconstruct hd hn hs.ne hf]
  · obtain ⟨_, _, -, hv, -⟩ := h.retarded
    filter_upwards [hv] with i hv he
    rw [he, cut_zero, cut_zero, pulse, hv.zero, mask_zero, roll_zero, smul_zero, add_zero]

end Studio

/-! ## Performance hall

It remains to play pulses from emission and run feedback. We give the
echo analysis here, before connecting the circuit.
-/

/-- Last full tick when emitting from node `i`. -/
def Form.bell (F : Form) (i : UnitID) : ℤ :=
  i.slot + F.wait i

/-- Start of a reading. -/
abbrev Form.kick (F : Form) (j : UnitID) : ℝ :=
  F.way.kick j.origin j

abbrev Form.duty (F : Form) (i : UnitID) : Set Desk :=
  Stab.Port.Control.duty (F.r i) (F.r i)

abbrev Form.next (F : Form) (j : UnitID) (k : ℤ) :=
  j.shift (k * F.way.ticks)

def Form.loud (F : Form) (i : UnitID) (x : V 4) : Prop :=
  ∃ l, F.way.On F.side i l x ∧ F.way.Out F.side i l (x 0)

/-- Windowed and rolled drive for a single pulse. -/
def drive (F : Form) (z : ℂ) (i : UnitID) (g : Wave) : CF :=
  roll F.d z (mask (F.bell i) g)

/-- Echo count after which no pulse can still be audible. -/
def Horizon (F : Form) (N : ℕ) : Prop :=
  ∀ i ∈ F.fund, ∀ j ∈ F.fund, edge (F.bell i) ≤ F.kick j + N * F.d

lemma horizon_exists {F : Form} (hd : 1 ≤ F.d) : ∃ N ≥ 2, Horizon F N := by
  refine ((eventually_ge_atTop 2).and ?_).exists
  refine F.fund.eventually_all.mpr fun i _ => F.fund.eventually_all.mpr fun j _ => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (edge (F.bell i) - F.kick j))] with N hN
  exact sub_le_iff_le_add'.mp (hN.trans (le_mul_of_one_le_right (by positivity) hd))

structure Hall (F : Form) (N : ℕ) : Prop where
  funds : F.Funds
  way : F.way.Good
  edible (i) : F.way.has i → ∀ l ∈ F.way.labels i, ∀ w, Continuous w →
    F.way.Edible i w l (F.kick i) (F.way.clock i l.1)
  duty (i) : F.way.has i → F.side = i.origin → ∀ l ∈ F.duty i, F.way.size i l < 1
  duration {i} : i ∈ F.fund → F.d ≤ Cyl.shift (F.bell i)
  horizon : Horizon F N

lemma shift_mono : Monotone Cyl.shift :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) (Real.log_pos one_lt_two).le

lemma shift_step (k : ℤ) : Cyl.shift (k + 1) = Cyl.shift k + Real.log 2 := by
  rw [Cyl.shift_add]; simp only [Cyl.shift, Int.cast_one, one_mul]

lemma day {F : Form} (h : F.way.Good) : 1 ≤ F.d := by
  have s : 1 ≤ Cyl.shift 2 := by
    rw [Cyl.shift, Int.cast_ofNat]
    linarith only [Real.one_sub_inv_le_log_of_pos zero_lt_two]
  exact s.trans (shift_mono (by exact_mod_cast h.ticks_two))

lemma not_stripe {i : UnitID} {t : ℝ} (ht : i.age t ∈ Ioo 0.11 (Real.log 2 - 0.11)) :
    ¬ Stripe t := by
  unfold UnitID.age at ht
  rintro ⟨k, hlo, hhi⟩
  rcases le_or_gt k i.slot with h | h
  · linarith only [shift_mono h, ht.1, hhi]
  · have e := shift_mono (Int.add_one_le_iff.mpr h)
    rw [shift_step] at e
    linarith only [e, ht.2, hlo]

lemma fifteen_le : 15 * Way.L ≤ Way.maxT := by norm_num [Way.maxT, Way.L]

lemma echo_way (F : Form) (k : ℤ) (x : V 4) :
    echo F.d k x = x + tx (Cyl.shift (k * F.way.ticks)) 0 := by
  rw [Cyl.shift_mul]
  rfl

namespace Hall
variable {F : Form} {N : ℕ} (h : Hall F N)
variable {i j : UnitID} {k : ℤ} {t : ℝ} {l : Desk} {x : V 4}
include h

lemma pos : 0 < F.d :=
  one_pos.trans_le (day h.way)

lemma has (hi : i ∈ F.fund) : F.way.has i :=
  ((h.funds _).mp hi).1

lemma home (hi : i ∈ F.fund) : i.Home F.way.ticks :=
  ((h.funds _).mp hi).2.1

lemma side (hi : i ∈ F.fund) : F.side = i.origin :=
  ((h.funds _).mp hi).2.2

lemma small (hi : i ∈ F.fund) (hl : l ∈ F.duty i) : F.way.size i l < 1 :=
  h.duty i (h.has hi) (h.side hi) l hl

lemma label (hi : i ∈ F.fund) (hl : l ∈ F.duty i) : l ∈ F.way.labels i :=
  (h.small hi hl).trans (by norm_num)

lemma next_has (hj : F.way.has j) (k) : F.way.has (F.next j k) :=
  ((h.way.repeat_echo k).has j).mpr hj

lemma next_label (hj : F.way.has j) (hl : l ∈ F.way.labels j) (k) :
    l ∈ F.way.labels (F.next j k) := by
  rwa [Form.next, (h.way.repeat_echo k).labels hj]

lemma early (hi : i ∈ F.fund) (ht : i.age t < Real.log 2 - 0.11) : t ≤ F.d := by
  apply le_trans _ (shift_mono (Int.add_one_le_iff.mpr (h.home hi).2))
  rw [shift_step]
  unfold UnitID.age at ht
  linarith only [ht]

lemma diagonal (hi : i ∈ F.fund) (hj : j ∈ F.fund) (k) :
    i = F.next j k ↔ i = j ∧ k = 0 := by
  unfold Form.next
  constructor
  · rintro rfl
    have e := Tag.epoch_eq_zero (h.home hi)
    rw [UnitID.epoch_shift_mul _ _ (lt_of_lt_of_le (by decide) h.way.ticks_two),
      Tag.epoch_eq_zero (h.home hj), zero_add] at e
    refine ⟨?_, e⟩
    rw [e, zero_mul, UnitID.shift_zero]
  · rintro ⟨rfl, rfl⟩
    rw [zero_mul, UnitID.shift_zero]

lemma diamond_next (hj : F.way.has j) (hx : x ∈ F.way.diamond j (15 * Way.L)) (k) :
    echo F.d k x ∈ F.way.diamond (F.next j k) (15 * Way.L) := by
  rw [echo_way]
  exact ((h.way.repeat_echo k).diamond hj _ _).mpr hx

lemma exterior_next (hx : x ∈ F.way.exterior F.side) (k) :
    echo F.d k x ∈ F.way.exterior F.side := by
  rw [echo_way]
  exact (h.way.repeat_echo k).exterior.mpr hx

lemma loud_next (hx : F.loud j x) (k) :
    F.loud (F.next j k) (echo F.d k x) := by
  obtain ⟨l, hon, hout⟩ := hx
  rw [echo_way]
  exact ⟨l, (h.way.repeat_echo k).on.mpr hon, ((h.way.repeat_echo k).out hon.has).mpr hout⟩

variable {z : ℂ}

lemma quiet {f w E : CF} (p : Plays F.d z F.P f w E) :
    F.Quiet E :=
  fun _ hi _ _ hx => p.off _ (not_stripe
    (h.way.tile_slot hi (h.way.diamond_tile hi fifteen_le hx)))

lemma column_quiet {b : Band} (hb : b.Guard F) :
    F.Quiet (roll F.d z b.column) := by
  intro j hj he x hx
  refine roll_none fun k => of_not_not fun hne => ?_
  exact (hb.avoids _ (h.next_has hj k) he _ (h.diamond_next hj hx k)).1 (subset_closure hne)

/-! ## Where drive goes

The smooth pulse agrees with emission off the hole. Thus, in the exterior,
only its own outgoing lanes (and echoes) get driven. At a fundamental
diamond, or in the exterior on a fundamental outgoing lane, only the
corresponding sender contributes, with no nontrivial echo.
-/

section
variable (hi : i ∈ F.fund) {Z : Desk → ℝ} {g : Wave}
variable (out : ∀ x, x ∉ F.way.hole i → g x = F.way.emission i Z x)
include hi out

lemma loud_of_ne (hx : x ∉ F.way.hole i) (hne : g x ≠ 0) : F.loud i x := by
  rw [out _ hx] at hne
  rw [Form.loud, h.side hi]
  by_contra e
  exact hne (Way.emission_off (fun l hon hout => e ⟨l, hon, rfl, hout⟩) Z)

lemma loud_at_exterior (hx : x ∈ F.way.exterior F.side) (hne : g x ≠ 0) : F.loud i x :=
  h.loud_of_ne hi out (hx.2 i (h.has hi) (h.side hi)) hne

lemma drive_quiet (hx : x ∈ F.way.exterior F.side) (hq : ¬ ∃ j, F.loud j x) (v : ℂ) :
    drive F z i g v x = 0 := by
  refine roll_none (fun k => mask_off ?_) v
  by_contra ne
  have b := h.loud_next (h.loud_at_exterior hi out (h.exterior_next hx k) ne) (-k)
  rw [echo_echo, add_neg_cancel, echo_zero] at b
  exact hq ⟨_, b⟩

lemma owner_lane (hx : x ∈ F.way.exterior F.side) (hj : F.loud j x) (hne : g x ≠ 0) :
    i = j := by
  obtain ⟨_, hi, _⟩ := h.loud_at_exterior hi out hx hne
  obtain ⟨_, hj, _⟩ := hj
  exact (h.way.unique hi hj).1

lemma owner_diamond (hj : F.way.has j) (hs : F.side = j.origin)
    (hx : x ∈ F.way.diamond j (15 * Way.L)) (hne : g x ≠ 0) : i = j := by
  have tile := h.way.diamond_tile hj fifteen_le hx
  by_cases ho : x ∈ F.way.hole i
  · exact h.way.tile_unique (h.has hi) hj ((h.side hi).symm.trans hs)
      (h.way.hole_tile (h.has hi) ho) tile
  obtain ⟨_, hon, _⟩ := h.loud_of_ne hi out ho hne
  exact (h.way.tile_own hj hs tile hon).symm

omit out in
lemma drive_diag (hj : j ∈ F.fund)
    (hx : ∀ k, g (echo F.d k x) ≠ 0 → i = F.next j k) (v : ℂ) :
    drive F z i g v x = if i = j then v.re • mask (F.bell i) g x else 0 := by
  have b (k) (ne : g (echo F.d k x) ≠ 0) := (h.diagonal hi hj k).mp (hx k ne)
  split
  · exact roll_single (fun k hk => mask_off (of_not_not fun ne => hk (b k ne).2)) v
  · rename_i he
    exact roll_none (fun k => mask_off (of_not_not fun ne => he (b k ne).1)) v

lemma drive_lane (hj : j ∈ F.fund)
    (hx : x ∈ F.way.exterior F.side) (hl : F.loud j x) (v : ℂ) :
    drive F z i g v x =
      if i = j then v.re • F.taper i (x 0)^2 • F.way.emission i Z x else 0 := by
  rw [h.drive_diag hi hj (fun k => h.owner_lane hi out
    (h.exterior_next hx k) (h.loud_next hl k)), mask, out _ (hx.2 i (h.has hi) (h.side hi))]
  rfl

lemma drive_diamond (hj : j ∈ F.fund)
    (hx : x ∈ F.way.diamond j (15 * Way.L)) (v : ℂ) :
    drive F z i g v x = if i = j then v.re • g x else 0 := by
  have a := h.has hj
  have s := h.way.tile_slot a (h.way.diamond_tile a fifteen_le hx)
  rw [h.drive_diag hi hj (fun k => h.owner_diamond hi out
    (h.next_has a k) (h.side (i := j) hj) (h.diamond_next a hx k)),
    mask_left ((h.early hj s.2).trans (h.duration hi))]

end

/-! ## How it sounds

Reading a rolled, windowed volley reduces to readings on a ladder of
echoes: translate the listener node instead of translating the field.
All but the first `N` nonnegative echo counts are silent.
-/

section
variable (hj : j ∈ F.fund) (hl : l ∈ F.way.labels j) {u w : Wave}
include hj hl

lemma kick_clock : F.kick j ≤ F.way.clock j l.1 :=
  ((h.way.kick_seam (h.has hj)).trans (h.way.seams (h.has hj) hl).1).le

lemma clock_day : F.way.clock j l.1 ≤ F.d :=
  h.early hj (h.way.clock_in_slot (h.has hj) hl).2

open Stab.Port in
lemma long_next (k : ℤ) (u : Wave) :
    F.way.long j (u ∘ echo F.d k) l = F.way.long (F.next j k) u l := by
  have r := h.way.repeat_echo k
  have a := h.has hj
  unfold Way.long Way.read Form.next
  rw [UnitID.shift_origin, r.kick a, r.clock a, ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (h.kick_clock hj hl)]
  intro t ht
  have sky := r.sky a (Way.size_le hl) ((h.way.start_kick _ a hl).le.trans ht.1)
  simp only [Way.rate, UnitID.shift_origin, sky, Function.comp_apply,
    echo_way, receive, Sky.src, Sky.nullVec, Sky.cov, Sky.shift, r.met]

lemma long_congr
    (eq : ∀ t ∈ Icc (F.kick j) (F.way.clock j l.1),
      u (F.way.place j.origin j l t) = w (F.way.place j.origin j l t)) :
    F.way.long j u l = F.way.long j w l := by
  refine Way.read_congr ?_
  rw [uIoo_of_le (h.kick_clock hj hl)]
  intro t ht
  rw [Way.sky_place]
  exact eq t (Ioo_subset_Icc_self ht)

lemma long_add (hu : Continuous u) (hw : Continuous w) :
    F.way.long j (u + w) l = F.way.long j u l + F.way.long j w l :=
  Way.read_add (h.edible _ (h.has hj) _ hl _ hu) (h.edible _ (h.has hj) _ hl _ hw)

lemma long_sum {ι : Type} {s : Finset ι} {u : ι → Wave}
    (hu : ∀ i ∈ s, Continuous (u i)) :
    F.way.long j (∑ i ∈ s, u i) l = ∑ i ∈ s, F.way.long j (u i) l :=
  Way.read_sum (fun _ hi => h.edible _ (h.has hj) _ hl _ (hu _ hi))

omit h hj hl in
lemma long_smul (c : ℝ) (u : Wave) :
    F.way.long j (c • u) l = c * F.way.long j u l :=
  Way.read_smul ..

variable (hi : i ∈ F.fund)
include hi

omit hl in
lemma roll_window (hu : Watch 0 u) (v : ℂ) {x : V 4}
    (hx : x 0 ∈ Icc (F.kick j) F.d) :
    roll F.d z (mask (F.bell i) u) v x =
      ∑ e ∈ Finset.range N, (v * z ^ (-(e : ℤ))).re •
        mask (F.bell i) u (echo F.d e x) := by
  rw [roll_eq (s := (Finset.range N).image (Nat.cast : ℕ → ℤ)), Finset.sum_image]
  · exact (Nat.cast_injective (R := ℤ)).injOn
  intro k hk
  rcases lt_or_ge k 0 with kn | kp
  · refine mask_off (hu.past _ ?_)
    have a : k ≤ -1 := by omega
    have b := mul_le_mul_of_nonneg_right (Int.cast_le.mpr a) h.pos.le
    rw [Int.cast_neg, Int.cast_one, neg_one_mul] at b
    rw [echo_time]
    exact (add_le_add hx.2 b).trans_eq (add_neg_cancel _)
  · have a : (N : ℤ) ≤ k := by
      refine le_of_not_gt fun e => hk ?_
      exact Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    have b : (N : ℝ) ≤ k := by exact_mod_cast a
    exact mask_right ((h.horizon _ hi _ hj).trans
      (add_le_add hx.1 (mul_le_mul_of_nonneg_right b h.pos.le)))

lemma long_window (hu : Watch 0 u) (v : ℂ) :
    F.way.long j (roll F.d z (mask (F.bell i) u) v) l =
      ∑ e ∈ Finset.range N, (v * z ^ (-(e : ℤ))).re *
        F.way.long (F.next j e) (mask (F.bell i) u) l := by
  rw [h.long_congr hj hl
    (w := ∑ e ∈ Finset.range N, (v * z ^ (-(e : ℤ))).re •
      (mask (F.bell i) u ∘ echo F.d e)), h.long_sum hj hl]
  · exact Finset.sum_congr rfl fun e _ => by rw [long_smul, h.long_next hj hl]
  · exact fun _ _ =>
      ((mask_parcel _ hu).cd.continuous.comp (echo_cd _ _).continuous).const_smul _
  · intro t ht
    rw [Finset.sum_apply]
    exact h.roll_window hj hi hu v ⟨ht.1, ht.2.trans (h.clock_day hj hl)⟩

end

end Hall

/-! ## Synchronize the windows -/

abbrev Form.waitTime (F : Form) (i : UnitID) : ℝ := Cyl.shift (F.wait i)

/-- Bookkeeping to play all pulses. -/
structure Program (Ω : Scale) (F : Hy Form) (B : Hy ℝ) : Prop where
  funds : Ev F.Funds
  way : Ev F.way.Good
  count : Nat.cast F.fund.card ≲[Ω.sub] 1
  duration : Ev (F.d + 1 ≤ B)
  upper : B ≲[Ω.sub] 1
  tail : Real.exp (-B) ≺[Ω.poly] 1
  waits : Ev (∀ i ∈ F.fund, B ≤ F.waitTime i)
  limit (i : Hy UnitID) : Ev (i ∈ F.fund) → F.waitTime i ≲[Ω.sub] 1

lemma shift_bell (F : Form) (i : UnitID) :
    Cyl.shift (F.bell i) = Cyl.shift i.slot + F.waitTime i :=
  Cyl.shift_add ..

namespace Program
variable {Ω : Scale} {F : Hy Form} {B : Hy ℝ} (p : Program Ω F B)
include p

lemma day : Ev (1 ≤ F.d) :=
  p.way.mono fun h => Replay.day h

lemma length : Ev (∀ i ∈ F.fund, B ≤ Cyl.shift (F.bell i)) := by
  filter_upwards [p.funds, p.waits] with _ hf hw i hi
  rw [shift_bell]
  exact (hw i hi).trans (le_add_of_nonneg_left
    (Cyl.shift_zero ▸ shift_mono ((hf i).mp hi).2.1.1))

lemma length_day : Ev (∀ i ∈ F.fund, F.d ≤ Cyl.shift (F.bell i)) := by
  filter_upwards [p.duration, p.length] with _ hd hl i hi
  exact le_trans (le_add_of_nonneg_right zero_le_one) (hd.trans (hl i hi))

variable {i : Hy UnitID} (hi : Ev (i ∈ F.fund))
include hi

lemma bell_limit : edge (F.bell i) ≲[Ω.sub] 1 := by
  have hs : Cyl.shift i.slot ≲[Ω.sub] 1 := by
    refine Budget.Bound.trans (.of_le ?_ ?_) p.upper
    · filter_upwards [hi, p.funds] with _ hi hf
      exact Cyl.shift_zero ▸ shift_mono ((hf _).mp hi).2.1.1
    · filter_upwards [hi, p.funds, p.duration] with _ hi hf hd
      have h : Cyl.shift i.slot ≤ F.d := shift_mono ((hf _).mp hi).2.1.2.le
      exact h.trans ((le_add_of_nonneg_right zero_le_one).trans hd)
  simp only [edge, shift_bell]
  exact (hs.add (p.limit i hi)).add (.const _)

lemma age {t : Hy ℝ} (ht : Ev (t ≤ edge (F.bell i))) :
    Ev (i.age t ≤ 2 * F.waitTime i) := by
  filter_upwards [ht, hi, p.waits, p.duration, p.day] with _ ht hi hw hd ha
  rw [edge, shift_bell] at ht
  unfold UnitID.age
  linarith only [ht, hw i hi, hd, ha]

end Program

/-- Tail estimate for fallback window when there are no nodes. -/
lemma log_sq_negl (Ω : Scale) :
    Real.exp (-(Real.log Ω.K * Real.log Ω.K)) ≺[Ω.poly] 1 := by
  refine Ω.huge.strict_poly_iff.mpr fun d hd => ?_
  filter_upwards [Ω.K_pos, Ω.log_pos, Ω.huge.log _ hd] with _ hp hl he
  rw [Real.rpow_def_of_pos hp, abs_of_pos (Real.exp_pos _), abs_one,
    ← Real.exp_add, Real.exp_lt_one_iff, ← sub_eq_add_neg, sub_neg]
  exact mul_lt_mul_of_pos_left he hl

lemma program_exists (Ω : Scale) (F : Hy Form) (hk : Huge 1 Ω.K)
    (hf : Ev F.Funds) (hw : Ev F.way.Good) (hd : Std 1 F.d)
    (hc : Nat.cast F.fund.card ≲[Ω.sub] 1)
    (hwHuge : ∀ i : Hy UnitID, Ev (i ∈ F.fund) → Huge 1 (F.waitTime i))
    (hu : ∀ i : Hy UnitID, Ev (i ∈ F.fund) → F.waitTime i ≲[Ω.sub] 1)
    (ht : ∀ i : Hy UnitID, Ev (i ∈ F.fund) → Real.exp (-F.waitTime i) ≺[Ω.poly] 1) :
    ∃ B : Hy ℝ, Program Ω F B := by
  by_cases h : Ev F.fund.Nonempty
  · obtain ⟨i, hi⟩ := ev_exists.mp (h.mono fun h => F.fund.exists_min_image F.waitTime h)
    refine ⟨F.waitTime i, hf, hw, hc, ?_, hu i hi.left, ht i hi.left, hi.right, hu⟩
    exact (hwHuge i hi.left _ (hd.map (· + 1))).mono fun e => e.le
  · have hl := Ω.log_slim.1.mono Ω.slim_le
    refine ⟨Real.log Ω.K * Real.log Ω.K, hf, hw, hc, ?_, hl.mul_left hl, log_sq_negl Ω, ?_, hu⟩
    · filter_upwards [hk.log.one_lt, hk.log _ (hd.map (· + 1))] with _ hp he
      exact he.le.trans (le_mul_of_one_le_right (by positivity) hp.le)
    · filter_upwards [ev_not.mpr h] with _ hn i hi
      exact (hn ⟨i, hi⟩).elim

open Circuit Control.Payload MeasureTheory

/-! ## Circuit inputs -/

/-- Reading offset to supply the circuit. Includes the incident
external wave. -/
def inlet (F : Form) (y : Script) (u : CF) : Script :=
  y + fun j c => masked F.way j (u (probe c))

def sample (ψ : Wave) (f : CF) : ℂ :=
  ⟨∫ x, ψ x ⬝ᵥ f (probe false) x, ∫ x, ψ x ⬝ᵥ f (probe true) x⟩

/-- Circuit observation target after debiting the external test. -/
def aim (k : Kit) (goal : ℂ) (f : CF) : ℂ :=
  goal - sample k.ψ f

lemma inlet_zero (F : Form) : inlet F 0 0 = 0 := by
  rw [inlet, zero_add]
  funext j c l
  simp only [masked, Cx.zero_apply, Way.long, Way.read_zero, mul_zero, Pi.zero_apply]

lemma sample_re (ψ : Wave) (f : CF) (c : Bool) :
    (probe c * sample ψ f).re = ∫ x, ψ x ⬝ᵥ f (probe c) x := by
  cases c
  · rw [probe, one_mul]
    rfl
  · rw [probe, neg_mul, mul_comm, Complex.neg_re, Complex.mul_I_re, neg_neg]
    rfl

lemma sample_zero (ψ : Wave) : sample ψ 0 = 0 := by
  simp only [sample, Cx.zero_apply, Pi.zero_apply, dotProduct_zero, integral_zero]
  rfl

lemma sample_blank (f : CF) : sample 0 f = 0 := by
  simp only [sample, Pi.zero_apply, zero_dotProduct, integral_zero]
  rfl

/-! ## Single-sender notes -/

structure Booth (F : Form) (k : Kit) (z : ℂ) : Prop where
  hall : Hall F k.N
  work : Working F k
  horizon : 0 < k.N
  ne : z ≠ 0
  fires (g) : Watch 0 g → Watch 0 (volley F.P 0 g) ∧ Shard.act F.P (volley F.P 0 g) = g

/-- Column reply field. -/
def column (F : Form) (k : Kit) (z : ℂ) : CF :=
  roll F.d z k.w

def note (F : Form) (z : ℂ) (i : UnitID) (g : Wave) : CF :=
  pulse F.d z F.P (F.bell i) g

def word (k : Kit) (j i : UnitID) (e : ℕ) (Z : Desk → ℝ) (l : Desk) : ℝ :=
  ∫ s in (if j = i ∧ e = 0 then Iio l.1 else univ),
    ∫ p, k.K j i e (l,s,p) * Z (s,p)

/-- Contribution to the circuit hearing from a single
sender-channel pair, at arbitrary complex probe. -/
def phrase (k : Kit) (z : ℂ) (j i : UnitID) (Z : Desk → ℝ) (l : Desk) (v : ℂ) : ℝ :=
  ∑ e ∈ Finset.range k.N, (v * (z ^ e)⁻¹).re * word k j i e Z l

namespace Booth
variable {F : Form} {k : Kit} {z : ℂ} (h : Booth F k z)
variable {i j : UnitID} {l : Desk}
include h

lemma column_field : Interlace F.d z (column F k z) :=
  h.work.patch.parcel.interlace h.hall.pos h.ne

lemma inlet_re (hj : j ∈ F.fund) (hl : l ∈ F.duty j) (y : Script) (u : CF) (c : Bool) :
    inlet F y u j c l = y j c l + F.way.long j (u (probe c)) l := by
  simp only [inlet, Pi.add_apply, masked]
  rw [Real.smoothTransition.one_of_one_le, one_mul]
  linarith only [h.hall.small hj hl]

lemma column_read (hj : j ∈ F.fund) (hl : l ∈ F.duty j) (v : ℂ) :
    F.way.long j (column F k z v) l = v.re * k.col j l := by
  rw [h.hall.long_congr hj (h.hall.label hj hl) (w := v.re • k.w),
    Hall.long_smul, h.work.read j hj hl]
  intro t ht
  rw [← Way.sky_place]
  exact roll_single (fun e he => h.work.silent j l t e hj hl ht he) v

variable {Z : Desk → ℝ} {p g : Wave} (m : Fragment F i Z p g)
include m

lemma note_field : Interlace F.d z (note F z i g) :=
  (mask_parcel _ (h.fires _ m.watch).1).interlace h.hall.pos h.ne

variable (hi : i ∈ F.fund) (hj : j ∈ F.fund) (hl : l ∈ F.duty j)
include hi hj hl

/-- One echo: read on the shifted receiver. -/
lemma read_word {e : ℕ} (he : e < k.N) :
    word k j i e Z l =
      F.way.long (F.next j e) (mask (F.bell i) (volley F.P 0 g)) l +
        if e = 0 then (if i = j then F.way.short i p l else 0) else 0 := by
  obtain ⟨watch, eq⟩ := h.fires _ m.watch
  have aj := h.hall.has hj
  have b := m.read watch eq (h.hall.next_has aj e) (h.hall.side (i := j) hj)
    (h.work.sends j i e hj hi he) (h.work.aperture i hi) l
    (h.hall.next_label aj (h.hall.label hj hl) e) (h.work.aperture j hj hl)
  simp only [h.hall.diagonal hi hj, Int.natCast_eq_zero, decide_eq_true_eq] at b
  simp only [← ite_and, and_comm (a := e = 0)]
  exact b.symm

/-- The note together with its local pole correction renders
exactly the corresponding phrase, i.e. its part in the hearing. -/
lemma read_note (v : ℂ) :
    phrase k z j i Z l v =
      F.way.long j (note F z i g v) l +
        if i = j then v.re * F.way.short i p l else 0 := by
  rw [note, pulse, h.hall.long_window hj (h.hall.label hj hl) hi (h.fires _ m.watch).1]
  have b : (∑ e ∈ Finset.range k.N, if e = 0 then
      (v * (z ^ e)⁻¹).re * (if i = j then F.way.short i p l else 0) else 0) =
      if i = j then v.re * F.way.short i p l else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr h.horizon), pow_zero,
      inv_one, mul_one, mul_ite, mul_zero]
  rw [← b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h.read_word m hi hj hl (Finset.mem_range.mp he), mul_add, zpow_neg,
    zpow_natCast, mul_ite, mul_zero]

end Booth

/-! ## Mix -/

def mix (F : Form) (u : UnitID → Bool → CF) : CF :=
  ∑ i ∈ F.fund, ∑ b : Bool, osc b • u i b

lemma mix_apply (F : Form) (u : UnitID → Bool → CF) (v : ℂ) :
    mix F u v = ∑ i ∈ F.fund, ∑ b, u i b (v * osc b) := by
  simp only [mix, Cx.sum_apply, Cx.smul_apply]

lemma probe_osc (b c : Bool) : (probe c * osc b).re = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [probe, osc]

/-- The diagonal in node and in oscillator. -/
lemma mix_diag {E : Type} [AddCommMonoid E] [Module ℝ E] {F : Form} {j : UnitID}
    (hj : j ∈ F.fund) (c : Bool) (a : UnitID → Bool → E) :
    (∑ i ∈ F.fund, ∑ b, if i = j then (probe c * osc b).re • a i b else 0) = a j c := by
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', ite_eq_left hj]
  simp only [probe_osc, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma mix_at {F : Form} {j : UnitID} {u : UnitID → Bool → CF} {x : V 4}
    (hj : j ∈ F.fund) (c : Bool) (a : UnitID → Bool → EAlg.Ten ℝ)
    (hu : ∀ i ∈ F.fund, ∀ b v, u i b v x = if i = j then v.re • a i b else 0) :
    mix F u (probe c) x = a j c := by
  rw [← mix_diag hj c a, mix_apply]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun b _ => hu i hi b _

lemma Hall.mix_long {F : Form} {N : ℕ} (h : Hall F N) {j : UnitID} {l : Desk}
    {u : UnitID → Bool → CF}
    (hu : ∀ i ∈ F.fund, ∀ b v, Continuous (u i b v)) (v : ℂ)
    (hj : j ∈ F.fund) (hl : l ∈ F.way.labels j) :
    Continuous (mix F u v) ∧ F.way.long j (mix F u v) l =
      ∑ i ∈ F.fund, ∑ b, F.way.long j (u i b (v * osc b)) l := by
  have t (i) (hi : i ∈ F.fund) : Continuous (∑ b, u i b (v * osc b)) := by
    rw [Finset.sum_fn]
    exact continuous_finsetSum _ fun _ _ => hu _ hi _ _
  rw [mix_apply, h.long_sum hj hl t]
  constructor
  · rw [Finset.sum_fn]; exact continuous_finsetSum _ t
  · exact Finset.sum_congr rfl fun _ hi => h.long_sum hj hl (fun _ _ => hu _ hi _ _)

/-! ## Recording a take

We do exact assembly in ordinary indices first. A take comprises:
* external wave `u`,
* circuit solution `v.q`, `v.Z`, with offset from the external wave,
* poles `v.p` and pulses `g` for the emissions,
* total mixed wave `v.w` and playback discrepancy `v.E`.

We check all equations in `Law`. The NSA part below will run the
circuit and playback with estimates, yielding such a take.
-/

abbrev Pulses := UnitID → Bool → Wave

def notes (F : Form) (z : ℂ) (g : Pulses) : CF :=
  mix F fun i b => note F z i (g i b)

def drives (F : Form) (z : ℂ) (g : Pulses) : CF :=
  mix F fun i b => drive F z i (g i b)

def source (F : Form) (k : Kit) (z : ℂ) (f : CF) (q : ℂ) (g : Pulses) : CF :=
  f + q • roll F.d z k.band.column + drives F z g

structure Splash (F : Form) (i : UnitID) (Z : Desk → ℝ) (p g : Wave) : Prop where
  frag : Fragment F i Z p g
  smooth (ξ) : Polar.punct (15 * Way.L) ξ → ContDiffAt ℝ ∞ p (F.way.chart i ξ)

structure Take (F : Form) (k : Kit) (z : ℂ) (M : ℂ → Prop)
    (f : CF) (y : Script) (goal : ℂ) (u : CF) (g : Pulses) (v : Voice) : Prop
    extends Booth F k z where
  input : Interlace F.d z f
  external : Interlace F.d z u
  script : ScriptLaw F k z v.q (inlet F y u) v.Z (aim k goal f) M
  splash {i} : i ∈ F.fund → ∀ b, Splash F i (v.Z i b) (v.p i b) (g i b)
  field : v.w = u + v.q • column F k z + notes F z g
  plays : Plays F.d z F.P (source F k z f v.q g) v.w v.E

namespace Take
variable {F : Form} {k : Kit} {z : ℂ} {M : ℂ → Prop} {f u : CF} {y : Script} {goal : ℂ}
variable {g : Pulses} {v : Voice}
variable (h : Take F k z M f y goal u g v)
variable {j : UnitID} {l : Desk} {x : V 4}
include h

lemma read_notes (hj : j ∈ F.fund) (hl : l ∈ F.duty j) (c : Bool) :
    Continuous (notes F z g (probe c)) ∧
      ∑ i ∈ F.fund, ∑ b, phrase k z j i (v.Z i b) l (probe c * osc b) =
        F.way.long j (notes F z g (probe c)) l + F.way.short j (v.p j c) l := by
  unfold notes
  obtain ⟨ct, r⟩ := h.hall.mix_long (u := fun i b => note F z i (g i b))
    (fun _ hi b w => ((h.note_field (h.splash hi b).frag).cd w).continuous)
    (probe c) hj (h.hall.label hj hl)
  refine ⟨ct, ?_⟩
  rw [r, ← mix_diag hj c (fun i b => F.way.short i (v.p i b) l)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ hi => Finset.sum_congr rfl fun b _ =>
    h.read_note (h.splash hi b).frag hi hj hl _

lemma hearing_eq (hj : j ∈ F.fund) (hl : l ∈ F.duty j) (c : Bool) :
    hearing F k z v.q (inlet F y u) v.Z j c l =
      y j c l + F.way.long j (v.w (probe c)) l + F.way.short j (v.p j c) l := by
  obtain ⟨ct, r⟩ := h.read_notes hj hl c
  have label := h.hall.label hj hl
  have a := (h.external.cd (probe c)).continuous
  have b := (h.column_field.cd (probe c * v.q)).continuous
  rw [h.field, Cx.add_apply, Cx.add_apply, Cx.smul_apply,
    h.hall.long_add hj label (a.add b) ct, h.hall.long_add hj label a b,
    h.column_read hj hl, ← add_assoc, add_assoc _ _ (F.way.short _ _ _),
    ← r, ← add_assoc, ← h.inlet_re hj hl]
  rfl

lemma drives_lane (hj : j ∈ F.fund) (hx : x ∈ F.way.exterior F.side) (hl : F.loud j x)
    (c : Bool) :
    drives F z g (probe c) x = F.taper j (x 0)^2 • F.way.emission j (v.Z j c) x :=
  mix_at hj c (fun i b => F.taper i (x 0)^2 • F.way.emission i (v.Z i b) x)
    fun _ hi b => h.hall.drive_lane hi (h.splash hi b).frag.outside hj hx hl

lemma drives_diamond (hj : j ∈ F.fund) (hx : x ∈ F.way.diamond j (15 * Way.L)) (c : Bool) :
    drives F z g (probe c) x = g j c x :=
  mix_at hj c (fun i b => g i b x)
    fun _ hi b => h.hall.drive_diamond hi (h.splash hi b).frag.outside hj hx

lemma drives_quiet (hx : x ∈ F.way.exterior F.side) (hq : ¬ ∃ i, F.loud i x) (w : ℂ) :
    drives F z g w x = 0 := by
  simp only [drives, mix_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ hi => Finset.sum_eq_zero fun b _ =>
    h.hall.drive_quiet hi (h.splash hi b).frag.outside hx hq _

lemma eqn (w : ℂ) :
    Shard.act F.P (v.w w) =
      f w + roll F.d z k.band.column (w * v.q) + drives F z g w + v.E w :=
  h.plays.eqn w

lemma bare (hc : ∀ w, roll F.d z k.band.column w x = 0)
    (he : ∀ w, v.E w x = 0) (w : ℂ) :
    Shard.act F.P (v.w w) x = f w x + drives F z g w x := by
  rw [h.eqn, Pi.add_apply, Pi.add_apply, Pi.add_apply, hc, he, add_zero, add_zero]

lemma delta (c : Bool) :
    v.delta F z k.band f c = drives F z g (probe c) := by
  rw [Voice.delta, h.eqn]
  abel

lemma chamber (hj : j ∈ F.fund) {ξ} (hx : Polar.punct (15 * Way.L) ξ) (c : Bool) :
    let x := F.way.chart j ξ
    Shard.act F.P (v.w (probe c) + v.p j c) x =
      f (probe c) x + F.way.emission j (v.Z j c) x := by
  intro x
  have d : x ∈ F.way.diamond j (15 * Way.L) := ⟨ξ, hx.1, rfl⟩
  have a := h.hall.has hj
  have s := h.hall.side hj
  have m := h.splash hj c
  rw [Shard.act_add _ (wave_cd2 (h.plays.wave.cd _))
      ((m.smooth ξ hx).of_le (by decide)),
    h.bare (h.hall.column_quiet h.work.secure _ a s _ d)
      (h.hall.quiet h.plays _ a s _ d),
    h.drives_diamond hj d, add_assoc, m.frag.local ξ hx]

lemma peek (c : Bool) :
    k.band.peek (v.w (probe c)) = (probe c * goal).re := by
  rw [h.work.peek (h.plays.wave.cd _) (h.input.cd (probe c))
      (Z := fun i => v.Z i c) (fun i hi => h.script.support i c hi)]
  · rw [h.script.obs, aim, mul_sub, Complex.sub_re, sample_re, add_sub_cancel]
  · intro x hx ht hs hc i l hi hon hout
    have col (w) : roll F.d z k.band.column w x = 0 := by
      rw [h.work.secure.column.fund (Ioo_subset_Icc_self ht), hc, smul_zero]
    rw [h.bare col (h.plays.off x hs), h.drives_lane hi hx ⟨l, hon, hout⟩]

lemma law : Law F z k.band f y goal v where
  inactive := h.script.blank
  quiet := h.hall.quiet h.plays
  peek := h.peek
  demands j b hj :=
    (h.script.demands j b hj).congr fun _ hl => h.hearing_eq hj hl b
  support b _ hx := by
    rw [h.delta]
    exact fun ne => of_not_not fun e => ne (h.drives_quiet hx e _)
  lane _ _ _ l hx hj hon hout := by
    rw [h.delta]
    exact h.drives_lane hj hx ⟨l, hon, hout⟩ _
  chamber b _ hj _ hx := h.chamber hj hx b

lemma margin (hu : f = 0 → u = 0) (hf : f = 0) (hy : y = 0) (ht : goal = 1) :
    M v.q := by
  apply h.script.margin
  · rw [hy, hu hf, inlet_zero]
    exact fun _ _ _ => rfl
  · rw [aim, ht, hf, sample_zero, sub_zero]

end Take

/-! ## Install the circuit -/

structure Session (Ω : Scale) (F : Hy Form) (z : Hy ℂ) (k : Hy Kit)
    (B : Hy ℝ) (M : Hy (ℂ → Prop)) : Prop where
  program : Program Ω F B
  studio : Studio Ω F.d z F.P B
  arsenal : Arsenal Ω F
  armed : Armed Ω F k z M
  horizon : Ev (0 < k.N ∧ Horizon F k.N)

namespace Session
variable {Ω : Scale} {F : Hy Form} {z : Hy ℂ} {k : Hy Kit} {B : Hy ℝ}
variable {M : Hy (ℂ → Prop)}
variable (h : Session Ω F z k B M)
variable {f u : Hy CF} {y : Hy Script} {goal : Hy ℂ}
include h

lemma hall : Ev (Hall F k.N) := by
  filter_upwards [h.program.funds, h.program.way, h.arsenal.edible,
    h.arsenal.duty, h.program.length_day, h.horizon] with _ hf hw he hd hl hn
  exact ⟨hf, hw, he, hd, hl _, hn.2⟩

lemma booth : Ev (Booth F k z) := by
  filter_upwards [h.hall, h.armed.works, h.horizon, h.studio.slope, h.studio.fires]
    with _ hall work hn s hv
  exact ⟨hall, work, hn.1, s.ne, hv⟩

lemma guardBand : Ev (k.band.Guard F) :=
  h.armed.works.mono (fun w => w.secure)

lemma column_patch : Ev (Band.Patch F.d k.band.column) :=
  h.guardBand.mono (fun g => g.column)

lemma column_sound :
    Sound Ω F.d z F.P B (roll F.d z k.band.column) (column F k z) 0 :=
  h.studio.patch h.column_patch (h.armed.works.mono (fun w => w.patch))
    h.armed.tame_w (h.armed.works.mono (fun w => w.act))

lemma balanced (hu : Twined Ω F.d z u) (hy : Balanced Ω F y) :
    Balanced Ω F (inlet F y u) := by
  refine hy.add (fun i hi b => h.arsenal.mask i (u (probe b)) hi
    (hu.interlace.mono fun r => r.cd _) ?_)
  intro n x hx
  refine (h.studio.envelope_short hu (probe b) (.const _) ?_ n).bound
  filter_upwards [hx, h.studio.day] with _ hx hd
  exact hx.trans (le_add_of_nonneg_right (zero_le_one.trans hd))

lemma sample_part (hf : Twined Ω F.d z f) (b : Bool) :
    (∫ x, k.ψ x ⬝ᵥ f (probe b) x) ≲[Ω.sub] 1 := by
  refine integral_bound (h.armed.works.mono (fun w => w.sensor)) h.studio.duration
    (fun x => ?_) (fun x hx => ?_)
  · exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_jnorm ..))) (h.armed.tame_ψ.jets x 0).bound
  · refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_jnorm ..)))
      (hf.jets 0 _ _ (.of_forall (norm_probe _).le) ?_)
    filter_upwards [hx, h.armed.works] with _ hx w
    exact Ioo_subset_Icc_self (w.sensor.span _ hx)

lemma aim_bound (hf : Twined Ω F.d z f) (ht : ‖goal‖ ≲[Ω.sub] 1) :
    ‖aim k goal f‖ ≲[Ω.sub] 1 :=
  have s : ‖sample k.ψ f‖ ≲[Ω.sub] 1 :=
    Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Complex.norm_le_abs_re_add_abs_im _)))
      ((h.sample_part hf false).abs.add (h.sample_part hf true).abs)
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le _ _))) (ht.add s)

lemma aim_blank (ht : Ev (k.band.active = false → goal = 0)) :
    Ev (k.band.active = false → aim k goal f = 0) := by
  filter_upwards [ht, h.armed.works] with _ ht w hi
  rw [aim, w.sensor_blank hi, sample_blank, sub_zero, ht hi]

lemma single_cue {i : Hy UnitID} (hi : Ev (i ∈ F.fund)) {p g : Hy Wave} {Z : Hy (Desk → ℝ)}
    (m : Frag Ω F i Z p g) :
    Cue Ω B (F.bell i) g := by
  refine ⟨?_, h.program.bell_limit hi, m.fragment.mono (fun m => m.watch), ?_⟩
  · filter_upwards [hi, h.program.length] with _ hi hl
    exact hl i hi
  · intro x hx n
    exact ⟨m.fragment.mono (fun m =>
      m.watch.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      m.jets n x (h.program.age hi hx.right)⟩

lemma choir {Z : Hy Script} {p g : Hy Pulses}
    (m : ∀ (i : Hy UnitID) (b : Bool), Ev (i ∈ F.fund) →
      Frag Ω F i (Z i b) (p i b) (g i b)) :
    ∃ E : Hy CF, Sound Ω F.d z F.P B (drives F z g) (notes F z g) E := by
  refine ⟨mix F (fun i b => miss F.d z F.P (F.bell i) (g i b)), ?_⟩
  unfold drives notes mix
  refine Sound.sum h.program.count fun i hi => ?_
  simp only [Fintype.sum_bool]
  exact ((h.studio.sound (h.single_cue hi (m i true hi))).smul (.const _)).add
    ((h.studio.sound (h.single_cue hi (m i false hi))).smul (.const _))

omit h in
lemma splashes {Z : Hy Script} {p g : Hy Pulses}
    (m : ∀ (i : Hy UnitID) (b : Bool), Ev (i ∈ F.fund) →
      Frag Ω F i (Z i b) (p i b) (g i b)) :
    Ev (∀ i ∈ F.fund, ∀ b, Splash F i (Z i b) (p i b) (g i b)) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
  have t (b : Bool) : Ev (Splash F i (Z i b) (p i b) (g i b)) :=
    ((m i b hi).fragment.and (m i b hi).pole.smooth).mono (fun t => ⟨t.1, t.2⟩)
  exact ((t false).and (t true)).mono (fun h => Bool.forall_bool.mpr h)

/-- Reply to any test: play external forcing; solve the circuit;
play all emission pulses from the result; mix. -/
lemma record (hf : Twined Ω F.d z f) (hy : Balanced Ω F y) (ht : ‖goal‖ ≲[Ω.sub] 1)
    (hi : Ev (k.band.active = false → goal = 0)) :
    ∃ v : Hy Voice, Reply Ω F z k.band f y goal v ∧
      Ev (f = 0 → y = 0 → goal = 1 → M v.q) := by
  -- External forcing and circuit
  obtain ⟨u, E, ext, blank⟩ := h.studio.external hf
  obtain ⟨q, Z, hq, script, emits⟩ := h.armed.solve (inlet F y u) (aim k goal f)
    (h.balanced ext.wave.twined hy) (h.aim_bound hf ht) (h.aim_blank hi)
  -- Split emissions and play the resulting pulses
  obtain ⟨pole, smooth, split⟩ := h.arsenal.splinter
  let p : Hy Pulses := fun i b => pole i (Z i b)
  let g : Hy Pulses := fun i b => smooth i (Z i b)
  have m (i : Hy UnitID) (b : Bool) (hi : Ev (i ∈ F.fund)) :
      Frag Ω F i (Z i b) (p i b) (g i b) :=
    split i (Z i b) hi (emits i b hi)
  obtain ⟨E', choir⟩ := h.choir m
  -- Mix
  let v : Hy Voice :=
    ⟨q, u + q • column F k z + notes F z g, E + q • (0 : CF) + E', p, Z⟩
  have mix : Sound Ω F.d z F.P B (source F k z f q g) v.w v.E :=
    (ext.add (h.column_sound.smul hq)).add choir
  have take : Ev (Take F k z M f y goal u g v) := by
    filter_upwards [h.booth, hf.interlace, ext.plays, script, splashes m, mix.plays]
      with _ booth f u script splash plays
    exact ⟨booth, f, u.wave, script, splash _, rfl, plays⟩
  exact ⟨v, ⟨take.mono (fun t => t.law), hq, mix.wave.twined, mix.error.vanish h.studio.tail,
    fun i b hi => (m i b hi).pole, emits⟩, (take.and blank).mono (fun t => t.1.margin t.2)⟩

/-- Use the unit test when bordered, reserving its reply for exactly that test. -/
lemma good :
    ∃ defect : Hy ℂ, Good Ω F z k.band defect ∧ Ev (k.band.active → M defect) := by
  let t : Hy ℂ := if k.band.active then 1 else 0
  have ht : ‖t‖ ≲[Ω.sub] 1 := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards with _
    unfold t
    split
    · rw [norm_one]
    · rw [norm_zero]; exact zero_le_one
  have hi : Ev (k.band.active = false → t = 0) := by
    filter_upwards with _ hi
    exact ite_eq_right (Bool.eq_false_iff.mp hi)
  obtain ⟨v, hv, margin⟩ := h.record Twined.zero Balanced.zero ht hi
  refine ⟨v.q, ⟨h.guardBand, h.armed.tame_column, h.armed.tame_sense,
    (h.studio.rolled h.column_patch h.armed.tame_column).twined, ?_,
    hv.law.mono (fun l => l.inactive), ?_⟩, ?_⟩
  · filter_upwards [h.hall, h.guardBand] with _ hall b
    exact hall.column_quiet b
  · intro f y goal hf hy hg hi
    by_cases test : Ev (f = 0 ∧ y = 0 ∧ goal = 1)
    · have e : Ev (t = goal) := by
        filter_upwards [test, hi] with _ test hi
        unfold t
        split
        · exact test.2.2.symm
        · rename_i ha
          exact (hi (Bool.eq_false_iff.mpr ha)).symm
      exact ⟨v, hv.congr_input (.of_forall rfl)
        (test.mono fun t => t.1.symm) (test.mono fun t => t.2.1.symm) e,
        .of_forall (fun _ _ _ => rfl)⟩
    · obtain ⟨v', hv', _⟩ := h.record hf hy hg hi
      refine ⟨v', hv', ?_⟩
      filter_upwards [ev_not.mpr test] with _ nt ef ey et
      exact (nt ⟨ef, ey, et⟩).elim
  · filter_upwards [margin] with _ m a
    exact m rfl rfl (ite_eq_left a)

end Session

/-! ## The theorem -/

lemma theater_program (w : Theater) (d : Hy (Bool → ℝ)) (side : Bool)
    (h : w.Online) :
    ∃ B : Hy ℝ, Program w.scale (w.site.form d side) B := by
  have fair := h.climate.toFair
  have has (i : Hy UnitID) (hi : Ev (i ∈ (w.site.form d side).fund)) : Ev (w.site.has i) :=
    hi.mono fun hi => (Site.mem_fund.mp hi).1
  refine program_exists _ _ w.huge (.of_forall (Site.funds _ _ _)) h.climate.rig.good
    (fair.ticks.map (fun n => Cyl.shift n)) ?_ (fun i hi => fair.H_huge (has i hi)) ?_ ?_
  · exact ((fair.fund side).map (fun s => (s.card : ℝ))).level_bound.mono w.level_le_sub
  · exact fun i hi => (fair.H_slim (has i hi)).1.mono w.scale.slim_le
  · intro i hi
    have t := fair.H_negl (has i hi) one_pos
    simp only [one_mul] at t
    exact t

public theorem buildAPI [Pierce] : API where
  replay w d side z band M j speed := by
    intro F online tame periodic hj volley twist sp growth kits
    obtain ⟨B, p⟩ := theater_program w d side online
    have studio : Studio w.scale F.d z F.P B :=
      ⟨p.day, .of_forall ⟨_, rfl⟩, tame, periodic, twist, ⟨j, speed, hj, volley, sp, growth⟩,
        p.duration, p.upper, p.tail⟩
    obtain ⟨N, hn⟩ := ev_exists.mp (p.day.mono (fun hd => horizon_exists hd))
    obtain ⟨k, eq, armed⟩ := kits N hn.left
    have session : Session w.scale F z k B M := by
      refine ⟨p, studio, Pierce.armed w d side online tame.cd, armed, ?_⟩
      filter_upwards [hn, eq] with _ hn eq
      rw [eq.1]
      exact ⟨lt_of_lt_of_le (by decide) hn.1, hn.2⟩
    obtain ⟨defect, good, margin⟩ := session.good
    refine ⟨defect, good.congr_band eq.right (.of_forall rfl), ?_⟩
    filter_upwards [eq, margin] with _ eq margin
    rwa [← eq.2]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Replay.buildAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay
