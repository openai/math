module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.PulseCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core.SecondTailSamples
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.UnitThrough
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailLeadTC
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

/-!
# Matching on the scroll side

In flight coordinates, obtain agreement of the fast scroll metric
with the incident oscillation with prescribed column. This uses

* the integrable phase gain, comparing the actual and sampled phase;
* Taylor comparison of the amplitude as a polynomial in mode
  monomials against the prescribed leading profile;
* symbolic composition at the carrier costs.

The variation is handled through first order throughout.

The conclusion is `match_fast`: in the deep regime (`Deep`), modulo
the required symbolic gain, the fast scroll term is the `bridge`.
A separate estimate compares the cusp side directly with the same
bridge.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core

set_option autoImplicit false

open StableAttractors.Extensions
open scoped Dominance

open ER Veil Tail Wedge Set _root_.Filter Topology Gauge
open scoped Accelerate FastAdditive

open Job.Venue (bonus depthSize)
open Band (applyColumn applyColumn_eq jitterVec lead_tc)

variable {c : Source.Config} {j : Job c}
variable {v : j.Venue} {K : Scale} {pin : Bool} {u : ℋ (Harp j)} {s : ℋ (Scroll c)}

local notation "k" => K.val
local notation "W" => (32 * j.w)
local notation "Pair" => (ℝ × ℝ)

/-- Deep in a slightly narrower rig; allows taking germs. -/
structure Deep (v : j.Venue) (i : j.Id) (z : ℋ Pt) : Prop where
  patch : Ev (X.tail z ∈ v.patch i (3*j.w))
  past : Follows (z 0) atBot

namespace Deep
variable {i : j.Id} {z : ℋ Pt} (hz : Deep v i z)
include hz

theorem early (t : ℝ) : Ev (z 0 < t) := hz.past.eventually (eventually_lt_atBot t)

theorem cut : Ev (z 0 ≤ v.cut i) := (hz.early _).mono fun h => h.le

variable (hv : v.Sound)
include hv

theorem patch4 : Ev (X.tail z ∈ v.patch i (4*j.w)) :=
  hz.patch.mono fun h => v.patch_mono _ (by linarith only [hv.pos]) h

theorem full : Ev (X.tail z ∈ v.patch i W) :=
  (hz.patch4 hv).mono fun h => v.patch_mono _ (w432 hv) h

theorem rig (r : ℋ ℤ) : Ev (z ∈ v.rig univ i r (4*j.w)) :=
  (hz.cut.and (hz.patch4 hv)).mono fun h => ⟨h.1, h.2, trivial⟩

theorem around :
    Ev (∀ᶠ z' in 𝓝 z, z' 0 ≤ v.cut i ∧ X.tail z' ∈ v.patch i W) := by
  evt [hz.early (v.cut i), hz.patch] with ht hp
  exact ((continuous_apply 0).continuousAt.eventually (ge_mem_nhds ht)).and
    (X.continuous_tail.continuousAt.eventually (mem_interior_iff_mem_nhds.mp
      (hv.patch_interior le_rfl (by linarith only [hv.pos]) hp)))

end Deep

/-- Unit price on deep flight: depth raised to cusp order. -/
def unit (j : Job c) (z : Pt) := depthSize j (z 0) j.m

/-- Remainder price: depth bonus plus arbitrary power of frequency. -/
def rem (j : Job c) (z : Pt) (k' N : ℝ) := depthSize j (z 0) (bonus c) + k' ^ N

theorem depth_pos (j : Job c) (t b : ℝ) : 0 < depthSize j t b :=
  Real.rpow_pos_of_pos (Real.exp_pos _) _

theorem bonus_pos (c : Source.Config) : 0 < bonus c := mul_pos (by norm_num) c.α_pos

theorem drum (hg : Ground j) : j.D.Sound :=
  hg.deck.nest.sturdy.choose_spec.toSound

theorem depth_eq (j : Job c) (t b : ℝ) : depthSize j t b = Real.exp (j.D.b.κ * b * t) := by
  rw [Job.Venue.depthSize, depth_rpow, sub_zero, mul_comm b]

theorem depth_est (j : Job c) (t : ℋ ℝ) (b : ℝ) :
    K.g.Sym ⊤ (fun s => depthSize j s b) t 1 (depthSize j t b) :=
  sym_depth ..

theorem inv_dom : K.g.Dom k⁻¹ 1 := by
  dominance only

theorem pref_inv (j : Job c) : K.g.Dom (pref j k) k⁻¹ := by
  simpa only [mul_one] using! (a_dom (j := j)).mul_left k⁻¹

theorem margin_dom {f : ℋ ℝ} (hf : Ev (0 ≤ f)) (N : ℝ) :
    K.g.Dom f (f + k ^ N) ∧ K.g.Dom (k ^ N) (f + k ^ N) := by
  constructor <;> dominance only [hf]

private theorem rem_dom {z : ℋ Pt} (N : ℝ) :
    K.g.Dom (depthSize j (z 0) (bonus c)) (rem j z k N) ∧ K.g.Dom (k ^ N) (rem j z k N) :=
  margin_dom (.all (depth_pos ..).le) _

theorem sample_tiny (hg : Ground j) (N : ℝ) :
    K.g.Dom (depthSize j (-k) (bonus c)) (k ^ N) := by
  have hk : Follows k atTop := tendsto_atTop.2 (fun x => K.large x)
  have h : Ev (k ^ (-N) * Real.exp (-(j.D.b.κ * bonus c) * k) ≤ 1) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-N) _
      (mul_pos (drum hg).κ_pos (bonus_pos _))).comp hk).eventually (ge_mem_nhds zero_lt_one)
  simp only [depth_eq, mul_neg, neg_mul] at h ⊢
  dominance only [h]

/-! ### The integrable phase gain

Call the current time t. Compare with any earlier time T,
using the decay of the comoving-time derivative.
For derivatives involving time, the sample (frozen at T)
vanishes, and the endpoint estimate suffices. For spatial
derivatives integrate in time (Cauchy mean value theorem
against the decaying exponential). This keeps the depth gain
without losses even on arbitrarily long intervals.
-/

private theorem pds_freeze (T : ℝ) (w : List (Fin 4)) (f : ScalF) {x : Pt}
    (hf : CAt w.length f (X.cons T (X.tail x))) :
    pds w (fun y => f (X.cons T (X.tail y))) x =
      if 0 ∈ w then 0 else pds w f (X.cons T (X.tail x)) := by
  let σ (i : Fin 4) := if i = 0 then none else some i
  have hd : Differentiable ℝ (fun y : Pt => X.cons T (X.tail y)) :=
    fun _ => (differentiableAt_const _).xcons differentiableAt_id.xtail
  rw [pds_partial_axes σ hd _ w hf]
  swap
  · intro i y
    ext l
    rw [← pd_apply i (hd y)]
    cases i using Fin.cases <;> cases l using Fin.cases <;>
      simp [σ, X.tail, Ne.symm (Fin.succ_ne_zero _), pd_proj_coord]
  by_cases h : 0 ∈ w
  · rw [ite_eq_right (fun he => he _ h (by simp [σ])), ite_eq_left h]
  · have hs : ∀ i ∈ w, σ i = some i :=
      fun i hi => ite_eq_right (by rintro rfl; exact h hi)
    rw [ite_eq_left, List.filterMap_congr hs, List.filterMap_some, ite_eq_right h]
    exact fun i hi => by simp [hs i hi]

private theorem integrate {b : ℝ} {f d : ℋ (ℝ → ℝ)} {T t : ℋ ℝ}
    (hb : 0 < b) (ht : Ev (T ≤ t))
    (h : ∀ s : ℋ ℝ, Ev (s ≤ t) →
      Ev (HasDerivAt f (d s) s) ∧ K.g.Dom (d s) (Real.exp (b*s))) :
    K.g.Dom (f t - f T) (Real.exp (b*t)) := by
  have hall : Ev (∀ s ≤ t, HasDerivAt f (d s) s) :=
    Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs => (h s hs).1
  have mvt : Ev (∃ s ≤ t, (f t - f T) * (Real.exp (b*s)*b) =
      (Real.exp (b*t)-Real.exp (b*T)) * d s) := by
    evt [ht, hall]
    have he s : HasDerivAt (fun s => Real.exp (b*s)) (Real.exp (b*s)*b) s := by
      simpa using ((hasDerivAt_id' s).const_mul b).exp
    obtain ⟨s, hs, e⟩ := cauchy_mvt_uIcc (a := T) (b := t)
      (fun s hs => hall s (hs.2.trans (sup_eq_right.mpr ht).le)) (fun s _ => he s)
    exact ⟨s, hs.2.trans (sup_eq_right.mpr ht).le, e⟩
  obtain ⟨s, hs⟩ := Ev.exists_iff.mp mvt
  obtain ⟨hst, he⟩ := Ev.and_iff.mp hs
  dominance only [hb, he, (h s hst).2, ht.mono fun ht =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hb.le)]

section
variable {b : ℝ} {T : ℋ ℝ} {z : ℋ Pt} {f : ℋ ScalF}

private theorem past_difference (hb : 0 < b) (ht : Ev (T ≤ z 0))
    (hf : ∀ x : ℋ Pt, Ev (x 0 ≤ z 0 ∧ X.tail x = X.tail z) →
      UCAt ⊤ f x ∧ K.g.Sym ⊤ (pd 0 f) x 1 (Real.exp (b*x 0))) :
    K.g.Sym ⊤ (fun y => f y - f (X.cons T (X.tail y))) z 1 (Real.exp (b*z 0)) := by
  have hs (s : ℋ ℝ) (h : Ev (s ≤ z 0)) := hf (X.cons s (X.tail z)) (by simpa)
  obtain ⟨hc, hp⟩ := hf z (.all ⟨le_rfl, rfl⟩)
  have hm : UCAt ⊤ (fun y => f (X.cons T (X.tail y))) z :=
    (hs T ht).1.comp (f := fun y => X.cons T (X.tail y))
      (UCAt.of_ev (.all (contDiffAt_const.xcons contDiffAt_id.xtail)))
  refine Sym.of_one_cost (fun n h => ((hc n h).and (hm n h)).mono fun hh => hh.1.sub hh.2)
    fun w hw _ => ?_
  suffices hx : K.g.Dom
      (pds w f z - (if 0 ∈ w then 0 else pds w f (X.cons T (X.tail z)))) (Real.exp (b*z 0)) by
    refine hx.congr ?_
    evt [hc _ hw, hm _ hw, (hs T ht).1 _ hw] with h h' h''
    rw [pds_sub w h h', pds_freeze T w f h'']
  split
  · rename_i h
    have he := (List.perm_cons_erase h).trans (List.perm_append_singleton ..).symm
    simp only [sub_zero]
    refine (hp.bound_one (w.erase 0) le_top).congr ?_
    evt [hc _ hw] with h
    rw [pds_perm he h, pds_snoc]
  · simpa using integrate (f := fun s => pds w f (X.cons s (X.tail z)))
      (d := fun s => pds w (pd 0 f) (X.cons s (X.tail z))) hb ht (fun s h => by
        refine ⟨?_, by simpa using (hs s h).2.bound_one w le_top⟩
        evt [(hs s h).1 (w.length+1) le_top] with hc
        refine ((hc.pds w (by simp [add_comm])).diff le_rfl).along_time.congr_deriv ?_
        rw [← pds_snoc]
        exact pds_perm (List.perm_append_singleton ..).symm hc)
end

private theorem echo_phase (hg : Ground j) {s : Scroll c} (hs : Scroll.Neat v s)
    (hr : Scroll.Rhythm v pin s) (p q : ℝ) (hq : pin = true ∨ q = 0)
    (r : ℤ) (x : Pt) (hx : x ∈ v.exterior) (ht : j.echo r x 0 ≤ 0) :
    s.phi (p, q) (j.echo r x) = s.phi (p, 0) x := by
  obtain ⟨l, hl⟩ := hs.phase.support
  simp only [Scroll.phi, Book.eval_sum l hl, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := hr.phase t
  by_cases e : t.δ = true
  · rcases hq with hq | rfl
    · simp only [hq, e, Bool.and_self, Scroll.Repeat, ↓reduceIte] at h
      simp [h _ ((v.echo_exterior hg.deck r).mpr hx) ht, Tick.mono, e]
    · simp [Tick.mono, e]
  · have e : t.δ = false := by simpa using e
    simp [Scroll.Repeat, e] at h
    simp [Tick.mono, e, h x hx r]

section
variable (hg : Ground j) (hv : v.Sound) (h : Input v K pin u s)
variable {i : j.Id} (r : ℋ ℤ)

include hg h

private theorem ray_diff {z : ℋ Pt} (hz : Ev (z ∈ v.rig univ i r (4*j.w)))
    {p : ℋ Pair} (hp : Ev (‖p‖ ≤ 1)) (T : ℋ ℝ) (ht : Ev (T ≤ z 0)) :
    K.g.Sym ⊤ (fun y => rayPhi v s i r p y - rayPhi v s i r p (X.cons T (X.tail y)))
      z 1 (depthSize j (z 0) (bonus c)) := by
  simp only [depth_eq]
  refine past_difference (mul_pos (drum hg).κ_pos (bonus_pos _)) ht (fun x hx => ?_)
  have hx' : Ev (x ∈ v.rig univ i r (4*j.w)) := by
    evt [hx, hz]; exact ⟨hx.1.trans hz.1, hx.2.symm ▸ hz.2.1, trivial⟩
  have hm := incoming h.packed hp i r
  refine ⟨(hm.all x hx').uc, ?_⟩
  simpa only [depth_eq] using! hm.time x hx'

include hv

/-- Phase comparison: both the current and sampled phase differ
from their values at a common earlier time by the integrable gain;
there the rhythm identifies them exactly. When pinned, this also
allows changing the variation `q`, by early silence of the phase
variation (note the choice of T). -/
private theorem phase_point {z : ℋ Pt} (hz : Deep v i z)
    (q : ℝ) (hq : pin = true ∨ q = 0) (lq : |q| ≤ 1) (N : ℝ) :
    K.g.Sym ⊤ (fun y => rayPhi v s i r (a k, q) y - readPhase v s k i (X.tail y))
      z 1 (rem j z k N) := by
  let T : ℋ ℝ := min (min (z 0) (-k)) (-(r * j.root.L))
  have ht : Ev (T ≤ z 0) := Ev.all ((min_le_left ..).trans (min_le_left ..))
  have hp : Ev (‖(a k, q)‖ ≤ 1) :=
    Ev.all (by intro; simp [Prod.norm_def, abs_of_pos a_pos, a_small, lq])
  have h1 := ray_diff hg h r (hz.rig hv _) hp T ht
  have hz' : Ev (X.cons (-k) (X.tail z) ∈ v.rig univ i 0 (4*j.w)) := by
    evt [hz.patch4 hv, sample_cut (K := K) (v := v) (i := i)] with hz hc
    exact ⟨by simpa, by simpa, trivial⟩
  have h2 := ray_diff hg h 0 hz' (Ev.all (a_pair (K := K))) T
    (Ev.all ((min_le_left ..).trans (min_le_right ..)))
  have hyd : K.g.Drift ⊤ (fun y => X.cons (-k) (X.tail y)) z 1 1 :=
    ((Drift.const (-k)).prodMk ((id1 K z).clm (X.tailL _))).clm consL
  refine ((h1.mono (rem_dom N).1).sub ((then1 hyd h2).mono
    ((sample_tiny hg N).trans (rem_dom N).2))).congr ?_
  evt [h.packed.neat, h.rhythm, hz.around hv, hz.cut, ht] with hn hr hz hc ht
  filter_upwards [hz] with y hy
  have hx := flight_exterior hv (z := X.cons T (X.tail y)) (ht.trans hc) (by simpa using hy.2)
  have he := echo_phase hg hn hr (a k) q hq r _ hx (by
    rw [j.echo_time, v.fly_time, X.cons_zero]
    exact (add_le_add (min_le_right ..) le_rfl).trans (neg_add_cancel _).le)
  simp only [rayPhi, Function.comp_apply, readPhase, sample, X.tail_cons, j.echo_zero, he]
  rw [sub_sub_sub_cancel_right]

private theorem phase_change {z : ℋ Pt} (hz : Deep v i z) (N : ℝ) :
    K.g.Sym ⊤ (fun x : ℝ × Pt =>
      rayPhi v s i r (a k, if pin then x.1 else 0) x.2 - readPhase v s k i (X.tail x.2))
      (0, z) 1 (rem j z k N) := by
  have hi := id1 K ((0:ℝ), z)
  have h0 := then1 hi.snd (phase_point hg hv h r hz 0 (Or.inr rfl) (by simp) N)
  by_cases hp : pin = true
  · simp only [hp, ↓reduceIte]
    have h1 := then1 hi.snd (phase_point hg hv h r hz 1 (Or.inl hp) (by simp) N)
    have hy : K.g.Sym ⊤ (fun x : ℝ × Pt => x.1) (0, z) 1 1 :=
      hi.fst.sym Dom.zero
    have hs := hy.smul (h1.sub h0)
    simp only [one_mul] at hs
    refine (h0.add hs).congr ?_
    evt [h.packed.neat] with hn
    refine Eventually.of_forall fun x => ?_
    simp only [rayPhi, Function.comp_apply, Scroll.phi, sub_sub_sub_cancel_right]
    rw [Book.eval_variation hn.phase _ x.1, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      add_sub_right_comm]
  · simpa only [ite_eq_right hp] using h0

end

/-! ### Carrier substitution in the harp -/

local notation "throughY" => (Mask.left (Mask.limit 1))

def probe (pin : Bool) (y : ℝ) : ℝ := if pin then 1 else y

/-- When probing, the extra variation factor means that only
the value at variation zero needs to be controlled. We only need
regularity in the other slices. -/
private theorem probe_gain {z : ℋ Pt} {f : ℋ (ℝ × Pt → X 2)} {b : ℋ ℝ}
    (hc : UCAt ⊤ f (0, z))
    (hg : K.g.Sym ⊤ (fun x : ℝ × Pt => f ((if pin then x.1 else 0), x.2))
      (0, z) (fun _ => k) b) :
    K.g.Sym ⊤ (fun x : ℝ × Pt => probe pin x.1 • f x)
      (0, z) (fun _ => k) b throughY := by
  cases pin
  case true =>
    simpa [probe] using hg.mask (m' := throughY) le_top
  simp only [probe, Bool.false_eq_true, ↓reduceIte] at hg ⊢
  refine (sym_from_variation (c := fun _ => k) (fun n hn =>
    (hc n hn).mono fun h => contDiffAt_fst.fun_smul h) ?_ ?_).cost ?_
  · exact Sym.zero.congr (Ev.all (Eventually.of_forall fun _ => zero_smul ..))
  · refine (thenFast ((Drift.const (0 : ℋ ℝ)).prodMk (id1 K z)) hg).congr ?_
    evt [hc 1 le_top] with hc
    have he : ContinuousAt (fun y => ((0 : ℝ), y)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [he.eventually (hc.eventually (by simp))] with y hy
    have hd : DifferentiableAt ℝ (fun t => f (t, y)) 0 :=
      (CAt.diff hy le_rfl).comp (f := fun t => (t, y)) 0
        (differentiableAt_id.prodMk (differentiableAt_const y))
    simpa using deriv_fun_smul differentiableAt_id hd
  · rintro (_|_)
    · exact K.one_dom
    · exact Dom.refl

def harpFn (v : j.Venue) (u : Harp j) (i : j.Id) (x : Pt × ℝ) :=
  harpSum v u i (X.tail x.1) x.2

def angle (v : j.Venue) (s : Scroll c) (i : j.Id) (r : ℤ) (k' : ℝ) (x : ℝ × Pt) :=
  k' * rayPhi v s i r (a k', x.1) x.2

section
variable (hg : Ground j) (hv : v.Sound) (h : Input v K pin u s)
include hv h
variable {i : j.Id}

theorem harp_sym (i : j.Id) (x : ℋ (Pt × ℝ)) :
    K.g.Sym ⊤ (harpFn v u i) x 1 1 := by
  unfold harpFn harpSum
  refine Sym.sum _ fun l _ => Sym.clm ?_ _
  have ha := then1 (id1 K x).snd (Tone.cis_est (i := l) (Dom.const _) _)
  have hb := then1 ((id1 K x).fst.clm (X.tailL _)) (coeff_sym hv h i l _)
  simpa only [one_mul] using! ha.smul hb

variable {z : ℋ Pt}

theorem angle_drift (hz : Deep v i z) (r : ℋ ℤ) :
    K.g.Drift ⊤ (angle v s i r k) (0, z) (fun _ => k) 1 := by
  have hi := id1 K ((0:ℝ), z)
  exact carrier (then1 (((Drift.const (a k)).prodMk hi.fst).prodMk hi.snd)
    (ray_sym h.packed (Ev.all a_pair) (hz.rig hv r))).drift

include hg

private theorem change_harp (hz : Deep v i z) (r : ℋ ℤ) (N : ℝ) :
    K.g.Sym ⊤ (fun x : ℝ × Pt => probe pin x.1 •
      (harpFn v u i (x.2, angle v s i r k x) -
       harpFn v u i (x.2, k * readPhase v s k i (X.tail x.2))))
      (0, z) (fun _ => k) (k * rem j z k N) throughY := by
  have hi := id1 K ((0:ℝ), z)
  have h1 := angle_drift hv h hz r
  have h2 := carrier (then1 (hi.snd.clm (X.tailL _))
    (read_sym h.packed (hz.patch4 hv))).drift
  have hp := hi.snd.cost (c' := fun _ => k) (fun _ => K.one_dom)
  apply probe_gain
  · exact ((then1 (hp.prodMk h1) (harp_sym hv h i _)).sub
      (then1 (hp.prodMk h2) (harp_sym hv h i _))).uc
  have h3 : K.g.Drift ⊤
      (fun x : ℝ × Pt => angle v s i r k ((if pin then x.1 else 0), x.2))
      (0, z) (fun _ => k) 1 := by
    cases pin
    · exact (fitsFast ((Drift.const (0 : ℋ ℝ)).prodMk hi.snd)).postDrift h1
    · exact h1
  refine Sym.comp_sub_one (g := harpFn v u i) ?_ (hp.prodMk h3) (hp.prodMk h2)
    (fun _ _ => (harp_sym hv h i _).drift.lower le_top)
  simp only [Prod.mk_sub_mk, angle, sub_self, ← mul_sub]
  exact Sym.zero.prodMk ((Sym.const Dom.refl).mul (fast (phase_change hg hv h r hz N)))

omit h in
private theorem profile_here (u₀ : Harp j) (s₀ : Scroll c) (k' : ℝ) {x : Pt}
    (hx : X.tail x ∈ v.patch i W) :
    profile v k' u₀ s₀ (X.tail x) = harpFn v u₀ i (x, k'*readPhase v s₀ k' i (X.tail x)) := by
  unfold profile raw
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rfl
  intro i' _ hi'
  have hx' : X.tail x ∉ v.patch i' j.w := by
    intro h
    refine hi' (hv.patch_echo hg.deck 0 (by linarith only [hv.pos]) h ?_).1
    simpa using hx
  simp [harpSum, coeff, hx']

theorem harp_change (hz : Deep v i z) (r : ℋ ℤ) (N : ℝ) :
    K.g.Sym ⊤ (fun x : ℝ × Pt => probe pin x.1 •
      (harpFn v u i (x.2, angle v s i r k x) - profile v k u s (X.tail x.2)))
      (0, z) (fun _ => k) (k * rem j z k N) throughY := by
  refine (change_harp hg hv h hz r N).congr ?_
  evt [hz.around hv] with hz
  filter_upwards [continuousAt_snd.eventually hz] with x hx
  simp only [profile_here hg hv _ _ _ hx.2]

end

/-! ### The prescribed leading column -/

abbrev Column := Fin 2 → Ten ℝ

def ratesCol (j : Job c) (d : Chord c) (τ : ℝ) (n : Source.Node c) : Column :=
  Source.column (input j d τ).1 (input j d τ).2 n

def jacAt (j : Job c) (d : Chord c) (τ : ℝ) (y : X 3) :=
  jac (d.play j).phi (X.cons τ y)

def jacField (j : Job c) (d : Pair → Chord c) (q : Pair × ℝ × X 3) :=
  jacAt j (d q.1) q.2.1 q.2.2

section
variable {d : ℋ (ℝ × ℝ → Chord c)} (hd : Path j K s d)
include hd

variable {b : ℋ ℝ}

theorem ratesCol_sym (hb : Ev (|b| ≤ a k)) (τ : ℋ ℝ) (n : Source.Node c) :
    K.g.Sym ⊤ (fun x : Pair × ℝ => ratesCol j (d x.1) x.2 n) ((b, 0), τ) 1 1 := by
  refine ((hd.sym τ b hb).smooth (g := fun x => Source.column x.1 x.2)
    (S := {z | Temporal (unpack z.1) ∧ z.2.pose.Valid}) ?_ ?_).apply n
  · exact fun _ hx => Source.smooth_column hx.1 hx.2
  · obtain ⟨m, hm, h⟩ := hd.safe τ b hb
    exact ⟨m, fun f => (hm f).of_ordinary, h⟩

theorem jac_sym (hb : Ev (|b| ≤ a k)) (τ : ℋ ℝ) {x : ℋ (X 3)} (hx : Cv x Cyl.focus) :
    K.g.Sym ⊤ (jacField j d) ((b, 0), τ, x) 1 1 := by
  have hi := id1 K ((b, (0:ℝ)), τ, x)
  have h := hd.jacobian (X.cons τ x) (by simpa using hx.dom) b hb
  exact then1 (hi.fst.prodMk (hi.snd.clm consL)) h

end

open Source.Radio (rotate rotate_eq sym_rotate)

def depthSpin (j : Job c) (t : ℝ) : X 2 →L[ℝ] X 2 :=
  depthSize j t j.m • rotate (2 * j.root.v.ω * t)

theorem spin_sym (t : ℋ ℝ) :
    K.g.Sym ⊤ (depthSpin j) t 1 (depthSize j t j.m) := by
  unfold depthSpin
  have hr := sym_rotate ((id1 K t).smul_const (Dom.const (2 * j.root.v.ω)))
  simpa only [mul_one] using! (depth_est j t j.m).smul hr

def pullRoot (j : Job c) (d : Chord c) (τ t : ℝ) : X 2 →L[ℝ] Ten ℝ :=
  (pullSym (jacAt j d τ Cyl.focus)).toContinuousLinearMap.comp
    ((applyColumn (ratesCol j d τ (Source.root c))).comp (depthSpin j t))

private theorem echoCol_basis (hg : Ground j) (d : Chord c) (r : ℤ) (t : ℝ) (i : Fin 2) :
    echoCol j d r t i = pullRoot j d (j.now r t) t (Pi.single i 1) := by
  simp only [pullRoot, ContinuousLinearMap.comp_apply, depthSpin,
    smul_apply, rotate_eq, map_smul, applyColumn_eq]
  rw [Job.Venue.depthSize, hg.deck.nest.rates]
  rw [LinearMap.coe_toContinuousLinearMap', pullSym_apply]; rfl

theorem root_echo (hg : Ground j) (d : Chord c) (r : ℤ) (t : ℝ) (x : X 2) :
    applyColumn (echoCol j d r t) x = pullRoot j d (j.now r t) t x := by
  rw [applyColumn_eq]
  simp only [echoCol_basis hg, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Pi.single_apply]

theorem echoCol_sym (hg : Ground j) {d : ℋ (Pair → Chord c)} (hd : Path j K s d)
    {b : ℋ ℝ} (hb : Ev (|b| ≤ a k)) (r : ℋ ℤ) (t : ℋ ℝ) :
    K.g.Sym ⊤ (fun x : Pair × ℝ => echoCol j (d x.1) r x.2)
      ((b, 0), t) 1 (depthSize j t j.m) := by
  refine Sym.pi fun i => ?_
  simp only [echoCol_basis hg, pullRoot, ContinuousLinearMap.comp_apply]
  have hi := id1 K ((b, (0:ℝ)), t)
  have hn : K.g.Drift ⊤ (fun x : Pair × ℝ => (x.1, j.now r x.2)) ((b, 0), t) 1 1 :=
    hi.fst.prodMk (hi.snd.add (Drift.const (r * j.root.L)))
  have hJ := then1 (hn.fst.prodMk (hn.snd.prodMk (Drift.const Cyl.focus)))
    (jac_sym hd hb _ cv_const)
  have hC := then1 hn (ratesCol_sym hd hb _ (Source.root c))
  have hc' := hC.bilinear ((then1 hi.snd (spin_sym (j := j) _)).clm
    (ContinuousLinearMap.apply ℝ _ (Pi.single i 1))) applyColumn
  simp only [one_mul] at hc'
  simp only [LinearMap.coe_toContinuousLinearMap', pullSym_apply]
  exact (hc'.along_unpack.pull_bounded hJ).along_pack

/-! ### Amplitude comparison

We now match the slow-variable amplitude before phase substitution.

The key computation is `lead_tc`: the incidence term uses harmonics
at the emission tick, times the column. Each Taylor coefficient
becomes the harmonic sum at the shifted tick. Parity mismatch only
occurs for odd column order, where the coefficient vanishes.
-/

private def realTen : Ten ℂ →L[ℝ] Ten ℝ :=
  .piMap fun _ => Complex.reCLM

private def readout (θ : ℝ) (key : ℤ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (Complex.exp (Complex.I * key * θ) • .id ℝ ℂ)

private def mark (j : Job c) (pin : Bool) : Tick := ⟨j.order, !pin⟩

def port (v : j.Venue) (i : j.Id) (r : ℤ) (z : Pt) := j.echo r (v.fly i z)

private def ampErr (v : j.Venue) (pin : Bool) (u : Harp j) (s : Scroll c)
    (d : Pair → Chord c) (i : j.Id) (r : ℤ) (x : Pair × Pt × ℝ) :=
  s.V x.1 x.2.2 (port v i r x.2.1) -
    (mark j pin).mono x.1 • applyColumn (echoCol j (d x.1) r (x.2.1 0)) (harpFn v u i x.2)

section
variable (hv : v.Sound) (h : Input v K pin u s)
variable {d : ℋ (ℝ × ℝ → Chord c)} (hd : Path j K s d)
include hv h

private theorem harp_at (i : j.Id) :
    Ev (∀ z : Pt, z 0 ≤ v.cut i → X.tail z ∈ v.patch i W → ∀ θ,
      harpFn v u i (z, θ) =
        jitterVec (readout θ) (mark j pin) u i (v.fly i z)) := by
  have hc : Ev (∀ l ∈ tones j,
      EqOn (coeff v u i l) (u i l.k ∘ (v.sail i).load) (v.patch i W)) :=
    (eventually_all_finset _).mpr fun l _ => coeff_eq hv h i l
  evt [hc] with hc
  intro z ht hz θ
  have he : Band.keys (mark j pin) = Band.keys ⟨j.order, false⟩ :=
    Finset.ext fun _ => by rw [Band.mem_keys, Band.mem_keys]; rfl
  funext k'
  rw [Band.jitterVec, he]
  symm
  rw [harpFn, harpSum, Finset.sum_apply]
  refine Band.sum_keys _ _ ?_
  intro l hl
  rw [hc l (Tick.mem_tones.mpr hl) hz,
    (hv.dec_fly hz (flight_hi hv ht hz) (limit_lt hv ht hz).ne).self_of_nhds]
  rfl

include hd

private theorem tc_amp (i : j.Id) (r : ℋ ℤ) (t : Tick) :
    Ev (∀ z : Pt, z 0 ≤ v.cut i → X.tail z ∈ v.patch i W → ∀ θ,
      plotCoeff t (fun p => ampErr v pin u s d i r (p, z, θ)) =
        ∑ a ∈ t.tones, realTen (a.cis θ •
          (s.A a (port v i r z) -
           j.lead (mark j pin) u s.toLogbook a i r (v.fly i z)))) := by
  let e := mark j pin
  evt [hd.tc (t.less e), h.packed.neat, harp_at hv h i] with hc hs ha
  intro z ht hz θ
  simp only [ampErr, smul_sub, map_sub, Finset.sum_sub_distrib]
  rw [plotCoeff_sub _ (hs.ok.V_plot _ _), hs.ok.V_tc_sum, ha z ht hz]
  · refine congrArg (_ - ·) (lead_tc _ _ _ _ s.toLogbook _ r _ ?_)
    rw [v.fly_time]
    exact hc _ _
  · exact e.mono_c.contDiffAt.smul
      ((hc r (z 0)).reg.clm (applyColumn.flip (harpFn v u i (z, θ))))

variable {i : j.Id} {z : ℋ Pt}

private theorem tc_amp_sym (hz : Deep v i z) (r : ℋ ℤ) (t : Tick) (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun x => plotCoeff t (fun p => ampErr v pin u s d i r (p, x))) (z, θ) 1
      (depthSize j (z 0) (j.m + bonus c)) := by
  have hi := id1 K (z, θ)
  have hs (a : Tone) := ((then1 hi.snd (Tone.cis_est (i := a) (Dom.const _) _)).smul
    (then1 hi.fst ((h.inc a).error i r z (hz.rig hv _)))).clm realTen
  simp only [one_mul] at hs
  refine (Sym.sum t.tones (fun a _ => hs a)).congr ?_
  evt [tc_amp hv h hd i r t, hz.around hv] with hc hz
  filter_upwards [continuousAt_fst.eventually hz] with x hx
  exact hc _ hx.1 hx.2 x.2

end

theorem rho_nonneg (hg : Ground j) (p : Pt) : 0 ≤ j.ρ p := by
  unfold Job.ρ; split
  · exact (drum hg).ρ_nonneg _
  · exact zero_le_one

namespace Deep
variable {i : j.Id} {z : ℋ Pt} (hz : Deep v i z) (hg : Ground j) (hv : v.Sound)
include hz hv

theorem here : Ev (X.tail z ∈ v.patch i W ∧ z 0 ≤ (j.beam i).hi) :=
  ((hz.full hv).and hz.cut).mono fun h => ⟨h.1, flight_hi hv h.2 h.1⟩

theorem tube : Ev (v.fly i z ∈ (j.beam i).tube j.G W) :=
  (hz.here hv).mono fun h => hv.fly_tube le_rfl h.1 h.2

include hg

theorem ext_port (r : ℋ ℤ) : Ev (port v i r z ∈ v.exterior) :=
  ((hz.full hv).and hz.cut).mono fun h =>
    (v.echo_exterior hg.deck _).mpr (flight_exterior hv h.2 h.1)

theorem prices (r : ℋ ℤ) (b : ℝ) :
    K.g.Dom (j.ρ (port v i r z) ^ b) (depthSize j (z 0) b) ∧
      K.g.Dom (depthSize j (z 0) b) (j.ρ (port v i r z) ^ b) := by
  obtain ⟨ha, hb⟩ := hv.ρ_compare hg.deck (hz.tube hv)
  simp only [v.fly_time] at ha hb
  simp only [port, j.echo_ρ]
  unfold Job.Venue.depthSize
  unfold depth at ha hb ⊢
  constructor <;> dominance only [ha, hb, Ev.all (rho_nonneg hg (v.fly i z))]

theorem port_fits (r : ℋ ℤ) : K.g.Fits ⊤ (port v i r) z 1 (j.cost (port v i r z)) := by
  simp only [port, j.echo_cost]
  exact (hv.fly_fits hg.deck (hz.here hv)).of_ordinary.add (Fits.const _)

end Deep

section
variable (hg : Ground j) (hv : v.Sound) (h : Input v K pin u s)
variable {d : ℋ (ℝ × ℝ → Chord c)} (hd : Path j K s d)
include hg hv h hd
variable {i : j.Id} {z : ℋ Pt}

private theorem amp_size (hz : Deep v i z) (r : ℋ ℤ) (θ b : ℋ ℝ) (hb : Ev (|b| ≤ a k)) :
    K.g.Sym ⊤ (ampErr v pin u s d i r) ((b, 0), z, θ) 1 (unit j z) := by
  have hp : Ev (‖(b, (0:ℝ))‖ ≤ 1) :=
    hb.mono fun hb => by simp [Prod.norm_def, hb.trans a_small]
  have hi := id1 K ((b, (0:ℝ)), z, θ)
  refine Sym.sub ?_ ?_
  · have hf := hi.fst.fits_one.prodMk
      ((hi.snd.fst.fits_one.postFits (hz.port_fits hg hv r)).prodMk hi.snd.snd.fits_one)
    exact (hf.postSym (h.packed.V_est hp (hz.ext_port hg hv r) θ)).mono
      (hz.prices hg hv r _).1
  · have hc := then1 (hi.fst.prodMk (hi.snd.fst.apply 0)) (echoCol_sym hg hd hb r _)
    have he := then1 hi.fst (Tick.mono_est (t := mark j pin) (Dom.const _) hp)
    simpa only [one_mul, mul_one] using!
      he.smul (hc.bilinear (then1 hi.snd (harp_sym hv h i _)) applyColumn)

private theorem amped (hz : Deep v i z) (r : ℋ ℤ) (N : ℝ) :
    K.g.Sym ⊤ (fun y : ℝ × Pt =>
      ampErr v pin u s d i r ((a k, y.1), y.2, angle v s i r k y))
      (0, z) (fun _ => k) (unit j z * rem j z k N) throughY := by
  have hT (θ : ℋ ℝ) :
      K.g.Sym ⊤ (fun x : ℝ × Pt × ℝ => ampErr v pin u s d i r ((a k, x.1), x.2))
        (0, z, θ) 1 (unit j z * rem j z k N) throughY := by
    rw [← elim_one]
    obtain ⟨n, hn⟩ := exists_nat_gt (-4*N)
    refine plot_taylor_bound n (s := unit j z) ?_ ?_ ?_
    · intro b hb
      rw [elim_one]
      exact amp_size hg hv h hd hz r _ b (hb.mono fun hb => by simpa [abs_of_pos a_pos] using hb)
    · have hd : K.g.Dom (a k ^ n) (k ^ N) := by unfold a; dominance only [hn]
      exact ((hd.trans (rem_dom N).2).mul_right _).congr_right (.all (mul_comm ..))
    · intro t _
      have h0 : K.g.Dom (a k ^ t.n) 1 := by unfold a; dominance only
      have hs := (Sym.const h0).smul (tc_amp_sym hv h hd hz r t θ)
      simp only [one_mul] at hs
      exact hs.mono (((rem_dom N).1.mul_left _).congr
        (Ev.all ((Real.rpow_add (Real.exp_pos _) _ _).symm)))
  have hi := (id1 K ((0:ℝ), z)).cost (c' := fun _ => k) (fun _ => K.one_dom)
  exact (hT _).comp_mask (f := fun y : ℝ × Pt => (y.1, y.2, angle v s i r k y))
    ((hi.fst.prodMk (hi.snd.prodMk (angle_drift hv h hz r))).fits_one.mask le_top)
    (Tied.fst.prodMk Tied.untagged)

def slowCol (j : Job c) (k' : ℝ) (d : Pair → Chord c) (r : ℤ) (y : ℝ × Pt) :=
  echoCol j (d (a k', y.1)) r (y.2 0)

/-- The common leading expression on deep flights. -/
def bridge (v : j.Venue) (pin : Bool) (k' : ℝ) (u : Harp j) (s : Scroll c)
    (d : Pair → Chord c) (r : ℤ) (y : ℝ × Pt) :=
  applyColumn (slowCol j k' d r y)
    (probe pin y.1 • pref j k' • profile v k' u s (X.tail y.2))

def fastV (k' : ℝ) (s : Scroll c) (y : ℝ × Pt) :=
  k'⁻¹ • s.V (a k', y.1) (k' * s.phi (a k', y.1) y.2) y.2

omit hv h in
theorem slowCol_sym (z : ℋ Pt) (r : ℋ ℤ) :
    K.g.Sym ⊤ (slowCol j k d r) (0, z) (fun _ => k) (unit j z) := by
  have hi := id1 K ((0:ℝ), z)
  have hb : Ev (|a k| ≤ a k) := Ev.all (abs_of_pos a_pos).le
  exact fast (then1
    (((Drift.const (a k)).prodMk hi.fst).prodMk (hi.snd.apply 0)) (echoCol_sym hg hd hb r _))

omit hg hv h hd in
private theorem mark_eq (k' y : ℝ) :
    k'⁻¹ * (mark j pin).mono (a k', y) = pref j k' * probe pin y := by
  cases pin <;> simp [mark, pref, probe, Tick.mono, mul_assoc]

/-- Oscillatory scroll term agrees with the leading pulled-column
expression up to negligible errors plus the extra depth gain. -/
theorem match_fast (hz : Deep v i z) (r : ℋ ℤ) (N : ℝ) :
    K.g.Sym ⊤ (fun y : ℝ × Pt =>
      fastV k s (y.1, port v i r y.2) - bridge v pin k u s d r y)
      (0, z) (fun _ => k) (unit j z * rem j z k N) throughY := by
  have h₁ := (Sym.const inv_dom).smul (amped hg hv h hd hz r N)
  have h₂ := ((slowCol_sym hg hd z r).mask le_top).bilinear
    ((Sym.const (pref_inv j)).smul (harp_change hg hv h hz r N)) applyColumn
  simp only [one_mul] at h₁
  refine (h₁.add (h₂.mono (Dom.refl.congr_right ?_))).congr
    (Ev.all (Eventually.of_forall fun y => ?_))
  · exact Ev.all (by intro; rw [inv_mul_cancel_left₀ K.pos.ne'])
  · simp only [fastV, bridge, slowCol, ampErr, map_smul, map_sub]
    rw [smul_sub, smul_smul, smul_smul, mark_eq, smul_smul, smul_sub]
    rw [sub_add_sub_cancel, mul_comm (pref j _)]
    rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core
