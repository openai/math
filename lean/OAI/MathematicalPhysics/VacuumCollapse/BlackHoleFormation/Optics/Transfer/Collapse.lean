module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.Passage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Collapse: abstract transfer via the outgoing chart
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer

set_option autoImplicit false
noncomputable section
@[expose] public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## The common generator

A family of gates (small sets deep in the past, close to the horizon,
within shrinking angular radius and bounded logarithmic radius) tracks
an outgoing past horizon generator in the limit.
-/

namespace Passage
open SmoothBranching.Extensions
open scoped SmoothBranching.RealArith
variable (d : Passage)

abbrev pole := dir d.a

def Belt (n : V 3) := rad n = 1 ∧ |d.pole ⬝ᵥ n| ≤ 1/2

lemma belt_rot {n : V 3} (hn : d.Belt n) (t : ℝ) : d.Belt (rot d.a t n) := by
  simpa only [Belt, rad_rot, pole, dir, smul_dotProduct, axis_dot_rot] using hn

lemma compact_belt : IsCompact {n | d.Belt n} :=
  (isCompact_rad_eq 1).inter_right
    (isClosed_le (continuous_const.dotProduct continuous_id).abs continuous_const)

/-- Gate of points at fixed negative time. -/
structure Gate (L K : ℝ) (n : V 3) (ρ : ℝ) (P : V 4) : Prop where
  time : P 0 = -L
  depth : x P ∈ Ioo 0 d.h
  log : |Real.log (d.h - x P) + d.κ * L| ≤ K
  near : rad (ang P - n) ≤ ρ

def generator (n : V 3) (t : ℝ) : V 4 :=
  polar t (Model.xPlus d.p') (rot d.a (d.rate * t) n)

lemma bound_gate_time (K : ℝ) : ∃ B, ∀ L n ρ P, d.Gate L K n ρ P →
    |d.out P 0| ≤ B := by
  obtain ⟨C, hC⟩ := d.bound_T
  let k := (d.m * d.κ)⁻¹
  refine ⟨C + |k| * K, fun L n ρ P h => ?_⟩
  have e : d.out P 0 =
      (d.T (x P) + k * Real.log (d.h - x P)) - k * (Real.log (d.h - x P) + d.κ * L) := by
    rw [out_time, h.time, neg_div, mul_add, ← sub_sub, add_sub_cancel_right]
    have he : k * d.κ = d.m⁻¹ := by
      rw [show k = d.m⁻¹ * d.κ⁻¹ from mul_inv .., mul_assoc, inv_mul_cancel₀ d.κpos.ne', mul_one]
    rw [← mul_assoc, he, mul_comm, div_eq_mul_inv, sub_eq_add_neg, add_comm]
  rw [e]
  refine (abs_sub _ _).trans (add_le_add (hC _ ⟨h.depth.1.le, h.depth.2.le⟩) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h.log (abs_nonneg _)

variable {u : Ultrafilter ℝ} {K : ℝ} {center : ℝ → V 3} {ρ : ℝ → ℝ}

private lemma radial_limit (hu : ↑u ≤ (atTop : Filter ℝ)) {P : ℝ → V 4}
    (h : ∀ᶠ L in u, d.Gate L K (center L) (ρ L) (P L)) :
    Tendsto (fun L => x (P L)) u (𝓝 d.h) := by
  have ha : Tendsto (fun L => d.κ * L) u atTop :=
    Tendsto.const_mul_atTop d.κpos (tendsto_id.mono_left hu)
  have hb : Tendsto (fun L => K - d.κ * L) u atBot := by
    refine tendsto_atBot.2 fun b => ?_
    exact (ha.eventually (eventually_ge_atTop (K - b))).mono fun _ => sub_le_comm.mp
  apply tendsto_const_nhds.congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (Real.tendsto_exp_atBot.comp hb)
  filter_upwards [h] with L h
  have he := sub_pos.mpr h.depth.2
  rw [Real.dist_eq, abs_of_pos he, Function.comp_apply, ← Real.log_le_iff_le_exp he]
  exact le_sub_iff_add_le.mpr (abs_le.mp h.log).2

private lemma joint (d : Passage) : Continuous
    (fun s : ℝ × ℝ × ℝ × V 3 => polar s.1 s.2.1 (rot d.a s.2.2.1 s.2.2.2)) :=
  continuous_fst.tx ((continuous_const.sub continuous_snd.fst).smul
    (((contDiff_rot ∞).continuous.comp (continuous_const.prodMk
      continuous_snd.snd.fst)).clm_apply continuous_snd.snd.snd))

lemma common_generator (hu : ↑u ≤ (atTop : Filter ℝ)) (K : ℝ)
    (hc : ∀ᶠ L in u, d.Belt (center L)) (hρ : Tendsto ρ u (𝓝 0)) :
    ∃ n, d.Belt n ∧ ∃ B, ∀ P : ℝ → V 4,
      (∀ᶠ L in u, d.Gate L K (center L) (ρ L) (P L)) →
      ∃ t ∈ Icc (-B) B, Tendsto (d.out ∘ P) u (𝓝 (d.generator n t)) := by
  let f r := d.R r - d.rate * d.T r
  let phase L := f d.h + d.rate * (L / d.m)
  obtain ⟨n, hn, hn'⟩ : ∃ n, d.Belt n ∧
      Tendsto (fun L => rot d.a (phase L) (center L)) u (𝓝 n) :=
    d.compact_belt.ultrafilter_le_nhds' (u.map _) (hc.mono fun _ h => d.belt_rot h _)
  obtain ⟨B, hB⟩ := d.bound_gate_time K
  refine ⟨n, hn, B, fun P h => ?_⟩
  let τ L := d.out (P L) 0
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Icc (-B) B, Tendsto τ u (𝓝 t) :=
    isCompact_Icc.ultrafilter_le_nhds' (u.map τ) (h.mono fun _ h => abs_le.mp (hB _ _ _ _ h))
  have hx := d.radial_limit hu h
  have ha : Tendsto (fun L => rot d.a (phase L) (ang (P L))) u (𝓝 n) := by
    refine hn'.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hρ)
    filter_upwards [h] with L h
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (norm_le_rad _).trans ((rad_rot ..).trans_le h.near)
  have hf : Tendsto (fun L => d.rate * τ L + (f (x (P L)) - f d.h)) u (𝓝 (d.rate * t)) := by
    have hf : ContinuousAt f d.h := d.regular_angle
    simpa only [sub_self, add_zero] using!
      (ht'.const_mul d.rate).add ((hf.tendsto.comp hx).sub_const (f d.h))
  refine ⟨t, ht, ?_⟩
  rw [generator, d.h']
  refine (((d.joint).tendsto _).comp
    (ht'.prodMk_nhds ((hx.const_mul d.m).prodMk_nhds (hf.prodMk_nhds ha)))).congr' ?_
  filter_upwards [h] with L h
  have e : d.rate * τ L + (f (x (P L)) - f d.h) + phase L = d.R (x (P L)) := by
    unfold τ phase f
    rw [out_time, h.time, neg_div]
    rarith
  dsimp only [Function.comp_apply]
  rw [← rot_add, e]
  rfl

end Passage

/-!
## All endpoint covectors come from a common point of the past horizon

Suppose a set of endpoint-covector pairs can all be served through a family of
gates going to the deep past, approaching the horizon. Also suppose each
serving point isn't just on the past cone of its endpoint, it's safe
against all endpoints (can't get to them chronologically).

In the outgoing chart, in the limit the serving points are all on one
generator. The covectors (at least the axial information of interest)
are reached from a **common** point on that generator: we can start
at the earliest safe source on a compact segment. This doesn't even
require proving uniqueness of serving point by strict push-up.

Thus the polarity signal from the exact Kerr lens is visible on
our set of endpoint-covector pairs.
-/

namespace Passage
variable (d : Passage)

/-- Serving points in the left chart for a relation `I`. -/
structure Serves (I : V 4 → V 4 → Prop) (P Q k : V 4) : Prop where
  active : d.left.Active {P} Q k
  safe : ∀ Q' k', I Q' k' → ¬ d.left.Chron P Q'

structure Focus (I : V 4 → V 4 → Prop) (K : ℝ) (center : ℝ → V 3) (ρ : ℝ → ℝ) : Prop where
  center_ok : ∀ᶠ L in atTop, d.Belt (center L)
  shrinks : Tendsto ρ atTop (𝓝 0)
  gates : ∀ Q k, I Q k → ∀ᶠ L in atTop, ∃ P,
    d.Gate L K (center L) (ρ L) P ∧ d.Serves I P Q k

section Generator
variable {n : V 3} (hn : d.Belt n)
include hn

open Kerr.Model

lemma x_generator (t : ℝ) : x (d.generator n t) = xPlus d.p' :=
  x_polar _ d.hlt' (d.belt_rot hn _).1

lemma x_generator_pos (t : ℝ) : 0 < x (d.generator n t) :=
  (xPlus_pos d.hp').trans_eq (d.x_generator hn t).symm

lemma ang_generator (t : ℝ) : ang (d.generator n t) = rot d.a (d.rate * t) n :=
  ang_polar _ d.hlt' (d.belt_rot hn _).1

lemma mem_generator (t : ℝ) : d.generator n t ∈ d.right.dom :=
  ⟨mem_univ _, (d.x_generator_pos hn t).le,
    (d.x_generator hn t).le.trans (Gauge.plus_lt_width d.hp').le⟩

private lemma deriv_generator (t : ℝ) :
    HasDerivAt (d.generator n) (hover d.p' (d.generator n t)) t := by
  rw [hover_eq, d.x_generator hn, v, d.ang_generator hn, ← LinearMap.smul_apply,
    ← map_smul, ← omega_eq d.hp', d.omega', map_smul, LinearMap.smul_apply]
  have ha := deriv_rot d.a ((hasDerivAt_id' t).const_mul d.rate) (hasDerivAt_const t n)
  rw [mul_one, map_zero, add_zero] at ha
  exact hasDerivAt_polar (hasDerivAt_id' t) (hasDerivAt_const t _) ha d.hlt' (d.belt_rot hn _).1

lemma causal_generator [Lor.PathCalc] {s t : ℝ} (hst : s ≤ t) :
    d.right.Causal (d.generator n s) (d.generator n t) := by
  refine Lor.Causal.of_deriv hst (fun _ _ => (d.deriv_generator hn _).differentiableAt)
    (fun _ _ => d.mem_generator hn _) fun r _ => ?_
  rw [(d.deriv_generator hn r).deriv]
  have hm := d.mem_generator hn r
  refine (d.good.sliced hm).causal_iff.mpr
    ⟨d.σ.bil_hover _ (d.good.depth_lt hm) ?_, (hover_time ..).symm ▸ zero_le_one⟩
  rw [d.x_generator hn, P_plus d.hp']

end Generator

def Safe (I : V 4 → V 4 → Prop) (P : V 4) : Prop :=
  ∀ Q k, I Q k → ¬ d.right.Chron P (d.out Q)

def Supplied (P Q k : V 4) : Prop :=
  ∃ k', d.right.Active {P} (d.out Q) k' ∧
    mark d.pole (d.out Q) k' = mark d.pole Q k / d.m

variable [Cyl.API] {I : V 4 → V 4 → Prop} {K : ℝ} {center : ℝ → V 3} {ρ : ℝ → ℝ}

lemma safe_limit {ι : Type} {l : Filter ι} [l.NeBot] {P : V 4} {Ps : ι → V 4}
    (ht : Tendsto Ps l (𝓝 P)) (hm : ∀ᶠ i in l, Ps i ∈ d.right.dom)
    (hs : ∀ᶠ i in l, d.Safe I (Ps i)) : d.Safe I P := by
  intro Q k hq hc
  obtain ⟨i, hi, hi'⟩ := (hs.and ((Cyl.Tends.const d.good).chron hc ht tendsto_const_nhds
    (hm.mono fun _ h => ⟨h, hc.right_mem⟩))).exists
  exact hi _ _ hq hi'

lemma closed_safe {n : V 3} (hn : d.Belt n) :
    IsClosed {t | d.Safe I (d.generator n t)} :=
  isClosed_iff_forall_filter.mpr fun t _ _ hs ht =>
    d.safe_limit ((d.deriv_generator hn t).continuousAt.tendsto.mono_left ht)
      (.of_forall fun _ => d.mem_generator hn _) (le_principal_iff.mp hs)

variable {d} (f : d.Focus I K center ρ) (hd : d.Ready)
include f hd

lemma scri_I {Q k : V 4} (hq : I Q k) : x Q = 0 := by
  obtain ⟨_, _, _, h⟩ := (f.gates _ _ hq).exists
  exact (h.active.front hd.good).x_eq

variable [Lor.PathCalc]

lemma serve_generator :
    ∃ n, d.Belt n ∧ ∃ B, ∀ Q k, I Q k → ∃ t ∈ Icc (-B) B,
      d.Safe I (d.generator n t) ∧ d.Supplied (d.generator n t) Q k := by
  let u := Ultrafilter.of (atTop (α := ℝ))
  have hu : ↑u ≤ (atTop : Filter ℝ) := Ultrafilter.of_le _
  obtain ⟨n, hn, B, hB⟩ := d.common_generator hu K (f.center_ok.filter_mono hu)
    (f.shrinks.mono_left hu)
  refine ⟨n, hn, B, fun Q k hq => ?_⟩
  obtain ⟨Ps, hPs⟩ := ((f.gates _ _ hq).filter_mono hu).choice
  obtain ⟨t, ht, ht'⟩ := hB Ps (hPs.mono fun _ => And.left)
  have he : ∀ᶠ L in u, Ext d.p (Ps L) :=
    hPs.mono fun _ h => Ioo_subset_Ico_self h.1.depth
  have hm : ∀ᶠ L in u, d.out (Ps L) ∈ d.right.dom :=
    he.mono fun _ h => d.right_mem (d.out_ext h)
  refine ⟨t, ht, d.safe_limit ht' hm ?_, ?_⟩
  · filter_upwards [he, hPs] with L h h'
    exact fun Q' k' hq' hc => h'.2.safe Q' k' hq' (d.chron_in hd h
      (ext_scri d.hp (scri_I f hd hq')) hc)
  · obtain ⟨ks, hks⟩ := ((he.and hPs).mono
      (fun _ h => d.active_out hd h.1 h.2.2.active)).choice
    obtain ⟨k', ha, hk⟩ := (Cyl.Tends.const d.good).active_ultra
      (.singleton (d.mem_generator hn t) (d.x_generator_pos hn t) ht' hm)
      tendsto_const_nhds (hks.mono fun _ => And.left)
    exact ⟨k', ha, tendsto_nhds_unique_of_eventuallyEq
      (tendsto_mark _ tendsto_const_nhds hk) tendsto_const_nhds (hks.mono fun _ h => h.2 _)⟩

lemma hub :
    ∃ n, d.Belt n ∧ ∃ t, ∀ Q k, I Q k → d.Supplied (d.generator n t) Q k := by
  obtain ⟨n, hn, B, hB⟩ := serve_generator f hd
  refine ⟨n, hn, ?_⟩
  let S := Icc (-B) B ∩ {t | d.Safe I (d.generator n t)}
  by_cases hs : S.Nonempty
  · have hc : IsCompact S := isCompact_Icc.inter_right (d.closed_safe hn)
    obtain ⟨t, ht, ht'⟩ := hc.exists_isLeast hs
    refine ⟨t, fun Q k hq => ?_⟩
    obtain ⟨s, hs, hss, _, ⟨r, hw, hr, rfl⟩, hm⟩ := hB Q k hq
    refine ⟨_, ?_, hm⟩
    rw [← hr]
    refine hw.toEnds.active d.good
      (.singleton (d.mem_generator hn t) (d.x_generator_pos hn t)) ⟨_, rfl, ?_⟩ ?_
    · rw [show r.src = _ from hw.src]
      exact d.causal_generator hn (ht' ⟨hs, hss⟩)
    · rw [hr]
      rintro ⟨_, rfl : _ = _, h⟩
      exact ht.2 Q k hq h
  · refine ⟨0, fun Q k hq => ?_⟩
    obtain ⟨s, hs', hs'', _⟩ := hB Q k hq
    exact (hs ⟨s, hs', hs''⟩).elim

lemma Focus.polarity (hl : d.σ.Lens d.p' d.pole) :
    ∃ z : ℝ → V 3, Continuous z ∧ (∀ s, rad (z s) = 1) ∧
      ∀ s ∈ route, ∀ Q k, I Q k → ang Q = z s → Polarity s (mark d.pole Q k) := by
  obtain ⟨n, hn, t, ht⟩ := hub f hd
  obtain ⟨z, hc, hz, h⟩ := hl (d.generator n t) (d.x_generator hn t)
    (by rw [d.ang_generator hn t]; exact (d.belt_rot hn _).2)
  refine ⟨z, hc, hz, fun s hs Q k hq ha => ?_⟩
  obtain ⟨k', hk, he⟩ := ht Q k hq
  have hp := h s hs (d.out Q) k' ((d.out_ang_scri (scri_I f hd hq)).trans ha) hk
  rw [he] at hp
  exact hp.of_div d.mpos

end Passage

/-!
## Opposite polarities force a gap
-/

section
variable [Cyl.API] {c : Cyl} {k M : ℕ} {S : Set (V 4)} {e : V 3}

private lemma gap_path (h : c.Good k M) (hS : c.Source S) {Q : ℝ → V 4} (hQ : Continuous Q)
    (hf : ∀ s, c.Front S (Q s))
    (hp : ∀ s ∈ route, ∀ p, c.Active S (Q s) p → Polarity s (mark e (Q s) p)) :
    c.Gap S := by
  let A (T : Set ℝ) := {s | ∃ p, c.Active S (Q s) p ∧ mark e (Q s) p ∈ T}
  have closed : ∀ {T}, IsClosed T → IsClosed (A T) := by
    intro T ht
    refine isClosed_iff_ultrafilter.mpr fun s u hu hm => ?_
    obtain ⟨ps, hps⟩ := (show ∀ᶠ t in u, ∃ p, c.Active S (Q t) p ∧
      mark e (Q t) p ∈ T from hm).choice
    have hq := (hQ.tendsto s).mono_left hu
    obtain ⟨p, ha, hp⟩ := (Cyl.Tends.const h).active_ultra (.const hS)
      hq (hps.mono fun _ => And.left)
    exact ⟨p, ha, ht.mem_of_tendsto (tendsto_mark _ hq hp) (hps.mono fun _ => And.right)⟩
  have hit : (route ∩ (A (Iic 0) ∩ A (Ici 0))).Nonempty := by
    refine isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      (closed isClosed_Iic) (closed isClosed_Ici) ?_ ?_ ?_
    · intro s _
      obtain ⟨p, ha⟩ := (hf s).active h hS
      exact (le_total (mark e (Q s) p) 0).imp (fun hl => ⟨_, ha, hl⟩) (fun hl => ⟨_, ha, hl⟩)
    · have hr : 1 ∈ route := ⟨by norm_num, le_rfl⟩
      obtain ⟨p, ha⟩ := (hf 1).active h hS
      exact ⟨_, hr, _, ha, ((hp _ hr _ ha).right rfl).le⟩
    · have hl : -1 ∈ route := ⟨le_rfl, by norm_num⟩
      obtain ⟨p, ha⟩ := (hf (-1)).active h hS
      exact ⟨_, hl, _, ha, ((hp _ hl _ ha).left rfl).le⟩
  obtain ⟨s, hs, ⟨p, ha, hl⟩, q, hb, hr⟩ := hit
  exact ⟨Q s, _, grad_neg_axis e (h.depth_lt (hf s).mem), 0,
    fun _ h => (hp _ hs _ h).ne,
    ⟨p, ha, lt_of_le_of_ne hl (hp _ hs _ ha).ne⟩,
    q, hb, lt_of_le_of_ne hr (hp _ hs _ hb).ne.symm⟩

lemma gap_of_polarity (h : c.Good k M) (hS : c.Source S) (hF : c.Full S) (h0 : 0 ∈ c.times)
    {z : ℝ → V 3} (hz : Continuous z) (hn : ∀ s, rad (z s) = 1)
    (hp : ∀ s ∈ route, ∀ Q p, c.Active S Q p → c.label 0 Q = z s → Polarity s (mark e Q p)) :
    c.Gap S := by
  let T s := c.cut S 0 (z s)
  have hr s := hF 0 h0 _ (hn s)
  have ht s : T s ∈ c.times := (hr s).cut_mem h hS h0 (hn s)
  have hc : Continuous T :=
    (hF.cut_continuousOn h hS h0).comp_continuous hz hn
  refine gap_path (e := e) (Q := fun s => c.face 0 (T s) (z s)) h hS ?_
    (fun s => (hr s).front h hS h0 (hn s)) ?_
  · exact continuous_iff_continuousAt.mpr fun s => (Cyl.Tends.const h).face h0 (ht s)
      (hn s) tendsto_const_nhds (hc.tendsto s) (hz.tendsto s)
  · exact fun s hs p ha => hp s hs _ p ha (h.label_face h0 (ht s) (hn s))
end

/-!
## Transfer through collapsing gates

For varying cylinders converging on compact slabs after late translation,
assume:

* all arrival-front points are at bounded translated times and the
  sources recede into the past;
* sections at translated time `-L` of any successful path to a front
  point have limits (at fixed `L`, along an ultrafilter) inside gates,
  with focusing geometry as `L → ∞`;
* the limit is Kerr with the lens property in the outgoing cylinder.

We deduce gaps if the fronts reach all generator labels.

The local compactness of terminal active slopes applies at any fixed
section (we truncate a winning ray to the final leg). Across endpoints,
chronological stability preserves nonchronology: the limiting section
point cannot reach *any* limiting front point chronologically.
-/

namespace Passage

def Section (c : Cyl) (S : Set (V 4)) (L : ℝ) (P : V 4) : Prop :=
  P 0 = -L ∧ P ∈ c.future S ∧ ∃ Q, c.Front S Q ∧ c.Causal P Q

variable {ι : Type}

structure Collapse (d : Passage) (u : Ultrafilter ι) (c : ι → Cyl)
    (S : ι → Set (V 4)) (B K : ℝ) (center : ℝ → V 3) (ρ : ℝ → ℝ) : Prop where
  wall : d.h < wallX
  lens : d.σ.Lens d.p' d.pole
  tends : Cyl.Tends 6 100 u c d.left
  source : ∀ᶠ i in u, (c i).Source (S i)
  full : ∀ᶠ i in u, (c i).Full (S i)
  bound : ∀ᶠ i in u, ∀ Q, (c i).Front (S i) Q → |Q 0| ≤ B
  past : ∀ t, ∀ᶠ i in u, ∀ P ∈ S i, P 0 ≤ t
  center_ok : ∀ᶠ L in atTop, d.Belt (center L)
  shrinks : Tendsto ρ atTop (𝓝 0)
  gates : ∀ᶠ L in atTop, ∀ (Ps : ι → V 4) P, Tendsto Ps u (𝓝 P) →
    (∀ᶠ i in u, Section (c i) (S i) L (Ps i)) → d.Gate L K (center L) (ρ L) P

namespace Collapse

abbrev Wave (u : Ultrafilter ι) (c : ι → Cyl) (S : ι → Set (V 4))
    (Qs ks : ι → V 4) :=
  ∀ᶠ i in u, (c i).Active (S i) (Qs i) (ks i)

def Incident (u : Ultrafilter ι) (c : ι → Cyl) (S : ι → Set (V 4)) (Q k : V 4) : Prop :=
  ∃ Qs ks, Wave u c S Qs ks ∧ Tendsto Qs u (𝓝 Q) ∧ Tendsto ks u (𝓝 k)

variable [Cyl.API]

section
variable {c : Cyl} {S : Set (V 4)} {Q k : V 4} (h : c.Good 6 100)

include h

lemma safe {P : V 4} (hp : P ∈ c.future S) (hq : c.Front S Q) : ¬ c.Chron P Q := by
  obtain ⟨z, hz, hp⟩ := hp
  exact fun hc => hq.not_chron ⟨z, hz, h.pushUp.right hp hc⟩

lemma split {L : ℝ} (ha : c.Active S Q k) (hpast : ∀ P ∈ S, P 0 ≤ -L)
    (hq : -L < Q 0) : ∃ P, Section c S L P ∧ c.Active {P} Q k := by
  obtain ⟨r, hr, rfl, rfl⟩ := ha
  have hl : -L ∈ Ico r.a r.b := ⟨hpast _ hr.src, hq⟩
  have h₁ := hr.toIsRay.sub le_rfl hl.1 hl.2.le
  have h₂ := hr.toEnds.sub hl
  have hfut : r.pos (-L) ∈ c.future S := ⟨_, hr.src, h₁.causal h⟩
  have hf := hr.front h
  refine ⟨_, ⟨rfl, hfut, _, hf, h₂.toIsRay.causal h⟩,
    _, ⟨h₂, rfl, ?_⟩, rfl, rfl⟩
  rintro ⟨_, rfl : _ = _, hc⟩
  exact safe h hfut hf hc

end

variable {d : Passage} {u : Ultrafilter ι} {c : ι → Cyl} {S : ι → Set (V 4)}
  {B K : ℝ} {center : ℝ → V 3} {ρ : ℝ → ℝ}
  (h : d.Collapse u c S B K center ρ)
include h

lemma front_wave {Qs ks : ι → V 4} (hw : Wave u c S Qs ks) :
    ∀ᶠ i in u, (c i).Front (S i) (Qs i) :=
  (hw.and h.tends.eventually).mono fun _ h => h.1.front h.2

lemma serving :
    ∀ᶠ L in atTop, ∀ Qs ks, Wave u c S Qs ks →
      ∃ Q k, Tendsto Qs u (𝓝 Q) ∧ Tendsto ks u (𝓝 k) ∧ ∃ P,
        d.Gate L K (center L) (ρ L) P ∧ d.Serves (Incident u c S) P Q k := by
  filter_upwards [h.gates, eventually_gt_atTop B] with L gate hL Qs ks hw
  have hf := h.front_wave hw
  have hb := (h.bound.and hf).mono fun _ h => abs_le.mp (h.1 _ h.2)
  obtain ⟨Q, _, _, hq⟩ := h.tends.slab tendsto_const_nhds tendsto_const_nhds (mem_univ _)
    (hf.mono fun _ h => h.mem) hb
  have split' : ∀ᶠ i in u, ∃ P, Section (c i) (S i) L P ∧ (c i).Active {P} (Qs i) (ks i) := by
    filter_upwards [hw, h.tends.eventually, h.past (-L), hb] with i hi g hp hb
      using split g hi hp ((neg_lt_neg hL).trans_le hb.1)
  obtain ⟨Ps, hPs⟩ := split'.choice
  have hm : ∀ᶠ i in u, Ps i ∈ (c i).dom := by
    filter_upwards [hPs] with i hi
    obtain ⟨_, _, ha⟩ := hi.1.2.1
    exact ha.right_mem
  obtain ⟨P, hm', _, hp⟩ := h.tends.slab tendsto_const_nhds tendsto_const_nhds (mem_univ _)
    hm (hPs.mono fun _ h => ⟨h.1.1.ge, h.1.1.le⟩)
  have hg := gate Ps P hp (hPs.mono fun _ => And.left)
  obtain ⟨k, hk, hk'⟩ := h.tends.active_ultra (.singleton hm' hg.depth.1 hp hm) hq
    (hPs.mono fun _ => And.right)
  refine ⟨Q, k, hq, hk', P, hg, hk, ?_⟩
  rintro Q' k' ⟨Qs', ks', hw', hq', _⟩ hc
  have hf' := h.front_wave hw'
  have hc' := h.tends.chron hc hp hq' (hm.and (hf'.mono fun _ h => h.mem))
  obtain ⟨i, ⟨g, hi⟩, hf, hc⟩ := ((h.tends.eventually.and hPs).and (hf'.and hc')).exists
  exact safe g hi.1.2.1 hf hc

lemma focus : d.Focus (Incident u c S) K center ρ where
  center_ok := h.center_ok
  shrinks := h.shrinks
  gates := by
    rintro Q k ⟨Qs, ks, hw, hq, hk⟩
    filter_upwards [h.serving] with L h
    obtain ⟨Q', k', hq', hk', h⟩ := h Qs ks hw
    rwa [tendsto_nhds_unique hq hq', tendsto_nhds_unique hk hk']

lemma gap [Lor.PathCalc] :
    ∀ᶠ i in u, (c i).Gap (S i) := by
  have hd : d.Ready := ⟨h.tends.limit, h.wall⟩
  obtain ⟨z, hz, hn, hpol⟩ := h.focus.polarity hd h.lens
  have persist : ∀ᶠ i in u, ∀ s ∈ route, ∀ Q k, (c i).Active (S i) Q k →
      (c i).label 0 Q = z s → Polarity s (mark d.pole Q k) := by
    by_contra hp
    have hp := Ultrafilter.eventually_not.mpr hp
    push Not at hp
    obtain ⟨ss, hss⟩ := hp.choice
    obtain ⟨Qs, hQs⟩ := (hss.mono fun _ => And.right).choice
    obtain ⟨ks, hks⟩ := hQs.choice
    have hw := hks.mono fun _ => And.left
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ route, Tendsto ss u (𝓝 s) :=
      isCompact_Icc.ultrafilter_le_nhds' (u.map ss) (hss.mono fun _ => And.left)
    obtain ⟨_, hl⟩ := h.serving.exists
    obtain ⟨Q, k, hq, hk, _, _, hr⟩ := hl Qs ks hw
    have hm := (hr.active.front hd.good).mem
    have ht := h.tends.label (mem_univ 0) hm tendsto_const_nhds hq
    rw [d.left_label hd] at ht
    have ha := tendsto_nhds_unique_of_eventuallyEq ht ((hz.tendsto s).comp hs')
      (hks.mono fun _ h => h.2.1)
    have hp := hpol s hs Q k ⟨Qs, ks, hw, hq, hk⟩ ha
    obtain ⟨i, hi, hi'⟩ := (hks.and (hp.eventually hs' (tendsto_mark _ hq hk))).exists
    exact hi.2.2 hi'
  filter_upwards [h.tends.eventually, h.source, h.full, h.tends.times _ (mem_univ 0),
    persist] with i g hS hF h0 hp using gap_of_polarity g hS hF h0 hz hn hp

end Collapse
end Passage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer
