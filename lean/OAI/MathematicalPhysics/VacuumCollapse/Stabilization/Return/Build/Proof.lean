module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build.Nearby
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2Past
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC.SignWaveRegion
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build.Glue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeFill
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue.StabS2Rope
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Regular-return spectral theory: proof

## Overview of regular-return spectral theory

This is part of IV Ha2.2 (spectral separation) plus related
seam-recurrence and mode arguments. We start here **after** transport
estimates: microlocal coldness is an input (`Frozen`). We use the
SmoothBranching He propagation/renewal theory via Green, rather than defect measures, resolvent contours or taped
monodromies. This lets us stay on a regular core, with strong
continuity rather than adjoint or operator norm continuity.
The lag geometry lets us restart at seams. Only the conclusions and
level ranges needed in the construction are targeted.

See the `API` file for statements.
A return `x` includes a per-unit-time cut; `x.rate` is rate per
period. Under `Base`, the return `x.A` on phase space has one-step
estimates. All levels are subspaces of one ambient space with
gauges `x.X s`; here we split from level 32 up. **Below** 32 we
give low (down to level 1) estimates on the same core, in
particular uniform stable power estimates, not a separate low-regularity
evolution. Spectral space `past` means data admitting backward history
with rate bound. `gap` means no two-sided history nonzero at zero at that
rate (equivalently, the disjointness in the definition; and with
coldness, equivalently no eigenvalue right on the circle, see
`Green.Ancient`). At a gap the past is the finite-dimensional fast
group, and `proj` projects onto that group along the stable data. The
notation `kick` is the endpoint response to forcing over one
period. For normalizations we keep the same arbitrary bounded
readout on the varying spectral space; this is **not** meant to
annihilate the stable complement (for that we have `get`). As
elsewhere, operators extended by choice are only used on good data.

Proof guide (internal lemmas in `Build`):

* Glue: regular history by solving on slabs with matching
  phase (`matching`), for instance constructing all modes.
  A twisted forced problem with empty past is solved at seams
  by the Green solver and past uniqueness. Also repetition of
  periods: a bound at every k-th seam interpolates back by
  forward evolution; modes themselves are unchanged.
* Nearby: finite regularity of dependence on the coefficients,
  with the usual derivative loss, via the test-solution defect
  (`bond_diff`), density, and mixed differences (cube
  calculus). All varying statements in the API are ultralimit
  formulations; `Limit` assumes closeness and keeps the phase
  domains, period and cut fixed.
* Static: interpolate coldness across the level interval by
  the explicit shift of frequency weights (`haul_shift`).
  `static` and `frozen_nearby`: use past compactness
  and strictness/persistence of microlocal decay. In particular
  for bounded ancient histories with small forcing under perturbation
  we can subtract the weak shadow from S2. Its shadow is now zero,
  so S2 gives strong control (`cp`). Thus we have the abstract
  Green hypotheses Clean / CleanLimit, giving everything from
  availability of nearby cuts with a gap to persistence of the
  split and its rank. A gap at 32 is still a gap at higher levels;
  projections agree; and the higher data are dense in the lower,
  so the past spaces agree by finite dimensionality.
* Frame: Project a reference frame to the continuing past space
  and renormalize to prescribed readings, using strong continuity
  of projection on fixed data. For mixed differences: the Green
  impulse response solves the defect equation on full weighted
  sequences. Use the implicit box estimate; level scale spaced 10
  apart so the residual estimate covers the loss in one cube step,
  and inversion costs no levels. This controls projection from the
  impulse, hence frames by a second (finite-dimensional) implicit
  box estimate.
* Finally: low estimates (below), then assemble the class.
* Also: Tools for basic operations and `Square.Proof` (secular drift
  solution for periodic forcing) are independent of the proof.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {x : Return I} {r s : ℝ}

/-! ## Static -/

section
open scoped SmoothBranching.FilterAll

section

variable [DecidableEq I]

section
open SmoothBranching.He

variable {P : ℝ} {z : PS 3} {w : ℝ → WC 3 I}
  (hw : WC.Region univ 2 w)
include hw

omit [DecidableEq I] in
theorem hamilton : Hamilton univ 1 (He.ham w) :=
  hw.hamilton le_rfl false

omit [DecidableEq I] in
theorem live (hz : z.2 ≠ 0) (n : ℕ) :
    ((hop P (He.ham w))^[n] z).2 ≠ 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hamilton hw).ray_ne trivial ih trivial

theorem pay_shift (hz : z.2 ≠ 0) (j k : ℝ) :
    pay P (He.ham w) (He.rate w j) z =
      (freqRad (j-k) (hop P (He.ham w) z) / freqRad (j-k) z) •
      pay P (He.ham w) (He.rate w k) z := by
  have e : He.rate w j =
      fun t => sobShift (j-k) (He.ham w t) (He.rate w k t) := by
    funext t
    unfold He.rate He.ham
    rw [← WC.rate_add, sub_add_cancel]
  have path : HPath univ 1 0 (He.rate w k) := hw.path_rate k false
  rw [e]
  exact (hamilton hw).amp_shift path trivial hz trivial _

theorem haul_shift (hz : z.2 ≠ 0) (j k : ℝ) (n : ℕ) :
    haul P (He.ham w) (He.rate w j) z n =
      (freqRad (j-k) ((hop P (He.ham w))^[n] z) / freqRad (j-k) z) •
      haul P (He.ham w) (He.rate w k) z n := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, div_self (freqRad_pos hz _).ne', one_smul,
      haul_zero, haul_zero]
  | succ n ih =>
    have hn := live (P := P) hw hz n
    rw [haul_succ, haul_succ, ih, pay_shift hw hn j k,
      smul_mul_assoc, mul_smul_comm, smul_smul, Function.iterate_succ_apply',
      div_mul_div_cancel₀ (freqRad_pos hn _).ne']

theorem haul_le (hz : z.2 ≠ 0) (j k : ℝ) (n : ℕ)
    (h : freqRad (j-k) ((hop P (He.ham w))^[n] z) ≤ freqRad (j-k) z) :
    ‖haul P (He.ham w) (He.rate w j) z n‖ ≤
      ‖haul P (He.ham w) (He.rate w k) z n‖ := by
  rw [haul_shift hw hz j k, norm_smul, Real.norm_eq_abs, abs_of_pos
    (div_pos (freqRad_pos (live hw hz _) _) (freqRad_pos hz _))]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (freqRad_pos hz _)).mpr h)

theorem interpolate {E} {a b β} (lo : a ≤ s) (hi : s ≤ b) (P0 : 0 ≤ P)
    (ha : He.Cold P w a E β) (hb : He.Cold P w b E β) : He.Cold P w s E β := by
  refine ⟨ha.compact, fun {z} hz => ?_⟩
  obtain ⟨u, hu, C, c⟩ := ha.decay hz
  obtain ⟨v, hv, D, d⟩ := hb.decay hz
  let K := max 0 (max C D)
  refine ⟨max u v, max_lt hu hv, K, fun n => ?_⟩
  have mono {R q} (hR : R ≤ max C D) (hq : q ≤ max u v) :
      R * Real.exp (q * n * P) ≤ K * Real.exp (max u v * n * P) :=
    mul_le_mul (hR.trans (le_max_right ..)) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)) P0))
      (Real.exp_pos _).le (le_max_left ..)
  rcases le_total (rad ((hop P (He.ham w))^[n] z).2) (rad z.2) with h|h
  · exact (haul_le hw hz.nz s a n (Real.rpow_le_rpow (rad_nonneg _) h (sub_nonneg.mpr lo))).trans
      ((c n).trans (mono (le_max_left ..) (le_max_left ..)))
  · exact (haul_le hw hz.nz s b n (Real.rpow_le_rpow_of_nonpos (rad_pos_iff.mpr hz.nz) h
      (sub_nonpos.mpr hi))).trans ((d n).trans (mono (le_max_right ..) (le_max_right ..)))

end

variable [Machine.ComparisonAPI] [LabelAPI] [PastAPI]

theorem static (h : x.Frozen r) : x.Static r := by
  have cold {s} (lo : 1 ≤ s) (hi : s ≤ r+1) : x.m.Cold x.c x.P s x.β :=
    interpolate (h.est.region.of_le (by decide)) lo hi h.pos.le h.low h.high
  refine ⟨cold, fun lo hi => ?_⟩
  obtain ⟨α, ha, hc, _⟩ := h.est.similar.persistent h.est (.of_forall h.est.period)
    (cold (le_trans (by norm_num) lo) hi)
  exact ⟨_, mul_lt_mul_of_pos_right ha h.pos, PastAPI.clean h.post
    (le_trans (by norm_num) lo) hi hc⟩

variable {y : Hy (Return I)}

omit [LabelAPI] [PastAPI] in
theorem frozen_ev (h : x.Frozen r) (l : x.Limit r y) : Ev (y.Frozen r) := by
  obtain ⟨α, ha, _, c⟩ := l.similar.persistent h.est l.periodic h.low
  obtain ⟨β, hb, _, d⟩ := l.similar.persistent h.est l.periodic h.high
  filter_upwards [l.base h.toBase, c, d, l.shop, l.period, l.rate] with _ b c d sh p e
  exact ⟨b, by rw [sh, p, e]; exact c.mono ha.le, by rw [sh, p, e]; exact d.mono hb.le⟩

/-! ## Two applications of shadowing -/

section
variable [BenchLAS] [RunAPI]
  (h : x.Base r) (l : x.Limit r y)
  (lo : 32 ≤ s) (hi : s ≤ r+1)
  {α : ℝ} (hc : x.m.Cold x.c x.P s α)
include h l lo hi hc

omit [Machine.ComparisonAPI] in
theorem shadow {v : Hy (ℤ → StateV I)} {C : ℝ}
    (bv : ∀ i, i ≤ 0 → Ev (x.X s (v i) (C * Green.weight (α*x.P) i)))
    (dv : ∀ i, i < 0 → v (i+1) - y.A (v i) ≺₀g[x.X s] 1) :
    ∃ w : ℤ → StateV I, (∀ i, i ≤ 0 → x.X s (w i) (C * Green.weight (α*x.P) i)) ∧
      (∀ i, i < 0 → w (i+1) = x.A (w i)) ∧
      (∀ i, i ≤ 0 → v i - w i ≺₀g[x.X (s-1)] 1) ∧
      ((∀ i, i ≤ 0 → w i = 0) → v 0 ≺₀g[x.X s] 1) := by
  have g := strong l.similar h.est h.fit l.fit h.periodic hi
  have up : x.m.Upper x.c x.P r s y.m x.slab :=
    ⟨g.change, g.wallet.reg, fun i _ => l.similar.shifted_medium h.est i⟩
  have m : Ev (He.Match x.P y.m.w y.m.w) := by
    filter_upwards [l.similar.established h.est l.periodic] with _ he
    unfold He.Match
    rw [he.w_periodic.eq]
  obtain ⟨w, b, e, p, q⟩ := PastAPI.shadow (F := fun [UIdx] _ => y.m)
    (W := univ) (Z := Iic 0) h.post (le_trans (by norm_num) lo) hi hc (fun _ _ => up)
    (m.mono fun g _ _ _ => g) bv (fun i _ i1 => ⟨.of_forall trivial, by
      apply (dv i (Int.add_one_le_iff.mp i1)).map
      filter_upwards [l.period, l.shop] with _ e d _ b
      rw [← e, ← d]
      exact b.2⟩)
  exact ⟨w, b, fun i hi => e i hi.le (Int.add_one_le_iff.mpr hi), p, fun z => q .rfl z 0 le_rfl⟩

omit [Machine.ComparisonAPI] in
theorem cp [StateAPI] (near : ∀ ⦃v⦄, (x.X s).mem v → y.A v - x.A v ≺₀g[x.X s] 1) :
    Green.CompactPast (x.X s) (x.X s) y.A (α*x.P) := by
  intro v hv hd
  have X := (Shop.state_valid : (x.X s).Valid)
  have P := (Green.past_valid X (α*x.P)).evValid
  obtain ⟨C, -, bv⟩ := P.bound_one.mp hv
  have dv (i : ℤ) (hi : i < 0) : v (i+1) - y.A (v i) ≺₀g[x.X s] 1 := by
    have w : 0 < Green.weight (α*x.P) (i+1) := Real.exp_pos _
    refine X.evValid.little_one.mpr fun ε e => ?_
    filter_upwards [P.little_one.mp hd _ (div_pos e w)] with _ g
    simpa only [Green.defect_apply, add_sub_cancel_right, div_mul_cancel₀ _ w.ne'] using
      g.2 (i+1) (Int.add_one_le_iff.mpr hi)
  obtain ⟨w, b, e, p, -⟩ := shadow h l lo hi hc
    (fun i hi => bv.mono fun g => g.2 i hi) dv
  obtain ⟨z, -, -, p', q⟩ := shadow h l lo hi hc
    (v := fun [UIdx] i => v i - w i) (C := C+C)
    (fun i hi => by rw [add_mul]; exact bv.mono fun g => X.sub (g.2 i hi) (b i hi))
    (fun i hi => by
      refine (X.evValid.add (dv i hi) (near ⟨_, b i hi.le⟩)).congr (.of_forall ?_)
      intro
      rw [map_sub, e i hi]; abel)
  refine ⟨_, ⟨_, b 0 le_rfl⟩, q (fun i hi => ?_)⟩
  have Y := (Shop.state_valid : (x.X (s-1)).Valid)
  have tiny : z i ≺₀g[x.X (s-1)] 1 :=
    (Y.evValid.sub (p i hi) (p' i hi)).congr (.of_forall (sub_sub_cancel ..))
  exact Shop.state_sep (Y.closed fun ε e => (Y.evValid.little_one.mp tiny ε e).exists.choose_spec)

end

variable [BenchLAS] [RunAPI] [StateAPI]

theorem frozen_nearby (h : x.Frozen r) (l : x.Limit r y) (n : x.Nearby r y) :
    x.FrozenNearby r y where
  frozen := frozen_ev h l
  clean {s} lo hi extra := by
    obtain ⟨α, a, hc, d⟩ := l.similar.persistent h.est l.periodic
      ((static h).cold (le_trans (by norm_num) lo) hi)
    have low : 22 ≤ s := le_trans (by norm_num) lo
    refine ⟨_, mul_lt_mul_of_pos_right a h.pos, PastAPI.clean h.post low hi hc, ?_, ?_,
      fun {_} => n.A lo hi extra, cp h.toBase l lo hi hc (fun {_} => n.A lo hi extra)⟩
    · filter_upwards [n.base, d, l.period, l.shop] with _ b d e c
      rw [← c, ← e] at d
      unfold X
      rw [← c, ← e]
      exact PastAPI.clean b.post low hi d
    · obtain ⟨C, b⟩ := n.cost l (le_trans (by norm_num) lo) hi
      exact ⟨C, b.mono fun g => g.A, Budget.bound_base.mpr (.const _)⟩

end

/-! ## No loss changing the high level

Compare PRS/Outward/Cold. We include the short density argument to
package all cuts and levels here.
-/

section
open SmoothBranching.Green Filter Topology

section General

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {p q : Gauge E} {A : Module.End ℝ E} {r : ℝ}

/-- Finite-dimensional subspaces are closed. -/
private theorem mem_of_tendsto {V : Submodule ℝ E} [FiniteDimensional ℝ V]
    (hp : p.Valid) (hs : p.Separated) (hv : ∀ x ∈ V, p.mem x)
    {x : E} (hx : p.mem x) {f : ℕ → E} (hf : ∀ n, f n ∈ V)
    (ht : p.Tendsto f atTop x) : x ∈ V := by
  let := hp.normed hs
  let i : V →ₗ[ℝ] hp.Space := Submodule.inclusion (show V ≤ hp.dom from fun _ => hv _)
  have hconv : Tendsto (fun n => i ⟨_, hf n⟩) atTop (𝓝 ⟨_, hx⟩) := hp.tendsto_iff.mpr ht
  obtain ⟨⟨y, hy⟩, e⟩ := i.range.closed_of_finiteDimensional.mem_of_tendsto hconv
    (.of_forall fun n => ⟨_, rfl⟩)
  rwa [← show y = x from congrArg Gauge.Valid.Space.val e]

private theorem past_le (h : ∀ x C, q x C → p x C) :
    Past q A r ≤ Past p A r :=
  Submodule.span_mono fun _ ⟨x, ⟨c, h0, hq⟩, e⟩ =>
    ⟨x, ⟨c, h0, fun n hn => h _ _ (hq n hn)⟩, e⟩

private theorem stable_le (h : ∀ x C, q x C → p x C) :
    Stable q A r ≤ Stable p A r :=
  Submodule.span_mono fun _ ⟨c, hc⟩ => ⟨c, fun n => h _ _ (hc n)⟩

theorem compat (h : ∀ x C, q x C → p x C) (hp : p.Valid) (hs : p.Separated)
    (hd : ∀ x, p.mem x → ∃ f : ℕ → E, (∀ n, q.mem (f n)) ∧ p.Tendsto f atTop x)
    {C D} (l : Green.Split p p A r C) (u : Green.Split q q A r D) :
    Past q A r = Past p A r ∧ ∀ v, q.mem v → Green.proj q A r v = Green.proj p A r v := by
  have e v (hv : q.mem v) : Green.proj q A r v = Green.proj p A r v := by
    have eq := l.projects.kill (stable_le h (u.stable hv))
    rwa [map_sub, l.projects.fixes (past_le h (u.projects.mem _)), sub_eq_zero, eq_comm] at eq
  refine ⟨le_antisymm (past_le h) ?_, e⟩
  intro x hx
  have := u.fd
  obtain ⟨f, hf, t⟩ := hd x (past_mem hp hx)
  apply mem_of_tendsto hp hs (fun _ hy => past_mem hp (past_le h hy)) (past_mem hp hx)
    (fun n => u.projects.mem (f n))
  intro ε he
  have g : 0 < C + 1 := add_pos_of_nonneg_of_pos l.nonneg zero_lt_one
  filter_upwards [t _ (div_pos he g)] with i hi
  rw [e _ (hf i)]
  have b := l.proj_bound.2 hi
  rw [map_sub, l.projects.fixes hx] at b
  refine hp.mono b ((mul_le_mul_of_nonneg_right (lt_add_one C).le (div_pos he g).le).trans ?_)
  rw [mul_div_cancel₀ _ g.ne']

end General

end

theorem down (lo : 32 ≤ s) : ∀ v C, x.X s v C → x.X 32 v C :=
  fun _ _ hv => Shop.state_of_le hv lo

theorem high_gap (hg : x.gap) (lo : 32 ≤ s) : Green.Gap (x.X s) x.A x.rate :=
  Disjoint.mono (past_le (down lo)) (stable_le (down lo)) hg

section
variable [Green.Dichotomy]

public theorem split_of_clean [StateAPI] (h : x.Base r) (hg : x.gap)
    (clean : ∀ {s}, 32 ≤ s → s ≤ r+1 → ∃ μ < x.rate, Green.Clean (x.X s) (x.X s) x.A μ)
    (l : ∀ {s}, 1 ≤ s → s ≤ 32 → ∃ C, x.Low s C) :
    x.Split r := by
  have hi_split {s} (lo : 32 ≤ s) (hi : s ≤ r+1) :
      ∃ M, Green.Split (x.X s) (x.X s) x.A x.rate M :=
    have ⟨_, hm, c⟩ := clean lo hi
    c.split hm (high_gap hg lo)
  obtain ⟨M, d⟩ := hi_split le_rfl h.high
  have eqs {s} (lo : 32 ≤ s) (hi : s ≤ r+1) :=
    compat (down lo) Shop.state_valid Shop.state_sep
      (fun _ hv => density h (by norm_num) hv s) d (hi_split lo hi).choose_spec
  obtain ⟨n, u, v⟩ := d.frame
  exact {
    split := ⟨M, d⟩
    split_high := hi_split
    past_high := fun lo hi => (eqs lo hi).1
    proj_high := fun lo hi => (eqs lo hi).2 _
    low := l
    reads_of := reads_of Shop.state_sep d
    reads := ⟨n, u.get, (reads_of Shop.state_sep d v).1⟩
  }

variable [DecidableEq I]

theorem limit_high {y : Hy (Return I)} (h : x.FrozenNearby r y) (hg : x.gap)
    (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1)) :
    Green.SplitLimit (x.X s) (x.X s) x.A x.rate y.A x.rate :=
  have ⟨_, hm, c⟩ := h.clean lo hi extra
  c.splitLimit hm (high_gap hg lo) (by simp only [sub_self]; exact .zero)

end

variable {y : Hy (Return I)}

theorem rate_eq (l : x.Limit r y) : Ev (y.rate = x.rate) :=
  filter_all _ => congrArg₂ _ ¡(l.rate) ¡(l.period)

theorem X_eq (l : x.Limit r y) (s : ℝ) : Ev (y.X s = x.X s) := by
  filter_upwards [l.shop] with _ h
  unfold X
  rw [h]

theorem ev_gap (l : x.Limit r y)
    (q : Green.SplitLimit (x.X 32) (x.X 32) x.A x.rate y.A x.rate) : Ev y.gap := by
  filter_upwards [rate_eq l, X_eq l 32, q.gap] with _ a b c
  unfold gap
  rwa [a, b]

end

/-! ## Frame -/

section

structure World (x : Return I) (r : ℝ) : Prop extends x.Base r where
  dyn : x.Dynamics r
  split : x.Split r
  moving {y : Hy (Return I)} (l : x.Limit r y) : x.SplitNearby r y
  ev {y : Hy (Return I)} (l : x.Limit r y) : Ev (y.Split r)

variable {n : ℕ} {R : StateV I →ₗ[ℝ] V n}

/-! ## Elementary estimates -/

section
variable {E F : Type}
  {p : Gauge E} {q : Gauge F} {M : Hy ℝ}

theorem apply_bound {rln : Hy ℝ → Hy ℝ → Prop} [GRel rln .base]
    {L : Hy (E → F)} (h : ∃ C : ℝ, Ev (p.op q L C))
    {v : Hy E} (b : GBound rln p v M) : GBound rln q (L v) M := by
  obtain ⟨C, h⟩ := h
  have op : L ≲g[p.op q] 1 := ⟨_, h, Budget.bound_base.mpr (.const _)⟩
  simpa only [one_mul] using op.apply_right b

theorem fixed {L : E → F} (b : (p.op q).mem L) : ∃ C : ℝ, Ev (p.op q L C) :=
  b.imp fun _ h => .of_forall h

variable [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]

theorem fixed_box (vq : q.Valid) {L : E →ₗ[ℝ] F} (b : (p.op q).mem L)
    {B : Hy Ultra.Box} {v : HC E} (h : v ≲g[p.box B] M) :
    L v ≲g[q.box B] M :=
  h.box_map vq.evValid L fun _ => apply_bound (fixed b)

end

/-! ## Continuing the spectral space -/

structure Close (x : Return I) (s : ℝ) (y : Hy (Return I)) : Prop where
  bound : ∃ C : ℝ, Ev ((x.X s).op (x.X s) y.proj C)
  near {v} (hv : (x.X s).mem v) : y.proj v - x.proj v ≺₀g[x.X s] 1

variable {y : Hy (Return I)}

theorem close (h : World x r) (l : x.Limit r y)
    (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1)) :
    Close x s y := by
  have g := (h.moving l).split_high lo hi extra
  have e : Ev (∀ v, (x.X s).mem v → Green.proj (x.X s) y.A x.rate v = y.proj v) := by
    filter_upwards [h.ev l, rate_eq l, X_eq l s] with _ f a b
    rw [← a, ← b]; exact fun _ => f.proj_high lo hi
  obtain ⟨C, c⟩ := g.bound
  refine ⟨⟨C, ?_⟩, fun hv => ?_⟩
  · filter_upwards [c, e] with _ c e
    exact ⟨c.nonneg, fun _ _ b => e _ ⟨_, b⟩ ▸ c.proj_bound.2 b⟩
  · exact (g.proj_near hv).congr (e.mono fun e =>
      congrArg₂ _ (e _ hv) (h.split.proj_high lo hi hv))

theorem close32 (h : World x r) (l : x.Limit r y) : Close x 32 y :=
  close h l le_rfl h.high (.inl h.room)

/-- Change of normalization. -/
def changeMap (x : Return I) (R : StateV I →ₗ[ℝ] V n) (z : Return I) :
    V n →L[ℝ] V n :=
  (R.comp (z.proj.comp (x.emb R))).toContinuousLinearMap

section

variable (h : World x r) (g : x.Reads R)
include h g

theorem proj_emb (l : x.Limit r y)
    (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1)) (a : V n) :
    y.proj (x.emb R a) - x.emb R a ≺₀g[x.X s] 1 := by
  have v : (x.X s).mem (x.emb R a) :=
    ⟨_, (emb_bound h.split g lo hi).choose_spec.2 (show ‖a‖ ≤ ‖a‖ from le_rfl)⟩
  have b := (close h l lo hi extra).near v
  rwa [h.split.split.choose_spec.projects.fixes (g.emb_mem a)] at b

theorem change_near (l : x.Limit r y) (a : V n) :
    changeMap x R y a - a ≺₀g[Gauge.ofNorm] 1 :=
  (apply_bound (fixed g.bound) (proj_emb h g l le_rfl h.high (.inl h.room) a)).congr
    (.of_forall (by intro; rw [map_sub, g.read_emb]; rfl))

theorem coercive (l : x.Limit r y) :
    Ev (∀ a, ‖a‖ ≤ 2 * ‖changeMap x R y a‖) := by
  have b : changeMap x R y - ContinuousLinearMap.id ℝ _ ≺₀g[Gauge.ofNorm] 1 :=
    clm_bound (change_near h g l)
  filter_upwards [Gauge.ofNorm_valid.evValid.little_one.mp b _ (one_half_pos : (0 : ℝ) < 1/2)]
    with _ c a
  let T := changeMap x R y
  have d : ‖T a - a‖ ≤ 1/2 * ‖a‖ :=
    (T - ContinuousLinearMap.id ℝ _).le_of_opNorm_le c a
  rw [norm_sub_rev] at d
  change _ ≤ 2 * ‖T a‖
  linarith [norm_sub_norm_le a (T a)]

end

structure Moved (x : Return I) (R : StateV I →ₗ[ℝ] V n) (z : Return I) : Prop where
  reads : z.Reads R
  lower (a) : ‖a‖ ≤ 2 * ‖changeMap x R z a‖
  surj : Function.Surjective (changeMap x R z)
  emb (a) : z.emb R (changeMap x R z a) = z.proj (x.emb R a)

theorem moved (h : World x r) (g : x.Reads R) (l : x.Limit r y) :
    Ev (Moved x R y) := by
  have eq := (LinearEquiv.ofBijective _ g.bijective).finrank_eq
  filter_upwards [h.ev l, coercive h g l, (h.moving l).split.rank, rate_eq l, X_eq l 32] with
    _ f c e a b
  have dim : Module.finrank ℝ y.past = Module.finrank ℝ (V n) := by
    unfold past; rw [b, a, e]; exact eq
  have inj : Function.Injective (changeMap x R y) :=
    (injective_iff_map_eq_zero _).mpr fun v hv =>
      norm_le_zero_iff.mp ((c v).trans (by rw [hv, norm_zero, mul_zero]))
  have surj : Function.Surjective (changeMap x R y) :=
    (LinearMap.injective_iff_surjective (f := (changeMap x R y).toLinearMap)).mp inj
  obtain ⟨_, d⟩ := f.split
  have onto : Function.Surjective (R.domRestrict y.past) := by
    intro a
    obtain ⟨v, rfl⟩ := surj a
    exact ⟨⟨_, d.projects.mem (x.emb R v)⟩, rfl⟩
  have : FiniteDimensional ℝ y.past := d.fd
  have one := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto
  have read : y.Reads R := by
    refine ⟨by rw [b]; exact g.bound, mapsTo_univ .., fun u hu v hv e => ?_, fun a _ => ?_⟩
    · exact congrArg Subtype.val (@one ⟨_, hu⟩ ⟨_, hv⟩ e)
    · obtain ⟨v, hv⟩ := onto a
      exact ⟨v, v.property, hv⟩
  exact ⟨read, c, surj, fun _ => read.emb_read (d.projects.mem _)⟩

section

variable (h : World x r) (g : x.Reads R) (l : x.Limit r y)

include h g l

theorem emb_cost (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1)) :
    ∃ C : ℝ, Ev (Gauge.ofNorm.op (x.X s) (y.emb R) C) := by
  obtain ⟨C, c⟩ := (close h l lo hi extra).bound
  obtain ⟨D, d⟩ := emb_bound h.split g lo hi
  refine ⟨C * D * 2, ?_⟩
  filter_upwards [c, moved h g l] with _ c m
  refine ⟨mul_nonneg (mul_nonneg c.1 d.1) zero_le_two, ?_⟩
  intro v k hv
  obtain ⟨w, rfl⟩ := m.surj v
  rw [m.emb, mul_assoc, mul_assoc]
  exact c.2 (d.2 ((m.lower w).trans (mul_le_mul_of_nonneg_left hv zero_le_two)))

theorem emb_near (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1)) (a : V n) :
    y.emb R a - x.emb R a ≺₀g[x.X s] 1 := by
  have sm := apply_bound (emb_cost h g l lo hi extra) (change_near h g l a)
  refine (Shop.state_valid.evValid.sub (proj_emb h g l lo hi extra a) sm).congr ?_
  filter_upwards [moved h g l] with _ m
  rw [map_sub, m.emb, sub_sub_sub_cancel_left]

omit h g l in
theorem norm_tiny {E : Type} [SeminormedAddCommGroup E] {v : Hy E}
    (hv : v ≺₀g[Gauge.ofNorm] 1) : ‖v‖ ≺ 1 := by
  exact little_one_iff.mp (Budget.little_base.mp (gbound_ofNorm_iff.mp hv))

theorem frame_nearby [LabelAPI] [RunAPI] : x.FrameNearby r R y where
  reads := (moved h g l).mono fun m => m.reads
  emb := emb_near h g l
  bound {s} lo hi extra := by
    obtain ⟨C, c⟩ := emb_cost h g l lo hi extra
    obtain ⟨D, d⟩ := (close32 h l).bound
    obtain ⟨E, e⟩ := g.bound
    refine ⟨max C (E * D), ?_⟩
    filter_upwards [c, d, X_eq l s, X_eq l 32] with _ c d a b
    constructor
    · rw [a]
      exact (Gauge.ofNorm_valid.op Shop.state_valid).mono c (le_max_left ..)
    · rw [b]
      refine (Shop.state_valid.op Gauge.ofNorm_valid).mono
        ⟨mul_nonneg e.1 d.1, fun _ _ v => ?_⟩ (le_max_right ..)
      rw [mul_assoc]
      exact e.2 (d.2 v)
  get hv :=
    norm_tiny ((apply_bound (fixed g.bound) ((close32 h l).near hv)).congr
      (.of_forall (map_sub _ _ _)))
  action := by
    have n := h.dyn.nearby l
    obtain ⟨C, c⟩ := n.cost l (by norm_num) h.high
    refine norm_tiny (clm_bound fun a => ?_)
    have v := Green.past_mem Shop.state_valid (g.emb_mem a)
    have p := n.A le_rfl h.high (.inl h.room) v
    have q := apply_bound (L := ⇑y.A) ⟨C, c.mono fun g => g.A⟩
      (emb_near h g l le_rfl h.high (.inl h.room) a)
    have d : y.A (y.emb R a) - x.A (x.emb R a) ≺₀g[x.X 32] 1 :=
      (Shop.state_valid.evValid.add q p).congr
        (.of_forall (by intro; rw [map_sub, sub_add_sub_cancel]))
    exact (apply_bound (fixed g.bound) d).congr (.of_forall (map_sub _ _ _))

end

/-! ## Full sequence cube norm -/

open SmoothBranching.Green (full weight w_pos)

variable {B : Hy Ultra.Box} {M : Hy ℝ}

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {z : HC (ℤ → E)} {a : ℝ}

theorem full_eval (hp : p.Valid)
    (b : z ≲g[(full p a).box B] M) (j : Hy ℤ) :
    z j ≲g[p.box B] M * weight a j :=
  b.box_map hp.evValid (LinearMap.proj j) fun _ ⟨_, e, d⟩ =>
    ⟨_, e.mono (fun b => Green.full_at b j), d.mul (.refl _)⟩

theorem full_intro (hp : p.Valid)
    (b : ∀ j : Hy ℤ, z j ≲g[p.box B] M * weight a j) :
    z ≲g[(full p a).box B] M := by
  refine (Green.full_valid hp _).evValid.box_iff.mpr fun f hf => ?_
  let v : Hy (ℤ → E) := fun [UIdx] => B.coeff f.axes (f.pull z)
  have h (j : Hy ℤ) : v j ≲g[p] M * weight a j := by
    refine ((b j).face_coeff hf).congr (.of_forall ?_)
    intro _
    change _ = (LinearMap.proj j : (ℤ → E) →ₗ[ℝ] E) (B.coeff f.axes (f.pull z))
    rw [Ultra.Box.coeff, Ultra.Box.coeff, map_smul, map_cdif]
    rfl
  obtain ⟨C, c, pos, hc⟩ := hp.evValid.uniform (fun _ => True) v (fun j => M * weight a j)
    (fun j _ => h j)
  refine ⟨_, ?_, GRel.scale c M⟩
  filter_upwards [pos, hc] with _ c hc
  refine ⟨mul_nonneg c.le (abs_nonneg _), fun j _ => ?_⟩
  specialize hc j trivial
  rw [abs_mul, abs_of_pos (w_pos ..), ← mul_assoc] at hc
  exact hc

end

theorem weaker_box {t} (le : s ≤ t) {v : HC (StateV I)}
    (h : v ≲g[(x.X t).box B] M) :
    v ≲g[(x.X s).box B] M :=
  h.map (.of_forall fun _ h f hf => Shop.state_of_le (h f hf) le)

abbrev seq (x : Return I) (s : ℝ) := full (x.X s) x.rate

theorem seq_ok : (seq x s).Valid := Green.full_valid Shop.state_valid _

theorem seq_down {t} (le : s ≤ t) {w} (hw : (seq x t).mem w) : (seq x s).mem w :=
  hw.imp fun _ b => ⟨b.1, fun i hi => Shop.state_of_le (b.2 i hi) le⟩

variable {z : HC (Return I)} (h : World x r) (l : x.BoxLimit r B z) (d : Ev (B.dim ≤ 10))

section
include h l d

theorem defect_bound {t} (lo : 32 ≤ s) (gap : s+10 ≤ t) (hi : t ≤ r)
    {w : HC (ℤ → StateV I)} (hw : w ≲g[(seq x t).box B] M) :
    Green.defect z.A w ≲g[(seq x s).box B] M := by
  apply full_intro Shop.state_valid
  intro j
  have st : s + (10 : ℕ) ≤ t := by exact_mod_cast gap
  have b := (h.dyn.box_nearby l).A (le_trans (by norm_num) lo)
    (st.trans (hi.trans (lt_add_one _).le)) d
    (weaker_box st (full_eval Shop.state_valid hw (j-1)))
  exact (Shop.state_valid.evValid.box _).sub
    (weaker_box (by linarith) (full_eval Shop.state_valid hw j))
    (b.trans_base (Bound.mul (.refl _) (by
      simp only [sub_eq_add_neg, Green.w_add]
      simpa only [mul_one] using (Bound.refl _).mul (.const (weight x.rate (-1))))))

end

/-! ## Full impulse -/

abbrev response (x : Return I) (s : ℝ) (y : Return I) (v : StateV I) :=
  Green.green (x.X s) y.A x.rate (Green.impulse v)

theorem impulse_bound :
    ((x.X s).op (seq x s)).mem Green.impulse :=
  ⟨1, zero_le_one, fun _ _ v => by rw [one_mul]; exact Green.full_impulse Shop.state_valid v⟩

section
variable (k : x.Limit r y)
include h k

theorem response_solves (lo : 32 ≤ s) (hi : s ≤ r)
    {v : Hy (StateV I)} (hv : v ≲g[x.X s] M) :
    response x s y v ≲g[seq x s] M ∧
      Ev (Green.defect y.A (response x s y v) = Green.impulse v ∧
        y.proj v = v - response x s y v 0) := by
  have le := hi.trans (lt_add_one _).le
  obtain ⟨C, c⟩ := ((h.moving k).split_high lo le (.inl hi)).bound
  have b := apply_bound (fixed impulse_bound) hv
  have p : response x s y v ≲g[seq x s] M :=
    apply_bound ⟨C, c.mono fun g => g.green_bound⟩ b
  refine ⟨p, ?_⟩
  filter_upwards [c, hv.mem, b.mem, p.mem, h.ev k, rate_eq k, X_eq k s] with
    _ g v b p sp e a
  have sol := g.green_solves b
  refine ⟨sol, ?_⟩
  have vi := a.symm ▸ v
  rw [← sp.proj_high lo le vi, e, a]
  exact g.projects.impulse_eq Shop.state_valid p sol v

theorem response_delta (lo : 32 ≤ s) (hi : s ≤ r)
    {u v : Hy (ℤ → StateV I)} {a : Hy (StateV I)}
    (hu : Ev ((seq x s).mem u)) (hv : Ev ((seq x s).mem v))
    (eq : Ev (Green.defect y.A v = Green.impulse a))
    (b : Green.defect y.A u - Green.impulse a ≲g[seq x s] M) :
    u - v ≲g[seq x s] M := by
  obtain ⟨C, c⟩ := ((h.moving k).split_high lo (hi.trans (lt_add_one _).le) (.inl hi)).bound
  refine (apply_bound (L := ⇑(Green.green (x.X s) y.A x.rate))
    ⟨C, c.mono fun g => g.green_bound⟩ b).congr ?_
  filter_upwards [hu, hv, c, eq] with _ hu hv g e
  rw [← e, ← map_sub]
  exact Green.green_defect Shop.state_valid g.gap (seq_ok.sub_mem hu hv)

end

section
variable (lo : 32 ≤ s) (hi : s+100 ≤ r)
    {v : HC (StateV I)} (hv : v ≲g[(x.X (s+100)).box B] M)
include h l d lo hi hv

theorem response_box : response x (s+100) z v ≲g[(seq x s).box B] M := by
  have low : 32 ≤ s+100 := by linarith
  have vertex' S hs := response_solves h (l.limit S hs) low hi (hv.vertex hs)
  let t (i : ℕ) := s + 100 - 10*i
  have top (i) : t i ≤ s+100 := sub_le_self _ (by positivity)
  have step (i) : t (i+1) + 10 ≤ t i := by dsimp [t]; push_cast; linarith
  have lower (i : ℕ) (hi : i < 10) : 32 ≤ t (i+1) := by
    have a : ((i+1 : ℕ):ℝ) ≤ 10 := by exact_mod_cast hi
    dsimp [t]
    linarith
  suffices response x (s+100) z v ≲g[(seq x (t 10)).box B] M by
    rwa [show t 10 = s by norm_num [t]] at this
  refine implicit_box d (fun i => seq x (t i)) (fun i => seq x (t (i+1)))
    (fun _ => seq_ok) (fun _ => seq_ok) (fun w => Green.defect z.A w - Green.impulse v)
    (ev_at.mpr fun S hs => (vertex' S hs).2.mono fun e => sub_eq_zero.mpr e.1) ?_ ?_ ?_
  · rw [show t 0 = s+100 by simp [t]]
    exact (vertex' ∅ (.of_forall (fun ht => (Finset.notMem_empty _ ht).elim))).1
  · intro i j w bw
    exact (seq_ok.evValid.box _).sub
      (defect_bound h l d (lower i j) (step i) ((top i).trans hi) bw)
      (fixed_box seq_ok impulse_bound (weaker_box (top _) hv))
  · intro i j S hs w a bw b
    have sol := vertex' S hs
    have le : t (i+1) ≤ t i := (le_add_of_nonneg_right (by norm_num)).trans (step i)
    exact response_delta h (l.limit S hs) (lower i j) ((top _).trans hi)
      (bw.mono (seq_down le)) (sol.1.mem.mono (seq_down (top _))) (sol.2.mono And.left) b

theorem proj_box : z.proj v ≲g[(x.X s).box B] M := by
  have low : 32 ≤ s+100 := by linarith
  have u := full_eval Shop.state_valid (response_box h l d lo hi hv) 0
  simp only [Green.w_zero, mul_one] at u
  refine ((Shop.state_valid.evValid.box _).sub
    (weaker_box (by linarith : s ≤ s+100) hv) u).box_congr ?_
  exact ev_at.mpr fun S hs =>
    (response_solves h (l.limit S hs) low hi (hv.vertex hs)).2.mono fun e => e.2.symm

end

/-! ## Inverting the change of normalization on cubes -/

abbrev back (x : Return I) (R : StateV I →ₗ[ℝ] V n) (y : Return I) :=
  Function.invFun (changeMap x R y)

theorem Moved.right {z} (m : Moved x R z) :
    Function.RightInverse (back x R z) (changeMap x R z) :=
  Function.rightInverse_invFun m.surj

theorem from_change (m : Ev (Moved x R y)) {a : Hy (V n)}
    (ha : changeMap x R y a ≲g[Gauge.ofNorm] M) : a ≲g[Gauge.ofNorm] M := by
  obtain ⟨C, c, b⟩ := ha
  refine ⟨2*C, ?_, ?_⟩
  · filter_upwards [m, c] with _ m c
    exact (m.lower a).trans (mul_le_mul_of_nonneg_left c zero_le_two)
  · simpa only [one_mul] using (Budget.bound_base.mpr (Bound.const 2)).mul b

section

variable (g : x.Reads R)
include h l d g

theorem change_box {a : HC (V n)} (ha : a ≲g[Gauge.ofNorm.box B] M) :
    changeMap x R z a ≲g[Gauge.ofNorm.box B] M := by
  have hi : 32+100 ≤ r := le_trans (by norm_num) h.level
  exact fixed_box Gauge.ofNorm_valid g.bound (proj_box h l d le_rfl hi
    (fixed_box Shop.state_valid
      (emb_bound h.split g (by norm_num) (hi.trans (lt_add_one _).le)) ha))

theorem back_box {a : HC (V n)} (ha : a ≲g[Gauge.ofNorm.box B] M) :
    back x R z a ≲g[Gauge.ofNorm.box B] M := by
  have m S hs := moved h g (l.limit S hs)
  refine implicit_box d (fun _ => Gauge.ofNorm) (fun _ => Gauge.ofNorm)
    (fun _ => Gauge.ofNorm_valid) (fun _ => Gauge.ofNorm_valid)
    (fun b => changeMap x R z b - a)
    (ev_at.mpr fun S hs => (m S hs).mono fun m => sub_eq_zero.mpr (m.right _)) ?_ ?_ ?_
  · have e : Ev (∅ ⊆ B.axes) := .of_forall fun ht => (Finset.notMem_empty _ ht).elim
    exact from_change (m _ e) ((ha.vertex e).congr ((m _ e).mono fun m => (m.right _).symm))
  · exact fun _ _ {_} b => (Gauge.ofNorm_valid.evValid.box _).sub (change_box h l d g b) ha
  · intro _ _ S hs b _ _ hb
    refine from_change (m S hs) (hb.congr ?_)
    filter_upwards [m S hs] with _ m
    rw [map_sub]
    exact congrArg (changeMap x R (vertex S z) b - ·) (m.right (vertex S a)).symm

theorem emb_box {a : HC (V n)} (ha : a ≲g[Gauge.ofNorm.box B] M) :
    z.emb R a ≲g[(x.X (r-100)).box B] M := by
  have hi := (sub_add_cancel r 100).le
  have lo : 32 ≤ r-100 := by linarith [h.level]
  have le := lo.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 100))
  have f := emb_bound h.split g le (hi.trans (lt_add_one _).le)
  have p := proj_box h l d lo hi (fixed_box Shop.state_valid f (back_box h l d g ha))
  refine p.box_congr (ev_at.mpr fun S hs => ?_)
  filter_upwards [moved h g (l.limit S hs)] with _ m
  have e := m.emb (back x R (vertex S z) (vertex S a))
  rw [m.right] at e
  exact e.symm

theorem frame_box : x.FrameBoxNearby r R B z where
  proj lo hi := fun hv => proj_box h l d lo hi hv
  emb := emb_box h l d g
  get v := by
    refine fixed_box Gauge.ofNorm_valid g.bound
      (proj_box h l d le_rfl (le_trans (by norm_num) h.level) ?_)
    rwa [show (32 : ℝ) + 100 = 132 by norm_num]
  action := by
    have hi : 32 + ((10 : ℕ):ℝ) ≤ r - 100 := by push_cast; linarith [h.level]
    refine clm_box fun a => ?_
    have const : a ≲g[Gauge.ofNorm.box B] 1 :=
      ⟨‖a‖, .of_forall (Gauge.ofNorm_valid.box_const le_rfl _),
        Budget.bound_base.mpr (.const _)⟩
    exact fixed_box Gauge.ofNorm_valid g.bound ((h.dyn.box_nearby l).A
      (by norm_num) (hi.trans (by linarith)) d (weaker_box hi (emb_box h l d g const)))

end

end

/-!
## Low estimates

For regular data we can estimate the spectral projection and stable
powers even with only a low-order measurement on the input. This
includes uniformity in nearby problems. The
mechanism is a discrete impulse argument using decomposition into
a decaying paradifferential proxy plus smoothing error. Need uniform
decay (at two levels simultaneously) and smoothing; we use the
existing quantitative estimates (even though the proxies
themselves can be kept stationary in time).
-/

section

open Stabilization.Branching.Ha.Rescue Filter Stabilization.Branching.Ha.Machine SmoothBranching.Ha.Machine

/-! ## The discrete argument (pointwise) -/

section
variable {H : Module.End ℝ (StateV I)}
  {M b t L : ℝ}

theorem power {c : Shop} {v d} (p : Decay c s b L univ (fun _ => H))
    (hb : b < t) (hl : 0 < L) (hv : fitted c v) (a : Phase.gauge s v d) (n : ℕ) :
    Phase.gauge s ((H^n) v) (L * Green.weight t n * d) := by
  have e := p.estimate (x := fun k => (H^k) v) (i := 0) (n := n)
    (fun _ _ => trivial) (by rwa [pow_zero]) (by rw [pow_zero]; exact a)
    (fun _ _ => by rw [pow_succ']; rfl)
  exact Phase.gauge_valid.mono e (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Green.w_future hb.le (by omega)) hl.le) (Phase.gauge_valid.nonneg a))

theorem fits {v} (hv : (x.X 32).mem v) : fitted x.c v :=
  Shop.state_mem_of_le hv (by norm_num)

theorem stable_power (p : Decay x.c 32 b L univ (fun _ => H)) (hb : b < t) (hl : 0 < L)
    {v} (hv : (x.X 32).mem v) : v ∈ Green.Stable (x.X 32) H t := by
  obtain ⟨d, a⟩ := hv
  have m := fits (x := x) ⟨_, a⟩
  refine (Green.mem_stable Shop.state_valid).mpr ⟨L * d, fun n => ?_⟩
  rw [mul_right_comm]
  refine to_state ?_ (power p hb hl m a.2 n)
  induction n with
  | zero => rwa [pow_zero]
  | succ n ih =>
    rw [pow_succ']
    exact p.preserve (mem_univ 0) ih

theorem low_pointwise {K b' L'} [LabelAPI] [RunAPI]
    (h : x.Base r) (hi : s ≤ 32) (g : Green.Split (x.X 32) (x.X 32) x.A x.rate M)
    (p : Decay x.c s b L univ (fun _ => H)) (hb : b < x.rate) (hl : 0 < L)
    (p' : Decay x.c 32 b' L' univ (fun _ => H)) (hb' : b' < x.rate) (hl' : 0 < L')
    (hk : 0 < K)
    (gain : ∀ v d, fitted x.c v → Phase.gauge s v d → Phase.gauge 32 (x.A v - H v) (K*d)) :
    x.Low s (L + M * (K * L * Green.weight x.rate (-1))) := by
  have smooth v d (hv : (x.X 32).mem v) (a : Phase.gauge s v d) :
      x.X 32 (x.A v - H v) (K*d) :=
    to_state (Shop.state_valid.sub_mem (fits (h.A_mem (by norm_num) h.high hv))
      (p.preserve (mem_univ 0) (fits hv))) (gain _ _ (fits hv) a)
  have both := impulse_quantitative Shop.state_valid Phase.gauge_valid
    (fun _ _ a => Phase.gauge_of_le a.2 hi) g (fun _ => stable_power p' hb' hl')
    hl.le hk.le (fun _ _ hv => power p hb hl (fits hv)) smooth
  exact ⟨fun _ _ hv a => Shop.state_valid.mono (both hv a).1
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hl.le) (Phase.gauge_valid.nonneg a)),
    fun n _ _ hv a => (both hv a).2 n⟩

end

/-! ## The decaying proxy and the gain -/

variable {y : Hy (Return I)} [LabelAPI] [BenchLAS] [RunAPI] [StateAPI]

theorem decay [DecidableEq I] [TransferAPI] [He.RenewalAPI]
    (h : x.Base r) (l : x.Limit r y)
    (lo : 1 ≤ s) (cold : x.m.Cold x.c x.P s x.β)
    {st} (a : x.c.Accepts st) :
    ∀ᶠ D in large x.P st, D.period = x.P ∧ D.Good x.c ∧
      Cools x.c s x.rate univ (fun _ => D.step (proxy st y.m) x.c) := by
  let F : Hy (Series I) := fun [UIdx] _ => proxy st y.m
  have hf : Ev (Free F x.c x.P s univ) :=
    (l.similar.ready h.est l.fit).mono fun g _ _ =>
      ⟨proxy_para.2, ((proxy_ready a g).mono (subset_univ _)).can (.inr proxy_para)⟩
  have m := (strong l.similar h.est h.fit l.fit h.periodic le_rfl).medium
  have masked := activate_para (F := F) (Z := univ)
    lo h.est.one h.post.regular cold h.fit.shop.erase a.out
    (hf.mono fun hf i hi => ⟨proxy_para.2, (hf i hi).2.erase⟩)
    (l.periodic.mono fun hp _ _ _ => match_self (l := y.m) hp)
    (a := flag st) (.of_forall fun _ => rfl)
    (fun _ _ => ⟨m, .para_const _ _ rfl, .inl rfl⟩)
  filter_upwards [parameters x.P st, masked] with D he hm
  obtain ⟨χ, g, b⟩ := hm
  have hd : D.Good x.c :=
    ⟨he.1.symm ▸ h.pos, he.2.symm ▸ a.out, he.2.symm ▸ a.inner 0⟩
  exact ⟨he.1, hd, drop_mask (he.1.symm ▸ h.periodic) hd g (he.1.symm ▸ hf) b⟩

variable [DelayAPI] [RegAPI] [BoxAPI] [WaveRegAPI]

theorem gain (h : x.Base r) (l : x.Limit r y) (lo : 1 ≤ s) (hi : s ≤ 32)
    {st} (a : x.c.Accepts st) {D : Drum} (he : D.period = x.P) (hd : D.Good x.c) :
    ∃ K > (0 : ℝ), Ev (∀ v d, fitted x.c v → Phase.gauge s v d →
      Phase.gauge 32 (y.A v - D.step (proxy st y.m) x.c v) (K*d)) := by
  have w := (strong l.similar h.est h.fit l.fit h.periodic le_rfl).wallet
  obtain ⟨K, hk, b⟩ := tariff (Phase.gauge_valid (s := 32))
    (fun z : StateV I × ℝ => fitted x.c z.1 ∧ Phase.gauge s z.1 z.2)
    (fun z => y.m.monoMap x.c x.P z.1 - D.step (proxy st y.m) x.c z.1) Prod.snd
    (fun z hz => ⟨hz.mono fun g => Phase.gauge_valid.nonneg g.2,
      w.gain a.erase hd.erase he lo (by norm_num) h.high hi (by linarith)
        (hz.mono fun g => Shop.state_mem_erase g.1) ⟨_, hz.mono And.right, .refl _⟩⟩)
  refine ⟨K, hk, ?_⟩
  filter_upwards [l.shop, l.period, b] with _ j k b v d m n
  unfold A
  rw [j, k]
  exact b (v, d) ⟨m, n⟩

variable [DecidableEq I] [TransferAPI] [He.RenewalAPI]

theorem low_ev (h : x.Base r) (f : x.Static r)
    (l : x.Limit r y) (g : Green.SplitLimit (x.X 32) (x.X 32) x.A x.rate y.A x.rate)
    (lo : 1 ≤ s) (hi : s ≤ 32) : ∃ C : ℝ, Ev (y.Low s C) := by
  obtain ⟨st, a⟩ := h.stencil
  have one : (1 : ℝ) ≤ 32 := by norm_num
  obtain ⟨D, ⟨he, hd, b, hb, L, hl, p⟩, -, -, b', hb', L', hl', p'⟩ :=
    ((decay h l lo (f.cold lo (hi.trans h.high)) a).and
      (decay h l one (f.cold one h.high) a)).exists
  obtain ⟨K, hk, c⟩ := gain h l lo hi a he hd
  obtain ⟨M, m⟩ := g.bound
  refine ⟨L + M * (K * L * Green.weight x.rate (-1)), ?_⟩
  filter_upwards [l.base h, l.shop, rate_eq l, X_eq l 32, p, p', c, m] with
    _ h sh eq xe p p' c m
  rw [← sh] at p p' c
  rw [← xe] at m
  rw [← eq] at hb hb' m ⊢
  exact low_pointwise h hi m p hb hl p' hb' hl' hk c

end

/-! ## Assembly -/

variable [Machine.ComparisonAPI] [LabelAPI] [RunAPI] [BenchLAS] [DelayAPI] [StateAPI] [BoxAPI]

theorem dynamics (h : x.Base r) : x.Dynamics r :=
  ⟨glue h, h.limit, fun l => nearby h l, fun l => box_nearby h l⟩

variable [RegAPI] [WaveRegAPI] [TransferAPI] [He.RenewalAPI] [PastAPI] [Green.Dichotomy]

section

variable [DecidableEq I] (h : x.Frozen r) (hg : x.gap)
include h hg

theorem moving {y : Hy (Return I)} (l : x.Limit r y) : x.SplitNearby r y :=
  have f := frozen_nearby h l (nearby h.toBase l)
  have q := limit_high f hg le_rfl h.toBase.high (.inl h.room)
  ⟨q, ev_gap l q, limit_high f hg, low_ev h.toBase (static h) l q⟩

theorem splits : x.Split r :=
  split_of_clean h.toBase hg (fun lo hi => (static h).clean lo hi) fun lo hi =>
    ((moving h hg h.limit).low lo hi).imp fun _ b => b.exists.choose_spec

theorem gap_case : x.AtGap r := by
  have w : World x r :=
    ⟨h.toBase, dynamics h.toBase, splits h hg, moving h hg, fun l =>
      ((frozen_nearby h l (nearby h.toBase l)).frozen.and (moving h hg l).gap).mono fun v =>
        splits v.1 v.2⟩
  exact ⟨w.split, w.moving, frame h.toBase w.split, fun g _ l => frame_nearby w g l,
    fun g _ _ l d => frame_box w l d g, reprise h.toBase w.split⟩

end

theorem spectral [DecidableEq I] (h : x.Frozen r) : x.Spectral r where
  toStatic := static h
  nearby := fun l => frozen_nearby h l (nearby h.toBase l)
  atGap := gap_case h
  twisted z := by
    intro _ _ _ _ _ _ lo hi _ ha hs
    exact fun hf ht =>
      twisted h.toBase (splits h (Green.gap_of_zero z)) z lo hi ha.le hs hf ht

public theorem api : API := ⟨dynamics, spectral⟩

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Return.Build.api
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build
