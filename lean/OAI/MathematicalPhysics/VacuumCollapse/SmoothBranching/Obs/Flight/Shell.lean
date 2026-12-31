module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Full causal momenta in slice time

For estimating short transits in a chamber (Ao1), we use estimates for
the **full covector**, on the whole future-causal shell (including
timelike momenta to allow comparisons with the massive emitter).

Sign convention: a photon's momentum is positive on future timelike
velocities. `u` is minus the raised momentum; normalizing `u` to unit
slice-time component gives `vel`. For position `x` (full spacetime
coordinates) and momentum `p`, `rhs g (x, p)` gives their slice-time
derivative. This phase flow keeps the actual momentum (no normalizing
to unit length, so we can track frequency).

Here we prepare several uniform estimates `Bounds` on the field and
pairings, valid on compact sets under C² convergence of the metrics.
We then apply Grönwall on bounded time intervals (`Arc.within`, `entry`).
No extended-time or dynamical hypotheses are needed.

* `compact_bounds`: a converging family admits `Bounds` on compact sets.
  Key: use compactness on unit-momentum slices, then homogeneity.
* `Bounds.of_window`: transfer estimates proved on translated,
  constant-rescaled windows.
* `Arc`: solution of the momentum ODE.
* `entry` will lower-bound initial pairing on first-arrival rays.
  It uses two trajectories, starting at a common event. If they are
  known to end a certain distance apart, we also get a lower bound on
  their initial directional separation, via uniform short-time ODE
  data dependence (after an initial momentum scaling). This is a
  quantitative version of ruling out a shared limiting trajectory by
  compactness and ODE uniqueness.
* `NullArc.conformal`: the momentum ODE along a null ray is also
  invariant under variable conformal factors.
* `Run.arc`, `Overlay.nullArc`: geodesics read in charts yield momentum
  arcs, including in conformally related metrics for null geodesics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Two strictly positive quantities differ by at most `C` in log scale. -/
structure Within (C x y : ℝ) : Prop where
  left : 0 < x
  right : 0 < y
  diff : |Real.log x - Real.log y| ≤ C

namespace Within

variable {x y z c C D : ℝ}

lemma mono (h : Within C x y) (hCD : C ≤ D) : Within D x y :=
  ⟨h.left, h.right, h.diff.trans hCD⟩

lemma symm (h : Within C x y) : Within C y x :=
  ⟨h.right, h.left, by rw [abs_sub_comm]; exact h.diff⟩

lemma trans (h : Within C x y) (g : Within D y z) : Within (C + D) x z :=
  ⟨h.left, g.right, (abs_sub_le _ _ _).trans (add_le_add h.diff g.diff)⟩

lemma mul_left (h : Within C x y) (hc : 0 < c) : Within C (c * x) (c * y) := by
  refine ⟨mul_pos hc h.left, mul_pos hc h.right, ?_⟩
  rw [Real.log_mul hc.ne' h.left.ne', Real.log_mul hc.ne' h.right.ne',
    add_sub_add_left_eq_sub]
  exact h.diff

lemma exp_iff (hx : 0 < x) (hy : 0 < y) :
    Within C x y ↔ x ≤ y * Real.exp C ∧ y ≤ x * Real.exp C := by
  rw [← Real.log_le_log_iff hx (mul_pos hy (Real.exp_pos _)),
      ← Real.log_le_log_iff hy (mul_pos hx (Real.exp_pos _)),
      Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_mul hy.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  constructor
  · intro h
    obtain ⟨lo, hi⟩ := abs_le.mp h.diff
    exact ⟨by rarith [hi], by rarith [lo]⟩
  · rintro ⟨lo, hi⟩
    exact ⟨hx, hy, abs_le.mpr ⟨by rarith [hi], by rarith [lo]⟩⟩

end Within

namespace Momentum

abbrev MatFn := V 4 → Mat 4 4
abbrev State := V 4 × V 4

def u (G : Mat 4 4) (p : V 4) : V 4 :=
  -(G⁻¹ *ᵥ p)

def vel (G : Mat 4 4) (p : V 4) : V 4 :=
  (u G p 0)⁻¹ • u G p

/-- Slice-time rate of change of momentum. -/
def rate (g : MatFn) (x p : V 4) : V 4 :=
  let v := vel (g x) p
  fun j => - (u (g x) p 0) * bil (pd j g x) v v / 2

def rhs (g : MatFn) (z : State) : State :=
  (vel (g z.1) z.2, rate g z.1 z.2)

structure Shell (G : Mat 4 4) (p : V 4) : Prop where
  sliced : Sliced G
  ne : p ≠ 0
  causal : (Cone.ofSlice G).causal (u G p)

structure Light (G : Mat 4 4) (p : V 4) : Prop extends Shell G p where
  null : bil G⁻¹ p p = 0

variable {G : Mat 4 4} {g : MatFn} {x p q : V 4} {r : ℝ}

lemma Shell.norm_pos (h : Shell G p) : 0 < ‖p‖ :=
  norm_pos_iff.mpr h.ne

lemma Shell.u_ne (h : Shell G p) : u G p ≠ 0 :=
  neg_ne_zero.mpr (h.sliced.good.raise_ne_zero h.ne)

lemma Shell.pos (h : Shell G p) : 0 < u G p 0 :=
  h.sliced.causal_pos h.causal h.u_ne

lemma Shell.lower (h : Shell G p) : -(G *ᵥ u G p) = p := by
  rw [u, Matrix.mulVec_neg, neg_neg, mulVec_inv_mulVec₀ h.sliced.det_ne]

lemma Light.vel_null (h : Light G p) :
    bil G (vel G p) (vel G p) = 0 := by
  rw [vel, bil_smul_smul, u, bil_neg_neg, bil_raise h.sliced.isSymm h.sliced.det_ne,
    h.null, mul_zero]

lemma Shell.dot_vel_pos (h : Shell G p) (g : Shell G q) (hn : ‖p‖ = ‖q‖) (hne : p ≠ q) :
    0 < p ⬝ᵥ vel G q := by
  rw [vel, dotProduct_smul, smul_eq_mul]
  refine mul_pos (inv_pos.mpr g.pos) ?_
  rw [← h.lower, neg_dotProduct, neg_pos, ← bil_eq_dot h.sliced.isSymm]
  refine lt_of_le_of_ne (h.sliced.good.bil_causal h.causal g.causal) fun he => ?_
  obtain ⟨r, hr, he'⟩ := h.sliced.good.eq_smul_pos h.causal h.u_ne g.causal g.u_ne he
  have hq : q = r • p := by
    rw [← g.lower, he', Matrix.mulVec_smul, ← smul_neg, h.lower]
  rw [hq, norm_smul_of_nonneg hr.le] at hn
  have hr1 : r = 1 := (mul_eq_right₀ h.norm_pos.ne').mp hn.symm
  rw [hr1, one_smul] at hq
  exact hne hq.symm

lemma Light.sp_ne (h : Light G p) : sp p ≠ 0 := by
  intro hz
  have hdot : p ⬝ᵥ u G p = 0 := by rw [u, dotProduct_neg, ← bil, h.null, neg_zero]
  rw [dotProduct, Fin.sum_univ_succ] at hdot
  change p 0 * _ + sp p ⬝ᵥ sp (u G p) = 0 at hdot
  rw [hz, zero_dotProduct, add_zero] at hdot
  have h0 := (mul_eq_zero.mp hdot).resolve_right h.pos.ne'
  apply h.ne
  rw [← tx_sp p, hz, h0]
  simp

/-! ## Scaling and translation -/

lemma u_smul : u G (r • p) = r • u G p := by
  unfold u; rw [Matrix.mulVec_smul, smul_neg]

lemma vel_smul (hr : 0 < r) : vel G (r • p) = vel G p := by
  unfold vel
  rw [u_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne']

lemma rate_smul (hr : 0 < r) : rate g x (r • p) = r • rate g x p := by
  funext j
  simp only [rate, u_smul, vel_smul hr, Pi.smul_apply, smul_eq_mul]
  rarith

lemma Shell.smul (h : Shell G p) (hr : 0 < r) : Shell G (r • p) :=
  ⟨h.sliced, smul_ne_zero hr.ne' h.ne, by rw [u_smul]; exact h.causal.smul hr.le⟩

lemma Light.smul (h : Light G p) (hr : 0 < r) : Light G (r • p) :=
  ⟨h.toShell.smul hr, by rw [bil_smul_smul, h.null, mul_zero]⟩

lemma u_scale : u (r • G) p = r⁻¹ • u G p := by
  unfold u; rw [mat_inv_real_smul, Matrix.smul_mulVec, smul_neg]

lemma vel_scale (hr : 0 < r) : vel (r • G) p = vel G p := by
  unfold vel
  rw [u_scale, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul,
    inv_smul_smul₀ (inv_pos.mpr hr).ne']

lemma Shell.scale (h : Shell G p) (hr : 0 < r) : Shell (r • G) p := by
  refine ⟨h.sliced.smul hr, h.ne, ?_⟩
  rw [u_scale, Cone.ofSlice_smul hr, Cone.scale_causal _ hr]
  exact h.causal.smul (inv_pos.mpr hr).le

lemma Light.scale (h : Light G p) (hr : 0 < r) : Light (r • G) p :=
  ⟨h.toShell.scale hr, by rw [mat_inv_real_smul, smul_bil, h.null, mul_zero]⟩

lemma rate_eq {g' : MatFn} {y : V 4} (hr : 0 < r) (he : g' y = r • g x)
    (hb : ∀ j, bil (pd j g' y) (vel (g x) p) (vel (g x) p) =
      r * bil (pd j g x) (vel (g x) p) (vel (g x) p)) :
    rate g' y p = rate g x p := by
  funext j
  simp only [rate, he, u_scale, vel_scale hr, Pi.smul_apply, smul_eq_mul, hb]
  rw [neg_mul, mul_mul_mul_comm _ _ r, inv_mul_cancel₀ hr.ne', one_mul, neg_mul]

/-- Constant-rescaled translated metric. -/
def window (g : MatFn) (a : V 4) (r : ℝ) : MatFn :=
  fun x => r • g (x + a)

lemma rate_window (hr : 0 < r) (a : V 4) :
    rate (window g a r) x p = rate g (x + a) p := by
  refine rate_eq hr rfl (fun j => ?_)
  have e : pd j (window g a r) x = r • pd j g (x + a) := by
    show pd j (r • (fun y => g (y + a))) x = _
    rw [pd, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_add_right]
    rfl
  rw [e, smul_bil]

/-! ## Bounds and their invariance -/

/-- Uniform estimates on the shell over `S`. To control short transits
one first needs just `growth` (bounding change in frequency). To
compare two trajectories one then uses `lip` on some fixed annulus
`[a, b]`. Finally, to bound endpoint costs, use `fee` (comparison of
spatial and full frequency on null rays) or `pair` (pairing of a
momentum with a slice-normalized velocity, for directions separated by
at least `δ`). -/
structure Bounds (g : MatFn) (S : Set (V 4)) (a b δ C : ℝ) : Prop where
  growth : ∀ {x}, x ∈ S → ∀ {p}, Shell (g x) p → ‖rate g x p‖ ≤ C * ‖p‖
  fee : ∀ {x}, x ∈ S → ∀ {p}, Light (g x) p → Within C ‖p‖ (rad (sp p))
  pair : ∀ {x}, x ∈ S → ∀ {p q}, Shell (g x) p → Shell (g x) q →
    ‖p‖ = 1 → ‖q‖ = 1 → δ ≤ dist p q → Within C 1 (p ⬝ᵥ vel (g x) q)
  lip : ∀ {x y}, x ∈ S → y ∈ S → ∀ {p q}, Shell (g x) p → Shell (g y) q →
    ‖p‖ ∈ Icc a b → ‖q‖ ∈ Icc a b →
    dist (rhs g (x, p)) (rhs g (y, q)) ≤ C * dist (x, p) (y, q)

variable {a b δ C : ℝ} {S : Set (V 4)}

lemma Bounds.mono (h : Bounds g S a b δ C) {D : ℝ} (he : C ≤ D) : Bounds g S a b δ D where
  growth hx _ hp := (h.growth hx hp).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  fee hx _ hp := (h.fee hx hp).mono he
  pair hx _ _ hp hq hn hm hd := (h.pair hx hp hq hn hm hd).mono he
  lip hx hy _ _ hp hq hn hm :=
    (h.lip hx hy hp hq hn hm).trans (mul_le_mul_of_nonneg_right he dist_nonneg)

lemma Bounds.of_window {d : V 4} {K : Set (V 4)} (h : Bounds (window g d r) K a b δ C)
    (hr : 0 < r) (hS : S ⊆ (· + d) '' K) : Bounds g S a b δ C := by
  constructor
  · intro x hxS p hp
    obtain ⟨x, hx, rfl⟩ := hS hxS
    rw [← rate_window hr]
    exact h.growth hx (hp.scale hr)
  · intro x hxS p hp
    obtain ⟨x, hx, rfl⟩ := hS hxS
    exact h.fee hx (hp.scale hr)
  · intro x hxS p q hp hq
    obtain ⟨x, hx, rfl⟩ := hS hxS
    rw [← vel_scale hr]
    exact h.pair hx (hp.scale hr) (hq.scale hr)
  · intro x y hxS hyS p q hp hq hn hm
    obtain ⟨x, hx, rfl⟩ := hS hxS
    obtain ⟨y, hy, rfl⟩ := hS hyS
    have eq (x p) : rhs (window g d r) (x, p) = rhs g (x + d, p) :=
      Prod.ext (vel_scale hr) (rate_window hr _)
    have deq : dist (x + d, p) (y + d, q) = dist (x, p) (y, q) := by
      simp only [Prod.dist_eq, dist_add_right]
    rw [← eq, ← eq, deq]
    exact h.lip hx hy (hp.scale hr) (hq.scale hr) hn hm

/-! ## Convergence of fields -/

variable {ι : Type} {l : Filter ι} {gi : ι → MatFn}

lemma tends_rhs (h : TendsCAt 2 l gi g x) (hs : Shell (g x) p) :
    TendsCAt 1 l (fun i => rhs (gi i)) (rhs g) (x, p) := by
  have B := (h.of_le (show 1 ≤ _ by decide)).fst' (y := p)
  have hu : TendsCAt 1 l (fun i z => u (gi i z.1) z.2) (fun z => u (g z.1) z.2) (x, p) :=
    (B.prodMk tendsCAt_snd).post
      (((contDiffAt_fst.matrix_inv hs.sliced.det_ne).matrix_mulVec contDiffAt_snd).neg)
  have hv : TendsCAt 1 l (fun i z => vel (gi i z.1) z.2) (fun z => vel (g z.1) z.2) (x, p) :=
    ((hu.apply 0).inv hs.pos.ne').smul hu
  unfold rhs
  refine hv.prodMk (TendsCAt.pi (fun j => ?_))
  have hd := ((h.fderiv_right (m := 1) le_rfl).clm_apply
    (tendsCAt_fixed (c := Pi.single j 1))).fst' (y := p)
  have hb := (hd.prodMk hv).post (contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd)
  exact ((hu.apply 0).neg.mul hb).div tendsCAt_fixed (by norm_num)

lemma shell_limit [l.NeBot] {M : ι → Mat 4 4} {P : ι → V 4}
    (hg : Sliced G) (hm : Tendsto M l (𝓝 G)) (hp : Tendsto P l (𝓝 p))
    (hne : p ≠ 0) (h : ∀ᶠ i in l, Shell (M i) (P i)) :
    Shell G p := by
  have hu : Tendsto (fun i => u (M i) (P i)) l (𝓝 (u G p)) :=
    ((hm.matrix_inv hg.det_ne).matrix_mulVec hp).neg
  refine ⟨hg, hne, hg.causal_iff.mpr ⟨?_, ?_⟩⟩
  · exact le_of_tendsto (hm.bil hu hu)
      (h.mono fun i hi => (hi.sliced.causal_iff.mp hi.causal).1)
  · exact ge_of_tendsto (tendsto_pi_nhds.mp hu 0) (h.mono fun _ hi => hi.pos.le)

lemma light_limit [l.NeBot] {M : ι → Mat 4 4} {P : ι → V 4}
    (hg : Sliced G) (hm : Tendsto M l (𝓝 G)) (hp : Tendsto P l (𝓝 p))
    (hne : p ≠ 0) (h : ∀ᶠ i in l, Light (M i) (P i)) :
    Light G p := by
  refine ⟨shell_limit hg hm hp hne (h.mono fun _ hi => hi.toShell), ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((hm.matrix_inv hg.det_ne).bil hp hp)
    tendsto_const_nhds (h.mono fun _ hi => hi.null)

/-! ## Compactness tools -/

private lemma eventual_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → E} {F : E → E} {x y : E} {X Y : ι → E}
    (hx : TendsCAt 1 l f F x) (hy : TendsCAt 1 l f F y)
    (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 y)) :
    ∃ C : ℝ, ∀ᶠ i in l, dist (f i (X i)) (f i (Y i)) ≤ C * dist (X i) (Y i) := by
  by_cases hxy : x = y
  · subst y
    let D := fderiv ℝ F x
    refine ⟨1 + ‖D‖, ?_⟩
    filter_upwards [(hx.isLittleO hY hX).bound one_pos] with i hi
    rw [dist_eq_norm, dist_eq_norm, add_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hi (D.le_opNorm _))
  · obtain ⟨C, hC⟩ := exists_gt (dist (F x) (F y) / dist x y)
    rw [div_lt_iff₀ (dist_pos.mpr hxy)] at hC
    have hl := (hx.tendsto_apply hX).dist (hy.tendsto_apply hY)
    exact ⟨C, (hl.eventually_lt ((hX.dist hY).const_mul C) hC).mono fun _ hi => hi.le⟩

private lemma eventual_within {f g : ι → ℝ} {x y : ℝ} (hf : Tendsto f l (𝓝 x))
    (hg : Tendsto g l (𝓝 y)) (hx : 0 < x) (hy : 0 < y) :
    ∃ C, ∀ᶠ i in l, Within C (f i) (g i) := by
  obtain ⟨C, hC⟩ := exists_gt |Real.log x - Real.log y|
  refine ⟨C, ?_⟩
  filter_upwards [hf.eventually_const_lt hx, hg.eventually_const_lt hy,
    ((hf.log hx.ne').sub (hg.log hy.ne')).abs.eventually_lt_const hC] with i hi hj hk
  exact ⟨hi, hj, hk.le⟩

/-- To get a uniform bound for admissible points in a compact set, test
along arbitrary convergent filters with eventually admissible points. -/
private lemma compact_bound {E : Type} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) (P : ι → E → Prop) (Q : ℝ → ι → E → Prop)
    (mono : Monotone Q)
    (h : ∀ x ∈ K, ∀ {κ : Type} {L : Filter κ} [L.NeBot] {r : κ → ι} {X : κ → E},
      Tendsto r L l → Tendsto X L (𝓝 x) → (∀ᶠ i in L, P (r i) (X i)) →
      ∃ C, ∀ᶠ i in L, Q C (r i) (X i)) :
    ∃ C, ∀ᶠ i in l, ∀ z ∈ K, P i z → Q C i z := by
  suffices ∃ C, ∀ᶠ w in l ×ˢ 𝓝ˢ K, P w.1 w.2 → Q C w.1 w.2 from
    this.imp fun _ hw => hw.all_of_nhdsSet
  refine hK.exists_uniform_bound (fun _ _ hle w hw hp => mono hle _ _ (hw hp)) ?_
  intro x hx
  let L := (l ×ˢ 𝓝 x) ⊓ 𝓟 {w | P w.1 w.2}
  suffices ∃ C, ∀ᶠ w in L, Q C w.1 w.2 from
    this.imp fun _ hw => eventually_inf_principal.mp hw
  rcases L.eq_or_neBot with hb | hnb
  · simp [hb]
  exact h x hx (tendsto_fst.mono_left inf_le_left)
    (tendsto_snd.mono_left inf_le_left) (mem_inf_of_right (mem_principal_self _))

lemma norm_unit (p : V 4) (hp : 0 < ‖p‖) : ‖‖p‖⁻¹ • p‖ = 1 := by
  rw [norm_smul_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']

private lemma compact_unit : IsCompact {p : V 4 | ‖p‖ = 1} := by
  simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : V 4) 1

private lemma ne_unit (hp : p ∈ {p : V 4 | ‖p‖ = 1}) : p ≠ 0 :=
  norm_pos_iff.mp (by rw [show ‖p‖ = 1 from hp]; exact one_pos)

/-! ## Uniform estimates -/

section

variable (hK : IsCompact S) (h : TendsCOn 2 l gi g S)
  (hs : ∀ x ∈ S, Sliced (g x))
include hK h hs

private lemma bound_growth :
    ∃ C, ∀ᶠ i in l, ∀ x ∈ S, ∀ p, Shell (gi i x) p → ‖rate (gi i) x p‖ ≤ C * ‖p‖ := by
  have b := compact_bound (l := l) (hK.prod compact_unit)
    (fun i z => Shell (gi i z.1) z.2)
    (fun C i z => ‖rate (gi i) z.1 z.2‖ ≤ C)
    (fun _ _ le _ _ hb => hb.trans le)
  obtain ⟨C, hC⟩ := b (by
    intro ⟨x, p⟩ hxp κ L hL r X hr hX he
    have hg := (h x hxp.1).reindex hr
    have hp := shell_limit (hs x hxp.1) (hg.tendsto_apply hX.fst_nhds)
      hX.snd_nhds (ne_unit hxp.2) he
    obtain ⟨A, hA⟩ := exists_gt ‖rate g x p‖
    exact ⟨A, ((tends_rhs hg hp).tendsto_apply hX).snd_nhds.norm.eventually_le_const hA⟩)
  refine ⟨C, hC.mono fun i hi x hx p hp => ?_⟩
  have pos := inv_pos.mpr hp.norm_pos
  have e : ‖rate (gi i) x (‖p‖⁻¹ • p)‖ ≤ C :=
    hi (x, _) ⟨hx, norm_unit p hp.norm_pos⟩ (hp.smul pos)
  rwa [rate_smul pos, norm_smul_of_nonneg pos.le, ← div_eq_inv_mul,
    div_le_iff₀ hp.norm_pos] at e

private lemma bound_fee :
    ∃ C, ∀ᶠ i in l, ∀ x ∈ S, ∀ p, Light (gi i x) p →
      Within C ‖p‖ (rad (sp p)) := by
  have b := compact_bound (l := l) (hK.prod compact_unit)
    (fun i z => Light (gi i z.1) z.2)
    (fun C _ z => Within C ‖z.2‖ (rad (sp z.2)))
    (fun _ _ le _ _ hw => hw.mono le)
  obtain ⟨C, hC⟩ := b (by
    intro ⟨x, p⟩ hxp κ L hL r X hr hX he
    have hg := (h x hxp.1).reindex hr
    have hp := light_limit (hs x hxp.1) (hg.tendsto_apply hX.fst_nhds)
      hX.snd_nhds (ne_unit hxp.2) he
    exact eventual_within hX.snd_nhds.norm
      (((continuous_rad.comp continuous_sp).tendsto p).comp hX.snd_nhds)
      hp.norm_pos (rad_pos_iff.mpr hp.sp_ne))
  refine ⟨C, hC.mono fun i hi x hx p hp => ?_⟩
  have pos := inv_pos.mpr hp.norm_pos
  have u := norm_unit p hp.norm_pos
  have e : Within C ‖‖p‖⁻¹ • p‖ (rad (sp (‖p‖⁻¹ • p))) :=
    hi (x, _) ⟨hx, u⟩ (hp.smul pos)
  have w := e.mul_left hp.norm_pos
  rwa [u, mul_one, sp_smul, rad_smul, abs_of_pos pos,
    mul_inv_cancel_left₀ hp.norm_pos.ne'] at w

private lemma bound_pair (hd : 0 < δ) :
    ∃ C, ∀ᶠ i in l, ∀ x ∈ S, ∀ p q, Shell (gi i x) p → Shell (gi i x) q →
      ‖p‖ = 1 → ‖q‖ = 1 → δ ≤ dist p q → Within C 1 (p ⬝ᵥ vel (gi i x) q) := by
  have b := compact_bound (l := l) (hK.prod (compact_unit.prod compact_unit))
    (fun i z => Shell (gi i z.1) z.2.1 ∧ Shell (gi i z.1) z.2.2 ∧ δ ≤ dist z.2.1 z.2.2)
    (fun C i z => Within C 1 (z.2.1 ⬝ᵥ vel (gi i z.1) z.2.2))
    (fun _ _ le _ _ hw => hw.mono le)
  obtain ⟨C, hC⟩ := b (by
    intro ⟨x, p, q⟩ he κ L hL r X hr hX hz
    obtain ⟨hx, up : ‖p‖ = 1, uq : ‖q‖ = 1⟩ := he
    have hg := (h x hx).reindex hr
    have hm := hg.tendsto_apply hX.fst_nhds
    have hP := hX.snd_nhds.fst_nhds
    have hQ := hX.snd_nhds.snd_nhds
    have hp := shell_limit (hs x hx) hm hP (ne_unit up) (hz.mono fun _ hi => hi.1)
    have hq := shell_limit (hs x hx) hm hQ (ne_unit uq) (hz.mono fun _ hi => hi.2.1)
    have hne : p ≠ q := dist_pos.mp (hd.trans_le
      (ge_of_tendsto (hP.dist hQ) (hz.mono fun _ hi => hi.2.2)))
    have hw := (tends_rhs hg hq).tendsto_apply (hX.fst_nhds.prodMk_nhds hQ)
    exact eventual_within tendsto_const_nhds (hP.dotProduct hw.fst_nhds) one_pos
      (hp.dot_vel_pos hq (up.trans uq.symm) hne))
  exact ⟨C, hC.mono fun i hi x hx p q hp hq up uq he =>
    hi (x, p, q) ⟨hx, up, uq⟩ ⟨hp, hq, he⟩⟩

private lemma bound_lip (ha : 0 < a) (b : ℝ) :
    ∃ C, ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, ∀ p q, Shell (gi i x) p → Shell (gi i y) q →
      ‖p‖ ∈ Icc a b → ‖q‖ ∈ Icc a b →
      dist (rhs (gi i) (x, p)) (rhs (gi i) (y, q)) ≤ C * dist (x, p) (y, q) := by
  have ann : IsCompact {p : V 4 | ‖p‖ ∈ Icc a b} :=
    (isCompact_closedBall (0 : V 4) b).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun p hp => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hp.2))
  have H := compact_bound (l := l) ((hK.prod ann).prod (hK.prod ann))
    (fun i z => Shell (gi i z.1.1) z.1.2 ∧ Shell (gi i z.2.1) z.2.2)
    (fun C i z => dist (rhs (gi i) z.1) (rhs (gi i) z.2) ≤ C * dist z.1 z.2)
    (fun _ _ le _ _ he => he.trans (mul_le_mul_of_nonneg_right le dist_nonneg))
  obtain ⟨C, hC⟩ := H (by
    intro ⟨⟨x, p⟩, y, q⟩ he κ L hL r X hr hX hz
    obtain ⟨⟨hx, up⟩, hy, uq⟩ := he
    have hX1 := hX.fst_nhds
    have hX2 := hX.snd_nhds
    have hg1 := (h x hx).reindex hr
    have hg2 := (h y hy).reindex hr
    have hp := shell_limit (hs x hx) (hg1.tendsto_apply hX1.fst_nhds) hX1.snd_nhds
      (norm_pos_iff.mp (ha.trans_le up.1)) (hz.mono fun _ hi => hi.1)
    have hq := shell_limit (hs y hy) (hg2.tendsto_apply hX2.fst_nhds) hX2.snd_nhds
      (norm_pos_iff.mp (ha.trans_le uq.1)) (hz.mono fun _ hi => hi.2)
    exact eventual_lip (tends_rhs hg1 hp) (tends_rhs hg2 hq) hX1 hX2)
  exact ⟨C, hC.mono fun i hi x hx y hy p q hp hq up uq =>
    hi ((x, p), (y, q)) ⟨⟨hx, up⟩, hy, uq⟩ ⟨hp, hq⟩⟩

lemma compact_bounds (ha : 0 < a) (b : ℝ) (hd : 0 < δ) :
    ∃ C > 0, ∀ᶠ i in l, Bounds (gi i) S a b δ C := by
  obtain ⟨A, hA⟩ := bound_growth hK h hs
  obtain ⟨B, hB⟩ := bound_fee hK h hs
  obtain ⟨P, hP⟩ := bound_pair hK h hs hd
  obtain ⟨L, hL⟩ := bound_lip hK h hs ha b
  obtain ⟨C, hC⟩ := exists_gt (max 0 (max (max A B) (max P L)))
  simp only [max_lt_iff] at hC
  obtain ⟨pos, ⟨AC, BC⟩, PC, LC⟩ := hC
  refine ⟨C, pos, ?_⟩
  filter_upwards [hA, hB, hP, hL] with i ga gb gp gl
  constructor
  · intro x hx p hp
    exact (ga x hx p hp).trans (mul_le_mul_of_nonneg_right AC.le (norm_nonneg _))
  · intro x hx p hp
    exact (gb x hx p hp).mono BC.le
  · intro x hx p q hp hq up uq he
    exact (gp x hx p q hp hq up uq he).mono PC.le
  · intro x y hx hy p q hp hq up uq
    exact (gl x hx y hy p q hp hq up uq).trans
      (mul_le_mul_of_nonneg_right LC.le dist_nonneg)

end

/-! ## Grönwall with open-interval ODE -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}

private lemma gronwall (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (he : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ C * ‖f t‖) :
    ‖f b‖ ≤ ‖f a‖ * Real.exp (C * (b - a)) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have L : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT h) Ioo_subset_Icc_self))
  have idt : Tendsto id (𝓝[>] a) (𝓝 a) := tendsto_id'.mpr nhdsWithin_le_nhds
  have ht : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    (hc a (left_mem_Icc.mpr hab)).mono_left L
  apply ge_of_tendsto (ht.norm.mul ((tendsto_const_nhds.sub idt).const_mul C).rexp)
  filter_upwards [Ioo_mem_nhdsGT h] with x hx
  rw [← gronwallBound_ε0]
  have sub : Ico x b ⊆ Ioo a b := fun _ hi => ⟨hx.1.trans_le hi.1, hi.2⟩
  exact norm_le_gronwallBound_of_norm_deriv_right_le
    (hc.mono (Icc_subset_Icc_left hx.1.le)) (fun t ht => (hd t (sub ht)).hasDerivWithinAt)
    le_rfl (fun t ht => by rw [add_zero]; exact he t (sub ht)) b ⟨hx.2.le, le_rfl⟩

private lemma gronwall_reverse (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (he : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ C * ‖f t‖) :
    ‖f a‖ ≤ ‖f b‖ * Real.exp (C * (b - a)) := by
  suffices ‖f (- -a)‖ ≤ ‖f (- -b)‖ * Real.exp (C * (-a - -b)) by
    simpa only [neg_neg, neg_sub_neg] using this
  have ho {t} (ht : t ∈ Ioo (-b) (-a)) : -t ∈ Ioo a b :=
    ⟨by rarith [ht.2], by rarith [ht.1]⟩
  refine gronwall (f := fun t => f (-t)) (f' := fun t => - f' (-t))
    (neg_le_neg hab) (hc.comp continuous_neg.continuousOn ?_) ?_ ?_
  · exact fun _ ht => ⟨by rarith [ht.2], by rarith [ht.1]⟩
  · intro t ht
    simpa [Function.comp_def] using (hd _ (ho ht)).scomp t (hasDerivAt_id' t).neg
  · intro t ht
    rw [norm_neg]
    exact he _ (ho ht)

end

/-! ## Estimates along trajectories -/

/-- Solution of the momentum ODE in slice time. -/
structure Arc (g : MatFn) (z : ℝ → State) (I : Set ℝ) : Prop where
  shell : ∀ t ∈ I, Shell (g (z t).1) (z t).2
  time : ∀ t ∈ I, (z t).1 0 = t
  cont : ContinuousOn z I
  ode : ∀ t ∈ interior I, HasDerivAt z (rhs g (z t)) t

structure NullArc (g : MatFn) (z : ℝ → State) (I : Set ℝ) : Prop extends Arc g z I where
  light : ∀ t ∈ I, Light (g (z t).1) (z t).2

variable {I : Set ℝ} {z y : ℝ → State}

lemma Arc.mono (h : Arc g z I) {J : Set ℝ} (hj : J ⊆ I) : Arc g z J where
  shell t ht := h.shell t (hj ht)
  time t ht := h.time t (hj ht)
  cont := h.cont.mono hj
  ode t ht := h.ode t (interior_mono hj ht)

lemma NullArc.mono (h : NullArc g z I) {J : Set ℝ} (hj : J ⊆ I) : NullArc g z J :=
  ⟨h.toArc.mono hj, fun t ht => h.light t (hj ht)⟩

lemma Arc.deriv_momentum (h : Arc g z I) {t} (ht : t ∈ interior I) :
    HasDerivAt (fun s => (z s).2) (rate g (z t).1 (z t).2) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (h.ode t ht)

lemma Arc.deriv_position (h : Arc g z I) {t} (ht : t ∈ interior I) :
    HasDerivAt (fun s => (z s).1) (vel (g (z t).1) (z t).2) t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (h.ode t ht)

lemma Arc.smul (h : Arc g z I) (hr : 0 < r) :
    Arc g (fun t => ((z t).1, r • (z t).2)) I where
  shell t ht := (h.shell t ht).smul hr
  time := h.time
  cont := h.cont.fst.prodMk (h.cont.snd.const_smul r)
  ode t ht := by
    simp only [rhs, vel_smul hr, rate_smul hr]
    exact (h.deriv_position ht).prodMk ((h.deriv_momentum ht).const_smul r)

/-- A domain, sliced by time. -/
abbrev Tube := ℝ → Set (V 4)

variable {s t D lo hi : ℝ} {K : Tube}

/-- Its position is in the tube. -/
def Stays (K : Tube) (z : ℝ → State) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (z t).1 ∈ K t

lemma Arc.within (h : Arc g z (Icc s t)) (hst : s ≤ t) (hC : 0 < C)
    (hb : ∀ a ∈ Icc s t, Bounds g (K a) lo hi δ C) (hm : Stays K z (Icc s t))
    (hD : t - s ≤ D) :
    Within (C * D) ‖(z s).2‖ ‖(z t).2‖ := by
  have ode (a) (ha : a ∈ Ioo s t) := h.deriv_momentum (by rwa [interior_Icc] : a ∈ _)
  have bd (a) (ha : a ∈ Ioo s t) : ‖rate g (z a).1 (z a).2‖ ≤ C * ‖(z a).2‖ := by
    have hac := Ioo_subset_Icc_self ha
    exact (hb a hac).growth (hm a hac) (h.shell a hac)
  apply Within.mono _ (mul_le_mul_of_nonneg_left hD hC.le)
  rw [Within.exp_iff (h.shell s ⟨le_rfl, hst⟩).norm_pos (h.shell t ⟨hst, le_rfl⟩).norm_pos]
  exact ⟨gronwall_reverse hst h.cont.snd ode bd, gronwall hst h.cont.snd ode bd⟩

private lemma Arc.annulus (h : Arc g z (Icc s t)) (hC : 0 < C)
    (hb : ∀ a ∈ Icc s t, Bounds g (K a) lo hi δ C) (hm : Stays K z (Icc s t))
    (hD : t - s ≤ D) (hu : ‖(z s).2‖ = 1) :
    ∀ a ∈ Icc s t, ‖(z a).2‖ ∈ Icc (Real.exp (C * D))⁻¹ (Real.exp (C * D)) := by
  intro a ha
  have sub : Icc s a ⊆ Icc s t := Icc_subset_Icc_right ha.2
  have w := (h.mono sub).within ha.1 hC (fun x hx => hb x (sub hx))
    (fun x hx => hm x (sub hx)) (by rarith [ha.2, hD] : a - s ≤ D)
  rw [Within.exp_iff w.left w.right, hu, one_mul, ← div_le_iff₀ (Real.exp_pos _),
      one_div] at w
  exact w

private lemma spread (hz : Arc g z (Icc s t)) (hy : Arc g y (Icc s t))
    (hst : s ≤ t) (hC : 0 < C)
    (hb : ∀ a ∈ Icc s t, Bounds g (K a) lo hi δ C) (hD : t - s ≤ D)
    (hzK : Stays K z (Icc s t)) (hyK : Stays K y (Icc s t))
    (bz : ∀ a ∈ Icc s t, ‖(z a).2‖ ∈ Icc lo hi)
    (by' : ∀ a ∈ Icc s t, ‖(y a).2‖ ∈ Icc lo hi)
    (base : (z s).1 = (y s).1) :
    dist (z t).1 (y t).1 ≤ dist (z s).2 (y s).2 * Real.exp (C * D) := by
  have e : dist (z s) (y s) = dist (z s).2 (y s).2 := by
    rw [Prod.dist_eq, base, dist_self, max_eq_right dist_nonneg]
  calc
    _ ≤ dist (z t) (y t) := by rw [Prod.dist_eq]; exact le_max_left _ _
    _ ≤ dist (z s) (y s) * Real.exp (C * (t - s)) := by
      rw [dist_eq_norm, dist_eq_norm]
      refine gronwall (f' := fun a => rhs g (z a) - rhs g (y a)) hst
        (hz.cont.sub hy.cont) (fun a ha => ?_) (fun a ha => ?_)
      · rw [← interior_Icc] at ha
        exact (hz.ode a ha).sub (hy.ode a ha)
      · have hac := Ioo_subset_Icc_self ha
        simp only [Pi.sub_apply, ← dist_eq_norm]
        exact (hb a hac).lip (hzK a hac) (hyK a hac) (hz.shell a hac)
          (hy.shell a hac) (bz a hac) (by' a hac)
    _ ≤ _ := by
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD hC.le)) dist_nonneg

/-- On a bounded-duration transit with two rays (including possibly a
timelike emitter) starting at the same point but ending a fixed distance
apart, frequency at the end is comparable with initial pairing. Uniform
at late times provided the field has uniform shell estimates. -/
lemma entry
    (h : ∀ lo hi δ, 0 < lo → 0 < δ → ∃ C > 0, ∀ᶠ a in atTop, Bounds g (K a) lo hi δ C)
    (D : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ P, ∀ᶠ s in atTop, ∀ t, s ≤ t → t - s ≤ D → ∀ z y,
      Arc g z (Icc s t) → Arc g y (Icc s t) →
      Stays K z (Icc s t) → Stays K y (Icc s t) →
      (z s).1 = (y s).1 → d ≤ dist (z t).1 (y t).1 →
      Within P ‖(z t).2‖ ((z s).2 ⬝ᵥ vel (g (y s).1) (y s).2) := by
  -- Constants: growth, then Lipschitz for the resulting annulus,
  -- then pairing for the resulting angular separation.
  obtain ⟨C, hC, eg⟩ := h 1 1 1 one_pos one_pos
  let upper := Real.exp (C * D)
  obtain ⟨L, hL, el⟩ := h upper⁻¹ upper 1 (inv_pos.mpr (Real.exp_pos _)) one_pos
  let δ := d / Real.exp (L * D)
  obtain ⟨F, -, ef⟩ := h 1 1 δ one_pos (div_pos hd (Real.exp_pos _))
  refine ⟨C * D + F, ?_⟩
  rw [← eventually_forall_ge_atTop] at eg el
  filter_upwards [eg, el, ef] with
    s g' l' f' t hst hD z y hz hy hzK hyK base far
  have grow (a) (ha : a ∈ Icc s t) := g' a ha.1
  apply (hz.within hst hC grow hzK hD).symm.trans
  -- Compare the runs scaled to unit initial momenta.
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have pz := (hz.shell s hs).norm_pos
  have py := (hy.shell s hs).norm_pos
  have rz := hz.smul (inv_pos.mpr pz)
  have ry := hy.smul (inv_pos.mpr py)
  have uz := norm_unit _ pz
  have uy := norm_unit _ py
  have sep : δ ≤ dist (‖(z s).2‖⁻¹ • (z s).2) (‖(y s).2‖⁻¹ • (y s).2) :=
    (div_le_iff₀ (Real.exp_pos _)).mpr (far.trans
      (spread rz ry hst hL (fun a ha => l' a ha.1) hD hzK hyK
        (rz.annulus hC grow hzK hD uz)
        (ry.annulus hC grow hyK hD uy)
        base))
  have hz0 : Shell (g (y s).1) (‖(z s).2‖⁻¹ • (z s).2) := by
    rw [← base]
    exact rz.shell s hs
  have cost := (f'.pair (hyK s hs) hz0
    ((hy.shell s hs).smul (inv_pos.mpr py)) uz uy sep).mul_left pz
  rwa [vel_smul (inv_pos.mpr py), mul_one, smul_dotProduct, smul_eq_mul,
    mul_inv_cancel_left₀ pz.ne'] at cost

/-! ## Conformal transfer of runs -/

variable {k : MatFn}

def Scaled (G H : Mat 4 4) : Prop :=
  ∃ r : ℝ, 0 < r ∧ H = r • G

lemma Scaled.symm {H} (h : Scaled G H) : Scaled H G := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨_, inv_pos.mpr hr, (inv_smul_smul₀ hr.ne' _).symm⟩

def SimilarAt (g k : MatFn) (x : V 4) : Prop :=
  DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ k x ∧
  ∀ᶠ y in 𝓝 x, Scaled (g y) (k y)

lemma SimilarAt.rhs_eq (h : SimilarAt g k x) (hp : Light (g x) p) :
    rhs k (x, p) = rhs g (x, p) := by
  obtain ⟨hg, hk, he⟩ := h
  -- Recover a differentiable conformal factor.
  obtain ⟨v, hv⟩ := hp.sliced.exists_unit
  have ne : bil (g x) v v ≠ 0 := by rw [hv]; norm_num
  let c (y) := bil (k y) v v / bil (g y) v v
  have bg : DifferentiableAt ℝ (fun y => bil (g y) v v) x :=
    hg.bil (differentiableAt_const _) (differentiableAt_const _)
  have hc : DifferentiableAt ℝ c x := by
    simp only [c, div_eq_mul_inv]
    exact (hk.bil (differentiableAt_const _) (differentiableAt_const _)).mul (bg.inv ne)
  have eq : ∀ᶠ y in 𝓝 x, 0 < c y ∧ k y = c y • g y := by
    filter_upwards [he, bg.continuousAt.eventually_ne ne] with y hy ny
    obtain ⟨r, hr, ry⟩ := hy
    have : c y = r := by dsimp [c]; rw [ry, smul_bil, mul_div_cancel_right₀ _ ny]
    rw [this]
    exact ⟨hr, ry⟩
  obtain ⟨pos, eqx⟩ := eq.self_of_nhds
  unfold rhs
  refine Prod.ext (show vel _ _ = _ by rw [eqx, vel_scale pos]) ?_
  refine rate_eq pos eqx (fun j => ?_)
  have e : k =ᶠ[𝓝 x] c • g := eq.mono fun _ h => h.2
  rw [e.pd_eq, pd_smul hc hg, add_bil, smul_bil, smul_bil, hp.vel_null, mul_zero, zero_add]

lemma NullArc.conformal (h : NullArc g z I)
    (scaled : ∀ t ∈ I, Scaled (g (z t).1) (k (z t).1))
    (sim : ∀ t ∈ interior I, SimilarAt g k (z t).1) :
    NullArc k z I := by
  have light (t) (ht : t ∈ I) : Light (k (z t).1) (z t).2 := by
    obtain ⟨r, hr, e⟩ := scaled t ht
    rw [e]
    exact (h.light t ht).scale hr
  refine ⟨⟨fun t ht => (light t ht).toShell, h.time, h.cont, fun t ht => ?_⟩, light⟩
  have eq : rhs k (z t) = rhs g (z t) :=
    (sim t ht).rhs_eq (h.light t (interior_subset ht))
  rw [eq]
  exact h.ode t ht

lemma Arc.congr (h : Arc g z I)
    (eq : ∀ t ∈ I, k =ᶠ[𝓝 (z t).1] g) : Arc k z I where
  shell t ht := by rw [(eq t ht).eq_of_nhds]; exact h.shell t ht
  time := h.time
  cont := h.cont
  ode t ht := by
    have e := eq t (interior_subset ht)
    have rhs_eq : rhs k (z t) = rhs g (z t) := by
      simp only [rhs, rate, e.eq_of_nhds, e.pd_eq]
    rw [rhs_eq]
    exact h.ode t ht

end Momentum

namespace Momentum

/-! ## From affine to slice parameter -/

variable {a b : ℝ}

/-- The slice time can be used as new parameter over a segment. -/
structure SliceClock (T v : ℝ → ℝ) (a b : ℝ) : Prop where
  le : a ≤ b
  deriv : ∀ s ∈ Icc a b, HasDerivWithinAt T (v s) (Icc a b) s
  pos : ∀ s ∈ Icc a b, 0 < v s

namespace SliceClock

variable {T v : ℝ → ℝ} (h : SliceClock T v a b)

include h

lemma cont : ContinuousOn T (Icc a b) :=
  fun s hs => (h.deriv s hs).continuousWithinAt

lemma deriv_at {s} (hs : s ∈ interior (Icc a b)) : HasDerivAt T (v s) s :=
  (h.deriv s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)

lemma strict : StrictMonoOn T (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont (fun s hs => by
    rw [(h.deriv_at hs).deriv]
    exact h.pos _ (interior_subset hs))

lemma bij : BijOn T (Icc a b) (Icc (T a) (T b)) :=
  ⟨fun _ hs => ⟨h.strict.monotoneOn ⟨le_rfl, h.le⟩ hs hs.1,
      h.strict.monotoneOn hs ⟨h.le, le_rfl⟩ hs.2⟩,
    h.strict.injOn, intermediate_value_Icc h.le h.cont⟩

lemma interior_of_image {s} (hs : s ∈ Icc a b) (ht : T s ∈ interior (Icc (T a) (T b))) :
    s ∈ interior (Icc a b) := by
  rw [interior_Icc] at ht ⊢
  exact ⟨(h.strict.lt_iff_lt ⟨le_rfl, h.le⟩ hs).mp ht.1,
    (h.strict.lt_iff_lt hs ⟨h.le, le_rfl⟩).mp ht.2⟩

private lemma inverse :
    ∃ f, MapsTo f (Icc (T a) (T b)) (Icc a b) ∧ InvOn f T (Icc a b) (Icc (T a) (T b)) ∧
      ContinuousOn f (Icc (T a) (T b)) ∧
      ∀ t ∈ interior (Icc (T a) (T b)), HasDerivAt f (v (f t))⁻¹ t := by
  let f := Function.invFunOn T (Icc a b)
  have inv : InvOn f T _ _ := h.bij.invOn_invFunOn
  have maps : MapsTo f (Icc (T a) (T b)) (Icc a b) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := h.bij.surjOn ht
    rwa [inv.1 hs]
  have hc : ContinuousOn f (Icc (T a) (T b)) := by
    rw [continuousOn_iff_isClosed]
    intro K hK
    refine ⟨_, ((isCompact_Icc.inter_right hK).image_of_continuousOn
      (h.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext t
    constructor
    · rintro ⟨hk, ht⟩
      exact ⟨⟨f t, ⟨maps ht, hk⟩, inv.2 ht⟩, ht⟩
    · rintro ⟨⟨s, ⟨hs, hk⟩, rfl⟩, ht⟩
      exact ⟨by show f (T s) ∈ K; rwa [inv.1 hs], ht⟩
  refine ⟨f, maps, inv, hc, fun t ht => ?_⟩
  have ts := interior_subset ht
  have int := h.interior_of_image (maps ts) (by rwa [inv.2 ts])
  have nh := mem_interior_iff_mem_nhds.mp ht
  exact HasDerivAt.of_local_left_inverse (hc.continuousAt nh) (h.deriv_at int)
    (h.pos _ (maps ts)).ne' (by filter_upwards [nh] with u hu using inv.2 hu)

end SliceClock

/-! ## Geodesic segments in a single chart -/

open Coord

structure Segment (g : MatFn) (X Velo : ℝ → V 4) (a b : ℝ) : Prop where
  le : a ≤ b
  deriv : ∀ s ∈ Icc a b, HasDerivWithinAt X (Velo s) (Icc a b) s
  geo : ∀ s ∈ Icc a b,
    HasDerivWithinAt Velo (-christApply g (X s) (Velo s) (Velo s)) (Icc a b) s
  metric : ∀ s ∈ Icc a b, IsMetricAt 1 g (X s)
  sliced : ∀ s ∈ Icc a b, Sliced (g (X s))
  ne : ∀ s ∈ Icc a b, Velo s ≠ 0
  causal : ∀ s ∈ Icc a b, (Cone.ofSlice (g (X s))).causal (Velo s)

/-- Covector momentum of velocity. -/
def lower (G : Mat 4 4) (v : V 4) : V 4 :=
  -(G *ᵥ v)

variable {G : Mat 4 4} {g : MatFn} {X U : ℝ → V 4} {s : ℝ}

lemma u_lower (h : Sliced G) (v) : u G (lower G v) = v := by
  rw [u, lower, Matrix.mulVec_neg, neg_neg, inv_mulVec_mulVec₀ h.det_ne]

namespace Segment

variable (h : Segment g X U a b)
include h

lemma pos (hs : s ∈ Icc a b) : 0 < U s 0 :=
  (h.sliced s hs).causal_pos (h.causal s hs) (h.ne s hs)

lemma clock : SliceClock (fun s => X s 0) (fun s => U s 0) a b :=
  ⟨h.le, fun s hs => hasDerivWithinAt_pi.mp (h.deriv s hs) 0, fun _ hs => h.pos hs⟩

lemma shell (hs : s ∈ Icc a b) : Shell (g (X s)) (lower (g (X s)) (U s)) := by
  have hg := h.sliced s hs
  refine ⟨hg, neg_ne_zero.mpr (mulVec_ne_zero ?_ (h.ne s hs)), ?_⟩
  · exact mulVec_injective_iff_det_ne.mpr hg.det_ne
  · rw [u_lower hg]
    exact h.causal s hs

variable [CurvatureAPI]

lemma momentum_deriv (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun s => lower (g (X s)) (U s))
      (fun j => - bil (pd j g (X s)) (U s) (U s) / 2) (Icc a b) s := by
  have hm := h.metric s hs
  have dg := (hm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have dm := dg.comp_hasDerivWithinAt s (h.deriv s hs)
  have eq : (fun j => - bil (pd j g (X s)) (U s) (U s) / 2) =
      -(fderiv ℝ g (X s) (U s) *ᵥ U s + g (X s) *ᵥ -christApply g (X s) (U s) (U s)) := by
    funext j
    rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.add_apply, Pi.neg_apply,
      ← bil_single_left, ← bil_single_left, hm.bil_christApply, pd]
    rarith
  rw [eq]
  exact (dm.matrix_mulVec (h.geo s hs)).neg

lemma to_arc : ∃ z, Arc g z (Icc (X a 0) (X b 0)) ∧
    ∀ s ∈ Icc a b, z (X s 0) = (X s, lower (g (X s)) (U s)) := by
  obtain ⟨f, maps, inv, hc, deriv⟩ := h.clock.inverse
  let A (s) := (X s, lower (g (X s)) (U s))
  let d (s) := (U s, fun j => - bil (pd j g (X s)) (U s) (U s) / 2)
  have ad (s) (hs) : HasDerivWithinAt A (d s) (Icc a b) s :=
    (h.deriv s hs).prodMk (h.momentum_deriv hs)
  refine ⟨A ∘ f, ?_, fun s hs => congrArg A (inv.1 hs)⟩
  refine ⟨fun _ ht => h.shell (maps ht), fun _ ht => inv.2 ht, ?_, ?_⟩
  · exact (show ContinuousOn A _ from fun s hs => (ad s hs).continuousWithinAt).comp hc maps
  · intro t ht
    have hs := maps (interior_subset ht)
    have eq : X (f t) 0 = t := inv.2 (interior_subset ht)
    have hsi := h.clock.interior_of_image hs (by rwa [eq])
    have e : rhs g ((A ∘ f) t) = (U (f t) 0)⁻¹ • d (f t) := by
      simp only [rhs, A, Function.comp_apply, rate, vel, u_lower (h.sliced _ hs), d]
      refine Prod.ext rfl ?_
      simp only [Prod.smul_snd, bil_smul_smul]
      funext j
      rw [Pi.smul_apply, smul_eq_mul]
      field_simp [(h.pos hs).ne']
    rw [e]
    exact ((ad _ hs).hasDerivAt (mem_interior_iff_mem_nhds.mp hsi)).scomp t (deriv t ht)

end Segment

/-! ## Studying geodesics in charts -/

open scoped _root_.ContDiff

section

variable {N : Mfd 4} {S : Set N} {e : OpenPartialHomeomorph N (V 4)}
  {h : Lor N} {x : N} {r : ℝ → Tangent N}

/-- Covector momentum in chart coordinates. -/
def mom (h : Lor N) (e : OpenPartialHomeomorph N (V 4)) (k : Tangent N) : V 4 :=
  lower ((h.inChart e).mat (e k.base)) (k.coord N e)

private lemma sliced_chart (he : IsChart N 1 e) (hx : x ∈ e.source)
    (hg : (h.cone x).Good) (ht : h.TemporalAt (fun y => e y 0) x) :
    Sliced ((h.inChart e).mat (e x)) ∧
      Cone.ofSlice ((h.inChart e).mat (e x)) = (h.inChart e).cone (e x) := by
  have hp : ((h.inChart e).cone (e x)).temporal (Pi.single 0 1) := by
    refine ((h.isoEmb_chart₁ he).temporal_iff hx).mp ?_
    rw [Matrix.mulVec_transpose, Matrix.single_one_vecMul]
    have hj := hasJacAt_pi.mp ((he.cdAt hx).hasJacAt le_rfl) 0
    intro v hv hn
    have hh := ht.pos v hv hn
    rw [hj.jac] at hh
    exact hh
  have good := Lor.inChart_good he hx hg
  exact ⟨good.sliced hp, good.slice_eq hp⟩

structure Run (h : Lor N) (e : OpenPartialHomeomorph N (V 4)) (r : ℝ → Tangent N)
    (a b : ℝ) : Prop where
  le : a ≤ b
  chart : IsChart N ∞ e
  reg : ∃ S, h.Regular 2 S ∧ MapsTo (fun s => (r s).base) (Icc a b) S
  geo : h.GeoOn r (Icc a b)
  src : ∀ s ∈ Icc a b, (r s).base ∈ e.source
  temporal : ∀ s ∈ Icc a b, h.TemporalAt (fun y => e y 0) (r s).base
  causal : ∀ s ∈ Icc a b, h.IsCausal (r s)
  ne : ∀ s ∈ Icc a b, (r s).vec ≠ 0

namespace Run

variable (hr : Run h e r a b)
include hr

lemma chart₁ : IsChart N 1 e := hr.chart.of_le (by simp)

variable [Lor.GeoCore]

lemma segment : Segment (h.inChart e).mat (fun s => e (r s).base)
    (fun s => (r s).coord N e) a b := by
  obtain ⟨S, reg, maps⟩ := hr.reg
  have iso := (h.isoEmb_chart (k := 1) (hr.chart.of_le (by decide))).toLocalIso
  have open' := e.open_source.inter reg.isOpen
  have reg' := reg.inChartOn (e := e) (hr.chart.of_le (by decide))
  have mem : MapsTo e (e.source ∩ S) (e.target ∩ e.symm ⁻¹' S) :=
    fun _ hx => ⟨e.map_source hx.1, by rw [mem_preimage, e.left_inv hx.1]; exact hx.2⟩
  have flatGeo := (iso.mono open' inter_subset_left mem).geoOn (reg.mono open' inter_subset_right)
    reg' hr.geo (fun s hs => ⟨hr.src _ hs, maps hs⟩)
  have pair := (Lor.geoOn_flat_iff _).mp flatGeo
  have sl s hs := sliced_chart hr.chart₁ (hr.src s hs) (reg.good _ (maps hs)) (hr.temporal _ hs)
  refine ⟨hr.le, fun s hs => (pair s hs).1, fun s hs => (pair s hs).2, ?_,
    fun s hs => (sl s hs).1, ?_, ?_⟩
  · intro s hs
    exact Mfd.isMetricAt_flat_iff.mp ((reg'.of_le (by decide)).isMetricAt
      (mem ⟨hr.src _ hs, maps hs⟩))
  · exact fun s hs => mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr
      (hr.chart₁.det_jac_ne (hr.src _ hs))) (hr.ne _ hs)
  · intro s hs
    rw [(sl s hs).2]
    exact (iso.causal_iff (hr.src _ hs)).mpr (hr.causal _ hs)

lemma clock : SliceClock (fun s => e (r s).base 0) (fun s => (r s).coord N e 0) a b :=
  hr.segment.clock

lemma raised (hs : s ∈ Icc a b) :
    u ((h.inChart e).mat (e (r s).base)) (mom h e (r s)) = (r s).coord N e :=
  u_lower (hr.segment.sliced s hs) _

end Run

/-- Slice trajectory and affine run are in sync. -/
structure Sync (h : Lor N) (e : OpenPartialHomeomorph N (V 4))
    (r : ℝ → Tangent N) (a b : ℝ) (z : ℝ → State) : Prop where
  clock : SliceClock (fun s => e (r s).base 0) (fun s => (r s).coord N e 0) a b
  eqn : ∀ s ∈ Icc a b, z (e (r s).base 0) = (e (r s).base, mom h e (r s))

section

local notation "I" => Icc (e (Tangent.base (r a)) 0) (e (Tangent.base (r b)) 0)

namespace Sync

variable {z : ℝ → State} (hz : Sync h e r a b z)
include hz

lemma start : z (e (r a).base 0) = (e (r a).base, mom h e (r a)) :=
  hz.eqn _ ⟨le_rfl, hz.clock.le⟩

lemma stop : z (e (r b).base 0) = (e (r b).base, mom h e (r b)) :=
  hz.eqn _ ⟨hz.clock.le, le_rfl⟩

lemma along {P : V 4 → Prop} (hP : ∀ s ∈ Icc a b, P (e (r s).base)) :
    ∀ t ∈ I, P (z t).1 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := hz.clock.bij.surjOn ht
  rw [hz.eqn _ hs]
  exact hP _ hs

lemma inside {P : V 4 → Prop} (hP : ∀ s ∈ Ioo a b, P (e (r s).base)) :
    ∀ t ∈ interior I, P (z t).1 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := hz.clock.bij.surjOn (interior_subset ht)
  rw [hz.eqn _ hs]
  exact hP _ (by rw [← interior_Icc]; exact hz.clock.interior_of_image hs ht)

end Sync

variable [Lor.GeoCore] [CurvatureAPI]

lemma Run.arc (hr : Run h e r a b) :
    ∃ z, Sync h e r a b z ∧ Arc (h.inChart e).mat z I := by
  obtain ⟨z, hz, eqn⟩ := hr.segment.to_arc
  exact ⟨z, ⟨hr.clock, eqn⟩, hz⟩

lemma Run.nullArc (hr : Run h e r a b) (hn : ∀ s ∈ Icc a b, h.normSq (r s) = 0) :
    ∃ z, Sync h e r a b z ∧ NullArc (h.inChart e).mat z I := by
  obtain ⟨z, hz, arc⟩ := hr.arc
  refine ⟨z, hz, arc, fun t ht => ⟨arc.shell _ ht, ?_⟩⟩
  obtain ⟨s, hs, rfl⟩ := hr.clock.bij.surjOn ht
  rw [hz.eqn _ hs]
  rw [bil, mom, lower, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    inv_mulVec_mulVec₀ (hr.segment.sliced _ hs).det_ne, dotProduct_comm]
  exact ((h.isoEmb_chart₁ hr.chart₁).bil (hr.src _ hs) _ _).trans (hn _ hs)

end

variable {k v : Tangent N}

lemma mom_pull (he : IsChart N 1 e) (hk : k.base ∈ e.source) :
    mom h e k = -((jac (flat 4) N e.symm (e k.base))ᵀ *ᵥ (h.mat k.base *ᵥ k.vec)) := by
  change -((pull (h.mat (e.symm (e k.base))) _) *ᵥ _) = _
  rw [e.left_inv hk, pull, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    he.jac_symm hk, Tangent.coord, inv_mulVec_mulVec₀ (he.det_jac_ne hk)]

lemma dot_coord (he : IsChart N 1 e) (hk : k.base ∈ e.source)
    (hg : (h.cone k.base).Good) (heq : k.base = v.base) :
    mom h e k ⬝ᵥ v.coord N e = -bil (h.mat k.base) k.vec v.vec := by
  rw [mom, lower, neg_dotProduct, dotProduct_comm, Tangent.coord, ← heq, ← bil,
    Tangent.coord, (h.isoEmb_chart₁ he).bil hk, hg.bil_comm]

lemma transition {f : OpenPartialHomeomorph N (V 4)} (he : IsChart N 1 e)
    (hf : IsChart N 1 f) (hk : k.base ∈ e.source) (hk' : k.base ∈ f.source) :
    mom h e k = (jac (flat 4) (flat 4) (f ∘ e.symm) (e k.base))ᵀ *ᵥ mom h f k := by
  have c := he.symm_cdAt (e.map_source hk)
  have d := hf.cdAt (by rwa [e.left_inv hk] : e.symm (e k.base) ∈ f.source)
  rw [mom_pull he hk, mom_pull hf hk', jac_comp _ d c, e.left_inv hk,
    hf.jac_symm hk', Matrix.mulVec_neg]
  symm
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hf.det_jac_ne hk')), one_mul]

/-- The conformal metric and physical metric on S. -/
structure Overlay (h g : Lor N) (S : Set N) : Prop where
  conformal : ∀ x ∈ S, Scaled (g.mat x) (h.mat x)
  reg : h.Regular 2 S
  phys : g.Regular 2 S

namespace Overlay

variable {gg : Lor N} {model : MatFn} (ho : Overlay h gg S)
include ho

lemma scaled_chart (y : V 4) (hy : e.symm y ∈ S) :
    Scaled ((h.inChart e).mat y) ((gg.inChart e).mat y) := by
  apply Scaled.symm
  obtain ⟨c, cp, eq⟩ := ho.conformal _ hy
  refine ⟨c, cp, ?_⟩
  change pull (h.mat (e.symm y)) _ = c • pull _ _
  rw [eq, pull, Matrix.mul_smul, Matrix.smul_mul, pull]

lemma similar (he : IsChart N ∞ e) (hx : x ∈ S) (hs : x ∈ e.source)
    (eq : (gg.inChart e).mat =ᶠ[𝓝 (e x)] model) :
    SimilarAt (h.inChart e).mat model (e x) := by
  have hx' : e.symm (e x) ∈ S := by rwa [e.left_inv hs]
  have dif {k : Lor N} (hk : k.Regular 2 S) : DifferentiableAt ℝ (k.inChart e).mat (e x) :=
    (Mfd.isMetricAt_flat_iff.mp ((hk.inChartOn (he.of_le (by decide))).isMetricAt
      ⟨e.map_source hs, hx'⟩)).contDiffAt.differentiableAt (by decide)
  refine ⟨dif ho.reg, (dif ho.phys).congr_of_eventuallyEq eq.symm, ?_⟩
  filter_upwards [eq, (e.continuousAt_symm (e.map_source hs)).eventually
    (ho.reg.isOpen.eventually_mem hx')] with y eqy hy
  rw [← eqy]
  exact ho.scaled_chart y hy

lemma nullArc [Lor.GeoCore] [CurvatureAPI]
    (hr : Run h e r a b) (hn : ∀ s ∈ Icc a b, h.normSq (r s) = 0)
    (mem : ∀ s ∈ Icc a b, (r s).base ∈ S)
    (eq : ∀ s ∈ Icc a b, (gg.inChart e).mat (e (r s).base) = model (e (r s).base))
    (germ : ∀ s ∈ Ioo a b, (gg.inChart e).mat =ᶠ[𝓝 (e (r s).base)] model) :
    ∃ z, Sync h e r a b z ∧ NullArc model z (Icc (e (r a).base 0) (e (r b).base 0)) := by
  obtain ⟨z, hz, arc⟩ := hr.nullArc hn
  refine ⟨z, hz, arc.conformal ?_ ?_⟩
  · refine hz.along (P := fun y => Scaled ((h.inChart e).mat y) (model y)) ?_
    intro s hs
    rw [← eq s hs]
    exact ho.scaled_chart _ (by rw [e.left_inv (hr.src _ hs)]; exact mem _ hs)
  · refine hz.inside ?_
    intro s hs
    have hc := Ioo_subset_Icc_self hs
    exact ho.similar hr.chart (mem _ hc) (hr.src _ hc) (germ _ hs)

end Overlay

end
end Momentum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight
