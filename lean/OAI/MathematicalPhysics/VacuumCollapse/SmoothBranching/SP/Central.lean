module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP.Euclidean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP.UltraNSP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Stationary phase at a centered critical point

Fixed-dimensional leading term with power-saving error, including
mixed cube differences.

* `Central`: phase hypotheses. Region Ω containing a neighborhood of
  zero at budget scale. Normalized `Center` at zero, quantitative gradient
  lower bound, jets bounded in cube norm on Ω.
* `Central.stationary`: error bound; `Central.osci_bound`; `Central.fre_bound`,
  `Central.fre_inv_bound`. Finite order sufficient: `order`, linear in cube
  dimension + integration dimension.
* `Good.contDiffAt_fre` (even for variation out of symmetric matrices);
  `Good.fre_re_im` in one dimension.

Proof. Use zoom x=t y where t=K⁻¹ᐟ². Insert a compact cutoff m(y), one
on a sufficiently large compact set and with derivatives controlled up to
the required order, which is possible by sufficient dilation. By the
two iterated limits proved in `SP.Euclidean` we need only bound a difference
of `J` between t and smaller t with cutoff fixed. Bound the t-derivative
using nonstationary phase (`scaled_bound`): on the rescaled patch the slope
controls ‖y‖; the phase grows at most quadratically, so its exponential
at most like power 2×cube_dim in cube norm. Jets of the driving amplitude
grow at most cubically, thanks to third-order cancellation in the Euler
defect. For a bound on the Fresnel factor itself we can similarly choose
a cutoff and then t so small the cutoff is inside the rescaled patch;
use just the scaled integral estimate.

This proof works even for hyperfinite cube dimension and needs budget
closure under powering by this dimension but no standardness assumptions.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open Ultra Micro Filter Topology Metric MeasureTheory

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "X" => (ι → ℝ)

namespace Zoom
open SmoothBranching.Extensions

/-! ## Witness from the two limits -/

structure Cut (k : ℕ) (m : X → ℂ) : Prop where
  compact : HasCompactSupport m
  cd : ContDiff ℝ k m
  bound : ∀ l : List ι, l.length ≤ k → ∀ y, ‖pds l m y‖ ≤ 1

open scoped _root_.ContDiff

omit [DecidableEq ι] in
private theorem bump {s : Set X} (hs : s ∈ 𝓝 (0:X)) :
    ∃ f : X → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ s ∧
      (∀ y, ‖f y‖ ≤ 1) ∧ (∀ᶠ y in 𝓝 (0:X), f y = 1) := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp hs
  let c : ContDiffBump (0:X) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have ht : tsupport (fun y => (c y : ℂ)) ⊆ closedBall (0:X) r := by
    rw [show closedBall (0:X) r = tsupport c from c.tsupport_eq.symm]
    exact closure_mono fun _ hx he => hx (by simp [he])
  refine ⟨fun y => c y, Complex.ofRealCLM.contDiff.comp c.contDiff,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ht, ht.trans h, ?_, ?_⟩
  · intro y
    rw [Complex.norm_real, Real.norm_of_nonneg c.nonneg]
    exact c.le_one
  · filter_upwards [c.eventuallyEq_one] with y (hy : c y = 1)
    simp [hy]

private theorem le_inf (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  (WithTop.coe_natCast k).symm.trans_le (WithTop.coe_le_coe.mpr le_top)

private theorem ds_axes (l : List ι) (f : X → ℂ) : Ds axes l f = pds l f := Ds_coord l f

private theorem eventually_cut (k : ℕ) {f : X → ℂ}
    (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hb : ∀ y, ‖f y‖ ≤ 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Cut k (fun y => f (r • y)) := by
  choose C hC using fun (l : List ι) =>
    (hasCompactSupport_pds hs l).exists_bound_of_continuous
      (hc.pds (m := 0) l (by rw [zero_add]; exact le_inf _)).continuous
  obtain ⟨A, hA⟩ := ((List.finite_length_le ι k).image C).bddAbove
  have hj (z : X) : QJet (Box.unit ∅) axes k 1 z f A :=
    ⟨zero_le_one, fun _ _ => (hc.of_le (le_inf k)).contDiffAt, fun l hl => by
      rw [Box.N_const, ds_axes, one_pow, one_mul]
      exact (hC l z).trans (hA ⟨l, hl, rfl⟩)⟩
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r * A < 1 :=
    (continuousAt_id.mul continuousAt_const).continuousWithinAt
      (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds zero_lt_one), hr] with r (hr : 0 < r) hr' hh
  refine ⟨hs.comp_homeomorph (.smulOfNeZero r hr.ne'),
    (hc.of_le (le_inf k)).comp (contDiff_id.const_smul r), ?_⟩
  intro l hl y
  cases l with
  | nil => exact hb _
  | cons i l =>
    have ht := ((hj (r • y)).scale (x := y) (t := r)).bound (i :: l) hl
    rw [Box.N_const, ds_axes, List.length_cons, Real.norm_of_nonneg hr.le, pow_succ] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr.le
      (pow_le_one₀ hr.le hr')) (hj y).nonneg).trans hh.le)

omit [DecidableEq ι] in
private theorem shrink {s : Set X} (hs : IsCompact s) {p : X → Prop}
    (hp : ∀ᶠ x in 𝓝 (0:X), p x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ s, p (r • x) := by
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hp
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖r‖ * R < ε :=
    (continuousAt_id.norm.mul continuousAt_const).continuousWithinAt
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [hr] with r hr x hx
  apply h
  rw [dist_zero_right, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg r)).trans_lt hr

private theorem half_witness {f : ℝ → ℝ} {a : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) (hp : ∀ t, 0 ≤ f t) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a ≤ 2 * f t := by
  rcases le_or_gt a 0 with h|h
  · exact .of_forall fun t => h.trans (mul_nonneg zero_le_two (hp t))
  filter_upwards [hf.eventually (lt_mem_nhds (half_lt_self h))] with t (ht : a/2 < f t)
  exact ((div_lt_iff₀' zero_lt_two).mp ht).le

section

variable {b : Box} {φ : Cu ((ι → ℝ) → ℝ)} {H : Cu (Matrix ι ι ℝ)}
  {a : Cu ((ι → ℝ) → E)}

structure Regular (φ : X → ℝ) (a : X → E) : Prop where
  amp : ContDiff ℝ 1 a
  compact : HasCompactSupport a
  phase : ∀ z ∈ tsupport a, ContDiffAt ℝ 1 φ z

structure RegularCenter (φ : X → ℝ) (H : Matrix ι ι ℝ) : Prop where
  cd : ContDiffAt ℝ 2 φ 0
  center : Center φ H
  good : Good H

private theorem witness [CompleteSpace E] (u : Cu E) (k : ℕ)
    (hc : b.At (RegularCenter φ H)) (ha : b.At (Regular φ a))
    {s : Set X} (hs : IsCompact s) :
    ∃ m : X → ℂ, Cut k m ∧ (∀ y ∈ s, m y = 1) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        b.N (fre H • a 0 - u) ≤ 4 * b.N (J m φ a t - u) := by
  obtain ⟨f, hf, hfs, -, hb, hf0⟩ := bump (ι := ι) Filter.univ_mem
  let M (r : ℝ) (y : X) := f (r • y)
  have hlim : Tendsto (fun r => b.N (quadratic (M r) H (a 0) - u))
      (𝓝[>] 0) (𝓝 (b.N (fre H • a 0 - u))) := by
    refine b.tendsto_N ?_
    intro _ hi
    exact (tendstoQuad (hc hi).good (hf.of_le (le_inf _)) hfs
      hf0.self_of_nhds _).sub_const u
  obtain ⟨r, hr, hm, h1⟩ := ((half_witness hlim (fun _ => b.N_nonneg _)).and
    ((eventually_cut k hf hfs hb).and (shrink hs hf0))).exists
  refine ⟨M r, hm, h1, ?_⟩
  have ht : Tendsto (fun t => b.N (J (M r) φ a t - u))
      (𝓝[>] 0) (𝓝 (b.N (quadratic (M r) H (a 0) - u))) := by
    refine b.tendsto_N ?_
    intro _ hi
    exact (tendsto (ha hi).amp.continuous (ha hi).compact (ha hi).phase
      hm.cd.continuous hm.compact (hc hi).cd (hc hi).center).sub_const u
  filter_upwards [half_witness ht (fun _ => b.N_nonneg _)] with t ht
  rw [show (4:ℝ) = 2 * 2 by norm_num, mul_assoc]
  exact hr.trans (mul_le_mul_of_nonneg_left ht zero_le_two)

omit [NormedSpace ℂ E] in
private theorem flip_gap (u v : Cu E) :
    b.N (u - v) = b.N (v - u) := by
  rw [← b.N_neg (u-v)]
  simp only [neg_sub]

private theorem error_witness [CompleteSpace E] (k : ℕ)
    (hc : b.At (RegularCenter φ H)) (ha : b.At (Regular φ a))
    (T K : ℝ) (hT : 0 < T) (hK : K = (T^2)⁻¹) :
    ∃ (m : X → ℂ) (t : ℝ), Cut k m ∧ 0 < t ∧ t ≤ T ∧
      b.N (osci K φ a - fre H • a 0) ≤ 4 * b.N (J m φ a T - J m φ a t) := by
  let s (z : Finset ℕ) := (fun y : X => T⁻¹ • y) '' tsupport (vertex z a)
  have hs : IsCompact (⋃ z ∈ b.axes.powerset, s z) := by
    apply b.axes.powerset.isCompact_biUnion
    intro z hz
    exact (ha.vertex (Finset.mem_powerset.mp hz)).compact.image
      (by fun_prop)
  obtain ⟨m, hm, h1, hw⟩ := witness (osci K φ a) k hc ha hs
  have he : b.At (osci K φ a = J m φ a T) := by
    intro _ hi
    refine osci_eq hT hK (fun y hy => h1 y ?_)
    exact Set.mem_iUnion₂.mpr ⟨bits, Finset.mem_powerset.mpr hi,
      T • y, hy, inv_smul_smul₀ hT.ne' _⟩
  obtain ⟨t, hw, ht, htT⟩ := (hw.and (Ioc_mem_nhdsGT hT)).exists
  refine ⟨m, t, hm, ht, htT, ?_⟩
  rw [flip_gap, flip_gap (J m φ a T)]
  exact hw.trans (le_of_eq (congrArg _ (b.N_congr (fun _ hi => congrArg _ (he hi)))))

end

/-- Scaled integral with arbitrary amplitude in scaled variables. -/
def scaled (t : ℝ) (φ : X → ℝ) (g : X → E) : E :=
  weight ι 1 • ∫ y, cis (phase t φ y) • g y

private theorem fre_witness {b : Box} {φ : Cu (X → ℝ)} {H : Cu (Matrix ι ι ℝ)}
    (k : ℕ) (hc : b.At (RegularCenter φ H))
    {Ω : Set X} (ho : Ω ∈ 𝓝 (0:X))
    (hp : ∀ y ∈ Ω, b.At (ContDiffAt ℝ 1 φ y)) :
    ∃ (m : X → ℂ) (t : ℝ), Cut k m ∧ 0 < t ∧ t ≤ 1 ∧
      (∀ y ∈ tsupport m, t • y ∈ Ω) ∧ b.N (fre H) ≤ 4 * b.N (scaled t φ m) := by
  obtain ⟨a, ca, sa, ha, -, ha0⟩ := bump ho
  have hr : b.At (Regular φ a) :=
    fun _ hi => ⟨ca.of_le (by simp), sa, fun _ hy => hp _ (ha hy) hi⟩
  obtain ⟨m, hm, -, hw⟩ := witness 0 k hc hr isCompact_empty
  have he := shrink hm.compact (ha0.and (show ∀ᶠ x in 𝓝 (0:X), x ∈ Ω from ho))
  obtain ⟨t, hw, he, ht, ht1⟩ :=
    (hw.and (he.and (Ioc_mem_nhdsGT zero_lt_one))).exists
  refine ⟨m, t, hm, ht, ht1, (fun y hy => (he y hy).2), ?_⟩
  have heq (ψ : X → ℝ) : J m ψ a t = scaled t ψ m := by
    unfold J scaled
    congr 2
    funext y
    by_cases hy : y ∈ tsupport m
    · rw [(he y hy).1, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  simpa only [ha0.self_of_nhds, heq, sub_zero, smul_eq_mul, mul_one] using hw

end Zoom

open Zoom

/-- Number of integrations by parts. -/
def steps (ι : Type) [Fintype ι] (b : Box) : ℕ :=
  (Fintype.card ι + 1) + 2 * b.dim + 3

/-- Derivative order required on the phase and amplitude. -/
def order (ι : Type) [Fintype ι] (b : Box) : ℕ := steps ι b + 1

/-- Phase hypotheses for centered stationary phase in a general cube.

On Ω (which need not itself be compact), we ask for budget-bounded
points, slope bounded below by distance from the origin at each vertex,
and regular jets through `order`. This type of hypothesis may be used
for many amplitudes whose supports lie in a common good patch. -/
structure Central (B : Budget) (b : Hy Box) (Ω : Hy (Set X))
    (φ : HC (X → ℝ)) (H : HC (Matrix ι ι ℝ)) : Prop where
  pow : B.PowClosed b.dim
  halo : ∀ z : Hy X, ‖z‖ ≺[B] 1 → Ev (z ∈ Ω)
  bd : ∀ z : Hy X, Ev (z ∈ Ω) → ‖z‖ ≲[B] 1
  center : Ev (b.At (Center φ H))
  good : Ev (b.At (Good H))
  jet : ∀ z : Hy X, Ev (z ∈ Ω) → QB B b axes (order ι b) z φ 1
  grad : ∀ z : Hy X, Ev (z ∈ Ω) → ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) →
    ‖z‖ ≲[B] vertex s ‖slopeVec axes φ z‖

variable {B : Budget} {b : Hy Box} {Ω : Hy (Set (ι → ℝ))}
  {φ : HC ((ι → ℝ) → ℝ)} {H : HC (Matrix ι ι ℝ)}
  {A : Hy ℝ} {a : HC ((ι → ℝ) → E)}

namespace Zoom

omit [DecidableEq ι] in
private theorem one_brk (y : Hy X) : 1 ≲[B] brk y :=
  .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk y))

omit [DecidableEq ι] in
private theorem norm_brk (y : Hy X) : ‖y‖ ≲[B] brk y :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk y))

omit [DecidableEq ι] in
private theorem brk_bound {y : Hy X} (h1 : 1 ≲[B] A) (h : ‖y‖ ≲[B] A) :
    brk y ≲[B] A :=
  .trans (.of_le (.of_forall (brk_pos _).le) (.of_forall (brk_le y)))
    (h1.add (.mul_left (.const _) h))

private structure SmallTime (t : Hy ℝ) : Prop where
  pos : Ev (0 < t)
  le : Ev (t ≤ 1)

private theorem SmallTime.bd {t : Hy ℝ} (h : SmallTime t) : t ≲[B] 1 :=
  .of_le (h.pos.mono fun ht => ht.le) h.le

private def zoom (m : ℕ) (t : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (y : X) : F :=
  ((t ^ m)⁻¹ : ℝ) • f (t • y)

end Zoom

namespace Central
open scoped FilterAll Ultra.Grow

variable (c : Central B b Ω φ H) {t : Hy ℝ}

include c

theorem pow_steps : B.PowClosed (steps ι b) :=
  (.add (.add (.const _) (.mul (.const _) c.pow)) (.const _))

theorem pow_order : B.PowClosed (order ι b) :=
  c.pow_steps.add (.const _)

theorem zero_mem : Ev ((0:X) ∈ Ω) :=
  c.halo 0 (by simp only [norm_zero]; ugrow [])

theorem nhds : Ev (Ω ∈ 𝓝 (0:X)) := by
  obtain ⟨r, hr, hr0⟩ := B.exists_eps
  have h : Ev (∀ z : X, ‖z‖ < r → z ∈ Ω) := by
    rw [ev_forall]
    intro z
    rw [ev_imp]
    intro hz
    exact c.halo z (fun h => hr (h.trans (.of_le (.of_forall (norm_nonneg _))
      (hz.mono fun ht => ht.le))))
  filter_upwards [hr0, h] with _ hr0 h
  exact Metric.mem_nhds_iff.mpr ⟨r, hr0, fun z hz => h z (mem_ball_zero_iff.mp hz)⟩

private theorem cd : Ev (∀ z ∈ Ω, b.At (ContDiffAt ℝ 3 φ z)) := by
  rw [ev_forall]
  intro z
  rw [ev_imp]
  intro hz
  filter_upwards [(c.jet z hz).cd] with _ h _ hi
  exact (h hi).of_le (by exact_mod_cast show 3 ≤ order ι b by unfold order steps; omega)

private theorem reg : Ev (b.At (RegularCenter φ H)) := by
  filter_upwards [c.cd, c.center, c.good, c.zero_mem] with _ cd hc hg hz _ hi
  exact ⟨(cd 0 hz hi).of_le (by decide), hc hi, hg hi⟩

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : HC ((ι → ℝ) → F)}

private theorem qb_zoom (ht : SmallTime t) {k : Hy ℕ} (m : ℕ)
    (hk : B.PowClosed (k+m))
    (h : ∀ z : Hy X, Ev (z ∈ Ω) → QB B b axes (k+m) z f A)
    (hv : Ev (b.At (Vanish m f)))
    {y : Hy X} (hy : Ev (t • y ∈ Ω)) :
    QB B b axes (k+m) y (zoom m t f) (brk y ^ m * A) := by
  have hz := QB.vanish_scale (hk.of_le (.of_forall (Nat.le_add_right ..))) ht.bd
    c.halo m h hv (one_brk y) y hy (norm_brk y)
  refine (hz.const_smul (c := (t ^ m)⁻¹) (.abs .rfl)).mono (.of_ev_eq ?_)
  filter_upwards [ht.pos] with _ ht
  rw [mul_pow, mul_assoc (t ^ m), inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]

private theorem qb_rad
    (h : ∀ z : Hy X, Ev (z ∈ Ω) → QB B b axes (order ι b) z f A) (z : Hy X)
    (hz : Ev (z ∈ Ω)) : QB B b axes (steps ι b) z (rad f) A := by
  have hz' : b.N z ≲[B] 1 := by simpa only [Box.N_const] using c.bd z hz
  unfold rad
  apply QB.sum
  intro i _
  have hr := (QB.coord hz' .rfl i).smul ((h z hz).step i) c.pow_steps
  simp only [one_mul] at hr
  exact hr

end

local notation "pre" => (Fintype.card ι + 1) + 2 * b.dim

private theorem qb_phase (ht : SmallTime t) {y : Hy X} (hy : Ev (t • y ∈ Ω)) :
    QB B b axes (order ι b) y (phase t φ) (brk y ^ 2) := by
  have hv : Ev (b.At (Vanish 2 φ)) := by
    filter_upwards [c.center] with _ hc _ hi
    exact ⟨(hc hi).val, fun i => ⟨(hc hi).grad i, fun _ => trivial⟩⟩
  have h := c.qb_zoom ht (k := pre+2) 2 c.pow_order c.jet hv hy
  simp only [mul_one] at h
  refine h.congr (.of_forall ?_)
  intro _ _ _
  exact .of_forall fun z => by simp [zoom, phase, div_eq_inv_mul]

private theorem qb_defect (z : Hy X) (hz : Ev (z ∈ Ω)) :
    QB B b axes (steps ι b) z (defect φ) 1 := by
  have hc : QB B b axes (steps ι b) z φ 1 :=
    (c.jet z hz).of_le (.of_forall (Nat.le_succ _))
  have h := hc.const_smul (K := ℝ) (c := 2) (.const _)
  simp only [mul_one] at h
  exact (c.qb_rad c.jet z hz).sub h

private theorem defect_v : Ev (b.At (Vanish 3 (defect φ))) := by
  filter_upwards [c.cd, c.center, c.good, c.zero_mem] with _ cd hc hg hz _ hi
  have h := defect_vanish (cd 0 hz hi) (hc hi) (hg hi).1
  exact ⟨h [] (by simp), fun i => ⟨h [i] (by simp), fun j => ⟨h [j, i] (by simp), fun _ => trivial⟩⟩⟩

omit c in
private theorem pd_phase {φ : X → ℝ} {t : ℝ} {y : X} (ht : 0 < t)
    (hc : ContDiffAt ℝ 1 φ (t • y)) (i : ι) :
    pd i (phase t φ) =ᶠ[𝓝 y] fun z => t⁻¹ * pd i φ (t • z) := by
  have he : phase t φ = fun z => ((t^2)⁻¹ : ℝ) • φ (t • z) := by
    funext; simp [phase, div_eq_inv_mul]
  filter_upwards [D_scale_eventually t hc (axes i)] with z
    (hz : pd i (fun z => φ (t • z)) z = t • pd i φ (t • z))
  rw [he, pd_fun_const_smul, hz, smul_eq_mul, smul_eq_mul, sq, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ ht.ne']

private theorem qb_pd (ht : SmallTime t) {y : Hy X} (hy : Ev (t • y ∈ Ω)) (i : ι) :
    QB B b axes (steps ι b) y (pd i (phase t φ)) (brk y) := by
  have hv : Ev (b.At (Vanish 1 (pd i φ))) := by
    filter_upwards [c.center] with _ hc _ hi
    exact ⟨(hc hi).grad i, fun _ => trivial⟩
  have h := c.qb_zoom ht (f := pd i φ) (k := pre+2) 1 c.pow_steps
    (fun z hz => (c.jet z hz).step i) hv hy
  simp only [pow_one, mul_one] at h
  refine h.congr ?_
  filter_upwards [ht.pos, c.cd, hy] with _ ht cd hy _ hi
  unfold zoom
  simpa only [pow_one, smul_eq_mul] using!
    (pd_phase ht ((cd _ hy hi).of_le (by decide)) i).symm

private theorem slope (ht : SmallTime t) {y : Hy X} (hy : Ev (t • y ∈ Ω)) :
    QSlope B b axes (steps ι b) y (phase t φ) (brk y) := by
  refine ⟨.of_forall (one_le_brk y), fun i => c.qb_pd ht hy i, ?_⟩
  have he : Ev (b.At (slopeVec axes (phase t φ) y = t⁻¹ • slopeVec axes φ (t • y))) := by
    filter_upwards [ht.pos, c.cd, hy] with _ ht cd hy _ hi
    exact funext fun i => (pd_phase ht ((cd _ hy hi).of_le (by decide)) i).eq_of_nhds
  intro s hs
  have hg := (.mul (.refl ‖t⁻¹‖) (c.grad _ hy s hs) : _ ≲[B] _)
  have yy : ‖y‖ ≲[B] vertex s ‖slopeVec axes (phase t φ) y‖ := by
    refine .trans (.of_ev_eq ?_) (hg.trans (.of_ev_eq ?_))
    · filter_upwards [ht.pos] with _ ht
      rw [← norm_smul, inv_smul_smul₀ ht.ne']
    · filter_upwards [he, hs] with _ he hs
      have h : vertex s (slopeVec axes (phase t φ) y) =
          t⁻¹ • vertex s (slopeVec axes φ (t • y)) := he.vertex hs
      exact (congrArg norm h |>.trans (norm_smul ..)).symm
  exact brk_bound (one_brk (vertex s (slopeVec axes (phase t φ) y)))
    (yy.trans (norm_brk (vertex s (slopeVec axes (phase t φ) y))))

private theorem qb_drive
    (ha : ∀ z : Hy X, Ev (z ∈ Ω) → QB B b axes (order ι b) z a A)
    (ht : SmallTime t) {y : Hy X} (hy : Ev (t • y ∈ Ω)) :
    QB B b axes (steps ι b) y (drive t φ a) (brk y ^ 3 * A) := by
  have h1 := c.qb_zoom ht (k := pre + 2) 1 c.pow_steps (c.qb_rad ha)
    (.of_forall (by intro _ _ _; exact ⟨by simp [rad], fun _ => trivial⟩)) hy
  have h2 := c.qb_zoom ht (k := pre) 3 c.pow_steps c.qb_defect c.defect_v hy
  simp only [mul_one] at h2
  have hs := ((ha _ hy).scale ht.bd c.pow_order).of_le
    (m := steps ι b) (.of_forall (Nat.le_succ _))
  have hi := hs.const_smul (c := Complex.I) (.const _)
  simp only [one_mul] at hi
  unfold drive
  unfold zoom at h1 h2
  simp only [pow_one] at h1
  simp only [div_eq_inv_mul]
  have hr := h2.smul hi c.pow_steps
  refine (h1.mono (.mul ?_ .rfl)).add hr
  exact .of_le (.of_forall (brk_pos _).le)
    (.of_forall (by intro _; simpa using pow_le_pow_right₀ (one_le_brk y) (by decide : 1 ≤ 3)))

private theorem envelope (ht : SmallTime t) {y : Hy X} (hy : Ev (t • y ∈ Ω)) (A : Hy ℝ) :
    (1 + b.osc (phase t φ y))^b.dim * ((brk y ^ 3 * A) / brk y ^ steps ι b)
      ≲[B] (brk y ^ (Fintype.card ι + 1))⁻¹ * A := by
  have h1 : 1 ≲[B] brk y ^ 2 := by simpa only [one_pow] using (one_brk (B := B) y).pow 2
  have ho : b.osc (phase t φ y) ≲[B] brk y ^ 2 :=
    .trans (.of_le (.of_forall (b.osc_nonneg _)) (.of_forall (b.osc_le_N _)))
      (c.qb_phase ht hy).value
  refine ((h1.add ho).pow_of_closed c.pow |>.mul .rfl).trans (.of_ev_eq (.of_forall ?_))
  intro _
  rw [steps, pow_add, pow_add, pow_mul, ← mul_div_assoc, ← mul_assoc]
  rw [mul_assoc (brk y ^ (Fintype.card ι + 1))]
  let q := (brk y ^ 2) ^ b.dim * brk y ^ 3
  have hq : q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (brk_pos y).ne')) (pow_ne_zero _ (brk_pos y).ne')
  rw [mul_comm _ q, mul_div_mul_left _ _ hq, div_eq_inv_mul]

private theorem scaled_bound {g : HC ((ι → ℝ) → E)}
    (ht : SmallTime t) (hs : Ev (b.At (HasCompactSupport g)))
    (hsΩ : Ev (b.At (tsupport g ⊆ (fun y => t • y) ⁻¹' Ω)))
    (h : ∀ y : Hy X, Ev (t • y ∈ Ω) → QB B b axes (steps ι b) y g (brk y ^ 3 * A)) :
    b.N (scaled t φ g) ≲[B] A := by
  unfold scaled
  simp only [Box.N_const_smul]
  refine .mul_left (.const _) ?_
  let D (y : X) := (brk y ^ (Fintype.card ι + 1))⁻¹
  have hD : Integrable D := integrable_brk_inv_pow (Nat.lt_succ_self _)
  refine (nsp (v := axes) c.pow_steps c.pow hs hsΩ (g := fun y => D y * A)
    (.of_forall (hD.mul_const _)) ?_ ?_).trans ?_
  · intro y hy
    simpa only [order, Nat.cast_add, Nat.cast_one] using (c.qb_phase ht hy).cd
  · intro y hy
    exact ⟨_, _, h y hy, c.slope ht hy, c.envelope ht hy A⟩
  · simp only [abs_mul, integral_mul_const]
    exact .mul_left (.const _) (.abs .rfl)

omit c in
private theorem qb_cut {m : Hy (X → ℂ)} {k : Hy ℕ} (hm : Ev (Cut k m)) (y : Hy X) :
    QB B b axes k y m 1 := by
  rw [qb_axes]
  refine ⟨filter_all _ => fun _ _ => (¡hm).cd.contDiffAt, ?_⟩
  intro l hl
  simp only [Box.N_const]
  exact .of_le (.of_forall (norm_nonneg _)) (filter_all _ => (¡hm).bound l ¡hl y)

theorem fre_bound : b.N (fre H) ≲[B] 1 := by
  have hw : Ev (∃ (m : X → ℂ) (t : ℝ), Cut (steps ι b) m ∧ 0 < t ∧ t ≤ 1 ∧
      (∀ y ∈ tsupport m, t • y ∈ Ω) ∧ b.N (fre H) ≤ 4 * b.N (scaled t φ m)) := by
    filter_upwards [c.reg, c.nhds, c.cd] with _ hc ho cd
    exact fre_witness _ hc ho (fun y hy _ hi => (cd y hy hi).of_le (by decide))
  obtain ⟨m, hw⟩ := ev_exists.mp hw
  obtain ⟨t, hw⟩ := ev_exists.mp hw
  rw [ev_and, ev_and, ev_and, ev_and] at hw
  obtain ⟨hm, ht, ht1, hs, h⟩ := hw
  refine .trans (.of_le (.of_forall (b.N_nonneg _)) h) (.mul_left (.const _) ?_)
  refine c.scaled_bound ⟨ht, ht1⟩
    (filter_all _ => fun _ _ => (¡hm).compact)
    (filter_all _ => fun _ _ y hy => (¡hs) y hy) ?_
  intro y _
  simp only [mul_one]
  exact (qb_cut hm y).mono (.of_le (.of_forall zero_le_one)
    (.of_forall (one_le_pow₀ (one_le_brk _))))

private theorem drive_bound {m : Hy (X → ℂ)}
    (ha : ∀ z : Hy X, Ev (z ∈ Ω) → QB B b axes (order ι b) z a A)
    (hs : Ev (b.At (tsupport a ⊆ Ω))) (hm : Ev (Cut (steps ι b) m))
    (ht : SmallTime t) :
    b.N (scaled t φ (fun y => m y • drive t φ a y)) ≲[B] A := by
  apply c.scaled_bound ht
  · filter_upwards [hm] with _ hm _ _
    exact hm.compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left ..)
  · filter_upwards [hs] with _ hs _ hi
    refine (tsupport_smul_subset_right ..).trans ?_
    refine Set.Subset.trans ?_ (Set.preimage_mono (hs hi))
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (by fun_prop))
    intro y hy
    exact of_not_not (fun he => hy (drive_zero he))
  · intro y hy
    simpa only [one_mul] using (qb_cut hm y).smul (c.qb_drive ha ht hy) c.pow_steps

private theorem gap {m : Hy (X → ℂ)} {l r : Hy ℝ}
    (ha : ∀ z : Hy X, Ev (z ∈ Ω) → QB B b axes (order ι b) z a A)
    (hs : Ev (b.At (tsupport a ⊆ Ω))) (hm : Ev (Cut (steps ι b) m))
    (hc : Ev (b.At (Regular φ a)))
    (hl : Ev (0 < l)) (hlr : Ev (l ≤ r)) (hr : Ev (r ≤ 1)) :
    b.N (J m φ a r - J m φ a l) ≲[B] A * r := by
  refine (N_gap_bound (f := J m φ a) (A := A)
    (f' := fun t => scaled t φ (fun y => m y • drive t φ a y)) hlr ?_ ?_).trans ?_
  · filter_upwards [hl, hm, hc] with _ hl hm hc t ht _ hi
    exact hasDerivAt (hc hi).amp (hc hi).phase hm.cd.continuous hm.compact (hl.trans_le ht.1)
  · intro t ht
    exact c.drive_bound ha hs hm
      ⟨filter_all _ => lt_of_lt_of_le ¡hl (¡ht).1, filter_all _ => le_trans (¡ht).2 ¡hr⟩
  · exact .mul .rfl (.of_le (by ugrow [hlr]) (by ugrow [hl]))

/-- Leading stationary phase estimate with power-saving remainder, uniform
even under mixed difference cubes. -/
theorem stationary [CompleteSpace E]
    {K : Hy ℝ} (hK : Ev (1 ≤ K))
    (hc : Ev (b.At (HasCompactSupport a)))
    (hs : Ev (b.At (tsupport a ⊆ Ω)))
    (ha : ∀ z : Hy X, Ev (z ∈ Ω) → QB B b axes (order ι b) z a A) :
    b.N (osci K φ a - fre H • a 0) ≲[B] A / √K := by
  have hr : Ev (b.At (Regular φ a)) := by
    have cd : Ev (∀ z ∈ Ω, b.At (ContDiffAt ℝ (order ι b) a z)) := by
      rw [ev_forall]
      intro z
      rw [ev_imp]
      exact fun hz => (ha z hz).cd
    filter_upwards [hs, hc, cd, c.cd] with _ hs hc cd cp _ hi
    refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_), hc hi,
      fun z hz => (cp z (hs hi hz) hi).of_le (by decide)⟩
    by_cases hz : z ∈ tsupport a
    · exact (cd z (hs hi hz) hi).of_le
        (by exact_mod_cast show 1 ≤ order ι b from Nat.succ_pos _)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  let T : Hy ℝ := (√K)⁻¹
  have hw : Ev (∃ (m : X → ℂ) (t : ℝ), Cut (steps ι b) m ∧ 0 < t ∧ t ≤ T ∧
      b.N (osci K φ a - fre H • a 0) ≤ 4 * b.N (J m φ a T - J m φ a t)) := by
    filter_upwards [hK, c.reg, hr] with _ hK hc hr
    have hk := zero_lt_one.trans_le hK
    exact error_witness _ hc hr (√K)⁻¹ K (by positivity)
      (by rw [inv_pow, Real.sq_sqrt hk.le, inv_inv])
  obtain ⟨m, hw⟩ := ev_exists.mp hw
  obtain ⟨t, hw⟩ := ev_exists.mp hw
  rw [ev_and, ev_and, ev_and] at hw
  obtain ⟨hm, ht, htT, hw⟩ := hw
  simp only [div_eq_mul_inv]
  refine .trans (.of_le (.of_forall (b.N_nonneg _)) hw)
    (.mul_left (.const _) (c.gap ha hs hm hr ht htT ?_))
  filter_upwards [hK] with _ hK
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hK)

theorem osci_bound [CompleteSpace E]
    {K : Hy ℝ} (hK : Ev (1 ≤ K))
    (hc : Ev (b.At (HasCompactSupport a)))
    (hs : Ev (b.At (tsupport a ⊆ Ω)))
    (ha : ∀ z : Hy X, Ev (z ∈ Ω) → QB B b axes (order ι b) z a A) :
    b.N (osci K φ a) ≲[B] A := by
  have h1 := (c.stationary hK hc hs ha).trans (show A / √K ≲[B] A by ugrow [hK])
  have h2 : b.N (fre H • a 0) ≲[B] A :=
    .trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_smul_le ..)))
      (c.fre_bound.mul_left (ha 0 c.zero_mem).value)
  refine .trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall ?_)) (h1.add h2)
  intro _
  simpa only [sub_add_cancel] using b.N_add_le (osci K φ a - fre H • a 0) (fre H • a 0)

theorem entry_bound (i j : ι) : b.N (H i j) ≲[B] 1 := by
  have h := (qb_axes.mp (c.jet 0 c.zero_mem)).2 [j,i]
    (.of_forall (by intro _; simp only [List.length_cons, List.length_nil]; unfold order steps; omega))
  refine .trans (.of_ev_eq ?_) h
  filter_upwards [c.center] with _ hc
  exact b.N_congr fun _ hi => ((hc hi).hessian i j).symm

theorem det_bound : b.N H.det ≲[B] 1 := by
  have h (σ : Equiv.Perm ι) (s : Finset ι) : b.N (∏ i ∈ s, H (σ i) i) ≲[B] 1 := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Box.N_const, norm_one] using
        (Budget.Bound.refl (b := B) 1)
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact .trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_mul_le ..)))
        ((c.entry_bound ..).mul_left ih)
  simp only [Matrix.det_apply']
  generalize (Finset.univ : Finset (Equiv.Perm ι)) = s
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Box.N_const]
    exact .const _
  | @insert σ s hs ih =>
    simp only [Finset.sum_insert hs]
    refine .trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_add_le ..))) (.add ?_ ih)
    refine .trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_mul_le ..)))
      (.mul_left ?_ (h σ _))
    simp only [Box.N_const]
    exact .const _

end Central

theorem Good.fre_inv {H : Matrix ι ι ℝ} (h : Good H) :
    (fre H)⁻¹ = H.det • ((Complex.I ^ Fintype.card ι)⁻¹ * fre H) := by
  rw [Complex.real_smul]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_left_comm, mul_left_comm (fre H), ← sq, h.fre_sq, ← mul_div_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_div]
  exact mul_inv_cancel₀ (by exact_mod_cast h.2)

theorem Central.fre_inv_bound (c : Central B b Ω φ H) : b.N ((fre H)⁻¹) ≲[B] 1 := by
  let q := (Complex.I ^ Fintype.card ι)⁻¹
  have h : b.N (q • fre H) ≲[B] 1 := by
    simp only [Box.N_const_smul]
    exact .mul_left (.const _) c.fre_bound
  have g : b.N (H.det • (q • fre H)) ≲[B] 1 :=
    .trans (.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_smul_le ..)))
      (c.det_bound.mul_left h)
  refine .trans (.of_ev_eq ?_) g
  filter_upwards [c.good] with _ hc
  exact b.N_congr fun _ hi => (hc hi).fre_inv

/-! ## Smooth dependence of the leading factor and scalar identity -/

section Smooth

open Complex
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : F → Matrix ι ι ℂ} {x : F}

private theorem cd_det (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => f y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (f y).det) x := by
  simp only [Matrix.det_apply']
  refine .sum fun σ _ => contDiffAt_const.mul ?_
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h _ _).mul ih

private theorem cd_inv (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => f y i j) x)
    (h0 : (f x).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ ∞ (fun y => (f y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((cd_det h).inv h0).mul (cd_det ?_)
  intro u v
  simp only [Matrix.updateRow_apply]
  by_cases hh : u = j
  · simp only [ite_eq_left hh]; exact contDiffAt_const
  · simp only [ite_eq_right hh]; exact h u v

private theorem cd_res {t : F → ℝ} {g : F → Matrix ι ι ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (ht : ContDiffAt ℝ ∞ t x) (i j : ι) :
    ContDiffAt ℝ ∞ (fun y => res (g y) (t y) i j) x := by
  change ContDiffAt ℝ ∞ (fun y => (1 - (t y : ℂ)) * (1 : Matrix ι ι ℂ) i j +
    (-I * t y) * (g y i j : ℂ)) x
  have hu := ofRealCLM.contDiff.contDiffAt.comp x ht
  have hi : ContDiffAt ℝ ∞ (fun y => g y i j) x :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hg i) j
  exact ((contDiffAt_const.sub hu).mul contDiffAt_const).add
    ((contDiffAt_const.mul hu).mul (ofRealCLM.contDiff.contDiffAt.comp x hi))

theorem Good.contDiffAt_slope {H : Matrix ι ι ℝ} (g : Good H) {t : ℝ} (ht : t ≤ 1) :
    ContDiffAt ℝ ∞ (fun p : Matrix ι ι ℝ × ℝ => slope p.1 p.2) (H, t) := by
  simp only [slope, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  have h1 := cd_res (x := (H, t)) contDiffAt_fst contDiffAt_snd
  have h2 := cd_res (x := (H, t)) contDiffAt_fst (t := fun _ => 1) contDiffAt_const
  have hi := cd_inv (f := fun p : Matrix ι ι ℝ × ℝ => res p.1 p.2) (x := (H, t)) h1 (g.det_res_ne ht)
  refine .sum fun i _ => .sum fun j _ => ?_
  let v := (1 : Matrix ι ι ℂ) j i
  have hz : ContDiffAt ℝ ∞ (fun _ => v) (H, t) := contDiffAt_const
  exact without_expected_type (hi i j).mul ((h2 j i).sub hz)

theorem Good.contDiffAt_logFre {H : Matrix ι ι ℝ} (g : Good H) :
    ContDiffAt ℝ ∞ logFre H := by
  have h (M : Matrix ι ι ℝ) :
      logFre M = -(∫ t in Set.Icc (0 : ℝ) 1, slope M t) / 2 := by
    rw [logFre, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    rfl
  rw [funext h]
  have hi := contDiffAt_setIntegral_compact (μ := volume) (K := Set.Icc (0 : ℝ) 1) (f := slope)
    isCompact_Icc (fun t ht => g.contDiffAt_slope ht.2) (by decide)
  exact hi.neg.div_const _

theorem Good.contDiffAt_fre {H : Matrix ι ι ℝ} (g : Good H) :
    ContDiffAt ℝ ∞ fre H :=
  g.contDiffAt_logFre.cexp

theorem fre_ne_zero (H : Matrix ι ι ℝ) : fre H ≠ 0 := exp_ne_zero _

theorem Good.fre_re_im {H : Matrix ι ι ℝ} (g : Good H) (hn : Fintype.card ι = 1) :
    (fre H).re^2 = ‖fre H‖^2 / 2 ∧ (fre H).im^2 = ‖fre H‖^2 / 2 := by
  have h0 : (fre H ^ 2).re = 0 := by
    rw [g.fre_sq, hn]
    simp
  rw [sq, mul_re, sub_eq_zero] at h0
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq, h0]
  constructor <;> ring

theorem Good.fre_re_im_ne_zero {H : Matrix ι ι ℝ} (g : Good H) (hn : Fintype.card ι = 1) :
    (fre H).re ≠ 0 ∧ (fre H).im ≠ 0 := by
  have h0 : ‖fre H‖^2 / 2 ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (fre_ne_zero H))) two_ne_zero
  obtain ⟨hr, hi⟩ := g.fre_re_im hn
  exact ⟨pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (hr.symm ▸ h0),
    pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp (hi.symm ▸ h0)⟩

end Smooth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP
