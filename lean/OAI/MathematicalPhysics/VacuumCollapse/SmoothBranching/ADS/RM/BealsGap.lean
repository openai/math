module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Beals
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.GalaxyWindowScalar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Beals, part 3: off-diagonal smoothing

We finish the criterion and assemble `BealsAPI`. We've handled the
mesh near part via local probing and torus calculus. Here is the
complementary argument:

* A gap means an operator vanishes locally (kernel zero in a fixed
  neighborhood of the diagonal; defined without the need for a
  kernel).
* If a gap operator satisfies Touches, it is Smooth of every order.
  Indeed we show an L² bound from arbitrarily high order commutators,
  inserting chordal distance to a high power into the operator and
  estimating with an integrable weight. This self-improves to Smooth
  bounds, since both conditions are stable under composition with
  good differential operators and taking more commutators.
* Subtracting the mesh near part always gives a gap (for Ready operators).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Beals
open scoped Ultra.Auction

open Filter MeasureTheory
open scoped Topology ContDiff

variable {I J K : Type} {b c : Budget} {A : Hy ℝ} {m n : ℝ}

-- Uniform low-level assumptions as in Zone.

set_option linter.unusedSectionVars false

variable [BaseAPI] [RoughAPI] [LocalGeoAPI] [LocalSobAPI]
  [SymbolAlg] [TorAPI]
variable [Fintype I] [Fintype J] [Fintype K]

/-! ## Locality -/

section
variable [HPeriod] {T U : Hy (COp I J)}

theorem act_sum [UIdx] {α : Type} [Fintype α] (t : α → COp I J) (f) :
    act (∑ a, t a) f = ∑ a, act (t a) f := by
  rw [act_apply, MatOp.sum_ap, map_sum]
  rfl

/-- Never enlarges support. -/
def Local (T : Hy (COp I J)) :=
  ∀ f : Hy (ESU → Arr I), Regular f →
    Ev (∀ x, f =ᶠ[𝓝 x] (fun _ => 0) → act T f x = 0)

theorem Local.frame (i : Fin 4) : Local (frameOp (I := I) i) := by
  intro f hf
  filter_upwards [hf.frame i] with _ he x hx
  rw [he, Ederiv, frD_congr _ _ hx, frD_const]

theorem Local.scalar {a : Hy (ESU → ℂ)} (ha : Coeff b A a) :
    Local (scalarOp (I := I) a) := by
  intro f hf
  filter_upwards [hf.act_scalar (.of_coeff ha)] with _ he x hx
  simp [he, hx.self_of_nhds]

theorem Local.scalar_frame {a : Hy (ESU → ℂ)} (ha : Coeff b A a) (i : Fin 4) :
    Local (scalarOp (I := I) a ⊚ frameOp i) := by
  intro f hf
  have t := (Smooth.frameOp (I := I) (b := b) i).ready
  filter_upwards [hf.act_mul ha.smooth_scalarOp.ready t,
      (hf.acted t).act_scalar (.of_coeff ha), Local.frame i f hf] with _ e d g x hx
  simp [e, d, g x hx]

theorem Local.diff {v : Hy (ESU → V 4)} (hv : Coeff b A v) :
    Local (diffOp (I := I) v) := by
  intro f hf
  have h : Ev (∀ i x, f =ᶠ[𝓝 x] (fun _ => 0) →
      act (scalarOp (fun p => v p i) ⊚ frameOp i) f x = 0) :=
    eventually_all.mpr fun i => scalar_frame (hv.apply i).ofReal i f hf
  filter_upwards [h] with _ h x hx
  rw [diffOp_def, act_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => h i x hx

theorem Local.mom {v : Hy (ESU → V 4)} (hv : Coeff b A v) :
    Local (momOp (I := I) v) := by
  have h : Coeff b A (fun p => (vfDiv v p : ℂ) / 2) := by
    have g : Coeff b 1 (fun _ => (2 : ℂ)⁻¹) := Coeff.const (by aprice [])
    simpa only [div_eq_mul_inv, mul_one] using hv.div.ofReal.mul g
  intro f hf
  filter_upwards [Local.diff hv f hf, Local.scalar h f hf, hv.per, (Regular.of_coeff hv).cm_one]
    with _ t u p c x hx
  specialize t x hx
  specialize u x hx
  rw [act_apply] at t u
  rw [momOp_eq p c, act_apply, MatOp.smul_ap, MatOp.add_ap, map_smul, map_add,
    Pi.smul_apply, Pi.add_apply, t, u, add_zero, smul_zero]

/-! ## Gap -/

def Packed [UIdx] (r : ℝ) (x : ESU) (f : ESU → Arr I) :=
  ∀ y, r < cdist x y → f y = 0

theorem Packed.mono [UIdx] {r s : ℝ} {x} {f : ESU → Arr I} (h : Packed r x f)
    (le : r ≤ s) : Packed s x f :=
  fun y hy => h y (le.trans_lt hy)

theorem Packed.germ [UIdx] {r : ℝ} {x} {f : ESU → Arr I} (h : Packed r x f)
    {y} (hy : r < cdist x y) : f =ᶠ[𝓝 y] fun _ => 0 := by
  have c : Continuous (cdist x) := continuous_cdist.comp (continuous_const.prodMk continuous_id)
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds hy)] with t ht using h t ht

/-- Fixed-radius gap at the diagonal. -/
def Gap (T : Hy (COp I J)) :=
  ∃ r : ℝ, 0 < r ∧ ∀ f : Hy (ESU → Arr I), Regular f →
    Ev (∀ x, Packed r x f → act T f x = 0)

theorem Gap.sub (ht : Gap T) (hu : Gap U) : Gap (T - U) := by
  obtain ⟨r, hr, ht⟩ := ht
  obtain ⟨s, hs, hu⟩ := hu
  refine ⟨min r s, lt_min hr hs, fun f hf => ?_⟩
  filter_upwards [ht f hf, hu f hf] with _ ht hu x hx
  rw [act_sub, Pi.sub_apply, ht x (hx.mono (min_le_left ..)), hu x (hx.mono (min_le_right ..)),
    sub_zero]

theorem Gap.post {S : Hy (COp J K)} (ht : Gap T) (t : Ready Full Full T)
    (hs : Local S) (s : Ready Full Full S) : Gap (S ⊚ T) := by
  obtain ⟨r, hr, ht⟩ := ht
  refine ⟨r / 2, half_pos hr, fun f hf => ?_⟩
  filter_upwards [hf.act_mul s t, hs _ (hf.acted t), ht f hf] with _ e hs ht x hx
  rw [e]
  refine hs x ?_
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
  refine ht y fun z hz => hx z ?_
  rw [Metric.mem_ball] at hy
  linarith [cdist_le_dist y x, cdist_triangle y x z]

theorem Gap.pre {S : Hy (COp K I)} (ht : Gap T) (t : Ready Full Full T)
    (hs : Local S) (s : Ready Full Full S) : Gap (T ⊚ S) := by
  obtain ⟨r, hr, ht⟩ := ht
  refine ⟨r, hr, fun f hf => ?_⟩
  filter_upwards [hf.act_mul t s, ht _ (hf.acted s), hs f hf] with _ e ht hs x hx
  rw [e]
  exact ht x fun y hy => hs y (hx.germ hy)

/-- Candidates for the all-orders smoothing improvement. -/
structure Quick (b : Budget) (A : Hy ℝ) (T : Hy (COp I J)) : Prop where
  gap : Gap T
  touches : ∃ m, Touches b A m T

namespace Quick

theorem ready (h : Quick b A T) : Ready Full Full T :=
  let ⟨_, ht⟩ := h.touches; ht.readyB

theorem mono (h : Quick b A T) (le : b ≤ c) : Quick c A T :=
  let ⟨_, ht⟩ := h.touches; ⟨h.gap, _, ht.mono_budgetB le⟩

theorem post (h : Quick b A T) {S : Hy (COp J K)} (s : Smooth b 1 n S) (hs : Local S) :
    Quick b A (S ⊚ T) := by
  obtain ⟨m, ht⟩ := h.touches
  refine ⟨h.gap.post h.ready hs s.ready, n + m, ?_⟩
  simpa using s.touchesB.mulB ht

theorem pre (h : Quick b A T) {S : Hy (COp K I)} (s : Smooth b 1 n S) (hs : Local S) :
    Quick b A (T ⊚ S) := by
  obtain ⟨m, ht⟩ := h.touches
  refine ⟨h.gap.pre h.ready hs s.ready, m + n, ?_⟩
  simpa using ht.mulB s.touchesB

theorem sub (h : Quick b A T) (g : Quick b A U) : Quick b A (T - U) := by
  obtain ⟨m, ht⟩ := h.touches
  obtain ⟨n, hu⟩ := g.touches
  exact ⟨h.gap.sub g.gap, max m n, (ht.orderB (le_max_left ..)).subB (hu.orderB (le_max_right ..))⟩

/-- Commuting with the scalar/vector probes (including the large clock). -/
theorem step (h : Quick b A T) {g : Probe} (hg : g.Valid false b) : Quick b A (g.ad T) := by
  cases g with
  | scalar a =>
    change Coeff b 1 a at hg
    exact (h.post hg.smooth_scalarOp (.scalar hg)).sub (h.pre hg.smooth_scalarOp (.scalar hg))
  | vector v =>
    exact (h.post hg.1.smooth_momOp (.mom hg.1)).sub (h.pre hg.1.smooth_momOp (.mom hg.1))
  | clock d =>
    obtain ⟨m, ht⟩ := h.touches
    have c := coeff_clockFn (b := b) d
    refine ⟨(h.gap.post h.ready (.scalar c) c.smooth_scalarOp.ready).sub
      (h.gap.pre h.ready (.scalar c) c.smooth_scalarOp.ready), _, ht.adB (.clock d)⟩

end Quick
end

/-! ## Mesh remainder has a gap -/

theorem mesh_space : ∃ r, 0 < r ∧ ∀ [Period] (s : Patch) x, s.weight mesh x ≠ 0 →
    ∀ y, cdist x y ≤ r → s.weight meshCap y = 1 := by
  obtain ⟨r, hr, h⟩ := Patch.near_pt (a := 1 / 8) (b := 1 / 6) (by norm_num) (by norm_num)
  refine ⟨r, hr, fun s x hx y hy => ?_⟩
  rw [Patch.weight] at hx
  split at hx
  · rename_i v
    have g : ‖s.focus x‖ < 1 / 8 := lt_of_not_ge fun a => hx (mesh_eq_zero a)
    have d : cdist (s.pt (s.focus x)) y ≤ r := (cdist_triangle _ x y).trans (by
      rwa [s.pt_focus v, zero_add])
    obtain ⟨vy, hy⟩ := h s _ g.le y d
    rw [Patch.weight, ite_eq_left vy, meshCap_eq_one hy.le]
  · contradiction

section
variable [HPeriod] {d : Hy (V 4 → ℝ)} {T : Hy (COp I J)}

theorem ready_pad2 (s : Hy Patch) (hd : Bump b 1 d) : Ready Full Full (pad2 (I := I) s d) :=
  (hd.ready_pull s).dag.mul (hd.ready_pull s)

theorem act_pad2 (s : Hy Patch) (hd : Bump b 1 d) {f : Hy (ESU → Arr I)} (hf : Regular f) :
    Ev (act (pad2 s d) f = fun x => ((s.weight d x : ℂ) ^ 2) • f x) := by
  have c := hd.coeff_weight s
  filter_upwards [hd.cubeCut, hf.act_scalar (.of_coeff (c.mul c).ofReal)] with _ hd h
  rw [pad2, s.dag_pull hd hd, h]
  simp [sq]

theorem far_gap (t : Ready Full Full T) : Gap (T - meshNear T) := by
  obtain ⟨r, hr, space⟩ := mesh_space
  refine ⟨r, hr, fun f hf => ?_⟩
  have h : Ev (∀ s x, Packed r x f →
      act (pad2 s mesh ⊚ T ⊚ (1 - pad2 s meshCap)) f x = 0) := by
    refine ev_forall.mpr fun s => ?_
    have i := (Smooth.one (b := .base) (I := I)).ready.sub (ready_pad2 s (bump_meshCap .base))
    filter_upwards [hf.act_mul (ready_pad2 s (bump_mesh .base)) (t.mul i),
      act_pad2 s (bump_mesh .base) (hf.acted (t.mul i)), hf.act_mul t i,
      act_pad2 s (bump_meshCap .base) hf, hf.fn] with _ e o d a g x hx
    rw [e, o]; simp only [d]
    by_cases hw : s.weight mesh x = 0
    · simp [hw]
    have : act (1 - pad2 s meshCap) f = 0 := by
      rw [act_sub, a, act_apply, MatOp.one_ap, g, sub_eq_zero]
      funext y
      rcases le_or_gt (cdist x y) r with hy | hy
      · simp [space s x hw y hy]
      · simp [hx y hy]
    simp [this]
  filter_upwards [far (.inl t), h] with _ e g x hx
  rw [e, act_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => g _ x hx

theorem far_quick (ht : Touches b A m T) : Quick b A (T - meshNear T) :=
  ⟨far_gap ht.readyB, m, ht.subB (near (nearby ht)).touchesB⟩

end

/-! ## Chordal distance -/

section
variable [HPeriod]

def Axis.delta [UIdx] (a : Axis) (x y : ESU) := a.fn x - a.fn y

def Axis.bar : Axis → Axis
  | .coord i => .coord i
  | .clock d => .clock (!d)

theorem Axis.delta_conj [UIdx] (a : Axis) (x y : ESU) :
    conj (a.delta x y) = a.bar.delta x y := by
  cases a <;> simp [delta, fn, bar, conj_clockFn]

def ax : Option (Fin 4) → Axis
  | some i => .coord i
  | none => .clock true

section
variable [UIdx]

/-- Squared chordal distance. -/
def L (x y : ESU) : ℝ :=
  ∑ i, ‖(ax i).delta x y‖ ^ 2

theorem L_formula (x y : ESU) :
    (L x y : ℂ) = ∑ i, (ax i).delta x y * (ax i).bar.delta x y := by
  simp [L, ← Axis.delta_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem arc_chord (x y : ESU) :
    arc x.1 y.1 ≤ 2 * ‖(ax none).delta x y‖ := by
  have h := tchar_add 1 (x.1 - y.1) y.1
  rw [sub_add_cancel] at h
  have e : (ax none).delta x y =
      (tchar 1 (x.1 - y.1) - 1) * Period.rad * tchar 1 y.1 := by
    simp [ax, Axis.delta, Axis.fn, clockFn, h]; ring
  simp [e, abs_of_pos Period.rad_pos]
  simpa only [arc, sub_zero] using (WindowScalar.chord (x.1 - y.1)).1

theorem L_lower (x y : ESU) : (cdist x y) ^ 2 ≤ 4 * L x y := by
  have h0 : 0 ≤ L x y := by unfold L; positivity
  have h (i) : ‖(ax i).delta x y‖ ≤ √(L x y) :=
    (Real.le_sqrt (norm_nonneg _) h0).mpr
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖(ax j).delta x y‖) (Finset.mem_univ i))
  have g : cdist x y ≤ 2 * √(L x y) := by
    refine max_le ((arc_chord ..).trans (by linarith [h none])) ?_
    refine le_trans (b := √(L x y)) ?_ (by linarith [Real.sqrt_nonneg (L x y)])
    rw [Subtype.dist_eq, dist_eq_norm_sub, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have a := h (some i)
    rw [ax, Axis.delta, Axis.fn, ← Complex.ofReal_sub, Complex.norm_real] at a
    exact a
  exact (pow_le_pow_left₀ (cdist_nonneg ..) g 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt h0]; ring)

end

/-! ## Pulling distance powers through -/

namespace Regular

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Hy (ESU → E)}

theorem post (hf : Regular f) {v : E → F} (hv : ContDiff ℝ ∞ v) :
    Regular (fun y => v (f y)) where
  per := by
    filter_upwards [hf.per] with _ h p using congrArg v (h p)
  cm k := by
    filter_upwards [hf.cm k] with _ h
    exact h.postcomp (hv.of_le (by exact_mod_cast le_top (a := (k : ℕ∞))))

theorem sub (hf : Regular f) (hg : Regular g) : Regular (f - g) where
  per := by
    filter_upwards [hf.per, hg.per] with _ h g p using by simp only [Pi.sub_apply, h p, g p]
  cm k := by
    filter_upwards [hf.cm k, hg.cm k] with _ h g using h.sub g

theorem sum {ι : Type} [Fintype ι] {u : Hy (ι → ESU → E)} (h : ∀ i, Regular (u i)) :
    Regular (fun y => ∑ i, u i y) where
  per := by
    have g : Ev (∀ i, Per (u i)) := eventually_all.mpr fun i => (h i).per
    filter_upwards [g] with _ g p using Finset.sum_congr rfl (fun i _ => g i p)
  cm k := by
    have g : Ev (∀ i, Cm ESU k (u i)) := eventually_all.mpr fun i => (h i).cm k
    filter_upwards [g] with _ g using Cm.sum (fun i _ => g i)

end

theorem delta (a : Axis) (x : Hy ESU) : Regular (a.delta x) :=
  let ⟨_, c⟩ := a.coeff
  (const (a.fn x)).sub (.of_coeff c)

theorem chord (x : Hy ESU) : Regular (L x) := by
  have c : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change ContDiff ℝ ∞ (fun z => Complex.reCLM z * Complex.reCLM z +
      Complex.imCLM z * Complex.imCLM z)
    fun_prop
  exact sum (fun i => (delta (ax i) x).post c)

theorem pull_delta {T : Hy (COp I J)} {f : Hy (ESU → Arr I)}
    (hf : Regular f) (t : Ready Full Full T) (a : Axis) (x : Hy ESU) :
    Ev (act T (fun y => a.delta x y • f y) x = act (a.touch.ad T) f x) := by
  filter_upwards [hf.axis_ad t a] with _ h
  rw [h]
  simp [Axis.delta, sub_smul, ← Pi.sub_def, ← Pi.smul_def]

end Regular

variable {T : Hy (COp I J)} {f : Hy (ESU → Arr I)}

def double [UIdx] (T : COp I J) (a : Axis) :=
  a.bar.touch.ad (a.touch.ad T)

theorem touches_double (ht : Touches b A m T) (a : Axis) :
    Touches b A (m - 2) (double T a) := by
  rw [show m - 2 = m - 1 - 1 by ring]
  simpa [double, a.gain, a.bar.gain] using (ht.adB a.touch).adB a.bar.touch

theorem pull_chord (hf : Regular f) (ht : Touches b A m T) (x : Hy ESU) :
    Ev (act T (fun y => (L x y : ℂ) • f y) x = ∑ i, act (double T (ax i)) f x) := by
  let g : Hy (Axis → ESU → Arr I) :=
    fun a y => a.delta x y • a.bar.delta x y • f y
  have h (a : Axis) : Ev (act T (g a) x = act (double T a) f x) := by
    filter_upwards [((Regular.delta a.bar x).smul hf).pull_delta ht.readyB a x,
      hf.pull_delta (ht.adB a.touch).readyB a.bar x] with _ e d using e.trans d
  have s : Ev (∀ i, act T (g (ax i)) x = act (double T (ax i)) f x) :=
    eventually_all.mpr fun i => h _
  filter_upwards [s] with _ s
  have e : (fun y => (L x y : ℂ) • f y) = ∑ i, g (ax i) := by
    funext y
    simp only [L_formula, Finset.sum_smul, mul_smul, Finset.sum_apply, g]
  simp only [e, map_sum, Finset.sum_apply, s]

def vanish [UIdx] (n : ℕ) (x : ESU) (f : ESU → Arr I) (y : ESU) : Arr I :=
  (L x y : ℂ) ^ n • f y

theorem Regular.vanish (hf : Regular f) (n : ℕ) (x : Hy ESU) : Regular (vanish n x f) :=
  ((Regular.chord x).post (show ContDiff ℝ ∞ (fun r => Complex.ofRealCLM r ^ n) by fun_prop)).smul hf

theorem cost_sum {ι E : Type} [NormedAddCommGroup E] {s : Finset ι} {u : Hy (ι → E)}
    (h : ∀ i, ‖u i‖ ≲[b] A) : ‖∑ i ∈ s, u i‖ ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; aprice []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have e : Ev (‖u i + ∑ j ∈ s, u j‖ ≤ ‖u i‖ + ‖∑ j ∈ s, u j‖) := .of_forall (norm_add_le ..)
    aprice [ih, h i, e]

/-- Pointwise bound after inserting a power of L at input.
Pull enough squared distance powers through using two commutators for each,
landing at orders low enough for ordinary Sobolev embedding from L². -/
theorem vanish_est (hf : Regular f) (ht : Touches b A m T) (x : Hy ESU)
    (n : ℕ) (hn : m - 2 * n ≤ -3) :
    ‖act T (vanish n x f) x‖ ≲[b] A * wnorm 1 (coeff f) := by
  induction n generalizing m (@T) with
  | zero =>
    have g : OBall b 1 (coeff f) (wnorm 1 (coeff f)) :=
      RBall.iff.mpr ⟨hf.full.l2, by aprice []⟩
    have o : OMB b 1 (full 3) T A := by
      simpa using ht.shiftB.omb (show 3 + m ≤ 0 by push_cast at hn; linarith)
    obtain ⟨fits, w⟩ := RBall.iff.mp (o.ap g)
    have h : Ev (‖act T (vanish 0 x f) x‖ ≤ 16 * wnorm (full 3) (T (coeff f))) := by
      filter_upwards [fits] with _ f'
      have : vanish 0 x f = f := by funext y; simp [vanish]
      rw [this]; exact norm_toFn_le f' x
    aprice [h, w]
  | succ n ih =>
    have g := cost_sum (s := Finset.univ)
      (fun i => ih (touches_double ht (ax i)) (by push_cast at hn; linarith))
    have h : Ev (act T (vanish (n + 1) x f) x = ∑ i, act (double T (ax i)) (vanish n x f) x) := by
      filter_upwards [pull_chord (hf.vanish n x) ht x] with _ e
      rw [← e]
      have : vanish (n + 1) x f = fun y => (L x y : ℂ) • vanish n x f y := by
        funext y
        rw [vanish, pow_succ', vanish, mul_smul]
      rw [this]
    have h' : Ev (‖act T (vanish (n + 1) x f) x‖ =
        ‖∑ i, act (double T (ax i)) (vanish n x f) x‖) := h.mono fun e => congrArg norm e
    aprice [h', g]

end

/-! ## A weight with bounded mass -/

def mass := area3.real Set.univ * ∫ t : ℝ, (1 + t ^ 2)⁻¹

section
variable [Period]

def wt (s : ℝ) := (1 + arc s 0 ^ 2)⁻¹

def weight (x y : ESU) := wt (x.1 - y.1)

theorem weight_nonneg (x y) : 0 ≤ weight x y := by
  unfold weight wt
  positivity

theorem weight_le_one (x y) : weight x y ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem weight_cont : Continuous (fun p : ESU × ESU => weight p.1 p.2) := by
  have c : Continuous wt := (continuous_const.add
    ((WindowScalar.continuous_arc 0).pow 2)).inv₀ (fun s => by dsimp; positivity)
  exact c.comp (continuous_fst.fst.sub continuous_snd.fst)

open Period in
theorem weight_mass (y : ESU) : (∫ x, weight x y ∂cylVol) ≤ mass := by
  have p : Function.Periodic wt len :=
    fun s => congrArg (fun t => (1 + t ^ 2)⁻¹) (arc_periodic_left 0 s)
  unfold cylVol weight mass
  rw [integral_fun_fst (fun s => wt (s - y.1)), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [timeVol, ← intervalIntegral.integral_of_le len_pos.le,
    intervalIntegral.integral_comp_sub_right, show len - y.1 = 0 - y.1 + len by ring,
    p.intervalIntegral_add_eq _ (-(len / 2)), show -(len / 2) + len = len / 2 by ring,
    intervalIntegral.integral_of_le (by linarith [len_pos]), integral_Ioc_eq_integral_Ioo]
  have h : Set.EqOn wt (fun t => (1 + t ^ 2)⁻¹) (Set.Ioo (-(len / 2)) (len / 2)) :=
    fun t ht => by rw [wt, arc, sub_zero, fold_self (abs_lt.mpr ht), sq_abs]
  rw [setIntegral_congr_fun measurableSet_Ioo h]
  exact setIntegral_le_integral integrable_inv_one_add_sq
    (.of_forall fun s => by dsimp; positivity)

end

/-! ## Dividing by the chord

We use smooth division to get rid of the inserted powers in
`vanish_est`. For the operator gap r we construct a scalar function D
such that D(L) inverts L^n from distance r onwards. So we can write
an input as L^n times the thinned input (multiply by D(L)), plus a
term supported in the gap (`Divider.packed`).

Moreover D(L)² is bounded by constant times our integrable weight
(`Divider.bound`).
-/

structure Divider (r : ℝ) (n : ℕ) where
  D : ℝ → ℝ
  cd : ContDiff ℝ ∞ D
  cancel (t : ℝ) : r ^ 2 / 4 ≤ t → t ^ n * D t = 1
  C : ℝ
  decay (t : ℝ) : 0 ≤ t → D t ^ 2 * (1 + 4 * t) ≤ C

theorem divider {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) : Nonempty (Divider r n) := by
  let a := r ^ 2 / 8
  have ha : 0 < a := by unfold a; positivity
  let f (t : ℝ) := Real.smoothTransition ((t - a) / a) / t ^ n
  have cancel (t : ℝ) (ht : r ^ 2 / 4 ≤ t) : t ^ n * f t = 1 := by
    have : 1 ≤ (t - a) / a := (le_div_iff₀ ha).mpr (by unfold a; linarith)
    have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
    unfold f
    rw [Real.smoothTransition.one_of_one_le this, mul_one_div_cancel (by positivity)]
  have cd : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    rcases lt_or_ge t a with h | h
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with s hs
      unfold f
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) ha.le), zero_div]
    · have : 0 < t := ha.trans_le h
      have g : ContDiff ℝ ∞ (fun s => Real.smoothTransition ((s - a) / a)) :=
        Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
      exact g.contDiffAt.div (contDiffAt_id.pow n) (pow_ne_zero _ this.ne')
  have c : Continuous (fun t => f t ^ 2 * (1 + 4 * t)) :=
    (cd.continuous.pow _).mul (by fun_prop)
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := 0) (b := max 1 (r ^ 2 / 4))).bddAbove_image c.continuousOn
  refine ⟨⟨f, cd, cancel, max C 5, fun t ht => ?_⟩⟩
  rcases le_total t (max 1 (r ^ 2 / 4)) with h | h
  · exact le_max_of_le_left (hc ⟨t, ⟨ht, h⟩, rfl⟩)
  apply le_max_of_le_right
  obtain ⟨h1, h2⟩ := max_le_iff.mp h
  have : t ≤ (t ^ n) ^ 2 := by rw [← pow_mul]; exact le_self_pow₀ h1 (by omega)
  calc
    f t ^ 2 * (1 + 4 * t) ≤ f t ^ 2 * (5 * (t ^ n) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 5 * (t ^ n * f t) ^ 2 := by ring
    _ = _ := by rw [cancel t h2]; ring

namespace Divider

variable [HPeriod] {r : ℝ} {n : ℕ} (d : Divider r n)

def thin [UIdx] (x : ESU) (f : ESU → Arr I) (y : ESU) : Arr I :=
  (d.D (L x y) : ℂ) • f y

theorem regular (x : Hy ESU) {f : Hy (ESU → Arr I)} (hf : Regular f) : Regular (d.thin x f) :=
  ((Regular.chord x).post (Complex.ofRealCLM.contDiff.comp d.cd)).smul hf

theorem packed [UIdx] (hr : 0 < r) (x : ESU) (f : ESU → Arr I) :
    Packed r x (f - vanish n x (d.thin x f)) := by
  intro y hy
  have h : r ^ 2 / 4 ≤ L x y := by nlinarith [L_lower x y]
  have e : (L x y : ℂ) ^ n * d.D (L x y) = 1 := by exact_mod_cast d.cancel _ h
  rw [Pi.sub_apply, vanish, thin, smul_smul, e, one_smul, sub_self]

theorem bound [UIdx] (x y : ESU) :
    d.D (L x y) ^ 2 ≤ d.C * weight x y := by
  have a := L_lower x y
  have h : arc (x.1 - y.1) 0 ^ 2 ≤ 4 * L x y := by
    refine le_trans (pow_le_pow_left₀ (arc_nonneg ..) ?_ 2) a
    simpa [arc] using (show arc x.1 y.1 ≤ cdist x y from le_max_left ..)
  rw [weight, wt, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans
    (d.decay _ (by nlinarith))

end Divider

/-! ## Integrated estimate -/

def power (v : Arr I) := ∑ i, ‖v i‖ ^ 2

theorem power_nonneg (v : Arr I) : 0 ≤ power v := by unfold power; positivity

theorem power_le (v : Arr I) : power v ≤ Fintype.card I * ‖v‖ ^ 2 := by
  simpa [power] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2)

theorem power_mul (a : ℝ) (v : Arr I) : power ((a : ℂ) • v) = a ^ 2 * power v := by
  simp [power, mul_pow, Finset.mul_sum]

section
variable [Period] {f : ESU → Arr I} {g : ESU → Arr J}

def haze (f : ESU → Arr I) (x : ESU) :=
  ∫ y, weight x y * power (f y) ∂cylVol

theorem haze_nonneg (f : ESU → Arr I) (x : ESU) : 0 ≤ haze f x :=
  integral_nonneg fun _ => mul_nonneg (weight_nonneg ..) (power_nonneg _)

theorem power_cont (hf : Continuous f) : Continuous (fun y => power (f y)) := by
  unfold power
  fun_prop

theorem power_int (hf : Continuous f) : Integrable (fun y => power (f y)) cylVol :=
  memLp_one_iff_integrable.mp (memLp_cylVol (power_cont hf))

theorem haze_est (hf : Continuous f) :
    Integrable (haze f) cylVol ∧ (∫ x, haze f x ∂cylVol) ≤ mass * wnorm 1 (coeff f) ^ 2 := by
  have hi : Integrable (Function.uncurry fun x y => weight x y * power (f y))
      (cylVol.prod cylVol) := by
    refine ((power_int hf).comp_snd cylVol).mono'
      (weight_cont.mul ((power_cont hf).comp continuous_snd)).aestronglyMeasurable
      (.of_forall fun p => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (weight_nonneg ..) (power_nonneg _))]
    exact mul_le_of_le_one_left (power_nonneg _) (weight_le_one ..)
  refine ⟨hi.integral_prod_left, ?_⟩
  unfold haze
  rw [integral_integral_swap hi, wnorm_coeff_sq (memLp_cylVol hf), ← integral_const_mul]
  refine integral_mono hi.integral_prod_right ((power_int hf).const_mul _) (fun y => ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (weight_mass y) (power_nonneg _)

theorem through_haze (hf : Continuous f) (hg : Continuous g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, power (g x) ≤ c * haze f x) :
    wnorm 1 (coeff g) ^ 2 ≤ c * (mass * wnorm 1 (coeff f) ^ 2) := by
  obtain ⟨hi, le⟩ := haze_est hf
  rw [wnorm_coeff_sq (memLp_cylVol hg)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le hc)
  rw [← integral_const_mul]
  exact integral_mono (power_int hg) (hi.const_mul _) h

end

section
variable [HPeriod]

theorem Divider.thin_bound {r : ℝ} {n : ℕ} (d : Divider r n)
    {f : Hy (ESU → Arr I)} (hf : Regular f) (x : Hy ESU) :
    Ev (wnorm 1 (coeff (d.thin x f)) ^ 2 ≤ d.C * haze f x) := by
  filter_upwards [hf.cont, (d.regular x hf).cont] with _ cf cv
  have c : Continuous (fun y => weight x y * power (f y)) :=
    (weight_cont.comp (continuous_const.prodMk continuous_id)).mul (power_cont cf)
  rw [wnorm_coeff_sq (memLp_cylVol cv), haze, ← integral_const_mul]
  refine integral_mono (power_int cv)
    ((memLp_one_iff_integrable.mp (memLp_cylVol c)).const_mul _) (fun y => ?_)
  change power (d.thin x f y) ≤ _
  rw [Divider.thin, power_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (d.bound x y) (power_nonneg _)

namespace Quick

variable {T : Hy (COp I J)} {f : Hy (ESU → Arr I)}

/-- Main estimate. For Quick operators the output power is controlled
by the input power integrated against the weight ("haze"). This
weight is simply (1+arc²)⁻¹ with arc the temporal distance from the
output point; it allows us to obtain an L² bound without any cost in
the volume of the cylinder. -/
theorem pointwise (h : Quick b A T) (hf : Regular f) (x : Hy ESU) :
    power (act T f x) ≲[b] A ^ 2 * haze f x := by
  obtain ⟨r, hr, gap⟩ := h.gap
  obtain ⟨m, ht⟩ := h.touches
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((m + 3) / 2))
  obtain ⟨h1, hn⟩ := max_lt_iff.mp hn
  obtain ⟨d⟩ := divider hr (n := n) (by exact_mod_cast h1.le)
  have v := d.regular x hf
  have g := vanish_est v ht x n (by linarith)
  have s : Ev (0 ≤ power (act T f x) ∧ power (act T f x) ≤
      Fintype.card J * ‖act T (vanish n x (d.thin x f)) x‖ ^ 2) := by
    filter_upwards [gap _ (hf.sub (v.vanish n x))] with _ e
    specialize e x (d.packed hr x f)
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at e
    rw [← e]
    exact ⟨power_nonneg _, power_le _⟩
  aprice [s, g, d.thin_bound hf x]

theorem l2_cost (h : Quick b A T) (hf : Regular f) :
    wnorm 1 (coeff (act T f)) ≲[b] A * wnorm 1 (coeff f) := by
  obtain ⟨C, ok, pos, hh⟩ := b.uniform (fun _ => True)
    (fun x => power (act T f x)) (fun x => A ^ 2 * haze f x) (fun x _ => h.pointwise hf x)
  have e : Ev (wnorm 1 (coeff (act T f)) ^ 2 ≤ C * A ^ 2 * (mass * wnorm 1 (coeff f) ^ 2)) := by
    filter_upwards [hf.cont, (hf.acted h.ready).cont, pos, hh] with _ cf cg hp hh
    refine through_haze cf cg (by positivity) (fun x => ?_)
    specialize hh x trivial
    rw [abs_of_nonneg (power_nonneg _),
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (haze_nonneg ..)), ← mul_assoc] at hh
    exact hh
  aprice [ok, e]

theorem l2 (h : Quick b A T) : OMB b 1 1 T A := by
  refine RMB.of_test (fun u hu hb => ?_)
  have full := Full.of_fin hu
  refine RBall.iff.mpr ⟨(h.ready.ap full).l2, ?_⟩
  have hf := Regular.to_fn full
  have g : Ev (wnorm 1 (coeff (act T (toFn u))) = wnorm 1 (T u) ∧
      wnorm 1 (coeff (toFn u)) = wnorm 1 u) := by
    filter_upwards [hf.coeff_act h.ready, full.l2] with _ e f
    rw [e, coeff_toFn f]; exact ⟨rfl, rfl⟩
  have ub : OBall b 1 u 1 := .of_ball hb
  aprice [h.l2_cost hf, g, (RBall.iff.mp ub).2]

/-! ## From L² to all orders

Run derivatives on the output (likewise on the adjoint output)
and use Quick stability. This gives all Sobolev estimates and thus
the desired Smooth improvement.
-/

theorem raise {r s : ℝ} (t : Ready Full Full T)
    (h : OMB b (full s) (full r) T A)
    (f : ∀ i, OMB b (full s) (full r) (frameOp i ⊚ T) A) :
    OMB b (full s) (full (r + 1)) T A := by
  refine RMB.of_test (fun u hu hb => ?_)
  refine Zone.energy_step ?_ fun i => ?_
  · simpa using h.ap (.of_ball hb)
  · simpa [Touch.op] using ((f i).ap (.of_ball hb)).congr
      ((Touch.frame i).readyB.mul_ap t (Full.of_fin hu))

theorem outNat (h : Quick b A T) (n : ℕ) :
    OMB b (full 0) (full n) T A := by
  induction n generalizing (@T) with
  | zero => simpa using h.l2
  | succ n ih =>
    rw [Nat.cast_succ]
    exact raise h.ready (ih h) (fun i => ih (h.post (Smooth.frameOp i) (.frame i)))

theorem dagNat (h : Quick b A T) (m n : ℕ) :
    OMB b (full (-n)) (full m) T† A := by
  induction m generalizing (@T) with
  | zero => simpa using (h.outNat n).dag
  | succ m ih =>
    rw [Nat.cast_succ]
    refine raise h.ready.dag (ih h) (fun i => ?_)
    simpa [MatOp.dag_mul, dag_frameOp, MatOp.neg_mul] using
      (ih (h.pre (Smooth.frameOp i) (.frame i))).neg

theorem omb (h : Quick b A T) (s r : ℝ) : OMB b (full s) (full r) T A := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-s)
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have o : OMB b (full (-m)) (full n) T A := by simpa using (h.dagNat m n).dag
  exact o.wmono_ev (.of_forall (Lane.F.wt_mono (by linarith)))
    (.of_forall (Lane.F.wt_mono hn.le))

theorem smooth (h : Quick b A T) (m : ℝ) : Smooth b A m T :=
  Adic.of_stable (fun c _ => Quick c A)
    (fun _ _ _ g => ⟨fun _ => g.omb _ _⟩)
    (fun _ _ _ g _ v => g.step v)
    (fun le => h.mono le)

end Quick

/-! ## Conclusion -/

theorem finish {T : Hy (COp I J)} (h : Touches b A m T) (hp : Nearby b A n T) :
    Smooth b A n T := by
  simpa using ((far_quick h).smooth n).add (near hp)

end

end Beals

public theorem beals_provider [BaseAPI] [RoughAPI] [LocalGeoAPI] [LocalSobAPI]
    [SymbolAlg] [TorAPI] : BealsAPI where
  of_touches h := Beals.finish h (Beals.nearby h)
  touches := Smooth.touchesB
  probe h _ hd := Beals.probe h.touchesB hd
  pull_eq h _ _ hd he := Beals.pull_identity (fun _ u => (h.ready.ap u).l2) hd he
  pullSym h _ _ hd he := Beals.pulled h.touchesB hd he
  smooth_implant h _ _ hd he := Beals.implant h hd he
  smooth_mesh_implant := Beals.mesh_implant
  of_local := Beals.of_local
  sub_meshNear h := (Beals.far_quick h.touchesB).smooth
  lower_probe h := Beals.finish h.touchesB
  full_plane := Beals.full_plane
  fn_plane := Beals.fn_plane

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.beals_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
