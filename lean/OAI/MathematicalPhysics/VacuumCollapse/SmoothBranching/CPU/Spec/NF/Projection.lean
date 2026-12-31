module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Test

/-!
# Projection estimates

Cn4–5. We first address the raw moment at each lens: how the NF
wire compiler's model of this step arises from the incident signal
with the focused phase (`Live.relaunch`).

Then we justify the projection to the next cut through a bridge.
This is a common estimate (gate or lens). The propagation integral
acts on a compact source and the NF counterpart acts on modeled moments.

* `Live.passage`: the NF message is given, extremely accurately,
  by a partial Taylor projection `synth` (frequency variable not yet
  expanded). Important for arbitrary exterior orders, where absolute
  Taylor accuracy would not suffice! We prove this with a frequency
  cutoff just wider than the band: on it the multiplier error is tiny
  with kernel tails; off it we can pay any exterior weight.
* `project`: the complete comparison, given this NF-side estimate
  plus physical-side bounds and accuracy of moments (allowing
  a discrepancy in source function as well).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.UPar

open Ultra Code Cal Param EAlg
open MeasureTheory Split Pulp
open scoped ContDiff Topology

/-! ## Spectral multipliers -/

section

variable [Scale] [Fact Scale.Ok] {a b : Hy ℝ} {f : Hy Spec1}

/-- Improving a spectral estimate on the band. -/
lemma in_band (hf : Band a f) (hb : Std YY b)
    (h : ∀ q : Hy ℝ, Cost e (q-1) → Cost b (f q)) : Band b f := by
  refine hf.price fun q => ?_
  by_cases m : q-1 ≲[sub] hh ^ e
  · exact h q (.of_real m)
  have := hf.tails q m _ (.const 0)
  simp only [pow_zero,mul_one] at this
  exact (Fact.out : Scale.Ok).negl_iff.mp this b hb

variable [Band.Laws]

omit [Fact Scale.Ok] in
lemma multiply (hf : Band a f) {m : Hy Spec1} (hb : Std YY b)
    (hm : Ev (Measurable m)) (bnd : ∀ q : Hy ℝ, Cost b (m q)) :
    Band (a+b) (m*f) := by
  refine hf.dominated hb ?_ ?_
  · obtain ⟨C,_,p,h⟩ := sub.uniform (fun _ => True) (fun q => ‖m q‖)
      (fun _ => hh ^ b) (fun q _ => bnd q)
    exact filter_all _ => by
      refine ⟨(¡hm).mul (¡hf.rapid).meas, ?_⟩
      intro n
      obtain ⟨D,g⟩ := (¡hf.rapid).decay n
      have c : 0 ≤ C * |hh ^ b| := mul_nonneg (¡p).le (abs_nonneg _)
      refine ⟨C * |hh ^ b| * D,fun q => ?_⟩
      rw [Pi.mul_apply,norm_mul,mul_assoc]
      exact mul_le_mul ((le_abs_self _).trans ((¡h) q trivial)) (g q) (by positivity) c
  · intro q
    simp only [Pi.mul_apply,norm_mul]
    exact ((bnd q).bound.mul .rfl).trans (.of_ev_eq (.of_forall (mul_comm ..)))

lemma offset_power (hf : Band a f) (ha : Std YY a)
    {j : Hy ℕ} (hj : Std YY j) : Band a ((arg - 1) ^ j * f) := by
  have lo : hh ^ e ≲[sub] 1 :=
    ((ExactCost.base _).cost.mono (by upar)).real_one
  change Band _ ((fun q : ℝ => (q:ℂ)-1)^j*f)
  simpa only [div_one,Complex.ofReal_sub,Complex.ofReal_one] using hf.mul_offset_pow ha lo hj

end

/-! ## A one-variable Taylor bound -/

open Set

def patchSum (f : Spec1) (x : ℝ) (N : ℕ) (y : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, ((x-y:ℝ) : ℂ)^j * (j.factorial : ℂ)⁻¹ * iteratedDeriv j f y

private lemma patchSum_deriv {f : Spec1} (hf : ContDiff ℝ ∞ f)
    (x y : ℝ) (n : ℕ) :
    HasDerivAt (patchSum f x (n+1))
      (((x-y:ℝ) : ℂ)^n * (n.factorial : ℂ)⁻¹ * iteratedDeriv (n+1) f y) y := by
  have d (j) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f y) y := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv _ (by exact_mod_cast WithTop.coe_lt_top j) y).hasDerivAt
  have dy : HasDerivAt (fun z => ((x-z:ℝ) : ℂ)) (-1) y := by
    simpa  using
      Complex.ofRealCLM.hasDerivAt.const_sub (x:ℂ)
  induction n with
  | zero => unfold patchSum; simpa using d 0
  | succ n ih =>
    unfold patchSum
    simp only [Finset.sum_range_succ (n := n+1)]
    convert! ih.add (((dy.pow (n+1)).mul_const ((n+1).factorial : ℂ)⁻¹).mul (d (n+1))) using 1
    have ne : ((n+1:ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, Pi.pow_apply]
    simp only [Nat.add_sub_cancel]
    linear_combination
      (↑(x-y:ℝ) ^ n * (n.factorial:ℂ)⁻¹ * iteratedDeriv (n+1) f y) *
      mul_inv_cancel₀ ne

lemma patch_error {f : Spec1} (hf : ContDiff ℝ ∞ f) (x y : ℝ) (N : ℕ) :
    ∃ z ∈ uIcc y x, ‖f x - patchSum f x N y‖ ≤ |x-y|^N * ‖iteratedDeriv N f z‖ := by
  cases N with
  | zero => exact ⟨x,right_mem_uIcc,by simp [patchSum]⟩
  | succ n =>
    have c := hf.continuous_iteratedDeriv (n+1)
      (by exact_mod_cast (le_top : ((n+1 : ℕ):ℕ∞) ≤ ⊤))
    obtain ⟨z,hz,b⟩ := (isCompact_uIcc (a := y) (b := x)).exists_isMaxOn
      ⟨_,right_mem_uIcc⟩ c.norm.continuousOn
    have h : f x = patchSum f x (n+1) x := by simp [patchSum, Finset.sum_range_succ']
    refine ⟨z,hz,?_⟩
    rw [h, pow_succ', mul_assoc, mul_comm |x-y|]
    refine (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (patchSum_deriv hf x t n).hasDerivWithinAt) ?_ left_mem_uIcc right_mem_uIcc
    intro t ht
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul ?_ (b ht) (norm_nonneg _) (by positivity)
    rw [norm_inv,Complex.norm_natCast]
    exact (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n))).trans
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_right_of_mem_uIcc ht) n)

section
variable [Scale] [Fact Scale.Ok]

lemma patch_cost {f : Hy Spec1} (hf : Ev (ContDiff ℝ ∞ f))
    {a b x y : Hy ℝ} (h : Cost a (x-y)) {N : Hy ℕ} (hN : Std YY N)
    (d : ∀ z : Hy ℝ, Ev (z ∈ uIcc y x) → Cost b (iteratedDeriv N f z)) :
    Cost (a*N+b) (f x - patchSum f x N y) := by
  obtain ⟨z,hz⟩ := ev_exists.mp (hf.mono fun hf => patch_error hf x y N)
  exact ((h.abs.pow hN).mul (d z hz.left).norm).of_le hz.right

lemma powMon_cost {ι : Type*} [Fintype ι] {x : Hy (ι → ℝ)} {a : Hy ℝ} (h : Cost a x)
    {s : Hy (Multiset ι)} (hs : Std YY s) :
    Cost (a*s.card) (Taylor.powMon s x) :=
  (h.norm.pow (hs.map Multiset.card)).of_le (.of_forall (by
    intro
    exact Taylor.norm_powMon_le ..))

/-! ## Relaunch at an ideal lens -/

omit [Scale] [Fact Scale.Ok] in
structure Iris {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  near : ∀ᶠ y in 𝓝 0, χ y = 1

namespace Iris
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : E → ℝ} (h : Iris χ)
include h

omit [Fact Scale.Ok] in
lemma cost (y : Hy E) : Cost 0 (χ y) := by
  obtain ⟨C,b⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  exact (Cost.const C).of_le (.of_forall (b _))

omit [Fact Scale.Ok] in
lemma supp {a r : Hy ℝ} (hr : ExactCost a r) {y : Hy E} (hy : Ev (χ (r⁻¹ • y) ≠ 0)) :
    Cost a y := by
  obtain ⟨C,b⟩ := (IsCompact.isBounded h.compact).exists_norm_le
  exact (hr.cost.smul_right ((Cost.const C).of_le
    (hy.mono fun t => b _ (subset_tsupport _ t)))).congr
      (hr.pos.mono fun t => smul_inv_smul₀ t.ne' y)

end Iris

omit [Fact Scale.Ok] in
lemma cis_cost (x : Hy ℝ) : Cost 0 (Micro.cis x) :=
  (Cost.const (1:ℝ)).of_le (.of_forall (by intro; simp [Micro.cis,Complex.norm_exp]))

variable [Built] [Device]

namespace Gearing

variable {k : Hy Key} (g : Gearing k)
include g

theorem spot_size : ExactCost (0.2*ι) (k.h ^ (0.2*ι)) :=
  raised g.h (by upar)

theorem spin {χ : V 2 → ℝ} (hc : Iris χ) (r : Hy Reel) (n : Hy ℕ)
    {x : Hy Mono} (hx : Std YY x) (u q : Hy ℝ) :
    Cost (-2*ι) (k.spin r χ n x u q) := by
  have e := g.valid.mono fun v => v.spin_eq r hc.smooth.continuous hc.compact n x u q
  by_cases t : Ev (0 ∈ x)
  · exact Cost.of_zero (filter_all _ => by rw [¡e, ite_eq_left ¡t])
  refine Cost.of_eq (x := Pulp.spin χ (k.lens n) (r.tilt n) (sides x) k.h u q) ?_
    (filter_all _ => by rw [¡e, ite_eq_right ¡(ev_not.mpr t)])
  unfold Pulp.spin
  let B : Set (V 2) := Metric.closedBall 0 1
  refine (raised g.h (by upar)).cost.ofReal.mul_right
    (Cost.integral (s := B) (.of_forall measure_closedBall_lt_top) ?_ ?_)
  · apply ev_forall.mpr
    intro y
    apply ev_imp.mpr
    intro hy
    have : Ev (χ ((k.h^(0.2*ι))⁻¹ • y) = 0) := by
      by_contra t
      have b := (hc.supp g.spot_size (ev_not.mpr t)).norm_lt (.const one_pos)
        (by upar) (by upar) (.const _)
      exact (ev_not.mp hy) (b.mono fun t => mem_closedBall_zero_iff.mpr t.le)
    exact filter_all _ => by simp [¡this]
  · intro y hy
    have c := (Cost.const (1:ℝ)).of_le (hy.mono mem_closedBall_zero_iff.mp)
    exact (Cost.const _).mul_left (((hc.cost _).ofReal.mul_left
      ((powMon_cost c (hx.map sides)).mono (by upar)).ofReal).mul_left
        (cis_cost _)).norm

theorem readLabel (n : Hy ℕ) {u : Hy ℝ}
    (b : Cost (8*σW) (k.readLabel n u)) : Cost (8*σW) u := by
  by_cases e : Ev (n = 70)
  · have s := unit_slope g.dil
    refine (((b.sub (g.shift.mono (by upar))).div s).mono (by upar)).congr ?_
    exact filter_all _ => by
      rw [Key.readLabel,ite_eq_left ¡e,add_sub_cancel_right,mul_div_cancel_left₀ _ (¡s.pos).ne']
  exact b.congr ((ev_not.mpr e).mono fun t => ite_eq_right t)

end Gearing

@[upar_def] def height : Hy ℝ := giant 2090

omit [Scale] [Fact Scale.Ok] [Built] [Device] in
lemma pulse_x {h L : ℝ} {f : Spec1} (hf : Pulse h L f) (w : 0 < h)
    (j : ℕ) : Pulse h L ((arg - 1)^j * f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, sub_eq_add_neg]
    simpa using (ih.arg_mul w).add (ih.smul (-1))

variable [SpecTheory] [Shapes] [Pulp] [PulpOK]

namespace Loaded

variable {k : Hy Key} {r : Hy Reel} (h : Loaded k r)
variable {n : Hy ℕ} (hn : Ev (n < k.last)) {x : Hy Mono} (hx : Std YY x)
include h hn hx

omit [Shapes] [PulpOK] [SpecTheory] hn in
theorem scale : Cost 0 (k.scale x) :=
  (raised h.h (by ustd [show Std YY ι from by upar,hx])).cost.ofReal.mono (by upar)

theorem raw_val {j : Hy ℕ} (hj : Std YY j) (u : Hy ℝ) :
    Cost 0 (k.rawVal r n x j u) := by
  refine (h.scale hx).mul_left ?_
  apply (Cost.of_real ((h.raw hn hx hj).weight
    ((std_apM _).map (2*·)) _)).of_le
  exact .of_forall (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (le_max_left ..)))

theorem flicker (u : Hy ℝ) {f : Hy Spec1} (hf : Band 0 f) :
    Band 0 (k.flicker r n x u * f) := by
  simp only [Key.flicker,Finset.sum_mul,smul_mul_assoc]
  have s : Std YY (Finset.range filmOrder) := by upar
  exact Band.sum (Cost.std (s.map (fun s => (s.card : ℝ)))).real_one fun j hj =>
    (offset_power hf (.const _) (s.of_mem_fs hj)).smul₀
      (h.raw_val hn hx (s.of_mem_fs hj) u).bound_one

theorem flicker_diff {χ : V 2 → ℝ} (hc : Iris χ)
    (u : Hy ℝ) {f : Hy Spec1} (hf : Band 0 f) :
    Band height ((k.spin r χ n x u - k.flicker r n x u) * f) := by
  have b := multiply hf (by upar)
    (h.valid.mono fun v => (v.continuous_spin r hc.smooth.continuous hc.compact n x u).measurable)
    (h.toGearing.spin hc _ _ hx _)
  refine in_band ((b.sub ((h.flicker hn hx u hf).mono (by upar))).congr
    (.of_forall (sub_mul ..).symm)) (by upar) fun q m => ?_
  simp only [Pi.mul_apply,Pi.sub_apply]
  refine Cost.mul_right ?_ ((hf.bound q))
  have c := Cost.of_bound (PulpOK.spin_series (n := filmOrder)
    (k.lens n) u Fact.out hc.smooth hc.compact hc.near (h.tilt hn)
    (hx.map sides) (by upar) (wave_cost h.h) m.real)
  have e := h.valid.mono fun v => v.spin_eq r hc.smooth.continuous hc.compact n x u q
  by_cases z : Ev (0 ∈ x)
  · exact Cost.diff_of_eq (filter_all _ => by rw [¡e,Key.flicker_eq]; simp [¡z])
  exact (c.mono (by upar)).congr
    (filter_all _ => by rw [¡e,Key.flicker_eq,ite_eq_right ¡(ev_not.mpr z),ite_eq_right ¡(ev_not.mpr z)])

theorem wide_tail {u : Hy ℝ} (hu : Cost (8*σW) u)
    {j : Hy ℕ} (hj : Std YY j) :
    Cost height (k.rawVal r n x j u - k.jetVal r n x j u) := by
  by_cases z : Ev (n ∈ k.train)
  · exact Cost.diff_of_eq (z.mono fun t => (ite_eq_left t).symm)
  have s : Std YY filmOrder := by upar
  have b := h.raw hn hx hj
  have d (w : Hy ℝ) : Cost 0 (iteratedDeriv filmOrder (k.raw r n x j).1 w) := by
    apply (Cost.of_real (b.deriv_weight ((std_apM _).map (2*·)) s w)).of_le
    exact .of_forall (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (le_max_left ..)))
  have g := patch_cost (b.fit.mono Fit.smooth)
    ((hu.div h.toGearing.wide).sub (Cost.zero (E := ℝ))) s (fun w _ => d w)
  exact ((h.scale hx).mul_left (g.mono (by upar))).congr
    (filter_all _ => by
      rw [Key.jetVal,ite_eq_right ¡(ev_not.mpr z),Key.rawVal,Key.lens,ite_eq_right ¡(ev_not.mpr z),mul_sub]
      simp only [Key.wcut,patchSum,sub_zero]
      rfl)

theorem gap {χ : V 2 → ℝ} (hc : Iris χ)
    (u : Hy ℝ) {f : Hy Spec1} (hf : Band 0 f)
    {L : Hy ℝ} (hl : Cost (8*σW) L) (p : Ev (Pulse k.h L f)) :
    Cost height (k.gap r χ n x u f) := by
  have s : Std YY (Finset.range filmOrder) := by upar
  refine Cost.add (Cost.of_bound ((h.flicker_diff hn hx hc u hf).syn_bound (by upar) _ _))
    (Cost.sum s fun j m => ?_)
  have hj := s.of_mem_fs m
  by_cases b : Ev (|k.readLabel n u| ≤ L)
  · exact (h.wide_tail hn hx (h.toGearing.readLabel _ (hl.of_le b)) hj).mul_right
      ((offset_power hf (.const _) hj).syn_bound (.const _) _ _)
  exact Cost.of_zero (filter_all _ => by
    rw [(pulse_x ¡p ¡h.h.pos j).supp ¡h.h.pos _ (lt_of_not_ge ¡(ev_not.mpr b)), mul_zero])

end Loaded

namespace Live

variable {k : Hy Key} {r : Hy Reel} {f : Hy (Fin 4 → Spec1)} (h : Live k r f)
include h

/-- High accuracy of modeled lens moment, enough to pay any of the
exterior weights from scratch. Uniformly in the label. -/
theorem relaunch {χ : V 2 → ℝ} (hc : Iris χ)
    {n : Hy ℕ} (hn : Ev (n < k.last)) {x : Hy Mono} (hx : Ev (x ∈ k.plan.xs))
    (i : Hy SymIx) (u : Hy ℝ) :
    Cost height (k.relaunch r f χ n x i u - k.feed r f (n+1) i x u) := by
  refine (Cost.sum (h.plan.map Pattern.xs) (f := fun b =>
    k.gap r χ n (x+b) u (k.track r f n b i)) (fun b hb => ?_)).of_eq
      (filter_all _ =>
        (¡h.valid).relaunch_gap r ¡h.rapid hc.smooth.continuous hc.compact
          ¡h.toLoaded.genuine ¡hn ¡hx i u)
  exact h.toLoaded.gap hn ((h.toReady.xs hx).map₂ (h.toReady.xs hb) (·+·)) hc u
    (h.track (hn.mono le_of_lt) hb i).1 (h.toGearing.radius f n)
    (filter_all _ => (¡h.valid).pulse_track r ¡h.rapid n ¡hb i)

omit [SpecTheory] [Shapes] [PulpOK] in
theorem feed_small (n : Hy ℕ) (x : Hy Mono) (i : Hy SymIx) (u : Hy ℝ)
    (ne : Ev (k.feed r f n i x u ≠ 0)) :
    Cost (8*σW) u :=
  (h.toGearing.radius f n).of_le
    (filter_all _ => le_of_not_gt fun lt =>
      (¡ne) (by rw [Key.feed, Pi.smul_apply, (¡(h.stage n)).time_supp _ _ lt, smul_zero]))

end Live

end

/-! ## Frequency kernels -/

variable [Scale]

lemma bounded_integral
    {Z : Type} [MeasureSpace Z] [NormedAddCommGroup Z] [BorelSpace Z] [ProperSpace Z]
    [IsFiniteMeasureOnCompacts (volume : Measure Z)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Z → E)} {a R : Hy ℝ} (r : Std YY R) (s : Ev (∀ z, R < ‖z‖ → f z = 0))
    (p : ∀ z : Hy Z, Cost a (f z)) : Cost a (∫ z, f z) :=
  Cost.integral (s := Metric.closedBall 0 R) (.of_forall measure_closedBall_lt_top)
    (s.mono fun t z hz => t z (lt_of_not_ge (hz ∘ mem_closedBall_zero_iff.mpr)))
    fun z _ => (Cost.std (r.map (fun b => (volume : Measure Z).real
      (Metric.closedBall 0 b)))).mul_left (p z).norm

lemma syn_bound {a R : Hy ℝ} {m : Hy Spec1} (r : Std YY R)
    (s : Ev (∀ q, R < |q| → m q = 0)) (c : Ev (Continuous m))
    (p : ∀ q : Hy ℝ, Cost a (m q)) (h u : Hy ℝ) : Cost a (syn h m u) :=
  (bounded_integral r (s.mono fun s q b => by rw [s q b,norm_zero]) fun q => (p q).norm).of_le
    (filter_all _ => norm_syn_le ((¡c).integrable_of_hasCompactSupport
      (compact_of_supp ¡s)) h u)

variable [Fact Scale.Ok]

/-- Smooth frequency multiplier with allowed derivative loss (taken
liberally here); derivative estimates on bounded q. -/
structure Tame (m : Hy Spec1) : Prop where
  smooth : Ev (ContDiff ℝ ∞ m)
  jet (q : Hy ℝ) (hq : Cost 0 q) (j : Hy ℕ) (hj : Std YY j) :
    Cost (-0.01*j) (iteratedDeriv j m q)

structure Filtered (m : Hy Spec1) : Prop extends Tame m where
  support : ∃ R : Hy ℝ, Std YY R ∧ Ev (∀ q, R < |q| → m q = 0)

variable {m : Hy Spec1}

omit [Fact Scale.Ok] in
lemma Filtered.compact (h : Filtered m) : Ev (HasCompactSupport m) :=
  let ⟨_,_,s⟩ := h.support
  s.mono compact_of_supp

omit [Scale] [Fact Scale.Ok] in
private lemma dBox {f : Spec1} {R : ℝ} (s : ∀ q, R < |q| → f q = 0)
    (j : ℕ) : ∀ q, R < |q| → iteratedDeriv j f q = 0 := by
  intro q h
  have n : f =ᶠ[𝓝 q] (0 : Spec1) :=
    ((isOpen_lt continuous_const continuous_abs).eventually_mem h).mono fun _ => s _
  rw [n.iteratedDeriv_eq]
  simp

omit [Fact Scale.Ok] in
lemma Filtered.derivative (h : Filtered m) (q : Hy ℝ) {j : Hy ℕ} (hj : Std YY j) :
    Cost (-0.01*j) (iteratedDeriv j m q) := by
  obtain ⟨R,r,s⟩ := h.support
  by_cases b : Ev (|q| ≤ R)
  · exact h.jet q ((Cost.std r).of_le b) j hj
  exact Cost.of_zero (filter_all _ => dBox ¡s j q (lt_of_not_ge ¡(ev_not.mpr b)))

variable {a : Hy ℝ}

omit [Fact Scale.Ok] in
lemma Filtered.syn (h : Filtered m) (p : ∀ q : Hy ℝ, Cost a (m q))
    (w u : Hy ℝ) : Cost a (Spec.syn w m u) :=
  let ⟨_,r,s⟩ := h.support
  syn_bound r s (h.smooth.mono ContDiff.continuous) p w u

omit [Scale] [Fact Scale.Ok] in
private lemma topOrder (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)

lemma Filtered.tail (h : Filtered m) {w u : Hy ℝ} (hw : ExactCost 1 w)
    (hu : ¬ Cost 0.6 u) : Cost height (Spec.syn w m u) := by
  let j : Hy ℕ := giant 2095
  have hj : Std YY j := by unfold j; upar
  obtain ⟨R,r,s⟩ := h.support
  have d := syn_bound r (s.mono fun t => dBox t j)
    (h.smooth.mono fun t => t.continuous_iteratedDeriv _ (topOrder j))
    (fun q => h.derivative q hj) w u
  let b : Hy ℝ := hh^(0.6 : ℝ)
  have hb : ExactCost 0.6 b := .base _
  have big : Ev (b ≤ |u|) := by
    by_contra t
    exact hu (hb.cost.of_le ((ev_not.mpr t).mono fun z => (lt_of_not_ge z).le))
  refine ((((hw.div hb).cost.pow hj).mul d.norm).mono (by unfold j; upar)).of_le ?_
  exact filter_all _ => by
    have hi (n) : Integrable (iteratedDeriv n m) :=
      ((¡h.smooth).continuous_iteratedDeriv n (topOrder n)).integrable_of_hasCompactSupport
        (compact_iteratedDeriv ¡h.compact n)
    rw [syn_iteratedDeriv ¡h.smooth (fun n _ => hi n) le_top]
    simp only [norm_mul,norm_pow,norm_div,norm_neg,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,one_mul,abs_of_pos ¡hw.pos, ← mul_assoc, ← mul_pow]
    refine le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ?_)
    rw [mul_comm,div_mul_div_cancel₀ (¡hw.pos).ne']
    exact (one_le_div ¡hb.pos).mpr ¡big

namespace Tame

variable {f g : Hy Spec1}

omit [Fact Scale.Ok] in
lemma sub (p : Tame f) (r : Tame g) : Tame (f - g) where
  smooth := filter_all _ => (¡p.smooth).sub ¡r.smooth
  jet q hq j hj := ((p.jet q hq _ hj).sub (r.jet q hq _ hj)).of_eq
    (filter_all _ => iteratedDeriv_sub
      (((¡p.smooth).of_le (topOrder j)).contDiffAt)
      (((¡r.smooth).of_le (topOrder j)).contDiffAt))

omit [Fact Scale.Ok] in
lemma smul (p : Tame f) {z : Hy ℂ} (hz : Cost 0 z) : Tame (z • f) where
  smooth := p.smooth.mono fun h => contDiff_const.smul h
  jet q hq j hj := (hz.smul_left (p.jet q hq j hj)).of_eq
    (p.smooth.mono fun h => iteratedDeriv_const_smul ((h.of_le (topOrder j)).contDiffAt) z)

lemma mul (p : Tame f) (r : Tame g) : Tame (f*g) where
  smooth := filter_all _ => (¡p.smooth).mul ¡r.smooth
  jet q hq j hj := by
    have s := hj.map (fun j => Finset.range (j+1))
    refine Cost.of_eq (Cost.sum s ?_) (filter_all _ =>
      iteratedDeriv_mul (((¡p.smooth).of_le (topOrder j)).contDiffAt)
        (((¡r.smooth).of_le (topOrder j)).contDiffAt))
    intro i hi
    have si := s.of_mem_fs hi
    refine (((Cost.std (hj.map₂ si fun j i => (j.choose i : ℂ))).mul_left
      (p.jet q hq i si)).mul (r.jet q hq _ (hj.map₂ si (·-·)))).mono ?_
    exact hi.mono fun m => by
      rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp m))]
      linarith

omit [Fact Scale.Ok] in
lemma sum {α : Type*} {s : Hy (Finset α)} (hs : Std YY s)
    {f : Hy (α → Spec1)} (p : ∀ i : Hy α, Ev (i ∈ s) → Tame (f i)) :
    Tame (∑ i ∈ s, f i) := by
  have t : Ev (∀ i ∈ s, ContDiff ℝ ∞ (f i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun h => (p i h).smooth
  refine ⟨t.mono fun b => by simpa [← Finset.sum_apply] using ContDiff.sum b,fun q hq j hj => ?_⟩
  exact (Cost.sum hs fun i m => (p i m).jet q hq j hj).of_eq
    (t.mono fun b => iteratedDeriv_sum (fun i m => ((b i m).of_le (topOrder j)).contDiffAt))

omit [Scale] [Fact Scale.Ok] in
lemma complex {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun q => (f q : ℂ)) = fun q => ↑(iteratedDeriv j f q : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact funext fun q =>
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top j) q).hasDerivAt.ofReal_comp).deriv

lemma offset {n : Hy ℕ} (hn : Std YY n) : Tame ((arg - 1)^n) where
  smooth := .of_forall ((Complex.ofRealCLM.contDiff.sub contDiff_const).pow _)
  jet q hq j hj := by
    have c := (Cost.std (hn.map₂ hj fun n j => (n.descFactorial j : ℝ))).mul_left
      ((hq.sub (.const 1)).pow_zero_cost (hn.map₂ hj (·-·)))
    refine (c.ofReal.mono (by upar)).of_eq (.of_forall ?_)
    intro
    rw [show (arg-1)^n = fun q => (((q-1)^n : ℝ) : ℂ) from funext fun q => by simp [arg],
      complex (by fun_prop), iteratedDeriv_comp_sub_const _ (fun q => q^n)]
    simp only [iteratedDeriv_pow]

omit [Fact Scale.Ok] in
lemma cost (p : Tame f) {q : Hy ℝ} (hq : Cost 0 q) : Cost 0 (f q) := by
  simpa using p.jet q hq 0 (.const 0)

end Tame

def lipWidth : Hy ℝ := hh^(0.5*e)

def lip : Hy Spec1 := fun q => win (lipWidth⁻¹ * (q-1))

private lemma width : ExactCost (0.5*e) lipWidth := .base _

omit [Fact Scale.Ok] in
lemma winJets {j : Hy ℕ} (hj : Std YY j) (t : Hy ℝ) :
    Cost 0 (iteratedDeriv j win t) := by
  choose C h using fun j => (compact_iteratedDeriv (f := win)
    (by rw [← moment_base]; exact moment_compact _) j).exists_bound_of_continuous
      (win_smooth.continuous_iteratedDeriv j (topOrder j))
  exact (Cost.std (hj.map C)).of_le (.of_forall (h j t))

lemma lip_edge {q : Hy ℝ} (n : Ev (lip q ≠ 0)) : Cost (0.5*e) (q-1) := by
  refine (width.cost.mul_right (.const 2)).of_le ?_
  exact filter_all _ =>
    le_of_not_gt fun gt => (¡n) (win_zero (by
      rw [abs_mul,abs_of_pos (inv_pos.mpr ¡width.pos)]
      exact (le_inv_mul_iff₀ ¡width.pos).mpr gt.le))

lemma lip_interior {q : Hy ℝ} (h : Cost e (q-1)) : Ev (lip q = 1) :=
  ((width.inv.cost.mul h).norm_lt (.const one_pos) (by upar) (by upar) (.const _)).mono
    fun t => win_one t.le

lemma lip_filtered : Filtered lip where
  smooth := .of_forall (win_smooth.comp (by fun_prop))
  jet q _ j hj := by
    refine (((width.inv.cost.pow hj).smul_right (winJets hj (lipWidth⁻¹ * (q-1)))).mono
      (by upar)).of_eq (.of_forall ?_)
    intro
    unfold lip
    rw [iteratedDeriv_comp_sub_const _ (fun t => win (lipWidth⁻¹ * t)),
      iteratedDeriv_comp_const_smul (win_smooth.of_le (topOrder j))]
  support := by
    refine ⟨2,.const _,ev_forall.mpr fun q => ev_imp.mpr fun h => ?_⟩
    by_contra n
    have b := (lip_edge (ev_not.mpr n)).norm_lt (.const one_pos)
      (by upar) (by upar) (.const _)
    suffices w : Ev (¬2 < |q|) from ev_not.mp w h
    exact b.mono fun t => by
      have := abs_sub_le q 1 0
      simp only [sub_zero,abs_one] at this
      rw [Real.norm_eq_abs] at t
      linarith

omit [Fact Scale.Ok] in
lemma Filtered.cost (p : Filtered m) (q : Hy ℝ) : Cost 0 (m q) := by
  simpa using p.derivative q (.const 0)

lemma Tame.clip (p : Tame m) : Filtered (lip*m) where
  toTame := lip_filtered.toTame.mul p
  support :=
    let ⟨r,s,h⟩ := lip_filtered.support
    ⟨r,s,h.mono fun t q b => by rw [Pi.mul_apply,t q b,zero_mul]⟩

omit [Fact Scale.Ok] in
lemma Filtered.band [Band.Laws] (p : Filtered m) {f : Hy Spec1} (hf : Band a f) :
    Band a (m*f) := by
  simpa only [add_zero] using multiply hf (.const _)
    (p.smooth.mono fun h => h.continuous.measurable) p.cost

lemma lip_out [Band.Laws] {g : Hy Spec1} (hg : Band a g) :
    Band height (g - lip*g) :=
  in_band (hg.sub (lip_filtered.band hg)) (by upar) fun q h =>
    .of_zero ((lip_interior h).mono fun t => by simp [t])

/-! ## Symbol estimates -/

open Pass
open scoped Matrix.Norms.Elementwise
sb_fix_matrix

structure Kernel (K : Hy Symbol) (R : Hy ℝ) : Prop where
  std : Std YY R
  ok : Ev (Split.Regular K R)
  sharp (z : Hy (Arg → ℝ)) {n : Hy ℕ} (h : Ev (n ≤ giant 1410)) :
    Cost 0 ‖iteratedFDeriv ℝ n K z‖
  high (z : Hy (Arg → ℝ)) {n : Hy ℕ} (hn : Std YY n) :
    Cost (0-n*Pass.fee) ‖iteratedFDeriv ℝ n K z‖

structure Symbolizes (B : Hy Spool) (R : Hy ℝ) : Prop where
  ok : Ev (RegularSpool B R)
  field (i j : Hy SymIx) : Kernel (monoK B i j) R

omit [Fact Scale.Ok] in
lemma symbolize {B : Hy Spool} (s : SpoolOK B) : ∃ R, Symbolizes B R := by
  obtain ⟨R,r,d⟩ := s.supp
  have ok : Ev (RegularSpool B R) :=
    filter_all _ => ⟨¡s.smooth,fun z b => by
      by_contra n
      exact b.not_ge ((norm_le_pi_norm z .q).trans ((¡d).2 z n).1)⟩
  refine ⟨R,ok,fun i j => ?_⟩
  have si (k : Hy SymIx) : Std YY k :=
    (Std.const (Finset.univ : Finset SymIx)).of_mem_fs (.of_forall (Finset.mem_univ _))
  have ci := Cost.std ((si i).map₂ (si j) fun i j => ‖Split.entry i j‖)
  have pass {a : Hy ℝ} {z : Hy (Arg → ℝ)} {n : Hy ℕ}
      (b : Cost a ‖iteratedFDeriv ℝ n B z‖) :
      Cost a ‖iteratedFDeriv ℝ n (monoK B i j) z‖ :=
    (ci.mul_left b).of_le (filter_all _ => by
      change ‖‖iteratedFDeriv ℝ n (Split.entry i j ∘ B) z‖‖ ≤ _
      rw [norm_norm,(Split.entry i j).iteratedFDeriv_comp_left
        (¡s.smooth).contDiffAt (topOrder n)]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le ..)
  refine ⟨r,ok.mono fun h => h.mono i j,?_,?_⟩
  · intro z n b
    apply pass
    simpa using Cost.of_real ((s.sharp z).2 n b)
  · exact fun z _ hn => pass (.of_real ((s.typed z _ hn).2 _ (.of_forall le_rfl)))

namespace Kernel

variable {K : Hy Symbol} {R : Hy ℝ} (p : Kernel K R)
include p

omit [Fact Scale.Ok] in
lemma estimate {xs : Hy (List Arg)} {z : Hy (Arg → ℝ)}
    (h : Cost a ‖iteratedFDeriv ℝ xs.length K z‖) : Cost a (pds xs K z) :=
  h.of_le (p.ok.mono fun k => norm_pds_le ((k.smooth.of_le (topOrder _)).contDiffAt))

lemma line (v : Hy ℝ) (X Y : Hy Vec) : Filtered (Split.line K v X Y) where
  smooth := p.ok.mono fun k => k.smooth.comp (smooth_pack v X Y)
  support := ⟨R,p.std,p.ok.mono fun k => k.line0 v X Y⟩
  jet q _ j hj := by
    refine (p.estimate (xs := List.replicate j .q) (z := Pass.pack q v X Y) ?_).of_eq
      (p.ok.mono fun k => congrFun (line_deriv k.smooth v X Y j) q)
    refine (p.high _ (by ustd [hj])).mono ?_
    simp only [List.length_replicate]
    upar

omit [Fact Scale.Ok] in
lemma coefficients {s : Hy (Multiset Arg)} (sm : Ev (s.card ≤ 2*order)) :
    Cost 0 (jets K s) := by
  apply p.estimate
  apply p.sharp
  simp only [Multiset.length_toList]
  upar [sm]

variable {x b : Hy Mono} {l : Hy ℕ}
variable (hx : Std YY x) (hb : Std YY b) (hl : Std YY l)
include hx hb hl

lemma derivatives {j : Hy ℕ} (hj : Std YY j) (q : Hy ℝ)
    (e₁ : Ev (a ≤ 0)) (e₂ : Ev (giant 1410 < order+j → a ≤ -0.01*j)) :
    Cost a (iteratedDeriv j (slice order K x b l) q) := by
  have e := p.ok.mono fun k => slice_deriv k.smooth order x b l j q
  by_cases h : Ev ((slot x b l).card ≤ order)
  swap
  · exact Cost.of_zero (filter_all _ => by rw [¡e,ite_eq_right ¡(ev_not.mpr h)])
  refine (Cost.mul_left (Cost.std ?_) (p.estimate ?_)).of_eq
    (filter_all _ => (¡e).trans (ite_eq_left ¡h))
  · ustd [hx,hb,hl]
  have len : Ev ((key x b l j).toList.length ≤ order+j) :=
    h.mono fun t => by simpa [key] using t
  by_cases r : Ev ((key x b l j).toList.length ≤ giant 1410)
  · exact (p.sharp _ r).mono e₁
  have rr := (ev_not.mpr r).mono lt_of_not_ge
  have d := ev_imp.mp e₂ (filter_all _ => lt_of_lt_of_le ¡rr ¡len)
  exact (p.high _ (by ustd [hx,hb,hl,hj])).mono (by upar [d,rr,len])

lemma sliced : Filtered (slice order K x b l) where
  smooth := p.ok.mono fun k => smooth_slice k.smooth ..
  support := ⟨R,p.std,p.ok.mono fun k => k.slice0 _ _ _ _⟩
  jet q _ j hj := p.derivatives hx hb hl hj q (by upar) (.of_forall fun _ => le_rfl)

omit [Fact Scale.Ok] in
lemma scalar {j : Hy ℕ} (hj : Std YY j) (m : Ev (j ∈ Finset.range (order+1))) :
    Cost 0 (Split.coeff order (jets K) x b l j) := by
  simp only [Split.coeff]
  by_cases h : Ev ((slot x b l).card ≤ order)
  swap
  · exact Cost.of_zero ((ev_not.mpr h).mono fun n => ite_eq_right n)
  refine (Cost.mul_left (Cost.std ?_) (p.coefficients ?_)).of_eq (h.mono fun t => ite_eq_left t)
  · ustd [hx,hb,hl,hj]
  exact filter_all _ => by simp [key]; have := Finset.mem_range.mp ¡m; have := ¡h; omega

lemma filled : Tame (Split.full order (jets K) x b l) := by
  have s := std_order.map (fun n => Finset.range (n+1))
  exact Tame.sum s fun j m => (Tame.offset (s.of_mem_fs m)).smul
    (p.scalar hx hb hl (s.of_mem_fs m) m)

lemma filled_band [Band.Laws] {f : Hy Spec1} (hf : Band 0 f) :
    Band 0 (Split.full order (jets K) x b l * f) := by
  simp only [Split.full,Finset.sum_mul,smul_mul_assoc]
  have s := std_order.map (fun n => Finset.range (n+1))
  exact Band.sum (Cost.std (s.map (fun s => (s.card : ℝ)))).real_one fun j m =>
    (offset_power hf (.const _) (s.of_mem_fs m)).smul₀
      (p.scalar hx hb hl (s.of_mem_fs m) m).bound_one

lemma spill (q : Hy ℝ) :
    Cost (200*A) ((lip * (slice order K x b l - Split.full order (jets K) x b l)) q) := by
  simp only [Pi.mul_apply,Pi.sub_apply]
  by_cases h : Ev (lip q = 0)
  · exact Cost.of_zero (h.mono fun t => by rw [t,zero_mul])
  refine (lip_filtered.cost q).mul_left ?_
  have n := std_order.map (·+1)
  have c := patch_cost (p.sliced hx hb hl).smooth (lip_edge (ev_not.mpr h)) n
    (fun z _ => p.derivatives hx hb hl n z (.of_forall le_rfl)
      ((show Ev (order + (order+1) ≤ giant 1410) from by upar).mono fun t g => (g.not_ge t).elim))
  refine (c.mono (by upar)).of_eq (p.ok.mono fun k => ?_)
  rw [freq k.smooth]
  simp [patchSum, Complex.real_smul, div_eq_mul_inv]

end Kernel

omit [Fact Scale.Ok] in
lemma mon_cost {x : Hy Mono} (hx : Std YY x) {X : Hy Vec} (hX : Cost 0 X) :
    Cost 0 (mon x X) :=
  ((hX.norm.pow_zero_cost (hx.map Multiset.card)).of_le
    (.of_forall (Taylor.norm_powMon_le ..))).ofReal

section Spatial

variable {J : Type} [Fintype J] [DecidableEq J] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Scale] [Fact Scale.Ok] in
private lemma rem {N : ℕ} {f : (J → ℝ) → E} (z x : J → ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (N+1:ℕ) f (z+t•x)) :
    ∃ t ∈ Icc (0:ℝ) 1,
      ‖f (z+x) - ∑ s ∈ Taylor.through J N, Taylor.mon s x • pds s.toList f z‖ ≤
        ‖iteratedFDeriv ℝ (N+1) f (z+t•x)‖ * ‖x‖^(N+1) := by
  have c : ContinuousOn (fun t : ℝ => ‖iteratedFDeriv ℝ (N+1) f (z+t•x)‖) (Icc 0 1) :=
    fun t ht => (((h t ht).continuousAt_iteratedFDeriv le_rfl).norm.comp
      (g := fun w => ‖iteratedFDeriv ℝ (N+1) f w‖) (f := fun t : ℝ => z+t•x)
      (by fun_prop)).continuousWithinAt
  obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) c
  exact ⟨t,ht,(Taylor.norm_remainder_le h (fun _ u => m u)).trans
    (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (N+1)))⟩

lemma remainder {N : Hy ℕ} (hn : Std YY N) {b : Hy ℝ} {f : Hy ((J → ℝ) → E)}
    (z : Hy (J → ℝ)) {x : Hy (J → ℝ)} (hx : Cost a x)
    (h : Ev (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (N+1:ℕ) f (z+t•x)))
    (p : ∀ t : Hy ℝ, Ev (t ∈ Icc (0:ℝ) 1) → Cost b ‖iteratedFDeriv ℝ (N+1) f (z+t•x)‖) :
    Cost (b+a*↑(N+1 : ℕ)) (f (z+x) - ∑ s ∈ Taylor.through J N,
      Taylor.mon s x • pds s.toList f z) := by
  obtain ⟨t,ht⟩ := ev_exists.mp (h.mono (rem z x))
  exact ((p t ht.left).mul (hx.norm.pow (hn.map (·+1)))).of_le ht.right

end Spatial

omit [Fact Scale.Ok] in
lemma vec {J : Type} [Fintype J] {E : Type} [NormedAddCommGroup E] {f : Hy (J → E)}
    (h : ∀ i, Cost a (f i)) : Cost a f := by
  classical
  have s (t : Finset J) : Cost a (∑ i ∈ t, ‖f i‖) := by
    induction t using Finset.induction with
    | empty => exact Cost.of_zero (.of_forall (Finset.sum_empty))
    | @insert i t n ih => exact ((h i).norm.add ih).of_eq (.of_forall (Finset.sum_insert n))
  exact (s Finset.univ).of_le (.of_forall ((pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))

omit [Fact Scale.Ok] in
lemma coord {J : Type} [Fintype J] {E : Type} [NormedAddCommGroup E] {f : Hy (J → E)}
    (h : Cost a f) (i : Hy J) : Cost a (f i) :=
  h.norm.of_le (.of_forall (norm_le_pi_norm ..))

/-- Just small enough to give accuracy from spatial Taylor. -/
@[upar_def] def pin : Hy ℝ := 0.0001*ι

omit [Scale] [Fact Scale.Ok] in
lemma rows_std : Std YY (rows order) := std_order.map rows
omit [Scale] [Fact Scale.Ok] in
lemma powers_std : Std YY (Finset.range (order+1)) := std_order.map (fun n => Finset.range (n+1))

namespace Kernel

variable {K : Hy Symbol} {R v : Hy ℝ} {X Y : Hy Vec} (p : Kernel K R)
variable (hv : Cost pin v) (hx : Cost pin X) (hy : Cost pin Y)
include p hv hx hy

lemma residual (q : Hy ℝ) : Cost (200*A) (rest order K v X Y q) := by
  have b : Cost pin (Pass.pack 0 v X Y) :=
    vec (fun | .q => .zero | .v => hv | .src i => coord hx i | .dst i => coord hy i)
  have c := remainder std_order (Split.center q) b (p.ok.mono fun k t _ =>
    (k.smooth.of_le (topOrder _)).contDiffAt) (fun _ _ => p.sharp _ (by upar))
  refine (c.mono (by upar)).of_eq (.of_forall ?_)
  intro
  rw [rest,Pi.sub_apply,spatial,Taylor.cut_translate,pack_add]
  rfl

lemma filter_rest : Filtered (rest order K v X Y) where
  support := ⟨R,p.std,p.ok.mono fun k => k.rest0 _ _ _ _⟩
  toTame := by
    have s : Ev (0 ≤ pin) := by upar
    refine (p.line v X Y).toTame.sub (Tame.sum rows_std fun b mb =>
      Tame.sum rows_std fun x mx => Tame.sum powers_std fun l ml => ?_)
    have ib := rows_std.of_mem_fs mb
    have ix := rows_std.of_mem_fs mx
    have il := powers_std.of_mem_fs ml
    exact (p.sliced ix ib il).toTame.smul
      (((mon_cost ib (hy.mono s)).mul_left (mon_cost ix (hx.mono s))).mul_left
        ((hv.mono s).ofReal.pow_zero_cost il))

end Kernel

/-! ## Focus errors

All bounds here allow insertion of a complex factor `d`. Typically it
is just the exterior weight at the observation label v. -/

variable {d : Hy ℂ} {w v : Hy ℝ}

lemma norming_cost (hw : ExactCost 1 w) : Cost (-1) (norming w) := by
  simp only [norming, mul_inv_rev, ← Complex.ofReal_inv]
  exact hw.inv.cost.ofReal.mul_right (.const _)

@[upar_def] def floorCost : Hy ℝ := -giant 2089

section

variable {Z : Type} [MeasureSpace Z] [NormedAddCommGroup Z] [ProperSpace Z] [BorelSpace Z]
    [IsLocallyFiniteMeasure (volume : Measure Z)]

/-- Continuous compact wave-packet source. -/
structure Enclosed (f : Hy (Z → ℂ)) : Prop where
  cont : Ev (Continuous f)
  support : ∃ R : Hy ℝ, Std YY R ∧ Ev (∀ z, R < ‖z‖ → f z = 0)

variable {f : Hy (Z → ℂ)} {u : Hy (Z → ℝ)}

omit [Scale] [Fact Scale.Ok] [MeasureSpace Z] [BorelSpace Z] [IsLocallyFiniteMeasure (volume : Measure Z)] in
lemma Enclosed.compact (h : Enclosed f) : Ev (HasCompactSupport f) :=
  let ⟨R,_,s⟩ := h.support
  s.mono fun t => HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz =>
    t z (lt_of_not_ge (hz ∘ mem_closedBall_zero_iff.mpr))

/-- Fire estimate for any kernel met by `f`, provided kernel × source
is small near the observation label. -/
lemma fire_cost {R : Hy ℝ} {k : Hy (Z → Spec1)}
    (hw : ExactCost 1 w) (hu : Ev (Continuous u)) (hf : Enclosed f) (hk : Ev (Field R k))
    (h : ∀ z : Hy Z, Ev (f z ≠ 0) →
      Filtered (k z) ∧ Cost floorCost (d * f z) ∧
      (Cost 0.6 (v-u z) → ∃ b c : Hy ℝ, Ev (20*A ≤ b+c) ∧ Cost b (d * f z) ∧
        ∀ q : Hy ℝ, Cost c (k z q))) :
    Cost (10*A) (d * fire w v u k f) := by
  obtain ⟨_,r,s⟩ := hf.support
  refine (bounded_integral (f := fun z => norming w * ((d * f z) *
    syn w (k z) (v-u z))) r (s.mono fun h z hz => by simp [h z hz]) ?_).of_eq ?_
  swap
  · exact filter_all _ => by
      rw [fire_integral ¡hu ¡hf.cont ¡hf.compact ¡hk, ← integral_const_mul]
      exact congrArg _ (funext fun z => by ring)
  intro z
  by_cases nz : Ev (f z = 0)
  · exact Cost.of_zero (nz.mono fun t => by simp [t])
  obtain ⟨g,e,p⟩ := h z (ev_not.mpr nz)
  by_cases n : Cost 0.6 (v-u z)
  · obtain ⟨b,c,a₁,b₁,c₁⟩ := p n
    exact ((norming_cost hw).mul (b₁.mul (g.syn c₁ ..))).mono (by upar [a₁])
  exact ((norming_cost hw).mul (e.mul (g.tail hw n))).mono (by upar)

end

structure Portable (w v : Hy ℝ) (d : Hy ℂ) (g : Hy Spec1) : Prop where
  band : Band 0 g
  packet : ∃ f : Hy Spec1, Enclosed f ∧ Ev (g = proj w f) ∧
    (∀ u : Hy ℝ, Cost 0 (f u)) ∧ ∀ u : Hy ℝ, Cost 0.6 (v-u) → Cost 0 (d * f u)

lemma Portable.error [Band.Laws] {g : Hy Spec1} (p : Portable w v d g)
    (hw : ExactCost 1 w) (hd : Cost floorCost d)
    (b : Band 0 (m * g)) (h : Filtered (lip * m))
    (e : ∀ q : Hy ℝ, Cost (200*A) ((lip*m) q)) :
    Cost (10*A) (d * syn w (m*g) v) := by
  have out := Cost.of_bound ((lip_out b).syn_bound (by upar) w v)
  obtain ⟨f,c,t,u,r⟩ := p.packet
  obtain ⟨R,_,s⟩ := h.support
  have k : Ev (Split.Field (Z := ℝ) R (fun _ => lip*m)) :=
    filter_all _ => ⟨(¡h.smooth).continuous.comp continuous_snd,fun _ => ¡s⟩
  have a := fire_cost (v := v) hw (.of_forall continuous_id) c k fun y _ =>
    ⟨h,hd.mul_right (u y),fun n => ⟨_,_,by upar, r y n,e⟩⟩
  refine (((hd.mul out).mono (by upar)).add a).congr (filter_all _ => by
    rw [map_sub,Pi.sub_apply,← mul_assoc lip,¡t,← observe_id,
      beam_observe _ _ (¡h.smooth).continuous ¡h.compact continuous_id ¡c.cont ¡c.compact,
      fire,mul_sub, sub_add_cancel])

variable {Y : Hy Vec}

omit [Fact Scale.Ok] in
lemma focus_cost (hv : Cost 0 v) (hy : Cost 0 Y)
    {k : Hy Lines} {m : Hy Mass}
    (h : ∀ x : Hy Mono, Ev (x ∈ rows order) → ∀ b : Hy Mono, Std YY b →
      ∀ l : Hy ℕ, Std YY l → Cost a (d * syn w (k x b l * m x) v)) :
    Cost a (d * focus order w v Y k m) := by
  simp only [focus_def,Finset.mul_sum]
  refine Cost.sum rows_std fun b mb => Cost.sum rows_std fun x mx =>
    Cost.sum powers_std fun l ml => ?_
  have hb := rows_std.of_mem_fs mb
  have hl := powers_std.of_mem_fs ml
  exact ((mon_cost hb hy).mul_left ((hv.ofReal.pow_zero_cost hl).mul_left
    (h x mx b hb l hl))).congr (.of_forall (by intro; ring))

namespace Kernel

variable {K : Hy Symbol} {R : Hy ℝ} (p : Kernel K R)
variable (hv : Cost 0 v) (hy : Cost 0 Y)
include p hv hy

lemma mistune [Band.Laws] (hw : ExactCost 1 w) (hd : Cost floorCost d)
    {m : Hy Mass} (h : ∀ x : Hy Mono, Ev (x ∈ rows order) → Portable w v d (m x)) :
    Cost (10*A) (d * (focus order w v Y (slice order K) m -
      focus order w v Y (Split.full order (jets K)) m)) := by
  simp only [focus_sub]
  refine focus_cost hv hy fun x mx b hb l hl => ?_
  simp only [Pi.sub_apply]
  have z := h x mx
  have hx := rows_std.of_mem_fs mx
  have k := p.sliced hx hb hl
  refine z.error hw hd ?_ ((k.toTame.sub (p.filled hx hb hl)).clip) (p.spill hx hb hl)
  simpa only [sub_mul] using (k.band z.band).sub (p.filled_band hx hb hl z.band)

lemma mass {m : Hy Mass}
    (h : ∀ x : Hy Mono, Ev (x ∈ rows order) → Ev (Continuous (m x)) ∧
      ∀ q : Hy ℝ, Ev (|q| ≤ R) → Cost a (d * m x q)) :
    Cost a (d * focus order w v Y (slice order K) m) := by
  refine focus_cost hv hy fun x mx b hb l hl => ?_
  obtain ⟨c,g⟩ := h x mx
  have k := p.sliced (rows_std.of_mem_fs mx) hb hl
  let s : Hy Spec1 := slice order K x b l * (d • m x)
  have t : Ev (∀ q, R < |q| → s q = 0) :=
    p.ok.mono fun e q h => by unfold s; rw [Pi.mul_apply,e.slice0 _ _ _ _ q h,zero_mul]
  refine (syn_bound p.std t (filter_all _ => (¡k.smooth).continuous.mul
    (continuous_const.smul ¡c)) ?_ w v).congr (.of_forall ?_)
  · intro q
    by_cases z : Ev (|q| ≤ R)
    · exact (k.cost q).mul_left (g q z)
    exact Cost.of_zero (filter_all _ => (¡t) q (lt_of_not_ge ¡(ev_not.mpr z)))
  · intro
    unfold s
    rw [mul_smul_comm,map_smul]
    rfl

end Kernel

/-! ## Vector projection -/

abbrev Stack := SymIx → Mass

/-- Synthesis through a spool with only spatial Taylor (not frequency
Taylor). -/
def synth [UIdx] (B : Spool) (w v : ℝ) (Y : Vec) : Stack →ₗ[ℂ] Ten ℂ where
  toFun g i := ∑ j, focus order w v Y (slice order (monoK B i j)) (g j)
  map_add' := by intros; ext1; simp [Finset.sum_add_distrib]
  map_smul' := by intros; ext1; simp [Finset.mul_sum]

/-- Model-algebra side of the approximation. -/
structure Passage (B : Hy Spool) (w v : Hy ℝ) (Y : Hy Vec) (d : Hy ℂ)
    (g : Hy Stack) (t : Hy (Ten ℂ)) : Prop where
  cont : ∀ (i : Hy SymIx) (x : Hy Mono), Ev (x ∈ rows order) → Ev (Continuous (g i x))
  error : Cost (10*A) (d • (synth B w v Y g - t))

variable {B : Hy Spool}

omit [Fact Scale.Ok] in
lemma Passage.sum {α : Type} {g : Hy (α → Stack)} {t : Hy (α → Ten ℂ)}
    {s : Hy (Finset α)} (hs : Std YY s)
    (h : ∀ j : Hy α, Ev (j ∈ s) → Passage B w v Y d (g j) (t j)) :
    Passage B w v Y d (∑ j ∈ s, g j) (∑ j ∈ s, t j) where
  cont i x hx := by
    simp only [Finset.sum_apply]
    have z : Ev (∀ j ∈ s, Continuous (g j i x)) :=
      ev_forall.mpr fun j => ev_imp.mpr fun m => (h j m).cont i x hx
    exact z.mono fun e => by
      simpa only [← Finset.sum_apply] using continuous_finsetSum s e
  error := by
    simp only [map_sum, ← Finset.sum_sub_distrib,Finset.smul_sum]
    exact Cost.sum hs fun j m => (h j m).error

section
variable [Built] [Device] [Pulp] {k : Hy Key} {r : Hy Reel} {f : Hy (Fin 4 → Spec1)}
    (h : Live k r f)
    {n : Hy ℕ}
include h

lemma Live.enclosed (n : Hy ℕ) {x : Hy Mono} (hx : Ev (x ∈ rows order)) (i : Hy SymIx) :
    Enclosed (k.feed r f n i x) where
  cont := filter_all _ => ((¡h.valid).smooth_feed r ¡h.rapid n i ¡hx).continuous
  support := by
    refine ⟨1,.const _,ev_forall.mpr fun u => ev_imp.mpr fun b => ?_⟩
    by_contra ne
    have t := h.feed_small n x i u (ev_not.mpr ne)
    exact ev_not.mp (b.mono fun s => not_lt.mpr s.le)
      (t.norm_lt (.const one_pos) (by upar) (by upar) (.const _))

omit [Fact Scale.Ok] in
lemma Live.feed_syn (n : Hy ℕ) {x : Hy Mono} (hx : Ev (x ∈ rows order)) (i : Hy SymIx) :
    Ev (syn k.h (k.source r f n i x) = k.feed r f n i x) := by
  exact filter_all _ => by
    rw [k.source_proj]
    exact syn_proj_compact ¡h.h.pos ((¡h.valid).smooth_feed r ¡h.rapid n i ¡hx)
      (compact_of_supp ((¡h.valid).feed_supp r ¡h.rapid n i x))

lemma Live.passage [SpecTheory] [Shapes] [PulpOK]
    (hn : Ev (n ≤ k.last)) {R : Hy ℝ} (s : Symbolizes B R)
    (wEq : Ev (w = k.h)) (row : Ev (r.row n = Spool.coeff B))
    (hv : Cost 0 v) (hy : Cost 0 Y) (hd : Cost floorCost d)
    (near : ∀ u : Hy ℝ, Cost 0.6 (v-u) →
      Cost 0 (d / veil k.frame.H (k.plan.load n) u)) :
    Passage B w v Y d (k.source r f n) (k.msg r f n v Y) where
  cont i x hx :=
    let e := h.enclosed n hx i
    filter_all _ => by
      rw [k.source_proj,← observe_id]
      exact continuous_observe _ continuous_id ¡e.cont ¡e.compact
  error := by
    have p (j : Hy SymIx) (x : Hy Mono) (hx : Ev (x ∈ rows order)) :
        Portable k.h v d (k.source r f n j x) := by
      have c := h.source hn hx j
      refine ⟨c.1,_,h.enclosed n hx j,.of_forall (k.source_proj ..),?_,?_⟩
      · exact fun u => (Cost.of_bound (c.1.syn_bound (.const _) k.h u)).congr
          ((h.feed_syn n hx j).mono fun t => congrFun t u)
      exact fun u t => ((near u t).mul_left (c.2 u)).congr
        ((h.feed_syn n hx j).mono fun e => by
          rw [e,← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
            (zero_lt_one.trans_le (veil_ge ..)).ne')])
    refine vec fun i => ?_
    refine (Cost.sum (.const Finset.univ) (f := fun j =>
      d * (focus order k.h v Y (slice order (monoK B i j)) (k.source r f n j) -
        focus order k.h v Y (Split.full order (jets (monoK B i j))) (k.source r f n j)))
      (fun j _ => (s.field i j).mistune hv hy h.h hd (p j))).of_eq ?_
    exact filter_all _ => by
      rw [¡wEq,Pi.smul_apply,Pi.sub_apply,(¡h.valid).focus_msg r ¡h.rapid,smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib,¡row]
      have e (j) : (fun a => Spool.coeff B a i j) = jets (monoK B i j) :=
        funext fun a => ((¡s.ok).jets_entry i j a).symm
      simp only [e]; rfl

end

section

variable {Z : Type} [MeasureSpace Z] [NormedAddCommGroup Z] [ProperSpace Z] [BorelSpace Z]
    [IsLocallyFiniteMeasure (volume : Measure Z)]

omit [Scale] [Fact Scale.Ok] [NormedAddCommGroup Z] [ProperSpace Z] [BorelSpace Z]
    [IsLocallyFiniteMeasure (volume : Measure Z)] in
lemma fire_sub (w v : ℝ) (u : Z → ℝ) (k : Z → Spec1) (f g : Z → ℂ) :
    fire w v u k f - fire w v u k g = fire w v u k (f-g) := by
  simp only [fire, ← map_sub]
  exact congrArg _ (funext fun z => by simp [mul_sub,sub_mul])

omit [Scale] [Fact Scale.Ok] [MeasureSpace Z] [ProperSpace Z] [BorelSpace Z]
    [IsLocallyFiniteMeasure (volume : Measure Z)] in
lemma Enclosed.sub {f g : Hy (Z → ℂ)} (p : Enclosed f) (r : Enclosed g) :
    Enclosed (f-g) where
  cont := filter_all _ => (¡p.cont).sub ¡r.cont
  support := by
    obtain ⟨_,a,b⟩ := p.support
    obtain ⟨_,c,e⟩ := r.support
    exact ⟨_,a.map₂ c max,filter_all _ => fun z h => by
      rw [Pi.sub_apply,(¡b) z (max_lt_iff.mp h).1,(¡e) z (max_lt_iff.mp h).2,sub_zero]⟩

/-- Physical-source side of the approximation, per component.
An auxiliary source is allowed; we use it to correct for the
discrepancy between the lens phase and its model polynomial. -/
structure Pierce (w v a R : Hy ℝ) (d : Hy ℂ)
    (u : Hy (Z → ℝ)) (X : Hy (Z → Vec))
    (f g : Hy (Z → ℂ)) (m : Hy Mass) : Prop where
  actual : Enclosed f
  proxy : Enclosed g
  patch (z : Hy Z) : Ev (g z ≠ 0) → Cost pin (X z)
  far (z : Hy Z) : Cost floorCost (d*f z) ∧ Cost floorCost (d*g z)
  near (z : Hy Z) : Cost 0.6 (v-u z) →
    Cost (-10*A) (d*g z) ∧ Cost (20*A) (d*(f z - g z))
  mass (x : Hy Mono) : Ev (x ∈ rows order) → ∀ q : Hy ℝ, Ev (|q| ≤ R) →
    Cost a (d * (moments w u X g x q - m x q))

variable {R : Hy ℝ} {u : Hy (Z → ℝ)} {X : Hy (Z → Vec)}
variable (ha : Ev (a ≤ 10*A)) (hw : ExactCost 1 w) (hv : Cost pin v) (hy : Cost pin Y)
variable (hu : Ev (Continuous u)) (hx : Ev (Continuous X))
include ha hw hv hy hu hx

lemma pierce {K : Hy Symbol} (p : Kernel K R)
    {f g : Hy (Z → ℂ)} {m : Hy Mass} (h : Pierce w v a R d u X f g m)
    (c : ∀ x : Hy Mono, Ev (x ∈ rows order) → Ev (Continuous (m x))) :
    Cost a (d * (fire w v u (fun z => Split.line K v (X z) Y) f -
      focus order w v Y (slice order K) m)) := by
  have b := fire_cost (d := d) (v := v) hw hu (h.actual.sub h.proxy)
    (filter_all _ => (¡p.ok).line_field ¡hx v Y) fun z _ =>
      ⟨p.line .., by simpa only [Pi.sub_apply,mul_sub] using (h.far z).1.sub (h.far z).2,
        fun n => ⟨_,_,by upar,(h.near z n).2,(p.line ..).cost⟩⟩
  have t := fire_cost (d := d) (v := v) hw hu h.proxy
    (filter_all _ => (¡p.ok).rest_field ¡hx order v Y) fun z nz =>
      ⟨p.filter_rest hv (h.patch z nz) hy,(h.far z).2,fun n =>
        ⟨_,_,by upar,(h.near z n).1,p.residual hv (h.patch z nz) hy⟩⟩
  have s : Ev (0 ≤ pin) := by upar
  have mcost := p.mass (w := w) (m := moments w u X g - m)
    (hv.mono s) (hy.mono s) fun x b => ⟨filter_all _ =>
      (moments_continuous w ¡hu ¡hx ¡h.proxy.cont ¡h.proxy.compact x).sub ¡(c x b),
      h.mass x b⟩
  refine (((b.add t).mono ha).add mcost).congr ?_
  exact filter_all _ => by
    rw [← fire_sub,fire_split ¡p.ok ¡hu ¡hx ¡h.proxy.cont ¡h.proxy.compact order,map_sub]
    ring

/-- Projection estimate for a gate or lens step. -/
theorem project (p : Symbolizes B R)
    {f : Hy (Z → Ten ℂ)} {m : Hy Stack} {t : Hy (Ten ℂ)}
    (b : Passage B w v Y d m t)
    (h : ∀ j : Hy SymIx, ∃ g, Pierce w v a R d u X (fun z => f z j) g (m j)) :
    let out : Hy (Z → Ten ℂ) := fun z =>
      (beam w⁻¹ 0 B v Y (u z) (X z)).mulVec (f z)
    Ev (Integrable out) ∧ Cost a (d • ((∫ z, out z)-t)) := by
  have c : Ev (∀ j, Continuous (fun z => f z j) ∧ HasCompactSupport (fun z => f z j)) :=
    ev_forall.mpr fun j =>
      let ⟨_,g⟩ := h j
      g.actual.cont.and g.actual.compact
  have s : Ev (HasCompactSupport f) := c.mono fun c =>
    .intro (isCompact_iUnion fun j => (c j).2) fun z hz =>
      funext fun j => image_eq_zero_of_notMem_tsupport (f := fun z => f z j)
        (fun m => hz (mem_iUnion.mpr ⟨j,m⟩))
  let output : Hy (Ten ℂ) := fun i => ∑ j, fire w v u
    (fun z => Split.line (monoK B i j) v (X z) Y) (fun z => f z j)
  intro out
  have e : Ev (Integrable out ∧ (∫ z, out z) = output) :=
    filter_all _ => (¡p.ok).bundle ¡hu ¡hx (continuous_pi fun j => ((¡c) j).1) ¡s w v Y
  have g : Cost a (d • (output - synth B w v Y m)) := by
    refine vec fun i => ?_
    simp only [synth,output,Pi.smul_apply,Pi.sub_apply,LinearMap.coe_mk,AddHom.coe_mk,
      smul_eq_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Cost.sum (.const _) fun j _ =>
      let ⟨_,r⟩ := h j
      pierce ha hw hv hy hu hx (p.field i j) r (b.cont j)
  exact ⟨e.left,(g.add (b.error.mono ha)).congr
    (filter_all _ => by rw [¡e.right,← smul_add,sub_add_sub_cancel])⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF
