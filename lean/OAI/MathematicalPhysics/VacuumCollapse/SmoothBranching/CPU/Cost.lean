module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Cost estimates

A thin wrapper over `‖x‖ ≲[sub] hh ^ a` for quick work
with normalized costs in a local window.

See examples at the end. Typically work in `[Scale] [Fact Scale.Ok]`,
though many operations do not require the latter.
For more complicated asymptotic operations see also `Ultra.Grow`,
`Ultra.VGrow` (try those on the underlying bound forms, not the
`Cost` predicate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param

variable [Scale] {E F : Type*}

/-- Cost at least `a`. -/
def Cost [Norm E] (a : Hy ℝ) (x : Hy E) : Prop :=
  ‖x‖ ≲[sub] hh ^ a

/-- A positive quantity of specified cost. -/
structure ExactCost (a x : Hy ℝ) : Prop where
  pos : Ev (0 < x)
  upper : x ≲[sub] hh ^ a
  lower : hh ^ a ≲[sub] x

variable {a b : Hy ℝ}

namespace Cost

section
variable [SeminormedAddGroup E] {x y : Hy E}

lemma bound (h : Cost a x) : ‖x‖ ≲[sub] hh ^ a := h

lemma of_bound (h : ‖x‖ ≲[sub] hh ^ a) : Cost a x := h

lemma bound_one (h : Cost 0 x) : ‖x‖ ≲[sub] 1 := by
  simpa only [Real.rpow_zero] using h.bound

lemma of_one (h : ‖x‖ ≲[sub] 1) : Cost 0 x := by
  unfold Cost
  simpa only [Real.rpow_zero] using h

lemma real {x : Hy ℝ} (h : Cost a x) : x ≲[sub] hh ^ a :=
  Budget.Bound.trans (.of_abs_le (.of_forall (le_abs_self _))) h.bound

lemma of_real {x : Hy ℝ} (h : x ≲[sub] hh ^ a) : Cost a x := h.abs

lemma real_one {x : Hy ℝ} (h : Cost 0 x) : x ≲[sub] 1 :=
  Budget.Bound.trans (.of_abs_le (.of_forall (le_abs_self _))) h.bound_one

lemma of_real_one {x : Hy ℝ} (h : x ≲[sub] 1) : Cost 0 x := .of_one h.abs

lemma congr (hx : Cost a x) (h : Ev (x = y)) : Cost a y :=
  Budget.Bound.trans (.of_ev_eq (h.mono fun e => congrArg _ e.symm)) hx.bound

lemma of_eq (hx : Cost a x) (h : Ev (y = x)) : Cost a y :=
  hx.congr (h.mono Eq.symm)

lemma mono [Fact Scale.Ok] (hx : Cost a x) (h : Ev (b ≤ a)) : Cost b x :=
  hx.bound.trans ((Fact.out : Scale.Ok).rpow_le h)

lemma of_le {r : Hy ℝ} (hr : Cost a r) (h : Ev (‖x‖ ≤ r)) : Cost a x :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) h) hr.real

lemma norm (hx : Cost a x) : Cost a ‖x‖ := .of_real hx.bound

lemma of_norm (h : Cost a ‖x‖) : Cost a x := h.real

lemma abs {r : Hy ℝ} (hr : Cost a r) : Cost a |r| := hr.norm

lemma of_norm_le [SeminormedAddGroup F] {y : Hy F}
    (hy : Cost a y) (h : Ev (‖x‖ ≤ ‖y‖)) : Cost a x :=
  hy.norm.of_le h

lemma of_norm_eq [SeminormedAddGroup F] {y : Hy F}
    (hy : Cost a y) (h : Ev (‖x‖ = ‖y‖)) : Cost a x :=
  hy.of_norm_le (h.mono le_of_eq)

lemma std (hx : Std YY x) : Cost 0 x :=
  .of_one ((hx.map (‖·‖)).level_bound.mono level_le_sub)

lemma const (x : E) : Cost 0 x := .std (.const _)

lemma zero : Cost (E := E) a 0 := by
  unfold Cost
  simp only [norm_zero]
  exact .zero

lemma of_zero (h : Ev (x = 0)) : Cost a x := zero.of_eq h

lemma of_full (h : Ev (x ≠ 0) → Cost a x) : Cost a x := by
  by_cases h' : Ev (x = 0)
  · exact .of_zero h'
  · exact h (ev_not.mpr h')

lemma add (hx : Cost a x) (hy : Cost a y) : Cost a (x+y) :=
  of_le (of_real (hx.bound.add hy.bound)) (.of_forall (norm_add_le ..))

lemma sub (hx : Cost a x) (hy : Cost a y) : Cost a (x-y) :=
  of_le (of_real (hx.bound.add hy.bound)) (.of_forall (norm_sub_le ..))

lemma neg (hx : Cost a x) : Cost a (-x) :=
  hx.of_norm_eq (.of_forall (norm_neg _))

lemma symm (h : Cost a (x-y)) : Cost a (y-x) :=
  h.neg.of_eq (.of_forall (neg_sub .. |>.symm))

lemma tri {z : Hy E} (hxy : Cost a (x-y)) (hyz : Cost a (y-z)) :
    Cost a (x-z) :=
  (hxy.add hyz).congr (.of_forall (sub_add_sub_cancel ..))

lemma diff_of_eq (h : Ev (x = y)) : Cost a (x-y) := .of_zero (h.mono sub_eq_zero.mpr)

lemma of_diff (hy : Cost a y) (h : Cost a (x-y)) : Cost a x :=
  (h.add hy).congr (.of_forall (sub_add_cancel ..))

end

/-! ### Multiplication -/

section

private lemma product [Fact Scale.Ok] {x y : Hy ℝ}
    (hx : x ≲[CPU.sub] hh ^ a) (hy : y ≲[CPU.sub] hh ^ b) :
    x*y ≲[CPU.sub] hh ^ (a+b) :=
  (hx.mul hy).trans (.of_ev_eq ((Fact.out : Scale.Ok).pos.mono
    fun hp => (Real.rpow_add hp ..).symm))

variable [NonUnitalSeminormedRing E] {x y : Hy E}

lemma mul [Fact Scale.Ok] (hx : Cost a x) (hy : Cost b y) :
    Cost (a+b) (x*y) :=
  of_le (of_real (product hx.bound hy.bound)) (.of_forall (norm_mul_le ..))

lemma mul_left (hx : Cost 0 x) (hy : Cost b y) : Cost b (x*y) :=
  of_le (of_real (hx.bound_one.mul_left hy.bound)) (.of_forall (norm_mul_le ..))

lemma mul_right (hx : Cost a x) (hy : Cost 0 y) : Cost a (x*y) :=
  of_le (of_real (hx.bound.mul_right hy.bound_one)) (.of_forall (norm_mul_le ..))

lemma mul_diff {x' y' : Hy E} (hx : Cost 0 x) (hy' : Cost 0 y')
    (hdx : Cost a (x-x')) (hdy : Cost a (y-y')) :
    Cost a (x*y - x'*y') := by
  refine ((hx.mul_left hdy).add (hdx.mul_right hy')).congr (.of_forall ?_)
  intro
  rw [mul_sub, sub_mul, sub_add_sub_cancel]

end

section

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SMulZeroClass E F] [IsBoundedSMul E F] {x : Hy E} {y : Hy F}

lemma smul [Fact Scale.Ok] (hx : Cost a x) (hy : Cost b y) :
    Cost (a+b) (x • y) :=
  of_le (of_real (product hx.bound hy.bound)) (.of_forall (norm_smul_le ..))

lemma smul_left (hx : Cost 0 x) (hy : Cost b y) : Cost b (x • y) :=
  of_le (of_real (hx.bound_one.mul_left hy.bound)) (.of_forall (norm_smul_le ..))

lemma smul_right (hx : Cost a x) (hy : Cost 0 y) : Cost a (x • y) :=
  of_le (of_real (hx.bound.mul_right hy.bound_one)) (.of_forall (norm_smul_le ..))

end

section

variable [SeminormedRing E] [NormOneClass E] {x : Hy E} {n : Hy ℕ}

lemma pow [Fact Scale.Ok] (hx : Cost a x) (hn : Std YY n) :
    Cost (a * n) (x ^ n) := by
  refine of_le (of_real ?_) (.of_forall (norm_pow_le ..))
  refine (hx.bound.pow_of_closed (sub_powers hn)).trans (.of_ev_eq ?_)
  exact (Fact.out : Scale.Ok).pos.mono fun hp => (Real.rpow_mul_natCast hp.le ..).symm

lemma pow_zero_cost (hx : Cost 0 x) (hn : Std YY n) : Cost 0 (x ^ n) :=
  of_le (of_real_one (sub_powers hn hx.bound_one)) (.of_forall (norm_pow_le ..))

end

section

open scoped ComplexConjugate
variable {x : Hy ℝ} {z : Hy ℂ}

lemma ofReal (hx : Cost a x) : Cost (E := ℂ) a ↑x :=
  hx.of_norm_eq (.of_forall (Complex.norm_real _))

lemma re (hz : Cost a z) : Cost a z.re :=
  hz.of_norm_le (.of_forall (Complex.abs_re_le_norm _))

lemma im (hz : Cost a z) : Cost a z.im :=
  hz.of_norm_le (.of_forall (Complex.abs_im_le_norm _))

lemma «conj» (hz : Cost a z) : Cost a (conj z) :=
  hz.of_norm_eq (.of_forall (Complex.norm_conj _))

end

end Cost

namespace ExactCost

variable {x y : Hy ℝ}

lemma cost (hx : ExactCost a x) : Cost a x := .of_real hx.upper

lemma same (hx : ExactCost a x) : x ≐[sub] hh ^ a := ⟨hx.upper, hx.lower⟩

lemma mk' (hx : Ev (0 < x)) (g : x ≐[sub] hh ^ a) : ExactCost a x := ⟨hx, g.1, g.2⟩

lemma of_same (hx : ExactCost a x) (hy : Ev (0 < y)) (h : y ≐[sub] x) :
    ExactCost a y :=
  ⟨hy, h.1.trans hx.upper, hx.lower.trans h.2⟩

lemma of_eq (hx : ExactCost a x) (h : Ev (y = x)) : ExactCost a y := by
  refine hx.of_same ?_ ⟨.of_ev_eq h, .of_ev_eq (h.mono Eq.symm)⟩
  filter_upwards [hx.pos, h] with i p e using e.symm ▸ p

lemma shift (hx : ExactCost a x) (h : Ev (a = b)) : ExactCost b x :=
  ⟨hx.pos, hx.upper.trans (.of_ev_eq (h.mono (congrArg _))),
    Budget.Bound.trans (.of_ev_eq (h.mono fun e => congrArg _ e.symm)) hx.lower⟩

lemma std (hx : Std YY x) (h : Ev (0 < x)) : ExactCost 0 x := by
  refine ⟨h, (Cost.std hx).real, ?_⟩
  simpa only [Real.rpow_zero] using
    (Budget.Bound.of_ev_eq (h.mono fun p => (inv_mul_cancel₀ p.ne').symm)).trans
      ((Cost.std (hx.map (·⁻¹))).real_one.mul_left .rfl)

lemma const {x : ℝ} (hx : 0 < x) : ExactCost 0 x := .std (.const _) (.of_forall hx)

variable [Fact Scale.Ok]

lemma base (a : Hy ℝ) : ExactCost a (hh ^ a) :=
  ⟨(Fact.out : Scale.Ok).rpow_pos a, .rfl, .rfl⟩

lemma scale : ExactCost 1 hh := by simpa only [Real.rpow_one] using base 1

lemma rpow (hx : ExactCost a x) (hb : Std YY b) :
    ExactCost (a*b) (x ^ b) := by
  have H : Scale.Ok := Fact.out
  have e : Ev ((hh ^ a) ^ b = hh ^ (a*b)) :=
    H.pos.mono fun hp => (Real.rpow_mul hp.le ..).symm
  exact ((base _).of_eq e).of_same (hx.pos.mono fun hp => Real.rpow_pos_of_pos hp _)
    (hx.same.rpow sub_powers hb hx.pos (H.rpow_pos _))

lemma inv (hx : ExactCost a x) : ExactCost (-a) x⁻¹ := by
  simpa only [mul_neg_one, Real.rpow_neg_one] using hx.rpow (.const (-1))

lemma pow (hx : ExactCost a x) {n : Hy ℕ} (hn : Std YY n) :
    ExactCost (a*n) (x ^ n) := by
  simpa only [Real.rpow_natCast] using hx.rpow (hn.map Nat.cast)

lemma mul (hx : ExactCost a x) (hy : ExactCost b y) :
    ExactCost (a+b) (x*y) := by
  refine ⟨?_, (hx.cost.mul hy.cost).real, ?_⟩
  · filter_upwards [hx.pos, hy.pos] with i p q using mul_pos p q
  · exact Budget.Bound.trans
      (.of_ev_eq ((Fact.out : Scale.Ok).pos.mono fun p => Real.rpow_add p ..))
      (hx.lower.mul hy.lower)

lemma div (hx : ExactCost a x) (hy : ExactCost b y) : ExactCost (a-b) (x/y) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using hx.mul hy.inv

end ExactCost

namespace Cost

variable [Fact Scale.Ok] {y : Hy ℝ}

lemma div {x : Hy ℝ} (hx : Cost a x) (hy : ExactCost b y) : Cost (a-b) (x/y) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using hx.mul hy.inv.cost

lemma div_ofReal {x : Hy ℂ} (hx : Cost a x) (hy : ExactCost b y) :
    Cost (a-b) (x/y) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv, Complex.ofReal_inv]
    using hx.mul hy.inv.cost.ofReal

variable [SeminormedAddGroup E] {x : Hy E}

omit [Fact Scale.Ok] in
lemma le (hx : Cost a x) (hy : ExactCost a y) : ‖x‖ ≲[CPU.sub] y :=
  hx.bound.trans hy.lower

lemma strict (hx : Cost a x) (hy : ExactCost b y)
    (h : Ev (b < a)) (ha : Std YY a) (hb : Std YY b) : ‖x‖ ≺[CPU.sub] y :=
  fun h' => ((Fact.out : Scale.Ok).rpow_lt_rpow ha hb).mpr h
    (hy.lower.trans (h'.trans hx.bound))

lemma norm_lt (hx : Cost a x) (hy : ExactCost b y)
    (h : Ev (b < a)) (ha : Std YY a) (hb : Std YY b) : Ev (‖x‖ < y) := by
  filter_upwards [(hx.strict hy h ha hb).strict.lt, hy.pos] with i e p
  exact (le_abs_self _).trans_lt (e.trans_eq (abs_of_pos p))

lemma lt {x : Hy ℝ} (hx : Cost a x) (hy : ExactCost b y)
    (h : Ev (b < a)) (ha : Std YY a) (hb : Std YY b) : Ev (x < y) :=
  (hx.norm_lt hy h ha hb).mono fun e => (le_abs_self _).trans_lt e

end Cost

/-! ## Averages -/

namespace Cost

variable {α : Type*}

section
variable [SeminormedAddCommGroup E] {s : Hy (Finset α)} {f g : Hy (α → E)}

lemma sum_card (hs : Cost (E := ℝ) 0 ↑s.card)
    (h : ∀ x : Hy α, Ev (x ∈ s) → Cost a (f x)) : Cost a (∑ x ∈ s, f x) :=
  .of_bound (.norm_sum_of_card hs.real_one h)

lemma sum (hs : Std YY s)
    (h : ∀ x : Hy α, Ev (x ∈ s) → Cost a (f x)) : Cost a (∑ x ∈ s, f x) :=
  sum_card (.std (hs.map (fun s => (s.card : ℝ)))) h

lemma sum_big [Fact Scale.Ok] (hs : Cost (E := ℝ) b ↑s.card)
    (h : ∀ x : Hy α, Ev (x ∈ s) → Cost a (f x)) :
    Cost (b+a) (∑ x ∈ s, f x) :=
  .of_bound (.norm_sum fun x hx => (hs.mul (h x hx).norm).real)

lemma sum_diff (hs : Std YY s)
    (h : ∀ x : Hy α, Ev (x ∈ s) → Cost a (f x - g x)) :
    Cost a ((∑ x ∈ s, f x) - ∑ x ∈ s, g x) := by
  simpa only [Finset.sum_sub_distrib] using sum hs (f := fun x => f x - g x) h

lemma sum_big_diff [Fact Scale.Ok] (hs : Cost (E := ℝ) b ↑s.card)
    (h : ∀ x : Hy α, Ev (x ∈ s) → Cost a (f x - g x)) :
    Cost (b+a) ((∑ x ∈ s, f x) - ∑ x ∈ s, g x) := by
  simpa only [Finset.sum_sub_distrib] using sum_big hs (f := fun x => f x - g x) h

end

/-- Weighted sum bound, using no cost for the number of terms
when the first factor has the corresponding total variation bound. -/
lemma sum_weight [NonUnitalNormedRing E]
    {s : Hy (Finset α)} {f g : Hy (α → E)}
    (hf : Cost 0 (∑ x ∈ s, ‖f x‖))
    (hg : ∀ x : Hy α, Ev (x ∈ s) → Ev (f x ≠ 0) → Cost a (g x)) :
    Cost a (∑ x ∈ s, f x * g x) := by
  classical
  by_cases he : Ev (∀ x ∈ s, f x = 0)
  · exact .of_zero (he.mono fun he => Finset.sum_eq_zero fun x hx => by rw [he _ hx, zero_mul])
  have hre : Ev (∃ x, x ∈ s ∧ f x ≠ 0 ∧ ∀ y ∈ s, f y ≠ 0 → ‖g y‖ ≤ ‖g x‖) := by
    refine (ev_not.mpr he).mono ?_
    intro _ he
    push Not at he
    obtain ⟨x,hx⟩ := (s.filter (fun x => f x ≠ 0)).exists_max_image (fun x => ‖g x‖)
      (he.imp fun x h => Finset.mem_filter.mpr h)
    exact ⟨x,(Finset.mem_filter.mp hx.1).1,(Finset.mem_filter.mp hx.1).2,
      fun y h h' => hx.2 y (Finset.mem_filter.mpr ⟨h,h'⟩)⟩
  obtain ⟨x,hx⟩ := ev_exists.mp hre
  refine (hf.mul_left (hg x hx.left hx.right.left).norm).of_le (hx.mono ?_)
  intro _ hx
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun y hy => (norm_mul_le ..).trans ?_)
  by_cases e : f y = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (hx.2.2 y hy e) (norm_nonneg _)

lemma prod_unit [NormedCommRing E] [NormOneClass E]
    {s : Hy (Finset α)} {f : Hy (α → E)} (hs : Std YY s)
    (h : ∀ x : Hy α, Ev (x ∈ s) → Cost 0 (f x)) :
    Cost 0 (∏ x ∈ s, f x) := by
  by_cases he : Ev (s = ∅)
  · exact (const 1).of_eq (he.mono fun he => by rw [he, Finset.prod_empty])
  obtain ⟨x,hx⟩ := ev_exists.mp ((ev_not.mpr he).mono fun he =>
    s.exists_max_image (fun x => ‖f x‖) (Finset.nonempty_iff_ne_empty.mpr he))
  refine ((h x hx.left).norm.pow_zero_cost (hs.map Finset.card)).of_le (hx.mono fun hx => ?_)
  rw [← Finset.prod_const]
  exact (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hx.2)

section
open MeasureTheory
variable [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Hy (Measure α)} {s : Hy (Set α)} {f : Hy (α → E)}

lemma setIntegral (hs : Ev (μ s < ⊤))
    (h : ∀ x : Hy α, Ev (x ∈ s) → Cost a (μ.real s * ‖f x‖)) :
    Cost a (∫ x in s, f x ∂μ) :=
  .of_bound (.norm_setIntegral hs fun x hx => (h x hx).real)

lemma intervalIntegral {u v : Hy ℝ} {f : Hy (ℝ → E)}
    (h : ∀ x : Hy ℝ, Ev (x ∈ Set.uIoc u v) → Cost a (|v-u| * ‖f x‖)) :
    Cost a (∫ x in u..v, f x) :=
  .of_bound (.norm_intervalIntegral fun x hx => (h x hx).real)

lemma integral (hs : Ev (μ s < ⊤))
    (he : Ev (∀ x ∉ s, f x = 0))
    (h : ∀ x : Hy α, Ev (x ∈ s) → Cost a (μ.real s * ‖f x‖)) :
    Cost a (∫ x, f x ∂μ) :=
  .of_bound (.norm_integral hs he fun x hx => (h x hx).real)

end

end Cost

/-! ## Examples -/

section
open scoped Ultra.UPar
variable [Fact Scale.Ok] {x y : Hy ℂ} {t : Hy ℝ}

/- Split into cost operations, leaving `Ev` goals.
   `upar` for exponent arithmetic (no context unless specified).
   `.mono` spends slack; `.mul_left` and `.mul_right` preserve costs. -/

example (hx : Cost (2*ι) x) (hy : Cost 0 y) (ht : ExactCost ι t) :
    Cost (0.8*ι) (3 * (x*y) / t) :=
  (((Cost.const _).mul_left (hx.mul_right hy)).div_ofReal ht).mono (by upar)

/- When the goal is still in `≲[sub]` form use `.bound`.
   `ExactCost.base` for `hh ^ a`. -/

example (hx : ‖x‖ ≲[sub] 1) : ‖x * (hh ^ ι : ℝ)‖ ≲[sub] hh ^ ι :=
  ((Cost.of_one hx).mul_left (ExactCost.base _).cost.ofReal).bound

/- Costs accept real values directly; `.real` gives
   `x ≲[sub] hh ^ a` (no norm). -/

example (ht : t ≲[sub] hh ^ ι) (hx : Cost 0 x) :
    |t| * ‖x‖ ≲[sub] hh ^ ι :=
  ((Cost.of_real ht).abs.mul_right hx.norm).real

/- Strict comparison uses standard exponents. -/

example (hx : Cost ι x) : Ev (‖x‖ < 1) :=
  hx.norm_lt (.const one_pos) (by upar) (by upar) (by upar)

/- Algebraic identities: `.of_eq` leaves an `Ev` equality;
   `.of_le` leaves a norm inequality. -/

example (hx : Cost 0 x) (hy : Cost ι (x-y)) : Cost ι (x^2 - x*y) := by
  refine (hx.mul_left hy).of_eq (.of_forall ?_)
  intro
  rw [sq, mul_sub]

/- Spell out types to disambiguate. Immediately within a Hy
   argument `(i:ℝ)` won't work; use e.g.`id (i:ℝ)`. -/

example {n : Hy ℕ} (hn : Std YY n) (hx : Cost ι x) :
    Cost ι (∑ i ∈ Finset.range n, x * i) := by
  refine Cost.sum (hn.map Finset.range) (fun i hi => ?_)
  have hi' : Std YY i := hn.of_le (hi.mono fun hi => (Finset.mem_range.mp hi).le)
  have h : Cost 0 (id (i:ℂ)) := .std (hi'.map Nat.cast)
  exact hx.mul_right h

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
