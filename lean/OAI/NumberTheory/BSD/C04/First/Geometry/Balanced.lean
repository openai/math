module
public import OAI.NumberTheory.RankCircuits.EC.Ratio
public import OAI.NumberTheory.RankCircuits.EC.Weight

/-!
# Expanding balanced words of theta factors

If a weighted sum of rank-one widths equals a diagonal width, all bicharacter
and quadratic factors from the one-dimensional calculus transport to that
diagonal width. Used for trace, period, rationality and metric identities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC

variable {ι : Type*} [Fintype ι] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Evaluate a row in any additive group. -/
def run (v : ι → ℤ) (x : ι → A) : A := ∑ i, v i • x i

@[simp] lemma run_zero (v : ι → ℤ) : run v (0 : ι → A) = 0 := by simp [run]

lemma run_add (v : ι → ℤ) (x y : ι → A) :
    run v (x+y) = run v x + run v y := by
  simp [run, Finset.sum_add_distrib]

lemma run_map {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (v : ι → ℤ) (x : ι → A) (f : F) :
    run v (fun i => f (x i)) = f (run v x) := by simp [run]

lemma run_single [DecidableEq ι] (v : ι → ℤ) (i : ι) (y : A) :
    run v (Pi.single i y) = v i • y := by simp [run, Pi.single_apply, smul_ite]

variable {α : Type*} [Fintype α]

/-- The shape equation. -/
structure Balance (d : α → ℤ) (v : α → ι → ℤ) (D : ι → ℤ) : Prop where
  diag : ∀ i, ∑ a, d a * v a i ^ 2 = D i
  off : ∀ i j, i ≠ j → ∑ a, d a * v a i * v a j = 0

/-- Contribution of shifts `z` along base variable `i`. -/
def drift (d : α → ℤ) (v : α → ι → ℤ) (z : α → A) (i : ι) : A :=
  ∑ a, (d a * v a i) • z a

omit [Fintype ι] in
lemma drift_map {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (d : α → ℤ) (v : α → ι → ℤ) (z : α → A) (f : F) (i : ι) :
    drift d v (fun a => f (z a)) i = f (drift d v z i) := by simp [drift]

variable {d : α → ℤ} {v : α → ι → ℤ} {D : ι → ℤ}

lemma Balance.drift_run (h : Balance d v D) (x : ι → A) (i : ι) :
    drift d v (fun a => run (v a) x) i = D i • x i := by
  simp only [drift, run, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single i]
  · simpa only [mul_assoc, ← pow_two] using congrArg (· • x i) (h.diag i)
  · intro j _ hj
    rw [h.off i j (Ne.symm hj), zero_smul]
  · simp

variable {M : Type*} [CommGroupWithZero M]

lemma drift_left (d : α → ℤ) (v : α → ι → ℤ) (b : Bichar A M) (z : α → A) (x : ι → A) :
    ∏ a, b (z a) (run (v a) x) ^ d a =
      ∏ i, b (drift d v z i) (x i) := by
  simp only [run, drift, b.sum_right, b.sum_left, b.zsmul_right, b.zsmul_left,
    ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  simp_rw [mul_comm _ (d _)]

lemma drift_right (d : α → ℤ) (v : α → ι → ℤ) (b : Bichar A M) (x : ι → A) (z : α → A) :
    ∏ a, b (run (v a) x) (z a) ^ d a =
      ∏ i, b (x i) (drift d v z i) :=
  drift_left d v
    (⟨fun s t => b t s, fun _ _ => b.ne_zero _ _,
      fun _ _ _ => b.add_right .., fun _ _ _ => b.add_left ..⟩ : Bichar A M) z x

lemma Balance.bichar (h : Balance d v D) (b : Bichar A M) (x y : ι → A) :
    ∏ a, b (run (v a) x) (run (v a) y) ^ d a =
      ∏ i, b (x i) (y i) ^ D i := by
  rw [drift_left]
  simp_rw [h.drift_run, b.zsmul_left]

omit [Fintype α] in
lemma zprod {x : M} (hx : x ≠ 0) (s : Finset α) (n : α → ℤ) :
    ∏ i ∈ s, x ^ n i = x ^ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

omit [Fintype ι] in
lemma Balance.diag_pow (h : Balance d v D) {x : M} (hx : x ≠ 0) (i : ι) :
    ∏ a, (x ^ (v a i ^ 2)) ^ d a = x ^ D i := by
  simp_rw [← zpow_mul, mul_comm _ (d _)]
  rw [zprod hx, h.diag]

lemma Balance.quad (h : Balance d v D) (f : A → M) (b : Bichar A M)
    (f_ne : ∀ x, f x ≠ 0) (f_add : ∀ x y, f (x+y) = f x * f y * b x y)
    (f_smul : ∀ (k : ℤ) x, f (k • x) = f x ^ (k ^ 2)) (x : ι → A) :
    ∏ a, f (run (v a) x) ^ d a =
      ∏ i, f (x i) ^ D i := by
  classical
  let P (y : ι → A) := ∏ a, f (run (v a) y) ^ d a = ∏ i, f (y i) ^ D i
  have zero : f 0 = 1 := by simpa using f_smul 0 0
  have add (x y : ι → A) (hx : P x) (hy : P y) : P (x+y) := by
    unfold P at *

    simp only [run_add, Pi.add_apply, f_add, mul_zpow, Finset.prod_mul_distrib]
    rw [hx, hy, h.bichar]
  have single (i : ι) (z : A) : P (Pi.single i z) := by
    unfold P
    simp_rw [run_single, f_smul]
    rw [h.diag_pow (f_ne z), Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, zero]
    · simp
  change P x
  rw [← Finset.univ_sum_single x]
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp [P, zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add _ _ (single ..) ih

/-! ### Multivariable trace and words -/

variable (T : Theta)

/-- Theta cover function in several variables. -/
abbrev Raw (ι : Type*) := (ι → Z) → ℂ

/-- Trace of diagonal-width section `s` at center `x` and increment `t`. -/
def tr (D : ι → ℤ) (s : Raw ι) (x : ι → Z) (t : ι → ℂ) : ℂ :=
  let y := fun i => T.chart.symm (t i)
  s (x+y) / ∏ i, T.changeAt (D i) 0 (x i) (y i)

/-- Value in shifted gauge whose label term is to cancel. -/
def twist (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) : ℂ :=
  f (x+z) / phase z x ^ d

@[simp] lemma twist_zero (d : ℤ) (f : Z → ℂ) (x : Z) :
    twist d 0 f x = f x := by simp [twist]

def twistTr (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) (t : ℂ) : ℂ :=
  T.trace d 0 f (x+z) t / phase z x ^ d

@[simp] lemma twistTr_zero (d : ℤ) (f : Z → ℂ) (x : Z) (t : ℂ) :
    twistTr T d 0 f x t = T.trace d 0 f x t := by simp [twistTr]

def word (d : α → ℤ) (v : α → ι → ℤ) (z : α → Z) (f : α → Z → ℂ) : Raw ι :=
  fun x => ∏ a, twist (d a) (z a) (f a) (run (v a) x)

variable {z : α → Z} {f : α → Z → ℂ}

lemma Balance.change_at (h : Balance d v D) (hz : ∀ i, pr (drift d v z i) = 0) (x y : ι → Z) :
    ∏ a, T.changeAt (d a) 0 (run (v a) x + z a) (run (v a) y) =
      (∏ i, T.changeAt (D i) 0 (x i) (y i)) * ∏ a, phase (z a) (run (v a) y) ^ d a := by
  simp only [Theta.changeAt, Bichar.zero_left, mul_one, Bichar.add_left,
    mul_zpow, Finset.prod_mul_distrib]
  rw [h.bichar, h.bichar, drift_left, drift_left]
  simp only [T.frame_period (hz _), mul_assoc]

lemma Balance.trace (h : Balance d v D) (hz : ∀ i, pr (drift d v z i) = 0)
    (x : ι → Z) (t : ι → ℂ) :
    tr T D (word d v z f) x t =
      ∏ a, twistTr T (d a) (z a) (f a) (run (v a) x) (run (v a) t) := by
  simp only [tr, word, twist, twistTr, Theta.trace, run_add, ← run_map, Finset.prod_div_distrib,
    phase.add_right, mul_zpow, Finset.prod_mul_distrib]
  rw [h.change_at T hz]
  simp_rw [add_right_comm (run _ x) _ (z _)]
  ring

lemma twistTr_period {d : ℤ} {z : Z} {f : Z → ℂ} (hf : Period d f) {l : Z} (hl : pr l = 0)
    (x : Z) (t : ℂ) :
    twistTr T d z f (l+x) t =
      (mult l x ^ d * (phase l z ^ d)^2) * twistTr T d z f x t := by
  rw [twistTr, add_assoc, T.trace_period hf hl, mult_add_right,
    phase.add_right, phase_swap z l, twistTr]
  mon_eq

lemma twist_period {d : ℤ} {z : Z} {f : Z → ℂ} (hf : Period d f) {l : Z} (hl : pr l = 0)
    (x : Z) :
    twist d z f (l+x) =
      (mult l x ^ d * (phase l z ^ d)^2) * twist d z f x := by
  rw [twist, add_assoc, hf hl, mult_add_right, phase.add_right, phase_swap z l, twist]
  mon_eq

lemma period_run (v : ι → ℤ) {l : ι → Z} (hl : ∀ i, pr (l i) = 0) :
    pr (run v l) = 0 := by simp [run, hl]

lemma Balance.word_period [DecidableEq ι] (h : Balance d v D)
    (hz : ∀ i, pr (drift d v z i) = 0) (hf : ∀ a, Period (d a) (f a))
    (x : ι → Z) (i : ι) {l : Z} (hl : pr l = 0) :
    word d v z f (Pi.single i l + x) =
      mult l (x i) ^ D i * word d v z f x := by
  have hl' (j) : pr ((Pi.single i l : ι → Z) j) = 0 := by
    by_cases j = i <;> simp [*]

  unfold word
  simp only [run_add, twist_period (hf _) (period_run _ hl'), mult, mul_zpow, Finset.prod_mul_distrib]
  rw [h.bichar, Finset.prod_eq_single i (f := fun j => phase ((Pi.single i l : ι → Z) j) (x j) ^ D j),
    Finset.prod_pow, drift_right]
  · simp_rw [run_single, eps_zsmul]
    rw [h.diag_pow (eps_ne _), ← Finset.prod_pow]
    simp only [phase_sq_period (hl' _) (hz _), Finset.prod_const_one, mul_one, Pi.single_eq_same]
  · intro j _ hj; simp [hj]
  · simp

def Separate [DecidableEq ι] (D : ι → ℤ) (s : Raw ι) : Prop :=
  ∀ i x, T.Sec (D i) 0 (fun y => s (Function.update x i y))

lemma single_trace [DecidableEq ι] (D : ι → ℤ) (s : Raw ι) (i : ι) (x : ι → Z) (y : Z) (t : ℂ) :
    T.trace (D i) 0 (fun u => s (Function.update x i u)) y t =
      tr T D s (Function.update x i y) (Pi.single i t) := by
  simp only [Theta.trace, tr]
  congr 1
  · congr 1
    funext j
    by_cases hj : j = i <;> simp [hj]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj, Theta.changeAt]
    · simp

lemma Balance.separate [DecidableEq ι] (h : Balance d v D)
    (hz : ∀ i, pr (drift d v z i) = 0) (hf : ∀ a, T.Sec (d a) 0 (f a)) :
    Separate T D (word d v z f) := by
  intro i x
  constructor
  · intro l hl y
    have he : Function.update x i (l+y) =
        (Pi.single i l : ι → Z) + Function.update x i y := by
      funext j; by_cases j = i <;> simp [*]
    dsimp only
    rw [he, h.word_period hz (fun a => (hf a).per) _ _ hl, Function.update_self]
  · intro y
    unfold Theta.Hol
    rw [show T.trace (D i) 0 _ y = _ from funext (single_trace T D _ i x y)]
    simp_rw [h.trace T hz, run_single]
    apply Finset.analyticAt_fun_prod
    intro a _

    simp only [twistTr, div_eq_mul_inv, zsmul_eq_mul]
    apply AnalyticAt.mul _ analyticAt_const
    refine AnalyticAt.comp (f := ((v a i : ℂ) * ·)) (g := T.trace _ _ _ _) ?_ (analyticAt_const.mul analyticAt_id)
    simp only [mul_zero]; exact ((hf a).hol _).ana

/-! ### Automorphisms -/

section

variable (E : Model) {g : ℂ ≃+* ℂ}

lemma ratio_smul (n : ℤ) (x : E.Match g) :
    E.ratio (n • x) = E.ratio x ^ (n ^ 2) := by
  cases n with
  | ofNat n =>
    rw [show Int.ofNat n = (n : ℤ) from rfl]
    simpa only [← Int.natCast_pow, zpow_natCast, natCast_zsmul] using E.ratio_nsmul n x
  | negSucc n =>
    rw [show Int.negSucc n = -(n.succ : ℤ) from rfl, neg_smul, neg_sq, E.ratio_neg]
    simpa only [← Int.natCast_pow, zpow_natCast, natCast_zsmul] using E.ratio_nsmul (n+1) x

def Respects (g : ℂ ≃+* ℂ) (d : ℤ) (f : Z → ℂ) : Prop :=
  ∀ x : E.Match g, g (f (E.first x)) = E.ratio x ^ d * f (E.second x)

def RespectsM (g : ℂ ≃+* ℂ) (D : ι → ℤ) (s : Raw ι) : Prop :=
  ∀ x : ι → E.Match g, g (s (fun i => E.first (x i))) =
    (∏ i, E.ratio (x i) ^ D i) * s (fun i => E.second (x i))

lemma phase_polar (d : α → ℤ) (v : α → ι → ℤ) (z : α → E.Match g)
    (hz : ∀ i, E.point (drift d v z i) = 0) (x : ι → E.Match g) :
    ∏ a, E.polar g (run (v a) x) (z a) ^ d a =
      g (∏ a, phase (E.first (z a)) (E.first (run (v a) x)) ^ d a)
       / ∏ a, phase (E.second (z a)) (E.second (run (v a) x)) ^ d a := by
  rw [drift_right]
  simp_rw [← run_map]
  rw [drift_left, drift_left]
  simp_rw [drift_map]
  rw [map_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => E.cross_period _ (hz i)

lemma Balance.respects (h : Balance d v D)
    (hz : ∀ i, pr (drift d v z i) = 0)
    (hf : ∀ a, Respects E g (d a) (f a))
    (hfix : ∀ a, E.auto g (pr (z a)) = pr (z a))
    (hlead : ∀ a, g (E.T.lead (z a)) = E.T.lead (z a)) :
    RespectsM E g D (word d v z f) := by
  intro x
  let w (a : α) : E.Match g := ⟨(z a, z a), hfix a⟩
  have e₁ (a) : E.first (w a) = z a := rfl
  have e₂ (a) : E.second (w a) = z a := rfl
  have e₃ (a) : E.ratio (w a) = 1 := by simp [Model.ratio, e₁, e₂, hlead]
  have e (a) (u : E.Match g) :
      g (f a (E.first u + z a)) =
        (E.ratio u * E.polar g u (w a)) ^ d a * f a (E.second u + z a) := by
    simpa only [map_add, E.ratio_add, e₁, e₂, e₃, mul_one] using hf a (u + w a)
  simp only [word, twist, run_map, Finset.prod_div_distrib, map_div₀]
  rw [map_prod]
  simp_rw [e, mul_zpow, Finset.prod_mul_distrib]
  rw [h.quad E.ratio (E.polar g) E.ratio_ne E.ratio_add (ratio_smul E),
    phase_polar]
  · simp_rw [e₁, e₂]
    suffices ∀ a b c d : ℂ, b ≠ 0 → a * (b/c) * d / b = a * (d/c) from
      this _ _ _ _ ((map_ne_zero g).mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (phase.ne_zero _ _)))
    intro a b c d hb; mon_eq [hb]
  · intro i
    rw [← E.pr_first, ← drift_map]; exact hz i

end

/-! ### Metric -/

variable (E : Geo) (w : World)

/-- Canonical norm of a unary theta section at a point. -/
def fee (d : ℤ) (f : Z → ℂ) (x : Z) : ℝ :=
  w.v (f x) / E.weight w d 0 x

def feeM (D : ι → ℤ) (s : Raw ι) (x : ι → Z) : ℝ :=
  w.v (s x) / ∏ i, E.weight w (D i) 0 (x i)

def metrPolar : Bichar Z ℝ where
  toFun x y := Real.exp (E.polarN w (pr x) (pr y))
  nz _ _ := Real.exp_ne_zero _
  left x y z := by
    rw [E.polarN_swap, map_add, map_add, Real.exp_add, E.polarN_swap, E.polarN_swap _ (pr z)]
  right x y z := by rw [map_add, map_add, Real.exp_add]

lemma Balance.fee_word (h : Balance d v D) (hz : ∀ a, IsOfFinAddOrder (pr (z a))) (x : ι → Z) :
    feeM E w D (word d v z f) x =
      ∏ a, fee E w (d a) (f a) (run (v a) x + z a) := by
  have eexp (x : ℝ) (n : ℤ) : Real.exp (n * x) = Real.exp x ^ n := by
    exact_mod_cast Complex.exp_int_mul x n
  unfold feeM word twist fee
  rw [map_prod, Finset.prod_div_distrib]

  simp only [map_div₀, map_zpow₀, World.v_phase, one_zpow, div_one,
    E.weight_zero, map_add, E.logN_add_tors w _ (hz _), eexp]
  rw [h.quad (fun z => Real.exp (E.logN w (pr z))) (metrPolar E w) (fun _ => Real.exp_ne_zero _)]
  · intro x y
    rw [show metrPolar E w x y = Real.exp (E.polarN w (pr x) (pr y)) from rfl,
      E.polarN_def, map_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  · intro n x
    rw [map_zsmul, (E.quad w).zsmul, ← eexp]
    norm_num

/-! ### Elementary calculations -/

omit [AddCommGroup A] in
lemma tr_sum (s : Finset A) (u : A → Raw ι) (x : ι → Z) (t : ι → ℂ) :
    tr T D (fun y => ∑ a ∈ s, u a y) x t = ∑ a ∈ s, tr T D (u a) x t := by
  simp [tr, Finset.sum_div]

lemma tr_const_mul (c : ℂ) (u : Raw ι) (x : ι → Z) (t : ι → ℂ) :
    tr T D (fun y => c * u y) x t = c * tr T D u x t := by simp [tr, mul_div_assoc]

lemma tr_prod (u : ι → Z → ℂ) (x : ι → Z) (t : ι → ℂ) :
    tr T D (fun y => ∏ i, u i (y i)) x t =
      ∏ i, T.trace (D i) 0 (u i) (x i) (t i) := by
  simp [tr, Theta.trace, Finset.prod_div_distrib]

lemma feeM_prod (u : ι → Z → ℂ) (x : ι → Z) :
    feeM E w D (fun y => ∏ i, u i (y i)) x =
      ∏ i, fee E w (D i) (u i) (x i) := by
  simp [fee, feeM, Finset.prod_div_distrib]

lemma fee_nonneg (d : ℤ) (u : Z → ℂ) (x : Z) : 0 ≤ fee E w d u x :=
  div_nonneg (w.v.nonneg _) (E.weight_pos ..).le

lemma feeM_nonneg (u : Raw ι) (x : ι → Z) : 0 ≤ feeM E w D u x :=
  div_nonneg (w.v.nonneg _) (Finset.prod_nonneg fun _ _ => (E.weight_pos ..).le)

lemma twist_pow (n : ℕ) (z : Z) (f : Z → ℂ) (x : Z) :
    twist n z (fun y => f y ^ n) x = twist 1 z f x ^ n := by
  simp only [twist, div_pow, zpow_natCast, zpow_one]

lemma twistTr_pow (n : ℕ) (z : Z) (f : Z → ℂ) (x : Z) (t : ℂ) :
    twistTr T n z (fun y => f y ^ n) x t = twistTr T 1 z f x t ^ n := by
  simp [twistTr, Theta.trace, Theta.changeAt, div_pow]

lemma fee_pow (n : ℕ) (f : Z → ℂ) (x : Z) :
    fee E w n (fun y => f y ^ n) x = fee E w 1 f x ^ n := by
  simp [fee, div_pow, E.weight_zero, Real.exp_nat_mul]

lemma twistTr_analytic (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) (hf : T.Sec d 0 f) :
    AnalyticAt ℂ (twistTr T d z f x) 0 := by
  unfold twistTr
  simp_rw [div_eq_mul_inv]
  exact (hf.hol _).ana.mul analyticAt_const

end OAI.NumberTheory.BSD.C04.First.GeoInj
