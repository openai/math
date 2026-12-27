module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

/-!
# Two-speed asymptotic comparison
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open Filter Real Topology Asymptotics

namespace BSD.Speed

/-- Background scales. -/
structure Scale {ι : Type*} (l : Filter ι) where
  fast : ι → ℝ
  slow : ι → ℝ
  fast_top : Tendsto fast l atTop
  slow_top : Tendsto slow l atTop
  gap : Tendsto (fun i => log (slow i) / log (fast i)) l (𝓝 0)

variable {ι : Type*} {l : Filter ι}

noncomputable abbrev dyadic : Scale (atTop (α := ℕ)) where
  fast n := 2 ^ n
  slow n := n
  fast_top := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  slow_top := tendsto_natCast_atTop_atTop
  gap := by
    simp_rw [log_pow, div_mul_eq_div_div]
    simpa only [zero_div] using!
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).div_const
        (log 2)


noncomputable abbrev polyScale {x : ι → ℝ} (h : Tendsto x l atTop) : Scale l where
  fast := x
  slow i := log (x i)
  fast_top := h
  slow_top := tendsto_log_atTop.comp h
  gap := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_atTop.comp h)

noncomputable abbrev expScale {x : ι → ℝ} (h : Tendsto x l atTop) : Scale l where
  fast i := exp (x i)
  slow := x
  fast_top := tendsto_exp_atTop.comp h
  slow_top := h
  gap := by simp_rw [log_exp]; exact isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h

noncomputable abbrev polyℕ := polyScale tendsto_natCast_atTop_atTop
noncomputable abbrev expℕ := expScale tendsto_natCast_atTop_atTop
noncomputable abbrev polyℝ := polyScale (x := fun x => x) tendsto_id
noncomputable abbrev expℝ := expScale (x := fun x => x) tendsto_id

def LexLT (a b c d : ℝ) := a < c ∨ a = c ∧ b < d
def LexLE (a b c d : ℝ) := a < c ∨ a = c ∧ b ≤ d

variable (S : Scale l) {f g : ι → ℝ} {a b c d : ℝ}

noncomputable def Scale.level (a b : ℝ) (i : ι) :=
  a * log (S.fast i) + b * log (S.slow i)

/-- Positive function comparable to `fast^a slow^b`. -/
def Rate (f : ι → ℝ) (a b : ℝ) :=
  ∃ C : ℝ, ∀ᶠ i in l, 0 < f i ∧ |log (f i) - S.level a b i| ≤ C


lemma Scale.level_top (h : LexLT 0 0 a b) : Tendsto (S.level a b) l atTop := by
  unfold level
  rcases h with h | ⟨rfl, h⟩
  · have H : Tendsto (fun i => log (S.fast i)) l atTop := tendsto_log_atTop.comp S.fast_top
    have h₁ := tendsto_const_nhds (x := a) |>.add (S.gap.const_mul b)
    rw [mul_zero, add_zero] at h₁
    apply (h₁.pos_mul_atTop h H).congr'
    filter_upwards [H.eventually (eventually_gt_atTop 0)] with i hi
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hi.ne']
  · simp_rw [zero_mul, zero_add]
    exact tendsto_const_nhds.pos_mul_atTop h (tendsto_log_atTop.comp S.slow_top)

namespace Rate

lemma const {r : ℝ} (hr : 0 < r) : Rate S (fun _ => r) 0 0 :=
  ⟨|log r|, Eventually.of_forall fun _ => ⟨hr, by simp [Scale.level]⟩⟩

lemma fast : Rate S S.fast 1 0 := by
  use 0
  filter_upwards [S.fast_top.eventually (eventually_gt_atTop 0)] with i hi
  simp [hi, Scale.level]

lemma slow : Rate S S.slow 0 1 := by
  use 0
  filter_upwards [S.slow_top.eventually (eventually_gt_atTop 0)] with i hi
  simp [hi, Scale.level]

variable {S}

lemma congr (hf : Rate S f a b) (h : f =ᶠ[l] g) : Rate S g a b := by
  obtain ⟨C,hC⟩ := hf
  use C
  filter_upwards [hC,h] with i hi heq
  rwa [← heq]


lemma mul (hf : Rate S f a b) (hg : Rate S g c d) :
    Rate S (fun i => f i * g i) (a+c) (b+d) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  use C+D
  filter_upwards [hC,hD] with i hi hj
  refine ⟨mul_pos hi.1 hj.1, ?_⟩
  rw [log_mul hi.1.ne' hj.1.ne']
  convert! (abs_add_le _ _).trans (add_le_add hi.2 hj.2) using 2
  unfold Scale.level
  ring

lemma inv (hf : Rate S f a b) : Rate S (fun i => (f i)⁻¹) (-a) (-b) := by
  obtain ⟨C,hC⟩ := hf
  use C
  filter_upwards [hC] with i hi
  refine ⟨inv_pos.mpr hi.1, ?_⟩
  rw [log_inv, ← abs_neg]
  convert hi.2 using 2
  unfold Scale.level
  ring

lemma div (hf : Rate S f a b) (hg : Rate S g c d) :
    Rate S (fun i => f i / g i) (a-c) (b-d) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hf.mul hg.inv

lemma rpow (hf : Rate S f a b) (c : ℝ) : Rate S (fun i => f i ^ c) (c*a) (c*b) := by
  obtain ⟨C,hC⟩ := hf
  use |c| * C
  filter_upwards [hC] with i hi
  refine ⟨rpow_pos_of_pos hi.1 c, ?_⟩
  rw [log_rpow hi.1]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi.2 (abs_nonneg c))
  rw [← abs_mul]; apply le_of_eq; congr 1
  unfold Scale.level
  ring


lemma pow (hf : Rate S f a b) (n : ℕ) : Rate S (fun i => f i ^ n) (n*a) (n*b) := by
  simpa only [rpow_natCast] using hf.rpow n

lemma sqrt (hf : Rate S f a b) :
    Rate S (fun i => √(f i)) (1/2*a) (1/2*b) := by
  simpa only [sqrt_eq_rpow] using hf.rpow (1/2)

variable (S)

lemma tendsto_top (hf : Rate S f a b) (h : LexLT 0 0 a b) : Tendsto f l atTop := by
  obtain ⟨C,hC⟩ := hf
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨x,hx⟩ := exists_gt (max r 0)
  filter_upwards [hC, (S.level_top h).eventually (eventually_ge_atTop (log x + C))]
    with i hi hx'
  rw [max_lt_iff] at hx
  apply le_trans hx.1.le
  rw [← log_le_log_iff hx.2 hi.1]
  linarith only [hx', (abs_le.mp hi.2).1]

lemma pos (hf : Rate S f a b) : ∀ᶠ i in l, 0 < f i := hf.choose_spec.mono fun _ h => h.1

lemma little (hf : Rate S f a b) (hg : Rate S g c d) (h : LexLT a b c d) : f =o[l] g := by
  have hr := (hg.div hf).tendsto_top S (by
    rw [LexLT, sub_pos, eq_comm (a := (0:ℝ)), sub_eq_zero, eq_comm (a := c), sub_pos]; exact h)
  rw [isLittleO_iff]
  intro r hr'
  filter_upwards [hr.eventually (eventually_ge_atTop (1/r)), hf.pos S, hg.pos S]
    with i hi h1 h2
  rw [norm_of_nonneg h1.le, norm_of_nonneg h2.le]
  rw [div_le_div_iff₀ hr' h1] at hi
  linarith


lemma big (hf : Rate S f a b) (hg : Rate S g c d) (h : LexLE a b c d) : f =O[l] g := by
  rcases h with h | ⟨rfl,h⟩
  · exact (hf.little S hg (.inl h)).isBigO
  rcases h.lt_or_eq with h | rfl
  · exact (hf.little S hg (.inr ⟨rfl,h⟩)).isBigO
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine isBigO_iff.mpr ⟨exp (C+D), ?_⟩
  filter_upwards [hC,hD] with i hi hj
  rw [norm_of_nonneg hi.1.le, norm_of_nonneg hj.1.le,
    ← log_le_log_iff hi.1 (mul_pos (exp_pos _) hj.1),
    log_mul (exp_pos _).ne' hj.1.ne', log_exp]
  linarith only [(abs_le.mp hi.2).2, (abs_le.mp hj.2).1]

lemma tendsto_zero (hf : Rate S f a b) (h : LexLT a b 0 0) : Tendsto f l (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (hf.little S (const S one_pos) h)

lemma lt (hf : Rate S f a b) (hg : Rate S g c d) (h : LexLT a b c d) :
    ∀ᶠ i in l, f i < g i := by
  filter_upwards [(hf.little S hg h).def (show 0 < (1/2:ℝ) by norm_num), hg.pos S] with i hi hj
  rw [norm_of_nonneg hj.le] at hi
  linarith only [hi,hj,le_norm_self (f i)]

lemma le (hf : Rate S f a b) (hg : Rate S g c d) (h : LexLT a b c d) :
    ∀ᶠ i in l, f i ≤ g i := (hf.lt S hg h).mono fun _ => le_of_lt


variable {S}

lemma add (hf : Rate S f a b) (hg : Rate S g c d) (h : LexLE c d a b) :
    Rate S (fun i => f i + g i) a b := by
  obtain ⟨C,hC,h⟩ := (hg.big S hf h).exists_pos
  obtain ⟨D,hD⟩ := hf
  refine ⟨D + log (1+C), ?_⟩
  have hp : 0 < 1+C := by positivity
  filter_upwards [h.bound,hD,hg.pos S] with i hi hj hk
  rw [norm_of_nonneg hk.le, norm_of_nonneg hj.1.le] at hi
  refine ⟨add_pos hj.1 hk, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [(abs_le.mp hj.2).1, log_nonneg (show 1 ≤ 1+C by linarith),
      log_le_log hj.1 (le_add_of_nonneg_right hk.le)]
  have hi' := log_le_log (add_pos hj.1 hk) (show f i + g i ≤ (1+C) * f i by linarith)
  rw [log_mul hp.ne' hj.1.ne'] at hi'
  linarith only [hi', (abs_le.mp hj.2).2]

lemma sub (hf : Rate S f a b) (hg : Rate S g c d) (h : LexLT c d a b) :
    Rate S (fun i => f i - g i) a b := by
  have hb := (hg.little S hf h).def (show 0 < (1/2:ℝ) by norm_num)
  obtain ⟨D,hD⟩ := hf
  refine ⟨D + log 2, ?_⟩
  filter_upwards [hb,hD,hg.pos S] with i hi hj hk
  rw [norm_of_nonneg hk.le, norm_of_nonneg hj.1.le] at hi

  have hp : 0 < f i - g i := by linarith
  refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hi' := log_le_log hj.1 (show f i ≤ 2 * (f i - g i) by linarith)
    rw [log_mul (by norm_num) hp.ne'] at hi'
    linarith only [hi', (abs_le.mp hj.2).1]
  · linarith only [(abs_le.mp hj.2).2, log_nonneg (show (1:ℝ) ≤ 2 by norm_num),
      log_le_log hp (sub_le_self (f i) hk.le)]

end Rate

/-- `monomial_speed S [h, ...]` proves asymptotic comparison goals by computing exponents
of two monomial scales. Use `open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Speed` for built-in scales; examples at end of file.

Goals:
* `∀ᶠ n in l, f n < g n` (or ≤), if exponent of f *strictly* smaller than g.
* `f =o[l] g` (or `=O`) if exponent of f (weakly for `=O`) smaller than g.
* `Tendsto f l atTop` or `Tendsto f l (𝓝 0)`, if exponent strictly positive resp negative.

Here f,g have values in ℝ, with formula built from:
* Two scales (must match *reducibly*), given by S:
  `dyadic` uses (2^n, ↑n), `polyℕ`, `polyℝ` use (n, Real.log n),
  `expℕ`, `expℝ` use (Real.exp n, n), n→∞. Also accepts bespoke `Scale l`.
* Positive constants (`positivity`).
* mul/div/inv/pow/rpow/sqrt.
* add/sub with second operand of smaller exponent (weakly for add).
* Fallback: local hypothesis `Rate S f a b`.

The exponent pair (a,b) means eventually positive, of order fast^a slow^b.
Each required pair comparison uses `linarith only [h,...]` after
`push_cast` on goal; give hints in ℝ. Leftover goals possible.
Use on fully elaborated goals. Typically need to `unfold` and `push_cast` first.
-/
macro "monomial_speed" s:term:max " [" hs:term,* "]" : tactic =>
  `(tactic|
    (focus
      with_reducible_and_instances
        first | apply Rate.lt $s | apply Rate.le $s | apply Rate.tendsto_top $s
              | apply Rate.tendsto_zero $s | apply Rate.little $s | apply Rate.big $s
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only [$hs,*]
          | right; push_cast; constructor <;> linarith only [$hs,*]
          | skip
        | positivity
        | skip))

end BSD.Speed
end

open BSD.Speed Filter Topology Real Asymptotics

example : (fun x : ℝ => x / log x) =o[atTop] (fun x => x) := by
  monomial_speed polyℝ []

example : Tendsto (fun n : ℕ => √(exp n + n^17) / (exp n) ^ (0.7:ℝ)) atTop (𝓝 0) := by
  monomial_speed expℕ []

example (r b : ℕ) (h : 4*(r:ℝ)+10 < b) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (C * ((2:ℝ)^n)^b * n + C / n) / (2^n)^(2*b) ≤
      (1 / (2^n)^(r+5) / √(C*n*2^n)) := by
  monomial_speed dyadic [h]

end OAI.NumberTheory.BirchSwinnertonDyer
