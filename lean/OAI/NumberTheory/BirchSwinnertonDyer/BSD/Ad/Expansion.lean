module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Compact

/-! First-order expansion at diverging wire tariff.
A scalar credit `exp(p/t)` linearizes stack addition.
For price `p = t log m + v + o(1)` with multiplicity m,
`t (exp(p/t) - m) → m v`. This convention keeps
the zero multiplicity case uniform. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row Filter Topology
open scoped Classical


variable {s t x y : ℝ}

theorem credit_lseTwo (hs : 0 < s) (x y : WithBot ℝ) :
    credit s (lseTwo s x y) = credit s x + credit s y := by
  rw [lseTwo,credit_lse hs,Fintype.sum_bool]
  rfl

theorem lseTwo_mono {a b c d : WithBot ℝ}
    (hst : s ≤ t) (h₁ : a ≤ c) (h₂ : b ≤ d) :
    lseTwo s a b ≤ lseTwo t c d :=
  (lse_mono_left hst _).trans (lse_mono _ (by rintro (_|_); exacts [h₂,h₁]))

theorem lseTwo_add (s) (a b c : WithBot ℝ) :
    lseTwo s (a+c) (b+c) = lseTwo s a b + c := by
  rw [lseTwo,lseTwo,← lse_add]
  exact congrArg _ (funext (by rintro (_|_) <;> rfl))

theorem lseTwo_fee (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    lseTwo s (fee s x) (fee s y) = fee s (x+y) := by
  rw [le_antisymm_iff, ← credit_le hs, ← credit_le hs, credit_lseTwo hs,
    credit_fee hs hx,credit_fee hs hy,credit_fee hs (add_nonneg hx hy)]
  exact ⟨le_rfl,le_rfl⟩

theorem lseTwo_slack {δ} (hs : 0 < s) (hδ : 0 ≤ δ) (h : t ≤ s + δ)
    (x y : WithBot ℝ) :
    lseTwo t x y ≤ lseTwo s x y + δ := by
  apply (lseTwo_mono h le_rfl le_rfl).trans
  let f i := cond i x y
  obtain ⟨p,hp,h₁,hx⟩ := (lse_le_iff_weights (f:=f) hs).mp le_rfl
  let a := s/(s+δ)
  let b := δ/(s+δ)
  have hpos : 0 < s+δ := by positivity
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have e : a+b=1 := by unfold a b; rw [← add_div, div_self hpos.ne']
  refine lse_le_of_weights hpos.le (p := fun i => a*p i + b*(2:ℝ)⁻¹)
    (fun i => by specialize hp i; positivity) ?_ ?_
  · rw [Fintype.sum_bool] at h₁ ⊢
    linarith [mul_le_mul_of_nonneg_left h₁ ha.le]
  · intro i
    apply (hx i).trans
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    rcases (hp i).eq_or_lt with h|h
    · simp [← h]
    have he := strictConcaveOn_log_Ioi.concaveOn.2
      (show p i ∈ Set.Ioi (0:ℝ) from h)
      (show (2:ℝ)⁻¹ ∈ Set.Ioi (0:ℝ) from by norm_num)
      ha.le hb e
    simp only [smul_eq_mul,Real.log_inv] at he
    rw [fee_of_pos _ h,fee_of_pos _ (by positivity),
      ← WithBot.coe_add, WithBot.coe_le_coe]
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hpos.le))
    rw [mul_add, ← mul_assoc, ← mul_assoc (s+δ) b,
      (show (s+δ)*a=s by exact mul_div_cancel₀ _ hpos.ne'),
      (show (s+δ)*b=δ by exact mul_div_cancel₀ _ hpos.ne')]
    linarith [mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) hδ]

/-- First-order expansion. Parameter h tends to infinity.
Leading term in credit (mass) m, first-order coefficient b (total). -/
structure Expansion (t : ℝ → ℝ) (x : ℝ → WithBot ℝ) (m b : ℝ) : Prop where
  high : Tendsto t atTop atTop
  tends : Tendsto (fun h => t h * (credit (t h) (x h) - m)) atTop (𝓝 b)

namespace Expansion

variable {t : ℝ → ℝ} {x y : ℝ → WithBot ℝ} {m n b c : ℝ}

theorem positive (hx : Expansion t x m b) : ∀ᶠ h in atTop, 0 < t h :=
  hx.high.eventually (eventually_gt_atTop 0)

theorem congr (hx : Expansion t x m b) (h : x =ᶠ[atTop] y) :
    Expansion t y m b :=
  ⟨hx.high,hx.tends.congr' (h.mono fun _ e => by rw [e])⟩

theorem compare (hx : Expansion t x m b) (hy : Expansion t y m c)
    (h : x ≤ᶠ[atTop] y) : b ≤ c := by
  apply le_of_tendsto_of_tendsto hx.tends hy.tends
  filter_upwards [h,hx.positive] with i hi hpos
  gcongr
  exact (credit_le hpos).mpr hi

theorem unique (hx : Expansion t x m b) (hy : Expansion t x m c) : b = c :=
  tendsto_nhds_unique hx.tends hy.tends

theorem mass (hx : Expansion t x m b) :
    Tendsto (fun h => credit (t h) (x h)) atTop (𝓝 m) := by
  rw [← zero_add m]
  apply ((hx.tends.div_atTop hx.high).add_const m).congr'
  filter_upwards [hx.positive] with i hi
  rw [mul_div_cancel_left₀ _ hi.ne',sub_add_cancel]

theorem add (hx : Expansion t x m b) (hy : Expansion t y n c) :
    Expansion t (fun h => x h + y h) (m*n) (b*n + m*c) :=
  ⟨hx.high,((hx.tends.mul hy.mass).add (hy.tends.const_mul m)).congr (fun h => by
    rw [credit_add]; ring)⟩

theorem cash (ht : Tendsto t atTop atTop) {z : ℝ → ℝ}
    (hz : Tendsto z atTop (𝓝 c)) :
    Expansion t (fun h => ↑(z h)) 1 c := by
  refine ⟨ht, ?_⟩
  simp only [credit_coe]
  have hupper := hz.mul (hz.div_atTop ht).rexp
  rw [Real.exp_zero,mul_one] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hz hupper
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    rw [← div_le_iff₀' hi]
    linarith [Real.add_one_le_exp (z i / t i)]
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    rw [← div_le_iff₀ (Real.exp_pos _),mul_div_assoc,sub_div,
      div_self (Real.exp_pos _).ne', one_div, ← le_div_iff₀' hi]
    simpa using Real.one_sub_inv_le_log_of_pos (Real.exp_pos (z i / t i))

theorem constant (ht : Tendsto t atTop atTop) (c : ℝ) :
    Expansion t (fun _ => ↑c) 1 c :=
  cash ht tendsto_const_nhds

theorem add_const (hx : Expansion t x m b) (c : ℝ) :
    Expansion t (fun h => x h + ↑c) m (b + m*c) := by
  simpa using hx.add (constant hx.high c)

theorem slack (hx : Expansion t x m b) (hy : Expansion t y m c) {δ : ℝ}
    (h : ∀ᶠ i in atTop, x i ≤ y i + δ) : b ≤ c + m*δ :=
  hx.compare (hy.add_const δ) h

theorem tariff (ht : Tendsto t atTop atTop) (hm : 0 ≤ m) :
    Expansion t (fun h => fee (t h) m) m 0 :=
  ⟨ht,tendsto_const_nhds.congr' (by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    simp [credit_fee hi hm])⟩

theorem of_price (ht : Tendsto t atTop atTop) (hm : 0 ≤ m)
    {z : ℝ → ℝ} (hz : Tendsto z atTop (𝓝 b))
    (e : ∀ᶠ h in atTop, x h = fee (t h) m + z h) :
    Expansion t x m (m*b) := by
  simpa using ((tariff ht hm).add (cash ht hz)).congr (e.mono fun _ h => h.symm)

theorem stack (hx : Expansion t x m b) (hy : Expansion t y n c) :
    Expansion t (fun h => lseTwo (t h) (x h) (y h)) (m+n) (b+c) :=
  ⟨hx.high,(hx.tends.add hy.tends).congr' (by
    filter_upwards [hx.positive] with i hi
    rw [credit_lseTwo hi]; ring)⟩

theorem stack_many (ht : Tendsto t atTop atTop)
    {I : Type} [Fintype I]
    {x : I → ℝ → WithBot ℝ} {m b : I → ℝ}
    (hx : ∀ i, Expansion t (x i) (m i) (b i)) :
    Expansion t (fun h => lse (t h) (fun i => x i h)) (∑ i, m i) (∑ i, b i) := by
  refine ⟨ht, (tendsto_finsetSum _ (fun i _ => (hx i).tends)).congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with h hi
  rw [credit_lse hi, ← Finset.sum_sub_distrib, Finset.mul_sum]

theorem lse_const (ht : Tendsto t atTop atTop)
    {I : Type} [Fintype I] (x : I → ℝ) :
    Expansion t (fun h => lse (t h) (fun i => ↑(x i))) (Nat.card I) (∑ i, x i) := by
  simpa [Nat.card_eq_fintype_card] using stack_many ht (fun i => constant ht (x i))

end Expansion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
