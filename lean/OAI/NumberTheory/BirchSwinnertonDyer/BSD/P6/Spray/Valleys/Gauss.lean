module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Laurent
public import Mathlib.RingTheory.Valuation.Basic

/-!
# A weighted Gauss argument for Laurent series

We use an arbitrary valuation of the complex numbers and a radius `c` in
its value target. We work with *peaks*: coefficients of unique maximal
Gauss weight. Suppose `J` starts at degree `-D < 0`, coefficients integral,
leading coefficient a unit; `P` polynomial; `P(J)` has a peak.
For `0 < c < 1`, we show `P` has no root of value `c^(-D)`; for `c = 1`,
if the peak is at the constant, there is no root of value ≤ 1.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys

open Modular.GF HahnSeries
open scoped LaurentSeries

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {s t : ℂ⸨X⸩} {i j : ℤ}

section
variable (v : Valuation ℂ Γ) (c : Γ)

/-- Integral coefficients with unit leading coefficient. -/
structure Gold (s : ℂ⸨X⸩) : Prop where
  coeff (i : ℤ) : v (s.coeff i) ≤ 1
  unit : v s.leadingCoeff = 1

def wt (s : ℂ⸨X⸩) (i : ℤ) : Γ := v (s.coeff i) * c ^ i

structure Peak (s : ℂ⸨X⸩) (i : ℤ) : Prop where
  pos : 0 < wt v c s i
  lt (j : ℤ) : j ≠ i → wt v c s j < wt v c s i

/-- Has a peak; if the radius is one, at exponent zero. -/
def Clear (s : ℂ⸨X⸩) : Prop := ∃ i, Peak v c s i ∧ (c = 1 → i = 0)

end

variable {v : Valuation ℂ Γ} {c : Γ}

namespace Gold

lemma ne (h : Gold v s) : s ≠ 0 := leadingCoeff_ne_zero.mp <| v.pos_iff.mp <| h.unit ▸ one_pos

lemma integral (h : Gold v s) : CoeffIn v.integer s := h.coeff

lemma of_good (h : Good s i) : Gold v s :=
  ⟨h.integral.mono (S := v.integer) bot_le, by rw [h.lead, map_one]⟩

lemma one : Gold v 1 := of_good Good.one

lemma mul (h : Gold v s) (k : Gold v t) : Gold v (s * t) :=
  ⟨h.integral.mul k.integral, by rw [leadingCoeff_mul, map_mul, h.unit, k.unit, mul_one]⟩

lemma pow (h : Gold v s) (n : ℕ) : Gold v (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma inv (h : Gold v s) : Gold v (s⁻¹) := by
  refine ⟨h.integral.inv ?_, ?_⟩
  · change v _ ≤ 1; rw [map_inv₀, h.unit, inv_one]
  · simpa [h.unit, h.ne] using congrArg v (leadingCoeff_mul s⁻¹ s).symm

lemma of_coeff (h : ∀ j, v (s.coeff j) ≤ 1) (hu : v (s.coeff i) = 1)
    (hz : ∀ j < i, s.coeff j = 0) : Gold v s := by
  have hi := v.pos_iff.mp (show 0 < v (s.coeff i) from hu ▸ one_pos)
  have hne : s ≠ 0 := by rintro rfl; simp at hi
  have : s.order = i := le_antisymm (order_le_of_coeff_ne_zero hi) <| le_of_not_gt <|
    fun hp => leadingCoeff_ne_zero.mpr hne (leadingCoeff_eq.trans (hz _ hp))
  exact ⟨h, by rw [leadingCoeff_eq, this, hu]⟩

lemma single (i : ℤ) {a : ℂ} (ha : v a = 1) : Gold v (HahnSeries.single i a) := by
  refine of_coeff (i := i) ?_ (by simpa) ?_
  · exact CoeffIn.single i (R := v.integer) ha.le
  · intro j hj; simp [hj.ne]

end Gold

lemma Peak.mem (h : Peak v c s i) : s.coeff i ≠ 0 := by
  intro he
  simpa [wt, he] using h.pos

lemma Peak.le (h : Peak v c s i) (a : ℤ) : wt v c s a ≤ wt v c s i :=
  (em (a = i)).elim (fun e => by rw [e]) (fun hne => (h.lt a hne).le)

lemma Peak.mul (hc : 0 < c) (h : Peak v c s i) (k : Peak v c t j) :
    Peak v c (s * t) (i + j) := by
  let p := wt v c s i * wt v c t j
  have hp : 0 < p := mul_pos h.pos k.pos
  have term (a b : ℤ) : v (s.coeff a * t.coeff b) * c ^ (a + b) =
      wt v c s a * wt v c t b := by
    rw [map_mul, zpow_add₀ hc.ne', mul_mul_mul_comm]; rfl
  have lt (a b : ℤ) (hn : (a,b) ≠ (i,j)) : v (s.coeff a * t.coeff b) * c ^ (a + b) < p := by
    rw [term]
    by_cases ha : a = i
    · subst a
      exact mul_lt_mul_of_pos_left (k.lt _ (fun hb => hn (hb ▸ rfl))) h.pos
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (h.lt _ ha) (k.le _) zero_le k.pos
  have eq : wt v c (s * t) (i + j) = p := by
    rw [wt, coeff_mul, v.map_sum_eq_of_lt (j := (i,j))]
    · exact term _ _
    · exact Finset.mem_antidiagonal.mpr ⟨h.mem, k.mem, rfl⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hab
      have he : a + b = i + j := (Finset.mem_antidiagonal.mp ha).2.2
      have hlt := lt a b (by simpa using hn)
      rwa [he, show p = _ from (term i j).symm, mul_lt_mul_iff_left₀ (zpow_pos hc _)] at hlt
  refine ⟨eq ▸ hp, fun l hl => ?_⟩
  rw [eq, wt, coeff_mul, ← lt_div_iff₀ (zpow_pos hc _)]
  apply v.map_sum_lt (div_pos hp (zpow_pos hc _)).ne'
  rintro ⟨a,b⟩ hab
  have he : a + b = l := (Finset.mem_antidiagonal.mp hab).2.2
  subst l
  rw [lt_div_iff₀ (zpow_pos hc _)]
  exact lt a b (fun e => hl (congrArg (fun x => x.1 + x.2) e))

lemma Clear.ne (h : Clear v c s) : s ≠ 0 := by
  obtain ⟨i,hi,_⟩ := h
  rintro rfl
  simpa using hi.mem

lemma Clear.one : Clear v c 1 := by
  refine ⟨0, ⟨by simp [wt], fun j hj => ?_⟩, fun _ => rfl⟩
  simp [wt, hj]

lemma Clear.prod {ι : Type*} (hc : 0 < c) (S : Finset ι) (f : ι → ℂ⸨X⸩)
    (h : ∀ i, Clear v c (f i)) : Clear v c (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i S hi ih =>
    obtain ⟨_,h₁,e₁⟩ := h i
    obtain ⟨_,h₂,e₂⟩ := ih
    rw [Finset.prod_insert hi]
    exact ⟨_, h₁.mul hc h₂, fun e => by rw [e₁ e, e₂ e, add_zero]⟩

lemma Gold.wt_order (h : Gold v s) : wt v c s s.order = c ^ s.order := by
  rw [wt, ← leadingCoeff_eq, h.unit, one_mul]

lemma wt_lt_order (hc : 0 < c) (hi : i < s.order) : wt v c s i < c ^ s.order := by
  rw [wt, coeff_eq_zero_of_lt_order hi, map_zero, zero_mul]
  exact zpow_pos hc _

lemma Gold.wt_le (h : Gold v s) (hc : 0 < c) (h1 : c ≤ 1) (i : ℤ) :
    wt v c s i ≤ c ^ s.order := by
  rcases lt_or_ge i s.order with hi | hi
  · exact (wt_lt_order hc hi).le
  exact (mul_le_of_le_one_left' (h.coeff i)).trans (zpow_le_zpow_right_of_le_one₀ hc h1 hi)

lemma Gold.wt_lt (h : Gold v s) (hc : 0 < c) (h1 : c < 1) (hi : i ≠ s.order) :
    wt v c s i < c ^ s.order := by
  rcases hi.lt_or_gt with hi | hi
  · exact wt_lt_order hc hi
  exact (mul_le_of_le_one_left' (h.coeff i)).trans_lt (zpow_lt_zpow_right_of_lt_one₀ hc h1 hi)

lemma Gold.clear_sub (h : Gold v s) (hc : 0 < c) (h1 : c ≤ 1) {a : ℂ}
    (ha : v a ≠ c ^ s.order) (ha' : c = 1 → 1 < v a) :
    Clear v c (s - algebraMap ℂ _ a) := by
  let f := s - algebraMap ℂ _ a
  change Clear v c f
  have zero : wt v c f 0 = v (s.coeff 0 - a) := by
    simp [f, wt, LaurentSeries.algebraMap_apply]
  have nz (j : ℤ) (hj : j ≠ 0) : wt v c f j = wt v c s j := by
    simp [f, wt, LaurentSeries.algebraMap_apply, hj]
  have w0 : wt v c s 0 = v (s.coeff 0) := by simp [wt]
  rcases ha.lt_or_gt with lt | gt
  · have hn : c ≠ 1 := by
      intro he
      exact (ha' he).not_ge (by simpa [he] using lt.le)
    have hlt {i} := h.wt_lt hc (h1.lt_of_ne hn) (i := i)
    have eq : wt v c f s.order = c ^ s.order := by
      by_cases ho : s.order = 0
      · have : v (s.coeff 0) = c ^ s.order := by rw [← w0, ← ho, h.wt_order]
        rw [← this, ho, zero, v.map_sub_eq_of_lt_left (this.symm ▸ lt)]
      exact (nz _ ho).trans h.wt_order
    refine ⟨s.order, ⟨by rw [eq]; exact zpow_pos hc _, fun j hj => ?_⟩, fun he => (hn he).elim⟩
    rw [eq]
    by_cases hz : j = 0
    · subst j
      rw [zero]
      exact v.map_sub_lt (w0 ▸ hlt hj) lt
    exact (nz _ hz).trans_lt (hlt hj)
  · have lt := h.wt_le hc h1
    have eq : wt v c f 0 = v a :=
      zero.trans (v.map_sub_eq_of_lt_right (w0.symm.trans_lt ((lt 0).trans_lt gt)))
    refine ⟨0, ⟨eq ▸ (zero_le.trans_lt gt), fun j hj => ?_⟩, fun _ => rfl⟩
    rw [nz _ hj, eq]
    exact (lt j).trans_lt gt

open Polynomial

private lemma coeff_aeval (s : ℂ⸨X⸩) (P : ℂ[X]) (j : ℤ) :
    (aeval s P).coeff j = ∑ n ∈ P.support, P.coeff n * (s ^ n).coeff j := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LaurentSeries.algebraMap_apply]
  change (single (0:ℤ) (P.coeff i) * s ^ i).coeff _ = _
  rw [coeff_single_mul, sub_zero]

private lemma last_max {S : Finset ℕ} (h : S.Nonempty) (f : ℕ → Γ) :
    ∃ i ∈ S, (∀ j ∈ S, f j ≤ f i) ∧ (∀ j ∈ S, f j = f i → j ≤ i) := by
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image f h
  let T := S.filter fun j => f j = f k
  have hT : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp (T.max'_mem hT)
  refine ⟨_, hi, ?_⟩
  rw [he]
  exact ⟨hmax, fun j hj he => T.le_max' j (Finset.mem_filter.mpr ⟨hj,he⟩)⟩

theorem Clear.no_root {J : ℂ⸨X⸩} {P : ℂ[X]} (hc : 0 < c) (h1 : c ≤ 1)
    (h : Gold v J) (ho : J.order < 0) (hh : Clear v c (aeval J P))
    {y : ℂ} (hy : v y ≤ c ^ J.order) (hy' : c < 1 → v y = c ^ J.order) :
    P.eval y ≠ 0 := by
  have pne : P ≠ 0 := fun hp => hh.ne (by rw [hp, map_zero])
  obtain ⟨i, pk, iz⟩ := hh
  let o (n : ℕ) := (J ^ n).order
  have anti : StrictAnti o := by
    intro m n hmn
    simp only [o, order_pow, nsmul_eq_mul]
    exact mul_lt_mul_of_neg_right (by exact_mod_cast hmn) ho
  -- Maximal weight among polynomial coefficients, with final maximizer k.
  let M (n : ℕ) := v (P.coeff n) * c ^ o n
  obtain ⟨k,hk,best,last⟩ := last_max (support_nonempty.mpr pne) M
  have pos (n) (hn : n ∈ P.support) : 0 < v (P.coeff n) := v.pos_iff.mpr (mem_support_iff.mp hn)
  have bound (j n) : v (P.coeff n) * wt v c (J ^ n) j ≤ M n :=
    mul_le_mul_of_nonneg_left ((h.pow _).wt_le hc h1 j) zero_le
  have term (j n) : v (P.coeff n * (J ^ n).coeff j) * c ^ j =
      v (P.coeff n) * wt v c (J ^ n) j := by rw [map_mul, mul_assoc]; rfl
  have upper : wt v c (aeval J P) i ≤ M k := by
    rw [wt, coeff_aeval, ← le_div_iff₀ (zpow_pos hc _)]
    refine v.map_sum_le (fun n hn => ?_)
    rw [le_div_iff₀ (zpow_pos hc _), term]
    exact (bound _ _).trans (best n hn)
  -- Detect the maximizing terms at their leading orders.
  have hit (n) (hn : n ∈ P.support) (he : M n = M k) (hend : c = 1 → n = k) :
      o n = i := by
    suffices eq : wt v c (aeval J P) (o n) = M k from
      by_contra fun hne => (pk.lt _ hne).not_ge (upper.trans_eq eq.symm)
    have main : v (P.coeff n * (J ^ n).coeff (o n)) * c ^ o n = M k := by
      rw [term, show o n = (J ^ n).order from rfl, (h.pow _).wt_order]
      exact he
    rw [wt, coeff_aeval, v.map_sum_eq_of_lt hn]
    · exact main
    · intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hm
      rw [← mul_lt_mul_iff_left₀ (zpow_pos hc (o n)), main, term]
      rcases (best m hm.1).lt_or_eq with lt | eq
      · exact (bound _ _).trans_lt lt
      rw [← eq]
      refine mul_lt_mul_of_pos_left ?_ (pos _ hm.1)
      rcases h1.lt_or_eq with lt | ec
      · exact (h.pow _).wt_lt hc lt (anti.injective.ne (Ne.symm hm.2))
      · exact wt_lt_order hc (anti (((last _ hm.1 eq).trans_eq (hend ec).symm).lt_of_ne hm.2))
  have ok := hit k hk rfl (fun _ => rfl)
  have kz (ec : c = 1) : k = 0 :=
    anti.injective (ok.trans ((iz ec).trans (by simp [o])))
  have uniq (n) (hn : n ∈ P.support) (he : M n = M k) : n = k := by
    refine anti.injective ((hit n hn he ?_).trans ok.symm)
    intro ec
    exact le_antisymm (last n hn he) (by rw [kz ec]; exact Nat.zero_le _)
  -- Therefore term k dominates in the putative vanishing sum.
  have expn (n) : c ^ o n = (c ^ J.order) ^ n := by
    rw [show o n = _ from order_pow _ n, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
  have top : v (P.coeff k * y ^ k) = M k := by
    unfold M
    rw [map_mul, map_pow, expn]
    rcases h1.lt_or_eq with lt | ec
    · rw [hy' lt]
    · simp [kz ec]
  apply v.pos_iff.mp
  rw [eval_eq_sum, Polynomial.sum, v.map_sum_eq_of_lt hk]
  · rw [top]
    exact mul_pos (pos k hk) (zpow_pos hc _)
  · intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hn
    rw [top, map_mul, map_pow]
    have lt := (best n hn.1).lt_of_ne (fun he => hn.2 (uniq n hn.1 he))
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ zero_le) lt
    rw [expn]
    exact pow_le_pow_left₀ zero_le hy _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Valleys
