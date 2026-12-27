module
public import OAI.NumberTheory.BirchSwinnertonDyer.Positive

/-!
# A fixed-pair estimate for coefficient gaps
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page

open Complex Filter Set Topology
open scoped ComplexOrder

def S (P : Page) (n : ℕ) := ∑' t : Half, P.m t / (t:ℝ)^(2*n)
def gap (P Q : Page) (n : ℕ) := ‖P.c (2*n) - Q.c (2*n)‖
def jump (P Q : Page) (t : ℝ) := |(P.m t : ℝ) - Q.m t|
def disc (P Q : Page) : ℝ := sInf {t | 0 < t ∧ P.m t ≠ Q.m t}
def First (P Q : Page) := IsLeast {t | 0 < t ∧ P.m t ≠ Q.m t} (P.disc Q)
def scale (t : ℝ) (n : ℕ) := n * t^(2*n)

variable {P Q : Page} {n : ℕ}

theorem First.pos (h : P.First Q) : 0 < P.disc Q := h.1.1

theorem First.same (h : P.First Q) (t : ℝ) (ht : t ∈ Ioo 0 (P.disc Q)) :
    P.m t = Q.m t := by
  by_contra e
  exact ht.2.not_ge (h.2 ⟨ht.1,e⟩)

theorem First.jump_pos (h : P.First Q) : 0 < P.jump Q (P.disc Q) :=
  abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast h.1.2))

namespace Series
variable (hp : P.Series) (hq : Q.Series)
include hp

theorem sum (hn : 0 < n) :
    HasSum (fun t : Half => P.m t / (t:ℝ)^(2*n)) (P.S n) := by
  obtain ⟨_,h,-⟩ := hp.even n hn
  exact h.summable.hasSum

private theorem c_eq (hn : 0 < n) :
    n * P.c (2*n) = ((-1)^(n-1)*P.S n - tail 0 (2*n) / 2 : ℝ) := by
  obtain ⟨_,h,e⟩ := hp.even n hn
  rw [e, h.unique (hp.sum hn)]
  push_cast; field_simp; ring

theorem S_le (hn : 0 < n) :
    P.S n ≤ n * ‖P.c (2*n)‖ + |tail 0 (2*n) / 2| := by
  have h := congrArg norm (hp.c_eq hn)
  rw [norm_mul, Complex.norm_natCast, norm_real, Real.norm_eq_abs] at h
  rw [h]
  refine le_trans ?_ (abs_add_le ..)
  rw [sub_add_cancel, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact le_abs_self _

include hq in
theorem gap_eq (hn : 0 < n) :
    n * P.gap Q n = |P.S n - Q.S n| := by
  rw [gap, ← Complex.norm_natCast n, ← norm_mul, mul_sub, hp.c_eq hn, hq.c_eq hn,
    ← ofReal_sub, norm_real, Real.norm_eq_abs, sub_sub_sub_cancel_right, ← mul_sub,
    abs_mul, abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem high {b : ℝ} (hf : P.first ≤ b) (hn : 0 < n) :
    1 ≤ b^(2*n) * P.S n := by
  have hf0 := hp.least.1.1
  have h := (hp.sum hn).summable.le_tsum (⟨P.first,hf0⟩ : Half)
    (fun t _ => by have ht : 0 < (t:ℝ) := t.prop; positivity)
  have hm : (1:ℝ) ≤ P.m P.first := by
    exact_mod_cast Nat.pos_of_ne_zero hp.least.1.2
  have hb := hf0.trans_le hf
  rw [← div_le_iff₀' (by positivity)]
  apply le_trans _ h
  change _ ≤ (P.m P.first : ℝ) / P.first^(2*n)
  gcongr

theorem finite (T : ℝ) : (P.heights ∩ Iic T).Finite :=
  P.heights_finite hp.summable T

include hq in
private theorem mismatch_fin (T : ℝ) :
    ({t | 0 < t ∧ P.m t ≠ Q.m t} ∩ Iic T).Finite := by
  apply ((hp.finite T).union (hq.finite T)).subset
  rintro t ⟨⟨ht,hd⟩,hT⟩
  by_cases hm : P.m t = 0
  · exact Or.inr ⟨⟨ht, hm ▸ Ne.symm hd⟩,hT⟩
  · exact Or.inl ⟨⟨ht,hm⟩,hT⟩

include hq in
theorem first_of_mismatch (h : ∃ t, 0 < t ∧ P.m t ≠ Q.m t) : P.First Q := by
  obtain ⟨t,ht⟩ := has_least (s := {t | 0 < t ∧ P.m t ≠ Q.m t}) h (hp.mismatch_fin hq)
  rwa [First, disc, ht.csInf_eq]

end Series

private theorem abs_hasSum_le {ι : Type} {f g : ι → ℝ} {x y : ℝ}
    (h : ∀ i, |f i| ≤ g i) (hf : HasSum f x) (hg : HasSum g y) :
    |x| ≤ y :=
  abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hg.neg hf,
    hasSum_le (fun i => (abs_le.mp (h i)).2) hf hg⟩

private theorem rate {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) (x : ℕ → ℝ)
    (hs : ∀ n, 0 < n → HasSum (fun t : Half => f t / (t:ℝ)^(2*n)) (x n))
    (hz : ∀ t ∈ Ioo 0 b, f t = 0)
    (hf : ∀ T, ({t | 0 < t ∧ f t ≠ 0} ∩ Iic T).Finite) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop, |b^(2*n) * x n - f b| ≤ θ^n := by
  obtain ⟨v,hv⟩ := has_least (s := insert (b+1) {t | b < t ∧ f t ≠ 0})
    ⟨_, mem_insert _ _⟩ (fun T => ((hf T).insert (b+1)).subset (by
      rintro t ⟨(rfl|⟨ht,hn⟩),hle⟩
      · exact mem_insert ..
      · exact Or.inr ⟨⟨hb.trans ht,hn⟩,hle⟩))
  have hbv : b < v := hv.1.elim (fun e => by rw [e]; linarith) And.left
  have hv0 := hb.trans hbv
  have hθ : b/v ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one hv0).mpr hbv⟩
  obtain ⟨K,hK⟩ : Summable (fun t : Half => |f t / (t:ℝ)^(2*1)|) :=
    (hs 1 one_pos).summable.abs
  refine ⟨_,hθ,?_⟩
  have lim : Tendsto (fun n : ℕ => (b/v)^n * (v^2 * K)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const (v^2 * K)
  filter_upwards [lim.eventually (ge_mem_nhds one_pos), eventually_gt_atTop 0] with n hn hn0
  apply le_trans _ (show (b/v)^(2*n) * (v^2*K) ≤ (b/v)^n by
    rw [two_mul,pow_add,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hn)
  apply abs_hasSum_le _
    (((hs n hn0).mul_left _).sub (hasSum_ite_eq (⟨b,hb⟩ : Half) (f b)))
    ((hK.mul_left _).mul_left _)
  rintro ⟨t,ht⟩
  change 0 < t at ht
  simp only [Subtype.mk.injEq, mul_one]
  split_ifs with e
  · subst t
    have : b^(2*n)*(f b/b^(2*n)) = f b := by field_simp
    rw [this,sub_self,abs_zero]
    positivity
  by_cases h : f t = 0
  · simp [h]
  have hbt : b < t := lt_of_not_ge (fun hl => h (hz t ⟨ht,lt_of_le_of_ne hl e⟩))
  have hvt : v ≤ t := hv.2 (Or.inr ⟨hbt,h⟩)
  rw [sub_zero, abs_mul, abs_of_pos (show 0 < b^(2*n) by positivity), abs_div, abs_div,
      abs_of_pos (show 0 < t^(2*n) by positivity), abs_of_pos (show 0 < t^2 by positivity)]
  calc
    _ = (b/v)^(2*n) * (|f t| * (v/t)^(2*n)) := by rw [div_pow,div_pow]; field_simp
    _ ≤ (b/v)^(2*n) * (|f t| * (v/t)^2) := by
      gcongr ?_ * (?_ * ?_)
      exact pow_le_pow_of_le_one (by positivity) ((div_le_one ht).mpr hvt) (by omega)
    _ = _ := by rw [div_pow (a:=v)]; ring

theorem Series.before (hp : P.Series) {t : ℝ} (ht : 0 < t) (h : t < P.first) :
    P.m t = 0 := by
  by_contra e
  exact h.not_ge (hp.least.2 ⟨ht,e⟩)

theorem Series.low (hp : P.Series) {b : ℝ} (hb : 0 < b) (h : b < P.first) :
    ∀ᶠ n in atTop, b^(2*n) * P.S n ≤ 1/2 := by
  obtain ⟨θ,hθ,he⟩ := rate hb (fun t => P.m t) P.S (fun _ => hp.sum)
    (fun _ ht => by rw [hp.before ht.1 (ht.2.trans h), Nat.cast_zero]) (fun T => by
      simpa [heights] using hp.finite T)
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2
  filter_upwards [he,hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hn'
  rw [hp.before hb h, Nat.cast_zero, sub_zero] at hn
  exact (le_abs_self _).trans (hn.trans hn')

theorem pair_rate (hp : P.Series) (hq : Q.Series) (h : P.First Q) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop,
      |scale (P.disc Q) n * P.gap Q n - P.jump Q (P.disc Q)| ≤ θ^n := by
  obtain ⟨θ,hθ,he⟩ := rate h.pos (fun t => P.m t - (Q.m t:ℝ)) (fun n => P.S n - Q.S n)
    (fun n hn => by simp only [sub_div]; exact (hp.sum hn).sub (hq.sum hn))
    (fun t ht => by rw [h.same t ht,sub_self]) (fun T => by
      simpa [sub_eq_zero] using hp.mismatch_fin hq T)
  refine ⟨_,hθ,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn0
  rw [scale,mul_comm (n:ℝ),mul_assoc,hp.gap_eq hq hn0,
    ← abs_of_pos (pow_pos h.pos (2*n)), ← abs_mul]
  exact (abs_abs_sub_abs_le_abs_sub ..).trans hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page
