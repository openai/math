module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Band

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


/-!
# Witt Gauss value

On A_inf we compute by recursion on p-adic digits. Key rule `g_join`.
* Triangle inequality: carry estimates by factoring out the larger
  of two Teichmüller lifts.
* Multiplicativity: if first digit dominates on both, we have equality
  already there; otherwise one factor has strictly smaller first term,
  which can be removed. The proof uses finite-precision induction.
-/

namespace Stock
open AInf
open Filter
open scoped Topology

variable (p) in
/-- Cost of a factor p. -/
def q : ℝ := (p.val : ℝ)⁻¹

lemma q_pos (p : Nat.Primes) : 0 < q p :=
  inv_pos.mpr (by exact_mod_cast p.2.pos)

lemma q_lt_one (p : Nat.Primes) : q p < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)

lemma q_limit (p : Nat.Primes) : Tendsto (fun n : ℕ => q p ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos p).le (q_lt_one p)

/-- Radius weight on tilt elements. -/
def w (s : Rad) (a : Tilt p) : ℝ := ‖a‖ ^ s.val

lemma w_nonneg (s : Rad) (a : Tilt p) : 0 ≤ w s a := Real.rpow_nonneg (norm_nonneg _) _

lemma w_pos (s : Rad) (a : Tilt p) (ha : a ≠ 0) : 0 < w s a :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _

lemma w_bound (s : Rad) (a : TiltInt p) : w s a.val ≤ 1 :=
  Real.rpow_le_one (norm_nonneg _) a.property s.2.le

@[simp] lemma w_zero (p : Nat.Primes) (s : Rad) : w s (0 : Tilt p) = 0 := by
  simp [w, Real.zero_rpow s.2.ne']

@[simp] lemma w_one (p : Nat.Primes) (s : Rad) : w s (1 : Tilt p) = 1 := by
  simp [w]

lemma w_mul (s : Rad) (a b : Tilt p) : w s (a*b) = w s a * w s b := by
  rw [w, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; rfl

def tail (x : AInf p) : AInf p :=
  ((red_eq_zero (x - teich (red x))).mp (by simp)).choose

lemma tail_spec (x : AInf p) :
    teich (red x) + p * tail x = x := by
  rw [add_comm, ← eq_sub_iff_add_eq]
  exact ((red_eq_zero (x - teich (red x))).mp (by simp)).choose_spec.symm

lemma red_join (a : TiltInt p) (x : AInf p) : red (teich a + (p : AInf p) * x) = a := by
  rw [map_add, red_teich, (red_eq_zero _).mpr (dvd_mul_right _ _), add_zero]

lemma tail_join (a : TiltInt p) (x : AInf p) : tail (teich a + (p : AInf p) * x) = x := by
  have := tail_spec (teich a + (p : AInf p) * x)
  rw [red_join] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.2.ne_zero) (add_left_cancel this)

/-- Supremum of the digit weights. -/
def g (s : Rad) (x : AInf p) : ℝ :=
  ⨆ i : ℕ, q p ^ i * w s (red (tail^[i] x)).val

lemma g_bound (s : Rad) (x : AInf p) : g s x ≤ 1 :=
  ciSup_le fun _ => (mul_le_of_le_one_left (w_nonneg _ _)
    (pow_le_one₀ (q_pos p).le (q_lt_one p).le)).trans (w_bound _ _)

lemma g_digit (s : Rad) (x : AInf p) (i : ℕ) :
    q p ^ i * w s (red (tail^[i] x)).val ≤ g s x := by
  unfold g
  refine le_ciSup (f := fun i : ℕ => q p ^ i * w s (red (tail^[i] x)).val) ?_ i
  use 1
  rintro _ ⟨i,rfl⟩
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (w_nonneg _ _) (pow_le_one₀ (q_pos p).le (q_lt_one p).le)) (w_bound _ _)

lemma g_red (s : Rad) (x : AInf p) : w s (red x).val ≤ g s x := by
  simpa using g_digit s x 0

lemma g_nonneg (s : Rad) (x : AInf p) : 0 ≤ g s x :=
  (w_nonneg _ _).trans (g_red _ _)

lemma g_eq (s : Rad) (x : AInf p) :
    g s x = max (w s (red x).val) (q p * g s (tail x)) := by
  apply le_antisymm
  · refine ciSup_le ?_
    rintro (_|i)
    · simp
    · rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
      exact le_max_of_le_right (mul_le_mul_of_nonneg_left (g_digit ..) (q_pos p).le)
  · refine max_le (g_red _ _) ((le_div_iff₀' (q_pos p)).mp (ciSup_le fun i => ?_))
    rw [le_div_iff₀' (q_pos p), ← mul_assoc, ← pow_succ']
    exact g_digit s x (i+1)

lemma g_join (s : Rad) (a : TiltInt p) (x : AInf p) :
    g s (teich a + (p : AInf p) * x) = max (w s a.val) (q p * g s x) := by
  rw [g_eq, red_join, tail_join]

lemma g_p_mul (s : Rad) (x : AInf p) : g s ((p : AInf p) * x) = q p * g s x := by
  simpa [mul_nonneg (q_pos p).le (g_nonneg s x)] using g_join s 0 x

lemma g_test (s : Rad) (x : AInf p) (b : ℝ) :
    g s x ≤ b ↔ w s (red x).val ≤ b ∧ g s (tail x) ≤ b / q p := by
  rw [g_eq, max_le_iff, le_div_iff₀' (q_pos p)]

lemma test_induction (p : Nat.Primes) {P : ∀ b : ℝ, 0 < b → Prop}
    (base : ∀ b, (h : 1 ≤ b) → P b (one_pos.trans_le h))
    (step : ∀ b (h : 0 < b), P (b / q p) (div_pos h (q_pos p)) → P b h)
    (b : ℝ) (hb : 0 < b) : P b hb := by
  obtain ⟨n,hn⟩ := ((q_limit p).eventually (ge_mem_nhds hb)).exists
  change q p ^ n ≤ b at hn
  induction n generalizing b with
  | zero => exact base b (by simpa using hn)
  | succ n ih => exact step b hb (ih _ (div_pos hb (q_pos p)) ((le_div_iff₀ (q_pos p)).mpr
      (by simpa only [pow_succ] using hn)))

lemma le_of_test {x y : ℝ} (hy : 0 ≤ y) (h : ∀ b, 0 < b → y ≤ b → x ≤ b) : x ≤ y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hb => h _ (hy.trans_lt hb) hb.le

lemma test_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ∀ b, 0 < b → (x ≤ b ↔ y ≤ b)) : x = y :=
  le_antisymm (le_of_test hy (fun b hb => (h b hb).2)) (le_of_test hx (fun b hb => (h b hb).1))

lemma g_teich_mul (s : Rad) (a : TiltInt p) (x : AInf p) :
    g s (teich a * x) = w s a.val * g s x := by
  refine test_eq (g_nonneg _ _) (mul_nonneg (w_nonneg _ _) (g_nonneg _ _)) ?_
  intro b hb
  induction b,hb using test_induction p generalizing x with
  | base b hb =>
    exact iff_of_true ((g_bound ..).trans hb)
      ((mul_le_of_le_one_left (g_nonneg ..) (w_bound ..)).trans ((g_bound ..).trans hb))
  | step b _ ih =>
    rw [← tail_spec x, g_join, mul_max_of_nonneg _ _ (w_nonneg ..), mul_add, ← map_mul,
      mul_left_comm (teich a) (p : AInf p), g_join, max_le_iff, max_le_iff]
    rw [mul_left_comm (w ..) (q p), ← le_div_iff₀' (q_pos p), ← le_div_iff₀' (q_pos p), ih]
    rw [← w_mul]
    rfl

@[simp] lemma g_zero (p : Nat.Primes) (s : Rad) : g s (0 : AInf p) = 0 := by
  simpa using g_teich_mul s (0 : TiltInt p) 0

lemma g_teich (s : Rad) (a : TiltInt p) : g s (teich a) = w s a.val := by
  simpa [w_nonneg] using g_join s a 0

@[simp] lemma g_one (p : Nat.Primes) (s : Rad) : g s (1 : AInf p) = 1 := by
  simpa using g_teich s (1 : TiltInt p)

lemma g_teich_pair (s : Rad) (a b : TiltInt p) (c : ℝ)
    (ha : w s a.val ≤ c) (hb : w s b.val ≤ c) :
    g s (teich a - teich b) ≤ c := by
  rcases ValuationRing.dvd_total a b with ⟨z,rfl⟩|⟨z,rfl⟩
  · rw [map_mul, ← mul_one_sub, g_teich_mul]
    exact (mul_le_of_le_one_right (w_nonneg ..) (g_bound ..)).trans ha
  · rw [map_mul, ← mul_sub_one, g_teich_mul]
    exact (mul_le_of_le_one_right (w_nonneg ..) (g_bound ..)).trans hb

lemma g_sub (s : Rad) (x y : AInf p) (c : ℝ) (hx : g s x ≤ c) (hy : g s y ≤ c) :
    g s (x-y) ≤ c := by
  apply le_of_test ((g_nonneg ..).trans hx)
  intro b hb h
  replace hx := hx.trans h
  replace hy := hy.trans h
  clear h c
  induction b, hb using test_induction p generalizing x y with
  | base b hb => exact (g_bound ..).trans hb
  | step b _ ih =>
    obtain ⟨xr,xt⟩ := (g_test ..).mp hx
    obtain ⟨yr,yt⟩ := (g_test ..).mp hy
    let z := teich (red x) - teich (red y)
    obtain ⟨zr,zt⟩ := (g_test s z b).mp (g_teich_pair _ _ _ _ xr yr)
    have : x - y = teich (red z) + p * (tail z - (tail y - tail x)) := by
      rw [mul_sub, ← add_sub_assoc, tail_spec]
      unfold z
      linear_combination -tail_spec x + tail_spec y
    rw [this, g_join]
    exact max_le zr ((le_div_iff₀' (q_pos p)).mp (ih _ _ zt (ih _ _ yt xt)))

lemma g_add (s : Rad) (x y : AInf p) (c : ℝ) (hx : g s x ≤ c) (hy : g s y ≤ c) :
    g s (x+y) ≤ c := by
  simpa using g_sub _ _ _ _ hx (g_sub s 0 y c (by simpa using (g_nonneg ..).trans hx) hy)

lemma g_mul_le (s : Rad) (x y : AInf p) : g s (x*y) ≤ g s x * g s y := by
  apply le_of_test (mul_nonneg (g_nonneg ..) (g_nonneg ..))
  intro b hb h
  induction b,hb using test_induction p generalizing x with
  | base b hb => exact (g_bound ..).trans hb
  | step b _ ih =>
    rw [g_eq s x, max_mul_of_nonneg _ _ (g_nonneg ..), mul_assoc, max_le_iff,
      ← le_div_iff₀' (q_pos p)] at h
    rw [← tail_spec x, add_mul, mul_assoc]
    apply g_add
    · exact (g_teich_mul ..).trans_le h.1
    · rw [g_p_mul]
      exact (le_div_iff₀' (q_pos p)).mp (ih _ h.2)

lemma g_mul_ge_aux (s : Rad) (x y : AInf p) (b : ℝ) (hb : 0 < b) (h : b < g s x * g s y) :
    g s x * g s y ≤ g s (x*y) := by
  induction b,hb using test_induction p generalizing x y with
  | base b hb =>
    exact False.elim <| not_le_of_gt h
      ((_root_.le_trans (_root_.mul_le_of_le_one_left (g_nonneg ..) (g_bound ..)) (g_bound ..)).trans hb)
  | step b hb ih =>
    have key (x y : AInf p) (h : b < g s x * g s y)
        (lo : w s (red x).val < g s x) : g s x * g s y ≤ g s (x*y) := by
      have hy : 0 < g s y := pos_of_mul_pos_right (hb.trans h) (g_nonneg ..)
      have ex : g s x = q p * g s (tail x) := by
        rw [g_eq] at lo ⊢
        exact max_eq_right ((lt_max_iff.mp lo).resolve_left (lt_irrefl _)).le
      have h' : g s x * g s y ≤ g s ((p:AInf p) * (tail x * y)) := by
        rw [ex, mul_assoc] at h ⊢
        rw [g_p_mul]
        exact mul_le_mul_of_nonneg_left (ih _ _ ((div_lt_iff₀' (q_pos p)).mpr h)) (q_pos p).le
      rw [← mul_assoc, show (p:AInf p) * tail x = x - teich (red x) by
        rw [eq_sub_iff_add_eq', tail_spec], sub_mul] at h'
      refine (le_max_iff.mp (h'.trans (g_sub _ _ _ _ (le_max_left _ _) (le_max_right _ _)))).resolve_right ?_
      rw [g_teich_mul]
      exact not_le_of_gt ((mul_lt_mul_iff_left₀ hy).mpr lo)
    rcases (g_red s x).lt_or_eq with lo | ex
    · exact key x y h lo
    rcases (g_red s y).lt_or_eq with lo | ey
    · rw [mul_comm x, mul_comm (g s x)]
      exact key y x (h.trans_eq (mul_comm ..)) lo
    have := g_red s (x*y)
    rw [map_mul] at this
    rw [← ex, ← ey, ← w_mul]
    exact this

lemma g_mul (s : Rad) (x y : AInf p) : g s (x*y) = g s x * g s y := by
  apply (g_mul_le ..).antisymm
  by_cases h : 0 < g s x * g s y
  · obtain ⟨_,u,v⟩ := exists_between h
    exact g_mul_ge_aux s x y _ u v
  · exact (not_lt.mp h).trans (g_nonneg ..)

@[fun_prop] lemma w_continuous (a : Tilt p) : Continuous (fun s => w s a) :=
  continuous_const.rpow continuous_subtype_val fun s => Or.inr s.2

@[fun_prop] lemma g_continuous (x : AInf p) : Continuous (fun s => g s x) := by
  have h (b : ℝ) (hb : 0 < b) : Continuous (fun s => max b (g s x)) := by
    induction b,hb using test_induction p generalizing x with
    | base b hb =>
      simp only [max_eq_left ((g_bound ..).trans hb)]
      exact continuous_const
    | step b hb ih =>
      convert (w_continuous (red x).val).max (continuous_const (y:=q p) |>.mul (ih (tail x))) using 1
      ext s
      rw [Pi.mul_apply, g_eq s x, mul_max_of_nonneg _ _ (q_pos p).le,
        mul_div_cancel₀ _ (q_pos p).ne', max_left_comm]
  rw [continuous_iff_continuousAt]
  intro s
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    rcases lt_or_ge a 0 with ha' | ha'
    · exact Eventually.of_forall fun _ => ha'.trans_le (g_nonneg ..)
    obtain ⟨b,hb,t⟩ := exists_between ha
    filter_upwards [(h b (ha'.trans_lt hb)).continuousAt.eventually
      (lt_mem_nhds (lt_max_of_lt_right t))] with s hs
    exact hb.trans ((lt_max_iff.mp hs).resolve_left (lt_irrefl _))
  · intro a ha
    obtain ⟨b,hb,t⟩ := exists_between ha
    filter_upwards [(h b ((g_nonneg ..).trans_lt hb)).continuousAt.eventually
      (gt_mem_nhds (max_lt t ha))] with s hs
    exact lt_of_le_of_lt (le_max_right ..) hs

lemma g_natural (f : AInf p →+* AInf p) (s t : Rad)
    (h : ∀ a : TiltInt p, ∃ b : TiltInt p, f (teich a) = teich b ∧ w s b.val = w t a.val)
    (x : AInf p) : g s (f x) = g t x := by
  refine test_eq (g_nonneg ..) (g_nonneg ..) ?_
  intro c hc
  induction c,hc using test_induction p generalizing x with
  | base c hc => exact iff_of_true ((g_bound ..).trans hc) ((g_bound ..).trans hc)
  | step c _ ih =>
    obtain ⟨b,hb,hw⟩ := h (red x)
    rw [← tail_spec x, g_join, map_add, hb, map_mul, map_natCast, g_join, hw,
      max_le_iff, max_le_iff, ← le_div_iff₀' (q_pos p), ← le_div_iff₀' (q_pos p), ih]

lemma g_p (p : Nat.Primes) (s : Rad) : g s (p : AInf p) = q p := by
  simpa using g_p_mul s (1 : AInf p)

open scoped NNReal

def gv (p : Nat.Primes) (s : Rad) : Valuation (AInf p) ℝ≥0 where
  toFun x := ⟨g s x, g_nonneg ..⟩
  map_zero' := Subtype.ext (g_zero ..)
  map_one' := Subtype.ext (g_one ..)
  map_mul' x y := Subtype.ext (g_mul ..)
  map_add_le_max' x y := by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    exact g_add s x y _ (le_max_left ..) (le_max_right ..)

lemma coe_gv (s : Rad) (x : AInf p) : (gv p s x : ℝ) = g s x := rfl

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
