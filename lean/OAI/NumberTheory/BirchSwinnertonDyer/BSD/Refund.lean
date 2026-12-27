module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Tariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Paying for cutoff jumps

Each ratio has to pay finite fees and diameters. The ruler toll
contains a factorial pole; its principal compensation leaves a
logarithmic factorial cost at infinity. This keeps both log multiplier
and displacement factor within O(k² log k).

Initial qualitative lemmas from Cash.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

lemma AbsPlace.abs_residue_prime (x : AbsPlace) {p : Nat.Primes} (hx : x.base = .finite p) :
    x.abs p.val = (p.val:ℝ)⁻¹ := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  have hb := (x.below F).trans hx
  cases h : x.res F with
  | infinite => rw [h] at hb; cases hb
  | finite v =>
    rw [h] at hb
    have hp : v.p = p := (FPlace.p_below ℚ v).symm.trans (Place.finite.inj hb)
    rw [← hp, ← show ((↑v.p.val : F) : Qbar) = ↑v.p.val from
      map_natCast F.toIntermediateField.val _, x.abs_coe, h, map_natCast]
    change ‖(v.p.val : v.Completion)‖ = _
    rw [← map_natCast (algebraMap ℚ_[v.p.val] v.Completion), norm_algebraMap', Padic.norm_p]

namespace Pole

lemma growth_prime (p : Nat.Primes) :
    growth p.val = Real.log p.val • (H - atBase (.finite p)) := by
  refine eq_of_le_of_width_ge ?_ (by simp)
  rintro (x|t)
  · rw [growth_inl, smul_apply, sub_apply, H_inl, atBase_inl]
    split
    · rename_i hx
      simp [hx.abs_natCast,show x.base = _ from hx]
    · rename_i hx
      split
      · rename_i hp; simp [x.abs_residue_prime hp]
      · simpa using Real.log_nonpos (x.abs.nonneg _) (AbsPlace.abs_natCast_le_one hx p.val)
  · simp [H]

private lemma cash_base (v : Place ℚ) (r : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, r • atBase v + growth n ≤ c • H := by
  cases v with
  | infinite i => rw [Subsingleton.elim i ratInf]; exact ⟨1,by decide,r,by simp [H]⟩
  | finite p =>
    change Nat.Primes at p
    have hp := Real.log_pos (by exact_mod_cast p.prop.one_lt : (1:ℝ) < p.val)
    obtain ⟨m,hm⟩ := exists_nat_gt (r / Real.log p.val)
    refine ⟨p.val^m,pow_pos p.prop.pos _,m * Real.log p.val,?_⟩
    rw [Nat.cast_pow, growth_pow, growth_prime,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_sub]
    rw [div_lt_iff₀ hp] at hm
    exact (add_le_add_left (smul_le_smul_of_nonneg_right hm.le (atBase_nonneg _)) _).trans
      (add_sub_cancel ..).le

private lemma cash_pin (p : Pole) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, p.pin + growth n ≤ c • H := by
  induction p using induction with
  | zero => exact ⟨1,by decide,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,hm,c,le⟩ := hp
    obtain ⟨n,hn,d,le'⟩ := hq
    refine ⟨m*n,mul_pos hm hn,c+d,?_⟩
    rw [Nat.cast_mul, growth_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne'),
      pin_add, add_add_add_comm, add_smul]
    exact add_le_add le le'
  | cell c r =>
    cases c with
    | time t =>
      refine ⟨1,by decide,0,?_⟩
      rintro (x|z) <;> simp
    | place F v =>
      obtain ⟨n,hn,c,le⟩ := cash_base (v.below ℚ) r⁺
      refine ⟨n,hn,c,(add_le_add_left ?_ _).trans le⟩
      rintro (x|z)
      · rw [pin_inl, smul_apply, Cell.place_pole_inl, smul_apply, atBase_inl]
        by_cases h : x.res F = v
        · rw [_root_.ite_eq_left h, _root_.ite_eq_left (by rw [← x.below F,h]), mul_one, mul_one]
          exact le_posPart _
        · rw [_root_.ite_eq_right h,mul_zero]
          split <;> simp [posPart_nonneg]
      · simp

lemma exists_nat_growth {p : Pole} (h : p.IsPin) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, p + growth n ≤ c • H := by
  simpa only [h.pin_eq] using cash_pin p

end Pole
end BSD.P2

namespace BSD.P3.Odd

open P2 Pole

namespace Ruler

variable (r : Ruler)

lemma charge_add_le (I x y) :
    r.charge I (x+y) ≤ r.charge I x + r.charge I y := by
  rw [charge,mul_add,mul_add]
  exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
    (add_le_add (le_max_right ..) (le_max_right ..))

lemma charge_slope {I} (h : I ≤ r.band) (x) :
    r.charge I x ≤ r.s * (x/2 + (r.m+1:ℝ) * x⁺) := by
  rcases le_total 0 x with hx|hx
  · rw [posPart_eq_self.mpr hx]
    refine (r.charge_upper h hx le_rfl).trans ?_
    linarith [mul_nonneg r.s_pos.le hx]
  · rw [posPart_eq_zero.mpr hx,mul_zero,add_zero,mul_div_assoc',mul_div_right_comm]
    exact r.charge_save h hx

lemma tariff_mul {a b : Qbar} (ha : a ≠ 0) (hb : b ≠ 0) (I) :
    r.tariff I (a*b) ≤ r.tariff I a + r.chargePole I b := by
  unfold tariff
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  unfold chargePole
  rw [growth_mul ha hb]
  exact fun _ => charge_add_le ..

end Ruler

/-- Uniform refund data valid across scales. -/
structure Refund where
  n : ℕ
  c : ℝ
  pos : 0 < n
  one_le : 1 ≤ c
  log_le : Real.log n ≤ c

open Real

namespace Refund

def Pays (r : Refund) (k m : ℕ) (p : Pole) : Prop :=
  ∀ (s : Ruler), s.m = m → ∀ I, I ≤ s.band →
    s.tariff I r.n + ((k:ℝ)*s.s) • p ≤ (k*s.s*r.c) • H

/-- The growth scale for each refund. -/
def spend (k : ℕ) := (k:ℝ)^2 * (1 + log k)

lemma between {k : ℕ} (hk : 1 ≤ k) : (k:ℝ) ≤ spend k ∧ spend k ≤ (k:ℝ)^3 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨(le_self_pow₀ h (by decide : 2 ≠ 0)).trans (le_mul_of_one_le_right (sq_nonneg _)
    (le_add_of_nonneg_right (log_nonneg h))),
    by
      rw [pow_succ]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le h)]⟩

def Frugal (r : ℕ → Refund) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ k, 1 ≤ k → (r k).c ≤ C * spend k

/-- Fully cash twice the toll, including its denominator. -/
lemma toll_cash (m : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (2:ℝ) • toll m + growth n =
      (2000 * (m+1:ℝ) * (m+1 + log m.factorial)) • H := by
  have d : denom m + growth m.factorial = log m.factorial • H := by
    rw [denom, ← posPart_growth_natCast, add_comm, eq_comm, ← sub_eq_iff_eq_add]
    exact posPart_sub_negPart _
  refine ⟨m.factorial ^ (2000*(m+1)), pow_pos m.factorial_pos _, ?_⟩
  rw [Nat.cast_pow, growth_pow, ← Nat.cast_smul_eq_nsmul ℝ, toll, smul_smul]
  push_cast
  rw [← mul_assoc, show (2:ℝ)*1000 = 2000 by norm_num, ← smul_add, baseToll, add_assoc,
    d, ← add_smul, smul_smul]

lemma toll_cost {A : ℕ} (hA : 1 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      let m := A*k
      2000 * (m+1:ℝ) * (m+1 + log m.factorial) ≤ D * spend k := by
  have a : (1:ℝ) ≤ A := by exact_mod_cast hA
  let d : ℝ := A+1 + A * log A
  have da : (A:ℝ) ≤ d :=
    le_trans (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (log_nonneg a)))
  have : 1 ≤ d := a.trans da
  refine ⟨2000 * (A+1) * d, by positivity, fun k hk => ?_⟩
  intro m
  have b : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : log m.factorial ≤ m * log m := by
    rw [← log_pow]
    exact log_le_log (by exact_mod_cast m.factorial_pos) (by exact_mod_cast m.factorial_le_pow)
  calc
    _ ≤ 2000 * ((A+1) * k : ℝ) * (d * k + d * k * log k) := by
      apply mul_le_mul_of_nonneg
      · gcongr
        rw [add_mul, one_mul, Nat.cast_mul]
        gcongr
      · refine (add_le_add le_rfl h).trans ?_
        rw [Nat.cast_mul, log_mul (by positivity) (by positivity), mul_add, ← add_assoc]
        exact add_le_add (by unfold d; linarith)
          (mul_le_mul_of_nonneg_right (by gcongr) (log_nonneg b))
      · have := log_nonneg b
        positivity
      · positivity
    _ = _ := by unfold spend; ring

lemma cash {A : ℕ} (hA : 1 ≤ A) {p : Pole} (hp : p.IsPin) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      ∃ n : ℕ, 0 < n ∧ (2:ℝ) • (toll (A*k) + (k:ℝ) • p) + growth n ≤ (D * spend k) • H := by
  obtain ⟨C,hC,b⟩ := toll_cost hA
  obtain ⟨n,hn,c,h⟩ := exists_nat_growth
    (show ((2:ℝ) • p).IsPin by intro t; simp [hp t])
  refine ⟨C + max c 1, (le_max_right ..).trans (le_add_of_nonneg_left hC), fun k hk => ?_⟩
  obtain ⟨t,ht,h'⟩ := toll_cash (A*k)
  refine ⟨t * n^k, by positivity, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, growth_mul (Nat.cast_ne_zero.mpr ht.ne')
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')), growth_pow, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_add, add_add_add_comm, h', smul_comm (2:ℝ), ← smul_add, add_mul, add_smul]
  refine add_le_add (smul_le_smul_of_nonneg_right (b k hk) H_nonneg)
    ((smul_le_smul_of_nonneg_left h (Nat.cast_nonneg k)).trans ?_)
  rw [smul_smul, mul_comm _ c]
  exact smul_le_smul_of_nonneg_right
    (mul_le_mul (le_max_left ..) (between hk).1 (by positivity) (by positivity)) H_nonneg

lemma from_cash {p : Pole} (pos : 0 ≤ p) {A k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : 1 ≤ d)
    {n : ℕ} (hn : 0 < n)
    (h : (2:ℝ) • (toll (A*k) + (k:ℝ) • p) + growth n ≤ d • H) :
    ∃ r : Refund, r.c = (A+2) * d ∧ r.Pays k (A*k) p := by
  have d0 := zero_le_one.trans hd
  have q : (growth n)⁺ ≤ d • H :=
    sup_le ((le_add_of_nonneg_left
      (smul_nonneg zero_le_two (add_nonneg (toll_nonneg _) (smul_nonneg
        (Nat.cast_nonneg k) pos)))).trans h) (smul_nonneg d0 H_nonneg)
  have l : log n ≤ d := by simpa [posPart_growth_natCast] using width_le_width q
  have step : d ≤ (A+2) * d :=
    le_mul_of_one_le_left d0 (one_le_two.trans (le_add_of_nonneg_left (by positivity)))
  refine ⟨⟨n,_,hn,hd.trans step,l.trans step⟩, rfl, fun s hm I hi => ?_⟩
  simp only
  have kk : (1:ℝ) ≤ k := by exact_mod_cast hk
  have side : (d/2 + (s.m+1)*log n) ≤ k*((A+2)*d) :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by positivity))).trans (by
      rw [hm, Nat.cast_mul]
      linarith [mul_le_mul_of_nonneg_right kk d0])
  rw [mul_comm _ s.s, ← smul_smul, mul_assoc, ← smul_smul]
  refine le_trans ?_ (smul_le_smul_of_nonneg_left
    (smul_le_smul_of_nonneg_right side H_nonneg) s.s_pos.le)
  intro x
  rw [Pole.add_apply,s.tariff_apply, smul_apply, smul_apply, smul_apply, smul_apply]
  apply (add_le_add_left (add_le_add_right (s.charge_slope hi _) _) _).trans
  rw [← posPart_apply, posPart_growth_natCast, smul_apply, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ s.s_pos.le
  have := h x
  rw [Pole.add_apply, smul_apply, smul_apply, Pole.add_apply, smul_apply, ← hm] at this
  linarith only [this]

theorem bulk {A : ℕ} (hA : 1 ≤ A) {p : Pole} (hp : p.IsPin) (pos : 0 ≤ p) :
    ∃ r : ℕ → Refund, Frugal r ∧ ∀ k, 1 ≤ k → (r k).Pays k (A*k) p := by
  obtain ⟨D,hD,h⟩ := cash hA hp
  have pick k : ∃ r : Refund, 1 ≤ k → r.c = (A+2)*(D * spend k) ∧ r.Pays k (A*k) p := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n,hn,h⟩ := h k hk
      obtain ⟨r,e⟩ := from_cash pos hk (one_le_mul_of_one_le_of_one_le hD
        (le_trans (by exact_mod_cast hk) (between hk).1)) hn h
      exact ⟨r,fun _ => e⟩
    · exact ⟨⟨1,1,Nat.zero_lt_one,le_rfl,by simp⟩, fun hk' => (hk hk').elim⟩
  choose r hr using pick
  exact ⟨r, ⟨(A+2)*D, one_le_mul_of_one_le_of_one_le
    (one_le_two.trans (le_add_of_nonneg_left (by positivity))) hD,
    fun k hk => by rw [(hr k hk).1,mul_assoc]⟩, fun k hk => (hr k hk).2⟩

end Refund
end BSD.P3.Odd

end OAI.NumberTheory.BirchSwinnertonDyer
