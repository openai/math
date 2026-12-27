module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Expansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Density
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Short arcs of possible sites; count roots of unity
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal

open Polynomial ZMod

variable {m : ℕ} [NeZero m]

private theorem cyclo (a : ZMod m) (u : (ZMod m)ˣ) :
    cyclotomic (addOrderOf a) ℚ = minpoly ℚ (stdAddChar ((u : ZMod m) * a)) := by
  refine cyclotomic_eq_minpoly_rat ?_ (addOrderOf_pos a)
  constructor
  · rw [← AddChar.map_nsmul_eq_pow, ← mul_smul_comm, addOrderOf_nsmul_eq_zero, mul_zero,
      AddChar.map_zero_eq_one]
  · intro n e
    rw [← AddChar.map_nsmul_eq_pow, ← mul_smul_comm,
      ← (stdAddChar (N := m)).map_zero_eq_one, injective_stdAddChar.eq_iff] at e
    apply addOrderOf_dvd_of_nsmul_eq_zero
    simpa using congrArg (fun y => (↑u⁻¹ : ZMod m) * y) e

variable {ι : Type*} (s : Finset ι) (c : ι → ℝ) (h : ι → ℕ)

/-- Evaluate the residue polynomial at the corresponding root of unity. -/
def value (a : ZMod m) : ℂ := ∑ i ∈ s, (c i : ℂ) * stdAddChar a ^ h i

private theorem conjugate (a : ZMod m) :
    value s c h a = starRingEnd ℂ (value s c h (-a)) := by
  simp [value, AddChar.map_neg_eq_conj]

private theorem orbit (rat : ∀ i, ∃ q : ℚ, c i = q)
    (a : ZMod m) (u : (ZMod m)ˣ) (ha : value s c h a = 0) :
    value s c h ((u : ZMod m) * a) = 0 := by
  choose q hq using rat
  let p : ℚ[X] := ∑ i ∈ s, monomial (h i) (q i)
  have val (b : ZMod m) : value s c h b = aeval (stdAddChar b) p := by
    simp [p, aeval_monomial, value, hq]
  rw [val, ← minpoly.dvd_iff, ← cyclo, cyclo a 1, Units.val_one, one_mul,
    minpoly.dvd_iff, ← val, ha]

private def poly : ℂ[X] := ∑ i ∈ s, monomial (h i) (c i : ℂ)

private theorem eval (a : ZMod m) :
    (poly s c h).eval (stdAddChar a) = value s c h a := by
  rw [poly, eval_finsetSum]
  simp [eval_monomial, value]

/-- Vanishing on the sampled classes propagates to the enlargement.
If exponents are distinct and below its size, all coefficients vanish. -/
theorem zero_of_enlarge (rat : Prop) (A : Set (ZMod m))
    (hr : rat → ∀ i, ∃ q : ℚ, c i = q)
    (inj : Set.InjOn h (s : Set ι)) (small : ∀ i ∈ s, h i < (enlarge rat A).ncard)
    (zero : ∀ a ∈ A, value s c h a = 0) (i : ι) (hi : i ∈ s) :
    c i = 0 := by
  classical
  have p : poly s c h = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun a : enlarge rat A => stdAddChar a.1)
      (injective_stdAddChar.comp Subtype.val_injective)
    · rintro ⟨a, ha⟩
      rw [eval]
      rcases ha with ha|ha|⟨r,b,hb,u,rfl⟩
      · exact zero _ ha
      · rw [conjugate, zero _ ha, map_zero]
      · exact orbit s c h (hr r) b u (zero b hb)
    · obtain ⟨j, hj, max⟩ := s.exists_max_image h ⟨i, hi⟩
      rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
      refine lt_of_le_of_lt ?_ (small j hj)
      exact natDegree_sum_le_of_forall_le _ _
        fun l hl => (natDegree_monomial_le _).trans (max l hl)
  have coeff := congrArg (fun x : ℂ[X] => x.coeff (h i)) p
  dsimp [poly] at coeff
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i hi] at coeff
  · simpa using coeff
  · intro j hj ne
    rw [coeff_monomial, _root_.ite_eq_right (fun e => ne (inj hj hi e))]

/-! ## Angular control at the sites -/

variable {T U : Target} {b x : ℝ} {w : ℂ}

open Real

def angle (w : ℂ) := (-w).arg

private theorem half (h : gap T U w ≠ 0) : w.re ≤ 1/2 := by
  by_contra! hw
  have zero (A : Target) : A.m w = 0 := by
    by_contra ne
    apply Set.disjoint_left.mp A.spectrum.avoids _ hw
    rw [A.spectrum.support]
    exact ne
  exact h (by rw [gap, zero, zero, sub_self])

theorem arc (hx : 0 < x) (lo : 1/2 < b) (hi : b ≤ 1)
    (zone : innerRadius b < x ∨ b = 1 ∨ Left T U)
    (norm : ‖w‖ = x) (h : gap T U w ≠ 0) :
    - (π * b) < angle w ∧ angle w ≤ π * b := by
  by_cases e : b = 1
  · rw [e, mul_one]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have bp : 0 < b := by linarith
  let y := sin (π * (b - 1/2))
  have pos : 0 < y := by
    apply sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (sub_pos.mpr lo))
    exact mul_lt_of_lt_one_right pi_pos (by linarith)
  have small : w.re < x * y := by
    rcases zone with r|e'|left
    · apply lt_of_le_of_lt (half h)
      have := (div_lt_iff₀ (show 0 < 2*y by positivity)).mp r
      linarith
    · exact (e e').elim
    · exact lt_of_le_of_lt (left w (sub_ne_zero.mp h)) (mul_pos hx pos)
  suffices |angle w| < π * b by
    exact ⟨(abs_lt.mp this).1, (abs_lt.mp this).2.le⟩
  by_contra! bad
  have cos : Real.cos |angle w| ≤ Real.cos (π * b) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi _) bad
  have : Real.cos (π * b) = -y := by
    dsimp [y]
    rw [show π * (b - 1/2) = π*b - π/2 by ring, sin_sub_pi_div_two, neg_neg]
  rw [cos_abs, this] at cos
  have arg : x * Real.cos (angle w) = -w.re := by
    simpa [norm, angle] using Complex.norm_mul_cos_arg (-w)
  exact small.not_ge (by linarith [mul_le_mul_of_nonneg_left cos hx.le])

private theorem turn {v : ℂ} (hw : w ≠ 0) (eq : ‖v‖ = ‖w‖) :
    Complex.exp ((↑(angle v - angle w) : ℂ) * Complex.I) = v / w := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  have ph (z : ℂ) : ‖z‖ * Complex.exp ((angle z : ℂ) * Complex.I) = -z := by
    simpa [angle] using Complex.norm_mul_exp_arg_mul_I (-z)
  have : (↑‖w‖ : ℂ) ≠ 0 := by simpa
  rw [← mul_div_mul_left _ _ this, ph, ← eq, ph, neg_div_neg_eq]

theorem exists_index {v : ℂ} (hw : w ≠ 0) (eq : ‖v‖ = ‖w‖) (hp : v^m = w^m)
    (ord : angle w ≤ angle v)
    (short : angle v - angle w < 2 * π * b) :
    ∃ i : ℕ, i < b * m ∧ stdAddChar (i : ZMod m) = v / w := by
  have pos : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  let θ := angle v - angle w
  have e : Complex.exp (m * ((θ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, turn hw eq, div_pow, hp, div_self (pow_ne_zero _ hw)]
  obtain ⟨j, ej⟩ := Complex.exp_eq_one_iff.mp e
  have r : (m : ℝ) * θ = j * (2 * π) := by
    rw [← mul_assoc, ← mul_assoc (j : ℂ)] at ej
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero ej
  have p : 0 < 2 * π := by positivity
  have nonneg : 0 ≤ (j : ℝ) := by
    apply nonneg_of_mul_nonneg_left _ p
    rw [← r]
    exact mul_nonneg pos.le (sub_nonneg.mpr ord)
  lift j to ℕ using (by exact_mod_cast nonneg)
  refine ⟨j, ?_, ?_⟩
  · push_cast at r
    apply lt_of_mul_lt_mul_right _ p.le
    rw [← r]
    exact (mul_lt_mul_of_pos_left short pos).trans_eq (by ring)
  · rw [← turn hw eq, ← Int.cast_natCast, stdAddChar_coe]
    congr 1
    have : (m : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    apply (div_eq_iff this).mpr
    linear_combination -ej

/-! ## Tracking one root-of-unity ratio class -/

variable {J S : Set ℕ}

private theorem wave_value (s : Finset ℂ) (v : ℂ) (h : ℂ → ℕ) (vn : v ≠ 0)
    (index : ∀ w ∈ s, stdAddChar (h w : ZMod m) = v / w)
    (n : ℕ) :
    wave T U s x n = value s (gap T U) h (n : ZMod m) * ((x : ℂ) / v)^n := by
  rw [value, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have eq : h w • (n : ZMod m) = n • (h w : ZMod m) := by
    simp only [nsmul_eq_mul, mul_comm]
  rw [mul_assoc, ← AddChar.map_nsmul_eq_pow, eq, AddChar.map_nsmul_eq_pow, index w hw,
    ← mul_pow, show v / w * ((x : ℂ) / v) = (x : ℂ) / w by field_simp]

private theorem div_unique {a b c : ℂ} (ha : a ≠ 0) (e : a / b = a / c) : b = c := by
  rw [div_eq_mul_inv, div_eq_mul_inv] at e
  exact inv_injective (mul_left_cancel₀ ha e)

private theorem pick_out
    (hx : 0 < x) (low : rate T U id (J \ S) < (ENNReal.ofReal x)⁻¹) (hs : ¬ Thick S)
    (s : Finset ℂ) (v : ℂ) (h : ℂ → ℕ) (norm : ‖v‖ = x)
    (sub : s ⊆ sites T U x)
    (sep : ∀ w ∈ sites T U x \ s, ∀ n : ℕ, 0 < n → v^n ≠ w^n)
    (index : ∀ w ∈ s, stdAddChar (h w : ZMod m) = v / w)
    (a : ZMod m) (ha : a ∈ classes J m) :
    value s (gap T U) h a = 0 := by
  let K := (J ∩ {n : ℕ | (n : ZMod m) = a}) \ S
  have hk : Thick K := Thick.diff ha hs
  have vn : v ≠ 0 := norm_pos_iff.mp (norm.symm ▸ hx)
  apply isolate hk (sites T U x \ s) _ ((x : ℂ) / v)
    (fun w => (gap T U w : ℂ)) (fun w => (x : ℂ) / w)
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, norm, div_self hx.ne']
  · intro w hw n hn e
    apply sep w hw n hn
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [div_pow, div_pow] at e
    exact div_unique (pow_ne_zero _ this) e
  · have le : atTop ⊓ 𝓟 K ≤ atTop ⊓ 𝓟 (J \ S) :=
      inf_le_inf_left _ (principal_mono.mpr fun _ h => ⟨h.1.1, h.2⟩)
    refine ((wave_tendsto hx tendsto_id low).mono_left le).congr' ?_
    apply mem_inf_of_right
    rintro n ⟨⟨-, e : (n : ZMod m) = a⟩, -⟩
    simp only [_root_.Set.mem_ofPred_eq, id_eq]
    rw [← e, ← wave_value s v h vn index, add_comm]
    exact (Finset.sum_sdiff sub).symm

private theorem clear_powers (z : ℂ) (s : Finset ℂ) :
    ∃ d > 0, ∀ n : ℕ, d ∣ n → ∀ w ∈ s, ∀ k : ℕ, 0 < k → z^k = w^k → z^n = w^n := by
  have each (w : ℂ) : ∃ j > 0, ∀ k : ℕ, 0 < k → z^k = w^k → z^j = w^j := by
    by_cases h : ∃ k : ℕ, 0 < k ∧ z^k = w^k
    · obtain ⟨k, hk, e⟩ := h
      exact ⟨k, hk, fun _ _ _ => e⟩
    · exact ⟨1, by decide, fun k hk e => (h ⟨k, hk, e⟩).elim⟩
  choose j pos good using each
  refine ⟨s.prod j, Finset.prod_pos (fun w _ => pos w), ?_⟩
  intro n div w hw k hk e
  obtain ⟨l, rfl⟩ := dvd_trans (Finset.dvd_prod_of_mem j hw) div
  rw [pow_mul, pow_mul, good w k hk e]

variable {rat : Prop}

private theorem impossible (lo : 1/2 < b) (hi : b ≤ 1)
    (hr : rat → ∀ z, ∃ q : ℚ, gap T U z = q)
    (hx : 0 < x) (low : rate T U id (J \ S) < (ENNReal.ofReal x)⁻¹) (hs : ¬ Thick S)
    (zone : innerRadius b < x ∨ b = 1 ∨ Left T U)
    (size : b * m ≤ (enlarge rat (classes J m)).ncard)
    (s : Finset ℂ) (ne : s.Nonempty) (sub : s ⊆ sites T U x)
    (norm : ∀ w ∈ s, ‖w‖ = x)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v^m = w^m)
    (sep : ∀ v ∈ s, ∀ w ∈ sites T U x \ s, ∀ n : ℕ, 0 < n → v^n ≠ w^n) : False := by
  obtain ⟨v, hv, max⟩ := s.exists_max_image angle ne
  have bounds w (hw : w ∈ s) :=
    arc hx lo hi zone (norm w hw) (mem_sites.mp (sub hw)).2.1
  have each w (hw : w ∈ s) :
      ∃ i : ℕ, i < b * m ∧ stdAddChar (i : ZMod m) = v / w := by
    apply exists_index (mem_sites.mp (sub hw)).1
      ((norm v hv).trans (norm w hw).symm) (hp v hv w hw) (max w hw)
    linarith [(bounds w hw).1, (bounds v hv).2]
  choose! h small index using each
  have zero := pick_out hx low hs s v h (norm v hv) sub (sep v hv) index
  obtain ⟨vn, vg, -⟩ := mem_sites.mp (sub hv)
  apply vg
  refine zero_of_enlarge s _ h rat _ hr ?_ ?_ zero v hv
  · intro i hi j hj e
    apply div_unique vn
    rw [← index i hi, ← index j hj, e]
  · exact fun i hi => Nat.cast_lt.mp ((small i hi).trans_le size)

/-- The width/arc recovery bound. -/
theorem recover_at {R : ℝ≥0∞} (hr : rat → ∀ z, ∃ q : ℚ, gap T U z = q)
    (wide : Wide rat J b) (lo : 1/2 < b) (hi : b ≤ 1) (hs : ¬ Thick S)
    (low : rate T U id (J \ S) ≤ R⁻¹) (z : ℂ) (zn : z ≠ 0) (lt : ‖z‖ₑ < R)
    (zone : innerRadius b < ‖z‖ ∨ b = 1 ∨ Left T U) :
    T.m z = U.m z := by
  by_contra zg
  let allSites := sites T U ‖z‖
  obtain ⟨d, hd, kill⟩ := clear_powers z allSites
  obtain ⟨m, pos, div, size⟩ := wide d hd
  have : NeZero m := ⟨pos.ne'⟩
  let s := allSites.filter fun w => z^m = w^m
  have zs : z ∈ s := Finset.mem_filter.mpr
    ⟨mem_sites.mpr ⟨zn, sub_ne_zero.mpr zg, le_rfl⟩, rfl⟩
  rw [← ofReal_norm] at lt
  have pow w (hw : w ∈ s) : z^m = w^m := (Finset.mem_filter.mp hw).2
  refine impossible lo hi hr (norm_pos_iff.mpr zn)
    (low.trans_lt (ENNReal.inv_lt_inv.mpr lt)) hs zone size s ⟨z, zs⟩
    (Finset.filter_subset ..) ?_ (fun v hv w hw => (pow v hv).symm.trans (pow w hw)) ?_
  · intro w hw
    apply (pow_left_inj₀ (norm_nonneg w) (norm_nonneg z) pos.ne').mp
    rw [← norm_pow, ← norm_pow, pow w hw]
  · intro v hv w hw n hn e
    obtain ⟨wa, ws⟩ := Finset.mem_sdiff.mp hw
    apply ws
    apply Finset.mem_filter.mpr
    refine ⟨wa, kill m div w wa (m*n) (Nat.mul_pos pos hn) ?_⟩
    calc z^(m*n) = v^(m*n) := by rw [pow_mul, pow_mul, pow v hv]
         _ = w^(m*n) := by rw [mul_comm m n, pow_mul, pow_mul, e]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor
