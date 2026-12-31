module

public import OAI.ArithmeticGeometry.Langlands.CompleteUnram
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Trace-one elements
-/

open OAI.NumberTheory.Langlands

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.completeUnram

open Finset

variable {p : ℕ} [Fact p.Prime] {g : Gp p}

private theorem exists_root (hg : periodUnram.IsFrob g) {f : ℕ} (hf : f ≠ 0) :
    ∃ x : completeUnram p,
      IsPrimitiveRoot x (p^f - 1) ∧
      ‖((p^f - 1 : ℕ) : completeUnram p)‖ = 1 ∧
      ∀ i : ℕ, g^i • x = x^(p^i) := by
  have hp : p.Prime := Fact.out
  let N := p^f - 1
  have hpf : 1 < p^f := one_lt_pow₀ hp.one_lt hf
  have hc : p.Coprime N := by
    refine hp.coprime_iff_not_dvd.mpr (fun h => hp.not_dvd_one ?_)
    rw [show 1 = p^f - N by dsimp [N]; omega]
    exact Nat.dvd_sub (dvd_pow_self p hf) h
  have : NeZero N := ⟨by dsimp [N]; omega⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (QpBar p) N
  let y : periodUnram p := ⟨x, periodUnram.mem p hc hx.pow_eq_one⟩
  have hy : IsPrimitiveRoot y N :=
    .of_map_of_injective (f := (periodUnram p).val) hx (periodUnram p).val.injective
  refine ⟨ofUnram p y, hy.map_of_injective (ofUnram p).injective, ?_, ?_⟩
  · rw [← map_natCast (algebraMap ℚ_[p] (completeUnram p))]
    exact (norm_algebraMap' (completeUnram p) (N : ℚ_[p])).trans (Padic.norm_natCast_eq_one_iff.mpr hc)
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have : periodUnram.restrict g y = y^p := Subtype.ext (by
      rw [periodUnram.coe_restrict]; exact hg x N hc hx.pow_eq_one)
    rw [pow_succ', mul_smul, ih, smul_pow', smul_ofUnram, this, map_pow,
      ← pow_mul, pow_succ']

/-- Fourier resolution of cycle powers on completeUnram. -/
theorem exists_resolution (hg : periodUnram.IsFrob g)
    {f n : ℕ} (hf : f ≠ 0) (hn : n ≠ 0) :
    ∃ (N : ℕ) (a b : ℕ → completeUnram p), 0 < N ∧
      (∀ j, ‖a j‖ = 1 ∧ ‖b j‖ = 1 ∧ (g^f)^n • b j = b j) ∧
      ∀ i < n, ∑ j ∈ range N, a j * ((g^f)^i • b j) = if i = 0 then 1 else 0 := by
  obtain ⟨x, hx, hN, hgx⟩ := exists_root hg (mul_ne_zero hf hn)
  let N := p^(f*n) - 1
  have hNc : (N : completeUnram p) ≠ 0 := norm_ne_zero_iff.mp (by rw [hN]; exact one_ne_zero)
  have hNp : 0 < N := Nat.pos_of_ne_zero (by exact_mod_cast hNc)
  have hp : p.Prime := Fact.out
  have hx1 : ‖x‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg x) hNp.ne', ← norm_pow, hx.pow_eq_one, norm_one]
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx1]; exact one_ne_zero)
  refine ⟨N, fun j => (N : completeUnram p)⁻¹ * x⁻¹^j, fun j => x^j, hNp, ?_, ?_⟩
  · intro j
    refine ⟨by rw [norm_mul, norm_inv, hN, norm_pow, norm_inv, hx1]; simp,
      by rw [norm_pow, hx1, one_pow], ?_⟩
    rw [smul_pow', ← pow_mul, hgx, show p^(f*n) = N+1 by dsimp [N] at *; omega,
      pow_succ, hx.pow_eq_one, one_mul]
  · intro i hi
    simp only [smul_pow', ← pow_mul, hgx]
    simp only [pow_mul x, mul_assoc, ← mul_pow, ← mul_sum]
    split_ifs with hi'
    · subst i
      simp [hx0, hNc]
    · have hd : 1 < p^(f*i) := one_lt_pow₀ hp.one_lt (mul_ne_zero hf hi')
      have hd' : p^(f*i) < p^(f*n) := pow_lt_pow_right₀ hp.one_lt
        (Nat.mul_lt_mul_of_pos_left hi (Nat.pos_of_ne_zero hf))
      have e := hx.dvd_of_pow_eq_one (p^(f*i)-1)
      have hne : x⁻¹ * x^(p^(f*i)) ≠ 1 := by
        intro h
        rw [show p^(f*i) = p^(f*i)-1+1 by omega, pow_succ', inv_mul_cancel_left₀ hx0] at h
        have := Nat.le_of_dvd (by omega) (e h)
        omega
      rw [geom_sum_eq hne, mul_pow, inv_pow, pow_right_comm _ _ N, hx.pow_eq_one]
      simp

theorem exists_trace (hg : periodUnram.IsFrob g)
    {f n : ℕ} (hf : f ≠ 0) (hn : n ≠ 0) :
    ∃ x : completeUnram p, ‖x‖ = 1 ∧ (g^f)^n • x = x ∧
      1 ≤ ‖∑ i ∈ range n, (g^f)^i • x‖ := by
  obtain ⟨N, a, b, Npos, hab, hsum⟩ := exists_resolution hg hf hn
  have h : ∑ j ∈ range N, a j * (∑ i ∈ range n, (g^f)^i • b j) = 1 := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_congr rfl (fun i hi => hsum i (mem_range.mp hi))]
    simp [Nat.pos_of_ne_zero hn]
  obtain ⟨j, _, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := range N) ⟨0, mem_range.mpr Npos⟩ (fun j => a j * (∑ i ∈ range n, (g^f)^i • b j))
  rw [h, norm_one, norm_mul, (hab j).1, one_mul] at hj
  exact ⟨b j, (hab j).2.1, (hab j).2.2, hj⟩

end OAI.ArithmeticGeometry.Langlands.completeUnram
end
end

/-!
# Additive Lang in the completed unramified field
-/

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.completeUnram
open Finset Filter Topology

variable {p : ℕ} [Fact p.Prime] {g : Gp p}

private theorem sum_bound {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {x : ℕ → completeUnram p}
    (h : ∀ i, ‖x i‖ ≤ r) : ‖∑ i ∈ range n, x i‖ ≤ r := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (h n))

private theorem norm_action (g : Gp p) (x : completeUnram p) : ‖g • x‖ = ‖x‖ :=
  (isometry_smul _ g).norm_map_of_map_zero (smul_zero g) x

private def tr (g : Gp p) (n : ℕ) (a : completeUnram p) := ∑ i ∈ range n, g^i • a

private theorem tr_le (g : Gp p) (n : ℕ) (a : completeUnram p) : ‖tr g n a‖ ≤ ‖a‖ :=
  sum_bound (norm_nonneg _) n (fun _ => (norm_action _ a).le)

private theorem small (g : Gp p) (a : completeUnram p) :
    ∃ n : ℕ, n ≠ 0 ∧ ‖tr g n a‖ ≤ ‖a‖ / 2 := by
  by_cases ha : a = 0
  · exact ⟨1, by simp, by simp [tr, ha]⟩
  have he : ∀ᶠ h : Gp p in 𝓝 1, ‖h • a - a‖ < ‖a‖ / 2 :=
    (show Continuous (fun h : Gp p => ‖h • a - a‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using (half_pos (norm_pos_iff.mpr ha))))
  obtain ⟨d, hd, h⟩ := frequently_atTop.mp ((mapClusterPt_one_atTop_pow g).frequently he) 1
  have hs (n : ℕ) : ‖tr g (n*d) a - n * tr g d a‖ ≤ ‖a‖ / 2 := by
    induction n with
    | zero => simp [tr]; positivity
    | succ n ih =>
      have heq : tr g (n.succ*d) a - n.succ * tr g d a =
          (tr g (n*d) a - n * tr g d a) + tr g (n*d) (g^d • a - a) := by
        unfold tr
        rw [Nat.succ_mul, add_comm (n*d), sum_range_add]
        simp only [smul_sub, ← mul_smul, ← pow_add, add_comm d, sum_sub_distrib,
          Nat.cast_succ, add_mul, one_mul]
        abel
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih ((tr_le ..).trans h.le))
  have hp : p.Prime := Fact.out
  refine ⟨p*d, mul_ne_zero hp.ne_zero (by omega), ?_⟩
  rw [← sub_add_cancel (tr g (p*d) a) (p * tr g d a)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hs p) ?_)
  have : ‖(p : completeUnram p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (completeUnram p))]
    exact (norm_algebraMap' (completeUnram p) (p : ℚ_[p])).trans Padic.norm_p
  rw [norm_mul, this, inv_mul_eq_div]
  exact div_le_div₀ (norm_nonneg _) (tr_le ..) (by norm_num) (by exact_mod_cast hp.two_le)

private theorem improve (hg : periodUnram.IsFrob g)
    {f : ℕ} (hf : f ≠ 0) (a : completeUnram p) :
    ∃ y, ‖y‖ ≤ ‖a‖ ∧ ‖a - (g^f • y - y)‖ ≤ ‖a‖ / 2 := by
  let h := g^f
  obtain ⟨n, hn, ha⟩ := small h a
  obtain ⟨x, hx, hx', ht⟩ := exists_trace hg hf hn
  change h^n • x = x at hx'
  let t := tr h n x
  have ht' : ‖t‖ = 1 := le_antisymm ((tr_le ..).trans hx.le) ht
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht']; exact one_ne_zero)
  have step (v : completeUnram p) (i : ℕ) : h • tr h i v = tr h (i+1) v - v := by
    rw [tr, smul_sum, tr, sum_range_succ']
    simp only [pow_succ', mul_smul, pow_zero, one_smul, add_sub_cancel_right]
  have htfix : h • t = t := by rw [step, tr, sum_range_succ, hx', add_sub_cancel_right]; rfl
  let b (i : ℕ) := (h^i • x) * tr h i a
  let z := ∑ i ∈ range n, b i
  have hb (i) : h • b i = b (i+1) - (h • h^i • x) * a := by
    dsimp only [b]
    rw [smul_mul', step, mul_sub, pow_succ', mul_smul]
  have hz : h • z - z = x * tr h n a - t * a := by
    have hv : ∑ i ∈ range n, h • h^i • x = t := by rw [← smul_sum]; exact htfix
    dsimp only [z]
    simp only [smul_sum, hb, sum_sub_distrib, ← sum_mul, hv]
    rw [sub_right_comm, ← sum_sub_distrib, sum_range_sub,
      show b 0 = 0 by simp [b, tr], sub_zero, show b n = _ from congrArg (· * tr h n a) hx']
  refine ⟨-(z/t), ?_, ?_⟩
  · rw [norm_neg, norm_div, ht', div_one]
    refine sum_bound (norm_nonneg _) n (fun i => ?_)
    dsimp only [b]
    rw [norm_mul, norm_action, hx, one_mul]
    exact tr_le ..
  · have hdiv : h • (z/t) = (h • z) / t := by
      nth_rw 2 [← htfix]
      exact map_div₀ (MulSemiringAction.toRingHom _ _ h) z t
    have : a - (h • -(z/t) - -(z/t)) = x * tr h n a / t := by
      rw [smul_neg, hdiv, ← neg_sub', ← sub_div, hz,
        sub_div, mul_div_cancel_left₀ _ ht0]
      abel
    rw [this, norm_div, norm_mul, ht', div_one, hx, one_mul]
    exact ha

public theorem lang_additive (hg : periodUnram.IsFrob g)
    {f : ℕ} (hf : f ≠ 0) (a : completeUnram p) :
    ∃ y, ‖y‖ ≤ ‖a‖ ∧ g^f • y - y = a := by
  let r (y : completeUnram p) := a - (g^f • y - y)
  choose e he hr using improve hg hf
  let u : ℕ → completeUnram p := Nat.rec 0 (fun _ y => y + e (r y))
  have hb (n) : ‖r (u n)‖ ≤ ‖a‖ * (1/2)^n := by
    induction n with
    | zero => simp [u, r]
    | succ n ih =>
      have : r (u (n+1)) = r (u n) - (g^f • e (r (u n)) - e (r (u n))) := by
        dsimp [r, u]; rw [smul_add]; abel
      rw [this, pow_succ, ← mul_assoc, mul_one_div]
      exact (hr _).trans (by gcongr)
  have hu : CauchySeq u := by
    refine cauchySeq_of_le_geometric (1/2) ‖a‖ (by norm_num) (fun n => ?_)
    change dist (u n) (u n + _) ≤ _
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact (he _).trans (hb n)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨y, le_of_tendsto_of_tendsto' hy.norm tendsto_const_nhds (fun n => ?_), ?_⟩
  · induction n with
    | zero => simp [u]
    | succ n ih =>
      refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih ?_)
      exact ((he _).trans (hb n)).trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num)))
  · have : ‖r y‖ ≤ 0 := by
      rw [← mul_zero ‖a‖]
      exact le_of_tendsto_of_tendsto'
        ((show Continuous r by unfold r; fun_prop).continuousAt.tendsto.comp hy).norm
        (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num))) hb
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp this)).symm

end OAI.ArithmeticGeometry.Langlands.completeUnram
end
