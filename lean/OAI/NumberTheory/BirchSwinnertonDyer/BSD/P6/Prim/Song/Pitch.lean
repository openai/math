module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ULog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction

/-! Quadratic congruence for reading log cyclotomic (up to unramified). -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
open Common Filter Function Topology
open scoped Nat

namespace Song

open QModZ

variable [Plate] {p : Nat.Primes}
local notation "O" => Gauss ℤ_[p]
local notation "pr" => PadicInt.toZModPow
local notation "drop" => gRed p

lemma drop_lower {m n : ℕ} (h : m ≤ n) {v w : O}
    (e : drop n v = drop n w) : drop m v = drop m w := by
  rw [← gMod_red p (pow_dvd_pow _ h), e, gMod_red]

lemma pr_trace (n : ℕ) (w : O) : pr n (gTrace w) = gTrace (drop n w) :=
  (gTrace_gMap ..).symm

omit [Plate] in
lemma pr_zero {n : ℕ} (x : ℤ_[p]) :
    pr n x = 0 ↔ (p.val : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma drop_zero {n : ℕ} (v : O) :
    drop n v = 0 ↔ (p.val : O) ^ n ∣ v := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (pr_zero _).mp
      (show pr n v.re = 0 from congrArg QuadraticAlgebra.re h)
    obtain ⟨y,hy⟩ := (pr_zero _).mp
      (show pr n v.im = 0 from congrArg QuadraticAlgebra.im h)
    refine ⟨⟨x,y⟩, ?_⟩
    rw [← Nat.cast_pow]
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] <;> simp [hx,hy]
  · rintro ⟨w,rfl⟩
    rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, d_in_Gd, zero_mul]

lemma drop_shift {k h : ℕ} {v w : O} (e : drop h v = drop h w) :
    drop (k+h) ((p.val : O)^k * v) = drop (k+h) ((p.val : O)^k * w) := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, drop_zero, pow_add]
  exact mul_dvd_mul_left _ ((drop_zero _).mp (by rw [map_sub, e, sub_self]))

omit [Plate] in
private lemma norm_approx {k h : ℕ} (hk : h < k) {b : ℤ_[p]}
    (hb : pr k b = pr k 1) :
    ofPadic (ulog p (b : ℚ_[p]) / (p.val : ℚ_[p])^(k+h)) = padicStep (k+h) (b - 1) := by
  let t := ‖(p.val : ℚ_[p])‖
  have ht : 0 < t := norm_pos_iff.mpr (NeZero.ne _)
  have ht' : t ≤ 1/2 := by
    dsimp [t]
    rw [Padic.norm_p, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.prop.two_le)
  have hb' : ‖(b : ℚ_[p]) - 1‖ ≤ t^k := by
    unfold t
    rw [← norm_pow]
    have H : padicStep k (b - 1) = 0 := by
      rw [map_sub, sub_eq_zero, padicStep_eq_iff, hb]
    exact (padicStep_eq_zero ..).mp H
  have hh : ‖(b : ℚ_[p]) - 1‖ ≤ 1/2 := by
    exact hb'.trans ((pow_le_of_le_one ht.le (by linarith) (by omega)).trans ht')
  rw [← ofPadic_step, PadicInt.coe_sub, PadicInt.coe_one, ofPadic_eq_iff, ← sub_div,
    norm_div, norm_pow, div_le_one (pow_pos ht _)]
  calc
    _ ≤ 2 * ‖(b : ℚ_[p]) - 1‖^2 := ulog_error p hh
    _ ≤ 2 * (t^k)^2 := by gcongr
    _ ≤ 2 * t^(k+h+1) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le (by linarith) (by omega)) (by norm_num)
    _ ≤ t^(k+h) := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (by linarith)

private lemma norm_expand (k : ℕ) (w : O) :
    (1 - (p.val : O)^k * w).norm =
      1 - (p.val : ℤ_[p])^k * gTrace w + (p.val : ℤ_[p])^(k+k) * w.norm := by
  rw [← Nat.cast_pow]
  rw [gN_formula, gN_formula, gTrace_apply]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [Nat.cast_pow, pow_add]
  unfold paramA paramB
  ring

private lemma pr_norm (n : ℕ) (z : O) :
    pr n z.norm = (drop n z).norm :=
  (norm_gMap ..).symm

lemma read_norm {k h : ℕ} (hk : h < k) {b w : O}
    (e : drop (k+h) b = drop (k+h) (1 - (p.val : O)^k * w)) :
    ofPadic (ulog p (b.norm : ℚ_[p]) / (p.val : ℚ_[p])^(k+h)) =
      -padicStep h (gTrace w) := by
  have eb : pr k b.norm = pr k 1 := by
    rw [pr_norm, drop_lower (show k ≤ k+h by omega) e, map_sub, map_one, map_mul,
      map_pow, map_natCast, ← Nat.cast_pow, d_in_Gd, zero_mul, sub_zero, map_one, map_one]
  have er : pr (k+h) (b.norm - 1) =
      pr (k+h) (-((p.val : ℤ_[p])^k * gTrace w)) := by
    have h0 : pr (k+h) ((p.val : ℤ_[p])^(k+k)) = 0 :=
      (pr_zero _).mpr (pow_dvd_pow _ (by omega))
    rw [map_sub, pr_norm, e, ← pr_norm, norm_expand, map_add, map_mul _ _ w.norm,
      h0, zero_mul, add_zero, map_sub, map_neg]
    abel
  rw [norm_approx hk eb, (padicStep_eq_iff ..).mpr er, map_neg,
    ← ofPadic_step, ← ofPadic_step, pow_add,
    PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
    mul_div_mul_left _ _ (pow_ne_zero _ (NeZero.ne _))]

private lemma read_stab_base {n h k : ℕ} (hn : h < n) (hk : k+h = n+n)
    {b w a : O} {v : Oˣ} (hv : drop n w = drop n v.val)
    (hb : drop (n+n) ((b - 1) * w) = drop (n+n) ((p.val : O)^k * -a)) :
    padicStep h (gTrace (v⁻¹.val * a)) =
      ofPadic (-((p.val : ℚ_[p])^(n+n))⁻¹ * ulog p (b.norm : ℚ_[p])) := by
  have hu : IsUnit w := by
    rw [isUnit_gauss_padic_iff_pow p (show n ≠ 0 by omega), hv]
    exact v.isUnit.map _
  have h' : drop (n+n) ((b - 1) * w) = drop (n+n) ((p.val : O)^k * -(w*(v⁻¹.val*a))) := by
    rw [hb, ← hk]
    apply drop_shift
    rw [map_neg, map_neg, map_mul, drop_lower hn.le hv, ← map_mul]
    simp
  have e : drop (k+h) b = drop (k+h) (1 - (p.val : O)^k * (v⁻¹.val*a)) := by
    rw [hk]
    apply (hu.map (drop (n+n))).mul_left_inj.mp
    simp only [map_mul, map_sub, map_neg] at h' ⊢
    linear_combination h'
  rw [neg_mul, ← div_eq_inv_mul, map_neg, ← hk, read_norm (by omega : h < k) e, neg_neg]

lemma read_stab {n h k : ℕ} (hn : h < n) (hk : k+h = n+n)
    {e b z a : O} {v : Oˣ} (he : e*e=e) (hz : drop n z = drop n (e * v.val))
    (ha : e*a=a)
    (hb : drop (n+n) ((b - 1) * z) = drop (n+n) ((p.val : O)^k * -a)) :
    padicStep h (gTrace (v⁻¹.val * a)) =
      ofPadic (-((p.val : ℚ_[p])^(n+n))⁻¹ * ulog p ((1-e + e*b).norm : ℚ_[p])) := by
  refine read_stab_base hn hk (w := z + (1-e)*v.val) ?_ ?_
  · rw [map_add, hz, ← map_add, ← add_mul, show e+(1-e)=1 by ring, one_mul]
  · rw [show (1-e + e*b - 1) * (z + (1-e)*v.val) = e*((b-1)*z) by
      linear_combination - (b-1)*v.val * he]
    rw [map_mul, hb, ← map_mul, mul_left_comm, mul_neg, ha]

end Song
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
