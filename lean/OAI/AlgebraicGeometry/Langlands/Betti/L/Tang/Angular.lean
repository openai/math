module

public import OAI.AlgebraicGeometry.Langlands.Betti.L.Beam
public import OAI.AlgebraicGeometry.Langlands.Betti.KBase

/-!
# FS curvature linear algebra in a tangent fiber

L is the derivative of a coordinate vector z. Split it into the
component along z (covector a) and the perpendicular component m.
Thus the Euclidean form scaled by the squared length splits
into an angular form (FS) and radial piece β.
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L
open Blade
open scoped ComplexConjugate ComplexOrder ContDiff

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {k n : ℕ}


structure Tang (n k : ℕ) where
  z : V k
  ne : z ≠ 0
  vel : V n →L[ℂ] V k

namespace Tang

variable (t : Tang n k)

def r : ℂ := size t.z

lemma pos : 0 < t.r :=
  Complex.zero_lt_real.mpr (size_pos t.ne)

lemma range : t.r = ∑ i, conj (t.z i) * t.z i := size_eq t.z

lemma cr : conj t.r = t.r := Complex.conj_ofReal _

def slot (L : V n →L[ℂ] V k) (i : Fin k) : V n →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp L

def dz := slot t.vel

def a : V n →L[ℂ] ℂ :=
  t.r⁻¹ • ∑ i, conj (t.z i) • t.dz i

def m := t.vel - t.a.smulRight t.z

lemma moment : ∑ i, conj (t.z i) • t.dz i = t.r • t.a := by
  rw [a, smul_smul, mul_inv_cancel₀ t.pos.ne', one_smul]

lemma proj (i) : slot t.m i = t.dz i - t.z i • t.a := by
  ext v
  change _ - t.a v * t.z i = _ - t.z i * t.a v
  rw [mul_comm]; rfl

lemma orth : ∑ i, conj (t.z i) • slot t.m i = 0 := by
  simp only [proj, smul_sub, smul_smul, Finset.sum_sub_distrib, moment, ← Finset.sum_smul,
    ← range, sub_self]

lemma deficient : ¬ Function.Surjective t.m := by
  intro h
  obtain ⟨x, hx⟩ := h t.z
  apply t.pos.ne'
  rw [range]
  have hi i : slot t.m i x = t.z i := congrFun hx i
  simpa [sum_apply, hi] using
    DFunLike.congr_fun t.orth x

lemma faithful (h : Function.Injective t.vel)
    {i} (hi : t.z i ≠ 0) (h0 : t.dz i = 0) :
    Function.Injective t.m := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e : t.vel v = t.a v • t.z := sub_eq_zero.mp hv
  have ee : t.dz i v = t.a v * t.z i := congrFun e i
  rw [h0, zero_apply] at ee
  apply h
  rw [map_zero, e, (mul_eq_zero.mp ee.symm).resolve_right hi, zero_smul]

def cv : (V n →L[ℂ] ℂ) →ₗ[ℂ] Blade n where
  toFun f := cov (f.restrictScalars ℝ)
  map_add' f g := cov.map_add (f.restrictScalars ℝ) (g.restrictScalars ℝ)
  map_smul' z f := cov.map_smul z (f.restrictScalars ℝ)

lemma euclidean (L : V n →L[ℂ] V k) :
    cPull L (euclid k) =
    Complex.I • ∑ i, cv (slot L i) * cc (cv (slot L i)) := by
  rw [euclid, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cPull, vol, map_smul, map_mul, ← cc_dz, pull_cc]
  simp only [Blade.dz, pull_cov]
  rfl

lemma variance :
    cPull t.m (euclid k) =
    cPull t.vel (euclid k) - t.r • Complex.I • (cv t.a * cc (cv t.a)) := by
  rw [euclidean, euclidean, smul_comm t.r, ← smul_sub]
  congr 1
  have first i :
      cv (slot t.m i) * cc (cv (slot t.m i)) =
        (cv (slot t.vel i) * cc (cv (slot t.vel i)) -
          cv t.a * cc (cv (conj (t.z i) • t.dz i))) -
        cv (conj (t.z i) • slot t.m i) * cc (cv t.a) := by
    simp only [proj, dz, map_sub, map_smul, cc_smul, starRingEnd_self_apply]
    rw [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
  simp only [first, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← map_sum, orth, map_zero, zero_mul, sub_zero,
    ← Finset.mul_sum, ← map_sum, ← map_sum, moment, map_smul, cc_smul, cr, mul_smul_comm]

def std := t.r⁻¹ • cPull t.vel (euclid k)
def angular := t.r⁻¹ • cPull t.m (euclid k)
def beta := Complex.I • (cv t.a * cc (cv t.a))

lemma decomp : t.angular = t.std - t.beta := by
  rw [angular, variance, smul_sub, smul_smul, inv_mul_cancel₀ t.pos.ne', one_smul]
  rfl

lemma mixed' : t.angular ∈ mixed n :=
  (mixed n).smul_mem _ (pull_mem_band (euclid_positive k).mixed t.m)

lemma real : cc t.angular = t.angular := by
  rw [angular, cc_smul, map_inv₀, cr, cPull, ← pull_cc, (euclid_positive k).real]

lemma positive (h : Function.Injective t.m) : Positive t.angular where
  mixed := t.mixed'
  real := t.real
  pos v hv := by
    rw [angular, map_smul, smul_eq_mul]
    exact mul_pos (by simpa using t.pos) (((euclid_positive k).pull _ h).pos _ hv)

set_option backward.isDefEq.respectTransparency.types false in
lemma beta_comm (x : Blade n) : t.beta * x = x * t.beta := by
  unfold beta cv
  dsimp
  rw [smul_mul_assoc, mul_smul_comm, cc_cov, mul_assoc, cov_mul _ x, ← mul_assoc,
    cov_mul _ (flip x), Blade.flip_flip, mul_assoc]

set_option backward.isDefEq.respectTransparency.types false in
lemma beta_nil : t.beta * t.beta = 0 := by
  unfold beta cv
  dsimp
  rw [smul_mul_assoc, mul_smul_comm, cc_cov, mul_assoc, ← mul_assoc _ (cov _) (cov _),
    cov_swap, neg_mul, mul_assoc, cov_sq]
  simp

lemma binomial (x : Blade n) (c : ℂ) (k : ℕ) :
    (x + c • t.beta)^k = x^k + (c * k) • (x^(k-1) * t.beta) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, ih, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, mul_assoc _ t.beta t.beta, beta_nil]
      simp only [mul_zero, smul_zero, add_zero, Nat.succ_sub_one]
      rw [mul_assoc _ t.beta, beta_comm, ← mul_assoc, ← pow_succ, ← pow_succ,
        add_assoc, ← add_smul, Nat.cast_succ (n := k+1), mul_add, mul_one, add_comm c]

section
variable (u : Tang n n)

lemma angular_top : top (u.angular ^ n) = 0 := by
  have h : (u.m.restrictScalars ℝ).det = 0 := by
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot, Ne,
      LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
    exact u.deficient
  rw [angular, smul_pow, ← map_pow, map_smul, cPull, top_pull, h]
  simp

lemma std_positive (h : Function.Injective u.vel) : 0 < top (u.std ^ n) := by
  rw [std, smul_pow, map_smul, smul_eq_mul]
  exact mul_pos (pow_pos (by simpa using u.pos) _) (((euclid_positive n).pull _ h).top_pow)

lemma blend (c b : ℂ) :
    top ((c • u.angular + b • u.beta)^n) = c^(n-1) * b * top (u.std ^ n) := by
  have e : u.std = u.angular + (1 : ℂ) • u.beta := by rw [decomp]; simp
  rw [binomial, map_add, smul_pow, map_smul, angular_top, smul_zero, zero_add, map_smul,
    smul_pow, smul_mul_assoc, map_smul, e, binomial, map_add, angular_top, zero_add, map_smul]
  simp only [smul_eq_mul]
  ring

end
end Tang
end OAI.AlgebraicGeometry.Langlands.Betti.L
