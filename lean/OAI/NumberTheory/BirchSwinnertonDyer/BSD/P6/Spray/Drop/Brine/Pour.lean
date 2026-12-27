module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Brine

/-!
# Dissection and pouring over the boundary field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace Brine

local notation "ι" => algebraMap (Rift p) (Brine p)

variable {n : ℕ}

lemma coeff_add (i : ℤ) (x y : Brine p) :
    coeff i (x+y) = coeff i x + coeff i y := by
  rw [← sub_eq_iff_eq_add, ← coeff_sub, add_sub_cancel_right]

lemma coeff_scale (i : ℤ) (z : Cp p) (x : Brine p) :
    coeff i (algebraMap _ _ z * x) = z * coeff i x := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [IsScalarTower.algebraMap_apply _ (Rift p), ← map_mul, coeff_rift,
    coeff_rift, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma coeff_pull (hn : 0 < n) (i : ℤ) (x : Brine p) :
    coeff (n*i) (pull hn x) = coeff i x := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [pull_rift, coeff_rift, Rift.coeff_pull_mul, coeff_rift]

/-! ### Slices -/

private lemma slice_uc (i : Fin n) : UniformContinuous (ι ∘ Rift.slice i) :=
  iso.uniformContinuous.comp (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    have he : Rift.slice i x - Rift.slice i y = Rift.slice i (x-y) := by
      ext; simp [Rift.coeff_slice]
    rw [dist_eq_norm, he, NNReal.coe_one, one_mul, dist_eq_norm]
    exact Rift.norm_slice_le ..).uniformContinuous

/-- Read every nth coefficient. -/
def slice (i : Fin n) : Brine p → Brine p := di.extend (ι ∘ Rift.slice i)

@[fun_prop] lemma continuous_slice (i : Fin n) : Continuous (slice (p := p) i) :=
  continuous_extend (slice_uc i)

lemma slice_rift (i : Fin n) (x : Rift p) : slice i (ι x) = ι (Rift.slice i x) :=
  di.extend_eq (slice_uc i).continuous x

lemma coeff_slice (i : Fin n) (x : Brine p) (j : ℤ) :
    coeff j (slice i x) = coeff (n*j+i.val) x := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [slice_rift, coeff_rift, coeff_rift, Rift.coeff_slice]

lemma slice_add (i : Fin n) (x y : Brine p) : slice i (x+y) = slice i x + slice i y :=
  ext fun _ => by simp [coeff_add, coeff_slice]

lemma slice_smul (g : Gp p) (i : Fin n) (x : Brine p) :
    slice i (g • x) = g • slice i x :=
  ext fun _ => by simp [coeff_slice, coeff_smul]

lemma norm_slice_le (i : Fin n) (x : Brine p) : ‖slice i x‖ ≤ ‖x‖ := by
  obtain ⟨j, hj⟩ := exists_norm_coeff (slice i x)
  rw [← hj, coeff_slice]; exact norm_coeff_le ..

variable (hn : 0 < n)

lemma slice_cover (a : Fin n → Brine p) (i : Fin n) :
    slice i (∑ k, pull hn (a k) * S p ^ k.val) = a i := by
  have h : DenseRange (fun b : Fin n → Rift p => fun k => ι (b k)) :=
    DenseRange.piMap (fun _ => dense)
  refine h.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  apply ext; intro j
  rw [coeff_slice]
  simp only [pull_rift, ← rift_X, ← map_pow, ← map_mul, ← map_sum, coeff_rift]
  exact Rift.coeff_cover ..

lemma cover_slice (x : Brine p) :
    ∑ i : Fin n, pull hn (slice i x) * S p ^ i.val = x := by
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  simp only [slice_rift, pull_rift, ← rift_X, ← map_pow, ← map_mul, ← map_sum, Rift.cover_slice]

lemma cover_ext {T : Type*} [CommRing T] (f g : Brine p →+* T)
    (h : ∀ a, f (pull hn a) = g (pull hn a)) (hs : f (S p) = g (S p)) (x : Brine p) :
    f x = g x := by
  rw [← cover_slice hn x]
  simp_rw [map_sum, map_mul, map_pow, h, hs]

/-! ### Pouring -/

variable {K : Type*} [NormedField K] [NormedAlgebra (Brine p) K]
local notation "φ" => algebraMap (Brine p) K

private def flow (n : ℕ) (t : K) : Brine p →+ K :=
  AddMonoidHom.mk' (fun x => ∑ i : Fin n, φ (slice i x) * t ^ i.val) fun x y => by
    simp only [slice_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma flow_cover (t : K) (a : Fin n → Brine p) :
    flow n t (∑ i, pull hn (a i) * S p ^ i.val) = ∑ i, φ (a i) * t ^ i.val := by
  change ∑ i, φ (slice i _) * t ^ i.val = _
  simp_rw [slice_cover]

variable {t : K} (ht : t ^ n = algebraMap (Brine p) K (S p))
include ht

private lemma flow_monomial (x : Brine p) (k : ℕ) :
    flow n t (pull hn x * S p ^ k) = φ x * t ^ k := by
  obtain ⟨i, j, rfl⟩ : ∃ i : Fin n, ∃ j : ℕ, k = n*j+i.val :=
    ⟨⟨_, Nat.mod_lt k hn⟩, k/n, by rw [add_comm]; exact (Nat.mod_add_div k n).symm⟩
  rw [pow_add, pow_mul, ← pull_S hn, ← mul_assoc, ← map_pow, ← map_mul,
    pow_add, pow_mul, ht, ← mul_assoc (φ x), ← map_pow φ, ← map_mul φ]
  simpa [apply_ite, ite_mul] using
    flow_cover hn t (fun r => if r = i then x * S p ^ j else 0)

include hn

private lemma flow_mul (x y : Brine p) :
    flow n t (x*y) = flow n t x * flow n t y := by
  rw [← cover_slice hn x, ← cover_slice hn y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, flow_monomial hn ht,
    flow_monomial hn ht, flow_monomial hn ht, map_mul, pow_add, mul_mul_mul_comm]

/-- Embed by substituting a root of S. -/
@[no_expose] def pour (hn : 0 < n) {t : K} (ht : t ^ n = φ (S p)) : Brine p →+* K where
  toAddMonoidHom := flow n t
  map_one' := by simpa using flow_monomial hn ht 1 0
  map_mul' := flow_mul hn ht

lemma pour_eq (x : Brine p) :
    pour hn ht x = ∑ i : Fin n, φ (slice i x) * t ^ i.val := by rfl

lemma pour_pull (x : Brine p) : pour hn ht (pull hn x) = φ x := by
  change flow _ _ _ = _
  simpa using flow_monomial hn ht x 0

lemma pour_S : pour hn ht (S p) = t := by
  change flow _ _ _ = _
  simpa using flow_monomial hn ht 1 1

lemma root_norm : ‖t‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne', ← norm_pow, ht, norm_algebraMap', norm_S]

lemma norm_pour [IsUltrametricDist K] (x : Brine p) : ‖pour hn ht x‖ = ‖x‖ := by
  have le (y : Brine p) : ‖pour hn ht y‖ ≤ ‖y‖ := by
    rw [pour_eq]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i _
    rw [norm_mul, norm_algebraMap', norm_pow, root_norm hn ht, one_pow, mul_one]
    exact norm_slice_le ..
  apply le_antisymm (le x)
  by_cases hx : x = 0
  · simp [hx]
  have := le x⁻¹
  rwa [map_inv₀, norm_inv, norm_inv, inv_le_inv₀ (by simpa) (by simpa)] at this

lemma pour_cover (a : Fin n → Brine p) :
    pour hn ht (∑ i, pull hn (a i) * S p ^ i.val) = ∑ i, φ (a i) * t ^ i.val := flow_cover ..

lemma pour_constant (x : Cp p) :
    pour hn ht (algebraMap _ _ x) = φ (algebraMap _ _ x) := by
  rw [← (pull hn).commutes x, pour_pull, AlgHom.commutes]

lemma pour_comp {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (he : n = k * m)
    {u : K} (hu : u ^ m = φ (S p)) (he' : t ^ k = u) (x : Brine p) :
    pour hn ht (pull hk x) = pour hm hu x := by
  subst n
  refine cover_ext hm ((pour hn ht).comp (pull hk).toRingHom) (pour hm hu) ?_ ?_ x
  · intro a; change pour hn ht (pull hk _) = _
    rw [← pull_mul, pour_pull, pour_pull]
  · change pour hn ht (pull hk _) = _
    rw [pull_S, map_pow, pour_S, pour_S, he']

lemma pour_equivariant (f : K →+* K) (g : Gp p) (h : ∀ x, f (φ x) = φ (g • x))
    {u : K} (hu : u ^ n = φ (S p)) (he : f t = u) (x : Brine p) :
    f (pour hn ht x) = pour hn hu (g • x) := by
  rw [pour_eq, pour_eq]
  simp_rw [map_sum, map_mul, map_pow, h, he, slice_smul]

lemma pour_rotate {u : K} (hu : u ^ n = φ (S p))
    (z : Cp p) (hz : z ^ n = 1) (he : φ (algebraMap _ _ z) * u = t)
    (x y : Brine p) (h : ∀ i, coeff i y = z ^ i * coeff i x) :
    pour hn ht x = pour hn hu y := by
  have h0 : z ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hz; exact zero_ne_one hz
  have hs (i : Fin n) : slice i y = algebraMap _ _ (z ^ i.val) * slice i x := by
    refine ext (fun j => ?_)
    rw [coeff_scale, coeff_slice, coeff_slice, h, zpow_add₀ h0, zpow_mul, zpow_natCast, hz,
      one_zpow, one_mul, zpow_natCast]
  rw [pour_eq, pour_eq]
  apply Finset.sum_congr rfl; intro i _
  rw [hs, map_mul, map_pow, map_pow, ← he, mul_pow]
  ring

end Brine
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
