module

public import OAI.NumberTheory.Langlands.FRep
public import OAI.NumberTheory.Langlands.RingModel

/-!
# Filtration of BdR

The filtration `BdR.fil` is exhaustive and separated. Each graded piece
has a coefficient map into `Cp`, twisted by the filtration degree. We
arbitrarily extend these maps linearly to all of `BdR`.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BdR

open ArithmeticGeometry.Langlands

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {m n : ℤ} {x y : BdR p}

variable (p) in
/-- Parametrization of the filtration by integral elements. -/
@[expose] def scale (n : ℤ) : BdRPlus p →ₗ[ℚ_[p]] BdR p :=
  (LinearMap.mul ℚ_[p] (BdR p) (t p ^ n)).comp
    (IsScalarTower.toAlgHom ℚ_[p] (BdRPlus p) (BdR p)).toLinearMap

theorem scale_apply (n : ℤ) (a : BdRPlus p) :
    scale p n a = t p ^ n * algebraMap _ _ a := rfl

theorem mem_fil : x ∈ fil p n ↔ ∃ a, scale p n a = x := Iff.rfl

theorem scale_mem (n : ℤ) (a : BdRPlus p) : scale p n a ∈ fil p n := ⟨a, rfl⟩

@[simp] theorem scale_zero (a : BdRPlus p) : scale p 0 a = algebraMap _ _ a := by
  rw [scale_apply, zpow_zero, one_mul]

@[simp] theorem scale_one (n : ℤ) : scale p n 1 = t p ^ n := by
  rw [scale_apply, map_one, mul_one]

theorem mem_fil_zero : x ∈ fil p 0 ↔ x ∈ (algebraMap (BdRPlus p) (BdR p)).range := by
  rw [mem_fil]
  simp_rw [scale_zero]
  rfl

theorem plus_mem_fil (a : BdRPlus p) : algebraMap _ (BdR p) a ∈ fil p 0 :=
  mem_fil_zero.mpr ⟨_, rfl⟩

theorem bar_mem_fil (a : QpBar p) : algebraMap _ (BdR p) a ∈ fil p 0 := by
  rw [IsScalarTower.algebraMap_apply _ (BdRPlus p)]
  exact plus_mem_fil _

theorem one_mem_fil : (1 : BdR p) ∈ fil p 0 := by simpa using plus_mem_fil (1 : BdRPlus p)

theorem t_zpow_mem_fil (n : ℤ) : t p ^ n ∈ fil p n := ⟨1, scale_one _⟩

variable [PeriodRingModel]

theorem scale_injective : Function.Injective (scale p n) :=
  fun _ _ h => BdRPlus.injective p (mul_left_cancel₀ (zpow_ne_zero n (t_ne_zero p)) h)

theorem scale_mul (m n : ℤ) (a b : BdRPlus p) :
    scale p m a * scale p n b = scale p (m + n) (a * b) := by
  rw [scale_apply, scale_apply, scale_apply, zpow_add₀ (t_ne_zero p), map_mul, mul_mul_mul_comm]

theorem mul_mem_fil (hx : x ∈ fil p m) (hy : y ∈ fil p n) :
    x * y ∈ fil p (m + n) := by
  obtain ⟨a, rfl⟩ := mem_fil.mp hx
  obtain ⟨b, rfl⟩ := mem_fil.mp hy
  rw [scale_mul]; exact scale_mem _ _

theorem t_zpow_mul_mem_fil (m : ℤ) :
    t p ^ m * x ∈ fil p (m + n) ↔ x ∈ fil p n := by
  refine ⟨fun h => ?_, mul_mem_fil (t_zpow_mem_fil _)⟩
  have := mul_mem_fil (t_zpow_mem_fil (-m)) h
  rwa [zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero m (t_ne_zero p)), ← add_assoc,
    neg_add_cancel, zero_add] at this

theorem scale_add_nat (m : ℤ) (j : ℕ) (a : BdRPlus p) :
    scale p (m + j) a = scale p m (BdRPlus.t p ^ j * a) := by
  rw [scale_apply, scale_apply, map_mul, map_pow, zpow_add₀ (t_ne_zero p), zpow_natCast, mul_assoc]
  rfl

theorem scale_add_one (m : ℤ) (a : BdRPlus p) :
    scale p (m + 1) a = scale p m (BdRPlus.t p * a) := by
  simpa only [Nat.cast_one, pow_one] using scale_add_nat m 1 a

variable (p) in
theorem fil_anti : Antitone (fil p) := by
  intro m n h x hx
  obtain ⟨a, rfl⟩ := mem_fil.mp hx
  obtain ⟨j, rfl⟩ := Int.le.dest h
  rw [scale_add_nat]
  exact scale_mem _ _

theorem smul_t_zpow (g : Gp p) (n : ℤ) :
    g • (t p ^ n) = cycloQ _ p g ^ n • t p ^ n := by
  rw [show g • (t p ^ n) = (g • t p) ^ n from
    map_zpow₀ (MulSemiringAction.toRingHom _ _ g) _ _, smul_t,
    Algebra.smul_def, mul_zpow, Algebra.smul_def, map_zpow₀]

theorem smul_scale (g : Gp p) (n : ℤ) (a : BdRPlus p) :
    g • scale p n a = cycloQ _ p g ^ n • scale p n (g • a) := by
  rw [scale_apply, smul_mul', smul_t_zpow, smul_plus, smul_mul_assoc, scale_apply]

theorem smul_mem_fil (g : Gp p) (hx : x ∈ fil p n) : g • x ∈ fil p n := by
  obtain ⟨a, rfl⟩ := mem_fil.mp hx
  rw [smul_scale, ← map_smul]
  exact scale_mem _ _

private theorem exists_coeff :
    ∃ f : BdR p →ₗ[ℚ_[p]] Cp p, ∀ a, f (scale p n a) = BdRPlus.theta p a := by
  obtain ⟨l, hl⟩ := (scale p n).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr scale_injective)
  refine ⟨(BdRPlus.theta p).toLinearMap.comp l, fun a => ?_⟩
  have : l (scale p n a) = a := DFunLike.congr_fun hl a
  exact congrArg (BdRPlus.theta p) this

variable (p) in
/-- Graded coefficient at index `n`. Its values outside `fil p n` are arbitrary. -/
def coeff (n : ℤ) : BdR p →ₗ[ℚ_[p]] Cp p :=
  (exists_coeff (n := n)).choose

@[simp] theorem coeff_scale (n : ℤ) (a : BdRPlus p) :
    coeff p n (scale p n a) = BdRPlus.theta p a :=
  (exists_coeff (n := n)).choose_spec a

theorem coeff_plus (a : BdRPlus p) :
    coeff p 0 (algebraMap _ _ a) = BdRPlus.theta p a := by
  rw [← scale_zero, coeff_scale]

theorem coeff_bar (a : QpBar p) :
    coeff p 0 (algebraMap _ _ a) = algebraMap _ _ a := by
  rw [IsScalarTower.algebraMap_apply _ (BdRPlus p), coeff_plus, BdRPlus.theta_bar]

@[simp] theorem coeff_t_zpow (n : ℤ) : coeff p n (t p ^ n) = 1 := by
  rw [← scale_one, coeff_scale, map_one]

theorem exists_coeff_eq (n : ℤ) (c : Cp p) :
    ∃ x ∈ fil p n, coeff p n x = c := by
  obtain ⟨a, rfl⟩ := (BdRPlus.dvr p).surjective c
  exact ⟨_, scale_mem n a, coeff_scale _ _⟩

theorem coeff_eq_zero (hx : x ∈ fil p n) :
    coeff p n x = 0 ↔ x ∈ fil p (n + 1) := by
  obtain ⟨a, rfl⟩ := mem_fil.mp hx
  rw [coeff_scale, (BdRPlus.dvr p).eq_zero_iff, mem_fil]
  simp_rw [scale_add_one, scale_injective.eq_iff]
  exact exists_congr fun b => eq_comm

theorem coeff_mul (hx : x ∈ fil p m) (hy : y ∈ fil p n) :
    coeff p (m + n) (x * y) = coeff p m x * coeff p n y := by
  obtain ⟨a, rfl⟩ := mem_fil.mp hx
  obtain ⟨b, rfl⟩ := mem_fil.mp hy
  rw [scale_mul, coeff_scale, coeff_scale, coeff_scale, map_mul]

theorem coeff_t_zpow_mul (m : ℤ) (hx : x ∈ fil p n) :
    coeff p (m + n) (t p ^ m * x) = coeff p n x := by
  rw [coeff_mul (t_zpow_mem_fil _) hx, coeff_t_zpow, one_mul]

theorem coeff_smul (g : Gp p) (hx : x ∈ fil p n) :
    coeff p n (g • x) = cycloQ _ p g ^ n • (g • coeff p n x) := by
  obtain ⟨a, rfl⟩ := mem_fil.mp hx
  rw [smul_scale, map_smul, coeff_scale, coeff_scale, BdRPlus.theta_smul]

theorem exists_lead (hx : x ≠ 0) :
    ∃ n, x ∈ fil p n ∧ coeff p n x ≠ 0 := by
  obtain ⟨n, u, hu⟩ := (BdRPlus.dvr p).factorK hx
  change x = scale p n u at hu
  exact hu.symm ▸ ⟨n, scale_mem _ _, by
    rw [coeff_scale]; exact (u.isUnit.map (BdRPlus.theta p)).ne_zero⟩

theorem exists_mem_fil (x : BdR p) : ∃ n, x ∈ fil p n := by
  by_cases hx : x = 0
  · exact ⟨0, hx.symm ▸ Submodule.zero_mem _⟩
  · obtain ⟨n, h, -⟩ := exists_lead hx
    exact ⟨n, h⟩

theorem eq_zero_of_forall_mem_fil (h : ∀ n, x ∈ fil p n) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn, hne⟩ := exists_lead hx
  exact hne ((coeff_eq_zero hn).mpr (h _))

end OAI.NumberTheory.Langlands.BdR
