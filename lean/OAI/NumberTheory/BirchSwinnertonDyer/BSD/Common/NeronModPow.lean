module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Reduction modulo prime powers

`ModPow p n A` is the quotient of the additive abelian group `A` by multiples of `p^n`.
It is given the discrete topology, regardless of any topology on `A`. It has a canonical
ℤ_[p]-module structure. Every additive homomorphism to it from a ℤ_[p]-module
is automatically ℤ_[p]-linear.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Common

variable (p : Nat.Primes) (n : ℕ) (A : Type*) [AddCommGroup A]

/-- The discrete quotient by multiples of `p^n`. Use the API `mk`, `mkₗ`, `lift`, `map`;
in particular do not rely on the type implementation or give it a quotient topology. -/
def ModPow :=
  A ⧸ (nsmulAddMonoidHom (α := A) (p.val ^ n)).range
deriving AddCommGroup

namespace ModPow

variable {A}

/-- Quotient map. -/
def mk : A →+ ModPow p n A := QuotientAddGroup.mk' _

theorem mk_surjective : Surjective (mk (A := A) p n) :=
  QuotientAddGroup.mk'_surjective _

theorem mk_eq_zero (x : A) :
    mk p n x = 0 ↔ ∃ y, p.val ^ n • y = x := QuotientAddGroup.eq_zero_iff _

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

/-- Additive lift. -/
def lift (f : A →+ B) (h : ∀ x : A, p.val ^ n • f x = 0) : ModPow p n A →+ B :=
  QuotientAddGroup.lift _ f <| by
    rintro _ ⟨x, rfl⟩
    change f (p.val ^ n • x) = 0
    rw [map_nsmul]
    exact h _

@[simp] theorem lift_mk (f : A →+ B) (h) (x : A) : lift p n f h (mk p n x) = f x := rfl

attribute [irreducible] ModPow

theorem mk_eq_mk (x y : A) :
    mk p n x = mk p n y ↔ ∃ z, p.val ^ n • z = x - y := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]

variable {p n}

theorem nsmul_eq_zero (x : ModPow p n A) : p.val ^ n • x = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective p n x
  rw [← map_nsmul]
  exact (mk_eq_zero ..).mpr ⟨_, rfl⟩

@[elab_as_elim, induction_eliminator]
theorem induction_on {P : ModPow p n A → Prop}
    (x) (h : ∀ a, P (mk p n a)) : P x :=
  (mk_surjective p n).forall.mpr h x

instance : Module (ZMod (p.val ^ n)) (ModPow p n A) :=
  AddCommGroup.zmodModule nsmul_eq_zero

instance : Module ℤ_[p] (ModPow p n A) :=
  Module.compHom _ (PadicInt.toZModPow n)

theorem smul_eq_toZModPow (a : ℤ_[p]) (x : ModPow p n A) :
    a • x = PadicInt.toZModPow n a • x := rfl

/-- Linearity when the image is annihilated by `p^n`. -/
theorem map_smul_of_torsion [Module ℤ_[p] A] [Module ℤ_[p] B]
    (f : A →+ B) (n : ℕ) (h : ∀ x, p.val ^ n • f x = 0)
    (a : ℤ_[p]) (x : A) :
    f (a • x) = a • f x := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  rw [← Nat.cast_pow] at hz
  rw [sub_eq_iff_eq_add.mp hz, add_smul, add_smul, mul_smul,
    mul_comm _ z, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, map_nsmul, h, h, smul_zero]

/-- Linearity for additive maps from a ℤ_[p]-module to a `ModPow`. -/
theorem map_smul_to [Module ℤ_[p] A] (f : A →+ ModPow p n B)
    (a : ℤ_[p]) (x : A) : f (a • x) = a • f x :=
  map_smul_of_torsion f n (fun _ => nsmul_eq_zero _) a x

/-- Linearity for additive maps to a ℤ_[p]-module from a `ModPow`. -/
theorem map_smul_from [Module ℤ_[p] B] (f : ModPow p n A →+ B)
    (a : ℤ_[p]) (x : ModPow p n A) : f (a • x) = a • f x :=
  map_smul_of_torsion f n (fun _ => by rw [← map_nsmul, nsmul_eq_zero, map_zero]) a x

variable (p n)

/-- Linear quotient map. -/
def mkₗ [Module ℤ_[p] A] : A →ₗ[ℤ_[p]] ModPow p n A :=
  { mk p n with map_smul' := map_smul_to _ }

@[simp] theorem mkₗ_apply [Module ℤ_[p] A] (x : A) : mkₗ p n x = mk p n x := rfl

theorem mk_smul [Module ℤ_[p] A] (a : ℤ_[p]) (x : A) :
    mk p n (a • x) = a • mk p n x := map_smul_to _ _ _

/-- Lift to any ℤ_[p]-module. -/
def liftₗ [Module ℤ_[p] B] (f : A →+ B) (h : ∀ x : A, p.val ^ n • f x = 0) :
    ModPow p n A →ₗ[ℤ_[p]] B :=
  { lift p n f h with map_smul' := map_smul_from _ }

@[simp] theorem liftₗ_mk [Module ℤ_[p] B] (f : A →+ B) (h) (x : A) :
    liftₗ p n f h (mk p n x) = f x := lift_mk p n f h x

variable {p n}

@[ext] theorem ext {f g : ModPow p n A →+ B} (h : ∀ x, f (mk p n x) = g (mk p n x)) : f = g :=
  DFunLike.ext _ _ ((mk_surjective p n).forall.mpr h)

@[ext] theorem extₗ [Module ℤ_[p] B] {f g : ModPow p n A →ₗ[ℤ_[p]] B}
    (h : ∀ x, f (mk p n x) = g (mk p n x)) : f = g :=
  DFunLike.ext _ _ ((mk_surjective p n).forall.mpr h)

variable (p n)

/-- Functoriality. -/
def map (f : A →+ B) : ModPow p n A →ₗ[ℤ_[p]] ModPow p n B :=
  liftₗ p n ((mk p n).comp f) (fun _ => nsmul_eq_zero _)

@[simp] theorem map_mk (f : A →+ B) (x : A) :
    map p n f (mk p n x) = mk p n (f x) := by simp [map]

@[simp] theorem map_id :
    map p n (AddMonoidHom.id A) = LinearMap.id := extₗ (by simp)

theorem map_comp (f : B →+ C) (g : A →+ B) :
    map p n (f.comp g) = (map p n f).comp (map p n g) := extₗ (by simp)

@[simp] theorem map_zero_hom :
    map p n (0 : A →+ B) = 0 := extₗ (by simp)

theorem map_add_hom (f g : A →+ B) :
    map p n (f + g) = map p n f + map p n g := extₗ (by simp)

theorem map_surjective (f : A →+ B) (hf : Surjective f) : Surjective (map p n f) := by
  rintro x
  obtain ⟨x,rfl⟩ := mk_surjective p n x
  obtain ⟨x,rfl⟩ := hf x
  exact ⟨_, map_mk ..⟩

variable {p n}

theorem nsmul_eq_zero_of_le (x : ModPow p n A) {m : ℕ} (h : n ≤ m) :
    p.val ^ m • x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, nsmul_eq_zero, smul_zero]

/-- Reduction from a higher precision. -/
def desc {m : ℕ} (h : m ≤ n) : ModPow p n A →ₗ[ℤ_[p]] ModPow p m A :=
  liftₗ p n (mk p m) (fun _ => nsmul_eq_zero_of_le _ h)

@[simp] theorem desc_mk {m : ℕ} (h : m ≤ n) (x : A) :
    desc h (mk p n x) = mk p m x := by simp [desc]

theorem desc_surjective {m : ℕ} (h : m ≤ n) :
    Surjective (desc (p := p) (A := A) h) := by
  intro x
  induction x with | _ x => exact ⟨_, desc_mk h x⟩

@[simp] theorem desc_refl : desc (p := p) (A := A) (le_refl n) = LinearMap.id :=
  extₗ (by simp)

@[simp] theorem desc_desc {k m : ℕ} (h : k ≤ m) (h' : m ≤ n) (x : ModPow p n A) :
    desc h (desc h' x) = desc (h.trans h') x := by induction x; simp

theorem desc_map {m : ℕ} (h : m ≤ n) (f : A →+ B) (x : ModPow p n A) :
    desc h (map p n f x) = map p m f (desc h x) := by induction x; simp

open scoped Pointwise

variable (p n)

theorem mkₗ_surjective [Module ℤ_[p] A] : Surjective (mkₗ (A := A) p n) :=
  mk_surjective p n

theorem mkₗ_ker [Module ℤ_[p] A] :
    LinearMap.ker (mkₗ p n) =
      (p.val : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] A) := by
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, mk_eq_zero]

/-- The usual ℤ_[p]-module quotient, on ℤ_[p]-modules. -/
def equivQuotient [Module ℤ_[p] A] :
    ModPow p n A ≃ₗ[ℤ_[p]]
      A ⧸ ((p.val : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] A)) :=
  ((mkₗ p n).quotKerEquivOfSurjective (mkₗ_surjective p n)).symm.trans
    (Submodule.quotEquivOfEq _ _ (mkₗ_ker p n))

@[simp] theorem equivQuotient_mk [Module ℤ_[p] A] (x : A) :
    equivQuotient p n (mk p n x) = (Submodule.Quotient.mk x) := by
  apply (equivQuotient p n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rfl

instance : TopologicalSpace (ModPow p n A) := ⊥
instance : DiscreteTopology (ModPow p n A) := ⟨rfl⟩

open Filter Topology

instance : ContinuousSMul ℤ_[p] (ModPow p n A) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a,x⟩
    rw [ContinuousAt, nhds_discrete (ModPow p n A), tendsto_pure]
    have hp := p.property.pos
    have : Metric.closedBall a ((p.val : ℝ) ^ (-(n : ℤ))) ×ˢ {x} ∈ 𝓝 (a,x) :=
      prod_mem_nhds (Metric.closedBall_mem_nhds _ (zpow_pos (by exact_mod_cast hp) _ : 0 < (p.val : ℝ) ^ (-(n : ℤ)))) (by simp)
    filter_upwards [this]
    rintro ⟨b,y⟩ ⟨hb, (rfl : y = x)⟩
    change b • y = a • y
    have hz := (PadicInt.norm_le_pow_iff_mem_span_pow (b-a) n).mp
      (by rwa [← dist_eq_norm])
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hz
    rw [← sub_eq_zero, ← sub_smul, hz, mul_comm, mul_smul, ← Nat.cast_pow,
      Nat.cast_smul_eq_nsmul, nsmul_eq_zero, smul_zero]

theorem continuous_mk [Module ℤ_[p] A] [TopologicalSpace A] [IsModuleTopology ℤ_[p] A] :
    Continuous (mk p n : A → ModPow p n A) :=
  IsModuleTopology.continuous_of_linearMap (mkₗ p n)

instance (priority := low) [Module ℤ_[p] A] [Module.Finite ℤ_[p] A] :
    Finite (ModPow p n A) := by
  let f : ℤ_[p] →+* ZMod (p.val ^ n) := PadicInt.toZModPow n
  let F : A →ₛₗ[f] ModPow p n A :=
    { mk p n with map_smul' := fun a x => mk_smul p n a x }
  have : RingHomSurjective f := ⟨ZMod.ringHom_surjective f⟩
  have := Module.Finite.of_surjective F (mk_surjective p n)
  have : NeZero (p.val ^ n) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  exact Module.finite_of_finite (ZMod (p.val ^ n))

instance (priority := low) [Module.Finite ℤ A] : Finite (ModPow p n A) := by
  let f : ℤ →+* ZMod (p.val ^ n) := Int.castRingHom _
  let F : A →ₛₗ[f] ModPow p n A :=
    { mk p n with
      map_smul' := fun z x => by
        simp [f, Int.cast_smul_eq_zsmul] }
  have : RingHomSurjective f := ⟨ZMod.ringHom_surjective f⟩
  have := Module.Finite.of_surjective F (mk_surjective p n)
  have : NeZero (p.val ^ n) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  exact Module.finite_of_finite (ZMod (p.val ^ n))

end ModPow
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
