module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldOperations

/-!
# Number field laws

The laws are expressed in terms of the primitive operations. The
proofs of transfer are in `NumberFieldTransfer`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

class CostLaws : Prop where
  ext {a b : M.Cost K} : (∀ v, a v = b v) → a = b
  zero_apply (v : M.Place K) : (0 : M.Cost K) v = 0
  add_apply (a b : M.Cost K) (v) : (a + b) v = a v + b v
  neg_apply (a : M.Cost K) (v) : (-a) v = -a v
  sub_apply (a b : M.Cost K) (v) : (a - b) v = a v - b v
  smul_apply (r : M.R) (a : M.Cost K) (v) : (r • a) v = r * a v
  le_iff {a b : M.Cost K} : a ≤ b ↔ ∀ v, a v ≤ b v
  lt_iff {a b : M.Cost K} : a < b ↔ a ≤ b ∧ ¬ b ≤ a
  sup_apply (a b : M.Cost K) (v) : (a ⊔ b) v = a v ⊔ b v
  inf_apply (a b : M.Cost K) (v) : (a ⊓ b) v = a v ⊓ b v

namespace Cost
export CostLaws (ext zero_apply add_apply neg_apply sub_apply smul_apply sup_apply inf_apply
  le_iff lt_iff)
attribute [simp] zero_apply add_apply neg_apply sub_apply smul_apply sup_apply inf_apply
attribute [ext] Cost.ext
end Cost

class MeanLaws : Prop where
  mean_add (a b : M.Cost K) : M.mean (a + b) = M.mean a + M.mean b
  mean_smul (r : M.R) (a : M.Cost K) : M.mean (r • a) = r * M.mean a
  mean_mono {a b : M.Cost K} : a ≤ b → M.mean a ≤ M.mean b
  mean_logAbs (x : M.ty K) : M.mean (M.logAbs x) = 0
  mean_arch (r : M.R) : M.mean (M.arch K r) = r
  arch_spec (r : M.R) (v : M.Place K) :
    (v.IsInf → M.arch K r v = r) ∧ (¬ v.IsInf → M.arch K r v = 0)
  mask_spec (p : M.ty (K.place ⟶ₛ .prop))
      (a : M.Cost K) (v : M.Place K) :
    (p v → M.mask p a v = a v) ∧ (¬ p v → M.mask p a v = 0)
  onSupport_spec (a : M.Cost K) (f) (v) :
    (a v = 0 → M.onSupport a f v = 0) ∧ (a v ≠ 0 → M.onSupport a f v = f v)
  internal_cost_lt (a b : M.Cost K) : M.Internal fun v => a v < b v

export MeanLaws (mean_add mean_smul mean_mono mean_logAbs mean_arch internal_cost_lt)
attribute [simp] mean_add mean_smul mean_logAbs mean_arch

class ValueLaws : Prop where
  value_nonneg (v : M.Place K) (x) : 0 ≤ v.value x
  value_eq_zero (v : M.Place K) (x) : v.value x = 0 ↔ x = 0
  value_mul (v : M.Place K) (x y) : v.value (x * y) = v.value x * v.value y
  value_add (v : M.Place K) (x y) : v.value (x + y) ≤ v.value x + v.value y
  value_add_max (v : M.Place K) : ¬ v.IsInf → ∀ x y, v.value (x + y) ≤ max (v.value x) (v.value y)
  logAbs_apply' (x : M.ty K) (v : M.Place K) : M.logAbs x v = M.log (v.value x)

class PrimeLaws : Prop where
  prime_eq_zero_iff (v : M.Place K) : v.prime = 0 ↔ v.IsInf
  two_le_prime (v : M.Place K) : ¬ v.IsInf → 2 ≤ v.prime
  logAbs_prime (v : M.Place K) : M.logAbs (M.ofNat v.prime) v = -v.logP
  value_ofNat (v : M.Place K) : v.IsInf → ∀ n, v.value (M.ofNat n) = M.ofNat n
  logAbs_ofNat_zero (v : M.Place K) (n) : n < v.prime → M.logAbs (M.ofNat n) v = 0
  logAbs_ofNat_le (v : M.Place K) (n) :
    max (M.logAbs (M.ofNat n) v) (-M.logAbs (M.ofNat n) v) ≤ M.height (M.ofNat n : M.ty K)

namespace Place
export PrimeLaws (prime_eq_zero_iff two_le_prime logAbs_prime logAbs_ofNat_zero)
end Place

class ChargeLaws : Prop where
  ram_nonneg : 0 ≤ M.ram K
  mean_ram_le : M.mean (M.ram K) ≤ M.disc K
  ram_add_step (v : M.Place K) : M.ram K v + v.step = v.logP
  step_nonneg (v : M.Place K) : 0 ≤ v.step
  logP_le (v : M.Place K) : v.logP ≤ M.ofNat (M.degree K) * v.step
  step_le (v : M.Place K) (x) :
    M.logAbs x v ≠ 0 → v.step ≤ max (M.logAbs x v) (-M.logAbs x v)
  hit_spec (x : M.ty K) (v : M.Place K) :
    (M.logAbs x v = 0 → M.hit x v = 0) ∧ (M.logAbs x v ≠ 0 → M.hit x v = v.step)

export ChargeLaws (ram_nonneg mean_ram_le ram_add_step)
namespace Place
export ChargeLaws (step_nonneg logP_le)
end Place

class HeightLaws : Prop where
  degree_rat' : M.degree .rat = 1
  abs_logAbs_le' (v : M.Place K) (x) :
    max (M.logAbs x v) (-M.logAbs x v) ≤ M.ofNat (M.degree K) * M.height x
  degree_pos : 0 < M.degree K
  ratHom_apply (q : M.Q) : M.ratHom K q = M.ofRat q
  mean_abs_logAbs' (x : M.ty K) :
    M.mean (M.logAbs x ⊔ -M.logAbs x) = 2 * M.height x
  height_nonneg (x : M.ty K) : 0 ≤ M.height x
  height_zero : M.height (0 : M.ty K) = 0
  height_one : M.height (1 : M.ty K) = 0
  height_neg (x : M.ty K) : M.height (-x) = M.height x
  height_inv (x : M.ty K) : M.height x⁻¹ = M.height x
  height_mul_le (x y : M.ty K) : M.height (x * y) ≤ M.height x + M.height y
  height_add_le (x y : M.ty K) : M.height (x + y) ≤ M.log 2 + (M.height x + M.height y)

export HeightLaws (degree_pos ratHom_apply height_nonneg height_zero height_one height_neg
  height_inv height_mul_le height_add_le)
attribute [simp] height_zero height_one height_neg height_inv

variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

/-- Laws for change of field. To use along with `NumberFieldTheory K`, `NumberFieldTheory L`. -/
class NFHom : Prop where
  map_zero (f : M.Hom K L) : f 0 = 0
  map_one (f : M.Hom K L) : f 1 = 1
  map_add (f : M.Hom K L) (x y) : f (x + y) = f x + f y
  map_mul (f : M.Hom K L) (x y) : f (x * y) = f x * f y
  value_comap (f : M.Hom K L) (v : M.Place L) (x) : (f.comap v).value x = v.value (f x)
  prime_comap (f : M.Hom K L) (v : M.Place L) : (f.comap v).prime = v.prime
  pull_apply (f : M.Hom K L) (d) (v) : f.pull d v = d (f.comap v)
  mean_pull (f : M.Hom K L) (d) : M.mean (f.pull d) = M.mean d
  height_map (f : M.Hom K L) (x) : M.height (f x) = M.height x

namespace Hom
export NFHom (map_zero map_one map_add map_mul prime_comap pull_apply mean_pull height_map)
attribute [simp] prime_comap pull_apply mean_pull height_map
end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
