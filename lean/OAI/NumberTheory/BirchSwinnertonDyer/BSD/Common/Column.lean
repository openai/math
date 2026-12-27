module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Range
public import Mathlib.RepresentationTheory.Irreducible


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation

variable {k G T ι : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup T] [Module k T]
variable (τ : Representation k G T)

/-- Exhibit `τ` as summand of the free `k[G]` module on `ι`: `gen` determines the quotient
map, and `read i` reads the identity coefficient on the ith factor of the section. -/
structure Column (ι : Type*) [Fintype ι] where
  gen : ι → T
  read : ι → (T →ₗ[k] k)
  recover (t : T) : ∑ i, ∑ g : G, read i (τ g⁻¹ t) • τ g (gen i) = t

namespace Column

variable [Fintype ι]

/-- Basis gives standard generators. -/
def full [CharZero k] (b : Module.Basis ι k T) : Column τ ι where
  gen := b
  read i := (Fintype.card G : k)⁻¹ • b.coord i
  recover t := by
    rw [Finset.sum_comm]
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul,
      mul_smul, ← Finset.smul_sum]
    simp_rw [← (τ _).map_smul, ← map_sum, Module.Basis.sum_repr]
    simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

variable {τ} (c : Column τ ι)
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def sum (x : ι → G → V) : T →ₗ[k] V where
  toFun t := ∑ i, ∑ g, c.read i (τ g⁻¹ t) • x i g
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, ← Finset.smul_sum]

theorem sum_apply (x : ι → G → V) (t : T) :
    c.sum x t = ∑ i, ∑ g, c.read i (τ g⁻¹ t) • x i g := rfl

theorem map_sum (f : V →ₗ[k] W) (x : ι → G → V) (t : T) :
    f (c.sum x t) = c.sum (fun i g => f (x i g)) t := by
  simp only [sum_apply, _root_.map_sum, map_smul]

theorem sum_act (x : ι → G → V) (t : T) (g : G) :
    c.sum x (τ g t) = c.sum (fun i h => x i (g * h)) t := by
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  simp [← Module.End.mul_apply, ← map_mul]

theorem sample (f : T →ₗ[k] V) (t : T) :
    c.sum (fun i g => f (τ g (c.gen i))) t = f t := by
  rw [← c.map_sum, sum_apply, c.recover]

private def contribution (i : ι) : τ →ᵣ τ :=
  ⟨{ toFun := fun t => ∑ g, c.read i (τ g⁻¹ t) • τ g (c.gen i)
     map_add' := by simp [add_smul, Finset.sum_add_distrib]
     map_smul' := by simp [mul_smul, ← Finset.smul_sum] },
   fun g => LinearMap.ext fun t => by
     simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
     rw [← Equiv.sum_comp (Equiv.mulLeft g)]
     simp [← Module.End.mul_apply, ← map_mul]⟩

include c in
theorem single [τ.IsIrreducible] : Nonempty (Column τ Unit) := by
  -- One summand already does it; renormalize its generator.
  have : ∃ i, c.contribution i ≠ 0 := by
    by_contra! hn
    have : Nontrivial T := IsSimpleModule.nontrivial (MonoidAlgebra k G) τ.asModule
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    apply ht
    rw [← c.recover t]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    change c.contribution i t = 0
    rw [hn]; rfl
  obtain ⟨i, hi⟩ := this
  let e := (c.contribution i).ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero _).resolve_right hi)
  refine ⟨⟨fun _ => e.symm (c.gen i), fun _ => c.read i, fun t => ?_⟩⟩
  rw [Fintype.sum_unique]
  apply e.toLinearEquiv.injective
  change e _ = _
  simp only [_root_.map_sum, map_smul, e.comm, e.apply_symm_apply]
  rfl

end Column

/-- Exhibit an isomorphism on a projected part by a splitting. -/
def splitRange {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {p : Module.End k V} (r : V → W) (d : W →ₗ[k] V)
    (rd : ∀ w, r (d w) = w) (dr : ∀ v, d (r v) = p v) :
    LinearMap.range p ≃ₗ[k] W :=
  LinearEquiv.symm {
    toFun := fun w => ⟨d w, d w, by rw [← dr, rd]⟩
    invFun := fun v => r v
    left_inv := rd
    right_inv := by
      rintro ⟨_, v, rfl⟩
      apply Subtype.ext
      change d (r (p v)) = p v
      rw [← dr, rd]
    map_add' := fun _ _ => Subtype.ext (d.map_add _ _)
    map_smul' := fun _ _ => Subtype.ext (d.map_smul _ _)
  }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
