module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.GL2
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Finite jet groups

The image of the second GL₂ congruence subgroup in projective matrices
mod p^{m+2}.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

open Auto

@[expose] def glBall (p : Primes) (n : ℕ) : Subgroup (GL2 ℤ_[p]) :=
  (GL2.map (PadicInt.toZModPow n)).ker

instance (p : Primes) (n : ℕ) : (glBall p n).Normal :=
  MonoidHom.normal_ker _

variable (p : Primes) (m : ℕ)

private def K : Subgroup (glBall p 2) :=
  (GL2.scalar.range ⊔ glBall p (m+2)).subgroupOf _

private instance : (GL2.scalar (R := ℤ_[p])).range.Normal := by
  constructor
  rintro _ ⟨u,rfl⟩ g
  rw [← (GL2.scalar_commute _ g).eq, mul_inv_cancel_right]
  exact ⟨_,rfl⟩

private instance : (K p m).Normal := by unfold K; infer_instance

def Jet := (glBall p 2) ⧸ K p m

@[instance_reducible] def Jet.group : Group (Jet p m) := by unfold Jet; infer_instance

instance : Group (Jet p m) := Jet.group p m

def Jet.proj : glBall p 2 →* Jet p m := QuotientGroup.mk' _

lemma Jet.proj_surjective : Function.Surjective (proj p m) :=
  QuotientGroup.mk'_surjective _

lemma Jet.proj_eq_one (g : glBall p 2) :
    proj p m g = 1 ↔ g.val ∈ GL2.scalar.range ⊔ glBall p (m+2) :=
  QuotientGroup.eq_one_iff _

def Jet.rep : Jet p m → glBall p 2 := Function.surjInv (proj_surjective p m)

variable {p m}

@[simp] lemma Jet.proj_rep (g : Jet p m) : proj p m (rep p m g) = g := by
  exact Function.surjInv_eq _ _

instance : Finite (Jet p m) := by
  open Jet in
  refine Finite.of_injective (fun g => GL2.map (PadicInt.toZModPow (m+2)) (rep p m g).val) ?_
  intro a b h
  rw [← Jet.proj_rep a, ← Jet.proj_rep b, ← inv_mul_eq_one, ← map_inv, ← map_mul,
    Jet.proj_eq_one]
  apply Subgroup.mem_sup_right
  show GL2.map _ ((Jet.rep p m a).val⁻¹ * (Jet.rep p m b).val) = 1
  rw [map_mul,map_inv]; exact inv_mul_eq_one.mpr h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
