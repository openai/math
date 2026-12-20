module
public import OAI.NumberTheory.BSD.C02.Model.Prism

/-!
# Shifting by a power of u, modulo a power of p

Elementary definitions for use in the lattice-model interface
and in the row calculations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Pointwise

namespace OAI.NumberTheory.BSD.C02.RingPrism

variable {p : Nat.Primes} (P : RingPrism p)
  {M : Type} [AddCommGroup M] [Module P.R M]

def pSub (k : ℕ) : Submodule P.R M :=
  (p.val : P.R) ^ k • ⊤

def liftSub (k d : ℕ) (U : Submodule P.R M) : Submodule P.R M :=
  P.u ^ d • U ⊔ P.pSub k

variable {U V : Submodule P.R M} {k d d' : ℕ}

theorem pSub_le_liftSub : P.pSub k ≤ P.liftSub k d U := le_sup_right

theorem pointwise_le (a : P.R) : a • U ≤ U := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hx
  exact U.smul_mem _ hy

theorem pow_pointwise_anti (a : P.R) (h : d ≤ d') : a ^ d' • U ≤ a ^ d • U := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul]
  exact P.pointwise_le _

theorem pSub_anti (h : d ≤ d') : P.pSub (M := M) d' ≤ P.pSub d := P.pow_pointwise_anti _ h

theorem liftSub_zero (h : P.pSub k ≤ U) : P.liftSub k 0 U = U := by simp [liftSub, h]

theorem liftSub_add (k d d' : ℕ) (U : Submodule P.R M) :
    P.liftSub k (d + d') U = P.liftSub k d (P.liftSub k d' U) := by
  rw [liftSub, pow_add, mul_smul, liftSub, liftSub, Submodule.smul_sup', sup_assoc,
    sup_eq_right.mpr (P.pointwise_le (U := P.pSub (M := M) k) (P.u ^ d))]

theorem liftSub_anti (h : d ≤ d') : P.liftSub k d' U ≤ P.liftSub k d U :=
  sup_le_sup (P.pow_pointwise_anti _ h) le_rfl

theorem liftSub_le (h : P.pSub k ≤ U) : P.liftSub k d U ≤ U :=
  sup_le (P.pointwise_le _) h

theorem liftSub_mono (h : U ≤ V) : P.liftSub k d U ≤ P.liftSub k d V :=
  sup_le_sup (Submodule.map_mono h) le_rfl

variable {N : Type} [AddCommGroup N] [Module P.R N]

theorem map_pSub_le (f : M →ₗ[P.R] N) :
    (P.pSub k).map f ≤ P.pSub k := by
  rw [pSub, pSub, Submodule.map_pointwise_smul]
  exact Submodule.map_mono le_top

theorem map_liftSub_le (f : M →ₗ[P.R] N) :
    (P.liftSub k d U).map f ≤ P.liftSub k d (U.map f) := by
  rw [liftSub, liftSub, Submodule.map_sup, Submodule.map_pointwise_smul]
  exact sup_le_sup le_rfl (P.map_pSub_le _)

end OAI.NumberTheory.BSD.C02.RingPrism
