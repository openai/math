module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.ModQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameCyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Singer

/-!
# Bad-level phenomena in the Galois action

Operator notation for Geo → Spectrum transfer.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Auto

variable {p q : Nat.Primes} {t : Packet p}


/-- Arithmetic Frobenius fourth power minus the "fast" scalar q⁴. -/
@[expose] def fast {V : Type*} [AddCommGroup V] [DistribMulAction Gℚ V]
    (q : Nat.Primes) : AddMonoid.End V where
  toFun x := Frob q ^ 4 • x - q.val ^ 4 • x
  map_zero' := by simp
  map_add' _ _ := by rw [smul_add, smul_add, add_sub_add_comm]

theorem fast_apply {V : Type*} [AddCommGroup V] [DistribMulAction Gℚ V]
    (q : Nat.Primes) (x : V) :
    fast q x = Frob q ^ 4 • x - q.val ^ 4 • x := rfl

/-- Local diagonal operator associated to an element of tame inertia. -/
@[expose] def delta (q : Nat.Primes) (τ : Gq q) : G :=
  hereF q (GL2.diag (tameCyclo q τ) 1)

/-- The quadratic relation. -/
@[expose] def diamond {V : Type*} [AddCommGroup V]
    [DistribMulAction G V] [DistribMulAction Gℚ V]
    (g : Gℚ) (d : G) : AddMonoid.End V where
  toFun x := g • (g • x - d⁻¹ • x) - d • (g • x - d⁻¹ • x)
  map_zero' := by simp
  map_add' _ _ := by rw [smul_add, smul_add, add_sub_add_comm, smul_add, smul_add, add_sub_add_comm]

theorem diamond_apply {V : Type*} [AddCommGroup V]
    [DistribMulAction G V] [DistribMulAction Gℚ V]
    (g : Gℚ) (d : G) (x : V) :
    diamond g d x = g • (g • x - d⁻¹ • x) - d • (g • x - d⁻¹ • x) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
