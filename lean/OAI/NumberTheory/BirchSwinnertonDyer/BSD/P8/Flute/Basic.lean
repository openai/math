module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EndAlgebra

/-!
# The first step in attaching an abelian variety

Produce an abelian variety with action, together with a point over the
modular function field and relations on this point.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct

structure Sounds {N : ℕ} (a : ℕ → ℂ) (η : DirichletCharacter ℂ N) : Prop where
  finite : FiniteDimensional ℚ (E a)
  mem : etaMem a η
  conjugate (σ : ℂ ≃+* ℂ) : Eigen (σ ∘ a) (η.ringHomComp σ.toRingHom)
  model : ∃ (B : AV ℚ) (x : B.pt (via (F.levelField N))) (T D : Nat.Primes → End B.toGS)
    (ρ : E a →ₐ[ℚ] ℚ ⊗[ℤ] End B.toGS),
    Bells B x T D ∧ B.dim = finrank ℚ (E a) ∧
    (∀ p : Nat.Primes, ρ (toE a p) = 1 ⊗ₜ[ℤ] T p) ∧
     ∀ p : Nat.Primes, ρ (toEta mem p.val) = 1 ⊗ₜ[ℤ] D p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute
