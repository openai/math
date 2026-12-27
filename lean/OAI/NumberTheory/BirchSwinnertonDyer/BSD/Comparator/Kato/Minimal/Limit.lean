module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Goals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Statement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal.Report

/-!
# Minimal H² as limit of étale H²

Let S be finite and contain p. Let M be a compact module over a commutative
ℤₚ-algebra, with continuous G_S-action and a tower of finite discrete
quotients Mₙ separating its points. Suppose each local 1-cocycle away from
p is a coboundary on inertia. Then `etLimit` identifies the kernel of
restriction from H²(G_S, M) to ∏_{q ∈ S, q ≠ p} H²(G_q, M) with
`limₙ H²_ét(Spec ℤ[1/p], j_* Mₙ)`, where j is the generic point.

The inertia hypothesis makes the contribution of local cocycles vanish
in the inverse limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal

open _root_.CategoryTheory CategoryTheory Function
open Common P6.Length Cabinet
open BSDSpec.Kato (Shelf Γ)
open Nat (Primes)

variable {S : Finset Primes} {R : Type} [CommRing R] {p : Primes}

theorem etLimit {M : CRep R (GalS ℚ S)}
    (sp : M.Spool) [CompactSpace M] [Algebra ℤ_[p] R]
    (hp : p ∈ S) (u : FullyUnram p M)
    (s : Shelf p) (r : Reading R s) :
    ∃ f : ∀ n, minimal p M →ₗ[R] Et s ((sp.obj n).res (GalS.proj ℚ S)) 2,
      IsTowerLimit (fun n => transfer s 2 ((sp.t n).res (GalS.proj ℚ S))) (fun n => f n) := by
  exact etLimit_impl sp hp u r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Minimal
