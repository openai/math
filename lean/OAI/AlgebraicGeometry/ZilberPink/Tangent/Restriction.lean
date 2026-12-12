module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Route
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.RootCover
import OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.AffinePaths.Fibers

/-!
Healed structures detect pushforward of paths via their restrictions.
Uses EtalePathAction (including adapting proofs).
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {L B A : Type} [CommRing L] [CommRing B] [CommRing A]
variable [ConnectedSpace (PrimeSpectrum L)] [ConnectedSpace (PrimeSpectrum B)]
open EtalePathAction

lemma route_ext {x y : L →+* ℂ} {p q : Route x y}
    (h : ∀ (F : Type) [CommRing F] [Algebra L F] [Module.Finite L F] [Algebra.Etale L F],
      sol (A := F) p = sol q) : p = q := by
  apply (OAI.NumberTheory.Transcendence.PeriodRelations.UniformMeasurement.AffinePaths.paths (EtalePathAction.seat x) (EtalePathAction.seat y) (fun _ => q.trSol)
    (fun f s => q.trSol_comp s f)).unique _ (fun _ => rfl)
  intro F
  refine Equiv.ext fun s => (read y).injective ?_
  rw [← sol_read,← sol_read,h]

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {u v : B →+* ℂ} {x y : L →+* ℂ}
variable {F : Type} [CommRing F] [Algebra L F] [Module.Finite L F] [Algebra.Etale L F]

section
variable [Algebra L B]

lemma sol_tensor (p : Route u v) (s : Sol u (B ⊗[L] F)) :
    Sol.tensorEquiv (sol p s) =
      sol (send (algebraMap L B) rfl rfl p) (Sol.tensorEquiv s) :=
  Sol.ext <| RingHom.congr_fun (EtalePathAction.natural (algebraMap L B) (seat _ rfl) (seat _ rfl)
    (algebraMap F (B ⊗[L] F))
    (by rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq])
    p (Sol.tensorEquiv s) s rfl).symm

lemma sol_send_iff (i : u.comp (algebraMap L B) = x) (j : v.comp (algebraMap L B) = y)
    (p q : Route u v) :
    sol (A := F) (send _ i j p) = sol (send _ i j q) ↔
    sol (A := B ⊗[L] F) p = sol q := by
  subst x y
  constructor
  · exact fun h => Equiv.ext fun s => Sol.tensorEquiv.injective (by rw [sol_tensor,sol_tensor,h])
  · intro h
    refine Equiv.ext fun s => ?_
    obtain ⟨s,rfl⟩ := Sol.tensorEquiv.surjective s
    rw [← sol_tensor, ← sol_tensor,h]

end

lemma sol_iso {D G : Type} [CommRing D] [CommRing G] [Algebra B D] [Algebra B G]
    [Module.Finite B D] [Module.Finite B G] [Algebra.Etale B D] [Algebra.Etale B G]
    (e : D ≃ₐ[B] G) (p q : Route u v) (h : sol (A := D) p = sol q) :
    sol (A := G) p = sol q := by
  refine Equiv.ext fun s => Sol.ext fun b => ?_
  obtain ⟨a,rfl⟩ := e.surjective b
  have he : (sol p s).comp e.toAlgHom = (sol q s).comp e.toAlgHom := by
    rw [← sol_comp,← sol_comp,h]
  exact DFunLike.congr_fun he a

lemma Healed.report [Algebra A B] [ConnectedSpace (PrimeSpectrum A)]
    {f : L →+* B} (heal : Healed F A f)
    (i : u.comp f = x) (j : v.comp f = y) (p q : Route u v)
    (h : send (algebraMap A B) rfl rfl p = send (algebraMap A B) rfl rfl q) :
    sol (A := F) (send f i j p) = sol (send f i j q) := by
  let := f.toAlgebra
  obtain ⟨_,_,_⟩ := heal
  apply (sol_send_iff (B := B) i j p q).mpr
  apply sol_iso (Algebra.IsPushout.equiv A B (integralClosure A (B ⊗[L] F)) _)
  exact (sol_send_iff rfl rfl _ _).mp (congrArg sol h)

end OAI.AlgebraicGeometry.ZilberPink.Tangent
