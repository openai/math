module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KillsGeom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LocalBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Neron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.PlaceIndex

/-!
# Comparison at finite completions
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory BSDSpec.Abelian
open scoped LocalIntAlgebra LocalNorm

namespace AV
namespace ComponentImpl

variable {K : Type} [Field K] (A : AV K)

private lemma transport {F E : Type}
    [NontriviallyNormedField F] [LocalFld F] [Algebra K F]
    [NontriviallyNormedField E] [LocalFld E] [Algebra K E]
    (e : F ≃ₐ[K] E) (he : ∀ x, ‖e x‖ = ‖x‖) :
    (A.bc (algebraMap K F)).localTamagawa ∣ (A.bc (algebraMap K E)).localTamagawa ∧
      ∀ m, (A.bc (algebraMap K F)).special.Kills m →
        (A.bc (algebraMap K E)).special.Kills m := by
  let : NormedAlgebra F E := {
    e.toRingEquiv.toRingHom.toAlgebra with
    norm_smul_le := by
      intro x y
      change ‖e x * y‖ ≤ _
      rw [norm_mul, he] }
  have sq : (algebraMap F E).comp (algebraMap K F) = algebraMap K E := RingHom.ext e.commutes
  have deg : Module.finrank F E = 1 := by
    exact ((LinearEquiv.ofBijective (Algebra.linearMap F E) e.bijective).symm.finrank_eq).trans
      (Module.finrank_self _)
  have ram : localRam F E = 1 :=
    Nat.eq_one_of_dvd_one ⟨_, ((localRam_mul_localDeg F E).trans deg).symm⟩
  rw [← sq]
  let X := A.bc (algebraMap K F)
  exact ⟨X.localTamagawa_dvd_bc E (.inr ram),
    fun _ h => (h.bc _).iso (X.special_bc E (.inr ram))⟩

lemma equiv {F E : Type}
    [NontriviallyNormedField F] [LocalFld F] [Algebra K F]
    [NontriviallyNormedField E] [LocalFld E] [Algebra K E]
    (e : F ≃ₐ[K] E) (he : ∀ x, ‖e x‖ = ‖x‖) :
    (A.bc (algebraMap K F)).localTamagawa = (A.bc (algebraMap K E)).localTamagawa ∧
      ∀ m, ((A.bc (algebraMap K F)).special.Kills m ↔
        (A.bc (algebraMap K E)).special.Kills m) := by
  obtain ⟨h, f⟩ := transport A e he
  obtain ⟨k, g⟩ := transport A e.symm (fun x => by rw [← he, e.apply_symm_apply])
  exact ⟨Nat.dvd_antisymm h k, fun m => ⟨f m, g m⟩⟩

lemma spec_local_iff {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (X : AV F) (N : Neron (LocalInt F) X.spec) (t : N.special.Model) (m : ℤ) :
    (∀ x : N.special.geom, t.Neutral (m • x)) ↔ X.special.Kills m := by
  let Y := (N.usual X.toGS).scheme.bc (IsLocalRing.residue _)
  let e : Y ≅ X.special := (GS.baseChange _).mapIso (Neron.compare X N)
  let a := algebraMap (LocalRes F) (AlgebraicClosure (LocalRes F))
  rw [GS.kills_iff a]
  refine Iff.trans ?_ ((GS.isoPt e a).surjective.forall).symm
  refine forall_congr' (fun x => ?_)
  refine (Components.neutral_iff X.special (X := Y) t e _).trans ?_
  rw [X.special.isNeutral.range_app, map_zsmul]
  rfl

variable [NumberField K] [Places K]
variable (v : FPlace K)

lemma completion (L : FiniteLocal v.toPrime) :
    (A.bc (algebraMap K L.F)).localTamagawa = A.tamagawa v ∧
    ∀ m, ((A.bc (algebraMap K L.F)).special.Kills m ↔ A.KillsComponentAt v m) :=
  equiv A L.localEquiv L.localEquiv_norm

lemma spec_iff (m : ℤ) :
    A.spec.KillsComponentAt v.toPrime m ↔ A.KillsComponentAt v m := by
  constructor
  · intro h
    let L : FiniteLocal v.toPrime := ⟨v.Completion, v.p, v.dense, v.norm_le_one_iff⟩
    let X := A.locAV v
    exact (spec_local_iff X (Neron.canonical X) (Neron.canonical_special X) m).mp (h L _ _)
  · intro h L N t
    exact (spec_local_iff (A.bc (algebraMap K L.F)) N t m).mpr
      (((completion A v L).2 m).mpr h)

end ComponentImpl
end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
