module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Passing finite data to finite ramification-support
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Function Filter Topology

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma eventually_outside {P : FPlace K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ (S : Finset Nat.Primes) in atTop, ∀ v : FPlace K, v.p ∉ S → P v := by
  have hf : Set.Finite {v | ¬ P v} := mem_cofinite.1 h
  filter_upwards [eventually_ge_atTop (hf.image FPlace.p).toFinset] with S hS
  intro v hv
  by_contra hp
  exact hv (hS ((Set.Finite.mem_toFinset _).mpr ⟨v,hp,rfl⟩))

namespace GalS

lemma eventually_ker_le (N : OpenNormalSubgroup (GalAbs K)) :
    ∀ᶠ S in atTop, (proj K S).ker ≤ N.toSubgroup := by
  have ho : IsOpen (N.toSubgroup : Set (GalAbs K)) := N.isOpen'
  filter_upwards [eventually_outside (FPlace.eventually_inertia_le ho)] with S h
  rw [GalRam.proj_ker]
  exact GalRam.subgroup_le N.toOpenSubgroup.isClosed h

variable {H : Type*} [Monoid H] [TopologicalSpace H] [DiscreteTopology H]

lemma eventually_factor_hom (f : GalAbs K →ₜ* H) :
    ∀ᶠ S in atTop, ∃ g : GalS K S →ₜ* H, g.comp (proj K S) = f := by
  have ho : IsOpen (f.ker : Set (GalAbs K)) :=
    (isOpen_discrete {1}).preimage f.continuous
  filter_upwards [eventually_outside (FPlace.eventually_inertia_le ho)] with S h
  exact ⟨GalRam.lift f h, rfl⟩

lemma eventually_factor_tuple {ι X : Type*} [Finite ι] [TopologicalSpace X]
    [DiscreteTopology X] (f : C(ι → GalAbs K, X)) :
    ∀ᶠ S in atTop, ∃ g : C(ι → GalS K S, X), ∀ x, f x = g (proj K S ∘ x) := by
  obtain ⟨N,g,hg⟩ := (OpenNormalSubgroup.eventually_factor_tuple f.continuous).exists
  filter_upwards [eventually_factor_hom N.quotient] with S hS
  obtain ⟨q,hq⟩ := hS
  refine ⟨⟨fun y => g (q ∘ y), by fun_prop⟩, fun x => ?_⟩
  rw [hg, ← hq]
  rfl

end GalS

namespace CRep
variable {R : Type} [CommRing R]

lemma eventually_unramOutside (M : CRep R (GalAbs K)) [Finite M] [DiscreteTopology M] :
    ∀ᶠ (S : Finset Nat.Primes) in atTop, M.UnramOutside S :=
  eventually_outside (FPlace.eventually_inertia_le M.isOpen_ker)

lemma exists_unramOutside (M : CRep R (GalAbs K)) [Finite M] [DiscreteTopology M] :
    ∃ S : Finset Nat.Primes, M.UnramOutside S :=
  M.eventually_unramOutside.exists

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
