module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.LineSection

/-!
# Localization and base change of line fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open TensorProduct
namespace BSD.Common
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace LineMod.Trans
variable [Algebra R S] {M : LineMod R} {N : LineMod S} (f : Trans (algebraMap R S) M N)

section WithTower
variable [Module R N] [IsScalarTower R S N]

def restrict : M →ₗ[R] N where
  toFun := f
  map_add' := map_add f
  map_smul' r x := (f.map_smul r x).trans (algebraMap_smul S r _)

theorem isBaseChange : IsBaseChange S f.restrict := by
  change Function.Bijective (f.restrict.liftBaseChange S)
  apply Module.Invertible.bijective_of_surjective
  intro y
  change y ∈ (f.restrict.liftBaseChange S).range
  refine f.ind y ?_ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun s _ => Submodule.smul_mem _ s)
  intro x
  exact ⟨1 ⊗ₜ[R] x, by rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl⟩

end WithTower

theorem exists_baseEquiv :
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ s x, e (s ⊗ₜ[R] x) = s • f x := by
  let := Module.compHom N (algebraMap R S)
  let : IsScalarTower R S N := ⟨fun r s y =>
    (congrArg (· • y) (Algebra.smul_def r s)).trans (mul_smul _ _ _)⟩
  exact ⟨f.isBaseChange.equiv, f.isBaseChange.equiv_tmul⟩

def baseEquiv : S ⊗[R] M ≃ₗ[S] N := f.exists_baseEquiv.choose

@[simp] theorem baseEquiv_tmul (s : S) (x : M) :
    f.baseEquiv (s ⊗ₜ[R] x) = s • f x := f.exists_baseEquiv.choose_spec _ _

end LineMod.Trans

namespace LineBundle
variable {X : Sch R} {f : R →+* S} {L M : LineBundle X}

theorem fiber_ext_local {x : X.pt f} {a b : L.fiber x}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (i : S →+* T),
      L.map i rfl rfl a = L.map i rfl rfl b) :
    a = b := by
  refine Module.eq_of_localization_maximal _
    (fun P _ => TensorProduct.mk S (Localization.AtPrime P) (L.fiber x) 1) a b ?_
  intro P _
  apply (L.map (algebraMap S (Localization.AtPrime P)) rfl rfl).baseEquiv.injective
  simpa using h (algebraMap S (Localization.AtPrime P))

theorem Section.ext_local {s t : L.Section}
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] {f : R →+* S}
      (x : X.pt f), s.app x = t.app x) :
    s = t :=
  Section.ext fun _ => fiber_ext_local fun _ => by rw [s.naturality, t.naturality, h]

theorem Section.ext_coord {s t : L.Section}
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] {f : R →+* S}
      (u : L.Total f), u.coord s = u.coord t) :
    s = t :=
  Section.ext_local fun x =>
    let e : (L.fiber x).Frame := Classical.ofNonempty
    e.coord.injective (h ⟨x,e⟩)

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
