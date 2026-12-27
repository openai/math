module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOverDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Level

/-!
# Identification of archimedean sectors with absolute places over infinity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector

open P2
open NumberField

lemma exists_homeo_place :
    ∃ e : ArchSector ≃ₜ PlaceOver (.infinite ratInf), ∀ γ z, (e γ).1.abs z = ‖γ.emb z‖ := by
  let v F γ := (IPlace.equivInfinite (K := (F : Level))).symm (place F γ)
  let f (γ : ArchSector) : AbsPlace := {
    base := .infinite ratInf
    abs := (InfinitePlace.mk γ.emb.toRingHom).val
    res := fun F => .infinite (v F γ)
    below := fun _ => congrArg Place.infinite (Subsingleton.elim _ _)
    abs_coe := by
      intro F x
      refine Eq.trans ?_ ((v F γ).norm_eq x).symm
      rw [IPlace.toInfinite, show IPlace.equivInfinite (v F γ) = _ from Equiv.apply_symm_apply ..]
      exact (place_apply _ _).symm }
  let g (γ) : PlaceOver (.infinite ratInf) := ⟨f γ,rfl⟩
  have cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_induced_rng.mpr (continuous_pi fun F => ?_)
    exact ((place F).isLocallyConstant.comp
      (fun w => Place.infinite (IPlace.equivInfinite.symm w))).continuous
  have inj : Function.Injective g := by
    intro γ δ h
    refine ext_of_places (fun F => ?_)
    exact IPlace.equivInfinite.symm.injective (Place.infinite.inj
      (congrArg (fun x => x.1.res F) h))
  have surj : Function.Surjective g := by
    rintro ⟨x,hx⟩
    have hw (F : Level) : ∃ w : IPlace F, x.res F = .infinite w := by
      have h := (x.below F).trans hx
      cases e : x.res F with
      | infinite => exact ⟨_,rfl⟩
      | finite => rw [e] at h; cases h
    choose w hw using hw
    have habs (F) (a : (F : Level)) : x.abs a = (w F).toInfinite a := by
      rw [x.abs_coe, hw]
      exact (w F).norm_eq a
    let s F := {γ | place F γ = (w F).toInfinite}
    have closed F : IsClosed (s F) := isOpen_compl_iff.mp
      ((place F).isLocallyConstant {p | ¬ p = (w F).toInfinite})
    have anti : Antitone s := by
      intro F L h γ hγ
      change place L γ = _ at hγ
      refine InfinitePlace.ext _ _ fun a => ?_
      rw [place_apply, ← habs]
      rw [show (a : Qbar) = (Level.incl h a : Qbar) from rfl, habs, ←hγ, place_apply]
    obtain ⟨γ,hγ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      s anti.directed_ge (fun F => surjective_place F _) (fun F => (closed F).isCompact) closed
    refine ⟨γ, Subtype.ext (AbsPlace.ext fun F => ?_)⟩
    change Place.infinite (v F γ) = x.res F
    have e : place F γ = _ := Set.mem_iInter.mp hγ F
    simp [v, e, hw, IPlace.toInfinite]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨inj,surj⟩) cont,
    fun _ _ => rfl⟩

/-- Archimedean sectors as absolute places over infinity. -/
def toPlace : ArchSector ≃ₜ PlaceOver (.infinite ratInf) :=
  exists_homeo_place.choose

@[simp] lemma toPlace_abs (γ : ArchSector) (z) :
    (toPlace γ).1.abs z = ‖γ.emb z‖ := exists_homeo_place.choose_spec ..

lemma symm_norm_emb (x : PlaceOver (.infinite ratInf)) (z) :
    ‖(toPlace.symm x).emb z‖ = x.1.abs z := by
  rw [← toPlace_abs, Homeomorph.apply_symm_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector
