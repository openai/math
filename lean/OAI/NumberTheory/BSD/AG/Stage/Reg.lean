module
public import OAI.NumberTheory.BSD.AG.Stage.Tower
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.Space.TowerAffine
public import OAI.NumberTheory.BSD.AG.End.Isogeny
public import OAI.NumberTheory.BSD.AG.Stage.Split
public import OAI.NumberTheory.BSD.AG.Nary.Product
import OAI.NumberTheory.BSD.AG.Space.TowerLine
import OAI.NumberTheory.BSD.AG.Stage.FLF
import OAI.NumberTheory.BSD.AG.End.FLFMapMore

/-!
# Regular functions on stages and the tower limit

First work on ordinary stages. Then use the limit description of division
stages; descend functions and sections along this tower. Also view stages
as relative products via cell coordinates.
-/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits.EC (Geo)

theorem isPi_getBase (E : Geo) (A : Type) [CommRing A] (t : Bool) (J : Scope) :
    IsPi A (fun i : ↥J => getBase E A t J i.val) where
  «over» _ := getBase_isOver
  lifts {T} _ u hu := by
    refine ⟨assemble (AG.base A T) (fun i hi => (Hom.snd _ _).comp (u ⟨i,hi⟩)),
      ⟨fun _ => rfl, ?_⟩, ?_⟩
    · intro i
      refine Hom.ext _ _ fun x => Prod.ext ?_ (get_assemble _ _ i.property _)
      have he := (isOver_iff ..).mp (hu i)
      exact congrArg (fun f => f x) he.symm
    · rintro v ⟨hv,e⟩
      refine hom_ext_get ((isOver_iff ..).mp hv) fun i hi => ?_
      rw [get_comp_assemble _ _ hi, ← e ⟨i,hi⟩]
      rfl

theorem isPi_coordBase (E : Geo) (A : Type) [CommRing A] (J : Scope) :
    IsPi A (fun i : ↥J => coordBase E A false J i.val) := by
  simp_rw [← getBase_false]
  exact isPi_getBase ..

theorem base_bijective_reg_false [Curve.RigidAPI]
    (E : Geo) (A : Type) [CommRing A] (J : Scope) :
    Function.Bijective (base E A false J).reg := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact base_empty_isIso.bijective_reg
    · have hs := split_isIso (E := E) (A := A) hi
      have hj := ih _ (Finset.erase_ssubset hi)
      exact hs.bijective_reg.comp ((Curve.reg_bijective _ _).comp hj)

theorem qcs_false [Curve.GeometryAPI]
    (E : Geo) (A : Type) [CommRing A] [Smooth E A] (J : Scope) :
    QCS (stage E A false J) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact base_empty_isIso.qcs_iff.mpr inferInstance
    · have := ih _ (Finset.erase_ssubset hi)
      have := Smooth.color E A i.color
      exact (split_isIso hi).qcs_iff.mpr
        (Curve.GeometryAPI.qcs (Curve.good_over _ A _))

section

variable [Curve.IsogenyAPI]
variable (E : Geo) (A : Type) [CommRing A] [Smooth E A] (J : Scope)

theorem step_isAff (d : ℕ+) : (step E A J d).IsAff :=
  Hom.FLF.isAff (flf_step E A J d)

theorem tower_affineLower : (tower E A J).AffineLower :=
  fun _ _ _ => step_isAff E A J _

theorem proj_isAff_of_isogeny (d : ℕ+) : (proj E A J d).IsAff :=
  Tower.AffineLower.proj (tower_affineLower E A J) d

theorem step_surjective (d : ℕ+) (K : Type) [Field K] [IsAlgClosed K] :
    Function.Surjective (step E A J d (R := LR.of K)) :=
  Hom.FLF.surjective (flf_step E A J d) (by positivity) K

theorem proj_surjective_of_isogeny (d : ℕ+) (K : Type) [Field K] [IsAlgClosed K] :
    Function.Surjective (proj E A J d (R := LR.of K)) :=
  (tower E A J).proj_surjective (fun _ _ _ => step_surjective E A J _ K) d

variable [Curve.GeometryAPI]

theorem qcs_of_isogeny (t : Bool) : QCS (stage E A t J) := by
  have h := qcs_false E A J
  cases t
  · exact h
  · exact Hom.IsAff.qcs (proj_isAff_of_isogeny E A J 1)

variable {E A J}

theorem descend_section_of_isogeny {d : ℕ+} {L : Line (stage E A false J)}
    {s : Val (stage E A true J)} (hs : (L.pull (proj E A J d)).Section s) :
    ∃ (e : ℕ+) (t : Val (stage E A false J)),
      (L.pull (step E A J e)).Section t ∧ (proj E A J (d*e)).val t = s := by
  have := qcs_false E A J
  obtain ⟨e,t,h,k⟩ := ((tower E A J).tailBase d).line_descend
    (fun _ => step_isAff E A J _) L hs
  refine ⟨e,t,?_,k⟩
  rw [← tower_lower_mul d e (dvd_mul_right _ _)]
  exact h

private theorem base_reg_surjective [Curve.RigidAPI] {t : Bool} :
    Function.Surjective (base E A t J).reg := by
  have h := (base_bijective_reg_false E A J).surjective
  cases t
  · exact h
  · intro s
    have := qcs_false E A J
    obtain ⟨d,x,rfl⟩ := Tower.AffineLower.reg_descend (tower_affineLower E A J) s
    obtain ⟨a,rfl⟩ := h x
    exact ⟨a,rfl⟩

end

theorem regAPI [Curve.IsogenyAPI] [Curve.GeometryAPI] [Curve.RigidAPI] : RegAPI where
  origin_injective {E A} _ _ {t J} := by
    intro x y h
    obtain ⟨x,rfl⟩ := base_reg_surjective x
    obtain ⟨y,rfl⟩ := base_reg_surjective y
    exact congrArg _ (show x = y from h)

end OAI.NumberTheory.BSD.AG.stage
