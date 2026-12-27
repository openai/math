module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Directed intersection and AB5*

In an abelian category with exact cofiltered limits, direct image and
join with a fixed subobject preserve (nonempty) downward directed meets.
Wellpoweredness lets us state this for meets of arbitrary cardinality.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject
open Limits BSD.SharedCat

universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

lemma push_iInf_of_monotone [SubobjectComplete C]
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsCodirectedOrder ι]
    [HasLimitsOfShape ι C] [HasExactLimitsOfShape ι C]
    (f : X ⟶ Y) {S : ι → Subobject X} (hS : Monotone S) :
    push f (⨅ i, S i) = ⨅ i, push f (S i) := by
  apply le_antisymm (le_iInf fun i => push_mono _ (iInf_le _ i))
  let T := ⨅ i, push f (S i)
  let R (i) := S i ⊓ T.pull f
  have hR : Monotone R := fun _ _ h => inf_le_inf (hS h) le_rfl
  let F := directedSystem hR
  have e i : (R i).push f = T := by
    rw [push_inf_pull, _root_.inf_eq_right]
    exact iInf_le _ i
  have maps i : MapsTo f (R i) T := (e i).le
  let G := (Functor.const ι).obj (T : C)
  let α : F ⟶ G :=
    { app := fun i => (maps i).restrict
      naturality := by
        intro i j g
        change ofLE _ _ (hR (leOfHom g)) ≫ (maps j).restrict = (maps i).restrict ≫ 𝟙 _
        rw [Category.comp_id, ← cancel_mono T.arrow, Category.assoc, MapsTo.restrict_arrow,
          MapsTo.restrict_arrow, ofLE_arrow_assoc] }
  have hα (i) : Epi (α.app i) := (maps i).epi_restrict_iff.mpr (e i)
  have : Epi α := NatTrans.epi_of_epi_app _
  have : Epi (limMap α) := (inferInstance : Epi (lim.map α))
  let b (i) : limit F ⟶ (R i : C) := limit.π F i
  have hb (i) : Epi (b i ≫ (maps i).restrict) := by
    change Epi (limit.π F i ≫ α.app i)
    have : Epi (limit.π G i) := by
      let a : Cone G := ⟨T, 𝟙 G⟩
      let s : G.obj i ⟶ limit G := limit.lift G a
      exact epi_of_epi_fac (show s ≫ limit.π G i = 𝟙 _ from limit.lift_π _ _)
    rw [← limMap_π]
    infer_instance
  have hw {i j} (h : i ≤ j) : b i ≫ (R i).arrow = b j ≫ (R j).arrow := by
    have hh : b i ≫ ofLE _ _ (hR h) = b j := limit.w F (homOfLE h)
    rw [← hh, Category.assoc, ofLE_arrow]
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h₁ : imageSubobject (b i ≫ (R i).arrow) ≤ ⨅ i, S i := by
    refine le_iInf fun j => ?_
    obtain ⟨k,hi,hj⟩ := exists_le_le i j
    rw [← hw hi, hw hj, image_comp]
    exact (push_mono _ le_top).trans ((push_arrow_top _).le.trans _root_.inf_le_left)
  have h₂ := push_mono f h₁
  rw [← image_comp, Category.assoc, ← (maps i).restrict_arrow, ← Category.assoc, image_comp,
    image_eq_top_iff.mpr (hb i), push_arrow_top] at h₂
  exact h₂

variable [WellPowered.{v} C] [HasLimits C] [AB5Star C] {ι : Sort*} [Nonempty ι]

lemma push_iInf_of_directed (f : X ⟶ Y) {S : ι → Subobject X}
    (hS : Directed (· ≥ ·) S) :
    push f (⨅ i, S i) = ⨅ i, push f (S i) := by
  let e := equivShrink.{v} (Set.range S)
  let F := fun i => (e.symm i).val
  let g (i : ι) := e ⟨S i,i,rfl⟩
  have hg : Function.Surjective g := by
    intro j
    obtain ⟨i,hi⟩ := (e.symm j).property
    exact ⟨i, e.eq_symm_apply.mp (Subtype.ext hi)⟩
  have he i : F (g i) = S i := by simp [F,g]
  have : Nonempty (Shrink.{v} (Set.range S)) := ⟨g (Classical.arbitrary _)⟩
  let := Preorder.lift F
  have : IsCodirectedOrder (Shrink.{v} (Set.range S)) := by
    constructor
    intro i j
    change ∃ k, F k ≤ F i ∧ F k ≤ F j
    obtain ⟨i,rfl⟩ := hg i
    obtain ⟨j,rfl⟩ := hg j
    obtain ⟨k,hk⟩ := hS i j
    exact ⟨g k, by simpa only [he]⟩
  have h := push_iInf_of_monotone f (show Monotone F from fun _ _ h => h)
  rw [← hg.iInf_comp, ← hg.iInf_comp (fun i => push f (F i))] at h
  simpa only [he] using h

lemma sup_iInf_of_directed (T : Subobject X) {S : ι → Subobject X}
    (hS : Directed (· ≥ ·) S) :
    T ⊔ (⨅ i, S i) = ⨅ i, T ⊔ S i := by
  have h U : T ⊔ U = pull T.proj (push T.proj U) := by
    rw [pull_push, ← pull_bot, pull_proj_bot]
  simp only [h, push_iInf_of_directed _ hS, pull_iInf]

lemma iInf_sup_of_directed {S : ι → Subobject X}
    (hS : Directed (· ≥ ·) S) (T : Subobject X) :
    (⨅ i, S i) ⊔ T = ⨅ i, S i ⊔ T := by
  rw [sup_comm, sup_iInf_of_directed T hS]
  exact iInf_congr fun _ => sup_comm _ _

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
