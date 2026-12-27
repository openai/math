module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Leakage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Finset
open scoped Classical
namespace BSD.P2.H
open SharedCat

variable {A : Arith}

lemma lower_bundle (d : Depth A) (X : A.C) (h : Bundle (X ⊗ d.obj)) :
    Bundle X := by
  refine bundle_iff_hom.mpr fun Y hy f => (tensorRight d.obj).map_injective ?_
  rw [Functor.map_zero]
  exact h.eq_zero_of_torsion (X := Y ⊗ d.obj) inferInstance _


/-- Shift a superobject of the down-lattice up to a superobject
of the current bundle. -/
lemma enlarge {X : A.C} [Bundle X] (d : Depth A) (S : Subobject X) (hs : d.down X ≤ S) :
    ∃ Y : A.C, ∃ f : X ⟶ Y, Bundle Y ∧ IsIso (A.η.map f) ∧
      S.push f = d.down Y ∧
      deg Y - mass X * d.cost = subdeg S ∧
      ∀ v : Depth A, v.Coprm d → IsIso (v.redMap f) := by
  let F := tensorRight d.obj
  let Y := F.objPreimage (S : A.C)
  let e : Y ⊗ d.obj ≅ (S : A.C) := F.objObjPreimageIso _
  have : Bundle Y := lower_bundle d _ (.of_mono e.hom inferInstance)
  let k := d.lift X ≫ Subobject.ofLE _ _ hs
  let f : X ⟶ Y := F.preimage (k ≫ e.inv)
  have hk : k ≫ S.arrow = d.tr X := by simp [k,d.lift_arrow]
  have massEq : mass Y = mass X := by
    rw [← d.mass_tensor_obj Y, mass_iso e]
    refine le_antisymm (mass_le_of_mono S.arrow) ?_
    rw [← d.mass_down X]
    exact mass_le_of_mono (Subobject.ofLE _ _ hs)
  have : IsIso (A.η.map k) := isIso_of_mono_of_len_le _ (by
    change mass _ ≤ mass _
    rw [← mass_iso e,d.mass_tensor_obj,d.mass_tensor_obj,massEq])
  have eq : S.arrow ≫ f = e.inv ≫ d.tr Y := by
    apply generic_map_injective
    rw [← cancel_epi (A.η.map k)]
    have step : f ▷ d.obj = k ≫ e.inv := F.map_preimage _
    rw [← A.η.map_comp, ← A.η.map_comp, ← Category.assoc,hk,d.naturality,step,Category.assoc]
  have push : S.push f = d.down Y := by
    change imageSubobject (S.arrow ≫ f) = _
    rw [eq,Subobject.image_comp_epi]; rfl
  refine ⟨Y,f,inferInstance,?_,push,?_,?_⟩
  · have : IsIso (A.η.map S.arrow ≫ A.η.map f) := by
      rw [← A.η.map_comp, eq,A.η.map_comp]
      infer_instance
    have : Epi (A.η.map f) := epi_of_epi (A.η.map S.arrow) _
    exact isIso_of_epi_of_len_le _ massEq.ge
  · rw [← massEq, ← d.deg_tensor_obj, deg_iso e]
  · intro v hv
    have := hv.epi_redMap f (push.ge.trans (Subobject.push_le_image _ _))
    apply isIso_of_epi_of_deg_le
    · rw [Torsion.mass_zero inferInstance,Torsion.mass_zero inferInstance]
    · rw [v.deg_red,v.deg_red,massEq]

lemma pay {X Y : A.C} [Bundle Y] (d : Depth A) (f : X ⟶ Y) (U : Cut X) :
    ∃ Z : A.C, ∃ g : Y ⟶ Z, Bundle Z ∧ IsIso (A.η.map g) ∧
      deg Z = deg Y + d.leak f U ∧
      d.thru (f ≫ g) U = ⊥ ∧
      ∀ v : Depth A, v.Coprm d → IsIso (v.redMap g) := by
  let S := d.down Y ⊔ (sat U).push f
  have hs : d.down Y ≤ S := le_sup_left
  obtain ⟨Z,g,b,i,push,price,hg⟩ := enlarge d S hs
  refine ⟨Z,g,b,i,?_,?_,hg⟩
  · have h : S.push (d.π Y) = d.thru f U := by
      have h0 : (d.down Y).push (d.π Y) = ⊥ := by
        rw [← le_bot_iff,Subobject.push_le_iff_le_pull,Subobject.pull_bot,d.kernel_π]
      rw [show S = _ ⊔ _ from rfl,Subobject.push_sup,h0,bot_sup_eq,← Subobject.push_comp]; rfl
    rw [d.leak_eq, ← h,d.size_push_π,inf_eq_right.mpr hs,d.subdeg_down,← price]
    ring
  · rw [d.thru_eq_bot,Subobject.push_comp, ← push]
    exact Subobject.push_mono _ le_sup_right

/-- Finitely many demands on divisibility on subbundles.
Replace Y by Z. The cost is bounded by total leakage, and the
change is locally trivial at any depth coprime to all demands. -/
public theorem patch {X Y : A.C} [Bundle Y] (f : X ⟶ Y)
    {I : Type*} (s : Finset I) (d : I → Depth A) (U : I → Cut X) :
    ∃ Z : A.C, ∃ g : Y ⟶ Z, Bundle Z ∧ IsIso (A.η.map g) ∧
      deg Z ≤ deg Y + ∑ i ∈ s, (d i).leak f (U i) ∧
      (∀ i ∈ s, (d i).thru (f ≫ g) (U i) = ⊥) ∧
      ∀ v : Depth A, (∀ i ∈ s, v.Coprm (d i)) → IsIso (v.redMap g) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Y, 𝟙 _,inferInstance,inferInstance,by simp,by simp,?_⟩
    intro v _
    rw [Depth.redMap_id]; infer_instance
  | insert i s hi ih =>
    obtain ⟨Z,g,b,k,p,paid,free⟩ := ih
    obtain ⟨W,h,c,l,q,new,ok⟩ := pay (d i) (f ≫ g) (U i)
    refine ⟨W,g ≫ h,c,?_,?_,?_,?_⟩
    · rw [Functor.map_comp]; infer_instance
    · rw [q,sum_insert hi,add_left_comm (deg Y),add_comm _ (deg Y + _)]
      exact add_le_add p ((d i).leak_comp f (U i) g)
    · intro j hj
      rw [← Category.assoc]
      rcases mem_insert.mp hj with rfl|hj
      · exact new
      rw [Depth.thru_comp,paid j hj,Subobject.push_bot]
    · intro v hv
      have := free v (fun j hj => hv j (mem_insert_of_mem hj))
      have := ok v (hv i (mem_insert_self ..))
      rw [Depth.redMap_comp]; infer_instance

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
