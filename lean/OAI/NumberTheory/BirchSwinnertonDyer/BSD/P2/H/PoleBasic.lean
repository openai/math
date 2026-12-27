module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Pole calculus under composition and addition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

universe u

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

open Subobject

namespace Meter

variable (m : Meter A)

lemma fee_zero_of_isZero (h : IsZero X) : m.fee X = 0 := by
  have := Torsion.of_isZero h
  exact le_antisymm ((m.le_deg _).trans_eq (deg_of_isZero h)) (m.nonneg _)

lemma fee_le_of_epi [Torsion X] (p : X ⟶ Y) [Epi p] :
    m.fee Y ≤ m.fee X := by
  rw [m.fee_epi p]
  exact le_add_of_nonneg_left (m.nonneg _)

lemma fee_iso (i : X ≅ Y) : m.fee X = m.fee Y := by
  by_cases h : Torsion X
  · have := h.of_epi i.hom
    exact le_antisymm (m.fee_le_of_epi i.inv) (m.fee_le_of_epi i.hom)
  · rw [m.off h, m.off fun h' => h (h'.of_epi i.inv)]

lemma fee_image_mono (p : X ⟶ Y) [Mono p] :
    m.fee (imageSubobject p) = m.fee X := by
  rw [imageSubobject_mono, fee_iso m (underlyingIso p)]

lemma fee_sub_quot [Torsion X] (S : Subobject X) :
    m.fee X = m.fee S + m.fee S.quot := by
  simpa only [kernel_proj] using m.fee_epi S.proj

lemma fee_le_of_mono [Torsion Y] (p : X ⟶ Y) [Mono p] :
    m.fee X ≤ m.fee Y := by
  rw [m.fee_sub_quot (imageSubobject p), fee_image_mono]
  exact le_add_of_nonneg_right (m.nonneg _)

/-- Index of a full subobject. -/
def index (S : Subobject X) : ℝ := m.fee S.quot

lemma index_nonneg (S : Subobject X) : 0 ≤ m.index S := m.nonneg _

lemma top_index {S : Subobject X} (h : liftCut S = ⊤) :
    (⊤ : Meter A).index S = deg X - subdeg S := by
  have := (liftCut_eq_top _).mp h
  rw [index, top_fee, deg_quot]

@[simp] lemma index_top : m.index (⊤ : Subobject X) = 0 := by
  refine le_antisymm ?_ (index_nonneg ..)
  refine (fee_mono (show m ≤ ⊤ from le_top) _).trans ?_
  change (⊤ : Meter A).index _ ≤ 0
  rw [top_index (liftCut_top _), subdeg_top, sub_self]

lemma top_index_eq_zero {S : Subobject X} (h : liftCut S = ⊤) :
    (⊤ : Meter A).index S = 0 ↔ S = ⊤ := by
  constructor
  · rw [top_index h, sub_eq_zero]
    intro e
    exact eq_of_subdeg_le le_top (by simp [h]) (by simp [e])
  · rintro rfl; simp

lemma index_anti {S T : Subobject X} (hs : liftCut S = ⊤) (h : S ≤ T) :
    m.index T ≤ m.index S := by
  have := (liftCut_eq_top _).mp hs
  exact m.fee_le_of_epi (quotOfLE h)

/-- Fee of pulled lattice is the fee of the image in the quotient. -/
lemma index_pull (T : Subobject Y) (p : X ⟶ Y) :
    m.index (T.pull p) = m.fee ((imageSubobject p).push T.proj) := by
  have h : (T.pull p).push p ≤ T := push_le_iff_le_pull.mpr le_rfl
  have := (mono_quotMap_iff p h).mpr rfl
  rw [← image_quotMap p h, fee_image_mono]
  rfl

lemma index_pull_le {T : Subobject Y} (ht : liftCut T = ⊤) (p : X ⟶ Y) :
    m.index (T.pull p) ≤ m.index T := by
  have := (liftCut_eq_top _).mp ht
  rw [index_pull]
  exact m.fee_le_of_mono (Subobject.arrow _)

lemma index_pull_of_epi (T : Subobject Y) (p : X ⟶ Y) [Epi p] :
    m.index (T.pull p) = m.index T := by
  have h : (T.pull p).push p ≤ T := push_le_iff_le_pull.mpr le_rfl
  have := (mono_quotMap_iff p h).mpr rfl
  have := isIso_of_mono_of_epi (quotMap p h)
  exact m.fee_iso (asIso (quotMap p h))

lemma fee_push_mono (S : Subobject X) (p : X ⟶ Y) [Mono p] :
    m.fee (S.push p) = m.fee S := m.fee_image_mono _

lemma index_kernel (p : X ⟶ Y) : m.index (kernelSubobject p) = m.fee (imageSubobject p) := by
  rw [← pull_bot, index_pull]
  have : Mono (⊥ : Subobject Y).proj := kernel_eq_bot_iff.mp (kernel_proj _)
  rw [m.fee_push_mono]

lemma index_step {S T : Subobject X} (hs : liftCut S = ⊤) (h : S ≤ T) :
    m.index S = m.index (S.pull T.arrow) + m.index T := by
  have := (liftCut_eq_top _).mp hs
  rw [index_pull, image_arrow, index, m.fee_epi (quotOfLE h)]
  have e : kernelSubobject (quotOfLE h) = T.push S.proj := by
    apply pull_injective S.proj
    rw [← kernel_comp, proj_quotOfLE, kernel_proj, pull_push, kernel_proj, sup_eq_right.mpr h]
  rw [e]
  rfl

lemma index_inf {S T : Subobject X} (hs : liftCut S = ⊤) (ht : liftCut T = ⊤) :
    m.index (S ⊓ T) = m.index (S.pull T.arrow) + m.index T := by
  rw [m.index_step (by simp [liftCut_inf, hs, ht]) inf_le_right,
    pull_inf, pull_self_arrow, inf_top_eq]

lemma index_inf_le {S T : Subobject X} (hs : liftCut S = ⊤) (ht : liftCut T = ⊤) :
    m.index (S ⊓ T) ≤ m.index S + m.index T := by
  rw [index_inf m hs ht]
  gcongr
  exact m.index_pull_le hs _

lemma index_push_arrow {S : Subobject X} (hs : liftCut S = ⊤)
    {T : Subobject (S : A.C)} (ht : liftCut T = ⊤) :
    m.index (T.push S.arrow) = m.index T + m.index S := by
  rw [m.index_step (T := S) (by simp [liftCut_push, hs, ht])
      ((push_le_image ..).trans_eq (image_arrow S)), pull_push_of_mono]

lemma fee_red (d : Depth A) (X : A.C) [Bundle X] :
    m.fee (d.red X) = mass X * m.cost d := by
  rw [cost, ← fee_tensor, ← m.fee_iso (d.redRight X (𝟙_ A.C))]
  exact m.fee_iso (d.R.mapIso (ρ_ X).symm)

lemma index_down (d : Depth A) (X : A.C) [Bundle X] :
    m.index (d.down X) = mass X * m.cost d := fee_red ..

lemma fee_tensor_right (X Y : A.C) [Torsion X] [Bundle Y] :
    m.fee (X⊗Y) = m.fee X * mass Y := by
  rw [m.fee_iso (β_ X Y), m.fee_tensor, mul_comm]

lemma index_kernel_epi (p : X ⟶ Y) [Epi p] :
    m.index (kernelSubobject p) = m.fee Y := by
  rw [m.index_kernel, image_eq_top_iff.mpr (inferInstance : Epi p)]
  exact m.fee_iso (asIso (⊤ : Subobject Y).arrow)

lemma index_tensorLeft (X : A.C) [Bundle X] {T : Subobject Y} (ht : liftCut T = ⊤) :
    m.index (T.fmap (tensorLeft X)) = mass X * m.index T := by
  have := (liftCut_eq_top _).mp ht
  conv => lhs; rw [← kernel_proj T, fmap_kernel, index_kernel_epi]
  exact m.fee_tensor ..

lemma index_tensorRight {T : Subobject Y} (ht : liftCut T = ⊤) (X : A.C) [Bundle X] :
    m.index (T.fmap (tensorRight X)) = m.index T * mass X := by
  have := (liftCut_eq_top _).mp ht
  conv => lhs; rw [← kernel_proj T, fmap_kernel, index_kernel_epi]
  exact m.fee_tensor_right ..

end Meter
end BSD.P2.H

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

namespace RHom

lemma push_comp (f : RHom X Y) (g : RHom Y Z) (S : Cut X) :
    (f ≫ᵣ g).push S = g.push (f.push S) := Subobject.push_comp ..

lemma push_mul (f g : RHom X X) (S : Cut X) :
    (f*g).push S = f.push (g.push S) := push_comp ..

@[simp] lemma push_one (S : Cut X) : (1 : RHom X X).push S = S := Subobject.push_id _

lemma rank_nonneg (f : RHom X Y) : 0 ≤ f.rank := rk_nonneg _

lemma rank_le_source (f : RHom X Y) : f.rank ≤ mass X := rk_le_len_source _

lemma rank_le_target (f : RHom X Y) : f.rank ≤ mass Y := rk_le_len_target _

@[simp] lemma rank_zero : (0 : RHom X Y).rank = 0 := rk_zero
@[simp] lemma rank_one : (1 : RHom X X).rank = mass X := rk_id ..

lemma size_push_top (f : RHom X Y) : size (f.push ⊤) = f.rank := by
  rw [RHom.push, Subobject.push_top]; rfl

@[simp] lemma rank_neg (f : RHom X Y) : (-f).rank = f.rank := rk_neg ..

lemma rank_add_le (f g : RHom X Y) : (f+g).rank ≤ f.rank + g.rank := rk_add_le ..

lemma rank_sub_le (f g : RHom X Y) : (f-g).rank ≤ f.rank + g.rank := by
  simpa [rank] using rk_sub_le f.gen g.gen

lemma rank_sum_le {ι : Type*} (s : Finset ι) (f : ι → RHom X Y) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  simpa [rank] using rk_sum_le s fun i => (f i).gen

lemma rank_comp_le_left (f : RHom X Y) (g : RHom Y Z) :
    (f ≫ᵣ g).rank ≤ f.rank := rk_comp_le_left ..

lemma rank_comp_le_right (f : RHom X Y) (g : RHom Y Z) :
    (f ≫ᵣ g).rank ≤ g.rank := rk_comp_le_right ..

lemma rank_mul_le_left (f g : RHom X X) :
    (f*g).rank ≤ f.rank := rank_comp_le_right ..

lemma rank_mul_le_right (f g : RHom X X) :
    (f*g).rank ≤ g.rank := rank_comp_le_left ..

lemma rank_comp_mono (f : RHom X Y) (g : RHom Y Z) [Mono g.gen] :
    (f ≫ᵣ g).rank = f.rank := rk_comp_mono ..

lemma rank_epi_comp (f : RHom X Y) (g : RHom Y Z) [Epi f.gen] :
    (f ≫ᵣ g).rank = g.rank := rk_epi_comp ..

@[simp] lemma rank_tensor (f : RHom X Y) (g : RHom X' Y') :
    (f.tensor g).rank = f.rank * g.rank := by
  rw [rank, gen_tensor, genTensor, rk_epi_comp, rk_comp_mono, rk_tensorHom]; rfl

@[simp] lemma rank_left (X : A.C) (f : RHom Y Z) :
    (f.left X).rank = mass X * f.rank := by rw [left, rank_tensor, rank_one]

@[simp] lemma rank_right (f : RHom X Y) (Z : A.C) :
    (f.right Z).rank = f.rank * mass Z := by rw [right, rank_tensor, rank_one]

@[simp] lemma rank_map (p : X ⟶ Y) :
    (map p).rank = mass (imageSubobject p : A.C) := by
  rw [← size_liftCut, liftCut_image]
  rfl

lemma push_tensor (f : RHom X Y) (g : RHom X' Y') (S : Cut X) (T : Cut X') :
    (f.tensor g).push (S ⊗ₖ T) = f.push S ⊗ₖ g.push T := by
  simp [tensorCut_eq_push, push, ← Subobject.push_tensor, ← Subobject.push_comp, genTensor]

lemma push_left (X : A.C) (f : RHom Y Z) (S : Cut X) (T : Cut Y) :
    (f.left X).push (S ⊗ₖ T) = S ⊗ₖ f.push T := by rw [left, push_tensor, push_one]

lemma push_right (f : RHom X Y) (Z : A.C) (S : Cut X) (T : Cut Z) :
    (f.right Z).push (S ⊗ₖ T) = f.push S ⊗ₖ T := by rw [right, push_tensor, push_one]

end RHom

namespace RIso

@[simp] lemma rank_hom (e : RIso X Y) : e.hom.rank = mass X := rk_of_mono _

lemma mass_eq (e : RIso X Y) : mass X = mass Y := len_iso e.gen

@[simp] lemma rank_conj (e : RIso X Y) (f : RHom X X) : (e.conj f).rank = f.rank := by
  rw [conj_apply, RHom.rank_epi_comp, RHom.rank_comp_mono]

lemma size_push (e : RIso X Y) (S : Cut X) : size (e.push S) = size S :=
  size_push_of_mono ..

@[simp] lemma dist_push (e : RIso X Y) (S T : Cut X) :
    dist (e.push S) (e.push T) = dist S T := dist_push_of_mono ..

lemma push_trans (e : RIso X Y) (g : RIso Y Z) (S : Cut X) :
    (e.trans g).push S = g.push (e.push S) := RHom.push_comp ..

lemma push_mul (e g : RIso X X) (S : Cut X) :
    (e*g).push S = e.push (g.push S) := push_trans ..

lemma push_refl (S : Cut X) : (refl X).push S = S := RHom.push_one _

lemma push_symm (e : RIso X Y) (T : Cut Y) : e.push (e.symm.push T) = T := by
  rw [← push_trans, symm_trans, push_refl]

lemma symm_push (e : RIso X Y) (S : Cut X) : e.symm.push (e.push S) = S :=
  push_symm ..

lemma conj_push (e : RIso X Y) (f : RHom X X) (S : Cut X) :
    (e.conj f).push (e.push S) = e.push (f.push S) := by
  rw [RIso.push, ← RHom.push_comp, conj_apply, hom_inv_assoc, RHom.push_comp]

lemma push_tensor (e : RIso X Y) (g : RIso X' Y') (S : Cut X) (T : Cut X') :
    (e.tensor g).push (S ⊗ₖ T) = e.push S ⊗ₖ g.push T := RHom.push_tensor ..

lemma push_left (X : A.C) (e : RIso Y Z) (S : Cut X) (T : Cut Y) :
    (e.left X).push (S ⊗ₖ T) = S ⊗ₖ e.push T := RHom.push_left ..

lemma push_right (e : RIso X Y) (Z : A.C) (S : Cut X) (T : Cut Z) :
    (e.right Z).push (S ⊗ₖ T) = e.push S ⊗ₖ T := RHom.push_right ..

@[simp] lemma push_top (e : RIso X Y) : e.push ⊤ = ⊤ := by
  rw [RIso.push, RHom.push, Subobject.push_top, Subobject.image_eq_top_iff]
  infer_instance

lemma push_le_iff (e : RIso X Y) {S : Cut X} {T : Cut Y} :
    e.push S ≤ T ↔ S ≤ e.symm.push T := by
  rw [← Subobject.push_le_push_iff e.hom.gen (S := S)]
  change _ ↔ e.push S ≤ e.push _
  rw [push_symm]

lemma push_injective (e : RIso X Y) : Function.Injective e.push :=
  Subobject.push_injective _

end RIso

namespace RHom

@[simp] lemma rank_shift (f : RHom X Y) (d d' : Depth A) :
    (f.shift d d').rank = f.rank := by
  rw [shift, rank_epi_comp, rank_comp_mono]

@[simp] lemma rank_mul_iso (f : RHom X X) (e : RIso X X) :
    (f * e.hom).rank = f.rank := rank_epi_comp ..

@[simp] lemma rank_iso_mul (f : RHom X X) (e : RIso X X) :
    (e.hom * f).rank = f.rank := rank_comp_mono ..

end RHom
end BSD.P2.H

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

namespace RHom

variable (m : Meter A)

lemma pole_le_of_le_dom (f : RHom X Y) {S : Subobject X} (hs : liftCut S = ⊤)
    (h : S ≤ f.dom) : f.pole m ≤ m.index S := m.index_anti hs h

lemma le_dom (f : RHom X Y) {S : Subobject X} {q : (S : A.C) ⟶ Y}
    (h : map q = map S.arrow ≫ᵣ f) : S ≤ f.dom :=
  (Subobject.image_arrow S).ge.trans (f.image_le_dom h)

lemma image_le_dom_iff [Bundle Y] (f : RHom X Y) (p : W ⟶ X) :
    imageSubobject p ≤ f.dom ↔ ∃ q, map q = map p ≫ᵣ f := by
  constructor
  · intro h
    let a := f.dom.factorThru p (Subobject.image_le_iff.mp h)
    refine ⟨a ≫ f.forth, ?_⟩
    have e : a ≫ f.dom.arrow = p := Subobject.factorThru_arrow ..
    rw [map_comp, map_forth, ← assoc, ← map_comp, e]
  · rintro ⟨_,h⟩
    exact f.image_le_dom h

lemma le_dom_iff [Bundle Y] (f : RHom X Y) (S : Subobject X) :
    S ≤ f.dom ↔ ∃ q, map q = map S.arrow ≫ᵣ f := by
  rw [← image_le_dom_iff, Subobject.image_arrow]

@[simp] lemma dom_map (p : X ⟶ Y) : (map p).dom = ⊤ :=
  top_le_iff.mp ((map p).le_dom (map_comp _ _))

lemma pole_def (f : RHom X Y) : f.pole m = m.index f.dom := rfl

@[simp] lemma pole_map (p : X ⟶ Y) : (map p).pole m = 0 := by simp [pole_def]
@[simp] lemma pole_mapEnd (p : End X) : (mapEnd X p).pole m = 0 := pole_map ..
@[simp] lemma pole_one : (1 : RHom X X).pole m = 0 := by rw [← map_id, pole_map]
@[simp] lemma pole_zero : (0 : RHom X Y).pole m = 0 := by rw [← map_zero, pole_map]

lemma valid_top_iff_dom (f : RHom X Y) : f.Valid ⊤ ↔ f.dom = ⊤ :=
  Meter.top_index_eq_zero f.lift_dom

lemma valid_top_iff [Bundle Y] (f : RHom X Y) :
    f.Valid ⊤ ↔ ∃ p, map p = f := by
  rw [valid_top_iff_dom]
  simpa [Subobject.image_eq_top_iff.mpr (inferInstance : Epi (𝟙 X))] using
    image_le_dom_iff f (𝟙 X)

@[simp] lemma dom_map_comp (p : W ⟶ X) [Bundle Y] (f : RHom X Y) :
    (map p ≫ᵣ f).dom = f.dom.pull p := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [le_dom_iff, ← Subobject.push_le_iff_le_pull, Subobject.push, image_le_dom_iff, map_comp, assoc]

lemma dom_comp_pull (f : RHom X Y) (g : RHom Y Z) [Bundle Y] [Bundle Z] :
    (f ≫ᵣ g).dom.pull f.dom.arrow = g.dom.pull f.forth := by
  rw [← dom_map_comp, ← assoc, ← map_forth, dom_map_comp]

lemma pole_comp_le [Bundle Y] [Bundle Z] (f : RHom X Y) (g : RHom Y Z) :
    (f ≫ᵣ g).pole m ≤ f.pole m + g.pole m := by
  refine le_trans ((f ≫ᵣ g).pole_le_of_le_dom m (S := _ ⊓ f.dom)
      (by simp [liftCut_inf]) inf_le_left) ?_
  rw [m.index_inf (lift_dom _) (lift_dom _), dom_comp_pull, pole_def, pole_def,
    add_comm (m.index f.dom)]
  gcongr
  exact m.index_pull_le g.lift_dom _

lemma pole_mul_le [Bundle X] (f g : RHom X X) :
    (f*g).pole m ≤ f.pole m + g.pole m :=
  (g.pole_comp_le m f).trans_eq (add_comm ..)

lemma pole_map_comp_le (p : W ⟶ X) [Bundle Y] (f : RHom X Y) :
    (map p ≫ᵣ f).pole m ≤ f.pole m := by
  rw [pole_def, dom_map_comp]
  exact m.index_pull_le f.lift_dom _

lemma pole_map_comp_of_epi (p : W ⟶ X) [Epi p] [Bundle Y] (f : RHom X Y) :
    (map p ≫ᵣ f).pole m = f.pole m := by
  rw [pole_def, dom_map_comp, m.index_pull_of_epi]; rfl

lemma pole_comp_map_le [Bundle Y] (f : RHom X Y) (p : Y ⟶ Z) :
    (f ≫ᵣ map p).pole m ≤ f.pole m := by
  refine pole_le_of_le_dom m _ f.lift_dom (le_dom _ (q := f.forth ≫ p) ?_)
  rw [map_comp, map_forth, assoc]

lemma inf_dom_le_add [Bundle Y] (f g : RHom X Y) : f.dom ⊓ g.dom ≤ (f+g).dom := by
  obtain ⟨p,h⟩ := (f.le_dom_iff (f.dom ⊓ g.dom)).mp inf_le_left
  obtain ⟨q,k⟩ := (g.le_dom_iff (f.dom ⊓ g.dom)).mp inf_le_right
  exact le_dom _ (q := p+q) (by rw [map_add,h,k,comp_add])

lemma pole_add_le [Bundle Y] (f g : RHom X Y) :
    (f+g).pole m ≤ f.pole m + g.pole m :=
  (pole_le_of_le_dom m _ (by simp [liftCut_inf]) (inf_dom_le_add f g)).trans
    (m.index_inf_le f.lift_dom g.lift_dom)

@[simp] lemma dom_neg [Bundle Y] (f : RHom X Y) : (-f).dom = f.dom := by
  have h (g : RHom X Y) : g.dom ≤ (-g).dom :=
    le_dom _ (q := -g.forth) (by rw [map_neg, map_forth, comp_neg])
  exact le_antisymm (by simpa using h (-f)) (h f)

@[simp] lemma pole_neg [Bundle Y] (f : RHom X Y) : (-f).pole m = f.pole m := by
  rw [pole_def, dom_neg]; rfl

lemma pole_sub_le [Bundle Y] (f g : RHom X Y) :
    (f-g).pole m ≤ f.pole m + g.pole m := by
  simpa only [sub_eq_add_neg, pole_neg] using pole_add_le m f (-g)

variable {ι : Type*}

lemma pole_sum_le [Bundle Y] (s : Finset ι) (f : ι → RHom X Y) :
    (∑ i ∈ s, f i).pole m ≤ ∑ i ∈ s, (f i).pole m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (pole_add_le ..).trans (add_le_add le_rfl ih)

lemma pole_compl (f : RHom X Y) : f.pole mᶜ = f.pole ⊤ - f.pole m := rfl

namespace Valid

lemma map (p : X ⟶ Y) : (RHom.map p).Valid m := pole_map ..
lemma mapEnd (p : End X) : (RHom.mapEnd X p).Valid m := pole_mapEnd ..
lemma one : (1 : RHom X X).Valid m := pole_one ..
lemma zero : (0 : RHom X Y).Valid m := pole_zero ..

variable {m} {f : RHom X Y}

lemma pole_eq (h : f.Valid m) : f.pole m = 0 := h

lemma of_nonpos (h : f.pole m ≤ 0) : f.Valid m :=
  le_antisymm h (pole_nonneg ..)

lemma comp [Bundle Y] [Bundle Z] {g : RHom Y Z} (hf : f.Valid m) (hg : g.Valid m) :
    (f ≫ᵣ g).Valid m :=
  of_nonpos ((pole_comp_le ..).trans (add_nonpos hf.pole_eq.le hg.pole_eq.le))

lemma mul [Bundle X] {f g : RHom X X} (hf : f.Valid m) (hg : g.Valid m) :
    (f*g).Valid m := hg.comp hf

lemma neg [Bundle Y] (hf : f.Valid m) : (-f).Valid m := (pole_neg ..).trans hf

lemma add [Bundle Y] {g : RHom X Y} (hf : f.Valid m) (hg : g.Valid m) :
    (f+g).Valid m :=
  of_nonpos ((pole_add_le ..).trans (add_nonpos hf.pole_eq.le hg.pole_eq.le))

lemma sub [Bundle Y] {g : RHom X Y} (hf : f.Valid m) (hg : g.Valid m) :
    (f-g).Valid m := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum [Bundle Y] {s : Finset ι} {f : ι → RHom X Y}
    (h : ∀ i ∈ s, (f i).Valid m) : (∑ i ∈ s, f i).Valid m :=
  of_nonpos ((pole_sum_le ..).trans (Finset.sum_nonpos fun i hi => (h i hi).pole_eq.le))

end Valid

/-- Subring of pole-free operators at a meter. -/
def regular (m : Meter A) (X : A.C) [Bundle X] : Subring (RHom X X) where
  carrier := {f | f.Valid m}
  add_mem' := Valid.add
  zero_mem' := Valid.zero _
  neg_mem' := Valid.neg
  mul_mem' := Valid.mul
  one_mem' := Valid.one _

end RHom

namespace RIso

variable (m : Meter A)

lemma Valid.map (i : X ≅ Y) : (RIso.map i).Valid m :=
  ⟨.map ..,.map ..⟩

lemma Valid.refl (X : A.C) : (RIso.refl X).Valid m := ⟨.one _, .one _⟩

lemma Valid.one : (1 : RIso X X).Valid m := .refl ..

namespace Valid

variable {m} {e : RIso X Y}

lemma symm (h : e.Valid m) : e.symm.Valid m := ⟨h.inv, h.hom⟩

lemma inv' {e : RIso X X} (h : e.Valid m) : e⁻¹.Valid m := h.symm

lemma trans [Bundle X] [Bundle Y] [Bundle Z] {g : RIso Y Z}
    (he : e.Valid m) (hg : g.Valid m) : (e.trans g).Valid m :=
  ⟨he.hom.comp hg.hom, hg.inv.comp he.inv⟩

lemma mul [Bundle X] {e g : RIso X X} (he : e.Valid m) (hg : g.Valid m) :
    (e*g).Valid m := hg.trans he

variable [Bundle X] [Bundle Y]

lemma pole_pre [Bundle Z] (h : e.Valid m) (f : RHom Y Z) :
    (e.hom ≫ᵣ f).pole m = f.pole m := by
  apply le_antisymm
  · simpa [h.hom.pole_eq] using RHom.pole_comp_le m e.hom f
  · simpa [h.inv.pole_eq] using RHom.pole_comp_le m e.inv (e.hom ≫ᵣ f)

lemma pole_post (h : e.Valid m) (f : RHom Z X) :
    (f ≫ᵣ e.hom).pole m = f.pole m := by
  apply le_antisymm
  · simpa [h.hom.pole_eq] using RHom.pole_comp_le m f e.hom
  · simpa [h.inv.pole_eq] using RHom.pole_comp_le m (f ≫ᵣ e.hom) e.inv

lemma pole_conj (h : e.Valid m) (f : RHom X X) :
    (e.conj f).pole m = f.pole m :=
  (h.symm.pole_pre _).trans (h.pole_post _)

lemma conj (he : e.Valid m) {f : RHom X X} (hf : f.Valid m) :
    (e.conj f).Valid m := (he.pole_conj _).trans hf

lemma conjIso (he : e.Valid m) {f : RIso X X} (hf : f.Valid m) :
    (e.conjIso f).Valid m := he.symm.trans (hf.trans he)

end Valid

variable (e : RIso X Y)
open Subobject

lemma map_arrow [Bundle Y] :
    RHom.map e.hom.dom.arrow = RHom.map e.hom.forth ≫ᵣ e.inv := by
  rw [RHom.map_forth, RHom.assoc, e.hom_inv, RHom.comp_one]

lemma image_le_dom_inv [Bundle Y] :
    imageSubobject e.hom.forth ≤ e.inv.dom :=
  e.inv.image_le_dom e.map_arrow

variable [Bundle X] [Bundle Y]

lemma image_forth : imageSubobject e.hom.forth = e.inv.dom := by
  apply le_antisymm e.image_le_dom_inv
  let p := e.hom.dom.factorThru e.inv.forth (image_le_iff.mp e.symm.image_le_dom_inv)
  have hp : p ≫ e.hom.dom.arrow = e.inv.forth := factorThru_arrow ..
  have k : p ≫ e.hom.forth = e.inv.dom.arrow := by
    apply RHom.map_injective
    rw [RHom.map_comp, RHom.map_forth, ← RHom.assoc, ← RHom.map_comp, hp,
      RHom.map_forth, RHom.assoc, e.inv_hom, RHom.comp_one]
  rw [← image_arrow e.inv.dom, ← k, image_comp]
  exact push_le_image ..

instance mono_forth : Mono e.hom.forth := by
  rw [← mono_generic_iff, RHom.gen_forth]
  infer_instance

lemma subdeg_dom_eq : subdeg e.hom.dom = subdeg e.inv.dom := by
  rw [← e.image_forth, imageSubobject_mono, subdeg_mk]

lemma pole_balance :
    e.hom.pole ⊤ - e.inv.pole ⊤ = deg X - deg Y := by
  rw [RHom.pole_def, Meter.top_index e.hom.lift_dom,
      RHom.pole_def, Meter.top_index e.inv.lift_dom, subdeg_dom_eq]
  ring

lemma pole_inv (e : RIso X X) : e.inv.pole ⊤ = e.hom.pole ⊤ :=
  (sub_eq_zero.mp (e.pole_balance.trans (sub_self _))).symm

lemma dom_inv_of_map {p : X ⟶ Y} (h : RHom.map p = e.hom) :
    e.inv.dom = imageSubobject p := by
  have k : e.hom.dom.arrow ≫ p = e.hom.forth :=
    RHom.map_injective (by rw [RHom.map_comp, h, RHom.map_forth])
  rw [← image_forth, ← k, image_comp, image_arrow, ← h, RHom.dom_map, Subobject.push_top]

lemma pole_mkIso_inv (p : X ⟶ Y) [IsIso (A.η.map p)] :
    (mkIso p).inv.pole m = m.index (imageSubobject p) := by
  rw [RHom.pole_def, dom_inv_of_map (mkIso p) (p := p) rfl]

lemma valid_mkIso_iff (p : X ⟶ Y) [IsIso (A.η.map p)] :
    (mkIso p).Valid m ↔ m.index (imageSubobject p) = 0 := by
  rw [← pole_mkIso_inv]
  exact ⟨Valid.inv, fun h => ⟨.map ..,h⟩⟩

lemma pole_lattice_inv (S : Subobject X) (h : liftCut S = ⊤) :
    (lattice S h).inv.pole m = m.index S := by
  rw [RHom.pole_def, dom_inv_of_map (lattice S h) (p := S.arrow) rfl, image_arrow]

lemma valid_lattice_iff (S : Subobject X) (h : liftCut S = ⊤) :
    (lattice S h).Valid m ↔ m.index S = 0 := by
  rw [← pole_lattice_inv m S h]
  exact ⟨Valid.inv, fun h => ⟨.map ..,h⟩⟩

lemma cutDeg_push {S : Cut X} (hs : Rational S) :
    cutDeg S ≤ cutDeg (e.push S) + e.hom.pole ⊤ := by
  let P := (sat S).pull e.hom.dom.arrow
  have k : liftCut (P.push e.hom.forth) = e.push S := by
    rw [liftCut_push, pushCut, RHom.gen_forth, push_comp]
    change RHom.push e.hom (pushCut _ _) = _
    rw [show liftCut P = pullCut e.hom.dom.arrow S by
      rw [← hs.liftCut_sat]
      exact liftCut_pull .., pushCut_pullCut_of_epi]
  have le : subdeg P ≤ cutDeg (e.push S) := by
    rw [← subdeg_push_mono e.hom.forth P, ← k]
    exact subdeg_le_cutDeg _
  refine le_trans ?_ (add_le_add le le_rfl)
  rw [← subdeg_push_mono e.hom.dom.arrow P, RHom.pole_def,
      Meter.top_index e.hom.lift_dom]
  dsimp only [P]
  rw [push_pull, image_arrow]
  rw [← subdeg_sat]
  have upper := subdeg_le (show e.hom.dom ⊔ sat S ≤ ⊤ from le_top)
    (by simp [liftCut_sup])
  rw [subdeg_top] at upper
  linarith only [upper, subdeg_modular e.hom.dom (sat S)]

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
