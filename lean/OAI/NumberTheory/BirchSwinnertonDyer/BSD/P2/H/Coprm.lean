module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Subobject

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}

namespace Depth

variable {X Y Z : A.C}

variable {c d e : Depth A}

abbrev collapse (X : A.C) : (tensorLeft X).obj (𝟙_ A.C) ⟶ X := (ρ_ X).hom

instance (X : A.C) : Epi (collapse X) := inferInstanceAs (Epi (ρ_ X).hom)

lemma down_eq (d : Depth A) (X : A.C) :
    d.down X = (d.sub.fmap (tensorLeft X)).push (collapse X) :=
  Subobject.image_comp ..

@[simp] lemma coprm_zero (d : Depth A) : d.Coprm 0 := by simp [Coprm]

@[simp] lemma zero_coprm (d : Depth A) : (0 : Depth A).Coprm d := by simp [Coprm]

lemma Coprm.symm (h : d.Coprm e) : e.Coprm d := by rwa [Coprm, sup_comm]

lemma Coprm.of_le_left (h : d.Coprm e) (hle : c ≤ d) : c.Coprm e :=
  top_le_iff.mp (h.ge.trans (sup_le_sup hle le_rfl))

lemma Coprm.of_le_right (h : d.Coprm e) (hle : c ≤ e) : d.Coprm c :=
  (h.symm.of_le_left hle).symm

lemma Coprm.down_sup (h : d.Coprm e) (X : A.C) :
    d.down X ⊔ e.down X = ⊤ := by
  rw [down_eq, down_eq, ← Subobject.push_sup, ← Subobject.fmap_sup, h,
    Subobject.fmap_top, Subobject.push_top, Subobject.image_eq_top_iff]
  infer_instance

lemma Coprm.onSub_sup (h : d.Coprm e) (S : Subobject X) :
    d.onSub S ⊔ e.onSub S = S := by
  rw [onSub, onSub, ← Subobject.push_sup, h.down_sup, Subobject.push_arrow_top]

lemma Coprm.add_left (h : c.Coprm e) (h' : d.Coprm e) : (c+d).Coprm e := by
  rw [Coprm, ← top_le_iff]
  apply h.ge.trans (sup_le ?_ le_sup_right)
  rw [add_sub]
  exact (h'.onSub_sup _).ge.trans (sup_le_sup le_rfl
    ((e.onSub_le_down _).trans_eq (down_unit _)))

lemma Coprm.add_right (h : c.Coprm d) (h' : c.Coprm e) : c.Coprm (d+e) :=
  (h.symm.add_left h'.symm).symm

lemma coprm_sum_right {ι : Type*} {s : Finset ι} {D : ι → Depth A}
    (h : ∀ i ∈ s, d.Coprm (D i)) : d.Coprm (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add_right (ih (fun j hj =>
      h j (Finset.mem_insert_of_mem hj)))

lemma Coprm.onSub_inf (h : d.Coprm e) (S : Subobject X) :
    (d+e).onSub S = d.onSub S ⊓ e.onSub S := by
  apply le_antisymm (le_inf (onSub_anti (by simp) _) (onSub_anti (by simp) _))
  apply (h.onSub_sup _).ge.trans
  apply sup_le
  · rw [add_comm, add_onSub]
    exact d.onSub_mono inf_le_right
  · rw [add_onSub]
    exact e.onSub_mono inf_le_left

lemma Coprm.down_inf (h : d.Coprm e) (X : A.C) :
    (d+e).down X = d.down X ⊓ e.down X := by
  simpa using h.onSub_inf (⊤ : Subobject X)

lemma Coprm.crt (h : d.Coprm e) (S : Subobject X) :
    (d+e).down X ⊔ S = (d.down X ⊔ S) ⊓ (e.down X ⊔ S) := by
  have key (x : Depth A) : x.down X ⊔ S = (x.down S.quot).pull S.proj := by
    rw [← x.push_down_of_epi S.proj, Subobject.pull_push, ← Subobject.pull_bot,
      Subobject.pull_proj_bot, sup_comm]
  rw [key, key, key, h.down_inf, Subobject.pull_inf]

lemma down_finset_sum {ι : Type*} {s : Finset ι} {D : ι → Depth A}
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) (X : A.C) :
    (∑ i ∈ s, D i).down X = s.inf (fun i => (D i).down X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : (D i).Coprm (∑ j ∈ s, D j) := coprm_sum_right (fun j hj =>
      h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (by aesop))
    rw [Finset.sum_insert hi, Finset.inf_insert, hc.down_inf, ih (h.mono (by simp))]

lemma onSub_finset_sum {ι : Type*} {s : Finset ι} {D : ι → Depth A}
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) (S : Subobject X) :
    (∑ i ∈ s, D i).onSub S = S ⊓ s.inf (fun i => (D i).onSub S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : (D i).Coprm (∑ j ∈ s, D j) := coprm_sum_right (fun j hj =>
      h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (by aesop))
    rw [Finset.sum_insert hi, Finset.inf_insert, hc.onSub_inf, ih (h.mono (by simp)),
      inf_left_comm]

lemma Coprm.epi_redMap (h : d.Coprm e) (f : X ⟶ Y) (hf : e.down Y ≤ imageSubobject f) :
    Epi (d.redMap f) := by
  rw [← Subobject.image_eq_top_iff, redMap_image]
  apply Subobject.pull_injective (d.π Y)
  rw [Subobject.pull_push, kernel_π, Subobject.pull_top, ← top_le_iff]
  exact (h.down_sup _).ge.trans (sup_le_sup le_rfl hf)

lemma Coprm.isZero (h : d.Coprm e) (hd : d.Kills X) (he : e.Kills X) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← Subobject.image_eq_bot_iff,
    Subobject.image_eq_top_iff.mpr inferInstance, ← h.down_sup X,
    d.kills_iff_down.mp hd, e.kills_iff_down.mp he, sup_idem]

end Depth

namespace Shift

lemma Coprm.symm {v w : Shift A} (h : v.Coprm w) : w.Coprm v := fun s t => (h t s).symm

end Shift

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
