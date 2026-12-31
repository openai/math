module

public import OAI.NumberTheory.Langlands.DG.SeqTri
public import OAI.NumberTheory.Langlands.DG.SeqPost
public import OAI.NumberTheory.Langlands.DG.PointOrth
public import OAI.NumberTheory.Langlands.DG.Pointwise

/-!
# Pointwise sequential colimits (tower limits)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits

variable {K : Shape} {D : DGCat}

namespace seq

variable {X Y : Diag seq (K ⤇ D)}

lemma isConst_pointwise (hx : ∀ i, IsConst (((vert D i).post seq).obj X)) :
    IsConst X := by
  intro n
  apply isIso_of_atV
  intro i
  have h := hx i n
  rw [Strict.post_step] at h
  exact h

variable [Stable D]

lemma isNull_pointwise (hx : ∀ i, IsNull (((vert D i).post seq).obj X)) :
    IsNull X := by
  intro Y hy f
  apply (swapDiag seq K D).h.map_injective
  rw [Functor.map_zero]
  apply Diag.lorth stable_isConst
  · intro i; erw [ob_swap]; exact hx i
  · intro i; erw [ob_swap]; exact hy.post _

lemma isColim_pointwise {f : X ⟶ Y}
    (hx : ∀ i, IsColim (((vert D i).post seq).h.map f)) :
    IsColim f := by
  obtain ⟨_,g,t⟩ := (seq ⤇ K ⤇ D).triCat.cone f
  apply (isColim_iff t).mpr
  refine ⟨isConst_pointwise (fun i => (hx i).isConst), isNull_pointwise (fun i => ?_)⟩
  exact ((isColim_iff (((vert D i).post seq).exact t)).mp (hx i)).2

lemma exists_colim_vertices (U : Diag K (seq ⤇ D))
    (hx : ∀ i, ∃ Z, ∃ a : U.ob i ⟶ Z, IsColim a) :
    ∃ V, ∃ u : U ⟶ V, ∀ i, IsColim (atV u i) := by
  choose Z a ha using hx
  obtain ⟨V,u,e,h⟩ := Diag.exists_reflect stable_isConst Z a
    (fun i => (ha i).isConst) (fun i => (ha i).universal)
  subst Z
  exact ⟨V,u, fun i => (eq_of_heq (h i)).symm ▸ ha i⟩

lemma exists_colim_pointwise
    (hx : ∀ i, ∃ Z, ∃ a : ((vert D i).post seq).obj X ⟶ Z, IsColim a) :
    ∃ Y, ∃ f : X ⟶ Y, ∀ i, IsColim (((vert D i).post seq).h.map f) := by
  have surj : Function.Surjective (swapDiag K seq D).h.obj := obj_swap_surjective
  obtain ⟨U,rfl⟩ := surj X
  have hx' : ∀ i, ∃ Z, ∃ a : U.ob i ⟶ Z, IsColim a := by
    intro i; rw [← post_vert_swap_obj U i]; exact hx i
  obtain ⟨V,u,h⟩ := exists_colim_vertices U hx'
  exact ⟨_, (swapDiag K seq D).h.map u, fun i => (post_vert_swap_prop IsColim u i).mpr (h i)⟩

end seq

namespace twr

variable {X Y : Diag twr (K ⤇ D)}

lemma isConst_pointwise (hx : ∀ i, IsConst (((vert D i).post twr).obj X)) :
    IsConst X := by
  intro n
  apply isIso_of_atV
  intro i
  have h := hx i n
  rw [Strict.post_back] at h
  exact h

variable [Stable D]

lemma isNull_pointwise (hx : ∀ i, IsNull (((vert D i).post twr).obj X)) :
    IsNull X := by
  intro Y hy f
  apply (swapDiag twr K D).h.map_injective
  rw [Functor.map_zero]
  apply Diag.rorth stable_isConst
  · intro i; erw [ob_swap]; exact hy.post _
  · intro i; erw [ob_swap]; exact hx i

lemma isLim_pointwise {f : X ⟶ Y}
    (hx : ∀ i, IsLim (((vert D i).post twr).h.map f)) :
    IsLim f := by
  obtain ⟨_,g,t⟩ := (twr ⤇ K ⤇ D).triCat.fiber f
  apply (isLim_iff t).mpr
  refine ⟨isConst_pointwise (fun i => (hx i).isConst), isNull_pointwise (fun i => ?_)⟩
  exact ((isLim_iff (((vert D i).post twr).exact t)).mp (hx i)).2

lemma exists_lim_vertices (U : Diag K (twr ⤇ D))
    (hx : ∀ i, ∃ Z, ∃ a : Z ⟶ U.ob i, IsLim a) :
    ∃ V, ∃ u : V ⟶ U, ∀ i, IsLim (atV u i) := by
  choose Z a ha using hx
  obtain ⟨V,u,e,h⟩ := Diag.exists_coreflect stable_isConst Z a
    (fun i => (ha i).isConst) (fun i => (ha i).universal)
  subst Z
  exact ⟨V,u, fun i => (eq_of_heq (h i)).symm ▸ ha i⟩

lemma exists_lim_pointwise
    (hx : ∀ i, ∃ Z, ∃ a : Z ⟶ ((vert D i).post twr).obj X, IsLim a) :
    ∃ Y, ∃ f : Y ⟶ X, ∀ i, IsLim (((vert D i).post twr).h.map f) := by
  have surj : Function.Surjective (swapDiag K twr D).h.obj := obj_swap_surjective
  obtain ⟨U,rfl⟩ := surj X
  have hx' : ∀ i, ∃ Z, ∃ a : Z ⟶ U.ob i, IsLim a := by
    intro i; rw [← post_vert_swap_obj U i]; exact hx i
  obtain ⟨V,u,h⟩ := exists_lim_vertices U hx'
  exact ⟨_, (swapDiag K twr D).h.map u, fun i => (post_vert_swap_prop IsLim u i).mpr (h i)⟩

end twr

end OAI.NumberTheory.Langlands.DG
