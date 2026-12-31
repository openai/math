module

public import OAI.NumberTheory.Langlands.Arena.Exterior

/-!
# Naturality of transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena.Exterior

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  (u : V →L[ℂ] W)

def slotMap : (slot V).Hom (slot W) :=
  (cell V).hom (cell W) u 0 (fun _ _ => Subsingleton.elim ..)

lemma slotMap_form (v) : slotMap u ((cell V).form v) = (cell W).form (u v) :=
  (cell V).diag_form (cell W) u 0 v

lemma aug_slotMap (x) : (cell W).aug (slotMap u x) = (cell V).aug x :=
  (cell V).aug_diag (cell W) u 0 x

lemma mid_slotMap (x) : (cell W).mid (slotMap u x) = u ((cell V).mid x) :=
  (cell V).mid_diag (cell W) u 0 x

def gridMap : (n : ℕ) → (grid V n).Hom (grid W n)
  | 0 => SHom.id scalar
  | n+1 => tensMap (slotMap u) (gridMap n)

lemma gridMap_box (n x y) :
    gridMap u (n+1) (box x y) = box (slotMap u x) (gridMap u n y) := by
  rw [gridMap,tensMap_box]

lemma gridMap_diagonal (n v) :
    gridMap u n (diagonal V n v) = diagonal W n (u v) := by
  induction n with
  | zero => rw [diagonal_zero,map_zero,diagonal_zero]
  | succ n ih =>
    rw [diagonal_succ,map_add,gridMap,tensMap_left,tensMap_right,diagonal_succ,
      slotMap_form,ih]

lemma gridMap_incl (n x) :
    gridMap u n (incl V n x) = incl W n (Exterior.map le_rfl u x) := by
  have : (gridMap u n).comp (incl V n) = (incl W n).comp (Exterior.map le_rfl u) :=
    Exterior.ext fun v => by
      rw [SHom.comp_apply,SHom.comp_apply,map_form,incl_form,incl_form,gridMap_diagonal]
  exact DFunLike.congr_fun this x

lemma gridMap_correct (n x) :
    gridMap u n (correct V n x) = correct W n (gridMap u n x) := by
  induction x using (grid V n).gr.induction with
  | homog i x _ _ hx =>
    rw [correct_homog hx,correct_homog ((gridMap u n).homog hx),map_smul]
  | add _ _ hx hy => simp [hx,hy]

lemma gridMap_sectionL (n x) :
    gridMap u n (sectionL V n x) = sectionL W n (Exterior.map le_rfl u x) := by
  simp [sectionL, gridMap_correct, gridMap_incl]

variable {A B : Arena} (p : A.Hom B)
  (f : V →L[ℂ] A) (g : W →L[ℂ] B)

lemma put_natural (h : ∀ v, p (f v) = g (u v)) (x) :
    p (put f x) = put g (slotMap u x) := by
  rw [put_apply,put_apply,map_add,map_smul,map_one,h,aug_slotMap,mid_slotMap]

lemma transfer_natural (h : ∀ v, p (f v) = g (u v)) (n x) :
    p (transfer f n x) = transfer g n (gridMap u n x) := by
  induction n with
  | zero =>
    rw [transfer_zero,transfer_zero,gridMap,SHom.id_apply]
    exact DFunLike.congr_fun (Subsingleton.elim
      (p.comp (A.ofScalar (RingHom.id ℂ))) (B.ofScalar (RingHom.id ℂ))) x
  | succ n ih =>
    induction x using tensor_induction (slot V) (grid V n) with
    | closed =>
      exact isClosed_eq ((map_continuous p).comp (transfer f _).continuous)
        ((transfer g _).continuous.comp (map_continuous (gridMap u _)))
    | box =>
      rw [gridMap_box,transfer_box,transfer_box,map_mul,put_natural _ _ _ _ h,ih]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

end OAI.NumberTheory.Langlands.Arena.Exterior
