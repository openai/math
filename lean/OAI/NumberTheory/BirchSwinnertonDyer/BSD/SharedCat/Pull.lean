module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-! # Reindexing tower endomorphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits CategoryTheory.Functor
open scoped Cut

variable {T U C : Type*}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable [Category* C]
variable {F : U ⥤ C} {ps qs : List (Cut T)}
variable (τ : TMap T U)

namespace QSlot

theorem map_level (ps : List (Cut T)) (n : ℕ) :
    (level ps n).map τ.cut = level (ps.map τ.cut) n := by
  simp [level, Function.comp_def]

section

variable [HasZeroMorphisms C] [HasCokernels C]

theorem Restr.reindex (h : Restr F (ps.map τ.cut) (qs.map τ.cut)) :
    Restr (τ.functor ⋙ F) ps qs := fun _ hp =>
  ((h _ (List.mem_map_of_mem hp)).reindex τ).of_epi (QSlot.reindex F qs τ).inv

theorem Live.reindex (h : Live F (ps.map τ.cut) (qs.map τ.cut)) :
    Live (τ.functor ⋙ F) ps qs := by
  obtain ⟨n, hn⟩ := h.exists_level
  exact (Live.level _ _ n).res (Restr.reindex τ (by rw [map_level]; exact hn))


@[reassoc] theorem reindex_res (h : Restr F (ps.map τ.cut) (qs.map τ.cut)) :
    res _ _ _ (h.reindex τ) ≫ (reindex F qs τ).hom =
      (reindex F ps τ).hom ≫ whiskerLeft τ.functor (res _ _ _ h) := by
  rw [← cancel_epi (π _ ps), π_res_assoc, π_reindex_hom, π_reindex_hom_assoc,
    ← whiskerLeft_comp, π_res]

end

variable [Preadditive C] [HasCokernels C]

def pull (F : U ⥤ C) (ps : List (Cut T)) :
    End (QSlot F (ps.map τ.cut)) →+* End (QSlot (τ.functor ⋙ F) ps) where
  toFun a := (reindex F ps τ).hom ≫ whiskerLeft τ.functor a ≫ (reindex F ps τ).inv
  map_zero' := by
    have e : whiskerLeft τ.functor (0 : End (QSlot F (ps.map τ.cut))) = 0 := by ext; rfl
    rw [e, zero_comp, comp_zero]
  map_one' := by simp
  map_add' a b := by
    have e : whiskerLeft τ.functor (a+b : End _) =
        whiskerLeft τ.functor a + whiskerLeft τ.functor b := by ext; rfl
    rw [e, Preadditive.add_comp, Preadditive.comp_add]
  map_mul' := by intros; simp

@[reassoc] theorem pull_hom (a : End (QSlot F (ps.map τ.cut))) :
    pull τ F ps a ≫ (reindex F ps τ).hom = (reindex F ps τ).hom ≫ whiskerLeft τ.functor a := by
  simp [pull]

theorem descend_pull (h : Restr F (ps.map τ.cut) (qs.map τ.cut))
    (a : End (QSlot F (ps.map τ.cut))) :
    descend (h.reindex τ) (pull τ F ps a) = pull τ F qs (descend h a) := by
  rw [descend_eq_iff, ← cancel_mono (reindex F qs τ).hom]
  rw [Category.assoc, Category.assoc, pull_hom, reindex_res_assoc τ h, reindex_res τ h,
    pull_hom_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, res_descend]

end QSlot

namespace TowerEnd

open QSlot

variable [Preadditive C] [HasCokernels C]

lemma liveLevel (F : U ⥤ C) (ps) (n) :
    Live F (ps.map τ.cut) ((level ps n).map τ.cut) := by
  rw [map_level]
  exact .level F _ _

/-- Reindex tower endomorphisms along an affine map. -/
def pull (F : U ⥤ C) (ps : List (Cut T)) :
    TowerEnd F (ps.map τ.cut) →+* TowerEnd (τ.functor ⋙ F) ps :=
  ofActions (fun n => (QSlot.pull τ F _).comp (slot _ (liveLevel τ F ps n)))
    fun n m h a => by
      have h' : Restr F ((level ps m).map τ.cut) ((level ps n).map τ.cut) := by
        rw [map_level, map_level]; exact .level _ _ h
      rw [RingHom.comp_apply, descend_pull τ h', descend_slot]
      rfl

variable (a : TowerEnd F (ps.map τ.cut))

theorem atLevel_pull (n : ℕ) :
    atLevel n (pull τ F ps a) = QSlot.pull τ F _ (slot _ (liveLevel τ F ps n) a) := by
  rw [pull, atLevel_ofActions]; rfl

variable (h : Live F (ps.map τ.cut) (qs.map τ.cut))

theorem slot_pull :
    slot qs (h.reindex τ) (pull τ F ps a) = QSlot.pull τ F qs (slot _ h a) := by
  obtain ⟨n, hn⟩ := h.exists_level
  have h' : Restr F ((level ps n).map τ.cut) (qs.map τ.cut) := by rwa [map_level]
  rw [← descend_slot _ (Live.level _ _ n) (h'.reindex τ),
    ← atLevel, atLevel_pull, descend_pull τ h', descend_slot]

@[reassoc] theorem pull_hom :
    slot qs (h.reindex τ) (pull τ F ps a) ≫ (reindex F qs τ).hom =
      (reindex F qs τ).hom ≫ whiskerLeft τ.functor (slot _ h a) := by
  rw [slot_pull τ a h, QSlot.pull_hom]

@[reassoc] theorem pull_hom_app (x) :
    app qs (h.reindex τ) x (pull τ F ps a) ≫ (reindex F qs τ).hom.app x =
      (reindex F qs τ).hom.app x ≫ app _ h (τ x) a :=
  congrArg (fun f => f.app x) (pull_hom τ a h)

theorem Comm.pull {a : TowerEnd F (ps.map τ.cut)} {b : TowerEnd F (qs.map τ.cut)}
    (h : Comm a b) : Comm (pull τ F ps a) (pull τ F qs b) := by
  rw [comm_iff_append]
  apply TowerEnd.ext
  intro n
  rw [map_mul, map_mul]
  let rs := level (ps ++ qs) n
  have hl := liveLevel τ F (ps ++ qs) n
  have hp : Live F (ps.map τ.cut) (rs.map τ.cut) :=
    hl.subset (by rw [List.map_append]; exact List.subset_append_left _ _)
  have hq : Live F (qs.map τ.cut) (rs.map τ.cut) :=
    hl.subset (by rw [List.map_append]; exact List.subset_append_right _ _)
  change Commute (slot rs (hp.reindex τ) (TowerEnd.pull τ F ps a))
    (slot rs (hq.reindex τ) (TowerEnd.pull τ F qs b))
  rw [slot_pull τ a hp, slot_pull τ b hq]
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, (h _ hp hq).eq]

end TowerEnd
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
