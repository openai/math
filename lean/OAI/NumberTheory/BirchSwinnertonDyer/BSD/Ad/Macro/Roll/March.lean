module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MarchDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Arrows

/-!
# Multiple tensor products, roll arrows, and peeking

Peeking on the tensor product realizes the finite tensor product
under packing labels. To check, we use the characterization by
projections and inclusions, so it suffices to split off one slot.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.Ad.Macro.Roll
open Multi

variable {I : Type} {e : Macro I} {J : Span}
variable {α β ι κ υ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [n : Fintype ι] [d : DecidableEq ι]
variable [Fintype κ] [DecidableEq κ] [Fintype υ] [DecidableEq υ]

section
variable (x : ι → e.Roll J α)

lemma multi_pull (t : ι) :
    multi x = ((x t).ten (multi (fun u : {u // u ≠ t} => x u))).perm (pull t α) :=
  ext fun _ => World.Pad.multi_pull ..

lemma multi_unique [Unique ι] :
    (multi x).perm (Equiv.uniqueProd ..) = x default :=
  ext fun _ => World.Pad.multi_unique ..

lemma multi_split (a : κ ⊕ υ ≃ ι) :
    (multi x).perm (weave a α).symm =
      (multi (fun j => x (a (.inl j)))).ten (multi (fun k => x (a (.inr k)))) :=
  ext fun _ => World.Pad.multi_split ..

lemma multi_ten (y : ι → e.Roll J β) :
    (multi (fun t => (x t).ten (y t))).perm (Equiv.prodSumDistrib ..) =
      (multi x).ten (multi y) :=
  ext fun _ => World.Pad.multi_ten ..

end

lemma arrow_from_multi (x : ι → e.Roll J α) (y : e.Roll J β)
    (f : I → Matrix β (ι × α) ℝ) :
    (multi x).Arrow f y ↔ ∀ t, (x t).Arrow (fun i => (f i).submatrix id (Prod.mk t)) y := by
  classical
  induction ι, n using Dance.fintype_split generalizing d with
  | empty =>
    rw [Subsingleton.elim f 0]
    exact ⟨fun _ t => isEmptyElim t, fun _ => arrow_zero ..⟩
  | single =>
    rw [← arrow_perm (Equiv.uniqueProd ..) (Equiv.refl _), perm_refl, multi_unique,
      Unique.forall_iff]
    rfl
  | split _ _ _ a h k =>
    rw [← arrow_perm (weave a α).symm (Equiv.refl _), perm_refl, multi_split]
    simp only [weave_cols, arrow_cols, h, k]
    rw [← a.forall_congr_right, Sum.forall]
    rfl

lemma arrow_to_multi (x : e.Roll J α) (y : ι → e.Roll J β)
    (f : I → Matrix (ι × β) α ℝ) :
    x.Arrow f (multi y) ↔ ∀ t, x.Arrow (fun i => (f i).submatrix (Prod.mk t) id) (y t) := by
  classical
  induction ι, n using Dance.fintype_split generalizing d with
  | empty =>
    rw [Subsingleton.elim f 0]
    exact ⟨fun _ t => isEmptyElim t, fun _ => arrow_zero ..⟩
  | single =>
    rw [← arrow_perm (Equiv.refl _) (Equiv.uniqueProd ..), perm_refl, multi_unique,
      Unique.forall_iff]
    rfl
  | split _ _ _ a h k =>
    rw [← arrow_perm (Equiv.refl _) (weave a β).symm, perm_refl, multi_split]
    simp only [weave_rows, arrow_rows, h, k]
    rw [← a.forall_congr_right, Sum.forall]
    rfl

lemma arrow_multi (x : ι → e.Roll J α) (y : κ → e.Roll J β)
    (f : I → Matrix (κ × β) (ι × α) ℝ) :
    (multi x).Arrow f (multi y) ↔
      ∀ u t, (x t).Arrow (fun i => (f i).submatrix (Prod.mk u) (Prod.mk t)) (y u) :=
  (arrow_to_multi ..).trans (forall_congr' fun _ => arrow_from_multi ..)

lemma arrow_multiBlock (x : ι → e.Roll J α) (y : ι → e.Roll J β)
    (f : I → ι → Matrix β α ℝ) :
    (multi x).Arrow (fun i => multiBlock (f i)) (multi y) ↔
      ∀ t, (x t).Arrow (fun i => f i t) (y t) := by
  have h (t : ι) : (fun i => (multiBlock (f i)).submatrix (Prod.mk t) (Prod.mk t)) =
      (fun i => f i t) := by ext; simp
  rw [arrow_multi]
  refine ⟨fun a t => h t ▸ a t t, fun a u t => ?_⟩
  by_cases e : u = t
  · subst u; rw [h]; exact a t
  · exact (arrow_zero ..).congr (.of_forall fun _ => by ext; simp [multiBlock_apply,e])

variable (x : ι → e.Roll J α)

lemma peek_multi (A : Strip (I × ℕ) (ι × α)) :
    (Obj.multi (fun t => (x t).peek (A.row t))).Iso (Wire.batch A) ((multi x).peek A) := by
  let b := Wire.batch A
  let X := fun t => (A.row t).L
  let z := (multi x).peek A
  have hb := Wire.bij_batch e.full A
  suffices h : Obj.Ensemble (fun t => (x t).peek (A.row t)) (z.ins b) by
    rw [← h.eq_multi]; exact .mk_ins _ hb
  suffices ∀ t, (z.ins b).Arrow (Wire.atSlot X t) ((x t).peek (A.row t)) ∧
      ((x t).peek (A.row t)).Arrow (Wire.oneSlot X t) (z.ins b)
      from ⟨fun t => (this t).1, fun t => (this t).2⟩
  intro t
  let y := multi (fun u : {u // u ≠ t} => x u)
  let a := pull t α
  let B : Strip _ _ := fun i => A i ∘ a
  let f := (Wire.relabel a A).comp (Wire.bundle B)
  have hz : (((x t).peek (A.row t)).tensor (y.peek B.right)).Iso f z := by
    unfold z
    rw [multi_pull x t]
    exact (peek_perm ..).comp (peek_ten _ _ B)
  constructor
  · let p : Wire A.L (X t) := fun _ => ⟨⟨fun w i => w (t,i),rfl⟩,fun _ _ => rfl⟩
    suffices h : z.Arrow p ((x t).peek (A.row t)) from h.comp (z.arrow_ins hb.inj)
    rw [← hz.eqn, Obj.from_out hz.bij.surj]
    refine (Obj.arrow_fst ..).change fun i w => funext fun j => ?_
    exact (Labels.relabel_apply a (A i) (Wire.bundle B i w) (.inl j)).symm
  · refine (Obj.to_ins hb.inj).mpr ((hz.arrow.comp (Obj.arrow_inl ..)).change fun i w => ?_)
    refine funext fun j => ?_
    obtain ⟨j',rfl⟩ := a.surjective j
    refine (Labels.relabel_apply a (A i) _ j').trans ?_
    cases j' with
    | inl k =>
      change w k = Wire.oneSlot X t i w t k
      rw [Wire.oneSlot_self]
    | inr k =>
      change 0 = Wire.oneSlot X t i w k.1 k.2
      rw [Wire.oneSlot_ne k.1.prop]
      rfl

lemma full_multi :
    (Obj.multi (fun t => (x t).full)).Iso (Wire.batch (film I (ι × α))) (multi x).full :=
  peek_multi x (film I (ι × α))

lemma restrict_multi (A : Strip I (ι × α)) :
    (Obj.multi (fun t => (x t).restrict (A.row t))).Iso
      (Wire.batch A.outer) ((multi x).restrict A) :=
  peek_multi x A.outer

lemma multi_full_le (y : ι → e.Roll J α) :
    (multi x).full ≤ (multi y).full ↔ ∀ t, (x t).full ≤ (y t).full :=
  ((full_multi x).le_iff (full_multi y)).symm.trans Obj.multi_le_multi

lemma multi_full_eq (y : ι → e.Roll J α) :
    (multi x).full = (multi y).full ↔ ∀ t, (x t).full = (y t).full := by
  simp only [le_antisymm_iff, multi_full_le, forall_and]

end BSD.Ad.Macro.Roll

end OAI.NumberTheory.BirchSwinnertonDyer
