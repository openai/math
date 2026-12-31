module

public import OAI.NumberTheory.Langlands.DG.SeqGo
public import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Postcomposition of sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

universe u v

section

variable {C : DGCat.{u}} {D : DGCat.{v}} (F : Strict C D) (X : Diag seq C)

lemma Strict.post_step (i : ℕ) :
    ((F.post seq).obj X).step i = F.h.map (X.step i) :=
  F.post_arm X (seq.arrow_gen i)

lemma Strict.post_go {i j : ℕ} (h : i ≤ j) :
    ((F.post seq).obj X).go h = F.h.map (X.go h) := by
  induction j, h using Nat.le_induction with
  | base => rw [DGCat.Obj.go_id, DGCat.Obj.go_id, F.h.map_id]; rfl
  | succ j h ih =>
    rw [← ((F.post seq).obj X).go_step h, ← X.go_step h, F.post_step, ih, F.h.map_comp]

lemma seq.IsConst.post {X : Diag seq C} (hx : seq.IsConst X) :
    seq.IsConst ((F.post seq).obj X) := by
  intro i
  rw [F.post_step]
  have := hx i
  exact F.h.map_isIso _

end

section

variable {C : DGCat.{u}} {D : DGCat.{v}} (F : Strict C D) (X : Diag twr C)

lemma Strict.post_back (i : ℕ) :
    ((F.post twr).obj X).back i = F.h.map (X.back i) :=
  F.post_arm X (twr.arrow_gen i)

lemma Strict.post_down {i j : ℕ} (h : i ≤ j) :
    ((F.post twr).obj X).down h = F.h.map (X.down h) := by
  induction j, h using Nat.le_induction with
  | base => rw [DGCat.Obj.down_id, DGCat.Obj.down_id, F.h.map_id]; rfl
  | succ j h ih =>
    rw [← ((F.post twr).obj X).back_down h, ← X.back_down h, F.post_back, ih, F.h.map_comp]

lemma twr.IsConst.post {X : Diag twr C} (hx : twr.IsConst X) :
    twr.IsConst ((F.post twr).obj X) := by
  intro i
  rw [F.post_back]
  have := hx i
  exact F.h.map_isIso _

end

section

variable {C : DGCat.{0}} {D : DGCat.{v}} (F : Enh C D) (X : Diag seq C)

lemma DGCat.Obj.comp_step (i : ℕ) :
    (F.comp X).step i = F.h.map (X.step i) :=
  F.comp_arm X (seq.arrow_gen i)

lemma DGCat.Obj.comp_go {i j : ℕ} (h : i ≤ j) :
    (F.comp X).go h = F.h.map (X.go h) := by
  induction j, h using Nat.le_induction with
  | base => rw [DGCat.Obj.go_id, DGCat.Obj.go_id, F.h.map_id]; rfl
  | succ j h ih =>
    rw [← (F.comp X).go_step h, ← X.go_step h, F.comp_step, ih, F.h.map_comp]

lemma seq.IsConst.comp {X : Diag seq C} (hx : seq.IsConst X) :
    seq.IsConst (F.comp X) := by
  intro i
  rw [F.comp_step]
  have := hx i
  exact F.h.map_isIso _

end

section

variable {C : DGCat.{0}} {D : DGCat.{v}} (F : Enh C D) (X : Diag twr C)

lemma DGCat.Obj.comp_back (i : ℕ) :
    (F.comp X).back i = F.h.map (X.back i) :=
  F.comp_arm X (twr.arrow_gen i)

lemma DGCat.Obj.comp_down {i j : ℕ} (h : i ≤ j) :
    (F.comp X).down h = F.h.map (X.down h) := by
  induction j, h using Nat.le_induction with
  | base => rw [DGCat.Obj.down_id, DGCat.Obj.down_id, F.h.map_id]; rfl
  | succ j h ih =>
    rw [← (F.comp X).back_down h, ← X.back_down h, F.comp_back, ih, F.h.map_comp]

lemma twr.IsConst.comp {X : Diag twr C} (hx : twr.IsConst X) :
    twr.IsConst (F.comp X) := by
  intro i
  rw [F.comp_back]
  have := hx i
  exact F.h.map_isIso _

end

end OAI.NumberTheory.Langlands.DG
