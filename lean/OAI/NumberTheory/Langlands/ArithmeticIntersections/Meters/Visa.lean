module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pattern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Coil

/-!
# Combining stories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Filter

namespace Story

variable (x y : Story)

@[instance_reducible] def merge : Story where
  P := x.P ⊕ y.P
  O := x.O ⊕ y.O
  H := x.H ⊕ y.H
  phys := Sum.elim x.phys y.phys
  box := Sum.elim x.box y.box
  heat := Sum.elim x.heat y.heat

lemma bill_merge (S) : (x.merge y).bill S = x.bill S + y.bill S := by
  let := Fintype.ofFinite x.P
  let := Fintype.ofFinite y.P
  let := Fintype.ofFinite x.O
  let := Fintype.ofFinite y.O
  simp only [merge, bill, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  abel

lemma Valid.merge {x y : Story} {S E l e}
    (h : x.Valid S E l e) (k : y.Valid S E l e) :
    (x.merge y).Valid S E l e where
  phys | .inl i => h.phys i | .inr i => k.phys i
  box | .inl i => h.box i | .inr i => k.box i
  heat | .inl i => h.heat i | .inr i => k.heat i

abbrev Blocks (s : ℕ) :=
  ((i : x.P) → (x.phys i).copies.index s → (x.phys i).r.lab) ×
  ((i : x.O) → (j : Fin (x.box i).J) → ((x.box i).copies j).index s →
    (x.box i).c.lab) ×
  ((i : x.H) → (x.heat i).lab s)

def flatten (s : ℕ) : Blocks x s ≃ x.Word s where
  toFun w
    | .inl ⟨i,j⟩ => w.1 i j
    | .inr (.inl ⟨i,j,k⟩) => w.2.1 i j k
    | .inr (.inr i) => w.2.2 i
  invFun w := (fun i j => w (.inl ⟨i,j⟩), fun i j k => w (.inr (.inl ⟨i,j,k⟩)),
    fun i => w (.inr (.inr i)))
  left_inv _ := rfl
  right_inv _ := funext (by rintro (_|_|_) <;> rfl)

def weld (s : ℕ) : (Blocks x s × Blocks y s) ≃ Blocks (merge x y) s where
  toFun w := (
    (fun | .inl i => w.1.1 i | .inr i => w.2.1 i),
    (fun | .inl i => w.1.2.1 i | .inr i => w.2.2.1 i),
    (fun | .inl i => w.1.2.2 i | .inr i => w.2.2.2 i))
  invFun w := (
    (fun i => w.1 (.inl i), fun i => w.2.1 (.inl i), fun i => w.2.2 (.inl i)),
    (fun i => w.1 (.inr i), fun i => w.2.1 (.inr i), fun i => w.2.2 (.inr i)))
  left_inv _ := rfl
  right_inv _ := by
    refine Prod.ext (funext ?_) (Prod.ext (funext ?_) (funext ?_))
    all_goals rintro (_|_) <;> rfl

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] [VerticalSystem]

lemma unpack (c : LocalScene p N) (ap : Apt N) (emb : Hopper p) (s) (t u v)
    {W : Type} [Finite W] (f : W → x.Blocks s) :
    (x.ply c ap emb s t u v).pull (fun w => x.flatten s (f w)) =
      (⨆ i, ⨆ j, ((x.phys i).ply c ap emb s t u v).pull (fun w => (f w).1 i j)) ⊔
      (⨆ i, ⨆ j, ⨆ k, ((x.box i).ply c ap emb s j t u v).pull (fun w => (f w).2.1 i j k)) ⊔
      (⨆ i, ((x.heat i).ply c ap s t u v).pull (fun w => (f w).2.2 i)) := by
  simp only [ply, State.pull_iSup, ← State.pull_comp]
  rw [iSup_sum, iSup_sum, iSup_sigma, iSup_sigma]
  simp only [iSup_sigma]
  rw [sup_assoc]
  rfl

lemma unpack_weld (c : LocalScene p N) (ap : Apt N) (emb : Hopper p) (s) (t u v)
    {W : Type} [Finite W] (f : W → x.Blocks s) (g : W → y.Blocks s) :
    ((merge x y).ply c ap emb s t u v).pull
        (fun w => (merge x y).flatten s (weld x y s (f w, g w))) =
      (x.ply c ap emb s t u v).pull (fun w => x.flatten s (f w)) ⊔
      (y.ply c ap emb s t u v).pull (fun w => y.flatten s (g w)) := by
  simp only [unpack]
  simp only [merge, iSup_sum]
  rw [sup_sup_sup_comm (⨆ i, _), sup_sup_sup_comm]
  rfl

end Story

/-- A sensor corresponds to a story. -/
structure Visa (X : ℕ → Type) where
  story : Story
  see (s : ℕ) : X s ≃ story.Blocks s

namespace Visa

variable {X Y : ℕ → Type} (a : Visa X) (b : Visa Y)

def word (s : ℕ) : X s ≃ a.story.Word s := (a.see s).trans (a.story.flatten s)

@[instance_reducible] def pair : Visa (fun s => X s × Y s) where
  story := a.story.merge b.story
  see s := ((a.see s).prodCongr (b.see s)).trans (Story.weld _ _ s)

@[instance_reducible] def pull (f : ∀ s, Y s ≃ X s) : Visa Y where
  story := a.story
  see s := (f s).trans (a.see s)

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] [VerticalSystem]
variable (r : Epoch p N) (e : ℕ → Hopper p) [∀ s, Finite (X s)] [∀ s, Finite (Y s)]

def showAt (u k : ℝ) : r.Clip X :=
  fun s => (a.story.ply (r.c s) r.ap (e s) s 0 u k).pull (a.word s)

lemma pair_show (u k) :
    (a.pair b).showAt r e u k = Epoch.bothClip (a.showAt r e u k) (b.showAt r e u k) := by
  funext s
  simp only [showAt, Epoch.bothClip, Cuts.twin, ← State.pull_comp]
  exact Story.unpack_weld a.story b.story _ _ _ _ _ _ _
    (fun w : X s × Y s => a.see s w.1) (fun w : X s × Y s => b.see s w.2)

lemma pull_show (f : ∀ s, Y s ≃ X s) (u k) :
    (a.pull f).showAt r e u k = Epoch.pull f (a.showAt r e u k) := by
  funext s
  simp only [showAt, Epoch.pull, ← State.pull_comp]
  rfl

end Visa

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
