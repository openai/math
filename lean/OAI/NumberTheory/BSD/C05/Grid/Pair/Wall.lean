module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Width
public import OAI.NumberTheory.BSD.C04.ColSq
public import OAI.NumberTheory.BSD.C04.Herm.Pad
import Mathlib.Algebra.Order.Star.Real

/-!
# Padding and walls

A wall `w : DWall ι` has cost `w.cost : DWidth ι` per unit thickness.
The predicate `w.Alt w'` is inductive; `cases` to put both walls in the same color.

This file also contains padding lemmas for widths, e.g. `DWidth.pad_pad`,
`pad_add`, `pad_single`, `block_eq_pad_add`, etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C05

variable {ι κ σ : Bool → Type}

namespace DWidth

theorem pad_injective (i : DInc ι κ) : Function.Injective (fun W : DWidth ι => W.pad i) :=
  fun _ _ h => funext fun b => Herm.pad_injective (i b) (congrFun h b)

theorem res_pad (W : DWidth ι) (i : DInc ι κ) : (W.pad i).res i = W :=
  funext fun b => (W b).res_pad (i b)

theorem pad_refl (W : DWidth ι) : W.pad (.refl _) = W :=
  funext fun b => (W b).pad_refl

theorem pad_pad (W : DWidth ι) (i : DInc ι κ) (j : DInc κ σ) :
    (W.pad i).pad j = W.pad (i.trans j) :=
  funext fun b => (W b).pad_pad (i b) (j b)

theorem pad_zero (i : DInc ι κ) : (0 : DWidth ι).pad i = 0 :=
  funext fun b => Herm.pad_zero (i b)

theorem pad_add (U W : DWidth ι) (i : DInc ι κ) : (U + W).pad i = U.pad i + W.pad i :=
  funext fun _ => Herm.pad_add ..

theorem pad_neg (W : DWidth ι) (i : DInc ι κ) : (-W).pad i = -W.pad i :=
  funext fun _ => Herm.pad_neg ..

theorem pad_sub (U W : DWidth ι) (i : DInc ι κ) : (U - W).pad i = U.pad i - W.pad i :=
  funext fun _ => Herm.pad_sub ..

theorem pad_smul (r : ℝ) (W : DWidth ι) (i : DInc ι κ) :
    (r • W).pad i = r • W.pad i :=
  funext fun _ => Herm.pad_smul ..

/-- Padding as a linear map. -/
def padLin (i : DInc ι κ) : DWidth ι →ₗ[ℝ] DWidth κ where
  toFun W := W.pad i
  map_add' U W := pad_add U W _
  map_smul' r W := pad_smul r W _

@[simp] theorem padLin_apply (i : DInc ι κ) (W : DWidth ι) : padLin i W = W.pad i := rfl

theorem pad_sum {α : Type*} (s : Finset α) (f : α → DWidth ι) (i : DInc ι κ) :
    (∑ x ∈ s, f x).pad i = ∑ x ∈ s, (f x).pad i :=
  map_sum (padLin i) f s

theorem pad_single (b : Bool) (A : Herm (ι b) ℝ) (i : DInc ι κ) :
    (single b A).pad i = single b (A.pad (i b)) := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · simp [h]

theorem block_zero (U : DWidth ι) : U.block (0 : DWidth κ) = U.pad .inl := by
  funext b
  change (U b).block 0 = (U b).pad .inl
  apply Herm.eq_pad (fun _ _ => rfl)
  rintro (x|x) h
  · exact (h ⟨_, rfl⟩).elim
  · rintro (_|_) <;> rfl

theorem zero_block (V : DWidth κ) : (0 : DWidth ι).block V = V.pad .inr := by
  funext b
  change Herm.block 0 (V b) = (V b).pad .inr
  apply Herm.eq_pad (fun _ _ => rfl)
  rintro (x|x) h
  · rintro (_|_) <;> rfl
  · exact (h ⟨_, rfl⟩).elim

theorem block_eq_pad_add (U : DWidth ι) (V : DWidth κ) :
    U.block V = U.pad .inl + V.pad .inr := by
  rw [← block_zero, ← zero_block]
  ext b (_|_) (_|_) <;> simp

theorem pad_block (U : DWidth ι) (V : DWidth κ) (i : DInc (DSum ι κ) σ) :
    (U.block V).pad i = U.pad i.left + V.pad i.right := by
  rw [block_eq_pad_add, pad_add, pad_pad, pad_pad]
  rfl

end DWidth

/-- A wall in one of the two colors. -/
structure DWall (ι : Bool → Type) where
  fst : Bool
  snd : Wall (ι fst)

namespace DWall

instance [∀ b, Countable (ι b)] : Countable (DWall ι) :=
  Function.Surjective.countable
    (f := fun p : (b : Bool) × Wall (ι b) => mk p.1 p.2)
    (fun w => ⟨⟨w.1, w.2⟩, rfl⟩)

/-- Cost of unit thickness. -/
def cost (w : DWall ι) : DWidth ι := .single w.1 (w.2.sq ℝ)

theorem cost_mk (b : Bool) (u : Wall (ι b)) :
    (mk b u).cost = DWidth.single b (u.sq ℝ) := rfl

theorem cost_fst (w : DWall ι) : w.cost w.1 = w.2.sq ℝ :=
  DWidth.single_same ..

theorem cost_ne (w : DWall ι) {b} (h : b ≠ w.1) : w.cost b = 0 :=
  DWidth.single_ne h _

theorem cost_nonneg [∀ b, Finite (ι b)] (w : DWall ι) : 0 ≤ w.cost :=
  DWidth.single_nonneg (w.2.sq_nonneg ℝ)

theorem cost_ne_zero (w : DWall ι) : w.cost ≠ 0 :=
  fun h => w.2.sq_ne_zero ℝ (w.cost_fst.symm.trans (congrFun h _))

theorem rational_cost (w : DWall ι) : w.cost.Rational := by
  intro b
  by_cases h : b = w.1
  · subst b
    rw [cost_fst]
    exact ⟨_, Wall.cast_sq ..⟩
  · rw [cost_ne _ h]
    exact Herm.rational_zero

/-- Alternate walls in the same color (parallel columns, distinct labels). -/
inductive Alt : DWall ι → DWall ι → Prop
  | mk {b} {u v : Wall (ι b)} (h : u.Alt v) : Alt ⟨b, u⟩ ⟨b, v⟩

namespace Alt

variable {w w' : DWall ι}

theorem fst (h : w.Alt w') : w.1 = w'.1 := by cases h; rfl

theorem ne (h : w.Alt w') : w ≠ w' := by
  cases h with
  | mk h =>
    intro he
    injection he
    exact h.2 (by assumption)

@[symm] theorem symm (h : w.Alt w') : w'.Alt w := by
  cases h with
  | mk h => exact mk h.symm

theorem cost (h : w.Alt w') : w.cost = w'.cost := by
  cases h with
  | mk h => rw [cost_mk, cost_mk, h.sq ℝ]

end Alt

@[simp] theorem mk_alt_mk {b} {u v : Wall (ι b)} : (mk b u).Alt (mk b v) ↔ u.Alt v :=
  ⟨by rintro ⟨h⟩; exact h, Alt.mk⟩

theorem exists_alt (w : DWall ι) : ∃ w', w.Alt w' := by
  obtain ⟨u, h⟩ := w.2.exists_alt
  exact ⟨_, Alt.mk h⟩

def pad (w : DWall ι) (i : DInc ι κ) : DWall κ := ⟨w.1, w.2.pad (i w.1)⟩

theorem pad_mk (b) (u : Wall (ι b)) (i : DInc ι κ) :
    (mk b u).pad i = mk b (u.pad (i b)) := rfl

theorem pad_injective (i : DInc ι κ) : Function.Injective (fun w : DWall ι => w.pad i) := by
  rintro ⟨b, u⟩ ⟨c, v⟩ h
  simp only [pad_mk] at h
  have hbc : b = c := congrArg fst h
  subst c
  simpa using h

theorem pad_refl (w : DWall ι) : w.pad (.refl _) = w :=
  congrArg (mk w.1) (Wall.pad_refl w.2)

theorem pad_pad (w : DWall ι) (i : DInc ι κ) (j : DInc κ σ) :
    (w.pad i).pad j = w.pad (i.trans j) :=
  congrArg (mk w.1) (Wall.pad_pad ..)

theorem cost_pad (w : DWall ι) (i : DInc ι κ) :
    (w.pad i).cost = w.cost.pad i := by
  rcases w with ⟨b, u⟩
  rw [pad_mk, cost_mk, cost_mk, DWidth.pad_single, Wall.sq_pad]

theorem Alt.pad {w w' : DWall ι} (h : w.Alt w') (i : DInc ι κ) :
    (w.pad i).Alt (w'.pad i) := by
  cases h
  simpa [pad_mk]

theorem pad_alt_pad {w w' : DWall ι} (i : DInc ι κ) :
    (w.pad i).Alt (w'.pad i) ↔ w.Alt w' := by
  refine ⟨fun h => ?_, fun h => h.pad i⟩
  rcases w with ⟨b,u⟩
  rcases w' with ⟨c,v⟩
  have : b = c := h.fst
  subst c
  simpa [pad_mk] using h

end DWall
end OAI.NumberTheory.BSD.C05
