module

public import OAI.NumberTheory.BSD.C11.Tors
public import Mathlib.RingTheory.Coprime.Basic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C11

/-- A primitive direction in a two-column test. -/
def Prim (w : Fin 2 → ℤ) : Prop := IsCoprime (w 0) (w 1)

/-- Restrict an array to a specified row. -/
def atRow {J ι α : Type*} (x : J × ι → α) (j : J) (i : ι) : α := x (j,i)

variable {ι : Type*}

/-- Value on a path with start `t` and direction `w`. -/
def walk (t : ι → Tors) (w : ι → ℤ) (r : Tors) (i : ι) : Tors :=
  t i + w i • r

@[simp] lemma walk_zero (t : ι → Tors) (w : ι → ℤ) : walk t w 0 = t := by
  ext; simp [walk]

@[simp] lemma walk_const (t : ι → Tors) (r : Tors) : walk t 0 r = t := by
  ext; simp [walk]

lemma atRow_walk {J : Type*} (t : J × ι → Tors) (w : J × ι → ℤ) (r : Tors) (j : J) :
    atRow (walk t w r) j = walk (atRow t j) (atRow w j) r := rfl

lemma Prim.ne_zero {w} (hw : Prim w) : w ≠ 0 := by
  rintro rfl
  obtain ⟨_, _, h⟩ := hw
  simp at h

end OAI.NumberTheory.BSD.C11
