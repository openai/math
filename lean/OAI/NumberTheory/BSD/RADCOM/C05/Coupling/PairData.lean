module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindMask
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Parameters for the collapse of a paired system

Notation:
* `L` = persistent axes z, `R` = partners; `input s` = all axes with padding s;
  `output s` = L with padding s.
* `fold`: ultimate identification of L with R on widths
* `pitch`, `zoom`: width maps to be used to get there in the limit
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

structure PairData where
  k : Kinds
  pool : Set ℕ
  p : Pairs
  b : ℕ
  valid : p.Valid k pool
  color : Color
  same (i) : i ∈ p.axes b → OAI.NumberTheory.BSD.RADCOM.color i = color

namespace PairData

variable (a : PairData)

abbrev pad := a.p.pad
abbrev L := a.p.axisSet false a.b
abbrev R := a.p.axisSet true a.b
abbrev P := a.p.pairing a.b
abbrev input (s : Finset ℕ) := a.p.axes a.b ∪ s
abbrev output (s : Finset ℕ) := a.L ∪ s
abbrev D (s : Finset ℕ) := a.k.dom (a.input s) false
abbrev E (s : Finset ℕ) := a.k.dom s false
abbrev G (s : Finset ℕ) := a.k.Allows (a.input s)
abbrev finalDom (s : Finset ℕ) := WallDom.rat (a.output s)
abbrev grade := (WallDom.rat a.L).Valid
abbrev half (A : HMat ℕ) (j : Bool) := A.onSet (a.k ⁻¹' {j})

/-- Identify partners. -/
def fold (A : HMat ℕ) := a.half A false + (a.half A true).pull a.P.adj

/-- Width where we read the object while zooming in. -/
def zoom (t c : ℝ) (A : HMat ℕ) :=
  a.half A false + (t^2)^2 • a.half A true +
  c • (t⁻¹^2 • HMat.diagId a.L + t^2 • HMat.diagId a.R)

/-- Pitch at coupled length. -/
def pitch (c : ℝ) (A : HMat ℕ) := A + c • a.p.form a.b

variable {s : Finset ℕ} {A : HMat ℕ}

theorem mono_L : a.k.Mono false a.L := a.valid.mono_axisSet ..
theorem mono_R : a.k.Mono true a.R := a.valid.mono_axisSet ..

theorem mono_pad (hs : s ⊆ a.pad) : a.k.Mono false s := a.valid.pad_kind.subset hs

theorem mono_out (hs : s ⊆ a.pad) : a.k.Mono false (a.output s) :=
  a.mono_L.union (a.mono_pad hs)

theorem disjoint (hs : s ⊆ a.pad) : Disjoint (a.output s) a.R :=
  (a.mono_out hs).disjoint a.mono_R (by decide)

theorem axes : a.output s ∪ a.R = a.input s :=
  sup_right_comm ..

theorem out_sub : a.output s ⊆ a.input s := by
  rw [← a.axes]; exact Finset.subset_union_left

theorem L_sub : a.L ⊆ a.input s := Finset.subset_union_left.trans a.out_sub

theorem R_sub : a.R ⊆ a.input s := by
  rw [← a.axes]; exact Finset.subset_union_right

theorem part_L (hs : s ⊆ a.pad) : a.k.part false (a.input s) = a.output s := by
  rw [← a.axes, Kinds.part_union, (a.mono_out hs).part_eq_self,
    a.mono_R.part_eq_empty (by decide), Finset.union_empty]

theorem part_R (hs : s ⊆ a.pad) : a.k.part true (a.input s) = a.R := by
  rw [← a.axes, Kinds.part_union, a.mono_R.part_eq_self,
    (a.mono_out hs).part_eq_empty (by decide), Finset.empty_union]

theorem half_L (hs : s ⊆ a.pad) (h : A.On (a.input s)) :
    (a.half A false).On (a.output s) := by
  rw [← a.part_L hs]; exact Kinds.on_part _ _ h

theorem half_R (hs : s ⊆ a.pad) (h : A.On (a.input s)) :
    (a.half A true).On a.R :=
  a.part_R hs ▸ a.k.on_part true h

theorem cols_back : a.P.adj.Cols (a.output s) :=
  ((a.p.rows_pairing _).mono Finset.subset_union_left).adj

theorem fold_on (hs : s ⊆ a.pad) (h : A.On (a.input s)) :
    (a.fold A).On (a.output s) :=
  (a.half_L hs h).add (HMat.on_pull _ a.cols_back)

end PairData
end OAI.NumberTheory.BSD.RADCOM.C05
