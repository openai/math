module

public import OAI.NumberTheory.BSD.AG.Widths.Axis
public import OAI.NumberTheory.BSD.AG.Widths.Gaussian
public import OAI.NumberTheory.BSD.AG.FMat.Defs
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

abbrev Width := FMat Axis Axis ℂ

def RealMatrix (A : Width) : Prop := ∀ i j, (A i j).im = 0

structure Block (A : Width) : Prop where
  cross : ∀ ⦃i j : Axis⦄, i.color ≠ j.color → A i j = 0
  real : ∀ ⦃i j : Axis⦄, i.color = .E → (A i j).im = 0

structure RatBlock (A : Width) : Prop extends Block A where
  rat : ∀ i j, A i j ∈ QI

structure BlockWidth (W : Width) : Prop extends Block W where
  herm : star W = W

structure RealWidth (W : Width) : Prop extends BlockWidth W where
  ordinary : ∀ ⦃i j : Axis⦄, i.div = false → i ≠ j → W i j = 0

structure RawWidth (t : Bool) (W : Width) : Prop extends BlockWidth W, RatBlock W where
  int : ∀ ⦃i j : Axis⦄, i.isDiv t = false → j.isDiv t = false → W i j ∈ ZI

structure AGWidth (t : Bool) (W : Width) : Prop extends RawWidth t W where
  evenM : ∀ ⦃i j : Axis⦄, i.isDiv t = false → j.isDiv t = false → i.color = .M → W i j / 2 ∈ ZI

structure GoodWidth (W : Width) : Prop extends RealWidth W, RatBlock W where
  even : ∀ ⦃i : Axis⦄, i.div = false → W i i / 2 ∈ ZI

structure AGSubst (s t : Bool) (A : Width) : Prop extends RatBlock A where
  int : ∀ ⦃i j : Axis⦄, j.isDiv s = false → A i j ∈ ZI
  lower : ∀ ⦃i j : Axis⦄, i.isDiv t = true → j.isDiv s = false → A i j = 0

structure GoodSubst (A : Width) : Prop extends AGSubst true true A where
  ordinary : ∀ ⦃i j k : Axis⦄, j.div = false → j ≠ k → A i j ≠ 0 → A i k = 0

def pullW (A W : Width) : Width := star A * W * A

structure RealSubst (A : Width) : Prop extends Block A where
  lower : ∀ ⦃i j : Axis⦄, i.div = true → j.div = false → A i j = 0
  ordinary : ∀ ⦃i j k : Axis⦄, j.div = false → j ≠ k → A i j ≠ 0 → A i k = 0

abbrev GoodWidthIn (J : Scope) (W : Width) := GoodWidth W ∧ W.In J

structure DiagonalWidth (W : Width) : Prop extends GoodWidth W where
  off : ∀ ⦃i j : Axis⦄, i ≠ j → W i j = 0
  nonneg : 0 ≤ W

/-- Change of level on divided marks. -/
def lev (J : Scope) (d : ℚ) : Width :=
  FMat.diag J fun i => if i.div then (d : ℂ) else 1

abbrev MarkRow := Axis →₀ ℂ

def Axis.row (i : Axis) : MarkRow := Finsupp.single i 1

structure BlockRow (c : Color) (x : MarkRow) : Prop where
  cross : ∀ ⦃i : Axis⦄, i.color ≠ c → x i = 0
  real : c = .E → ∀ i, (x i).im = 0

structure RealRow (c : Color) (x : MarkRow) : Prop extends BlockRow c x where
  divided : ∀ ⦃i : Axis⦄, i.div = false → x i = 0

structure GoodRow (c : Color) (x : MarkRow) : Prop extends RealRow c x where
  rat : ∀ i, x i ∈ QI

structure AGRow (t : Bool) (c : Color) (x : MarkRow) : Prop extends BlockRow c x where
  rat : ∀ i, x i ∈ QI
  int : ∀ ⦃i : Axis⦄, i.isDiv t = false → x i ∈ ZI

def crossW (x y : MarkRow) : Width :=
  FMat.outer (x+y) - FMat.outer x - FMat.outer y

abbrev projW (J : Scope) : Width := FMat.proj J

abbrev graphW (J : Scope) (f : Axis → Axis) : Width := FMat.graph J f

abbrev GoodRowIn (J : Scope) (c : Color) (x : MarkRow) :=
  GoodRow c x ∧ x.support ⊆ J

abbrev RealWidthIn (J : Scope) (W : Width) := RealWidth W ∧ W.In J

abbrev RealRowIn (J : Scope) (c : Color) (x : MarkRow) :=
  RealRow c x ∧ x.support ⊆ J

variable {A B W : Width} {x : MarkRow} {c : Color}

lemma GoodWidth.toAGWidth (h : GoodWidth W) : AGWidth true W where
  toBlockWidth := h.toBlockWidth
  rat := h.rat
  int := by
    intro i j hi _
    by_cases e : i = j
    · subst j
      exact mem_ZI_of_half (h.even hi)
    rw [h.ordinary hi e]
    exact ZI.zero_mem
  evenM := by
    intro i j hi _ _
    by_cases e : i = j
    · subst j
      exact h.even hi
    rw [h.ordinary hi e, zero_div]
    exact ZI.zero_mem

lemma GoodSubst.toRealSubst (h : GoodSubst A) : RealSubst A :=
  ⟨h.toBlock, h.lower, h.ordinary⟩

lemma GoodRow.toAGRow (h : GoodRow c x) : AGRow true c x where
  toBlockRow := h.toBlockRow
  rat := h.rat
  int := by
    intro i hi
    rw [h.divided hi]
    exact ZI.zero_mem

lemma Block.mul (ha : Block A) (hb : Block B) : Block (A*B) := by
  obtain ⟨t, hcol⟩ := A.exists_cols
  constructor
  · intro i j e
    rw [hcol.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : i.color = k.color
    · rw [hb.cross (h ▸ e), mul_zero]
    · rw [ha.cross h, zero_mul]
  · intro i j ei
    rw [hcol.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases ek : k.color = .E
    · rw [Complex.mul_im, ha.real ei, hb.real ek, mul_zero, zero_mul, add_zero]
    · rw [ha.cross (fun e => ek (e.symm.trans ei)), zero_mul]
      rfl

lemma RatBlock.mul (ha : RatBlock A) (hb : RatBlock B) : RatBlock (A*B) where
  toBlock := ha.toBlock.mul hb.toBlock
  rat := by
    intro i j
    obtain ⟨t, hcol⟩ := A.exists_cols
    rw [hcol.mul_apply]
    exact QI.sum_mem fun k _ => QI.mul_mem (ha.rat i k) (hb.rat k j)

end OAI.NumberTheory.BSD
