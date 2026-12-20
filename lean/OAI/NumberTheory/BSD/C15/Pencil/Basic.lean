module

public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C15.Pencil.Points
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Coordinate pencils as marker sections

Definitions and section membership. See also the metric API separately.
Denominator is component 0.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C15.PK.Weier

-- Keep the elaborator from speculatively searching for a module over ℂ
-- when instance search asks for a Kalg-module.
attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

variable (c : Weier) (E : Geo) (i : Axis)

/-- Width of a coordinate pencil. -/
def weight : Width := c.degree • i.sq

theorem weight_X : X.weight i = 2 • i.sq := rfl

theorem weight_Y : Y.weight i = 3 • i.sq := rfl

theorem weight_nonneg : 0 ≤ c.weight i := nsmul_nonneg (FMat.outer_nonneg _) _

theorem weight_raw {t : Bool} : RawWidth t (c.weight i) := i.rawWidth.nsmul _

section

variable {i} {J : Scope} {t : Bool}

theorem weight_in (hi : i ∈ J) : (c.weight i).In J :=
  ((RealWidthIn.sq hi).nsmul c.degree).2

theorem weight_ag (he : i.color = .E) : AGWidth t (c.weight i) := by
  have h : AGRow t .E i.row := he ▸ i.agRow
  exact h.outer_E.nsmul _

theorem weight_good (hd : i.div = true) : GoodWidth (c.weight i) :=
  (i.goodWidth hd).nsmul _

theorem weight_goodIn (hi : i ∈ J) (hd : i.div = true) : GoodWidthIn J (c.weight i) :=
  ⟨c.weight_good hd, c.weight_in hi⟩

end

/-- The unscaled coordinate pencil. -/
def pencil (a : Fin 2) : MarkVal :=
  if a = 0 then markZ E i ^ c.degree else match c with
    | .X => markX E i
    | .Y => markY E i

theorem pencil_zero : c.pencil E i 0 = markZ E i ^ c.degree := rfl

theorem pencil_X_zero : X.pencil E i 0 = markZ E i ^ 2 := rfl

theorem pencil_Y_zero : Y.pencil E i 0 = markZ E i ^ 3 := rfl

theorem pencil_X_one : X.pencil E i 1 = markX E i := rfl

theorem pencil_Y_one : Y.pencil E i 1 = markY E i := rfl

theorem pencil_denom :
    Y.pencil E i 0 ^ 2 = X.pencil E i 0 ^ 3 := by
  rw [pencil_X_zero, pencil_Y_zero, ← pow_mul, ← pow_mul]

/-- Section cutting out the pencil value at a point. Used for E-colored axes. -/
def testAt (P : ShaFiniteness.Algebraic E) : MarkVal :=
  evalPencil (c.coord P) (c.pencil E i)

@[simp] theorem testAt_zero : c.testAt E i 0 = c.pencil E i 0 := by
  simp [testAt]

theorem testAt_affine {P : ShaFiniteness.Algebraic E} (hp : P ≠ 0) :
    c.testAt E i P = c.pencil E i 1 - c.value P • c.pencil E i 0 := by
  rw [testAt, coord_some c hp, evalPencil_some]

@[simp] theorem testAt_X_neg (P : ShaFiniteness.Algebraic E) :
    X.testAt E i (-P) = X.testAt E i P := by
  simp [testAt]

/-! ## Basic algebra -/

variable [MarkAPI]

theorem pencil_mem (t : Bool) (a : Fin 2) :
    c.pencil E i a ∈ sections E t (c.weight i) := by
  rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
  · exact pow_mem_sections (markZ_mem E t i) c.degree
  cases c
  · exact markX_mem E t i
  · exact markY_mem E t i

theorem evalPencil_mem (t : Bool) (o : Option Kalg) :
    evalPencil o (c.pencil E i) ∈ sections E t (c.weight i) := by
  cases o
  · exact c.pencil_mem E i t 0
  · rw [evalPencil_some]
    exact Submodule.sub_mem _ (c.pencil_mem ..) (Submodule.smul_mem _ _ (c.pencil_mem ..))

theorem testAt_mem (t : Bool) (P : ShaFiniteness.Algebraic E) :
    c.testAt E i P ∈ sections E t (c.weight i) :=
  c.evalPencil_mem ..

theorem bracket_mem (j : Axis) (t : Bool) :
    bracket (c.pencil E i) (c.pencil E j) ∈ sections E t (c.weight i + c.weight j) :=
  Submodule.sub_mem _ (mul_mem_sections (c.pencil_mem ..) (c.pencil_mem ..))
    (mul_mem_sections (c.pencil_mem ..) (c.pencil_mem ..))

theorem pencil_equation {i : Axis} (he : i.color = .E) :
    Y.pencil E i 1 ^ 2 = X.pencil E i 1 ^ 3 +
      E.a * X.pencil E i 1 * X.pencil E i 0 ^ 2 + E.b * X.pencil E i 0 ^ 3 := by
  rw [pencil_Y_one, pencil_X_one, pencil_X_zero, ← pow_mul, ← pow_mul,
    mark_equation, he]
  rfl

theorem pencil_noBase : NoBase (c.pencil E i 0) (c.pencil E i 1) := by
  cases c
  · exact (markZX_noBase E i).pow_left 2
  · exact (markZY_noBase E i).pow_left 3

theorem pencil_ne_zero (a : Fin 2) : c.pencil E i a ≠ 0 := by
  rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
  · exact MarkVal.pow_ne_zero (markZ_ne_zero E i) c.degree
  cases c
  · exact markX_ne_zero E i
  · exact markY_ne_zero E i

theorem evalPencil_ne_zero (o : Option Kalg) : evalPencil o (c.pencil E i) ≠ 0 := by
  cases o
  · exact c.pencil_ne_zero E i 0
  intro h
  rw [evalPencil_some, pencil_zero] at h
  have h₀ := congrFun h 0
  rw [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, markZ_apply_zero, zero_pow c.degree_pos.ne',
    smul_zero, sub_zero, Pi.zero_apply] at h₀
  cases c
  · rw [pencil_X_one, markX_apply_zero] at h₀
    exact one_ne_zero h₀
  · rw [pencil_Y_one, markY_apply_zero] at h₀
    exact one_ne_zero (neg_eq_zero.mp h₀)

theorem testAt_ne_zero (P : ShaFiniteness.Algebraic E) : c.testAt E i P ≠ 0 :=
  c.evalPencil_ne_zero E i _

variable {i}

theorem pullM_pencil {A : Width} (ha : RatBlock A) {j : Axis}
    (hc : i.color = j.color) (hr : A.rf i = j.row) (a : Fin 2) :
    pullM A (c.pencil E i a) = c.pencil E j a := by
  rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
  · rw [pencil_zero, map_pow, pullM_markZ E ha, hr, hc]
    rfl
  cases c
  · rw [pencil_X_one, pullM_markX E ha, hr, hc]
    rfl
  · rw [pencil_Y_one, pullM_markY E ha, hr, hc]
    rfl

theorem pullM_testAt {A : Width} (ha : RatBlock A) {j : Axis}
    (hc : i.color = j.color) (hr : A.rf i = j.row) (P : ShaFiniteness.Algebraic E) :
    pullM A (c.testAt E i P) = c.testAt E j P := by
  unfold testAt
  cases c.coord P
  · exact c.pullM_pencil E ha hc hr 0
  · simp only [evalPencil_some, map_sub, map_smul, c.pullM_pencil E ha hc hr]

end OAI.NumberTheory.BSD.C15.PK.Weier
