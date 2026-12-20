module
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import OAI.NumberTheory.BSD.AG.Marks.NoBase
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.AG.Widths.PullOK
public import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# Interface for the marker section algebra

See also:

* `OAI.NumberTheory.BSD.AG.Marks.Bridge`: dictionary to/from raw geometric sections on stages
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open RankCircuits.EC (Geo)
open FMat (outer vecMul)

open scoped TensorProduct

class MarkAPI : Prop where
  /-- Width zero: the scalar line. -/
  sections_zero (E : Geo) (t : Bool) : sections E t 0 = 1

  mul_mem_sections {E : Geo} {t : Bool} {U V : Width} {f g : MarkVal}
      (hf : f ∈ sections E t U) (hg : g ∈ sections E t V) :
      f * g ∈ sections E t (U + V)

  /-- No zero divisors on homogeneous pieces. -/
  mul_ne_zero_sections {E : Geo} {t : Bool} {U V : Width} {f g : MarkVal}
      (hf : f ∈ sections E t U) (hg : g ∈ sections E t V)
      (hf0 : f ≠ 0) (hg0 : g ≠ 0) : f * g ≠ 0

  /-- Width scope suffices for the entire function. -/
  in_of_mem_sections {E : Geo} {t : Bool} {W : Width} {f : MarkVal}
      (hf : f ∈ sections E t W) {J : Scope} (hJ : W.In J) : f.In J

  /-- Künneth, spanning form for two factors. -/
  sections_add_of_disjoint (E : Geo) {t : Bool} {U V : Width}
      (hu : RawWidth t U) (hv : RawWidth t V)
      {I J : Scope} (hi : U.In I) (hj : V.In J) (hd : Disjoint I J) :
      sections E t (U + V) = sections E t U * sections E t V

  /-- Substitution. `PullOK` holds e.g. on `AGWidth` and in the real case.
  It avoids parity issues at Gaussian ordinary axes. -/
  pullM_mem {E : Geo} {s t : Bool} {A W : Width} (ha : AGSubst s t A)
      (hok : PullOK s t A W) {f : MarkVal} (hf : f ∈ sections E t W) :
      pullM A f ∈ sections E s (pullW A W)

  /-- Divided-mode sections come from finite level. -/
  eventually_pullM_lev {E : Geo} {W : Width} {f : MarkVal}
      (hf : f ∈ marks E W) {J : Scope} (hJ : W.In J) :
      ∃ d₀ : ℕ+, ∀ d : ℕ+, d₀ ∣ d →
        pullM (lev J d) f ∈ sections E false (pullW (lev J d) W)

  sections_le_marks (E : Geo) (t : Bool) (W : Width) :
      sections E t W ≤ marks E W

  finite_sections (E : Geo) (W : Width) :
      Module.Finite Kalg (sections E false W)

  countable_sections (E : Geo) (t : Bool) (W : Width) :
      Countable (sections E t W)

  rowZ_mem (E : Geo) {t : Bool} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) (hp : PureRow t x) :
      rowZ E c x ∈ sections E t (outer x)

  rowX_mem (E : Geo) {t : Bool} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) :
      rowX E c x ∈ sections E t (2 • outer x)

  rowY_mem (E : Geo) {t : Bool} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) (hp : PureRow t x) :
      rowY E c x ∈ sections E t (3 • outer x)

  rowZ_sq_mem (E : Geo) {t : Bool} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) :
      rowZ E c x ^ 2 ∈ sections E t (2 • outer x)

  rowY_sq_mem (E : Geo) {t : Bool} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) :
      rowY E c x ^ 2 ∈ sections E t (6 • outer x)

  rowZY_mem (E : Geo) {t : Bool} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) :
      rowZ E c x * rowY E c x ∈ sections E t (4 • outer x)

  row_equation (E : Geo) (c : Color) (x : MarkRow) :
      rowY E c x ^ 2 = rowX E c x ^ 3 + (c.geo E).a * rowX E c x * rowZ E c x ^ 4 +
        (c.geo E).b * rowZ E c x ^ 6

  rowZX_noBase (E : Geo) (c : Color) (x : MarkRow) :
      NoBase (rowZ E c x) (rowX E c x)

  rowZY_noBase (E : Geo) (c : Color) (x : MarkRow) :
      NoBase (rowZ E c x) (rowY E c x)

  rowZ_zero (E : Geo) (c : Color) : rowZ E c 0 = 0

  rowZ_apply_zero (E : Geo) (c : Color) (x : MarkRow) : rowZ E c x 0 = 0

  rowZ_neg (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x) :
      rowZ E c (-x) = -rowZ E c x

  pullM_rowZ (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
      {A : Width} (ha : RatBlock A) :
      pullM A (rowZ E c x) = rowZ E c (vecMul x A)

  rowX_zero (E : Geo) (c : Color) : rowX E c 0 = 1

  rowX_apply_zero (E : Geo) (c : Color) (x : MarkRow) : rowX E c x 0 = 1

  rowX_neg (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x) :
      rowX E c (-x) = rowX E c x

  pullM_rowX (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
      {A : Width} (ha : RatBlock A) :
      pullM A (rowX E c x) = rowX E c (vecMul x A)

  rowY_zero (E : Geo) (c : Color) : rowY E c 0 = -1

  rowY_apply_zero (E : Geo) (c : Color) (x : MarkRow) : rowY E c x 0 = -1

  rowY_neg (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x) :
      rowY E c (-x) = rowY E c x

  pullM_rowY (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
      {A : Width} (ha : RatBlock A) :
      pullM A (rowY E c x) = rowY E c (vecMul x A)

  rowZ_ne_zero (E : Geo) {c : Color} {x : MarkRow} (hx : RatRow c x)
      (hne : x ≠ 0) : rowZ E c x ≠ 0

  sections_kunneth₂ (E : Geo) {t : Bool} {U V : Width}
      (hu : RawWidth t U) (hv : RawWidth t V)
      {I J : Scope} (hi : U.In I) (hj : V.In J) (hd : Disjoint I J) :
      ∃ e : (sections E t U ⊗[Kalg] sections E t V) ≃ₗ[Kalg] sections E t (U + V),
        ∀ f g, (e (f ⊗ₜ[Kalg] g)).val = f.val * g.val

  sections_kunneth (E : Geo) {t : Bool} {ι : Type} [Fintype ι]
      {J : ι → Scope} {W : ι → Width} (hw : ∀ i, RawWidth t (W i))
      (hj : ∀ i, (W i).In (J i)) (hd : Pairwise (Function.onFun Disjoint J)) :
      ∃ e : (⨂[Kalg] i, sections E t (W i)) ≃ₗ[Kalg] sections E t (∑ i, W i),
        ∀ f, (e (PiTensorProduct.tprod Kalg f)).val = ∏ i, (f i).val

  exists_row_pencil (E : Geo) {c : Color} {x : MarkRow}
      (hx : GoodRow c x) {r : ℚ} (hr : 0 < r) :
      ∃ f ∈ marks E (r • outer x), ∃ g ∈ marks E (r • outer x), NoBase f g

export MarkAPI
  (sections_zero mul_mem_sections mul_ne_zero_sections in_of_mem_sections
   sections_add_of_disjoint pullM_mem eventually_pullM_lev sections_le_marks
   finite_sections countable_sections
   rowZ_mem rowX_mem rowY_mem rowZ_sq_mem rowY_sq_mem rowZY_mem row_equation
   rowZX_noBase rowZY_noBase rowZ_zero rowX_zero rowY_zero
   rowZ_apply_zero rowX_apply_zero rowY_apply_zero
   rowZ_neg rowX_neg rowY_neg pullM_rowZ pullM_rowX pullM_rowY rowZ_ne_zero
   sections_kunneth sections_kunneth₂ exists_row_pencil)

open scoped ComplexOrder

class MarkRR : Prop where
  /-- Nonzero sections force PSD. -/
  nonneg_of_mem_sections {E : Geo} {t : Bool} {W : Width} {f : MarkVal}
      (hf : f ∈ sections E t W) (hne : f ≠ 0) : 0 ≤ W

  finrank_sections (E : Geo) {W : Width} (hw : RawWidth false W)
      {J : Scope} (h : W.PD J) :
      (Module.finrank Kalg (sections E false W) : ℂ) = W.det J

  /-- Pencil trick, kernel. -/
  NoBase_kernel {E : Geo} {t : Bool} {U V W : Width}
      (hu : RawWidth t U) (hv : RawWidth t V) (hw : RawWidth t W)
      {a b : MarkVal} (hn : NoBase a b)
      (ha : a ∈ sections E t U) (hb : b ∈ sections E t V)
      {f g : MarkVal}
      (hf : f ∈ sections E t (W - U)) (hg : g ∈ sections E t (W - V))
      (hfg : a * f = b * g) :
      ∃ h ∈ sections E t (W - U - V), f = b * h ∧ g = a * h

  /-- Pencil trick, surjectivity. -/
  NoBase_surj {E : Geo} {t : Bool} {U V W : Width}
      (hu : RawWidth t U) (hv : RawWidth t V) (hw : RawWidth t W)
      {a b : MarkVal} (hn : NoBase a b)
      (ha : a ∈ sections E t U) (hb : b ∈ sections E t V)
      {J : Scope} (hU : U.In J) (hV : V.In J) (hPD : (W - U - V).PD J)
      {s : MarkVal} (hs : s ∈ sections E t W) :
      ∃ f ∈ sections E t (W - U), ∃ g ∈ sections E t (W - V), s = a * f + b * g

export MarkRR (nonneg_of_mem_sections finrank_sections NoBase_kernel NoBase_surj)

end OAI.NumberTheory.BSD
end

/-!
## More marker lemmas

A few frequently useful corollaries, e.g.:

* `markX_mem`, `markX_ne_zero`, `pullM_markX` and similarly Y,Z
* `mark_equation`, `markZX_noBase`, `markZY_noBase`
* `pullM_mem_marks` (convenience formulation for GoodWidth)
* `pow_mem_sections`, `prod_mem_sections`, `prod_ne_zero_sections`
* `mul_right_cancel_sections`, `mul_left_cancel_sections`
* `mem_sections_zero` ( iff `∃ c, algebraMap _ _ c = ...`)
* `eq_of_mem_sections_zero`
* `one_mem_sections`

For basepoint freeness algebra see `Marks.NoBase`. For the underlying
marker point raw substitution algebra, see `Marks.Core`.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD


-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open RankCircuits.EC (Geo)
open FMat (outer vecMul)

theorem MarkVal.pow_ne_zero {f : MarkVal} (hf : f ≠ 0) (n : ℕ) : f ^ n ≠ 0 := by
  rintro h
  apply hf
  funext p
  by_contra hp
  exact _root_.pow_ne_zero n hp (congrFun h p)

variable [MarkAPI] {E : Geo} {t : Bool} {f g h : MarkVal} {U V W A : Width}
  {J : Scope} {c : Color} {x : MarkRow}

theorem mem_sections_zero :
    f ∈ sections E t 0 ↔ ∃ c, algebraMap Kalg MarkVal c = f := by
  rw [sections_zero, Submodule.mem_one]

theorem algebraMap_mem_sections (E : Geo) (t : Bool) (c : Kalg) :
    algebraMap Kalg MarkVal c ∈ sections E t 0 :=
  mem_sections_zero.mpr ⟨_, rfl⟩

theorem one_mem_sections (E : Geo) (t : Bool) : (1 : MarkVal) ∈ sections E t 0 :=
  mem_sections_zero.mpr ⟨_, map_one _⟩

theorem eq_of_mem_sections_zero (hf : f ∈ sections E t 0) :
    f = algebraMap Kalg MarkVal (f 0) := by
  obtain ⟨a, rfl⟩ := mem_sections_zero.mp hf
  rfl

theorem mul_sections_le (E : Geo) (t : Bool) (U V : Width) :
    sections E t U * sections E t V ≤ sections E t (U + V) :=
  Submodule.mul_le.mpr fun _ hf _ hg => mul_mem_sections hf hg

theorem pow_mem_sections (hf : f ∈ sections E t W) (n : ℕ) :
    f ^ n ∈ sections E t (n • W) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact one_mem_sections E t
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_sections ih hf

theorem prod_mem_sections {ι : Type*} {s : Finset ι} {f : ι → MarkVal} {W : ι → Width}
    (hf : ∀ i ∈ s, f i ∈ sections E t (W i)) :
    (∏ i ∈ s, f i) ∈ sections E t (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_mem_sections E t
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact mul_mem_sections hf.1 (ih hf.2)

theorem prod_ne_zero_sections {ι : Type*} {s : Finset ι} {f : ι → MarkVal} {W : ι → Width}
    (hf : ∀ i ∈ s, f i ∈ sections E t (W i)) (hne : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_ne_zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at hf hne
    exact mul_ne_zero_sections hf.1 (prod_mem_sections hf.2) hne.1 (ih hf.2 hne.2)

theorem mul_left_cancel_sections (hf : f ∈ sections E t U)
    (hg : g ∈ sections E t V) (hh : h ∈ sections E t V)
    (hne : f ≠ 0) (he : f*g = f*h) : g = h := by
  by_contra hgh
  apply mul_ne_zero_sections hf (Submodule.sub_mem _ hg hh) hne (sub_ne_zero.mpr hgh)
  rw [mul_sub, he, sub_self]

theorem mul_right_cancel_sections (hf : f ∈ sections E t U)
    (hg : g ∈ sections E t V) (hh : h ∈ sections E t V)
    (hne : f ≠ 0) (he : g*f = h*f) : g = h :=
  mul_left_cancel_sections hf hg hh hne (by rw [mul_comm f g, he, mul_comm h])

theorem pullM_mem_marks (ha : GoodSubst A) (hw : GoodWidth W) (hf : f ∈ marks E W) :
    pullM A f ∈ marks E (pullW A W) :=
  pullM_mem ha.toAGSubst hw.pullOK hf

theorem mem_marks_of_mem_sections (hf : f ∈ sections E t W) : f ∈ marks E W :=
  sections_le_marks E t W hf

theorem pullM_proj_of_mem_sections (hf : f ∈ sections E t W) (h : W.In J) :
    pullM (projW J) f = f :=
  (in_of_mem_sections hf h).pullM_proj

theorem mark_equation (E : Geo) (i : Axis) :
    markY E i ^ 2 = markX E i ^ 3 + (i.color.geo E).a * markX E i * markZ E i ^ 4 +
      (i.color.geo E).b * markZ E i ^ 6 :=
  row_equation E i.color i.row

theorem markZX_noBase (E : Geo) (i : Axis) : NoBase (markZ E i) (markX E i) :=
  rowZX_noBase E i.color i.row

theorem markZY_noBase (E : Geo) (i : Axis) : NoBase (markZ E i) (markY E i) :=
  rowZY_noBase E i.color i.row

theorem rowZ_eq_zero_iff (E : Geo) (hx : RatRow c x) : rowZ E c x = 0 ↔ x = 0 :=
  ⟨not_imp_not.mp (rowZ_ne_zero E hx), by rintro rfl; exact rowZ_zero ..⟩

theorem markZ_ne_zero (E : Geo) (i : Axis) : markZ E i ≠ 0 := by
  apply rowZ_ne_zero E (i.agRow (t := true)).toRatRow
  intro h
  have := i.row_self
  rw [h] at this
  exact zero_ne_one this

theorem rowX_ne_zero (E : Geo) (c : Color) (x : MarkRow) : rowX E c x ≠ 0 := by
  intro h
  have := rowX_apply_zero E c x
  simp [h] at this

theorem markX_ne_zero (E : Geo) (i : Axis) : markX E i ≠ 0 :=
  rowX_ne_zero _ _ _

theorem markX_mem (E : Geo) (t : Bool) (i : Axis) :
    markX E i ∈ sections E t (2 • i.sq) :=
  rowX_mem E i.agRow

theorem rowX_mem_marks (E : Geo) (hx : GoodRow c x) :
    rowX E c x ∈ marks E (2 • outer x) :=
  rowX_mem E hx.toAGRow

theorem pullM_markX (E : Geo) (ha : RatBlock A) (i : Axis) :
    pullM A (markX E i) = rowX E i.color (A.rf i) := by
  rw [markX, pullM_rowX E (i.agRow (t := true)).toRatRow ha, Axis.row_vecMul]

theorem markX_apply_zero (E : Geo) (i : Axis) : markX E i 0 = 1 :=
  rowX_apply_zero ..

theorem rowY_ne_zero (E : Geo) (c : Color) (x : MarkRow) : rowY E c x ≠ 0 := by
  intro h
  have := rowY_apply_zero E c x
  simp [h] at this

theorem markY_ne_zero (E : Geo) (i : Axis) : markY E i ≠ 0 :=
  rowY_ne_zero _ _ _

theorem markY_mem (E : Geo) (t : Bool) (i : Axis) :
    markY E i ∈ sections E t (3 • i.sq) :=
  rowY_mem E i.agRow i.pureRow

theorem rowY_mem_marks (E : Geo) (hx : GoodRow c x) :
    rowY E c x ∈ marks E (3 • outer x) :=
  rowY_mem E hx.toAGRow hx.toRealRow.pureRow

theorem pullM_markY (E : Geo) (ha : RatBlock A) (i : Axis) :
    pullM A (markY E i) = rowY E i.color (A.rf i) := by
  rw [markY, pullM_rowY E (i.agRow (t := true)).toRatRow ha, Axis.row_vecMul]

theorem markY_apply_zero (E : Geo) (i : Axis) : markY E i 0 = -1 :=
  rowY_apply_zero ..

theorem markZ_mem (E : Geo) (t : Bool) (i : Axis) :
    markZ E i ∈ sections E t i.sq :=
  rowZ_mem E i.agRow i.pureRow

theorem rowZ_mem_marks (E : Geo) (hx : GoodRow c x) :
    rowZ E c x ∈ marks E (outer x) :=
  rowZ_mem E hx.toAGRow hx.toRealRow.pureRow

theorem pullM_markZ (E : Geo) (ha : RatBlock A) (i : Axis) :
    pullM A (markZ E i) = rowZ E i.color (A.rf i) := by
  rw [markZ, pullM_rowZ E (i.agRow (t := true)).toRatRow ha, Axis.row_vecMul]

theorem markZ_apply_zero (E : Geo) (i : Axis) : markZ E i 0 = 0 :=
  rowZ_apply_zero ..

end OAI.NumberTheory.BSD
