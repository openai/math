module

public import OAI.NumberTheory.BSD.C06.Poly.Basic
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Add
import Mathlib.Tactic.Module

/-!
# A spanning family of squares with rational coordinate rules

Steps are twice a square (normalization for pencil sequences).
We don't require a basis; redundancies are easy to handle.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP
public section

open FMat

/-- A coordinate and its corresponding square. -/
structure Dir (s : Scope) where
  row : MarkRow
  coeff : Width →ₗ[ℝ] ℝ
  divided : Bool
  div : divided = true → ∃ c, GoodRowIn s c row
  ord : divided = false → ∃ i ∈ s, i.div = false ∧ row = i.row
  rat : divided = true → ∀ ⦃W⦄, GoodWidthIn s W → ∃ a : ℚ, coeff W = a
  int : divided = false → ∀ ⦃W⦄, GoodWidthIn s W → ∃ a : ℤ, coeff W = a

variable {s : Scope} {W : Width}

namespace Dir

variable (d : Dir s)

/-- The step of the coordinate. -/
@[expose] def step : Width := 2 • outer d.row

lemma sqRow : SqRow d.row := by
  cases h : d.divided with
  | false =>
    obtain ⟨i, _, _, he⟩ := d.ord h
    rw [he]
    exact .axis i
  | true =>
    obtain ⟨_, gd⟩ := d.div h
    exact gd.1.toRealRow.sqRow

lemma support : d.row.support ⊆ s := by
  cases h : d.divided with
  | false =>
    obtain ⟨i, hi, _, he⟩ := d.ord h
    rw [he]
    exact Axis.support_row_subset hi
  | true =>
    obtain ⟨_, gd⟩ := d.div h
    exact gd.2

lemma realWidthIn : RealWidthIn s d.step :=
  RealWidthIn.nsmul ⟨d.sqRow.realWidth, .outer d.support⟩ _

lemma div_of_allDiv (hs : AllDiv s) : d.divided = true := by
  apply Bool.eq_true_of_not_eq_false
  intro h
  obtain ⟨i, hi, ei, _⟩ := d.ord h
  simp [hs hi] at ei

end Dir

/-- Squares with a reconstruction formula. -/
@[expose] def Grid {ι : Type*} [Fintype ι] (d : ι → Dir s) : Prop :=
  ∀ ⦃W⦄, RealWidthIn s W → ∑ i, (d i).coeff W • (d i).step = W

end

/-! ## Construction -/

open FMat

def Rep (s : Scope) (f : Width → Width) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (d : ι → Dir s), ∀ ⦃W⦄,
    RealWidthIn s W → ∑ i, (d i).coeff W • (d i).step = f W

variable {s : Scope} {f g : Width → Width}

lemma Rep.congr (hf : Rep s f) (e : ∀ W, RealWidthIn s W → f W = g W) : Rep s g := by
  obtain ⟨ι, _, d, hd⟩ := hf
  exact ⟨ι, inferInstance, d, fun _ h => (hd h).trans (e _ h)⟩

lemma Rep.one (d : Dir s) : Rep s (fun W => d.coeff W • d.step) :=
  ⟨Unit, inferInstance, fun _ => d, by simp⟩

lemma Rep.zero (s : Scope) : Rep s (fun _ => 0) :=
  ⟨Empty, inferInstance, Empty.elim, by simp⟩

lemma Rep.add (hf : Rep s f) (hg : Rep s g) : Rep s (fun W => f W + g W) := by
  obtain ⟨ι, _, d, hd⟩ := hf
  obtain ⟨κ, _, e, he⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim d e, ?_⟩
  intro W hW
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (hd hW) (he hW)

lemma Rep.sum {ι : Type*} (u : Finset ι) (f : ι → Width → Width) (h : ∀ i ∈ u, Rep s (f i)) :
    Rep s (fun W => ∑ i ∈ u, f i W) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero s
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {i j : Axis} {c : Color} {x y : MarkRow}

lemma Rep.outer (hx : GoodRowIn s c x) (l : Width →ₗ[ℝ] ℝ)
    (hrat : ∀ ⦃W⦄, GoodWidthIn s W → ∃ a : ℚ, l W = a) :
    Rep s (fun W => l W • (2 • outer x)) :=
  Rep.one {
    row := x
    coeff := l
    divided := true
    div := fun _ => ⟨_, hx⟩
    ord := by simp
    rat := fun _ => hrat
    int := by simp
  }

lemma Rep.cross (hx : GoodRowIn s c x) (hy : GoodRowIn s c y) (l : Width →ₗ[ℝ] ℝ)
    (hrat : ∀ ⦃W⦄, GoodWidthIn s W → ∃ a : ℚ, l W = a) :
    Rep s (fun W => (2:ℝ)⁻¹ • crossW x (l W • y)) := by
  have aux (r : ℚ) : ∀ ⦃W⦄, GoodWidthIn s W → ∃ a : ℚ, ((r : ℝ) • l) W = a := by
    intro W hW
    obtain ⟨a, ha⟩ := hrat hW
    exact ⟨r*a, by rw [LinearMap.smul_apply, ha, Rat.cast_mul, smul_eq_mul]⟩
  refine ((Rep.outer (hx.add hy) _ (aux (1/8))).add (Rep.outer (hx.sub hy) _ (aux (-1/8)))).congr ?_
  intro W _
  simp only [LinearMap.smul_apply, smul_eq_mul, outer_add, outer_sub, crossW_smul_right]
  push_cast
  module

def ent (i j : Axis) : Width →ₗ[ℝ] ℂ where
  toFun W := W i j
  map_add' _ _ := FMat.add_apply ..
  map_smul' _ _ := FMat.smul_apply ..

lemma rep_diag (hi : i ∈ s) (di : i.div = false) :
    Rep s (fun W => (2:ℝ)⁻¹ • crossW i.row (W i i • i.row)) := by
  let d : Dir s := {
    row := i.row
    coeff := (2:ℝ)⁻¹ • Complex.reLm.comp (ent i i)
    divided := false
    div := by simp
    ord := fun _ => ⟨i, hi, di, rfl⟩
    rat := by simp
    int := by
      intro _ W h
      change ∃ a : ℤ, (2:ℝ)⁻¹ * (W i i).re = (a:ℝ)
      rw [inv_mul_eq_div, ← Complex.div_ofNat_re]
      exact (h.1.even di).1
  }
  refine (Rep.one d).congr ?_
  intro W h
  have e : ((W i i).re:ℂ) = W i i :=
    Complex.conj_eq_iff_re.mp (congrArg (fun Z : Width => Z i i) h.1.herm)
  change ((2:ℝ)⁻¹ * (W i i).re) • (2 • outer i.row) = _
  conv_rhs => rw [← e]
  rw [Complex.coe_smul, crossW_smul_right, crossW_self, smul_smul]

lemma i_good (hx : GoodRowIn s c x) (hc : c ≠ .E) : GoodRowIn s c (Complex.I • x) := by
  refine ⟨?_, (Finsupp.support_smul.trans hx.2)⟩
  exact {
    cross := by intro i hi; rw [Finsupp.smul_apply, hx.1.cross hi, smul_zero]
    real := fun h => (hc h).elim
    divided := by intro i hi; rw [Finsupp.smul_apply, hx.1.divided hi, smul_zero]
    rat := fun i => QI.mul_mem I_mem_QI (hx.1.rat i)
  }

lemma rep_div (hi : i ∈ s) (di : i.div = true) (hj : j ∈ s) (dj : j.div = true)
    (hc : j.color = i.color) :
    Rep s (fun W => (2:ℝ)⁻¹ • crossW i.row (W i j • j.row)) := by
  have gi := GoodRowIn.axis hi rfl di
  have gj := GoodRowIn.axis hj hc dj
  have re : Rep s (fun W => (2:ℝ)⁻¹ • crossW i.row ((W i j).re • j.row)) :=
    Rep.cross gi gj (Complex.reLm.comp (ent i j)) (fun _ h => (h.1.rat i j).1)
  by_cases e : i.color = .E
  · refine re.congr ?_
    intro W h
    have f : ((W i j).re:ℂ) = W i j := Complex.ext rfl (h.1.real e).symm
    rw [← Complex.coe_smul (W i j).re, f]
  have im : Rep s (fun W => (2:ℝ)⁻¹ • crossW i.row ((W i j).im • Complex.I • j.row)) :=
    Rep.cross gi (i_good gj e) (Complex.imLm.comp (ent i j)) (fun _ h => (h.1.rat i j).2)
  refine (re.add im).congr ?_
  intro W h
  conv_rhs => rw [← Complex.re_add_im (W i j)]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, crossW_add_right, smul_add]

lemma rep_pair (hi : i ∈ s) (hj : j ∈ s) :
    Rep s (fun W => (2:ℝ)⁻¹ • crossW i.row (W i j • j.row)) := by
  by_cases hz : ∀ W, RealWidthIn s W → W i j = 0
  · refine (Rep.zero s).congr ?_
    intro W h
    rw [hz W h, zero_smul, crossW_zero_right]
    symm
    exact @smul_zero ℝ Width _ _ ((2:ℝ)⁻¹)
  push Not at hz
  obtain ⟨W, h, hij⟩ := hz
  cases di : i.div with
  | false =>
    by_cases e : i = j
    · subst j; exact rep_diag hi di
    · exact (hij (h.1.ordinary di e)).elim
  | true =>
    have c : j.color = i.color := by
      by_contra h'
      exact hij (h.1.cross (Ne.symm h'))
    refine rep_div hi di hj ?_ c
    apply Bool.eq_true_of_not_eq_false
    intro dj
    have ne : j ≠ i := by rintro rfl; simp [di] at dj
    apply hij
    rw [← h.1.herm, star_apply, h.1.ordinary dj ne, star_zero]

public theorem exists_grid (s : Scope) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → Dir s), Grid d := by
  change Rep s (fun W => W)
  have hs (i : Axis) (hi : i ∈ s) := Rep.sum s _ (fun _ hj => rep_pair hi hj)
  refine (Rep.sum s _ hs).congr ?_
  intro W h
  simp_rw [← Finset.smul_sum]
  rw [sum_crossW_row_smul_row h.2 h.1.herm]
  module

/-- Induct by repeatedly adding real multiples of squares. -/
public theorem square_induction_in {s : Scope} {p : Width → Prop}
    (zero : p 0)
    (step : ∀ (W : Width) (x : MarkRow) (r : ℝ),
      SqRow x → x.support ⊆ s → p W → p (W + r • outer x))
    {W : Width} (hW : RealWidthIn s W) : p W := by
  obtain ⟨ι, _, d, hd⟩ := exists_grid s
  rw [← hd hW]
  classical
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, add_comm, Dir.step, two_smul, smul_add, ← add_smul]
    exact step _ _ _ (d i).sqRow (d i).support ih

public theorem square_induction {p : Width → Prop}
    (zero : p 0)
    (step : ∀ (W : Width) (x : MarkRow) (r : ℝ), SqRow x → p W → p (W + r • outer x))
    {W : Width} (hW : RealWidth W) : p W := by
  obtain ⟨s, hs⟩ := W.exists_in
  exact square_induction_in zero (fun V x r hx _ => step V x r hx) (s := s) ⟨hW, hs⟩

end OAI.NumberTheory.BSD.EP
