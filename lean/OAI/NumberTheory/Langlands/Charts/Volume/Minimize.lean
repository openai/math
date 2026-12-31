module

public import OAI.NumberTheory.Langlands.Charts.Volume.Tensor
import OAI.Optimization.Langlands.Lex

@[expose] public section
noncomputable section

/-!
## Scores on terms

We axiomatize some properties of the initial volume score (`first`) which will be kept
while modifying that score to achieve tensor additivity. Notably we keep the grading
identity; it implies the valuation property as well as quantitative gap contraction.
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

/-- A real score assigned to each term (probability units). -/
abbrev Score (V : H.Volume) := ∀ A : Row C, V.Term A → ℝ

def first (V : H.Volume) : V.Score := fun A x => vol x / A.dim

theorem dim_first (x : V.Term A) : A.dim * V.first _ x = vol x :=
  mul_div_cancel₀ _ A.dim_ne_zero

theorem first_projected (x : H A) (p : A.Proj B) :
    V.first _ (proj p (V.chart x)) = V.v x p := by
  simp [first, v]

variable {s t : V.Score}

/-- Laws for a score. We don't insist on tensor additivity in general here. -/
structure Valid (s : V.Score) : Prop where
  mono {A : Row C} : Monotone (s A)
  on_act {A B : Row C} (e : A.Iso B) (x) : s _ (act e x) = s _ x
  on_sh {A : Row C} (x : V.Term A) (t : ℝ) : s _ (sh x t) = s _ x + t
  grade {A B : Row C} (h : A.Same B) (x : V.Term h.sum) :
    h.sum.dim * s _ x = A.dim * s _ (proj (.fst h) x) + B.dim * s _ (res h x)
  on_chart {A : Row C} (x : H A) : s _ (V.chart x) = V.v x (.refl A)
  tensor_chart {A B : Row C} (x : V.Term A) (b : H B) :
    s _ (tensor x (V.chart b)) = s _ x + V.v b (.refl B)

structure Safe (s : V.Score) : Prop extends Valid s where
  proj_le {A B : Row C} (x : H A) (p : A.Proj B) :
    s _ (proj p (V.chart x)) ≤ V.v x p

/-- A tensor-additive valuation. -/
def Additive (s : V.Score) : Prop :=
  ∀ ⦃A B : Row C⦄ (x : V.Term A) (y : V.Term B),
    s _ (tensor x y) = s _ x + s _ y

theorem safe_first (V : H.Volume) : Safe V.first where
  mono {A} _ _ h := div_le_div_of_nonneg_right (vol_mono h) A.dim_pos.le
  on_act e x := by simp [first, e.dim_eq]
  on_sh {A} x t := by
    simp [first, vol_sh, add_div, A.dim_ne_zero]
  grade h x := by
    simp only [dim_first]
    exact vol_grade h x
  on_chart x := by simp [first, v]
  tensor_chart {A B} x b := by
    simp only [first, v, Row.dim_mul, vol_tensor_chart, vol_chart]
    have := A.dim_pos
    have := B.dim_pos
    field_simp
  proj_le x p := (first_projected ..).le

/-- Gap for a score. -/
def dg (s : V.Score) (x y : V.Term A) := s _ (x ⊔ y) - s _ y

namespace Valid
variable (hs : Valid s)
include hs

theorem on_zero (A : Row C) : s A 0 = 0 := by
  rw [← chart_origin, hs.on_chart, v, V.origin, zero_div]

theorem on_block (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    h.sum.dim * s _ (block h x y) = A.dim * s _ x + B.dim * s _ y := by
  rw [hs.grade, proj_fst_block, res_block]

theorem modular (x y : V.Term A) :
    s _ (x ⊔ y) + s _ (x ⊓ y) = s _ x + s _ y := by
  apply mul_left_cancel₀ A.dim_ne_zero
  rw [mul_add, mul_add, sup_grade, inf_eq, ← hs.grade, hs.on_act, hs.on_block]

theorem ext (ht : Valid t)
    (he : ∀ {A B : Row C} (x : H A) (p : A.Proj B),
      s _ (proj p (V.chart x)) = t _ (proj p (V.chart x))) : s = t := by
  funext A y
  obtain ⟨p, rfl⟩ := y.exists_rep
  rw [p.factor]
  apply mul_left_cancel₀ A.dim_ne_zero
  rw [eq_sub_iff_add_eq'.mpr (hs.grade ..).symm, eq_sub_iff_add_eq'.mpr (ht.grade ..).symm,
    ← proj_seq, he, he]

theorem dg_inf (x y : V.Term A) : dg s x y = s _ x - s _ (x ⊓ y) := by
  rw [dg]
  linarith [hs.modular x y]

theorem dg_nonneg (x y : V.Term A) : 0 ≤ dg s x y := sub_nonneg.mpr (hs.mono le_sup_right)

theorem dg_anti (x : V.Term A) {y z} (h : y ≤ z) : dg s x z ≤ dg s x y := by
  rw [hs.dg_inf, hs.dg_inf]
  gcongr
  exact hs.mono (inf_le_inf_left _ h)

theorem dg_triangle (x y z : V.Term A) : dg s x z ≤ dg s x y + dg s y z := by
  calc
    _ ≤ s _ (x ⊔ (y ⊔ z)) - s _ z :=
      sub_le_sub_right (hs.mono (sup_le_sup_left le_sup_right x)) _
    _ = dg s x (y ⊔ z) + dg s y z := by unfold dg; ring
    _ ≤ _ := by gcongr; exact hs.dg_anti x le_sup_left

theorem dg_sh (x y : V.Term A) (t : ℝ) : dg s (sh x t) (sh y t) = dg s x y := by
  rw [dg, ← sh_sup, hs.on_sh, hs.on_sh, add_sub_add_right_eq_sub, dg]

/-- Grading contracts total directed gap. -/
theorem dg_grade (h : A.Same B) (x y : V.Term h.sum) :
    A.dim * dg s (proj (.fst h) x) (proj (.fst h) y) +
      B.dim * dg s (res h x) (res h y) ≤ h.sum.dim * dg s x y := by
  unfold dg
  rw [mul_sub, mul_sub, mul_sub, hs.grade, hs.grade, sub_add_sub_comm]
  have := A.dim_pos
  have := B.dim_pos
  gcongr
  · exact hs.mono (sup_le (proj_mono _ le_sup_left) (proj_mono _ le_sup_right))
  · exact hs.mono (sup_le (res_mono _ le_sup_left) (res_mono _ le_sup_right))

theorem dg_proj (h : A.Same B) (x y : V.Term h.sum) :
    A.dim * dg s (proj (.fst h) x) (proj (.fst h) y) ≤ h.sum.dim * dg s x y :=
  le_trans (le_add_of_nonneg_right (mul_nonneg B.dim_pos.le (hs.dg_nonneg ..)))
    (hs.dg_grade h x y)

theorem dg_res (h : A.Same B) (x y : V.Term h.sum) :
    B.dim * dg s (res h x) (res h y) ≤ h.sum.dim * dg s x y :=
  le_trans (le_add_of_nonneg_left (mul_nonneg A.dim_pos.le (hs.dg_nonneg ..)))
    (hs.dg_grade h x y)

end Valid

theorem dg_first_chart (x y : H A) :
    dg V.first (V.chart x) (V.chart y) = V.gap x y := by
  rw [dg, gap, sup_eq, ← chart_sum, first_projected, V.safe_first.on_chart]

theorem Safe.dg_chart (hs : Safe s) (x y : H A) :
    dg s (V.chart x) (V.chart y) ≤ V.gap x y := by
  rw [dg, gap, sup_eq, ← chart_sum, hs.on_chart]
  gcongr
  exact hs.proj_le ..

/-- Uniform tail bounds. -/
private theorem tail_zero (hT : V.Tails) (x : V.Term A) :
    ∃ c d : ℝ, ∀ (s : V.Score), Safe s → ∀ t : ℝ, 0 ≤ t →
      A.dim * dg s x (sh 0 t) ≤ c * Real.exp (-t) ∧
      A.dim * dg s 0 (sh x t) ≤ d * Real.exp (-t) := by
  induction x using grade_induction with
  | @base A x =>
    obtain ⟨c, hc⟩ := hT x (H.origin A)
    obtain ⟨d, hd⟩ := hT (H.origin A) x
    refine ⟨A.dim*c, A.dim*d, fun s hs t ht => ?_⟩
    rw [← chart_origin, sh_chart, sh_chart, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left ((hs.dg_chart ..).trans (hc t ht)) A.dim_pos.le,
      mul_le_mul_of_nonneg_left ((hs.dg_chart ..).trans (hd t ht)) A.dim_pos.le⟩
  | grade h x ih =>
    obtain ⟨c, d, k⟩ := ih
    constructor
    · refine ⟨c, d, fun s hs t ht => ?_⟩
      obtain ⟨i, j⟩ := k s hs t ht
      simpa only [← sh_proj, proj_zero] using And.intro
        ((hs.dg_proj h _ _).trans i) ((hs.dg_proj h _ _).trans j)
    · refine ⟨c, d, fun s hs t ht => ?_⟩
      obtain ⟨i, j⟩ := k s hs t ht
      simpa only [← sh_res, res_zero] using And.intro
        ((hs.dg_res h _ _).trans i) ((hs.dg_res h _ _).trans j)

theorem tail_dg (hT : V.Tails) (x y : V.Term A) :
    ∃ c : ℝ, ∀ (s : V.Score), Safe s → ∀ t : ℝ, 0 ≤ t →
      dg s x (sh y t) ≤ c * Real.exp (-(t/2)) := by
  obtain ⟨c, _, hc⟩ := tail_zero hT x
  obtain ⟨_, d, hd⟩ := tail_zero hT y
  refine ⟨(c+d)/A.dim, fun s hs t ht => ?_⟩
  rw [div_mul_eq_mul_div, add_mul, le_div_iff₀' A.dim_pos]
  have h : 0 ≤ t/2 := by positivity
  have k := hs.dg_triangle x (sh 0 (t/2)) (sh (sh y (t/2)) (t/2))
  rw [hs.dg_sh, sh_sh, add_halves] at k
  refine (mul_le_mul_of_nonneg_left k A.dim_pos.le).trans ?_
  rw [mul_add]
  exact add_le_add (hc s hs _ h).1 (hd s hs _ h).2

theorem bounded_score (hT : V.Tails) (x : V.Term A) :
    ∃ l u : ℝ, ∀ s : V.Score, Safe s → s _ x ∈ Set.Icc l u := by
  obtain ⟨c, hc⟩ := tail_dg hT x 0
  obtain ⟨d, hd⟩ := tail_dg hT 0 x
  refine ⟨-d, c, fun s hs => ?_⟩
  have i := hc s hs 0 le_rfl
  have j := hd s hs 0 le_rfl
  simp [sh_zero, dg, hs.on_zero] at i j
  refine ⟨?_, (hs.mono le_sup_left).trans i⟩
  have k := hs.mono (le_sup_left (a := 0) (b := x))
  rw [hs.on_zero] at k
  linarith

end OAI.NumberTheory.Langlands.Charts.Volume

/-!
## Score increments

For any valid score `s`, tensoring on the left by a fixed term `x` (`x` as catalyst)
and measuring the increment in `s` gives another valid score `inc x s`.

On an argument that is a projected chart:
* Grading the catalyst can only decrease the increment on average.
* For `s = V.first`, projected-chart catalysts don't change the answer.
* Hence all catalysts give a lower or equal answer compared to `V.first`
  (a general catalyst is one child in the grading of a projected chart,
  the other child still being projected).
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

/-- The increment operator on scores. -/
def inc (x : V.Term A) (s : V.Score) : V.Score :=
  fun _ y => s _ (tensor x y) - s _ x

theorem continuous_inc (x : V.Term A) : Continuous (inc x) := by
  unfold inc; fun_prop

namespace Valid

variable {s : V.Score} (hs : Valid s)
include hs

theorem inc_chart (a : H A) : inc (V.chart a) s = s := by
  funext B y
  simp only [inc]
  rw [← hs.on_act (.mulComm ..), chart_central, hs.tensor_chart, hs.on_chart,
    add_sub_cancel_right]

theorem inc_inc (x : V.Term A) (y : V.Term B) :
    inc y (inc x s) = inc (tensor x y) s := by
  funext D z
  simp only [inc]
  rw [← act_mulAssoc, hs.on_act]
  ring

theorem valid_inc (x : V.Term A) : Valid (inc x s) where
  mono h := sub_le_sub_right (hs.mono (tensor_mono le_rfl h)) _
  on_act e y := by
    have i := act_mul (.refl A) e x y
    rw [act_refl] at i
    rw [inc, inc, ← i, hs.on_act]
  on_sh y t := by rw [inc, inc, sh_tensor_right, hs.on_sh]; ring
  on_chart b := by rw [inc, hs.tensor_chart, add_sub_cancel_left]
  tensor_chart y b := by
    rw [inc, inc, ← act_mulAssoc, hs.on_act, hs.tensor_chart]; ring
  grade {B D} h y := by
    unfold inc
    let e := (Base.left A).distribute h
    have k := hs.grade _ (act e ((left x).run y))
    rw [← (left x).run_fst, ← (left x).run_res, hs.on_act, ← e.dim_eq] at k
    change (A * h.sum).dim * s _ (tensor x y) =
      (A * B).dim * s _ (tensor x (proj _ y)) + (A * D).dim * s _ (tensor x (res _ y)) at k
    apply mul_left_cancel₀ A.dim_ne_zero
    simp only [Row.dim_mul, Row.dim_sum] at k ⊢
    linear_combination k

theorem inc_grade_le (h : A.Same B) (x : V.Term h.sum) (q : D.Proj E) (b : H D) :
    A.dim * inc (proj (.fst h) x) s _ (proj q (V.chart b)) +
      B.dim * inc (res h x) s _ (proj q (V.chart b)) ≤
    h.sum.dim * inc x s _ (proj q (V.chart b)) := by
  let y := proj q (V.chart b)
  suffices k : (A * E).dim * s _ (tensor (proj (.fst h) x) y) +
      (B * E).dim * s _ (tensor (res h x) y) ≤
      (h.sum * E).dim * s _ (tensor x y) by
    unfold inc
    rw [mul_sub, mul_sub, sub_add_sub_comm, mul_sub, hs.grade h x, sub_le_sub_iff_right]
    apply (mul_le_mul_iff_left₀ E.dim_pos).mp
    simp only [y, Row.dim_mul] at k
    linear_combination k
  let e := Row.Iso.sumMul h E
  rw [e.dim_eq, ← hs.on_act e (tensor x y), hs.grade (h.mul .rfl)]
  rw [fst_tensor_projected]
  exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left
    (hs.mono (res_tensor_le h x y)) (B * E).dim_pos.le

end Valid

theorem inc_first_projected (a : H A) (p : A.Proj D) (b : H B) (q : B.Proj E) :
    inc (proj p (V.chart a)) V.first _ (proj q (V.chart b)) = V.v b q := by
  simp only [inc, first, v, vol_tensor_projected, vol_proj_chart, Row.dim_mul]
  have := D.dim_pos
  have := E.dim_pos
  field_simp
  ring

theorem safe_inc_first (x : V.Term A) : Safe (inc x V.first) where
  toValid := V.safe_first.valid_inc x
  proj_le b q := by
    obtain ⟨p, rfl⟩ := x.exists_rep
    have k := V.safe_first.inc_grade_le p.same (proj p.π (V.chart p.x)) q b
    rw [← proj_seq, inc_first_projected, inc_first_projected, ← p.factor, Row.dim_sum,
        add_mul, add_le_add_iff_left] at k
    exact le_of_mul_le_mul_left k A.dim_pos

end OAI.NumberTheory.Langlands.Charts.Volume

/-!
## Lexicographic tensor minimization

Minimize, lexicographically at projected charts, on the compact orbit closure of the
initial volume score under increments. The resulting score is tensor-additive.
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume

open Optimization.Langlands
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

open Set

/-- The set of auxiliary scores. -/
def catalysts (V : H.Volume) : Set V.Score :=
  {s | ∃ (A : Row C) (x : V.Term A), inc x V.first = s}

theorem catalysts_nonempty (V : H.Volume) : V.catalysts.Nonempty :=
  ⟨_, 1, 0, rfl⟩

theorem catalysts_safe {s} (hs : s ∈ V.catalysts) : Safe s := by
  obtain ⟨_, x, rfl⟩ := hs
  exact safe_inc_first x

@[elab_as_elim] private theorem limit_rule {P : V.Score → Prop} {s}
    (hs : s ∈ closure V.catalysts) (base : ∀ t, Safe t → P t)
    (cl : IsClosed {t | P t}) : P s :=
  cl.closure_subset_iff.mpr (fun t h => base t (catalysts_safe h)) hs

/-- All laws persist on the closure. -/
theorem safe_closure {s} (hs : s ∈ closure V.catalysts) : Safe s where
  mono h := limit_rule hs (fun _ ht => ht.mono h)
    (isClosed_le (by fun_prop) (by fun_prop))
  on_act e x := limit_rule hs (fun _ ht => ht.on_act e x)
    (isClosed_eq (by fun_prop) (by fun_prop))
  on_sh x t := limit_rule hs (fun _ ht => ht.on_sh x t)
    (isClosed_eq (by fun_prop) (by fun_prop))
  grade h x := limit_rule hs (fun _ ht => ht.grade h x)
    (isClosed_eq (by fun_prop) (by fun_prop))
  on_chart x := limit_rule hs (fun _ ht => ht.on_chart x)
    (isClosed_eq (by fun_prop) (by fun_prop))
  tensor_chart x b := limit_rule hs (fun _ ht => ht.tensor_chart x b)
    (isClosed_eq (by fun_prop) (by fun_prop))
  proj_le x p := limit_rule hs (fun _ ht => ht.proj_le x p)
    (isClosed_le (by fun_prop) (by fun_prop))

theorem inc_closure {s} (hs : s ∈ closure V.catalysts) (x : V.Term A) :
    inc x s ∈ closure V.catalysts := by
  suffices h : MapsTo (inc x) V.catalysts V.catalysts from h.closure (continuous_inc x) hs
  rintro _ ⟨_, y, rfl⟩
  exact ⟨_, _, (V.safe_first.inc_inc y x).symm⟩

theorem compact_closure (hT : V.Tails) : IsCompact (closure V.catalysts) := by
  choose l u hu using fun (A : Row C) (x : V.Term A) => bounded_score hT x
  apply (isCompact_Icc (a := l) (b := u)).closure_of_subset
  exact fun s hs => ⟨fun _ x => (hu _ x s (catalysts_safe hs)).1,
    fun _ x => (hu _ x s (catalysts_safe hs)).2⟩

/-- On a compact set choose a lex-minimum for a family of continuous tests. Here we
return only its extremality against two-point strict mixtures that improve weakly
at every test. -/
private theorem lex_extreme {X I : Type*} [TopologicalSpace X] [T2Space X]
    {k : Set X} (c : IsCompact k) (n : k.Nonempty)
    (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ x ∈ k, ∀ y ∈ k, ∀ z ∈ k, ∀ a b : ℝ, 0 < a → 0 < b →
      (∀ i, a * f i y + b * f i z ≤ (a+b) * f i x) →
      ∀ i, f i y = f i x ∧ f i z = f i x := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let : WellFoundedLT I := inferInstanceAs (WellFounded (@WellOrderingRel I))
  obtain ⟨x, hx, h⟩ := exists_lex_min c n f
    (fun i => (hf i).lowerSemicontinuous.lowerSemicontinuousOn k)
  refine ⟨x, hx, ?_⟩
  intro y hy z hz a b ha hb H i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have u := h y hy i (fun j l => (ih j l).1.symm)
    have v := h z hz i (fun j l => (ih j l).2.symm)
    specialize H i
    rw [add_mul] at H
    constructor
    · refine le_antisymm (le_of_mul_le_mul_left ?_ ha) u
      linarith [mul_le_mul_of_nonneg_left v hb.le]
    · refine le_antisymm (le_of_mul_le_mul_left ?_ hb) v
      linarith [mul_le_mul_of_nonneg_left u ha.le]

/-- Tensor minimization. -/
theorem exists_additive (hT : V.Tails) : ∃ s ∈ closure V.catalysts, Additive s := by
  let I := (D : Row C) × (E : Row C) × H D × D.Proj E
  let f (i : I) (s : V.Score) := s _ (proj i.2.2.2 (V.chart i.2.2.1))
  obtain ⟨s, hs, lex⟩ := lex_extreme (compact_closure hT) V.catalysts_nonempty.closure f
    (fun i => by unfold f; fun_prop)
  refine ⟨s, hs, ?_⟩
  have h := safe_closure hs
  suffices k : ∀ {A : Row C} (x : V.Term A), inc x s = s by
    intro A B x y
    have : inc x s _ y = s _ y := by rw [k x]
    exact sub_eq_iff_eq_add'.mp this
  intro A x
  induction x using grade_induction with
  | base a => exact h.inc_chart a
  | @grade A B l x e =>
    have step := lex _ (inc_closure hs (proj (.fst l) x)) _ (inc_closure hs (res l x))
      _ _ A.dim_pos B.dim_pos (by
        rintro ⟨D, E, a, p⟩
        have u := h.inc_grade_le l x p a
        rw [e, Row.dim_sum] at u
        exact u)
    exact ⟨(h.valid_inc _).ext h.toValid (fun a p => (step ⟨_, _, a, p⟩).1),
      (h.valid_inc _).ext h.toValid (fun a p => (step ⟨_, _, a, p⟩).2)⟩

end OAI.NumberTheory.Langlands.Charts.Volume
