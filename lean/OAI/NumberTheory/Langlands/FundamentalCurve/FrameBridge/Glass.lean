module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Framed
import OAI.NumberTheory.Langlands.Meter.Law
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Building labels from disjoint projected events

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter MeasureTheory
open scoped Ac

variable [Division] {S : Arith} {d : Type} [Fintype d] {Y : Type} [MeasurableSpace Y]

abbrev ArrayProj (A : Diagram d S.B) (Y : Type) :=
  Set Y → ∀ W, Mor (A W) (A W)

def imageRank {X X' : S.B} (f : Mor X X') : ℝ := rk (S.gen.map f).range

structure Glass (A : Diagram d S.B) (p : ArrayProj A Y) (μ : Measure Y) : Prop where
  pos : 0 < brank (A 0)
  probability : IsProbabilityMeasure μ
  natural {E} : MeasurableSet E → A.Natural A Set.univ (p E)
  idem {E} : MeasurableSet E → ∀ W, p E W ≫ₐ p E W = p E W
  disjoint {E F} : MeasurableSet E → MeasurableSet F → Disjoint E F → p E 0 ≫ₐ p F 0 = 0
  weight {E} : MeasurableSet E → imageRank (p E 0) = brank (A 0) * μ.real E

structure Displays (A : Diagram d S.B) (p : ArrayProj A Y) (μ : Measure Y)
    (m : Label (A 0) Y) : Prop where
  law : m.law = μ
  projects {E} : MeasurableSet E → A.Projects m E (p E)

theorem Displays.paints {A : Diagram d S.B} {p : ArrayProj A Y} {μ : Measure Y}
    {m : Label (A 0) Y} (h : Displays A p μ m) : A.Paints m :=
  fun _ he => ⟨_, h.projects he⟩

namespace Glass
variable {A : Diagram d S.B} {p : ArrayProj A Y} {μ : Measure Y}
variable (h : Glass A p μ) {E F : Set Y}

omit [Division] in
private theorem split {C : Ac} [Abel C] [Measured C] {X : C}
    (f : Mor X X) (hf : f ≫ₐ f = f) : Disjoint f.range f.ker := by
  rw [disjoint_iff]
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [Sb.rk_bot, Sb.rk_eq]
  have k := (len C).sb_push_add f f.range
  rw [← Mor.range_seq, hf, add_eq_left] at k
  exact k.le

private def f (p : ArrayProj A Y) (E : Set Y) := S.gen.map (p E 0)

include h

private theorem rank (he : MeasurableSet E) :
    rk (f p E).range = brank (A 0) * μ.real E := h.weight he

private theorem le (he : MeasurableSet E) (hf : MeasurableSet F) (hd : Disjoint E F) :
    (f p E).range ≤ (f p F).ker := by
  rw [Mor.range_le_ker_iff, f, f, ← AF.map_seq, h.disjoint he hf hd, AF.map_zero]

private theorem ker (he : MeasurableSet E) :
    (f p E).ker = (f p Eᶜ).range := by
  have := h.probability
  symm
  apply eq_of_le_of_rk_ge (h.le he.compl he disjoint_compl_left)
  apply le_of_eq
  apply add_right_cancel (b := rk (f p E).range)
  calc
    _ = brank (A 0) := Length.ker_add_rk _ _
    _ = _ := by
      rw [h.rank he.compl, h.rank he, measureReal_compl he, probReal_univ]
      ring

private theorem mono (he : MeasurableSet E) (hf : MeasurableSet F) (hs : E ⊆ F) :
    (f p E).range ≤ (f p F).range := by
  simpa only [h.ker hf.compl, compl_compl] using
    h.le he hf.compl (disjoint_compl_right.mono_left hs)

private theorem union_disjoint (he : MeasurableSet E) (hf : MeasurableSet F) (hd : Disjoint E F) :
    (f p (E ∪ F)).range = (f p E).range ⊔ (f p F).range := by
  have := h.probability
  have ds := split (f p E) (by rw [f, ← AF.map_seq, h.idem he])
  have k := Ranked.rk_sup_add_rk_inf (f p E).range (f p F).range
  rw [(ds.mono_right (h.le hf he hd.symm)).eq_bot, Sb.rk_bot, add_zero] at k
  symm
  apply eq_of_le_of_rk_ge (sup_le (h.mono he (he.union hf) Set.subset_union_left)
    (h.mono hf (he.union hf) Set.subset_union_right))
  rw [k, h.rank (he.union hf), h.rank he, h.rank hf, measureReal_union hd hf, mul_add]

private theorem union (he : MeasurableSet E) (hf : MeasurableSet F) :
    (f p (E ∪ F)).range = (f p E).range ⊔ (f p F).range := by
  apply le_antisymm
  · rw [show E ∪ F = E ∪ (F \ E) by grind,
      h.union_disjoint he (hf.diff he) disjoint_sdiff_self_right]
    exact sup_le_sup_left (h.mono (hf.diff he) hf Set.sdiff_subset) _
  · exact sup_le (h.mono he (he.union hf) Set.subset_union_left)
      (h.mono hf (he.union hf) Set.subset_union_right)

private theorem inter (he : MeasurableSet E) (hf : MeasurableSet F) :
    (f p (E ∩ F)).range = (f p E).range ⊓ (f p F).range := by
  have := h.probability
  apply eq_of_le_of_rk_ge (le_inf (h.mono (he.inter hf) he Set.inter_subset_left)
    (h.mono (he.inter hf) hf Set.inter_subset_right))
  have k := Ranked.rk_sup_add_rk_inf (f p E).range (f p F).range
  rw [← h.union he hf, h.rank he, h.rank hf, h.rank (he.union hf)] at k
  rw [← mul_add, ← measureReal_union_add_inter hf, mul_add, add_right_inj] at k
  rw [k, h.rank (he.inter hf)]

private theorem empty : (f p ∅).range = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [h.rank .empty, measureReal_empty, mul_zero, Sb.rk_bot]

private theorem top : (f p Set.univ).range = ⊤ := by
  have := h.probability
  apply eq_of_le_of_rk_ge le_top
  rw [h.rank .univ, probReal_univ, mul_one, Sb.rk_top]
  exact le_rfl

theorem displays : ∃ m, Displays A p μ m := by
  have := h.probability
  let m : Label (A 0) Y := Meter.ofCell (fun E => (f p E).range)
    (ENNReal.ofReal (brank (A 0)) • μ)
    h.empty h.top (fun he hf => h.inter he hf) (fun he hf => h.union he hf)
    (fun he => by
      rw [Measure.smul_apply, smul_eq_mul, Sb.rk_bot, sub_zero,
        h.rank he, ENNReal.ofReal_mul h.pos.le, ofReal_measureReal (measure_ne_top _ _)])
  refine ⟨m, ?_, ?_⟩
  · unfold m
    rw [Meter.law, Meter.measure_ofCell, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
      smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h.pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  intro E he
  refine ⟨h.natural he, h.idem he, ?_, ?_⟩
  · unfold m
    rw [Meter.cell_ofCell he]
    rfl
  unfold m
  rw [Meter.cell_ofCell he.compl]
  exact h.ker he

end Glass

omit [Division] in
theorem imageRank_zero {X X' : S.B} {f : Mor X X'} : imageRank f = 0 ↔ f = 0 :=
  (len_faithful S.G).rk_eq_zero.trans S.faithful_gen.map_eq_zero

omit [Division] in
theorem rk_label {X : S.B} (m : Label X Y) {E} (he : MeasurableSet E) :
    rk (m.cell E) = brank X * m.law.real E := by
  have h := m.measureReal_eq_mul_law E
  rw [m.measureReal_apply he, Sb.rk_top, Sb.rk_bot, sub_zero, sub_zero] at h
  exact h

variable {A : Diagram d S.B} {m : Label (A 0) Y} {f g : ∀ W, Mor (A W) (A W)} {E F : Set Y}

theorem projects_rank (he : MeasurableSet E) (p : A.Projects m E f) :
    imageRank (f 0) = brank (A 0) * m.law.real E := by
  rw [imageRank, p.range, rk_label m he]

theorem projects_rank_seq (he : MeasurableSet E) (hf : MeasurableSet F)
    (p : A.Projects m E f) (q : A.Projects m F g) :
    imageRank (f 0 ≫ₐ g 0) = brank (A 0) * m.law.real (E ∩ F) := by
  rw [imageRank, AF.map_seq, Mor.range_seq, p.range]
  have h := (len S.G).sb_push_add (S.gen.map (g 0)) (m.cell E)
  rw [q.ker, ← m.cell_inter he hf.compl] at h
  simp only [← Sb.rk_eq] at h
  rw [rk_label m (he.inter hf.compl), rk_label m he,
    ← measureReal_inter_add_sdiff hf (s := E)] at h
  exact add_right_cancel (h.trans (mul_add ..))

theorem projects_disjoint (he : MeasurableSet E) (hf : MeasurableSet F) (hd : Disjoint E F)
    (p : A.Projects m E f) (q : A.Projects m F g) :
    f 0 ≫ₐ g 0 = 0 := by
  rw [← imageRank_zero, projects_rank_seq he hf p q,
    Set.disjoint_iff_inter_eq_empty.mp hd, measureReal_empty, mul_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
