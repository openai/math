module

public import OAI.NumberTheory.Langlands.CellFrame.FramePoint
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankedScoreGrid
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Score-space calculations in a finite frame

A cell frame gives isometric Euclidean coordinates, ignoring zero-rank cells.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.CellFrame

open MeasureTheory Finset

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {ι κ : Type*} (A : CellFrame L ι)

theorem rk_eq_sum_cell (s : Finset ι) :
    rk (A s) = ∑ i ∈ s, rk (A.cell i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have : ({i} : Set ι) ∩ s = ∅ := by ext; simp [hi]
    rw [sum_insert hi, ← ih, coe_insert, Set.insert_eq, union, cell, ← rk_sup_add_rk_inf,
      ← inter, this, empty, rk_bot, add_zero]

section
variable [Fintype ι]

theorem sum_rk_cell : ∑ i, rk (A.cell i) = rk (⊤ : L) := by simp [← rk_eq_sum_cell]

theorem sum_push [Fintype κ] (p : ι → κ) (f : κ → ℝ) :
    ∑ k, rk ((A.push p).cell k) * f k = ∑ i, rk (A.cell i) * f (p i) := by
  classical
  calc
    _ = ∑ k, ∑ i ∈ Finset.univ.filter (fun i => p i = k), rk (A.cell i) * f (p i) := by
      refine sum_congr rfl fun k _ => ?_
      have : p ⁻¹' {k} = (Finset.univ.filter (fun i => p i = k) : Finset ι) := by ext; simp
      rw [cell, push_apply, this, rk_eq_sum_cell, sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by simp [sum_filter]; rw [sum_comm]; simp

private theorem aux_grid :
    ∃ (_ : Preorder ι) (_ : MeasurableSpace ι) (G : Grid ι L),
      (∀ f, G.Realizes (A.point f).toScore f) ∧
      ∀ f : ι → ℝ, ∫ i, f i ∂G.law = ∑ i, rk (A.cell i) * f i := by
  classical
  let : Preorder ι :=
    { le := Eq
      le_refl := Eq.refl
      le_trans := fun _ _ _ => Eq.trans }
  let : MeasurableSpace ι := ⊤
  have hs : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let μ := ∑ i : ι, ENNReal.ofReal (rk (A.cell i)) • Measure.dirac i
  have ev (s : Finset ι) : μ s = ENNReal.ofReal (rk (A s)) := by
    rw [Measure.finsetSum_apply, rk_eq_sum_cell, ENNReal.ofReal_sum_of_nonneg (fun _ _ => rk_nonneg _)]
    rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ s)]
    · exact sum_congr (by ext; simp) fun i hi => by simp [hi]
    · intro i _ h
      by_contra hi
      exact h (by simp [hi])
  have fin : IsFiniteMeasure μ := ⟨by rw [← coe_univ, ev]; exact ENNReal.ofReal_lt_top⟩
  have rank (s : Set ι) : rk (A s) = μ.real s := by
    rw [← Set.coe_toFinset s, measureReal_def, ev, ENNReal.toReal_ofReal (rk_nonneg _)]
  let G : Grid ι L :=
    { law := μ
      finiteLaw := fin
      cut := A
      cut_union := fun _ _ => A.union _ _
      cut_inter := fun _ _ => A.inter _ _
      cut_univ := A.univ
      rk_cut := fun _ => rank _
      cut_invalid := fun h =>
        (h ⟨trivial, fun x y (h : x = y) hx => h ▸ hx⟩).elim }
  refine ⟨_,_,G, fun f => ⟨measurable_of_finite _,?_,fun _ => rfl⟩, fun f => ?_⟩
  · rintro a b (h : a = b); exact h ▸ le_rfl
  · rw [integral_fintype .of_finite]
    exact sum_congr rfl fun i _ => by rw [cell, rank]; rfl

theorem pair_point (f g : ι → ℝ) :
    (A.point f).pair (A.point g) = ∑ i, rk (A.cell i) * (f i * g i) := by
  obtain ⟨_,_,_,r,w⟩ := aux_grid A
  rw [(r _).pair (r _), w]

theorem dist_sq_point (f g : ι → ℝ) :
    dist (A.point f) (A.point g) ^ 2 = ∑ i, rk (A.cell i) * (f i - g i)^2 := by
  obtain ⟨_,_,_,r,w⟩ := aux_grid A
  rw [Score2.dist_eq, (r _).d2 (r _), Real.sq_sqrt, w]
  exact integral_nonneg fun _ => sq_nonneg _

theorem mean_point (f : ι → ℝ) :
    (A.point f).mean = ∑ i, rk (A.cell i) * f i := by
  obtain ⟨_,_,_,r,w⟩ := aux_grid A
  rw [(r _).mean,w]

theorem point_eq_iff (f g : ι → ℝ) :
    A.point f = A.point g ↔ ∀ i, rk (A.cell i) ≠ 0 → f i = g i := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_point,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_nonneg (rk_nonneg _) (sq_nonneg _))]
  simp [sub_eq_zero, or_iff_not_imp_left]

end

variable [Finite ι]

@[simp] theorem point_const (t : ℝ) :
    A.point (fun _ => t) = Score2.constant t := by
  let := Fintype.ofFinite ι
  obtain ⟨_,_,G,r,_⟩ := aux_grid A
  exact Score2.toScore_injective <| ((r _).eq_iff (G.realizes_constant t)).mpr Filter.EventuallyEq.rfl

@[simp] theorem point_zero : A.point 0 = 0 := point_const _ 0

theorem point_add (f g : ι → ℝ) :
    A.point (f + g) = A.point f + A.point g := by
  let := Fintype.ofFinite ι
  obtain ⟨_,_,_,r,_⟩ := aux_grid A
  exact Score2.toScore_injective <|
    ((r _).eq_iff ((r f).add (r g))).mpr Filter.EventuallyEq.rfl

theorem point_sup (f g : ι → ℝ) :
    A.point (f ⊔ g) = A.point f ⊔ A.point g := by
  let := Fintype.ofFinite ι
  obtain ⟨_,_,_,r,_⟩ := aux_grid A
  exact Score2.toScore_injective <|
    ((r _).eq_iff ((r f).sup (r g))).mpr Filter.EventuallyEq.rfl

theorem point_inf (f g : ι → ℝ) :
    A.point (f ⊓ g) = A.point f ⊓ A.point g := by
  let := Fintype.ofFinite ι
  obtain ⟨_,_,_,r,_⟩ := aux_grid A
  exact Score2.toScore_injective <|
    ((r _).eq_iff ((r f).inf (r g))).mpr Filter.EventuallyEq.rfl

theorem point_scale (f : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    A.point (t • f) = (A.point f).scale t := by
  let := Fintype.ofFinite ι
  obtain ⟨_,_,_,r,_⟩ := aux_grid A
  exact Score2.toScore_injective <|
    ((r _).eq_iff ((r f).scale ht)).mpr Filter.EventuallyEq.rfl

theorem point_addConst (f : ι → ℝ) (t : ℝ) :
    A.point (fun i => f i + t) = (A.point f).addConst t := by
  let := Fintype.ofFinite ι
  obtain ⟨_,_,_,r,_⟩ := aux_grid A
  exact Score2.toScore_injective <|
    ((r _).eq_iff ((r f).addConst t)).mpr Filter.EventuallyEq.rfl

theorem point_mono : Monotone A.point := fun f g h => sup_eq_right.mp <| by
  rw [← point_sup, sup_eq_right.mpr h]

open Set

/-- A score whose levels lie in the range of a frame has cell scores. -/
theorem exists_point (F : Score2 L) (h : ∀ t, F.ge t ∈ Set.range A) :
    ∃ f, A.point f = F := by
  classical
  have hf : F.FiniteStep := (finite_range ⇑A).subset (range_subset_iff.mpr h)
  obtain ⟨a,b,ha,hb⟩ := hf.bounded
  let S (i) := {t | A.cell i ≤ F.ge t}
  have sne i : (S i).Nonempty := by
    refine ⟨a, le_trans ?_ (ha a)⟩
    simp [Score.ge_constant]
  refine ⟨fun i => sSup (S i), Score2.toScore_injective <| Score.ext <| funext fun t => ?_⟩
  rw [ge_point]
  apply le_antisymm
  · rw [← Set.Finite.coe_toFinset (Set.toFinite {i | t ≤ sSup (S i)}), ← sup_cell]
    refine Finset.sup_le fun i hi => ?_
    have hit : t ≤ sSup (S i) := by simpa using hi
    rw [F.ge_eq]
    refine le_iInf₂ fun s hs => ?_
    obtain ⟨u,hu,hsu⟩ := exists_lt_of_lt_csSup (sne i) (hs.trans_le hit)
    exact le_trans hu (F.ge_antitone hsu.le)
  · obtain ⟨s,hs⟩ := h t
    rw [← hs, ← (Set.toFinite s).coe_toFinset, ← sup_cell]
    refine Finset.sup_le fun i hi => ?_
    by_cases hi0 : A.cell i = ⊥
    · exact hi0.trans_le bot_le
    refine cell_le A (show t ≤ sSup (S i) from le_csSup ?_ ?_)
    · refine ⟨b,fun u hu => ?_⟩
      by_contra hlu
      apply hi0
      exact bot_unique <| by simpa [Score.ge_constant,hlu] using le_trans hu (hb u)
    · exact le_trans (A.cell_le (by simpa using hi)) hs.le

end OAI.NumberTheory.Langlands.CellFrame
