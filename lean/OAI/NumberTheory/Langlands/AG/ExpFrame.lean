module

public import OAI.NumberTheory.Langlands.AG.Exp
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.Rep

/-!
# Uniform expansion in the cap formula
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space Filter

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable [BMLaws (Space k)] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable [CycleAPI k] [OpDetectAPI k]
variable {X : Space k}

/-- On each input cycle, cap via a finite truncation uniformly. -/
lemma cap_truncate [Good X] (x : CH X) : ∀ᶠ d in atTop, ∀ a : A X,
    A.cap (𝟙 X) (∑ i ∈ Finset.range d, a.part i) x = A.cap (𝟙 X) a x := by
  have s := GradeLaw.split X
  induction x using s.inductionOn with
  | add x y hx hy =>
    exact (hx.and hy).mono fun _ h a => by rw [map_add, map_add, h.1, h.2]
  | homog n x hx =>
    refine (eventually_gt_atTop n.toNat).mono ?_
    intro d hd a
    let f (i : ℤ) := A.cap (𝟙 X) (a.part i) x
    obtain ⟨b, hb⟩ := s.finite_sum_part s (A.cap (𝟙 X) a) x
    let r := (Finset.range d).image ((↑) : ℕ → ℤ)
    rw [map_sum, LinearMap.sum_apply]
    calc
      ∑ i ∈ Finset.range d, f i = ∑ i ∈ r, f i := (Finset.sum_image (by simp)).symm
      _ = ∑ i ∈ r ∪ b, f i := by
        refine Finset.sum_subset Finset.subset_union_left ?_
        intro i _ hi
        have e := a.part_degree (.id X) i
        unfold f
        by_cases h : i < 0
        · rw [OpDetectAPI.neg e h, map_zero]; rfl
        have hn : n < i := by
          by_contra hle
          exact hi (Finset.mem_image.mpr ⟨i.toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        have hcap := e.cap (𝟙 X) hx
        rw [grade_eq_bot (fun y => by have := iDim_nonneg y; omega), Submodule.mem_bot] at hcap
        exact hcap
      _ = _ := by
        convert hb (r ∪ b) Finset.subset_union_right using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold f
        rw [A.cap_id, Op.eval, Op.part_act _ (.id X)]
        rfl

variable [ChowCharge k] [Orientation k] [ChowModelAPI k] [LineChargeAPI k]

lemma rr_line_exp (X : Space k) [QP X] : ∀ᶠ d in atTop, ∀ L : QC.Line X,
    A.cap (𝟙 X) (∑ i ∈ Finset.range d, (i.factorial : ℚ)⁻¹ • c1 L ^ i) (rrClass X) =
      G.rr X (G.cl _ L.sheaf) :=
  (cap_truncate (rrClass X)).mono fun _ h L => by
    simpa only [lineCharge_part, rr_line, A.cap_id] using h (lineCharge L)

end OAI.NumberTheory.Langlands.AG
