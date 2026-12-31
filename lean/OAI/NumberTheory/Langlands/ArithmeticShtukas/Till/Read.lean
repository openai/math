module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Climate
public import OAI.NumberTheory.Langlands.IsCharge
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.TotallyBounded
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Reading complex coordinates and correcting sign
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open Stitch Topology

variable {G W D : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Both coordinates can be read using weights booked at allowance `K`. -/
def Reads (s : Climate G W) (K : Set W) (fee : W →ₗ[ℝ] (D → ℝ)) (q : D → ℂ) : Prop :=
  (∃ w, s.Booked w K ∧ ∀ v, fee w v = (q v).re) ∧
  (∃ w, s.Booked w K ∧ ∀ v, fee w v = (q v).im)

theorem reserve [LocallyCompactSpace G] [CompleteSpace W] (s : Climate G W)
    (w v : W) : ∃ K : Set W, IsCompact K ∧ s.Booked w K ∧ s.Booked v K := by
  obtain ⟨U,hU,h⟩ := exists_compact_mem_nhds (1 : G)
  have cp (w) : IsCompact (s.averages U w) := by
    rw [Climate.averages, closedConvexHull_eq_closure_convexHull]
    have h := totallyBounded_convexHull.mpr (hU.image (s.continuous w)).totallyBounded
    exact h.closure.isCompact_of_isClosed isClosed_closure
  exact ⟨_,(cp w).union (cp v),⟨U,h,Set.subset_union_left⟩,⟨U,h,Set.subset_union_right⟩⟩

variable {s : Climate G W} {K : Set W} {fee : W →ₗ[ℝ] (D → ℝ)} {q : D → ℂ}

/-- Convert an indicator pattern in a complex reading to a wage gap
on the color slot. `reach` is provided by burst on that slot plus
the wage copy property on pin identifications. -/
theorem Reads.color {I : Type} (read : Reads s K fee q) (p : I → Prop) [DecidablePred p]
    {C : TriCat.{0}}
    (f : I → W → C → ℝ)
    (charge : ∀ i w, IsCharge (f i w))
    (X : C) (k : ℂ) (hne : k ≠ 0)
    (reach : ∀ i, ∃ Y, (∀ w, f i w X = fee w Y) ∧ q Y = if p i then k else 0) :
    ∃ w, s.Booked w K ∧ ∃ Z c, 0 < c ∧
      ∀ i j, p i → ¬p j → c ≤ f i w Z - f j w Z := by
  obtain ⟨w,b,h,r,e,d⟩ :
      ∃ w, s.Booked w K ∧ ∃ h : ℂ → ℝ, h k ≠ 0 ∧ h 0 = 0 ∧ ∀ v, fee w v = h (q v) := by
    by_cases a : k.re = 0
    · obtain ⟨w,b,d⟩ := read.2
      exact ⟨w,b,Complex.im,(hne <| Complex.ext a ·),rfl,d⟩
    · obtain ⟨w,b,d⟩ := read.1
      exact ⟨w,b,Complex.re,a,rfl,d⟩
  refine ⟨w,b,?_⟩
  have atX (i) : f i w X = h (if p i then k else 0) := by
    obtain ⟨Y,y,t⟩ := reach i
    rw [y,d,t]
  rcases r.lt_or_gt with neg|pos
  · obtain ⟨Z,z⟩ := C.exists_susp X
    refine ⟨Z,-h k,neg_pos.mpr neg,fun i j hi hj => ?_⟩
    rw [(charge i w).susp z,(charge j w).susp z,atX,atX,ite_eq_left hi,ite_eq_right hj,e,neg_zero,sub_zero]
  · refine ⟨X,h k,pos,fun i j hi hj => ?_⟩
    rw [atX,atX,ite_eq_left hi,ite_eq_right hj,e,sub_zero]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
