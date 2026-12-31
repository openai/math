module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Radix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Stamp

/-!
# Stamped coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open Filter MeasureTheory Reading Classical
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {I : Type} [Finite I]
local notation "R" => AinfC p

structure Plan (p : ℕ) [Fact p.Prime] (I X : Type) [Finite I] extends Stamp p I where
  y : I → X → ℤ
  B : I → ℕ
  pos (i) : B i ≠ 0
  boxed (i) : Boxed (p^m * B i) (y i)

namespace Plan

variable (P : Plan p I X)

def mat : (X → R) →ₗ[R] (I → R) :=
  LinearMap.pi (fun i => combine p (fun x => P.y i x))

def mark : Reading p X := P.read.comap P.mat

lemma valid_mark : P.mark.Valid := P.valid.comap _

def row (i) := amount p P.m (P.y i)

lemma comap_column (k i) : (column p k i).comap P.mat = amount p k (P.y i) := by
  apply Reading.ext
  · funext; ext; rw [comap_ball,Submodule.mem_comap,mem_column]; rfl
  rfl

def base (C : Capacity p (X → R)) : ℝ≥0∞ :=
  ⨅ i, ⨅ k, C.depth (amount p k (P.y i))

lemma le_mapped (C : Capacity p (X → R)) (k i) :
    P.base C ≤ (C.map P.mat).depth (column p k i) := by
  rw [Capacity.depth_map,comap_column]
  unfold base
  exact iInf_le_of_le i (iInf_le _ k)

lemma le_mark (C : Capacity p (X → R)) : P.base C ≤ C.depth P.mark := by
  rw [mark,← Capacity.depth_map]
  by_contra! h
  obtain ⟨d,-,hd,h'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have b : (C.map P.mat).Baseline d :=
    fun k i => h'.le.trans (P.le_mapped C k i)
  exact hd.not_ge (b.le_depth P.valid)

lemma cost (C : Capacity p (X → R)) (d : ℝ) {g j : ℝ≥0∞}
    (hg : g ≤ P.base C) (hj : j ≤ C.depth P.mark) (h : g ≤ j)
    (hs : ENNReal.ofReal d - g ≤ ENNReal.ofReal (Real.log p) ∨ j = g) :
    C (balls P.row (fun _ => d)) ≤
      P.r * (ENNReal.ofReal d - g) + P.n * (ENNReal.ofReal d - j) := by
  rw [mark,← Capacity.depth_map] at hj
  have r := P.grid_cost _ d (fun k i => hg.trans (P.le_mapped C k i)) hj h hs
  simp only [Capacity.map_apply,Stamp.grid,balls,Submodule.comap_iInf,
    ← comap_ball,comap_column] at r
  exact r

/-- Total residual rate. -/
def fee : ℝ≥0∞ := P.r + ∑ᶠ i, ENNReal.ofReal (rate p (P.B i))

omit [Finite X] in
lemma fee_finite : P.fee ≠ ∞ := by
  let _ := Fintype.ofFinite I
  simp [fee,finsum_eq_sum_of_fintype]

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
