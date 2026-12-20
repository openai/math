module

public import OAI.NumberTheory.BSD.RADCOM.C02.Box
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.QBox

variable {A E : Type} [Fintype A] [Fintype E]
local notation "U" => A × E
local notation "Mat" => Matrix U U ℚ
open scoped Matrix

@[instance_reducible]
def square (m : Mat) (s : U → ℝ) : QBox A E where
  C := U
  s := s
  col c a i := m (a,i) c

variable [DecidableEq (A × E)]

/-- Criterion to lift a column to the square basis. Any index with nonzero
coordinate could be exchanged for that column. -/
private theorem of_exchange (m : Mat) (s : U → ℝ) (h : m.det ≠ 0) (v : A → E → ℚ)
    (r : ℝ)
    (hs : ∀ c, (m.updateCol c (Function.uncurry v)).det ≠ 0 → r ≤ s c) :
    (square m s).Has v r := by
  let w := Function.uncurry v
  let b := m⁻¹ *ᵥ w
  have hw : w = m *ᵥ b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  have hv (u : U) : w u = ∑ c, b c * m u c := by
    conv_lhs => rw [hw]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  refine ⟨b, fun c hc => hs c ?_, fun a i => hv (a,i)⟩
  change (m.updateCol c w).det ≠ 0
  rw [funext hv]
  simp only [← smul_eq_mul, Matrix.det_updateCol_sum]
  exact mul_ne_zero hc h

theorem good_square (m : Mat) (s : U → ℝ) (h : m.det ≠ 0) :
    (square m s).Good := by
  obtain ⟨r, hr⟩ := (Set.finite_range s).bddBelow
  exact ⟨r, fun v => of_exchange _ _ h _ _ (fun c _ => hr (Set.mem_range_self c))⟩

theorem Good.square {x : QBox A E} (hx : x.Good) :
    ∃ (m : Mat) (s : U → ℝ), m.det ≠ 0 ∧ x ≤ square m s ∧ square m s ≤ x := by
  obtain ⟨r, hr⟩ := hx
  let score : Option x.C → ℝ
    | none => r
    | some c => x.s c
  let Adm := {f : U → Option x.C //
    ∃ m : Mat, m.det ≠ 0 ∧ QBox.square m (score ∘ f) ≤ x}
  have : Nonempty Adm :=
    ⟨⟨fun _ => none, 1, by simp, le_of_columns fun _ => hr _⟩⟩
  obtain ⟨⟨f,m,hdet,hle⟩, hf⟩ :=
    Finite.exists_max (fun f : Adm => ∑ c, score (f.val c))
  refine ⟨m, score ∘ f, hdet, le_of_columns fun d =>
    of_exchange _ _ hdet _ _ ?_, hle⟩
  intro c hc
  by_contra! ht
  let g := Function.update f c (some d)
  have hnew : QBox.square (m.updateCol c (Function.uncurry (x.col d))) (score ∘ g) ≤ x := by
    refine le_of_columns ?_
    intro i
    by_cases hic : i = c
    · subst i
      simpa [QBox.square, g, score] using x.column d
    · simpa [QBox.square, g, hic] using column_le hle i
  have lt : (∑ i, score (f i)) < ∑ i, score (g i) := by
    have htc : score (f c) < score (g c) := by simpa [g] using ht
    refine Finset.sum_lt_sum ?_ ⟨c, by simp, htc⟩
    intro i _
    by_cases h : i = c
    · subst i; exact htc.le
    · simp [g, h]
  exact lt.not_ge (hf ⟨_,_,hc,hnew⟩)

end OAI.NumberTheory.BSD.RADCOM.QBox
