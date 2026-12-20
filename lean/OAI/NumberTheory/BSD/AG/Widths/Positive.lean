module

public import OAI.NumberTheory.BSD.AG.Widths.Level
public import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Positivity and width pullbacks
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

lemma Axis.sq_nonneg (i : Axis) : 0 ≤ i.sq := outer_nonneg _

lemma Axis.sq_PD (i : Axis) : i.sq.PD {i} := by
  rw [i.sq_eq]
  exact .single zero_lt_one

lemma pullW_nonneg (A : Width) (h : 0 ≤ W) : 0 ≤ pullW A W := conj_nonneg h A

lemma pullW_mono (A : Width) : Monotone (pullW A) := fun _ _ h => conj_le_conj h A

lemma FMat.PSD.pullW (h : W.PSD) (A : Width) : (pullW A W).PSD := h.conj A

lemma FMat.PD.pullW (h : W.PD I) (ha : A.On I J) (hba : B * A = projW J) :
    (pullW A W).PD J :=
  h.conj_of_left_inverse ha hba

lemma FMat.PD.pullW_lev (h : W.PD J) {q : ℚ} (hq : q ≠ 0) :
    (BSD.pullW (lev J q) W).PD J :=
  h.pullW In.lev (lev_inv_mul J hq)

lemma FMat.PD.pullW_graph (h : W.PD J) (f : Axis → Axis) :
    (BSD.pullW (graphW J f) W).PD (J.image f) := by
  have ex (i : Axis) : ∃ j, i ∈ J.image f → j ∈ J ∧ f j = i := by
    by_cases hi : i ∈ J.image f
    · exact (Finset.mem_image.mp hi).imp fun _ e _ => e
    · exact ⟨i, fun he => (hi he).elim⟩
  choose g hg using ex
  apply h.pullW (B := graphW (J.image f) g) ⟨.graph, graphW_cols J f⟩
  ext1 i j
  rw [graph_mul_apply, graph_apply, proj_apply]
  by_cases hi : i ∈ J.image f
  · rw [ite_eq_left hi]
    simp only [(hg i hi).1, (hg i hi).2, hi]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1)]

end OAI.NumberTheory.BSD
