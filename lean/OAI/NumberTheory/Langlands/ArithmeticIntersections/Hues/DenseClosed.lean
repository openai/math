module

public import OAI.ArithmeticGeometry.Langlands.RootCriterion
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Algebraic closedness from dense subfield (including positive characteristic).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open ArithmeticGeometry.Langlands.RootCriterion

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {L : Type} [NormedField L] [IsUltrametricDist L]

theorem closed_of_dense [IsAlgClosed K] [CompleteSpace L]
    (i : K →+* L) (hi : ∀ a, ‖i a‖ = ‖a‖) (hd : DenseRange i) : IsAlgClosed L := by
  obtain ⟨π,hπ,hπ'⟩ := NormedField.exists_norm_lt_one K
  refine Approx.isAlgClosed ?_ hπ' (fun n ↦ ?_)
  case refine_2 =>
    obtain ⟨b,hb⟩ := dense_bound π hπ hπ' n
    exact ⟨i b, by rw [hi]; exact hb⟩
  let I : Ideal (unitBall L) :=
    { carrier := {x | ‖x‖ ≤ ‖π‖}
      zero_mem' := norm_zero.trans_le hπ.le
      add_mem' := fun ha hb ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      smul_mem' := fun a _ hb ↦
        (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a.property).trans hb) }
  let j : unitBall K →+* unitBall L :=
    (i.comp (unitBall K).subtype).codRestrict _ (fun a ↦ (hi a).trans_le a.property)
  let f := Ideal.Quotient.mk I
  refine approx_of_quotient f Ideal.Quotient.mk_surjective (f.comp j) ?_ hπ'
    (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mp h)
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y,hy⟩ := hd.exists_dist_lt x hπ
  rw [dist_comm, dist_eq_norm_sub] at hy
  have hy' : ‖y‖ ≤ 1 := by
    rw [← hi, ← sub_add_cancel (i y) x.val]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hy.trans hπ').le x.property)
  refine ⟨⟨y,hy'⟩, ?_⟩
  exact Ideal.Quotient.eq.mpr hy.le
