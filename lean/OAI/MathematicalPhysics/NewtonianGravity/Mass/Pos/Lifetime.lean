module

import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Small

public import OAI.MathematicalPhysics.NewtonianGravity.Admissible

/-!
# Lifetimes in Liouville volume and exceptional levels
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

lemma ae_life_ne {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}
    (hm : m.Pos) (l : Level d) (s : Side) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    ∀ᵐ z ∂m.vol l, (m.vf d).life s z ≠ a := by
  rw [ae_iff]
  refine measure_mono_null ?_ (hm.life_null l (measure_singleton a.toReal) s)
  intro z hz
  have he : (m.vf d).life s z = a := not_not.mp hz
  exact ⟨he ▸ ha, congrArg ENNReal.toReal he⟩

lemma locus_binary_zero {ι : Type} [Fintype ι] {m : Mass ι}
    (hm : m.Pos) (h : Fintype.card ι = 2) (e : ℝ) :
    m.locus (d := 3) (.joint e 0) = ∅ := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  obtain ⟨ho, hc, -, hJ, hs⟩ := m.mem_locus_joint.mp hz
  let x := z.1 j - z.1 i
  have hx : x ≠ 0 := sub_ne_zero.mpr (fun he => hij.symm (ho he))
  obtain ⟨w, hw⟩ := hs (0, 0, x)
  rw [m.fderiv_trunk_apply ho] at hw
  obtain ⟨hw, hd⟩ := Prod.mk.inj hw
  obtain ⟨-, hd⟩ := Prod.mk.inj hd
  have hv := (hm.com_eq_zero.mp hc).2
  have hv' := (hm.com_eq_zero.mp hw).2
  rw [hm.J_binary h hij _ hv] at hJ
  apply (real_inner_self_pos.mpr hx).ne'
  conv_lhs => rhs; rw [← hd]
  rw [m.fderiv_J_apply, hm.form_binary h hij, hm.form_binary h hij, hv, hv']
  simp only [map_zero, smul_zero, add_zero]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_wedge_left,
    mul_zero, add_zero, inner_wedge_cycle, wedge_swap, inner_neg_right, mul_neg,
    ← real_inner_smul_right, hJ, inner_zero_right, neg_zero]

lemma admissible_or_exception {ι : Type} [Fintype ι] {m : Mass ι}
    (hm : m.Pos) (hn : 2 ≤ Fintype.card ι) {d : ℕ} (hd : d = 2 ∨ d = 3)
    {l : Level d} (h : (m.locus l).Nonempty) :
    m.Admissible l ∨ Fintype.card ι = 2 ∧ d = 2 ∧ ∃ e, l = .joint e 0 := by
  cases l with
  | joint e j =>
    by_cases h3 : 3 ≤ Fintype.card ι
    · exact .inl (.inl h3)
    by_cases hj : j ≠ 0
    · exact .inl (.inr ⟨hj, h⟩)
    have hn2 : Fintype.card ι = 2 := by omega
    obtain rfl : j = 0 := not_not.mp hj
    rcases hd with rfl | rfl
    · exact .inr ⟨hn2, rfl, e, rfl⟩
    · exact False.elim (h.ne_empty (hm.locus_binary_zero hn2 e))
  | _ => exact .inl trivial

end OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos
