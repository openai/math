module

import OAI.MathematicalPhysics.NewtonianGravity.Mass.Collision
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Normal
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Small
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic

public import OAI.MathematicalPhysics.NewtonianGravity.VolumeSpec

/-!
# Basic results on ends in volume — assembly
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open MeasureTheory Set

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι} {l : Level d}

namespace Mass.Pos

private lemma null_collision_binary (hm : m.Pos) (hn : Fintype.card ι = 2)
    (s : Side) (E : ℝ) (J : Biv d) (hj : J ≠ 0) :
    m.vol (.joint E J) {z | m.Collision s z} = 0 := by
  rw [← compl_compl {z | m.Collision s z}, ← mem_ae_iff]
  filter_upwards [m.ae_mem_locus (.joint E J)] with z hz
  obtain ⟨ho, hc, -, rfl, -⟩ := m.mem_locus_joint.mp hz
  exact fun he => he.2.1 (hm.binary_normal hn ho hc hj s).2.1

private lemma null_collision (hm : m.Pos) (hn : 2 ≤ Fintype.card ι)
    (hd : d = 2 ∨ d = 3) (hl : m.Admissible l) (s : Side) :
    m.vol l {z | m.Collision s z} = 0 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases h : 3 ≤ Fintype.card ι
  · exact hm.vol_eq_zero hd l (m.measurableSet_collision s)
      (fun w z _ => m.collision_galilean s w z)
      (null_collision_joint hm h hd s)
  · have hn2 : Fintype.card ι = 2 := by omega
    refine hm.vol_eq_zero_of_ne hd l (m.measurableSet_collision s)
      (fun w z _ => m.collision_galilean s w z)
      ?_ (null_collision_binary hm hn2 s)
    rintro E rfl
    rcases hl with h3 | ⟨hne, _⟩
    · exact h h3
    · exact hne rfl

private lemma assemble (hm : m.Pos) (hn : 2 ≤ Fintype.card ι)
    (hd : d = 2 ∨ d = 3) (hl : m.Admissible l) :
    EndsVolumeAt m l := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hc : ∀ᵐ z ∂m.vol l, ∀ s, ¬m.Collision s z := by
    rw [ae_all_iff]
    intro s
    rw [ae_iff]
    simp only [not_not]
    exact null_collision hm hn hd hl s
  have ha (h : Fintype.card ι ≤ 3) : ∀ᵐ z ∂m.vol l, ∀ s, m.Normal s z := by
    filter_upwards [m.ae_mem_locus l, hc] with z hz hc s
    exact (hm.normal_or_collision h hz.2 s).resolve_right (hc s)
  have hf (h : Fintype.card ι ≤ 3) :
      m.vol l {z | ∀ s, m.Normal s z} = m.vol l univ :=
    measure_congr ((ha h).mono fun z hz => propext ⟨fun _ => trivial, fun _ => hz⟩)
  have hi (h : 4 ≤ Fintype.card ι) :
      m.vol l (interior {z | ∀ s, m.Normal s z}) = ⊤ := by
    refine top_unique ((hm.infinite_interior_escape (by omega) hd l).ge.trans
      (measure_mono (interior_mono ?_)))
    intro z hz s
    cases s with
    | future => exact hz.1
    | past => exact hz.2 h
  have hinf (h : 3 ≤ Fintype.card ι) :
      m.vol l {z | ∀ s, m.Normal s z} = ⊤ := by
    by_cases h4 : 4 ≤ Fintype.card ι
    · exact top_unique ((hi h4).ge.trans (measure_mono interior_subset))
    · rw [hf (by omega)]
      exact top_unique ((hm.infinite_interior_escape h hd l).ge.trans
        (measure_mono (subset_univ _)))
  refine ⟨hc, ha, ?_, hinf, hi⟩
  by_cases h : 3 ≤ Fintype.card ι
  · rw [hinf h]
    exact bot_lt_top
  · rw [hf (by omega)]
    obtain ⟨z, hz⟩ := hm.binary_nonempty (by omega) hd hl
    exact hm.vol_pos hz Filter.univ_mem

end Mass.Pos

public theorem endsVolume : EndsVolume := fun hn hd hm hl => hm.assemble hn hd hl

public theorem Mass.Pos.volume_collision_eq_zero (hm : m.Pos)
    (hn : 2 ≤ Fintype.card ι) (hd : 2 ≤ d) (s : Side) :
    volume {z : Phase ι d | m.Collision s z} = 0 := by
  have h : m.vol (.lab : Level d) {z | m.Collision s z} = 0 := by
    by_cases h4 : 4 ≤ d
    · exact hm.null_collision_lab_high hn h4 s
    · exact hm.null_collision hn (by omega) (by trivial) s
  rw [m.vol_lab (by omega), Measure.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (hm.scaling_pos d).ne'

end OAI.MathematicalPhysics.NewtonianGravity
