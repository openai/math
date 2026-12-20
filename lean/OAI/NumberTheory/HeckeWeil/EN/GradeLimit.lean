module
public import OAI.NumberTheory.HeckeWeil.EN.Heat
public import OAI.NumberTheory.HeckeWeil.EN.Split

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter Topology AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

/-- Grading approximation at finite time. -/
def gradeApprox (x : G (A ×ₑ B)) (t : ℝ) : G A × G B :=
  let p := split (heat x t)
  (shift p.1 (-t), p.2)

lemma gradeApprox_shift (x : G (A ×ₑ B)) (t : ℝ) :
    shift (gradeApprox x t).1 t ⊗ₑ (gradeApprox x t).2 = projected (heat x t) := by
  simp [gradeApprox, projected, shift_shift]

private def remSq (x : G (A ×ₑ B)) (t : ℝ) : ℝ :=
  dist (heat x t) (projected (heat x t)) ^ 2

variable (x : G (A ×ₑ B)) {t u : ℝ}

lemma dist_heat_shift_tensor_le (ht : 0 ≤ t) (h : t ≤ u) (a : G A) (b : G B) :
    dist (heat x u) (shift a u ⊗ₑ b) ≤ dist (heat x t) (shift a t ⊗ₑ b) := by
  obtain ⟨v, hv, rfl⟩ := exists_nonneg_add_of_le h
  simpa [heat_tensor _ _ hv, shift_shift, ← heat_add _ ht hv] using
    dist_heat (heat x t) (shift a t ⊗ₑ b) v

private lemma variance (ht : 0 ≤ t) (h : t ≤ u) (a : G A) (b : G B) :
    remSq x u +
      dist ((gradeApprox x u).1 ⊗ₑ (gradeApprox x u).2) (a ⊗ₑ b) ^ 2 ≤
    dist (heat x t) (shift a t ⊗ₑ b) ^ 2 := by
  refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg (dist_heat_shift_tensor_le x ht h a b) 2)
  have e :
      dist (projected (heat x u)) (shift a u ⊗ₑ b) ^ 2 =
      dist ((gradeApprox x u).1 ⊗ₑ (gradeApprox x u).2) (a ⊗ₑ b) ^ 2 := by
    rw [← gradeApprox_shift, dist_sq_tensor, dist_shift, dist_sq_tensor]
  rw [← e]
  exact split_variance ..

/-- Cauchy estimate from the decrease of the squared distance to the split set. -/
private lemma progress (ht : 0 ≤ t) (h : t ≤ u) :
    remSq x u + dist (gradeApprox x u) (gradeApprox x t) ^ 2 ≤ remSq x t := by
  have v := variance x ht h (gradeApprox x t).1 (gradeApprox x t).2
  rw [gradeApprox_shift] at v
  refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ dist_nonneg ?_ _)) v
  rw [Prod.dist_eq]
  exact max_le (dist_left_le ..) (dist_right_le ..)

lemma tendsto_grade : Tendsto (gradeApprox x) atTop (𝓝 (grade x)) := by
  suffices h : Cauchy (map (gradeApprox x) atTop) from h.le_nhds_lim
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  let S := remSq x '' Set.Ici 0
  obtain ⟨_, ⟨t, ht, rfl⟩, hl⟩ := exists_lt_of_csInf_lt
    (show S.Nonempty from ⟨_, 0, Set.self_mem_Ici, rfl⟩)
    (show sInf S < sInf S + (ε / 2) ^ 2 by simpa using pow_pos (half_pos hε) 2)
  use Metric.ball (gradeApprox x t) (ε / 2)
  constructor
  · change ∀ᶠ u in atTop, dist (gradeApprox x u) (gradeApprox x t) < ε / 2
    filter_upwards [eventually_ge_atTop t] with u hu
    have hb : BddBelow S := ⟨0, by rintro _ ⟨v, _, rfl⟩; exact sq_nonneg _⟩
    have lk : sInf S ≤ remSq x u := csInf_le hb ⟨u, le_trans ht hu, rfl⟩
    exact (sq_lt_sq₀ dist_nonneg (half_pos hε).le).mp (by linarith [progress x ht hu])
  · intro a ha b hb
    rw [Metric.mem_ball] at ha hb
    rw [dist_comm] at hb
    exact lt_of_le_of_lt (dist_triangle a (gradeApprox x t) b) (by linarith)

lemma grade_bound (ht : 0 ≤ t) (a : G A) (b : G B) :
    dist ((grade x).1 ⊗ₑ (grade x).2) (a ⊗ₑ b) ≤ dist (heat x t) (shift a t ⊗ₑ b) := by
  refine le_of_tendsto
    ((tendsto_tensor (tendsto_grade x).fst_nhds (tendsto_grade x).snd_nhds).dist
      tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  exact le_of_sq_le_sq
    (le_trans (le_add_of_nonneg_left (show 0 ≤ remSq x u from sq_nonneg _))
      (variance x ht hu a b)) dist_nonneg

end OAI.NumberTheory.HeckeWeil.Ent
