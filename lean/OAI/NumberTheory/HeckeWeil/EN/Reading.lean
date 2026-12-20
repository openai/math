module
public import OAI.NumberTheory.HeckeWeil.EN.Grading
public import OAI.NumberTheory.HeckeWeil.EN.Tensor

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter AR

variable {s : Scale} {G : Geo s} {A B : Reg s}
variable {t : ℝ}

section
variable (G) (A B)

@[simp] lemma reading_zero : reading G A B 0 = 0 := by simp [reading]

lemma dist_reading (t u : ℝ) :
    dist (reading G A B t) (reading G A B u) = |t - u| * Real.sqrt A.rate := by
  simp [reading, dist_anchor, G.rate_eq, mul_comm]

lemma size_reading (t : ℝ) :
    size (reading G A B t) = |t| * Real.sqrt A.rate := by
  simpa [size] using dist_reading G A B t 0

lemma size_sq_reading (t : ℝ) :
    size (reading G A B t) ^ 2 = A.rate * t ^ 2 := by
  rw [size_reading, mul_pow, Real.sq_sqrt A.rate_nonneg, sq_abs, mul_comm]

@[simp] lemma len_reading (t : ℝ) : len (reading G A B t) = A.rate * t := by
  simp [reading, G.rate_eq]

/-- The reading Tits direction. -/
def readDir : Tits (G (A ×ₑ B)) where
  path t := reading G A B (max t 0)
  isRay := by
    intro t u ht hu
    simp only [max_eq_left ht, max_eq_left hu, max_self, max_eq_left zero_le_one, dist_reading]
    simp
  nonpos := by intro t ht; rw [max_eq_right ht, reading_zero]

lemma readDir_apply (ht : 0 ≤ t) : readDir G A B t = reading G A B t :=
  congrArg (reading G A B) (max_eq_left ht)

end

lemma heat_eq_flow (x : G (A ×ₑ B)) (t : ℝ) :
    heat x t = flow (readDir G A B) x t := by
  unfold heat flow
  unfold limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [readDir_apply _ _ _ hu]

lemma entropy_eq (x : G (A ×ₑ B)) :
    entropy x = - rayPair (readDir G A B) x := by
  unfold entropy rayPair
  unfold limUnder
  congr 2
  apply Filter.map_congr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [readDir_apply _ _ _ hu]

end OAI.NumberTheory.HeckeWeil.Ent
