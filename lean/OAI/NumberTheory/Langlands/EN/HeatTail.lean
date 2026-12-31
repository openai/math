module

public import OAI.NumberTheory.Langlands.EN.ReadingDefs
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.Tits.Tail
import OAI.NumberTheory.Langlands.Tits

/-!
# Identifying heating via split tails
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open _root_.Filter

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

private lemma readDir_ray (p : Piece A B) :
    ∀ u : ℝ, 0 ≤ u → (readDir G p).ray 0 u = readLine G p u := by
  apply Classical.epsilon_spec (p := fun ξ : Tits (State G A) =>
    ∀ u : ℝ, 0 ≤ u → ξ.ray 0 u = readLine G p u)
  have hr : IsGeoRay (readLine G p) := by
    intro s t _ _
    rw [dist_readLine, dist_readLine, sub_zero, abs_one, one_mul]
  exact ⟨_, fun _ hu => by simpa only [readLine_zero] using hr.titsEnd_ray hu⟩

private lemma tail_heat (p : Piece A B) (x : State G A) (f : ℝ → State G A) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u, t ≤ u → dist x (f u) ^ 2 = u ^ 2 * G.rate B)
    (hd : ∀ u, t ≤ u → dist (f t) (f u) = (u-t)*√(G.rate B))
    {C : ℝ} (hc : ∀ u, dist (f u) (readLine G p u) ≤ C) :
    heat p x t = f t := by
  have H (u : ℝ) (hu : t ≤ u) : dist x (f u) = u*√(G.rate B) := by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (ht.trans hu) (Real.sqrt_nonneg _)),
      h u hu, mul_pow, Real.sq_sqrt (rate_nonneg ..)]
  apply (readDir G p).at_tail ht (H _ le_rfl).le (o := 0) (C := C)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [readDir_ray p u (ht.trans hu)]
  exact ⟨f u, (H u hu).ge, (hd u hu).le, hc u⟩

lemma heat_tail_snd (x : State G (A.prod B)) (y : State G A) (z : State G B) {t : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ u, t ≤ u → dist x (y ⊗ₑ warm z u) ^ 2 = u ^ 2 * G.rate B) :
    heat (.snd A B) x t = y ⊗ₑ warm z t := by
  apply tail_heat _ _ (fun u => y ⊗ₑ warm z u) ht h _ (C := dist y 0 + dist z 0)
  · intro u
    rw [readLine_snd]
    exact (dist_tens_le ..).trans_eq (congrArg _ (dist_warm z 0 u))
  · intro u hu
    rw [dist_tens_tens_left, dist_warm_warm_self, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]

lemma heat_tail_fst (x : State G (A.prod B)) (y : State G A) (z : State G B) {t : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ u, t ≤ u → dist x (warm y u ⊗ₑ z) ^ 2 = u ^ 2 * G.rate A) :
    heat (.fst A B) x t = warm y t ⊗ₑ z := by
  apply tail_heat _ _ (fun u => warm y u ⊗ₑ z) ht h _ (C := dist y 0 + dist z 0)
  · intro u
    rw [readLine_fst]
    exact (dist_tens_le ..).trans_eq (congrArg (· + _) (dist_warm y 0 u))
  · intro u hu
    rw [dist_tens_tens_right, dist_warm_warm_self, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]

end OAI.NumberTheory.Langlands.EN
