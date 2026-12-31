module

public import OAI.NumberTheory.Langlands.EN.CoolingDefs
public import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Tits
import Mathlib.Tactic.LinearCombination

/-!
# Heating, signed directions

Basic rules: tensoring directions, change of coordinates, change
by the total direction, cooling defined by negative heat direction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open _root_.Filter Lab

variable {K : LabelKit} {G : Geo K} {A B C : Lab K} {t : ℝ}
variable (ξ : Tits (State G A)) (η : Tits (State G B))

/-- Change of coordinates carrying a direction to a direction. -/
def SendsDir (e : Gate A B) (ξ : Tits (State G A)) (η : Tits (State G B)) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → push e (ξ.ray 0 t) = η.ray 0 t


private lemma ray_crit (x y : State G A) (ht : 0 ≤ t)
    (hd : dist y x ^ 2 = t ^ 2 * dist ξ 0 ^ 2)
    (hb : ξ.busemann 0 y = ξ.busemann 0 x - t * dist ξ 0 ^ 2) :
    y = ξ.ray x t := by
  apply Tits.eq_ray _ _ _ ht
  · apply le_of_sq_le_sq _ (by positivity)
    rw [dist_comm, hd, mul_pow]
  · rw [← Tits.busemann_sub _ 0, hb]
    linarith

namespace SendsDir

variable {e : Gate A B} {ξ η}

lemma speed (h : SendsDir e ξ η) : dist η 0 = dist ξ 0 := by
  have := dist_push e (ξ.ray 0 1) 0
  rwa [push_zero, h zero_le_one, Tits.dist_ray_base _ _ zero_le_one,
    Tits.dist_ray_base _ _ zero_le_one, one_mul, one_mul] at this

lemma busemann (h : SendsDir e ξ η) (x : State G A) :
    η.busemann 0 (push e x) = ξ.busemann 0 x := by
  rw [← neg_inj]
  apply tendsto_nhds_unique (Tits.tendsto_neg_busemann ..)
  apply (Tits.tendsto_neg_busemann ..).congr'
  filter_upwards [eventually_ge_atTop 0] with _ ht
  rw [← h ht, pairing_push]

lemma ray (h : SendsDir e ξ η) (x : State G A) (t : ℝ) :
    push e (ξ.ray x t) = η.ray (push e x) t := by
  rcases le_total t 0 with ht | ht
  · rw [ξ.ray_nonpos x ht, η.ray_nonpos _ ht]
  apply ray_crit _ _ _ ht
  · rw [dist_push, Tits.dist_ray_base _ _ ht, h.speed, mul_pow]
  · rw [h.busemann, h.busemann, h.speed, ξ.busemann_ray' _ _ ht]

lemma symm (h : SendsDir e ξ η) : SendsDir e.symm η ξ :=
  fun _ ht => by rw [← h ht, push_symm_push]

lemma trans {θ : Tits (State G C)} {f : Gate B C}
    (h : SendsDir e ξ η) (k : SendsDir f η θ) : SendsDir (e.trans f) ξ θ :=
  fun _ ht => by rw [push_trans, h ht, k ht]

end SendsDir

/-- Product direction. -/
def tensDir : Tits (State G (A.prod B)) :=
  Classical.epsilon fun θ => ∀ t : ℝ, 0 ≤ t → θ.ray 0 t = ξ.ray 0 t ⊗ₑ η.ray 0 t

lemma tensDir_zero_ray (ht : 0 ≤ t) :
    (tensDir ξ η).ray 0 t = ξ.ray 0 t ⊗ₑ η.ray 0 t := by
  have hr : IsGeoRay (fun t => ξ.ray 0 t ⊗ₑ η.ray 0 t) := by
    apply IsGeoRay.of_dist (√(dist ξ 0 ^ 2 + dist η 0 ^ 2))
    intro s t hs ht
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), dist_tens_sq, ξ.dist_ray _ hs ht,
      η.dist_ray _ hs ht, mul_pow, mul_pow, mul_add]
  have : ∃ θ : Tits (State G (A.prod B)), ∀ t : ℝ, 0 ≤ t →
      θ.ray 0 t = ξ.ray 0 t ⊗ₑ η.ray 0 t :=
    ⟨titsEnd _, fun t ht => by simpa using hr.titsEnd_ray ht⟩
  exact Classical.epsilon_spec this t ht

lemma speed_tensDir : dist (tensDir ξ η) 0 ^ 2 = dist ξ 0 ^ 2 + dist η 0 ^ 2 := by
  have := dist_tens_sq (ξ.ray 0 1) (η.ray 0 1) 0 0
  simpa [← tensDir_zero_ray _ _ zero_le_one, Tits.dist_ray_base _ _ zero_le_one] using this

lemma busemann_tensDir (x : State G A) (y : State G B) :
    (tensDir ξ η).busemann 0 (x ⊗ₑ y) = ξ.busemann 0 x + η.busemann 0 y := by
  rw [← neg_inj, neg_add]
  apply tendsto_nhds_unique (Tits.tendsto_neg_busemann ..)
  apply ((Tits.tendsto_neg_busemann ..).add (Tits.tendsto_neg_busemann ..)).congr'
  filter_upwards [eventually_ge_atTop 0] with _ ht
  rw [tensDir_zero_ray _ _ ht, pairing_tens, add_div]

lemma tensDir_ray (x : State G A) (y : State G B) (t : ℝ) :
    (tensDir ξ η).ray (x ⊗ₑ y) t = ξ.ray x t ⊗ₑ η.ray y t := by
  rcases le_total t 0 with ht|ht
  · simp only [Tits.ray_nonpos _ _ ht]
  symm
  apply ray_crit _ _ _ ht
  · rw [dist_tens_sq, Tits.dist_ray_base _ _ ht, Tits.dist_ray_base _ _ ht,
      speed_tensDir, mul_pow, mul_pow, mul_add]
  · rw [busemann_tensDir, busemann_tensDir, speed_tensDir,
      Tits.busemann_ray' _ _ _ ht, Tits.busemann_ray' _ _ _ ht]
    ring

variable (x : State G A)

lemma busemann_warm (s : ℝ) :
    ξ.busemann 0 (warm x s) = ξ.busemann 0 x - s * lon (ξ.ray 0 1) := by
  rw [← neg_inj, sub_eq_add_neg, neg_add, neg_neg]
  apply tendsto_nhds_unique (Tits.tendsto_neg_busemann ..)
  apply ((Tits.tendsto_neg_busemann ..).add_const _).congr'
  filter_upwards [eventually_gt_atTop 1] with t ht
  have ht0 := zero_lt_one.trans ht
  rw [pairing_comm _ (warm ..), pairing_warm, pairing_comm x, add_div,
    ← ξ.interp_ray_div 0 zero_le_one ht.le, lon_interp _ _ (by positivity)
      ((div_le_one ht0).mpr ht.le), lon_zero]
  ring

lemma lon_ray (ht : 0 ≤ t) :
    lon (ξ.ray x t) = lon x + t * lon (ξ.ray 0 1) := by
  have h (s : ℝ) := ξ.dist_ray_sq_le x (warm x s) ht
  simp only [dist_comm _ (warm ..), dist_warm_sq, dist_self, dist_comm x (ξ.ray ..),
    ξ.dist_ray_base _ ht] at h
  have hb (s : ℝ) : ξ.busemann x (warm x s) = -(s * lon (ξ.ray 0 1)) := by
    rw [← Tits.busemann_sub _ 0, busemann_warm]; ring
  simp only [hb] at h
  apply le_antisymm
  · linear_combination h (-1) / 2
  · linear_combination h 1 / 2


lemma ray_warm (s t : ℝ) : ξ.ray (warm x s) t = warm (ξ.ray x t) s := by
  rcases le_total t 0 with ht|ht
  · simp only [Tits.ray_nonpos _ _ ht]
  symm
  apply ray_crit _ _ _ ht
  · rw [dist_warm, ξ.dist_ray_base _ ht, mul_pow]
  · rw [busemann_warm, busemann_warm, ξ.busemann_ray' _ _ ht]
    ring

/-- Shifting a direction by the total direction. -/
def DirShift (ξ ζ : Tits (State G A)) (r : ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ζ.ray 0 t = warm (ξ.ray 0 t) (t * r)

namespace DirShift

variable {ξ} {ζ : Tits (State G A)} {r : ℝ}

lemma busemann (h : DirShift ξ ζ r) :
    ζ.busemann 0 x = ξ.busemann 0 x - r * lon x := by
  rw [← neg_inj, sub_eq_add_neg, neg_add, neg_neg]
  apply tendsto_nhds_unique (Tits.tendsto_neg_busemann ..)
  apply ((Tits.tendsto_neg_busemann ..).add_const _).congr'
  filter_upwards [eventually_gt_atTop 0] with _ ht
  rw [h ht.le, pairing_warm, add_div, mul_assoc, mul_div_cancel_left₀ _ ht.ne']

lemma speed (h : DirShift ξ ζ r) :
    dist ζ 0 ^ 2 = dist ξ 0 ^ 2 + 2 * r * lon (ξ.ray 0 1) + r ^ 2 * rate G A := by
  have := congrArg (·^2) (ζ.dist_ray_base 0 zero_le_one)
  rw [h zero_le_one, dist_warm_sq, ξ.dist_ray_base _ zero_le_one, lon_zero] at this
  linarith


lemma ray (h : DirShift ξ ζ r) (ht : 0 ≤ t) :
    ζ.ray x t = warm (ξ.ray x t) (t * r) := by
  symm
  apply ray_crit _ _ _ ht
  · rw [dist_warm_sq, ξ.dist_ray_base _ ht, h.speed, lon_ray _ _ ht]
    ring
  · rw [h.busemann, h.busemann, lon_warm, lon_ray _ _ ht, h.speed,
      busemann_warm, ξ.busemann_ray' _ _ ht]
    ring

end DirShift

lemma coolDir_ray (G : Geo K) (p : Piece A B) (ht : 0 ≤ t) :
    (coolDir G p).ray 0 t = readLine G p (-t) := by
  have hr : IsGeoRay (fun t => readLine G p (-t)) :=
    .of_dist (√(rate G B)) (fun s t _ _ => by rw [dist_readLine, neg_sub_neg, abs_sub_comm])
  have : ∃ θ : Tits (State G A), ∀ t : ℝ, 0 ≤ t → θ.ray 0 t = readLine G p (-t) :=
    ⟨titsEnd _, fun t ht => by simpa using hr.titsEnd_ray ht⟩
  exact Classical.epsilon_spec this t ht

lemma coolShift (G : Geo K) (p : Piece A B) :
    DirShift (readDir G p.compl) (coolDir G p) (-1) := by
  intro t ht
  rw [coolDir_ray _ _ ht, readDir_ray _ _ ht, readLine_compl, ← push_warm, warm_tens,
    zero_warm, warm_anchor, mul_neg_one, add_neg_cancel, anchor_zero]
  rfl

lemma cool_eq (p : Piece A B) (ht : 0 ≤ t) : cool p x t = warm (heat p.compl x t) (-t) := by
  rw [cool, (coolShift G p).ray x ht, mul_neg_one, heat]


lemma busemann_coolDir (p : Piece A B) :
    (coolDir G p).busemann 0 x = entropy p.compl x + lon x := by
  rw [(coolShift G p).busemann, neg_one_mul, sub_neg_eq_add, entropy]

lemma coolDir_speed_sq (G : Geo K) (p : Piece A B) :
    dist (coolDir G p) 0 ^ 2 = rate G B := by
  have h := (coolDir G p).dist_ray 0 zero_le_one le_rfl
  rw [coolDir_ray _ _ zero_le_one, coolDir_ray _ _ le_rfl, dist_readLine] at h
  simp at h
  rw [← h, Real.sq_sqrt (rate_nonneg ..)]

end OAI.NumberTheory.Langlands.EN
