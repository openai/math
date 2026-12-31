module

public import OAI.NumberTheory.Langlands.EN.ReadLine
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Spreading toward a reading end

Basic API for entropy and heat.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Langlands

open Langlands.Lab _root_.Filter Topology

variable {K : LabelKit} {A B C D : Lab K} {s t : ℝ}

section

variable (G : Geo K)

/-- Direction of temperature at signed speed `r`. -/
def thermalDir (A : Lab K) (r : ℝ) : Tits (State G A) where
  ray x t := warm x (max t 0 * r)
  ray_nonpos x _ ht := by rw [max_eq_right ht, zero_mul, warm_zero]
  ray_dist_le x y t := (dist_warm x y _).le
  exists_speed := by
    refine ⟨|r| * √(rate G A), by positivity, fun x s t hs ht => ?_⟩
    rw [max_eq_left hs, max_eq_left ht, dist_warm_warm_self, ← sub_mul, abs_mul, mul_assoc]

lemma thermalDir_ray (r : ℝ) (x : State G A) (ht : 0 ≤ t) :
    (thermalDir G A r).ray x t = warm x (t*r) := by
  simp [thermalDir, max_eq_left ht]

lemma busemann_thermalDir (r : ℝ) (x : State G A) :
    (thermalDir G A r).busemann 0 x = -(r * lon x) := by
  rw [← neg_inj, neg_neg]
  symm
  refine tendsto_nhds_unique ?_ ((thermalDir G A r).tendsto_neg_busemann x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [thermalDir_ray _ _ _ ht.le, zero_warm, pairing_comm, pairing_anchor,
    mul_assoc, mul_div_cancel_left₀ _ ht.ne']

lemma isGeoRay_readLine (p : Piece A B) : IsGeoRay (readLine G p) :=
  .of_dist _ (fun _ _ _ _ => dist_readLine G p _ _)

lemma readDir_ray (p : Piece A B) (ht : 0 ≤ t) :
    (readDir G p).ray 0 t = readLine G p t :=
  Classical.epsilon_spec
    (p := fun ξ : Tits (State G A) => ∀ t, 0 ≤ t → ξ.ray 0 t = readLine G p t)
    ⟨titsEnd (readLine G p), fun _ ht => by
      simpa only [readLine_zero] using (isGeoRay_readLine G p).titsEnd_ray ht⟩ t ht

lemma readDir_one (p : Piece A B) : (readDir G p).ray 0 1 = tag G p :=
  readDir_ray G p zero_le_one

lemma readDir_speed (p : Piece A B) : dist (readDir G p) 0 = √(rate G B) := by
  simpa only [readDir_one, dist_tag_zero, one_mul] using
    ((readDir G p).dist_ray_base 0 zero_le_one).symm

lemma readDir_speed_sq (p : Piece A B) : dist (readDir G p) 0 ^ 2 = rate G B := by
  rw [readDir_speed, Real.sq_sqrt (rate_nonneg ..)]

lemma readDir_eq (p : Piece A B) (q : Piece A C) (h : ∀ a b, p a = p b ↔ q a = q b) :
    readDir G p = readDir G q :=
  Tits.unique 0 fun _ ht => by
    rw [readDir_ray G p ht, readDir_ray G q ht, readLine_eq G p q h ht]

lemma readDir_empty (A : Lab K) : readDir G (.empty A) = 0 :=
  Tits.unique 0 fun _ ht => by rw [readDir_ray G _ ht, readLine_empty, Tits.zero_ray]

lemma readDir_all (A : Lab K) : readDir G (.all A) = thermalDir G A 1 :=
  Tits.unique 0 fun _ ht => by
    rw [readDir_ray G _ ht, readLine_all, thermalDir_ray _ _ _ ht, mul_one, zero_warm]

lemma heat_at_zero (p : Piece A B) (ht : 0 ≤ t) :
    heat p (0 : State G A) t = readLine G p t := readDir_ray G p ht

end

variable {G : Geo K}

section

variable (p : Piece A B) (x y : State G A)

lemma tendsto_entropy (x y : State G A) :
    Tendsto (fun t => (dist x (heat p y t) ^ 2 - t ^ 2 * rate G B) / (2*t))
      atTop (𝓝 (entropy p x - entropy p y)) := by
  rw [entropy, entropy, Tits.busemann_sub, ← readDir_speed_sq G p]
  exact (readDir G p).tendsto_Q y x

lemma tendsto_neg_entropy (x : State G A) :
    Tendsto (fun t => pairing (readLine G p t) x / t) atTop (𝓝 (-entropy p x)) := by
  unfold entropy
  refine ((readDir G p).tendsto_neg_busemann x).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [readDir_ray G p ht]

@[simp] lemma entropy_zero : entropy p (0 : State G A) = 0 := Tits.busemann_self ..

lemma entropy_eq (q : Piece A C) (h : ∀ a b, p a = p b ↔ q a = q b)
    (x : State G A) : entropy p x = entropy q x := by
  unfold entropy
  rw [readDir_eq G p q h]

lemma abs_entropy_sub :
    |entropy p x - entropy p y| ≤ dist x y * √(rate G B) := by
  rw [entropy, entropy, Tits.busemann_sub, dist_comm, ← readDir_speed G p]
  exact Tits.abs_busemann ..

lemma abs_entropy : |entropy p x| ≤ dist x 0 * √(rate G B) := by
  simpa using abs_entropy_sub p x 0

lemma entropy_interp_le (ht : 0 ≤ t) (ht' : t ≤ 1) :
    entropy p (interp x y t) ≤ (1-t)*entropy p x + t*entropy p y :=
  Tits.busemann_interp_le _ _ _ _ ht ht'

lemma entropy_warm (s : ℝ) :
    entropy p (warm x s) = entropy p x - s * rate G B := by
  rw [← neg_inj, neg_sub', sub_neg_eq_add]
  apply tendsto_nhds_unique (tendsto_neg_entropy ..)
  refine ((tendsto_neg_entropy p x).add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [pairing_comm _ (warm ..), pairing_warm, pairing_comm x, lon_readLine]
  field_simp

lemma entropy_anchor (s : ℝ) : entropy p (anchor G A s) = -(s * rate G B) := by
  rw [anchor, entropy_warm, entropy_zero, zero_sub]

@[simp] lemma entropy_empty : entropy (.empty A) x = 0 := by
  rw [entropy, readDir_empty, Tits.zero_busemann]

lemma entropy_all : entropy (.all A) x = -lon x := by
  rw [entropy, readDir_all, busemann_thermalDir, one_mul]

lemma neg_entropy_le_pairing : -entropy p x ≤ pairing x (tag G p) := by
  rw [entropy, pairing_comm, ← readDir_one]
  simpa using (readDir G p).pairing_ray_lower x zero_le_one

@[simp] lemma heat_zero : heat p x 0 = x := Tits.ray_zero ..

lemma heat_nonpos (ht : t ≤ 0) : heat p x t = x := Tits.ray_nonpos _ _ ht

lemma heat_eq (q : Piece A C) (h : ∀ a b, p a = p b ↔ q a = q b)
    (x : State G A) (t : ℝ) : heat p x t = heat q x t := by
  rw [heat, readDir_eq G p q h, heat]

lemma heat_heat (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heat p (heat p x s) t = heat p x (s+t) :=
  Tits.ray_ray _ _ hs ht

@[simp] lemma heat_empty (t : ℝ) : heat (.empty A) x t = x := by
  rw [heat, readDir_empty, Tits.zero_ray]

lemma heat_all (ht : 0 ≤ t) : heat (.all A) x t = warm x t := by
  rw [heat, readDir_all, thermalDir_ray _ _ _ ht, mul_one]

lemma entropy_heat (ht : 0 ≤ t) :
    entropy p (heat p x t) = entropy p x - t * rate G B := by
  rw [entropy, heat, Tits.busemann_ray' _ _ _ ht, readDir_speed_sq, entropy]

lemma dist_heat_le (t : ℝ) : dist (heat p x t) (heat p y t) ≤ dist x y :=
  Tits.ray_dist_le ..

lemma dist_heat_self (ht : 0 ≤ t) : dist (heat p x t) x = t * √(rate G B) := by
  rw [heat, Tits.dist_ray_base _ _ ht, readDir_speed]

lemma dist_heat_self_sq (ht : 0 ≤ t) : dist (heat p x t) x ^ 2 = t ^ 2 * rate G B := by
  rw [dist_heat_self _ _ ht, mul_pow, Real.sq_sqrt (rate_nonneg ..)]

lemma dist_heat_sq_le (ht : 0 ≤ t) :
    dist (heat p x t) y ^ 2 ≤
      dist x y ^ 2 + 2*t*(entropy p y - entropy p x) + t^2 * rate G B := by
  rw [entropy, entropy, Tits.busemann_sub, ← readDir_speed_sq G p]
  exact Tits.dist_ray_sq_le _ _ _ ht

lemma dist_heat_heat_sq_le (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (heat p x s) (heat p y t) ^ 2 ≤
      dist x y ^ 2 + 2*(s-t)*(entropy p y - entropy p x) + (s-t)^2 * rate G B := by
  rw [entropy, entropy, Tits.busemann_sub, ← readDir_speed_sq G p]
  exact Tits.dist_ray_ray_sq_le _ _ _ hs ht

lemma lon_heat (ht : 0 ≤ t) :
    lon (heat p x t) = lon x + t * rate G B := by
  have h (s : ℝ) := dist_heat_sq_le p x (warm x s) ht
  simp only [dist_comm _ (warm ..), entropy_warm, dist_warm_sq, dist_self,
    dist_comm x (heat ..), dist_heat_self_sq p x ht] at h
  apply le_antisymm
  · linear_combination h (-1) / 2
  · linear_combination h 1 / 2

lemma heat_eq_of_le (ht : 0 ≤ t) (hd : dist y x ^ 2 ≤ t ^ 2 * rate G B)
    (he : entropy p y ≤ entropy p x - t * rate G B) :
    heat p x t = y := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ((dist_heat_sq_le p x y ht).trans ?_) (sq_nonneg _)
  rw [dist_comm x]
  linear_combination hd + 2*t*he

lemma heat_warm (s t : ℝ) : heat p (warm x s) t = warm (heat p x t) s := by
  rcases le_total t 0 with ht|ht
  · rw [heat_nonpos _ _ ht, heat_nonpos _ _ ht]
  refine heat_eq_of_le _ _ _ ht ?_ ?_
  · rw [dist_warm, dist_heat_self_sq _ _ ht]
  · rw [entropy_warm, entropy_warm, entropy_heat _ _ ht, sub_right_comm]

lemma heat_of_dist (ht : 0 ≤ t)
    (h : ∀ s, t ≤ s → dist x (heat p y s) ^ 2 = s ^ 2 * rate G B) :
    heat p x t = heat p y t ∧ entropy p x = entropy p y := by
  have he : entropy p x = entropy p y := by
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique (tendsto_entropy p x y)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    rw [h s hs, sub_self, zero_div]
  refine ⟨heat_eq_of_le _ _ _ ht ?_ ?_, he⟩
  · rw [dist_comm, h t le_rfl]
  · rw [he, entropy_heat _ _ ht]

end

@[fun_prop] lemma continuous_entropy (p : Piece A B) :
    Continuous (entropy p : State G A → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact tendsto_const_nhds.busemann tendsto_const_nhds tendsto_id

lemma tendsto_heat (p : Piece A B) {ι : Type*} {l : Filter ι}
    {x : ι → State G A} {x₀ : State G A} {t : ι → ℝ} {t₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i => heat p (x i) (t i)) l (𝓝 (heat p x₀ t₀)) :=
  tendsto_const_nhds.tits_ray hx ht

@[fun_prop] lemma continuous_heat (p : Piece A B) {ι : Type*} [TopologicalSpace ι]
    {x : ι → State G A} {t : ι → ℝ} (hx : Continuous x) (ht : Continuous t) :
    Continuous fun i => heat p (x i) (t i) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_heat p (hx.tendsto i) (ht.tendsto i)

end OAI.NumberTheory.Langlands.EN
