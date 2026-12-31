module

public import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Cone addition and sector calculus

`sector x y a b` is the cone linear combination `a x + b y`
(for nonnegative coefficients). Pairings between such points
obey bilinearity; distances and operations behave as in a
Euclidean sector. We do **not * * have general associativity of
`coneAdd`, only associativity defined by a sector (or other flat).
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

open Langlands

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] [Zero X] [CAT0Cone X]

lemma pairing_coneAdd_ge (x y z : X) :
    pairing x z + pairing y z ≤ pairing (coneAdd x y) z := by
  rw [coneAdd, pairing_dilate _ _ (by norm_num)]
  linear_combination
    2 * pairing_interp_ge x y z (t := 1 / 2) (by norm_num) (by norm_num)

/-- Exact square-norm law. -/
lemma pairing_coneAdd_self (x y : X) :
    pairing (coneAdd x y) (coneAdd x y) =
      pairing x x + pairing y y + 2 * pairing x y := by
  rw [coneAdd, pairing_self, dist_dilate_zero _ (by norm_num), mul_pow]
  rw [flatTriangle_zero _ _ _ (by norm_num) (by norm_num), dist_sq_eq x y,
    pairing_self, pairing_self]
  ring

lemma dist_coneAdd_le (x y x' y' : X) :
    dist (coneAdd x y) (coneAdd x' y') ≤ dist x x' + dist y y' := by
  unfold coneAdd
  rw [dist_dilate _ _ (by norm_num)]
  linear_combination
    2 * dist_interp_interp_le x y x' y' (t := 1 / 2) (by norm_num) (by norm_num)

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.coneAdd {ι : Type*} {f g : ι → X} {l : Filter ι} {x y : X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => Langlands.coneAdd (f i) (g i)) l (𝓝 (Langlands.coneAdd x y)) :=
  tendsto_const_nhds.dilate (hf.interp hg tendsto_const_nhds)

@[fun_prop]
lemma _root_.OAI.NumberTheory.Langlands.Continuous.coneAdd {ι : Type*} [TopologicalSpace ι] {f g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => Langlands.coneAdd (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).coneAdd (hg.tendsto i)

/-- `a x + b y` (nonnegative coefficients). -/
def sector (x y : X) (a b : ℝ) : X :=
  coneAdd (dilate a x) (dilate b y)

lemma pairing_sector_ge (x y z : X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * pairing x z + b * pairing y z ≤ pairing (sector x y a b) z := by
  rw [← pairing_dilate _ _ ha, ← pairing_dilate _ _ hb]
  exact pairing_coneAdd_ge ..

lemma pairing_sector_self (x y : X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (sector x y a b) (sector x y a b) =
      a ^ 2 * pairing x x + b ^ 2 * pairing y y + 2 * a * b * pairing x y := by
  rw [sector, pairing_coneAdd_self,
    pairing_dilate _ _ ha, pairing_dilate_right _ _ ha,
    pairing_dilate _ _ hb, pairing_dilate_right _ _ hb,
    pairing_dilate _ _ ha, pairing_dilate_right _ _ hb]
  ring

lemma pairing_interp_interp (x y : X) {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    pairing (interp x y s) (interp x y t) =
      (1 - s) * (1 - t) * pairing x x + s * t * pairing y y +
      ((1 - s) * t + s * (1 - t)) * pairing x y := by
  rw [pairing, flatTriangle_zero _ _ _ hs hs', flatTriangle_zero _ _ _ ht ht',
    dist_interp_interp _ _ hs hs' ht ht', mul_pow |s - t|, sq_abs,
    dist_sq_eq x y, pairing_self x, pairing_self y]
  ring

lemma pairing_interp_left (x y : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    pairing (interp x y t) x = (1 - t) * pairing x x + t * pairing x y := by
  rw [pairing, flatTriangle_zero _ _ _ ht ht',
    dist_interp_left _ _ ht ht', mul_pow t, dist_sq_eq x y, pairing_self x]
  ring

lemma pairing_interp_right (x y : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    pairing (interp x y t) y = (1 - t) * pairing x y + t * pairing y y := by
  rw [pairing, flatTriangle_zero _ _ _ ht ht',
    dist_interp_right _ _ ht ht', mul_pow (1 - t), dist_sq_eq x y, pairing_self y]
  ring

end Pseudo

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] {a b c d : ℝ}

lemma coneAdd_comm (x y : X) : coneAdd x y = coneAdd y x := by
  unfold coneAdd
  congr 1
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using interp_one_sub x y (1 / 2)

@[simp] lemma coneAdd_zero_left (x : X) : coneAdd 0 x = x := by
  rw [coneAdd, interp_zero_left _ (by norm_num) (by norm_num),
    dilate_dilate _ (by norm_num) (by norm_num)]
  norm_num

@[simp] lemma coneAdd_zero (x : X) : coneAdd x 0 = x := by rw [coneAdd_comm, coneAdd_zero_left]

lemma dilate_coneAdd (x y : X) (ha : 0 ≤ a) :
    dilate a (coneAdd x y) = coneAdd (dilate a x) (dilate a y) := by
  unfold coneAdd
  rw [← dilate_interp, dilate_dilate _ ha (by norm_num),
    dilate_dilate _ (by norm_num) ha, mul_comm a]

lemma dilate_sector (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    dilate c (sector x y a b) = sector x y (c * a) (c * b) := by
  unfold sector
  rw [dilate_coneAdd _ _ hc, dilate_dilate _ hc ha, dilate_dilate _ hc hb]

@[simp] lemma sector_zero (x y : X) (a : ℝ) : sector x y a 0 = dilate a x := by
  simp [sector]

@[simp] lemma sector_zero_left (x y : X) (b : ℝ) : sector x y 0 b = dilate b y := by
  simp [sector]

/-- Test equality with a point in a sector via pairings with the endpoints. -/
lemma eq_sector {x y p : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a * pairing x x + b * pairing x y ≤ pairing p x)
    (hy : a * pairing x y + b * pairing y y ≤ pairing p y)
    (hp : pairing p p ≤ a ^ 2 * pairing x x + b ^ 2 * pairing y y + 2 * a * b * pairing x y) :
    p = sector x y a b := by
  have h := pairing_sector_ge x y p ha hb
  rw [pairing_comm x p, pairing_comm y p, pairing_comm _ p] at h
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_sector_self x y ha hb]
  linear_combination hp + 2 * h + 2 * a * hx + 2 * b * hy

lemma interp_eq_sector (x y : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp x y t = sector x y (1 - t) t := by
  apply eq_sector (sub_nonneg.mpr ht') ht
  · rw [pairing_interp_left _ _ ht ht']
  · rw [pairing_interp_right _ _ ht ht']
  rw [pairing_interp_interp _ _ ht ht' ht ht']
  exact le_of_eq (by ring)

private lemma sector_coords (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ r t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ t ≤ 1 ∧ a = r * (1 - t) ∧ b = r * t := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact ⟨b, 1, hb, by simp⟩
  have h := add_pos_of_pos_of_nonneg ha' hb
  refine ⟨a + b, b / (a + b), h.le, div_nonneg hb h.le, (div_le_one h).mpr (le_add_of_nonneg_left ha),
    ?_, (mul_div_cancel₀ _ h.ne').symm⟩
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one, add_sub_cancel_right]

/-- Euclidean law for pairings on a sector. -/
lemma pairing_sector (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    pairing (sector x y a b) (sector x y c d) =
      a * c * pairing x x + b * d * pairing y y + (a * d + b * c) * pairing x y := by
  obtain ⟨r, t, hr, ht, ht', rfl, rfl⟩ := sector_coords ha hb
  obtain ⟨s, u, hs, hu, hu', rfl, rfl⟩ := sector_coords hc hd
  rw [← dilate_sector _ _ (sub_nonneg.mpr ht') ht hr,
    ← dilate_sector _ _ (sub_nonneg.mpr hu') hu hs,
    pairing_dilate _ _ hr, pairing_dilate_right _ _ hs,
    ← interp_eq_sector _ _ ht ht', ← interp_eq_sector _ _ hu hu',
    pairing_interp_interp _ _ ht ht' hu hu']
  ring

lemma dist_sector_sq (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    dist (sector x y a b) (sector x y c d) ^ 2 =
      (a - c) ^ 2 * dist x 0 ^ 2 + (b - d) ^ 2 * dist y 0 ^ 2 +
      2 * (a - c) * (b - d) * pairing x y := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self,
    pairing_sector_self _ _ ha hb, pairing_sector_self _ _ hc hd,
    pairing_sector _ _ ha hb hc hd, pairing_self, pairing_self]
  ring

/-- Addition on a sector. This allows any reassociation there. -/
lemma coneAdd_sector (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    coneAdd (sector x y a b) (sector x y c d) = sector x y (a + c) (b + d) := by
  have h (z : X) : (a + c) * pairing x z + (b + d) * pairing y z ≤
      pairing (coneAdd (sector x y a b) (sector x y c d)) z := by
    refine le_trans ?_ (pairing_coneAdd_ge _ _ _)
    linear_combination pairing_sector_ge x y z ha hb + pairing_sector_ge x y z hc hd
  apply eq_sector (add_nonneg ha hc) (add_nonneg hb hd)
  · rw [pairing_comm x y]
    exact h x
  · exact h y
  rw [pairing_coneAdd_self, pairing_sector_self _ _ ha hb, pairing_sector_self _ _ hc hd,
    pairing_sector _ _ ha hb hc hd]
  exact le_of_eq (by ring)

lemma interp_sector (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (sector x y a b) (sector x y c d) t =
      sector x y ((1 - t) * a + t * c) ((1 - t) * b + t * d) := by
  have hu := sub_nonneg.mpr ht'
  rw [interp_eq_sector _ _ ht ht', sector, dilate_sector _ _ ha hb hu,
    dilate_sector _ _ hc hd ht]
  exact coneAdd_sector _ _ (mul_nonneg hu ha) (mul_nonneg hu hb) (mul_nonneg ht hc)
    (mul_nonneg ht hd)

lemma coneAdd_flow (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coneAdd (coneAdd x (dilate a y)) (dilate b y) = coneAdd x (dilate (a + b) y) := by
  simpa [sector] using coneAdd_sector x y zero_le_one ha (le_refl 0) hb

lemma dist_coneAdd_flow (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (coneAdd x (dilate a y)) (coneAdd x (dilate b y)) = |a - b| * dist y 0 := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  simpa [sector, mul_pow] using dist_sector_sq x y zero_le_one ha zero_le_one hb

end OAI.NumberTheory.Langlands
