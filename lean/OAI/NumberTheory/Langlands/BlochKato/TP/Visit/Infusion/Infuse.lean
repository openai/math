module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Repeat
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Bundle

/-!
# Once-only preparation of suffix cuboids via a pair of reels.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Set Filter
variable {E : Point}

/-- Ingredients for bottling `Y` via a more reflective `R`.
We use positive radii throughout. -/
structure Infusion {R Y : Reel E} (f : R.Readout Y) (k : ℕ) (m : ℝ) : Prop where
  nn : 0 ≤ m
  left : R.Splits
  right : Y.Splits
  source : R.Mists
  target : Y.Mists
  price : R.Price k m
  reflect {u v} : 0 < span u → u ≤ v → ∀ r : ℝ, 0 < r →
    R.i u v ⁻¹' (R.T v).B r ⊆ (R.T u).B (2 ^ k * r)
  natural : R.Natural Y f
  ker {v} : 0 < span v → ∀ r : ℝ, 0 < r → ∀ x ∈ (R.T v).B r, f v x = 0 → x = 0
  prepare {v} : 0 < span v → ∀ r : ℝ, 0 < r →
    E.h ((Y.T v).B r) (f v '' (R.T v).B r) ≤ .ofReal (m * span v)
  forward {v} : 0 < span v → ∀ r H : ℝ, 0 < r → 2 ≤ H →
    E.h ((R.T v).B r) (f v ⁻¹' (Y.T v).B (H ^ k * r)) ≤ .ofReal (m * span v / H)

namespace Infusion

variable {R Y : Reel E} {f : R.Readout Y} {k : ℕ} {m : ℝ}
variable (a : Infusion f k m)

include a

/-- If a cut of an infused ball element maps to zero then it actually vanishes.
Apply the kernel hypothesis after imposing a cut bound arbitrarily cheaply. -/
theorem cut_zero {v u p} (c : Clip v u p)
    {r : ℝ} (l : 0 < r) {x} (h : x ∈ (R.T v).B r) (z : f u (R.cut v u p x) = 0) :
    R.cut v u p x = 0 := by
  suffices e : E.h (MulAction.orbit E.M (R.cut v u p x)) {0} = 0 from
    (a.source _ c.pos).stone.reflect E.compact_zero e (MulAction.mem_orbit_self _)
  rw [E.h_orbit]
  have lim : Tendsto (fun H => ENNReal.ofReal (m * span u / H)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_) zero_le
  filter_upwards [eventually_ge_atTop 2] with H q
  refine E.payMono (E.h_le.mp (a.price.cut c _ _ l q) _ h) fun g hx => ?_
  rw [mem_preimage, E.equivar_linearMap] at hx
  exact a.ker c.pos _ (mul_pos (pow_pos (by linarith) _) l) _ hx
    (by rw [E.equivar_linearMap,z]; exact smul_zero (E.of g))

theorem descends {w v} (p : 0 < span w) (i : w ≤ v) {r : ℝ} (l : 0 < r)
    {x} (h : x ∈ (R.T v).B r) {y} (e : f v x = Y.i w v y) :
    ∃ z, R.i w v z = x := by
  obtain rfl|ne := eq_or_ne v w
  · exact ⟨x,a.left.refl _ p x⟩
  obtain ⟨q,c⟩ := exists_clip p i
  have d : Clip v (v-q) (v-w) :=
    ⟨sub_nonneg.mpr i, c.sw_eq, c.less ne, by rw [sub_sub_cancel,inf_comm,c.off]⟩
  have h0 : R.cut v (v-q) (v-w) x = 0 := by
    refine a.cut_zero d l h ?_
    rw [← a.left.convey a.right a.natural d, e]
    exact a.right.tail d (by rw [sub_sub_cancel]) p _
  have u := (a.left.zero d (by rwa [sub_sub_cancel]) x).mp h0
  rwa [sub_sub_cancel] at u

theorem brewed {w v} (p : 0 < span w) (i : w ≤ v) {r : ℝ} (l : 0 < r) :
    Y.i w v ⁻¹' (f v '' (R.T v).B r) ⊆ f w '' (R.T w).B (2 ^ k * r) := by
  rintro y ⟨x,h,e⟩
  obtain ⟨z,rfl⟩ := a.descends p i l h e
  refine ⟨z,a.reflect p i r l h,?_⟩
  obtain ⟨q,c⟩ := exists_clip p i
  rw [← a.right.left c (f w z), ← a.natural w v p i, e, a.right.left c]

theorem drink {w u p} (c : Clip w u p) {s H : ℝ} (l : 0 < s) (q : 2 ≤ H) :
    E.h (f w '' (R.T w).B s)
      (Y.cut w u p ⁻¹' (Y.T u).B (H^k * (H^k * s))) ≤ .ofReal (2 * m * span u / H) := by
  have t : 0 < H := by linarith
  have nn : 0 ≤ m * span u / H := div_nonneg (mul_nonneg a.nn c.pos.le) t.le
  rw [← (E.equivar_linearMap (f w)).h_preimage,
    mul_assoc (2:ℝ), mul_div_assoc, two_mul, ENNReal.ofReal_add nn nn]
  have eq (b) :
      f w ⁻¹' (Y.cut w u p ⁻¹' b) = R.cut w u p ⁻¹' (f u ⁻¹' b) := by
    ext
    simp only [mem_preimage,a.left.convey a.right a.natural c]
  rw [eq]
  refine (((a.source _ c.pos').compact l).stable.h_triangle _ _).trans
    (add_le_add (a.price.cut c _ _ l q) ?_)
  exact ((E.equivar_linearMap (R.cut w u p)).h_preimage_le _ _).trans
    (a.forward c.pos _ _ (mul_pos (pow_pos t _) l) q)

/-- Bottling: buy preparation once; at any smaller twist whose rise
is prepared, `brewed` gives a scalar presentation at the smaller twist
itself. For any clip there, `drink` spends in terms of the target width. -/
theorem bottle : Y.Bottle (3*k) (2*m) := by
  intro v t r l
  have j : m * span v ≤ 2 * m * span v :=
    mul_le_mul_of_nonneg_right (by linarith [a.nn]) t.le
  refine ⟨_,((a.source v t).compact l).image (E.equivar_linearMap (f v)),
    (a.prepare t _ l).trans (ENNReal.ofReal_le_ofReal j), ?_⟩
  intro w u p i c H q
  have : 0 < H := by linarith
  refine le_trans (E.h_mono (a.brewed c.pos' i l) ?_) (a.drink c (by positivity) q)
  refine preimage_mono ((a.target _ c.pos).mono (by positivity) ?_)
  rw [show 3*k = k+k+k by omega, pow_add, pow_add, mul_assoc, mul_assoc]
  gcongr
