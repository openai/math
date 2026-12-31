module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Latch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.WarmGrant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lantern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack.GermSG

/-!
# Incandescent displays, in the raw systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Lantern Filter Epoch Drawer
open scoped SG Topology

/-- Trace for heater at offset t. -/
def Gleam.red (p : Nat.Primes) (s : ChainShelf) (t : ℝ) : Gleam p s :=
  fun j => j.w.mark j.k _ (j.ear.r.base (j.m + t) _)

lemma red_zero (p s) : Gleam.red p s 0 = Gleam.base p s := by
  funext j; unfold Gleam.red; rw [add_zero]; rfl

lemma sky_big (U : UFrame ℕ) (p) (a : ℝ) :
    ∀ᶠ j in sky U p, 0 ≤ j.m + a := by
  filter_upwards [(sky_M U p).eventually (eventually_ge_atTop (-a))] with j h
  linarith

variable [VerticalSystem] [TestAPI] (U : UFrame ℕ) (p : Nat.Primes) (s t : ChainShelf)

lemma red_wire (a : ℝ) :
    ∀ᶠ j in sky U p, ∀ g : GA (s j.n) (t j.n),
      j.wire g (Gleam.red p s a j) = Gleam.red p t a j := by
  filter_upwards [sky_shines U p, sky_big U p a] with j h hj g
  exact h.scans.gate g (j.ear.r.oven_tame _ (reds_nonneg hj))
    (j.ear.r.oven_tame _ (reds_nonneg hj)) (oven_gate _ g _)

lemma red_pair (a : ℝ) :
    ∀ᶠ j in sky U p,
      j.couple (Gleam.red p s a j) (Gleam.red p t a j) =
      Gleam.red p (fun n => s n ⋄₉ t n) a j := by
  filter_upwards [sky_shines U p, sky_big U p a] with j h hj

  have k := h.scans.prod (s j.n) (t j.n)
    (j.ear.r.oven_tame _ (reds_nonneg hj))
    (j.ear.r.oven_tame _ (reds_nonneg hj))
  rw [← oven_prod] at k
  exact k

lemma red_lock {a b : ℝ} (hb : b ≤ a) :
    ∀ᶠ j in sky U p,
      ∀ g : GA (s j.n ⋄₉ t j.n) (s j.n ⋄₉ t j.n),
      (∀ᶠ k in haze.f, ∀ (x : (s j.n).flat k × (t j.n).flat k), (g.rep k x).1 = x.1) →
      let z := j.couple (Gleam.red p s a j) (Gleam.red p t b j)
      j.wire g z = z := by
  filter_upwards [sky_shines U p, sky_big U p a, sky_big U p b] with j h hj hj' g hg
  dsimp only [Gleam.red, Lantern.couple, Epoch.base]
  have i := j.ear.r.oven_tame (s j.n) (reds_nonneg hj)
  have k := j.ear.r.oven_tame (t j.n) (reds_nonneg hj')
  rw [h.scans.prod _ _ i k]
  exact h.scans.gate g (i.pair k) (i.pair k)
    (j.ear.r.latch _ _ g hg (reds_nonneg hj') (fun d =>
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) (red_pos d).le))

lemma red_square {v}
    (hv : Tendsto (fun n => inertia (s n)) U.f (𝓝 v)) (a b : ℝ) :
    Tendsto (fun j => dist (Gleam.red p s a j) (Gleam.red p s b j)^2)
      (sky U p) (𝓝 (v * (a-b)^2)) := by
  refine ((hv.comp (sky_n U p)).mul_const _).congr' ?_

  filter_upwards [sky_shines U p, sky_big U p a, sky_big U p b] with j h hj hj'
  have k := j.ear.r.base_curve (s j.n) hj hj'
  rw [add_sub_add_left_eq_sub] at k
  exact (h.scans.dist_sq (j.L.sensorRow (s j.n))
    (j.ear.r.oven_tame _ (reds_nonneg hj)) (j.ear.r.oven_tame _ (reds_nonneg hj')) k).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
