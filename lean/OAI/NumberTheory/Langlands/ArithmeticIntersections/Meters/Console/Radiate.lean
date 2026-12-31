module

import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Incandescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Listed
public import OAI.NumberTheory.Langlands.LMS.Centered
public import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Radiating flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open _root_.Filter Measurements Lantern Arith Drawer
open scoped SG _root_.Topology

variable [HaveSun] {U : UFrame ℕ} {B : Base} [Full B.R]
    (d : Console U B)

namespace Console

/-- Hot flag, i.e. generic anchor at `a`. -/
def Radiate (E : Finset Nat.Primes) (s : Stock U) (a : ℝ) (x : B.R.generic (d.rig.row s)) :
    Prop :=
  ∀ ⦃p⦄, p ∈ E → ∀ t : ℝ, 0 ≤ t →
    d.Recorded (Gleam.red p s (t*a)) ((B.prime p).canSun (dilate t x))

variable [VerticalSystem] {E : Finset Nat.Primes} {sch : Story.Schedule} {T : PlaceTower} {d} {s t : Stock U} {a b : ℝ}

omit [VerticalSystem] in
lemma Radiate.projected {x} (hx : d.Radiate E s a x) :
    d.Projected E (Grant.warmer s a) x :=
  hx

namespace Broadcasting

variable (h : d.Broadcasting E T sch)
include h

lemma hot_zero (s : Stock U) : d.Radiate E s 0 0 := by
  intro p hp t _
  rw [mul_zero, dilate_zero, LMS.Solar.map_zero, red_zero]
  exact (h.live hp).base s

lemma hot_unique {x y} (hx : d.Radiate E s a x) (hy : d.Radiate E s a y) :
    x = y :=
  h.unique hx.projected hy.projected

variable [TestAPI]

lemma hot_square {x y v} (hv : Tendsto (fun n => inertia (s n)) U.f (𝓝 v))
    (hx : d.Radiate E s a x) (hy : d.Radiate E s b y) :
    dist x y ^ 2 = v * (a-b)^2 := by

  obtain ⟨p,hp⟩ := h.nonempty
  exact (h.reflect p).square (d.rig.neutral _) x y fun t ht =>
    ((h.live hp).square (hx hp t ht) (hy hp t ht) (red_square U p _ hv ..)).trans
      (by ring)

lemma hot_wire {x} (hx : d.Radiate E s a x) (g : GA s t) :
    d.Radiate E t a (B.R.generic.act (d.rig.iso g) x) := by
  intro p hp z hz
  rw [← LMS.act_dilate, LMS.Solar.map_act]
  apply (h.live hp).wire (hx hp z hz)
  filter_upwards [(sky_n U p).eventually (Stack.show_some g),
    red_wire U p s t (z*a)] with j hj k
  exact ⟨_,hj.choose_spec,k _⟩

lemma hot_pair {x y} (hx : d.Radiate E s a x) (hy : d.Radiate E t a y) :
    d.Radiate E (s ⋄₉ t) a
      (B.R.generic.act (d.rig.mulIso s t) (B.R.generic.mul x y)) := by
  intro p hp z hz
  rw [← LMS.act_dilate, LMS.Solar.map_act, ← LMS.mul_dilate, LMS.Solar.map_mul]
  exact (h.live hp).congr ((h.live hp).couple (hx hp z hz) (hy hp z hz))
    (red_pair U p s t _)

lemma hot_lock {x y} (hx : d.Radiate E s a x) (hy : d.Radiate E t b y)
    (hb : b ≤ a) (g : GA (s ⋄₉ t) (s ⋄₉ t))
    (hg : ∀ᶠ n in U.f, ∃ g', Stack.Shows n g g' ∧
      ∀ᶠ k in haze.f, ∀ (x : (s n).flat k × (t n).flat k), (g'.rep k x).1 = x.1) :

    let z := B.R.generic.act (d.rig.mulIso s t) (B.R.generic.mul x y)
    B.R.generic.act (d.rig.iso g) z = z := by
  obtain ⟨p,hp⟩ := h.nonempty
  apply (h.reflect p).reflect (d.rig.neutral _)
  intro z hz
  rw [← LMS.act_dilate, LMS.Solar.map_act, ← LMS.act_dilate, LMS.Solar.map_act,
    ← LMS.mul_dilate, LMS.Solar.map_mul]
  have k := (h.live hp).couple (hx hp z hz) (hy hp z hz)
  refine (h.live hp).eq ((h.live hp).wire k ?_) k (.of_forall fun _ => rfl)
  filter_upwards [(sky_n U p).eventually hg,
    red_lock U p s t (mul_le_mul_of_nonneg_left hb hz)] with j hj hj'
  obtain ⟨g', ha, hb⟩ := hj
  exact ⟨g', ha, hj' _ hb⟩

end Broadcasting
end Console
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
