module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SwellCurve
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatPhys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.MarqueeCrest

/-!
# Literal tent and exact steepening
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements _root_.Filter Lantern Arith
open scoped _root_.Topology

variable [VerticalSystem] [TestAPI] [Pricing]

variable [ReadingGlow] {u : BX.Basis}
variable {T : PlaceTower} {E : Finset Nat.Primes}

open Physical
variable (d : DialWeight u.single) (t w : PosReal) (x : Reading)

def swell (x : Reading) (t w : PosReal) (σ : Rise) := t * w * deficit σ x.a x.b

omit [VerticalSystem] [TestAPI] [Pricing] [ReadingGlow] in
theorem swell_lim {Z : Type} [MetricSpace Z] (a : Rise → Z) (b : Z) (k : ℝ)
    (h : ∀ σ, dist b (a σ)^2 = k * swell x t w σ)
    {r : ℕ → Rise} (hr : Tendsto (fun n => (r n).val) atTop atTop) :
    Tendsto (a ∘ r) atTop (𝓝 b) := by
  have d := ((deficit_tendsto x.a_pos (x.a_pos.trans x.lt) hr).const_mul
    (t.val * w.val)).const_mul k
  rw [mul_zero,mul_zero] at d
  rw [tendsto_iff_dist_tendsto_zero]
  have e := d.sqrt
  rw [Real.sqrt_zero] at e
  refine e.congr (fun n => ?_)
  change Real.sqrt (k * swell x t w _) = _
  rw [← h,Real.sqrt_sq dist_nonneg,dist_comm]
  rfl

lemma award_swell (p : Nat.Primes) (r : NNReal) (σ : Rise) :
    Tendsto (fun j => dist ((award d t w x .sharp).glimpse p r j)
      ((award d t w x (.tent σ)).glimpse p r j)^2) (sky u.U p)
      (𝓝 (r.val^2 * swell x t w σ)) :=
  (d.drum t).sky_swell _ (tendsto u w) x σ p r.prop

namespace Seat

variable {p : Nat.Primes} {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
variable (l : Seat T u.U p S)

def gust (r : NNReal) (c : Crest) := l.read ((award d t w x c).glimpse p r)

/- Precisely `porch.shot` at sharp. -/

variable (hp : p ∈ E)
include hp

omit [Pricing] in
lemma sees_gust (r : NNReal) (c : Crest) :
    l.Sees ((award d t w x c).glimpse p r) (l.gust d t w x r c) :=
  l.sees ((award_sailed d t w x c).affordable (award_listed d t w x c) hp r.prop)

theorem gust_swell (r : NNReal) (σ : Rise) :
    dist ((l.porch d t w).shot x r) (l.gust d t w x r (.tent σ))^2 =
      r.val^2 * swell x t w σ :=
  l.square (l.sees_gust d t w x hp r .sharp) (l.sees_gust d t w x hp r _)
    ((award_swell d t w x p r σ).mono_left l.sky)

omit [Pricing]

lemma snow_gust (r : NNReal) (c : Crest) : Snow 0 (l.gust d t w x r c) :=
  l.snow_read ((award_sailed d t w x c).affordable (award_listed d t w x c) hp r.prop)

/-- Speeds at literal node samples, for the additional physical readings. -/
lemma gust_square (h h' : NNReal) (c : Crest) :
    dist (l.gust d t w x h c) (l.gust d t w x h' c)^2 =
      (t * (w * x.mass c)) * (h.val - h'.val)^2 := by
  refine l.square (l.sees_gust d t w x hp h _) (l.sees_gust d t w x hp h' _)
    (Tendsto.mono_left ?_ l.sky)
  obtain ⟨k,_,_,tb,e⟩ := award_sailed (E := E) d t w x c
  apply ((tb.comp (sky_n _ p)).mul_const _).congr'
  filter_upwards [(sky_n _ p).eventually e, sky_shines u.U p,
    (sky_M u.U p).eventually (eventually_ge_atTop (h.val*k)),
    (sky_M u.U p).eventually (eventually_ge_atTop (h'.val*k))] with j q hj m m'
  specialize q j.ear.listener hp
  symm
  exact hj.scans.dist_sq (j.L.sensorRow _) (q.tame h.prop m)
    (q.tame h'.prop m') (q.travel h.prop h'.prop m m')

end Seat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
