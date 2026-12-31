module

public import OAI.NumberTheory.Langlands.WindroseStep
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hourglass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Test
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Numeric specifications of the twin beam comparison

* `vol` is the volume of Ω in the pairing.
* Normalize raw pairing by dividing by κ(b) C, where κ is
  determined by the station's contact speed; at an exact-q pilot
  this means the speed at the center of b **at zero reference**.
* In price launches use half the blade plate height (`Step`).

These specifications do not depend on b.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Aero Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

/-- Specifications, uniform for all short sparks. -/
structure Droit where
  d : ℕ
  blade : Plate d 0
  height : ℚ
  high : 0 < height
  ready : blade.Ready height
  vol : ℝ
  C : ℂ
  vol_pos : 0 < vol
  ne : C ≠ 0

def gain (b : Spark g) :=
  g.clock.kappa 0 (g.clock.speed b.center)

lemma gain_pos (b : Spark g) : 0 < gain b :=
  g.clock.kappa_pos 0 (g.clock.speed_pos _)

abbrev speed (b : Spark g) := g.clock.speed b.center

lemma recut_gain (b : Spark g) (r) :
    g.clock.kappa r (speed (b.atTurn r)) = gain b := by
  unfold speed
  rw [show (b.atTurn r).center = g.clock.shift r b.center from rfl,
    funext (g.clock.speed_shift b.center r)]
  have h := g.clock.kappa_shift 0 r (g.clock.speed b.center)
  rw [zero_add] at h
  exact h

lemma box_gain {q p : Pole g K} (a : Pilot q p) (b : Spark g) :
    g.clock.kappa a.v.r (speed (a.box b)) = gain b :=
  recut_gain b a.v.r

namespace Droit

variable (s : Droit)

abbrev fee := s.height / 2

lemma fee_pos : 0 < s.fee := half_pos s.high

def unit (b : Spark g) : ℂ := (gain b : ℂ) * s.C

lemma unit_ne (b : Spark g) : s.unit b ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (gain_pos b).ne') s.ne

def meter : Meter where
  I := s.blade.Pin
  J := s.blade.Pin
  fi := Fintype.ofFinite _
  fj := Fintype.ofFinite _
  y i := s.blade.notch (s.blade.pin i)
  x i := s.blade.notch (s.blade.pin i)

def dial : Dial where
  m := s.meter
  c := Hourglass.weight s.vol s.C 100
  pos := Hourglass.weight_pos s.vol_pos s.ne (by norm_num)

lemma rho (r) (y x : Spark g) :
    s.dial.m.rho r y x = Hourglass.cost s.blade r (light x) (light y) := by
  let := Fintype.ofFinite s.blade.Pin
  simp only [Hourglass.cost,finsum_eq_sum_of_fintype]
  rfl


def threshold (b : Spark g) := ‖s.unit b‖ * (Extreme.unitMass g.d / 2)

lemma threshold_pos (b : Spark g) : 0 < s.threshold b :=
  mul_pos (norm_pos_iff.mpr (s.unit_ne b)) (half_pos (Extreme.unitMass_pos g.d))

lemma opened (b : Spark g) {c z : ℂ} (h : Extreme.unitMass g.d / 2 < ‖z‖)
    (e : c = s.unit b * z) : s.threshold b ≤ ‖c‖ := by
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)

/-- Convenience constructor at a permitted height. -/
def pick [GridAPI] (d : ℕ) {vol : ℝ} {C : ℂ} (v : 0 < vol) (c : C ≠ 0) : Droit :=
  ⟨d, _, _, Plate.height_pos _, (Plate.here d).ready, vol, C, v, c⟩

end Droit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
