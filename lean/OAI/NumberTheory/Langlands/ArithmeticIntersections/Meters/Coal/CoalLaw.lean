module

import OAI.NumberTheory.Langlands.LMS.GaussMix
import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.CoalSwitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Drawer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup.LineupSeam

/-!
# Gaussian heat, even off registers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Geometry.Langlands

open Measurements Epoch Filter Cuts Lineup Real
open scoped SG
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

open ProbabilityTheory
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
variable {w : Stand L e} {k : w.film.price.Recovery}

variable {S T : Floor}
variable [Nontrivial N] [VerticalSystem] [TestAPI]
open Patchwork Specs

variable [LocalScene.RecordIncrement] (sc : w.Scans k)
include sc
open MeasureTheory

lemma transfer (h : mass S = mass T) {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    displacement (mark w k S x) (mark w k S y) =
      displacement (mark w k T x) (mark w k T y) := by
  obtain ⟨g,hg⟩ := switch h
  have j := k.S.displ_act (L.sensor.iso g) (stove w k S T 0 x) (stove w k S T 0 y)
  rw [hg.send sc hx, hg.send sc hy] at j
  unfold stove at j
  rwa [k.S.displ_act,k.S.displ_act,k.convolution,k.convolution,
    displacement_self, displacement_self, k.S.mass, k.S.mass,
    ENNReal.ofReal_one, one_smul,Measure.conv_dirac_zero,Measure.dirac_zero_conv] at j

variable {stockN : Counts} [StackBook stockN]
include stockN

theorem gaussian (ok : w.Valid) (S : Floor) {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    displacement (mark w k S x) (mark w k S y) =
      gaussianReal 0 (mass S * (x-y)^2).toNNReal := by
  let X := Lab.ofFinite Bool
  let P := Drawer.spool (mass S / log (Nat.card X))
  have hp : 0 < log (Nat.card X) := by
    change 0 < log (Nat.card Bool)
    exact log_pos (by simp)
  have h : mass S = P.rate * log (Nat.card X) := by
    rw [Drawer.spool_rate (div_nonneg (size S).nonneg hp.le),div_mul_cancel₀ _ hp.ne']
  have eq : mass S = mass (P.roll X) :=
    h.trans (P.single.size X ()).symm
  rw [transfer sc eq hx hy, ← emit, ← emit,h,mul_assoc]
  exact (Lineup.letters ok sc X P (letters e X hx hy)).2

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
