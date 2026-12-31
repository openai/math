module
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroTime -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Setting of a splice

We fix the bin, frequency exponent, coupling and prices, determining the
optical window. The bin may be a free one; then we still use a window,
but both section traces are at the same interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price
open Run
open Ep (K H)

variable [Epoch]

/-- Shutter exponent. -/
@[price_unfold] def δ : ℝ := Ep.a * Ep.dr

/-- Coefficient cost exponent used for optical windows. -/
@[price_unfold] def cost : ℝ := Ep.a * 10000

theorem region_rates [Ladder] (R : Region) :
    0 < δ ∧ 1000 * δ < R.soft ∧ R.base < Ep.a := /-impl-/ by
  cases R <;> simp only [Region.soft, Region.mesh, Region.base] <;> price only

omit [Epoch] in
theorem subpower_mag {S G : Scale} (h : G.Bd 0 S.val) : G.Mag 0 S.val := /-impl-/
  ⟨h, .of_ge (by evt []; rw [Real.rpow_zero]; price only [S.one_lt])⟩

/-- Fixed parameters during one splice. In particular, `x` is an upper
frequency exponent (used to fix prices), `m` the actual frequency exponent. -/
structure Stage (R : Region) (k : Shape) where
  c : Clock
  C : ℋ (Coupler k)
  x : ℝ
  m : ℝ
  bin : ℋ (Bin R)
  ladder : Ladder
  floor : R.base ≤ x
  coupler : Coupler.Good R C
  range : m ∈ Set.Icc (R.base / 2) x
  valid : Bin.Valid c m bin
  /-- Waist exponent (for window Scene; unrelated to packet width `R.h`). -/
  h : ℝ
  waist : K.Mag (-h) bin.deck.ℓ
  hGe : Ep.a * 0.8 ≤ h
  hLe : h ≤ Ep.a * 0.98

namespace Stage

variable {R : Region} {k : Shape} (s : Stage R k)

abbrev win [Cur] : Window where
  deck := s.bin.deck
  radius := s.c.S.val⁻¹ / 10
  τ := -s.bin.M
  start := s.bin.entry
  loss := K.val ^ R.soft
  cost := H.val ^ (10000 : ℝ)

/-- Coupler on this window: as with the medium, use host data if free. -/
def C' [Cur] : Coupler k := s.C.localize s.bin.free

/-- Scale and domain conclusions needed to invoke window transmission. -/
structure Ready : Prop where
  pos : 0 < δ
  shutter_le : δ ≤ R.soft
  soft_le : 10000 * R.soft ≤ s.m
  waist_ge : 1000000 * R.soft ≤ s.h
  cost_ge : 3 * s.h ≤ cost
  carrier : K.Mag s.m s.win.τ
  shutter : K.Mag (-δ) s.bin.deck.w
  loss : K.Mag R.soft s.win.loss
  cost : K.Mag Splice.cost s.win.cost
  small : Ev (0 < s.win.radius ∧ 10 * s.win.radius ≤ 1)
  room : Ev (Metric.ball 0 (8 * s.win.radius) ⊆ s.bin.deck.dom)
  radius : K.Mag 0 s.win.radius
  entry : Ev (s.bin.entry ∈ s.win.buffers)
  exit : Ev (s.bin.exit ∈ s.win.buffers)

theorem radius_mag_of_sub {G : Scale} (h : G.Bd 0 s.c.S.val) : G.Mag 0 s.win.radius := /-impl-/ by
  simpa only [neg_zero, sub_zero] using
    (subpower_mag h).inv.div (G.const_mag (show (10 : ℝ) ≠ 0 by norm_num))

theorem ready : s.Ready := /-impl-/ by
  have := s.ladder
  have fees := region_rates R
  exact {
    pos := fees.1
    shutter_le := by price only [fees]
    soft_le := by price only [fees, s.range.1]
    waist_ge := by price only [fees, s.hGe]
    cost_ge := by price only [s.hLe]
    carrier := s.valid.freq.neg
    shutter := by simpa only [δ, neg_mul] using s.valid.stage.width
    loss := K.pow_mag _
    cost := Ep.H_mag.mp (H.pow_mag _)
    small := by
      evt []
      dsimp only [win]
      price only [s.c.S.one_lt]
    room := by
      evt [s.valid.stage.room] with hr
      intro x hx
      refine hr (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans ?_))
      dsimp only [win]
      price only [s.c.S.one_lt]
    radius := s.radius_mag_of_sub s.valid.clock.scope.sub
    entry := by
      evt [s.valid.stage.scales] with hyp
      simp only [Window.buffers, Bin.entry, Set.mem_ofPred_eq]
      price only [hyp.2.2.1]
    exit := by
      evt [s.valid.stage.scales] with hyp
      simp only [Window.buffers, Bin.exit, Bin.entry, Set.mem_ofPred_eq]
      split <;> price only [hyp.2.2.1]
  }

/-- Packaging the bin as a window scene for transmission. -/
abbrev scene : Window.Scene s.win where
  K := K
  m := s.m
  δ := δ
  h := s.h
  σ := R.soft
  c := cost
  table := s.valid.stage.toTable
  waist := s.waist
  __ := s.ready

theorem admits : s.scene.Admits s.C' := /-impl-/ by
  exact s.coupler.fits_local s.valid.clock.scope.margin s.valid.stage

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
