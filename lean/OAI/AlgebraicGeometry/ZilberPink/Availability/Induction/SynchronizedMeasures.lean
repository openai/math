module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.Subquotients
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Sector
public import OAI.AlgebraicGeometry.ZilberPink.Transport.SynchronizationMaps

/-! Our live rig: meter on a protocol with synchronization link. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport
open Function

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open scoped LaurentSeries

structure LinkedProtocols (S : Scale) where
  good : S.Good
  pool (p) : S.Pool p
  normal (x : S.Visitor) : x.phase.Normal
  home : S.Visitor
  zero : home.phase.turn = 0

omit M [Arith M] [BandRules M] [AutWorld M] in
lemma patchbay : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] (S : Scale),
    S.Good → Nonempty (LinkedProtocols S) := by
  eventually M =>
  intro _ _ S g
  obtain ⟨p⟩ := ‡Scale.Good.pick g
  obtain ⟨v,_,_,h⟩ := ‡Scale.Visitor.exists_turn p ⟨le_rfl,g.width⟩ 0
  exact ⟨⟨g,fun p => Classical.choice (‡Scale.Good.pool g p),
    fun x => ‡Scale.Phase.normal g x.phase,v,h⟩⟩

structure LinkedMeasurements (S : Scale) (v : ℕ) (N : ℕ → ℕ) extends LinkedProtocols S where
  P : Protocol S
  L : P.Link
  meter (q : P.GridSite) : Measure S.k q.β v N q.board

open scoped LaurentSeries

namespace LinkedMeasurements
variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} (r : LinkedMeasurements S v N)
variable {X : ComparisonFamily S.diagram i} {D : S.Pick → GL i (★ℝ)} {F : ModuleFlag S.K⸨X⸩ i}

abbrev broadcast : Broadcast S v N where
  good := r.good
  U := r.L.send
  refpt := r.home.p
  picks := Protocol.GridSite.pick
  β d := d.β
  window d := d.window
  meter := r.meter

abbrev mixer : InductionData S v N r.P.Tick where
  good := r.good
  huge := r.good.k
  b := r.P.samples
  β t := t.seat.β
  d t := r.meter t.seat
  traffic := r.L.sample
  window t := t.seat.d.window
  origin := r.home.p
  pick t := t.seat.p
  turn t := t.phase.turn
  smoke t := some t.phase.sector
  light t _ h := by
    cases h
    exact ((r.normal t.visitor).cost.relax .costPoly)

abbrev see (F : ModuleFlag S.K⸨X⸩ i) (t : r.P.Tick) :=
  (r.pool t.seat.p).view F (t.visitor.wet r.good)

abbrev Sampled (X : ComparisonFamily S.diagram i) (F : ModuleFlag S.K⸨X⸩ i) (D) :=
  r.mixer.Heard X D (r.see F)

end LinkedMeasurements
end OAI.AlgebraicGeometry.ZilberPink.Availability
