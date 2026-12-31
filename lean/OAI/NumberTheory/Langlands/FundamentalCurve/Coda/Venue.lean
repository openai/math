module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Curtain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Income
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Panel
public import OAI.NumberTheory.Langlands.HostSetup
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps

/-! # Ensuring gala and number -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

open Renewal Garden
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable [Division]
variable {d : Type} [Fintype d]

theorem gardenia {F : Parade P L G d} (h : F.Valid l m s) :
    Gardenia l m s Set.univ F where
  toBadge := h.badge
  domain := .univ
  zero := Set.mem_univ _
  generates := completed_univ
  start := h.score.zero
  tape := by
    intro w
    rw [Set.univ_inter]
    exact fun ne => h.tape ne
  slot := h.slot

variable [R.NeutralTensor]

structure Venue (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R) : Prop
    extends Host l m s where
  turf : Terrain l m s
  gala {d : Type} [Fintype d] {F : Parade P L G d} :
    F.Valid l m s → Gala l m s Set.univ F

variable [Division.Laws] [PencilExtension.{0}]

theorem Venue.number (k : Venue l m s) {v : ListOf m s d} {F : Parade P L G d}
    (h : F.Realizes l m s v) : Number l m s v F := by
  refine ⟨k.gala h.toValid,h,?_⟩
  intro w f hf hp x
  apply Subtype.ext
  change _ • (m.D.sub.hvec s false (panel F m false w f) x).val = _
  rw [(k.guest h.toValid).mark_eq false w hf hp]
  exact h.vec w hf hp x

variable [SetupPricesAPI] [ProvisionAPI] [RatesAPI] [SlotsAPI]
variable [HaveTapeExact] [HaveTapeDepth] [Jet.SetupAPI]
variable [DanceFloorAPI] [HeightAPI] [PennantAPI] [ParadeAPI] [ParadeLiftAPI]

theorem venue (h : l.RunSetup m) (hs : s.Valid) : Venue l m s := by
  have turf := terrain ⟨h.toUnitPhase,h.ambient⟩ hs
  exact ⟨h.host hs,turf,fun valid => gala turf (gardenia valid)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
