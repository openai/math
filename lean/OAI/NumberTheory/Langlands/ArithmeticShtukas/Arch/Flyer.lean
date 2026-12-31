module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Beam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.Arena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Bridge
public import OAI.NumberTheory.Langlands.DonorLaws

/-!
# Horizontal flights and calibration
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture SSP

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

/-- The chart for any row/frame of motion parameters from horizontal
G to horizontal R. Can be fed either a raw donor motion or stabilizer-
adjusted version. -/
@[expose] def streak {J : Type} (h : J → s.Packet → W.T.Z) :
    SSP.Chart J (W.gdress S s).position W.rdress.position :=
  fun j => air (W.gdress S s) W.rdress (W.τ s) (Hall.extend (h j))

variable [W.B.Valid] [W.T.Valid] [ArenaAPI]

theorem moves {J : Type} (V : UFrame J) (h : J → s.Packet → W.T.Z)
    (esc : W.T.Escapes (Hall.extend ∘ h) V.f) :
    Chart.Moves V (streak W S s h) :=
  ArenaAPI.moves (W.fdress s) W.rdress (W.gdress S s)
    (W.τ s) _ _ esc

open _root_.Filter

/-- Offers at any fixed stage. Recovery only at large levels. -/
theorem offers [WinningPolicy W.T.K] {E : RaceFrames} [E.fieldF.CI]
    (h : E.Field → s.Packet → W.T.Z)
    (esc : ∀ p, W.T.Escapes (fun i => Hall.extend (h ⟨p,i⟩)) E.cupF.f)
    {Λ : Type} [Finite Λ] {r : Race Λ E W.rdress.console.w} (src : r.Source)
    (recov : ∀ᶠ S' in atTop, r.Recovery (streak W S' s h))
    {core} (bank : W.store.Bank core) :
    r.Offers (streak W S s h) core := by
  refine ArenaAPI.offers (W.fdress s) W.rdress (W.gdress S s)
    (W.τ s) (Hall.extend ∘ h) esc src ?_ bank
  intro l
  obtain ⟨u,le⟩ := WinningPolicy.cofinal l
  obtain ⟨S',hu,r⟩ := ((eventually_ge_atTop u).and recov).exists
  rw [l.ker_proj] at le
  exact ⟨W.lock S',W.gdress S' s,(policyLevel_antitone hu).trans le,r⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture SSP

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

open _root_.Filter

variable [VelocityKit.{0}] {I J : Type} {U : UFrame I} {V : UFrame J}

theorem fly_beam (b : U.Branch V) (h : J → s.Packet → W.T.Z)
    (dne : W.hall.Done (W.gdress S s) b (fun _ => W.rlook)
      (fun _ j => (W.τ s).fspec (W.lock S) (h j))) :
    Beam W.hall (W.gdress S s) W.rdress (streak W S s h) ((W.traffic S s).fly b h) :=
  dne.mono fun _ p => ray W.hall (W.gdress S s) W.rdress _ p

open Galley

/-- Clearance through the K leg: one entrant e (constant through
main years I,source), its reflection a through angular years J
(target). Escapes and clearance only through those angular years. -/
theorem left_tune [W.B.Valid] [W.T.Valid] [ArenaAPI] (U : UFrame I) (V : UFrame J)
    (h : J → s.Packet → W.T.Z)
    (esc : W.T.Escapes (Hall.extend ∘ h) V.f)
    (beam : Beam W.hall (W.gdress S s) W.rdress (streak W S s (fun x => h x.2))
      ((W.traffic S s).fly (.left U (fun _ => V)) (fun x => h x.2)))
    {m} (hm : Snug (tile W.hall) m)
    (e a) (clear : ClearsOne V (streak W S s h) e a) (F x y) :
    Tune ((W.traffic S s).fly (.left U (fun _ => V)) (fun x => h x.2)) F x y
      ((dial W.hall (W.gdress S s) hm).note (fun _ => e))
      ((dial W.hall W.rdress hm).note (fun j => a j.2)) := by
  refine Beam.tune W.hall (W.gdress S s) W.rdress beam ?_ hm _ _ ?_ F x y
  · exact .of_forall fun _ => moves W S s _ _ (fun _ _ d => esc _ _ d)
  · exact .of_forall fun _ => clear

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
