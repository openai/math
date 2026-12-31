module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Revival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Beam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ward
public import OAI.NumberTheory.Langlands.DonorLaws

/-!
# Revue

One chosen palette, supplied with the geometry, gates for era flights,
and pin display (Flint) for table wages.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open LatticeModifications Emission Supply Lab Telemetry Galley Galley.Brine SSP Arch
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {x : Brine K Ω U} {y : Brine K Ω V} {b : U.Branch V}
  {T : Theme I} {T' : Theme J} {L : Layout Ω}
  (p : Port x T) (p' : Port y T') (a : Shift (p.years L) b (p'.years L))

/-- Takeoff criterion with uniform castor. -/
def Runways (g : Gate x.W y.W) : Prop :=
  ∃ k, ∀ i j, (a.calendar.scope i j).Whole →
    ∃ R : Runway (p.bow i) (p'.bow j) g (a.calendar.scope i j), R.k = k

variable {m : Ω.Move}

/-- Gate and prize at a precise core, realizing flint at a precise
payment. Fixed sourcing pose pair but accepting arbitrary drift
peg (provided permitted for that peg). -/
def Refrain (core : Ω.Region) (hm : Snug L m)
    (c : Seal.Mode) (F : Face) (i : T.Records) (j : T'.Records)
    (q : (vessel p' L c F j).D.Obj → ℂ) : Prop :=
  ∃ (Λ : Type) (_ : Finite Λ) (g : Gate x.W y.W) (prize : Prize Λ g b.base core),
    Runways p p' a g ∧
    ∃ z ∈ (orth F).tube, (∀ i, 1 ≤ (z i).im) ∧
    ∀ (R : Runway (p.bow i) (p'.bow j) g (a.calendar.scope i j))
      (perm : Permit p p' a c F i j)
      (peg : AirPeg a c F i j),
      Flint (drift p p' R perm peg) prize hm z q

end

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

variable (E : Estate (straight W.street .direct)) (b : Spark g) (c : Multiplier)
variable {q : Aero.Pole g W.T.K} {I J Δ : Type} {p : J → Aero.Pole g W.T.K}
variable (U : UFrame I) (V : UFrame J) (ws : Routes p q I) (A : UFrame Δ)
variable (core : W.store.Region) {m : W.store.Move} (hm : Snug (tile W.hall) m)

abbrev dress := W.gdress g.S₀ (.last g.N_pos)
abbrev traffic := W.traffic g.S₀ (.last g.N_pos)

/-- One tour. Data arguments are explicitly visible to let
users coordinate related errands on the same tour. -/
structure Repertoire : Prop where
  ci : U.CI
  indices : V.CI
  delay : A.CI
  distinct (j) : q.d.p ≠ (p j).d.p
  ok (j) : (ws j).OK U
  fits (j) : (ws j).Fits b
  withdraws : Withdraws E b c U V ws A
  refrain (s : Trip (dress W) mainU) (t : Trip W.rdress (tableF U V A)) :
    Refrain
      (outlet W.hall _ s) (outlet W.hall _ t) (L := tile W.hall)
      (tableShift U V A (traffic W) ws)
      core hm .direct b.face
      (foyer (W.G g.S₀ (.last g.N_pos)) b).data
      (tableSlow U V A (traffic W) b ws).data
      (TableWage E b c U V ws A)

variable (q)

/-- A tour chosen to authorize one bank and one stock dial. -/
def Revue : Prop :=
  ∃ (I : Type) (U : UFrame I) (p : ℕ → Aero.Pole g W.T.K) (ws : Routes p q I)
    (Δ : Type) (A : UFrame Δ),
    Repertoire W E b c U UFrame.omega ws A core hm

class RevueLaw : Prop where
  opens
    {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} [W.B.Valid] [W.T.Valid] [WinningPolicy W.T.K] [HasDonors g W.T.K]
    {E : Estate (straight W.street .direct)} {b : Spark g} {c : Multiplier}
    {q : Aero.Pole g W.T.K} {core : W.store.Region} {m : W.store.Move}
    (years : W.Executed) (sum : Summer E) (fare : UniformFare E b)
    (plays : E.Plays) (hush : ¬ E.Audible) (short : b.Short)
    (prize : PrizeSensors E q b c)
    (bank : W.store.Bank core) (hm : Snug (tile W.hall) m) :
    Revue W E b c q core hm
