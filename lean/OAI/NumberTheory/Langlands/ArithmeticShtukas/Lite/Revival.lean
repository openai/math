module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.ScanSleeve
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Plays

/-!
# Lite activation statement

From prizes to a revival: one sponsor-backed race with the Lab
silence property. Silence is a response to any eligible upgrade,
at the level of specializations of annual plays; only at the table
do we ask for palette packed over the whole timeline.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications _root_.Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
open Emission Lab
open SSP
open scoped Ac
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {o : Seal.Mode}
variable {b : Spark g} {Pose : Type}

def UniformFare (E : Estate (straight D o)) (b : Spark g) : Prop :=
  ∃ M, ∀ p : Aero.Pole g K, Fare E b p.d p.good M

variable (E : Estate (straight D o)) {q : Aero.Pole g K} (b : Spark g) (c : Multiplier)
variable {J : Type} {p : J → Aero.Pole g K}
variable {I : Type} (U : UFrame I) (V : UFrame J)

abbrev Routes (p : J → Aero.Pole g K) (q : Aero.Pole g K) (I : Type) :=
  ∀ j, Wave g (.last g.N_pos) q.d (p j).d I

variable (ws : Routes p q I)
variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {Ω : Store.{0}} {B : Stock H Ω}
variable (k : Arch.Knob (D.R.years Unit) (Shelf B))
variable {Λ : Type} [Finite Λ] (r : Race Λ (dial U V) B)

/-- Tune through a lab upgrade. -/
def Replays {S : Finset Nat.Primes} (e : Upgrade
    (D.G g.S₀ (.last g.N_pos)) (D.G S (.last g.N_pos)))
    (j : J) (f : Cup I → Shelf B) : Prop :=
  let leg := D.traffic S (.last g.N_pos)
  let pad := (ws j).labSlow U e leg b
  ∃ a, Arch.Tune ((ws j).labShift U leg) b.face (e.dais b).data pad.data a
    ((k.pull (fun _ => ())).note (fun i => f i.2))

variable {Δ : Type} (A : UFrame Δ)

def TableWage :=
  slowPay E (fun j => (p j).good) ws b c U V A

omit [Finite Λ] [Serre.Available] in
/-- Change the play interface. -/
abbrev replay {X Y : Type} (P : Panel Λ X) (cmd : Y → Mor P.W P.W) : Panel Λ Y :=
  { P with play := cmd }

/-- Sensors at the table, compatible with the race. -/
def Finalists : Prop :=
  let t := Stage.last g.N_pos
  let G := D.G g.S₀ t
  let u := D.traffic g.S₀ t
  let endPad := tableSlow U V A u b ws
  let annual := D.R.years (Table I J Δ)
  let frame := tableF U V A
  ∃ (front : Dish Λ (G.years _) mainU o b.face (foyer G b).data)
    (back : Dish Λ annual frame o b.face endPad.data)
    (z : b.face → ℂ),
    Air front back (u.fly (tableBranch U V A) (timing ws Δ).wind) ∧
    z ∈ (orth b.face).tube ∧ (∀ i, 1 ≤ (z i).im) ∧
    let P := server back (rates annual frame o b.face endPad.data z)
      (TableWage E b c U V ws A) (k.pull (fun _ => ()))
    P.price.Regular ∧ (∃ C, P.Capped C) ∧
      ∀ (v : B.F.Scales 1) (σ : Session ((dial U V).tableF A) B v)
        (cmd : Shelf σ.stock → Mor P.W P.W),
        (∀ a, cmd (entry σ a) = P.play a) → r.Matches (t := σ) (replay P cmd)

def Withdraws : Prop :=
  (straight D o).D.ScanSleeve (X := headF V A) (U' := fun _ => cupF U) (D.R.years _)
    (.id (tableF U V A)) b.face (tableFast D.R U V A b ws).data
    (fastPay E (fun j => (p j).good) ws b c U V A)
    (fun i => cupPay E (p i.2.2).good (ws i.2.2) b c U)

/-- Revival package. Race, upgrade response and finale over arbitrary dials. -/
structure Revival : Prop where
  ci : U.CI
  ok (j : J) : (ws j).OK U
  fits (j : J) : (ws j).Fits b
  source : r.Source
  silent {S : Finset Nat.Primes} (inc : g.S₀ ⊆ S)
    {e : Upgrade (D.G g.S₀ (.last g.N_pos)) (D.G S (.last g.N_pos))}
    (he : e.OK S (D.traffic g.S₀ _) (D.traffic S _))
    (j : J) (away : (p j).d.p ∉ S)
    (x : Λ → Cup I → Shelf B)
    (h : ∀ l, Replays b U ws k e j (x l)) : r.Silent j x
  finalists {Δ : Type} (A : UFrame Δ) : Finalists E b c U V ws k r A
  withdraws {Δ : Type} (A : UFrame Δ) : Withdraws E b c U V ws A

def Awakes (p : J → Aero.Pole g K) (q : Aero.Pole g K) : Prop :=
  ∃ (I : Type) (U : UFrame I) (ws : Routes p q I)
    (Λ : Type) (_ : Finite Λ) (r : Race Λ (dial U V) B),
    Revival E b c U V ws k r

class RevivalAPI : Prop where
  awakes
    [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {D : Street g K L} {o : Seal.Mode}
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {Ω : Store.{0}} {B : Stock H Ω}
    {b : Spark g} {q : Aero.Pole g K} {E : Estate (straight D o)}
    {c : Multiplier} {k : Arch.Knob (D.R.years Unit) (Shelf B)}
    (sum : Summer E) (fare : UniformFare E b)
    (plays : E.Plays) (hush : ¬ E.Audible) (short : b.Short) (full : k.Full)
    (prize : PrizeSensors E q b c)
    {J : Type} (V : UFrame J) (p : J → Aero.Pole g K) (hne : ∀ j, q.d.p ≠ (p j).d.p) :
    Awakes E b c V k p q
