module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Pads
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Toll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch

/-!
# Wages for a Lite itinerary

Formula at stop = cup = lab via the second appointment.
Formula at table: fast sheet via `Venue.bill` from cup; slow sheet
via walk to fast.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {b : Spark g} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : Wave g s q p I}

def glare (w : Wave g s q p I) (b : Spark g) (i : I) (J : Type) :=
  (b.atTurn (w.x.lag i)).both J

def tint (w : Wave g s q p I) (i : I) := w.x.lag i - w.y.lag i
def glimpse (w : Wave g s q p I) (i : I) {J : Type} : LongVisit g K J :=
  ⟨p, fun _ => w.y.visit.k i⟩

open Emission Lab
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {E : Estate D}

/-- Long combined pledge, including wages. For a single leg. -/
def wages (E : Estate D) (hp : p.p ∉ g.S₀) (w : Wave g s q p I) (b : Spark g)
    (μ : I → Multiplier) (i : D.R.Pad U) :
    (D.R.hub D.D b.face i).C.Obj → ℂ :=
  (D.Q p hp).toll (D.r p hp) (E.a p hp) μ b.face (w.sked.pal b) w.y.visit i

def flashPay (E : Estate D) (hp : p.p ∉ g.S₀) (w : Wave g s q p I) (b : Spark g)
    (k : I) (μ : J → Multiplier) (i : D.R.Pad V) :
    (D.R.hub D.D b.face i).C.Obj → ℂ :=
  (D.Q p hp).toll (D.r p hp) (E.a p hp) μ b.face (glare w b k J) (glimpse w k) i

structure Summer (E : Estate D) : Prop where
  sunny : D.Sunny
  comfort (p hp) : (D.Q p hp).LagLodge (E.a p hp)

/-- Uniformity condition needed from width-bounded voucher sources. -/
def Fare (E : Estate D) (b : Spark g) (p : Donor K) (hp : p.p ∉ g.S₀) (M : ℝ) :=
  ∀ᶠ X in 𝓝 b.colors, ∀ k r, 0 ≤ k → 1 ≤ r →
    (E.a p hp).Voucher M b.face b.union (g.plainLag (D.Q p hp).scope k X) r

omit [Serre.Available] in
/-- Era pads can grant smaller visible face. -/
lemma partial_pad {T : Theme I} {A : T.Patch} {i : T.Pad U}
    (hi : A.Apt b.union b.union i) : A.Apt b.face b.union i where
  pal := ⟨b.sub_union.trans hi.pal.1, hi.pal.2⟩
  valid := hi.valid
  time := hi.time
  small a ha := by
    obtain ⟨x, hx, h⟩ := hi.small a ha
    exact ⟨x, ⟨b.sub_union.trans hx.1, hx.2⟩, h⟩
  top := hi.top
  works := hi.works

section
variable (E) (hp : p.p ∉ g.S₀) (w : Wave g s q p I) (b : Spark g) (c : Multiplier)

abbrev stopPay (k : I) := flashPay E hp w b k (fun _ => c) (w.stopPad D.R b k)
abbrev cupPay (U : UFrame I) := wages E hp w.cup b (fun _ => c) (w.cupPad D.R U b)
abbrev labPay (U : UFrame I) := wages E hp w.lab b (fun _ => c) (w.labFast D.R U b)
end

variable {o : Seal.Mode}

abbrev straight (D : Street g K L) (o : Seal.Mode) : Street g K L :=
  { D with D := bareDepot L o }

abbrev stage (D : Street g K L) (b : Spark g) (x : Afterglow g s q I) :=
  D.R.rPatch x.land (x.pal b)

abbrev spool (U : UFrame I) (V : UFrame J) := U.bind fun _ => V

/-- The row sequence: stop→cup, cup→lab, cup→table. -/
abbrev row (D : Street g K L) (i : D.R.Pad (spool U V)) (t : Tempo V) (k : I) : D.R.Pad V :=
  i.piece (Sigma.mk k) t

variable {field : J → Donor K} {Δ : Type} {A : UFrame Δ}
variable {ws : ∀ j, Wave g s q (field j) I}

section
variable (D o)
variable (b : Spark g)

def ledger (i : D.R.Pad (spool U V)) (τ : Tempo V)
    (v : ∀ k, (D.R.hub (straight D o).D b.face (row D i τ k)).C.Obj → ℂ) :
    (D.R.hub (straight D o).D b.face i).C.Obj → ℂ :=
  Venue.bill U (fun k => (D.R.hub (straight D o).D b.face (row D i τ k)))
    (A := D.R.hub (straight D o).D b.face i)
    ((straight D o).D.scan (D.R.years _) (W := U) (Z := fun _ => V)
      (.id _) b.face i.data) v
end

section
variable (E : Estate (straight D o)) (hp : ∀ j, (field j).p ∉ g.S₀)
variable (ws : ∀ j, Wave g s q (field j) I) (b : Spark g) (c : Multiplier)
variable (U : UFrame I) (V : UFrame J) (A : UFrame Δ)

def fastPay :=
  ledger D o b (tableFast D.R U V A b ws) (cupTempo U)
    (fun i => cupPay E (hp i.2.2) (ws i.2.2) b c U)

def slowPay :=
  fastPay E hp ws b c U V A ∘
    ((straight D o).D.walk (D.R.years _) (stage D b (timing ws Δ).glow) b.face b.union
      (tableSlow U V A (D.traffic g.S₀ s) b ws)
      (tableFast D.R U V A b ws)).obj
end
