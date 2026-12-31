module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Envelope
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Veil
public import OAI.NumberTheory.Langlands.Base.Basic

/-! Echo district: allowed lag mismatches in a small neighborhood. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
open Pulse

abbrev Cell (E : GField) := Σ p : Nat.Primes, AbovePrime E p

variable {E : GField} {S : Finset Nat.Primes}

abbrev posts (B : Base) (i : Cell E) : B.R.Place :=
  B.place E.toLField (.finite i.2.val)

abbrev period (i : Cell E) : ℝ := Real.log i.1.val
abbrev pin (i : Cell E) := IdeleClass.mk E i.2.atom

structure District (E : GField) (S : Finset Nat.Primes) where
  start : ℝ
  base : 0 ≤ start
  jitter : ℝ
  tolerance : 0 < jitter
  slight : jitter ≤ 1
  zone : Set (IdeleClass E)
  open_zone : IsOpen zone
  large : (veil E S : Set (IdeleClass E)) ⊆ zone
  span : ℝ
  pos : 0 < span

variable {G : Type}

namespace District
variable (d : District E S) (step : G → IdeleClass E) (beat : G → ℝ)

structure Claim (b a : G) (i : Cell E) (H : ℝ) : Prop where
  good : i.1 ∉ S
  split : i.2.val.arFrob ℚ = 1
  close : pin i * step a / step b ∈ d.zone
  near : |beat a - (beat b + period i)| ≤ d.jitter
  paid : 0 < H
  small : H ≤ d.span * Real.exp (beat a - period i) * period i

def request : Request G (Cell E) where
  low b := d.start ≤ beat b
  claim := d.Claim step beat

end District

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
