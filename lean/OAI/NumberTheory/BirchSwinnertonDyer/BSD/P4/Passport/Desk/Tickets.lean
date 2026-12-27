module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp.Inputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.Manifest

/-!
# Tickets

Geometry-to-arithmetic interface. Window estimates etc. are fed
to Stamp through the stands, wings and seal properties.
A day at a particular sector is possible if it simultaneously
has an itinerary with collision buddies and has full edge labels
satisfying increment estimates and a Galois law.
No need to prescribe sector data locally constantly here!
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk

open Common Columns P2 Stamp
open scoped Analytic

variable (D : Desk)

/-- Palette of edges with reference labels. -/
structure Packet (t : Trial) where
  L : Lines
  n : ℕ
  span : L.Edge → Span
  manual (e : L.Edge) : Manual (span e) D.height t

variable {D} {t : Trial}

/-- Sector data. -/
structure Day (P : D.Packet t) where
  «seal» (e : P.L.Edge) : Seal (P.span e) D.height t
  trail : P.L.Trail P.n

def Day.Accord {P : D.Packet t} (d : Day P) (m : ℕ+) (h : (m : ℕ) ∣ t.N)
    (G : Matrix D.ι D.ι (ZMod m)) : Prop :=
  ∃ H : P.L.Vertex → Matrix D.ι D.ι (ZMod m),
    (∀ i, H P.L.start D.height.base i = if D.height.base = i then 1 else 0) ∧
    H P.L.finish = G ∧
    ∀ e, (d.seal e).Inks (P.manual e) m h (H (P.L.src e)) (H (P.L.tgt e))

def Day.Ready {P : D.Packet t} (d : Day P) (p : D.Way) (c : ℝ)
    (γ : ArchSector) : Prop :=
  (∀ e, (d.seal e).Clear c γ) ∧
  (∀ s, (d.seal (d.trail.edge s)).Local γ) ∧
  ∀ m h, d.Accord m h (D.G m γ p)

structure Packet.Valid (P : D.Packet t) (p : D.Way) (c : ℝ) (B : Pole) (K : ℝ) : Prop where
  length : (P.n : ℝ) ≤ Real.exp (K * (1 + t.h / t.w))
  palette : (Nat.card P.L.Edge : ℝ) ≤ Real.exp (K * (1 + t.h / t.w))
  charged (e) : Charged (P.span e).s c B
  daily (γ) : ∃ d : Day P, d.Ready p c γ

variable (D)

/-- Every trial has a valid packet. -/
def Tickets (p : D.Way) : Prop :=
  ∃ c ≥ 1, ∃ B ≥ 0, ∃ K, ∀ t, ∃ P : D.Packet t, P.Valid p c B K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk
