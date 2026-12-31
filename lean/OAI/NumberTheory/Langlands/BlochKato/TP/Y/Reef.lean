module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.RadCore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Plain

/-!
# Anchored pin powers
  
The slot, pulse and band shapes that enter both unary and mixed prisms have a
particularly simple first half: the unary shape for debiting the pin on x.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal


variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

def horn (x : ℕ) (v : Place ℚ) (b : ℝ) :=
  Shape.unary W.B (b • tack K x v)

variable {x : ℕ} {v : Place ℚ} {b q : ℝ}

theorem horn_regular (hb : 0 ≤ b) : (horn W x v b).Regular :=
  Shape.unary_regular W.excellent.radial.closed (smul_nonneg hb (tack_nonneg ..))

theorem horn_pulse (hb : 0 ≤ b) (hq : 0 ≤ q)
    (G : Type) [AddCommGroup G] (d) :
    (horn W x v b).pulse G d q = W.B.pulse G (d - (q*b) • tack K x v) := by
  rw [horn,Shape.unary_pulse _ W.excellent.radial.closed
    (smul_nonneg hb (tack_nonneg ..)),posPart_of_nonneg hq, mul_smul]

theorem horn_slot (hb : 0 ≤ b) (hq : 0 ≤ q)
    (G : Type) [AddCommGroup G] (d) :
    (horn W x v b).slot W.E G d q = W.B.slot W.E G (d - (q*b) • tack K x v) := by
  rw [Shape.slot,horn_pulse W hb hq]
  rfl

theorem horn_band (hb : 0 ≤ b) (hq : 0 ≤ q)
    (I : Band) (d) :
    (horn W x v b).cone I d q = W.B.ray I (d - (q*b) • tack K x v) := by
  rw [horn,Shape.unary_cone W.excellent.radial.closed
    (smul_nonneg hb (tack_nonneg ..)),posPart_of_nonneg hq,mul_smul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
