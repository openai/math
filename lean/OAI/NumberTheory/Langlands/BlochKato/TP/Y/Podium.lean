module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dais
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Slice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix

/-!
# Concrete Board on actual pulses

Clip to the cadre only after establishing all three laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {χ : Chime K d} {w : Widths}
variable [Division] [TorsionData] [Quartic] [Package]
variable (R : Rates K) (W : World (Chart.little K) w χ.weight)

def podium (z M : ℕ) : Board K (d → GaussRat) W.E (dial W M) (Pulse W.B (J M)) :=
  dais χ R w.b z M
    (fun d => W.B.slot W.E _ (bench d))
    (fun A => {x | W.B.Bounded 0 A x.val})
    (fun d A => {x | W.B.Gauge (bench d) A x})

/-- Twist uses the first component only. -/
def Floor (D : Costs K) : Prop := D.2 = 0

variable {z M : ℕ} {D : Costs K}

section

omit [Division] [TorsionData] [Quartic] [Package]
  [Stabilizers K] [SecondCountableTopology K] [HasContact K]

theorem Floor.eq (h : Floor D) : bench D.1 = D :=
  Prod.ext rfl (show 0 = D.2 from h.symm)

theorem Floor.add {D'} (h : Floor D) (h' : Floor D') : Floor (D+D') :=
  show D.2 + D'.2 = 0 by rw [h,h',add_zero]

theorem Floor.sub {D'} (h : Floor D) (h' : Floor D') : Floor (D-D') :=
  show D.2 - D'.2 = 0 by rw [h,h',sub_self]

theorem Floor.poi_only (x) (p : Pole K) : Floor (poi x p) := rfl

theorem Floor.toll (x v) (b : ℝ) : Floor (b • tack K x v) := by
  rw [← poi_badge]
  exact poi_only ..

theorem Floor.price (x v b) : Floor (perch K x v b) := toll ..

end

variable (z M)

theorem podium_wire (h : Floor D) :
    (podium R W z M).W D = W.B.slot W.E (J M) D :=
  congrArg (W.B.slot W.E (J M)) h.eq

theorem podium_low (h : Floor D) :
    (podium R W z M).low D = W.B.Gauge (M := M) D :=
  congrArg W.B.Gauge h.eq

theorem podium_crit (x v b) :
    (podium R W z M).crit x v b = perch K x v b := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
