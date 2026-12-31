module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Tags
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.FINBench

/-! Depth tower of coefficient groups in the Stage model. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

structure Yard (A : Stage K) (p : ℕ) [Fact p.Prime]
    (I : Type) [Fintype I] [DecidableEq I] extends Trunk where
  tier : ENV.Staff (A.spools.warp p) I

def low (b : Board) : Layer → ℝ
  | base | glass => 0
  | brick => b.a
  | wood => b.C
  | crown => b.B

def high (b : Board) : Layer → ℝ
  | glass => 0
  | _ => b.C

theorem Trunk.cold_mono (g : Trunk) {D D'} (h : D ≤ D') :
    (g.r D).cold ≤ (g.r D').cold :=
  blanket_mono g.S (NNReal.coe_le_coe.mpr h)

namespace Yard

variable (Y : Yard A p I)

abbrev q (D : ℝ≥0) : Bench A p I := ⟨Y.r D,Y.tier⟩

abbrev warp (x : ℕ) (l : Layer) := Y.tier.patch x (low Y.b l) (high Y.b l)

def vertex (x : ℕ) (l : Layer) : Node K A.E.R := ⟨Y.warp x l,∅,x⟩

abbrev lifting (x : ℕ) (l m : Layer) :=
  Y.tier.raise x (low Y.b l) (high Y.b l) (low Y.b m) (high Y.b m)


def lift (x : ℕ) (l m : Layer) (d) : Beam (Y.vertex x l) d (Y.vertex x m) d :=
  .op (Y.lifting x l m) (add_zero _).le

abbrev box (n : ℕ) (x : ℕ) (l : Layer) (d : Holes) : Ob A.E.R :=
  Ob.of _ ((((Y.vertex x l).slot d).X n).H 1)

def seat (n : ℕ) (D : ℝ≥0) : Seat A.E.R Y.J where
  cold l x := Y.box n x l (Y.r D).cold
  leaf x := Y.box n x wood (Y.r D).day
  step {l m} _ x := ((Y.lift x l m _).slot.f n).H 1
  peel x := (((Y.vertex x wood).up (Y.r D).day_le_cold).slot.f n).H 1

def shelf (n : ℕ) : Shelf A.E.R Y.J where
  seat := Y.seat n
  rel le l x := (((Y.vertex x l).up (Y.cold_mono le)).slot.f n).H 1

end Yard


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
