module

public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

variable {L : Type*} [RankLat L]

/-- Rank-reversing realization of finite-cost cuts in a neutral bundle,
taking cuts to *kernels* in the primal convention. Use for good costs. -/
structure Receiver (W : Coh) (h : L → ℝ≥0∞) where
  obj : W.C.Ob
  neutral : W.Neutral obj
  rank : W.r obj = total L
  cut : L → W.G.Cut
  reg {x} : h x ≠ ⊤ → W.Reg obj (cut x)
  cost {x} : h x ≠ ⊤ → - W.deg obj (cut x) ≤ (h x).toReal
  len_cut {x} : h x ≠ ⊤ → len (cut x) = total L - len x
  cut_sup {x y} : h x ≠ ⊤ → h y ≠ ⊤ → cut (x ⊔ y) = cut x ⊓ cut y
  cut_inf {x y} : h x ≠ ⊤ → h y ≠ ⊤ → cut (x ⊓ y) = cut x ⊔ cut y
  cut_bot : cut ⊥ = (W.η.ob obj).full
  cut_top : cut ⊤ = ⊥

variable {W : Coh} {h : L → ℝ≥0∞}

/-- The pair intersection data at a given place are computed by
co-intersections of specialized cuts, using local length. -/
def Receiver.Matches (R : Receiver W h) (v : W.Place) (δ : ℝ → L → L → ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄ ⦃x y⦄, 0 < t → h x ≠ ⊤ → h y ≠ ⊤ →
  δ t x y = t * total L -
    W.charge (v.spec t R.obj (R.cut x) ⊔ v.spec t R.obj (R.cut y)) / v.weight

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
