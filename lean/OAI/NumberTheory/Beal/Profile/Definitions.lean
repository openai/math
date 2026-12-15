module
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.Profile.Covers
public import OAI.NumberTheory.Beal.Profile.Energy
public import OAI.NumberTheory.Beal.Profile.Raster
public import OAI.NumberTheory.Beal.ProbeCalculus.Pack

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

/-- Radial profile probe (for `Radial a f`). Includes windows and profiles with tails. -/
def win (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series I (fun j => S.X (Z.R j)) :=
  Probe.pack Z.u (fun i => (Z.lab i).raster I S a (fun r => f (Z.b i * r)))

lemma win_def (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Z.win I S a f = Probe.pack Z.u (fun i => (Z.lab i).raster I S a (fun r => f (Z.b i * r))) := by
  rw [win]

/-- Radial profile on a subsector, just floor elsewhere. -/
@[expose] def view (c : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series c.I (fun j => S.X (Z.R j)) :=
  (Z.win c.J S a f).focus _ (up a)

end OAI.NumberTheory.Beal.ScaledModel
