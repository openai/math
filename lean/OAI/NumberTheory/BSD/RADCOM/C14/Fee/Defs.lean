module
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Flags

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
open scoped BigOperators

namespace Coh
variable (W : Coh)

def fee (T : ℝ) (A : W.C.Ob) (X : W.G.Back.Cut) : ℝ :=
  2 * W.cost A X / (T * W.r A)

def feeF [W.Metric] (T : ℝ) (A : W.C.Ob) (x : W.G.Back.NFlag) : ℝ :=
  ∫ t, W.fee T A (x.cut t)

def delta {ι : Type*} [Fintype ι] (T : ℝ) (A : W.C.Ob) (X : ι → W.G.Back.Cut) : ℝ :=
  𝔼 i, W.fee T A (X i)

def deltaF [W.Metric] {ι : Type*} [Fintype ι] (T : ℝ) (A : W.C.Ob) (x : ι → W.G.Back.NFlag) : ℝ :=
  𝔼 i, W.feeF T A (x i)

namespace Place
variable {W} (v : W.Place)

def liftBill (T : ℝ) (A : W.C.Ob) (Y : W.C.Back.Cut) (X : W.G.Back.Cut) : ℝ :=
  W.bmass.d1 (v.bar T A X) Y / (T * W.r A) + W.fee T A X

def liftPrice (T : ℝ) (A : W.C.Ob) (Y : W.C.Back.Cut) : ℝ :=
  sInf (v.liftBill T A Y '' {X | W.Regular A X})

def liftPriceF [W.Metric] (T : ℝ) (A : W.C.Ob) (x : W.G.Back.NFlag) : ℝ :=
  ∫ t, v.liftPrice T A (v.bar T A (x.cut t))

end Place
end Coh

namespace C14.Sector
variable {W : Coh} {ι : Type*} [Fintype ι] (Z : Sector W ι)

def price (v : W.Place) (T : ℝ) (A : W.C.Ob) (X : ι → W.G.Back.Cut) : ℝ :=
  v.liftPrice T (A * Z.E) (v.bar T (A * Z.E) (Z.sum X)) + W.delta T A X

def priceF [W.Metric] (v : W.Place) (T : ℝ) (A : W.C.Ob)
    (x : ι → W.G.Back.NFlag) : ℝ :=
  ∫ t, Z.price v T A (fun i => (x i).cut t)

end C14.Sector
end OAI.NumberTheory.BSD.RADCOM
