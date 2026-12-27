module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Premium


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open Real

/-- Size correction in the weight and polynomial margin in the rightward extent. -/
def addenda (p : Loft) (z : ℂ) : ℝ := ell p.M + ell ‖z‖

/-- Constants in the bounds, including a polynomial allowance. -/
structure Tariff where
  c : ℝ
  c_pos : 0 < c
  ε : ℝ
  ε_pos : 0 < ε
  P : Growth

namespace Tariff

variable (d : Tariff)

def G (p : Loft) (z : ℂ) : ℝ :=
  1 + max (-z.re) 0 + d.P (addenda p z)

def plane (T N : ℝ) (p : Loft) (z : ℂ) (t : ℝ) : ℝ :=
  exp (d.c * T - d.ε * N) * (p.M + d.G p z + t) * (d.G p z + t)

/-- Where we want the sharper bound, including the sector Sun at ground level. -/
def Sunny (T : ℝ) (p : Loft) (z : ℂ) : Prop :=
  d.P (T + addenda p z) ≤ z.re ∨ (p = .ground ∧ Sun T z)

def lit (a T N : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  exp (-a * T - d.ε * N - 6 * ell ‖z‖ + t/4)

end Tariff

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

/-- The two bounds. z is relative to center; f is in absolute coordinates. -/
structure Seal (a : ℝ) (d : Tariff) (T N : ℝ) (p : Loft) {X : C} (f : ℂ → (X ⟶ X)) : Prop where
  plane (z t) (ht : 0 ≤ t) :
    ocost (f (p.iy + z)) (-t) ≤ ENNReal.ofReal (d.plane T N p z t)
  lit (z t) (ht : 0 ≤ t) (hz : d.Sunny T p z) :
    ocost (f (p.iy + z)) (-t) ≤ ENNReal.ofReal (d.lit a T N z t)

/-- Gauge at depth x. -/
def clip (K M x : ℝ) : ℝ :=
  max (x / K - 2 * M) 0 / 2

abbrev gauge (S : Shape) (K : ℝ) (p : Loft) : S.ι → ℝ :=
  fun i => clip K p.M (S.d i)

/-- Packed value of W in the corresponding gauge. -/
def packed [Linear ℂ C] [HasTower C] [Linear ℝ C] {X : EntCat C}
    (W : X ⟶ X) (K : ℝ) (p : Loft) (z : ℂ) : X.seq.base.tower ⟶ X.seq.base.tower :=
  (W.mat.eval z).emit (gauge X.seq.toShape K p) (gauge X.seq.toShape K p)

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
