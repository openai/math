module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Finale

/-!
# Pressure, Upper: interface for the last optimization

The pressure inequality passing to the sky. Sign convention (+): G = minus kernel longitude.
For each slack, finitely many remaining cash terms need control.
An ordinary gauge and plus gauge are provided on the bed for each orientation.
There is also a saturation property along calibration lines for the plus gauge;
this is the estimate from joint activation with meter (independent heating).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S}

structure Funds (X : Type) where
  G : X → ℝ
  usual : Bool → X → ℝ → ℝ
  plus : Bool → X → ℝ → ℝ

namespace Funds
variable {X : Type} (F : Funds X)

/-- Cash contribution at stake radius r. -/
def cash (o : Bool) (r : ℝ) (x : X) (L : ℝ) :=
  F.plus o x (r-L) - F.usual o x r - L

/-- Remaining terms from a finite initial segment. -/
def head (C : ℝ) (l : ℕ) (x : X) (L : ℝ) :=
  ∑ o, ∑ j ∈ Finset.range l, stakeW C j * F.cash o (5*j) x L

variable [PseudoMetricSpace X]

def Gauge (f : X → ℝ → ℝ) : Prop :=
  ∀ x y r s, (f x r - f y s)^2 ≤ dist x y ^ 2 + (r-s)^2

structure Bounds (R : ℝ) : Prop where
  usual o : Gauge (F.usual o)
  plus o : Gauge (F.plus o)
  G x y : F.G y - F.G x ≤ Real.sqrt R * dist x y

def Grade (d : DegreePair X) (R ζ C : ℝ) (l : ℕ) (ε : ℝ) : Prop :=
  ∀ x ∈ d.dom, ∀ L : ℝ, 0 ≤ L →
    d.h x + d.v x + F.G x + (R-ζ) * L + F.head C l x L ≤ ε * L

end Funds

namespace Sky
variable (Y : Sky T)

/-- Upper grade at sky. -/
structure Wealth (F : Funds (Y.g.X T.bed)) : Prop extends F.Bounds (mass n m) where
  shear : ∃ C, ∀ o x r,
    F.usual o (Y.g.split (T.bedJoin o) x 0) r - C ≤
    F.plus o (Y.g.split (T.bedJoin o) x r) r
  draw {o y} : Y.Line o y → ∀ t u : ℝ, t ≤ u →
    u - t ≤ F.plus o (y t) t - F.plus o (y u) u
  w : 0 < Y.C
  reserve : (Y.g.d T.bed).HasReserve 0
  grade ε : 0 < ε → ∃ l, F.Grade (Y.g.d T.bed) (mass n m) T.ζ Y.C l ε

end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR

