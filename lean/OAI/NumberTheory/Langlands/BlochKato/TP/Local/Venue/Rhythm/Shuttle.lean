module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Branch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Global

/-!
# Shuttle: exact image relations on slots

This is the input needed from global Kummer mesh estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


variable (I J : Gap p) (i : ℤ)

local notation "x" => Duet.x p
local notation "y" => Duet.y p i
local notation "T" => WittVector.teichmuller p

def Fits (j : V.Box) (u v : Duet p) : Prop :=
  LinearMap.range (g.run j (Duet.gap I J * v)).f ≤
    LinearMap.range (g.run j u).f

def FitsAll (u v : Duet p) : Prop :=
  ∀ n d {t} (ht : 0 ≤ t), g.Fits I J (g.X.win n d ht) u v

structure Shuttle (H : ℝ) : Prop where
  zY (a : TiltO p) (ha : H < tv a) (m : ℕ) :
    g.FitsAll I J (x (z p)^m) (x (T a) * y (z p)^m)
  yZ (c m : ℕ) (hc : H < c) : g.FitsAll I J (y (z p)^m) (x (z p)^(m+c))
  xLeg (j : ℤ) (hj : H < (p:ℝ)^j) : g.FitsAll I J (x (ξ p j)) (y (ξ p j))
  yLeg (j : ℤ) (hj : H < (p:ℝ)^j) : g.FitsAll I J (y (ξ p j)) (x (ξ p j))
  leg (a a' : TiltO p) (v : Gp p) (ha : R.Root a) (hv : a'.val = v • a.val)
      (j : ℤ) (hj : H < (p:ℝ)^j) :
    ∃ F : GField, ∀ (r s : F.G) n d {t} (ht : 0 ≤ t),
      g.Fits I J (g.twig F (label p F r s v) n d ht) (x (ξ p j))
        (Duet.tag p F r s * (y (phi p j (T a)) - x (phi p j (T a'))))

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
