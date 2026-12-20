module

public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Klaxon
public import OAI.NumberTheory.RankCircuits.DeskTheory.Estate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory DeskTheory.Proof ANG

namespace Scenery
variable (z : Scenery) {T I : Type}

/-- Apertures. -/
abbrev Stops (T : Type) := T → Wind.Sector (Housing.Axis z.dial.d)

def stopMass (s : z.Stops T) := ∑ᶠ j, (s j).mass

def taper (s : z.Stops T) (I : Type) : ℝ := z.stopMass s * Nat.card (I × Arch z.K)

/-- Boxed typed signal recovering its input. -/
structure Focus (s : z.Stops T) (w : ℝ) (c : z.StageDoor) (x : c.Ω → T → z.Tape I) : Prop where
  inj : Function.Injective x
  box (a j i) : |(x a j i : ℝ)| ≤ Real.exp w
  paint (j) : Hue z.chart (rigSt c) (s j) (fun a => x a j)

end Scenery

/-- Aperture version of the alarm volume estimates. -/
def Sounding [Spectrum.WAPI] :=
  ∀ (z : Scenery) [Laws z.theater.P], Estate z.desk →
    ∀ {T I : Type} [Finite T] [Finite I] {s : z.Stops T} {w : ℝ}, 0 ≤ w →
      ∀ {c x}, z.Focus (I := I) s w c x →
      ∀ {p} {A : z.Port p} {X : A.Land I}, A.sea I ≤ X →
      ∀ v,
        z.alarmFee A X v c x ≤
            z.stopMass s * z.charge A X (A.earth I) v +
              z.scanTime * (8 * z.taper s I) ∧
          z.alarmFee A (A.sea I) v c x ≤ z.alarmFee A X v c x +
            z.stopMass s * z.charge A (A.sea I) (X ⊓ A.earth I) v +
            z.scanTime * ((w+8)*z.taper s I - c.ent x)

end OAI.NumberTheory.EllipticRank.Casting
