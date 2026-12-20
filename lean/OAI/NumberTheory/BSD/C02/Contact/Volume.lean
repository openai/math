module
public import OAI.NumberTheory.BSD.C02.Fixed.Card
public import OAI.NumberTheory.HeckeWeil.T.Generator

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Transcendence.Tensor (Plane)
open ExtendedRiemannHypothesis (View)
open HeckeWeil.T

variable {A D : Slot}

def Card.gen (x : Card A D) (t : Plane) : Gen ℚ A where
  X := x.C × D
  view := (View.atom 0 x.C).prod (View.atom t D)
  sep _ _ e := Prod.ext ((e 0).1 rfl) ((e t).2 rfl)
  s i := x.score i.1
  hs := .site 0 fun _ _ e => congrArg _ (e.1 rfl)
  T := Matrix.of fun i j => x.coef (i,j.2) j.1

def Card.volume (x : Card A D) (t : Plane) (p : Price Site (.cold ℚ)) : ℝ :=
  p.vol 1 (x.gen t)

namespace Contact

open Filter Topology

class VolumeLimitAPI : Prop where
  hubPrice_ne_bot {A D : Slot} (x : Card A D) (hx : x.Full) (t : Plane)
    (p : Price Site (.cold ℚ)) (J : ℝ) :
    p.hubPrice 1 (x.gen t) J ≠ ⊥
  hubPrice_limit {A D : Slot} (x : Card A D) (hx : x.Full) (t : Plane)
    (p : Price Site (.cold ℚ)) :
    Tendsto (fun J =>
      (p.hubPrice 1 (x.gen t) J).unbotD 0 - J * Real.log (Fintype.card A))
      atTop (𝓝 (x.volume t p))

end Contact
end OAI.NumberTheory.BSD.C02
