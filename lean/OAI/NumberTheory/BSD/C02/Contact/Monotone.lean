module
public import OAI.NumberTheory.BSD.C02.Contact.Volume

/-! # Hub price monotonicity for free center maps -/

public section
namespace OAI.NumberTheory.BSD.C02.Contact

open Transcendence.Tensor (Plane)
open HeckeWeil.T

class HubAPI : Prop where
  mono {A D : Slot} {x y : Card A D} (h : x ≤ y)
    (t : Plane) (p : Price Site (.cold ℚ)) (J : ℝ) :
    p.hubPrice 1 (x.gen t) J ≤ p.hubPrice 1 (y.gen t) J

end OAI.NumberTheory.BSD.C02.Contact
