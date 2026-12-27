module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Cash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Constant


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus

open _root_.CategoryTheory CategoryTheory Limits Probe P3 Vol Weft SharedCat Log

variable {P : Probe.{0}} [P.Saturated] (p : Nat.Primes)

/-- Negative Euler length variation from 0 to 1 equals log determinant of
the model differential at 1 (at 0 it's identity). -/
theorem charge (odd : p.val ≠ 2)
    {X : ℤ → Tray P.RAb p} {Z : Lat P} {b : cup p Z ⟶ cup p Z}
    (D : Glide X (𝟙 _) b) (h : Glide.Flows.{1,1} D)
    (Y : Ink (fun i => (X i).lat)) (m : Tray.Meets D.toInk Y)
    (terms : ∀ i, Light p (X i).lat)
    (e : IsIso (𝟙 _ + b))
    (h0 : Fined Y.sat0) (h1 : Fined Y.sat1) :
    ν Y.sat1 - ν Y.sat0 = logDet (Tray.view.map (𝟙 _ + b)) := by
  exact cash p (fun K => constant p odd K) D h Y m terms e h0 h1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
