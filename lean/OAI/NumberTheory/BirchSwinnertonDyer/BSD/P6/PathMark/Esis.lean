module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Backlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Water
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Minted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.SlantSeq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.One
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Inlet

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate
open Esis Garden
open scoped Common.Analytic

variable {D t : ℕ} [Tall D]
  {E : EC ℚ} {f : vine D 0 ⟶ E.qp}
  (h : ((vine D 0).scene here).Feeds (E.qp.scene here) 0 (0 : E.pt here) (f.pt here))
  (l : Lantern (vine D t))

/-- Slant extensions on the garden from a pair of minted classes
arise on the punctured elliptic curve from cubical K. -/
public theorem esis_backlot {x y}
    (hx : (family D t).Minted x) (hy : (family D t).Minted y)
    {ξ}
    (hc : l.Casts (V := E.qp.cordOne.twist (t+2:ℕ)) (2*(t+1):ℕ)
      ((h.pre_foot t).pourOne ℚ) x y ξ) :
    ξ ∈ backlot E (t+2) := by
  exact Waterline.reaches h l hx hy hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
