module
public import OAI.NumberTheory.BSD.C06.Ice.Adjust
public import OAI.NumberTheory.BSD.C06.Pair.Coords
public import OAI.NumberTheory.BSD.AG.Metric.TurnPt
public import OAI.NumberTheory.BSD.C07.Rays.East

/-!
# A horizontal packet shear

Shared interface for the real and ice arguments.
High diagonal width and two axial packets there. At the tilted
width, identify with a changed diagonal. The push of the rectangle
to the tilted width fits in one axial packet on the changed diagonal.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07
open C06.Pair

/-- Either an integer shear coefficient or (on marker M) i. -/
inductive Rudder : Color → ℂ → (Dyad → Dyad) → Prop where
  | int (c : Color) (n : ℤ) : Rudder c n (fun g => n • g)
  | turn : Rudder .M Complex.I turnDyad

class ShearAPI [RFClosed] : Prop where
  shear {S : ArithSys} {E G : Geo} {cv ch : Color} {κ η : Type}
    [Finite κ] [Finite η] {Y Z J : Scope}
    {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid) (f : Focus η)
    {z u} (r : Rudder ch z u)
    {d : ℚ} (hd : 0 ≤ d) {c : η → ℚ} (hc : ∀ i, 0 < c i) (hi : d < c f.i) (hj : d < c f.j)
    {t : η → ℚ} {W}
    (he : pullW (f.shear (Row.ofEquiv h.uni C.z) z) (C.zwidth t) = W) :
    ∃ e : C.H.gen.eval W ≅ₒ (horizObj S.coord t).fiber,
      ∀ p q : Dyad,
        (C.liftEast W c).send (C.eastRect c f.i f.j p q d) ≤
          e.hom.dmap (horizPkt S.coord G t f.j (u p + q : Dyad) (2*d))

end OAI.NumberTheory.BSD.C07
