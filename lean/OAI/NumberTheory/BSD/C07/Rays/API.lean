module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Cuts
public import OAI.NumberTheory.BSD.C07.Rays.DualEuler

public section
open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C07
open EP

class RaysAPI [RFClosed] : Prop where
  vanish {S : ArithSys} {E G : Geo} {cv ch : Color} {κ η : Type}
    [Finite κ] [Finite η] {Y Z J : Scope}
    {C : Coupled S E G cv ch κ η Y Z J}
    (h : C.Valid) {d K : ℝ} (hp : C.pkt.Valid .full d K) (hm : C.marks.IsFull)
    (y : Bool → Y) (j : Bool → η)
    (hy : Function.Injective y) (hj : Function.Injective j)
    (τ : Bool → Dyad) (l e : Bool → ℝ) (hl : ∀ t, C.B.band.upper ≤ l t)
    (s : ℤˣ) :
    (u (((s : ℤ) : ℂ) • (y false).val.row + (y true).val.row) *
     u (((s : ℤ) : ℂ) • (C.z (j false)).val.row + (C.z (j true)).val.row)) •
      (C.diags (C.view.e ∘ y) j τ l e).dualEuler = 0

end OAI.NumberTheory.BSD.C07
