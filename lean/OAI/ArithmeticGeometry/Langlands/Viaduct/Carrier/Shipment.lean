module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Spectators
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Compass
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Sail
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.LockerPack
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Tab
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Manifest.Surplus

/-!
# Shipment estimate on trips
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


variable [R.Coherent]

/-- The finite-band packing bound. -/
def Shipment (S : Scalar R) (P : PrimePlaces R) (tr : Trip) : Prop :=
  ∀ {V : R.Bundle}, V.Neutral →
    ∀ {F : Manifest V}, F.Wise S →
    ∀ {y : ℕ → V.Cut} {t : ℝ}, Cheap tr.u.f y →
    Tendsto (fun i => rk (y i)) tr.u.f (𝓝 t) →
    ∑ i, tr.spot P (fun _ => F.x i) y ≤ F.t * t + F.profit F.win

def Shipping (S : Scalar R) (P : PrimePlaces R) (L : ℝ) : Prop :=
  ∀ tr, Compass tr L → Shipment S P tr

lemma Yard.shipping [R.NeutralTensor] [R.IsDense] [Refund R] [Spectators R]
    {S : Scalar R} {P : PrimePlaces R} [Freight P]
    {L : ℝ} {u : Tape P L} (h : Yard S u) (hp : P.Valid) :
    Shipping S P L := by
  intro tr compass V hv F hf y t hy ht
  obtain ⟨T, c, hn, one, ec, eq⟩ := Spectators.load tr hv hy ht
  have b := ((h.sailing hp compass).seal hp c).bound (hf T hn)
  rw [Manifest.profit_lift, one, mul_one] at b
  change ∑ i, tr.spot P (fun _ => east T (F.x i)) c.y ≤ F.t * slack c.c + F.profit F.win at b
  rw [ec, eq] at b
  have e (x : V.Cut) := tr.spot_east hp (fun _ => x) y T
  simpa [e, one] using b

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
