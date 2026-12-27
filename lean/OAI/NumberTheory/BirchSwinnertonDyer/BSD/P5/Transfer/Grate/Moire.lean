module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Grate.Grate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Altitude
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MoireImpl

/-!
# Price of the relative clock at the giant place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Grate

open P4 OpenPort _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log
variable {B : Basin} {I : Type} {D : I → Atoll B} {a : ∀ i, (D i).Test}

local notation "ports" => fun i ↦ Atoll.d (D i)
local notation "u" => reach (ports)

/-- After the type normalization for the leaf range, the giant-place
clock between scalar entries is cheap, over the full log slope range.
The entry is chosen via its effect on sector cuts. -/
theorem spin (ha : Slice.Test.Fit u a) {Y : Primary}
    (t : ∀ i, Latch (D i) (a i) Y)
    (s : ∀ i, (a i).Socket) (leaf : ∀ i, (a i).Leaf (s i).j)
    {l r : I → ℝ} (hle : ∀ i, l i ≤ r i)
    (cover : ∀ i, ∀ τ ∈ (a i).times, τ (s i).j - τ (a i).center ∈ Set.Icc (l i) (r i))
    (width : ExpLin u (fun i => r i - l i))
    {z : I → ℂ} (hz : ExpLin u (fun i => slopeHeight (z i)))
    (c : Strip (ports)) :
    Money z (fun i => Real.exp (-typeShift (l i) (r i) (z i))) c c
      (fun i => (t i).buzz (s i)) := by
  exact spin_impl ha t s leaf hle cover width hz c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Grate
