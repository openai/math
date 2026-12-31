module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky
public import OAI.NumberTheory.Langlands.Permit
public import OAI.NumberTheory.Langlands.BlochKato.AxisFresh

/-!
# Leased catalysts

The permanent catalysts are small even as more tag colors are used.
This can require tiny scheduling temperatures on the horizontal axis
and on the pulses using all colors. In contrast, the price for a bare
pulse need not deteriorate: the fixed color budget is enough.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S}

/-- Total weight of bad primes. -/
def overhang (B : Movie K n m) : ℝ :=
  ∑ᶠ p : {p // p ∉ B.C.good}, logPrime p.val

/-- A lease on the catalyst apparatus and rig on a screen. -/
structure Screen.Lease (T : Screen B S) (r : ℕ → ℝ) (L : ℝ) : Prop extends T.Running where
  fresh o i : (T.view o i).AxisFresh
  permit o i : (T.view o i).Permit B.enc r
  grant o i : (T.view o i).Grants B.enc r L (T.Y i) (T.refs o i)
  small : 100 * overhang B * L ≤ 1
  fee : 2 * mass n m * L ≤ T.ζ
  thick : 2 * T.d ≤ r T.top * L
  cheap : 100 / r B.d ≤ T.price
  white : T.ζ ≤ 1
  pos : 0 < L

def Screen.Leased (T : Screen B S) : Prop :=
  ∃ r L, T.Lease r L

end OAI.NumberTheory.Langlands.BlochKato.SR
