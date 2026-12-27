module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Halyard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction.TwistImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Common P4 P4.Relative P3.Paired
open scoped TensorProduct

theorem P4.Entry.gm (S) : Entry S (GS.Gm ℚ).primary := by
  exact BlochAction.gm_entry _

open scoped ENNReal

/-- Projected Euler characteristic via the Bloch equivariant sequence,
in any realization with Halyard. -/
theorem Common.AV.Gact_twist {S : Set Nat.Primes}
    {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {D : Type*} [Category* D] [Abelian D]
    (A : AV ℚ) [A.BlochSetup] (F : Entries S ⥤ Pair C ℤ) [F.Additive]
    (hg : Entry S A.G.primary)
    (ha : Entry S A.toGS.primary)
    (hm : Entry S (GS.Gm ℚ).primary)
    {b : ℂ ⊗[ℤ] End A.toGS} (hb : IsIdempotentElem b)
    {H : C ⥤ D} [H.Additive] (w : OpenPort.Halyard F H)
    {L : SharedCat.Len D ℝ≥0∞} {x y z : ℝ}
    (hx : Tracks H L (entryProj F hg (A.Gact b)) x)
    (hy : Tracks H L (entryProj F ha b) y)
    (hz : Tracks H L (𝟙 (F.obj (present _ hm))) z) :
    x = y + (A.projRank b : ℝ) * z := by
  exact BlochAction.twist A F hg ha hm hb w hx hy hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
