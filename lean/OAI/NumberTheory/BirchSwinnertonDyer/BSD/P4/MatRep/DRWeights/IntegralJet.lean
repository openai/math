module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.HodgeJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Result

/-!
# Integral jet comparison

For crystalline coefficients we get a de Rham lattice with integral
comparison isomorphism at the p-th order jet (i.e. modulo the p-th
power of the leg ideal) at leg 0. See Zigzag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open Common Hodge Disk Module
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : LocalRep p ι} {B : MIso ι ι (Mer p)}

variable {m : ℕ}

/-- Integral comparison of the p-th order jet at the first leg. -/
theorem DRWeights.integral_jet_thick (hw : X.DRWeights 0 m) (hx : X.IsCris)
    (hB : X.IsFrame 1 B) :
    ∃ (b : Basis ι ℚ_[p] (DR (base p) X.V)) (w : ι → ℤ) (A : MIso ι ι (AInf p)),
      DR.Adapted (K := base p) b w ∧
      A.val.map (legCp p 0) = (X.jets 0 B b).map (θCp p) ∧
      ∀ n : ℕ, n ≤ (p : ℕ) →
        A.val.map ((algebraMap _ (Jet p n)).comp (legPlus p 0)) =
          (X.jets 0 B b).map (algebraMap _ (Jet p n)) := by
  exact Zigzag.integral hw hx hB

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
