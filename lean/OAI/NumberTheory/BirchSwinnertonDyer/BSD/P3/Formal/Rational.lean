module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Output

/-!
# Vanishing of depth-kernel cohomology at rational stations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits Common P4 Raw

theorem rational_depth_zero {C : Context} {S : Finset Nat.Primes}
    (D : Sheet C) {J : Finset ℝ} (h : ↑J ⊆ C.model.axes)
    (M : FRep (GalS ℚ S)) (v : Place ℚ) (i : ℤ) (hi : i < (J.card:ℤ)-1) :
    IsZero ((((rational S).L M v).complexC .k D J).homology i) := by
  exact Stable.Beach.rational_depth_zero D h M v i hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal
