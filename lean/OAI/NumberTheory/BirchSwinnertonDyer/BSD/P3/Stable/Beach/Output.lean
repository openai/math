module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lengths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Principal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl.Jutting

/-!
# Outputs from depth factorization, before the quantitative bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}

namespace Beach

theorem finite_compare (D : Sheet C) {J : Finset ℝ} (h : ↑J ⊆ C.model.axes)
    (M : FRep (GalS ℚ S)) (i : ℤ) (hi : i+1 < J.card) :
    FinLen ((((rational S).M M).complexYC .b D J).homology i) ∧
      IsIso (homologyMap (((rational S).M M).complexYTag D J).bf i) := by
  exact Impl.finite_compare D h M i hi

theorem rational_depth_zero (D : Sheet C) {J : Finset ℝ} (h : ↑J ⊆ C.model.axes)
    (M : FRep (GalS ℚ S)) (v : Place ℚ) (i : ℤ) (hi : i < (J.card:ℤ)-1) :
    IsZero ((((rational S).L M v).complexC .k D J).homology i) := by
  exact Impl.rational_depth_zero D h M v i hi

end Beach
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
