module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Fair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast.Fair.API
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# The vanishing corollary at every Laurent place

The factorization through finite depth gives comparison on the
stable principal cohomology. Thus principal depth kernels have
zero stable cohomology. But the depth kernel has no meromorphic
part, so this says the same for each local contribution.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}
    (D : Sheet C) {J : Finset ℝ} (h : ↑J ⊆ C.model.axes) (M : FRep (GalS ℚ S))

include h

theorem finite_compare (i : ℤ) (hi : i+1 < J.card) :
    FinLen (((home M).complexYC .b D J).homology i) ∧
      IsIso (homologyMap ((home M).complexYTag D J).bf i) := by
  have t := (fair D M).finite_compare (faces D M .b) (faces D M .f)
    C.model.infinite_axes J h i hi
  erw [faces_q] at t
  exact t

lemma above (v : SPlace ℚ S) (i : ℤ) (hi : i < (J.card:ℤ)-1) :
    IsZero ((((rational S).L M v.val).complexC .k D J).homology i) := by
  have cmp (j : ℤ) (hj : j+1 < J.card) :
      QuasiIsoAt ((home M).complexYTag D J).bf j :=
    (quasiIsoAt_iff_isIso_homologyMap ..).mpr (finite_compare D h M j hj).2
  have endZero :=
    (((home M).complexYTag D J).ses.les.exactAt₁_of_quasiIsoAt i
      (cmp (i-1) (by omega)) (cmp i (by omega))).isZero_homology
  let p := Parts.pi fun w : SPlace ℚ S => ((rational S).L M w.val).complexC .k D J
  let H := homologyFunctor (PIP C) (.up _) i
  have ses := (rational_partitions S).principalRowSESWeak .k D J M p
  exact (p.map H).isZero_iff.mp
    (ses.les.isZero₂ i (H.map_isZero ((home M).isZero_complexTag_k D J)) endZero) v

theorem rational_depth_zero (v : Place ℚ) (i : ℤ) (hi : i < (J.card:ℤ)-1) :
    IsZero ((((rational S).L M v).complexC .k D J).homology i) := by
  cases v with
  | finite v =>
    rw [← rational.enlarge_L (Finset.subset_insert v.p S)]
    exact above D h _ ⟨_, Finset.mem_insert_self _ _⟩ i hi
  | infinite v => exact above D h M ⟨_, infinite_mem_Splaces v⟩ i hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl
