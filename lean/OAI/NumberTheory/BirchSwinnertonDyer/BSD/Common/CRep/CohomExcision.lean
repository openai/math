module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTHighExcision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Excision square on ambient cochains
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory

variable {R : Type} [CommRing R]
variable {K : Type} [Field K] [NumberField K] [Places K] {S T : Finset Nat.Primes}

lemma ambientDiscSquare_hCart_iff (M : CRep R (GalS K S)) (r : Ref K) (v : FPlace K)
    (hv : v.p ∉ S) (h : S ⊆ T) :
    CommSq.HCart (.mk (M.ambientDiscSquare r v hv h)) ↔
      CommSq.HCart (.mk (M.discSquare r v hv h)) :=
  CommSq.hCart_iff_of_quasiIso _ _
    ⟨(M.ambientRes_enlargeMap h).symm⟩
    ⟨(M.ambientRes_unramAt r v hv).symm⟩
    ⟨(ambientRes_locAt r (.finite v)).symm⟩
    ⟨(M.ambientRes_unramInflate r v hv).symm⟩
    (ambientRes_quasiIso _ _ Function.injective_id)
    (ambientRes_quasiIso _ _ Function.injective_id)
    (ambientRes_quasiIso _ _ (discEmb_injective ..))
    (ambientRes_quasiIso _ _ (r.loc_injective _))

lemma ambientDiscSquare_hCart (M : CRep R (GalS ℚ S)) [DiscreteTopology M]
    (hM : Admissible S M) (r : Ref ℚ) (v : FPlace ℚ) (hv : v.p ∉ S) :
    CommSq.HCart (.mk (M.ambientDiscSquare r v hv (Finset.subset_insert v.p S))) :=
  (M.ambientDiscSquare_hCart_iff ..).mpr (M.discSquare_hCart hM r v hv)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
