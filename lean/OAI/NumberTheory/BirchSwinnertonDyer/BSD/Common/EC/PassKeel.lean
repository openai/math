module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Keel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PassImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass

/-!
# Computing keelCF
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC


open scoped LocalNorm
variable (E : EC ℚ) {p : Nat.Primes} (j : Warp p)
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    (emb : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (x : E.pts K)

theorem keelCF_Q (z : (E.cof.over p emb).V.Z1) :
    E.keelCF j emb x (fun g i => j.base (z g i)) =
      j.base (E.keelQ p emb (CRep.H1.mk z) x) := by
  exact E.keelCFImpl_Q j emb x z

theorem keelCF_Z (z : (E.cof.over p emb).toCRep.Z1) :
    E.keelCF j emb x (fun g i => j.base (z g i)) =
      j.base (E.keelZ p emb (CRep.H1.mk z) x) := by
  rw [← keelQ_inc]
  exact E.keelCF_Q j emb x ((E.cof.over p emb).inc.Z1 z)

theorem keelC_Z (K : Port p) (x : E.pts K) (z : (E.cof.over p K.emb).toCRep.Z1) :
    E.keelC j K x (fun g i => j.base (z g i)) =
      j.base (@keelZ E p K (inferInstance : NontriviallyNormedField K)
        (inferInstance : LocalFld K) K.emb (CRep.H1.mk z) x) :=
  @keelCF_Z E p j K (inferInstance : NontriviallyNormedField K)
    (inferInstance : LocalFld K) K.emb x z

theorem keelC_Q (K : Port p) (x : E.pts K) (z : (E.cof.over p K.emb).V.Z1) :
    E.keelC j K x (fun g i => j.base (z g i)) =
      j.base (@keelQ E p K (inferInstance : NontriviallyNormedField K)
        (inferInstance : LocalFld K) K.emb (CRep.H1.mk z) x) :=
  @keelCF_Q E p j K (inferInstance : NontriviallyNormedField K)
    (inferInstance : LocalFld K) K.emb x z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
