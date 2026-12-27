module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactPrincipal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic

/-!
# Negative-degree comparison wrappers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.faceCochain

variable {ι : Type*} [LinearOrder ι] {C : Type*} [Category* C]
    [Preadditive C] [HasFiniteBiproducts C]

lemma isZero_low (d : ℤ) (J : Finset ι) (X : Finset ι ⥤ C) {i} (hi : i ≤ d) :
    IsZero (((faceCochain d J).obj X).X i) := by
  rw [IsZero.iff_id_eq_zero]
  exact π_ext _ _ _ fun s h => by
    have := Finset.card_pos.mpr s.prop.2
    omega

end BSD.SharedCat.faceCochain

namespace BSD.P3.Raw

open _root_.HomologicalComplex HomologicalComplex SharedCat Common

variable {C : P4.Context}

namespace Station

variable {n : Node} (X : Station n)

lemma isZero_neg (D : Sheet C) (J : Finset ℝ) {i} (hi : i < 0) :
    IsZero ((X.complex D J).X i) :=
  faceCochain.isZero_low _ _ _ (by omega)

lemma exactAt_neg (D : Sheet C) (J : Finset ℝ) {i} (hi : i < 0) :
    (X.complex D J).ExactAt i :=
  .of_isZero (X.isZero_neg D J hi)

open TopologicalSpace in
lemma isIso_alpha_neg
    [IsTopologicalGroup X.H] [CompactSpace X.H]
    [IsTopologicalGroup X.Q] [CompactSpace X.Q] [T2Space X.Q]
    [TotallyDisconnectedSpace X.Q] [SecondCountableTopology X.Q]
    (hx : Function.Injective X.ι)
    (D : Sheet C) (J : Finset ℝ) {i} (hi : i < 0) : IsIso (X.alpha hx D J i) :=
  IsZero.isIso (D.PW.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    (X.M.obj.subsingleton_H_neg i hi))) (X.exactAt_neg D J hi).isZero_homology _

variable {S : Finset Nat.Primes}

lemma isZeroY_neg (Y : Station (Node.glob S)) (D : Sheet C) (J : Finset ℝ) {i} (hi : i < 0) :
    IsZero ((Y.complexY D J).X i) :=
  faceCochain.isZero_low _ _ _ (by omega)

lemma exactAtY_neg (Y : Station (Node.glob S)) (D : Sheet C) (J : Finset ℝ) {i} (hi : i < 0) :
    (Y.complexY D J).ExactAt i :=
  .of_isZero (Y.isZeroY_neg D J hi)

end Station

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S) (D : Sheet C) (J : Finset ℝ) (N : FRep (GalS K S))
    (w : Place K) (X : FRep (GalAbs w.Completion))

lemma exactAt_mero_neg {i} (hi : i < 0) : (A.mero D J N).ExactAt i :=
  Station.exactAt_neg _ _ _ hi

lemma exactAt_laurent_neg {i} (hi : i < 0) : (A.laurent D J N w).ExactAt i :=
  Station.exactAt_neg _ _ _ hi

lemma exactAt_any_neg {i} (hi : i < 0) : (A.any D J w X).ExactAt i :=
  Station.exactAt_neg _ _ _ hi

lemma isIso_meroAlpha_neg {i} (hi : i < 0) : IsIso (A.meroAlpha D J N i) :=
  IsZero.isIso (D.PW.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    (N.obj.subsingleton_H_neg i hi))) (A.exactAt_mero_neg D J N hi).isZero_homology _

lemma isIso_laurentAlpha_neg {i} (hi : i < 0) : IsIso (A.laurentAlpha D J N w i) :=
  IsZero.isIso (D.PW.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    ((N.obj.loc A.ref w).subsingleton_H_neg i hi))) (A.exactAt_laurent_neg D J N w hi).isZero_homology _

lemma isIso_anyAlpha_neg {i} (hi : i < 0) : IsIso (A.anyAlpha D J w X i) :=
  IsZero.isIso (D.PW.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    (X.obj.subsingleton_H_neg i hi))) (A.exactAt_any_neg D J w X hi).isZero_homology _

lemma exactAt_principal_neg {i} (hi : i < 0) : (A.principal D J N).ExactAt i :=
  Station.exactAtY_neg _ _ _ hi

variable {A}

lemma Partitions.exactAt_compact_nonpos (p : A.Partitions) {i} (hi : i ≤ 0) :
    (A.compact D J N).ExactAt i := by
  rw [exactAt_iff_isZero_homology]
  exact IsZero.of_mono (p.toPrincipal D J N (i-1) i (by omega))
    (A.exactAt_principal_neg D J N (by omega)).isZero_homology

lemma Partitions.isIso_alpha_nonpos (p : A.Partitions) {i} (hi : i ≤ 0) :
    IsIso (A.alpha D J N i) :=
  IsZero.isIso (D.PW.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    (N.obj.subsingleton_Hc_nonpos A.ref i hi)))
    (p.exactAt_compact_nonpos D J N hi).isZero_homology _

end Atlas
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
