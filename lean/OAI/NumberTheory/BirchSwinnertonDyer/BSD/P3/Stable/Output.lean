module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Len


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Common _root_.CategoryTheory CategoryTheory Limits Raw SharedCat

def defect {C : P4.Context} {S} (D : Sheet C) (J : Finset ℝ)
    (M : FRep (GalS ℚ S)) (i : ℤ) : ℝ :=
  D.nlen (cokernel ((rational S).alpha D J M i)) +
  D.nlen (kernel ((rational S).alpha D J M (i+1)))

structure Output (C : P4.Context) : Prop where
  finite {p S} (D : Sheet C) {J i} (h : Room C J i) (M : FRep (GalS ℚ S))
      (hm : PrimaryAt p M) (hi : 0 ≤ i) :
    FinLen (((rational S).compact D J M).homology i)
  high {p S} (D : Sheet C) {J i} (h : Room C J i) (M : FRep (GalS ℚ S))
      (hm : PrimaryAt p M) (hi : 3 ≤ i) :
    Epi ((rational S).alpha D J M i)
  stable {p S T} (D E : Sheet C) {J J'} (h : Room C J 0) (h' : Room C J' 0)
      (s : S ⊆ T) (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M)
      (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 2) :
    defect D J M i = defect E J' (inflateRep s M) i
  euler {p S} (D : Sheet C) {J} (h : Room C J 0) (M : FRep (GalS ℚ S))
      (hm : PrimaryAt p M) :
    defect D J M 0 - defect D J M 1 + defect D J M 2 = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
