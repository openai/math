module

public import OAI.NumberTheory.Langlands.AG.KoszE
public import OAI.NumberTheory.Langlands.AG.PairTensor

/-! # Comparing two section conventions -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space
open scoped TensorProduct

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

def QC.cross {M N P : QC X} (i : M.tensor N ≅ P) : M.md.Cross N.md P.md where
  op := i.hom.appL
  bij := i.hom.app_bijective
  nat a m n := (i.hom.naturality _ a.down (m ⊗ₜ n)).symm

def EQC.cross {M N P : EQC G} (i : M.tensor N ≅ P) : M.md.Cross N.md P.md where
  op := i.hom.hom.appL
  bij := ((EQC.forget G).mapIso i).hom.app_bijective
  nat a m n := i.hom.md.nat a (m ⊗ₜ n)

lemma WK.LE_mul (L M : ELine G) : LE (L.mul M) =
    mul Set.inter_subset_right (LE L) (LE M) := by
  rw [LE,LE,LE,mul_of]
  exact (of_iso (WPerf.tensor_module (EQC.cross (.refl _))) _ _).symm

lemma EStamp.zero_sec (s : EStamp G) : s.stamp.sec.zeroSet = s.supp := by
  rw [QC.Sec.zeroSet_eq]
  rw [QIdeal.Stamp.nonvanishing_sec]
  rfl


lemma WPerf.kosz_twist (s : EStamp G) :
    ((kosz _ s.stamp.sec).tensor (bundle s.L.val.bund)).Iso
      ((koszE s).pullF G.plainSteps) := by
  rw [forget_koszE]
  exact tensor_pair (QC.cross (QC.tensorLid _)) (QC.cross s.L.val.evalIso) _ _
    (fun {_} x a v => (s.e.hom.app_smul x a v))

lemma WK.forget_koszE (s : EStamp G) {t} (h : s.supp ⊆ t) :
    forget (koszE s h) =
      mul Set.inter_subset_left
        (kosz _ s.stamp.sec (by rw [s.zero_sec]; exact h)) (bundle s.L.val.bund) := by
  rw [forget,koszE,kosz,bundle,pullF_of,mul_of]
  exact (of_iso (WPerf.kosz_twist s) _ _).symm

end OAI.NumberTheory.Langlands.AG
