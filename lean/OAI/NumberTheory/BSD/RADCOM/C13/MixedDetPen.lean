module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDet
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedPenDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.RankDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic

/-!
# Recognizing rank laws

Square concavity of rank (and corank of a lexical cut).
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} [T.Laws] {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
variable {X : HMat ℕ → C.Cut} {m u : Finset ℕ} {t A B : HMat ℕ}

theorem Ex.sqConcave (hf : F.Ex) (hl : F.IsLocal ℓ) :
    SqConcave F.supp F.dom (fun A => ℓ.obj (F.obj A)) where
  nonneg := hl.rank_nonneg
  midpoint ha hon hd := (hf.rank_affine hl ha hon hd).le

theorem LexCut.sqConcave_corank [C.Reg] (hx : F.LexCut X)
    (hf : F.Ex) (hl : F.IsLocal ℓ) :
    SqConcave F.supp F.dom (fun A => ℓ.obj (F.obj A) - ℓ (X A)) where
  nonneg ha := sub_nonneg.mpr (hl.cut_le hx.toStable ha)
  midpoint ha hon hd := by
    rw [sub_add_sub_comm, mul_sub]
    exact sub_le_sub (hf.rank_affine hl ha hon hd).le
      (hx.rank_convex hf.toLex hl ha hon hd)

variable [C.Linear KB]

theorem PD.sqConcave (hf : F.PD m) (hl : F.IsLocal ℓ) :
    SqConcave m (pdDom m) (fun A => ℓ.obj (F.obj A)) := by
  simpa only [hf.supp, hf.dom] using hf.ex.sqConcave hl

namespace IsMixed

variable (hf : F.IsMixed m u t) (hl : F.IsLocal ℓ)
include hf hl

theorem sqConcave : SqConcave (m ∪ u) (mixedDom m u t) (fun A => ℓ.obj (F.obj A)) := by
  simpa only [hf.supp, hf.dom] using hf.ex.sqConcave hl

variable [C.Reg] (hx : F.LexCut X)
include hx

theorem sqConcave_corank :
    SqConcave (m ∪ u) (mixedDom m u t) (fun A => ℓ.obj (F.obj A) - ℓ (X A)) := by
  simpa only [hf.supp, hf.dom] using hx.sqConcave_corank hf.ex hl

variable [Steps]

theorem cut_eq (ha : A ∈ mixedDom m u t) (hb : B ∈ mixedDom m u t)
    (hab : A.onSet m = B.onSet m) : ℓ (X A) = ℓ (X B) := by
  have h := (hf.sqConcave_corank hl hx).eq ha hb hab
  rwa [(hf.sqConcave hl).eq ha hb hab, sub_right_inj] at h

theorem cut_onSet (ha : A ∈ mixedDom m u t) : ℓ (X (A.onSet m)) = ℓ (X A) :=
  hf.cut_eq hl hx (mixedDom.onSet_markers ha u) ha (HMat.onSet_idem ..)

theorem cut_mono (ha : A ∈ mixedDom m u t) (hb : B ∈ mixedDom m u t)
    (hab : A.onSet m ≤ B.onSet m) : ℓ (X A) ≤ ℓ (X B) := by
  rw [← hf.cut_onSet hl hx ha, ← hf.cut_onSet hl hx hb]
  exact hx.rank_mono hf.toSeparated hl (hf.mem (mixedDom.onSet_markers ha u))
    (hf.mem (mixedDom.onSet_markers hb u)) hab

end IsMixed
end OAI.NumberTheory.BSD.RADCOM.Pen
