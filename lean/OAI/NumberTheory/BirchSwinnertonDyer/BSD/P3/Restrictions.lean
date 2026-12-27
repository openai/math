module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Substitute


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory TopologicalSpace

namespace BSD.P3
open Vol ArcCat Germ

variable {S : Probe} [S.Saturated] {U V : Opens ℂ} {A B : ArcCat U S}
    (i : Precision.Index) {D E : Disk}

lemma PV.sheaf_res (f : A ⟶ B) (h : D ≤ E) (hd : D.set ⊆ U) (he : E.set ⊆ U) :
    (sheaf i E he).map f ≫ (res i h).app (Entire.of B.base) =
      (res i h).app (Entire.of A.base) ≫ (sheaf i D hd).map f := by
  refine glob_ext (A := A) i he ?_
  intro P a hp
  rw [leg,ι_sheaf_assoc _ _ _ hp,← NatTrans.comp_app,ι_res,
    ← Category.assoc, ← NatTrans.comp_app,ι_res,ι_sheaf _ _ _ hp]

namespace ArcCat

abbrev restrict (h : V ≤ U) : ArcCat U S ⥤ ArcCat V S :=
  pull' analyticOnNhd_id h

lemma tcoef_id (z : ℂ) (k n : ℕ) :
    tcoef (fun x => x) z k n = if k = n then 1 else 0 := by
  rw [tcoef,iteratedDeriv_comp_sub_const _ (fun x => x^k)]
  dsimp only
  rw [iteratedDeriv_pow,sub_self]
  rcases lt_trichotomy k n with h | rfl | h
  · simp [Nat.descFactorial_of_lt h,h.ne]
  · simp [Nat.descFactorial_self,Nat.factorial_ne_zero]
  · simp [show k - n ≠ 0 by omega,h.ne']

lemma restrict_coeff (h : V ≤ U) (f : A ⟶ B) (z : V) (n : ℕ) :
    ((restrict h).map f).raw z n = f.raw ⟨z.val,h z.property⟩ n := by
  simp [restrict,pull_coeff,tcoef_id,ite_smul]

end ArcCat
namespace PV

lemma sheaf_restrict (f : A ⟶ B) (h : V ≤ U) (hd : D.set ⊆ V) :
    (sheaf i D hd).map ((ArcCat.restrict h).map f) = (sheaf i D (hd.trans h)).map f := by
  refine glob_ext (A := (ArcCat.restrict h).obj A) i hd ?_
  intro P a hp
  rw [leg,ι_sheaf _ _ _ hp]
  refine Eq.trans ?_ (ι_sheaf i (hd.trans h) a (hp.trans h) f).symm
  have e : (expands _ hp).map ((ArcCat.restrict h).map f) = (expands _ (hp.trans h)).map f :=
    Formal.ext fun n => by rw [expands_apply,expands_apply,restrict_coeff]
  apply (· =≫ _)
  rw [chart_map,chart_map]
  exact Precision.asMap_congr fun _ => by rw [aj,aj,e]

end PV
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
