module

public import OAI.NumberTheory.Langlands.AG.BK
public import OAI.NumberTheory.Langlands.AG.TotalChern
import OAI.NumberTheory.Langlands.AG.QC.Equivalence
import OAI.NumberTheory.Langlands.AG.QC.TensorHom

/-!
# Top Chern via a splitting in K

Also: total Chern as additive-to-multiplicative map on BK.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory PowerSeries

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]
  {X : Space k} {ι : Type*}

namespace BK

/-- Total Chern series: additive to multiplicative. -/
def total : BK X →+ Additive (PowerSeries (A X))ˣ :=
  lift (fun M => .ofMul (totalChern_isUnit M.property).unit) {
    iso {M _} e := congrArg Additive.ofMul (Units.ext (totalChern_iso M.property e))
    seq {M N P f g} h := congrArg Additive.ofMul (Units.ext
      (totalChern_ses M.property N.property P.property f g
        (fun _ x => ⟨(h x).inj,(h x).exact,(h x).surj⟩)))
  }

lemma total_cl (M : Bund X) : (total (cl M)).toMul.val = totalChern M.obj := by
  rw [total,lift_cl]
  rfl

lemma total_sum (L : ι → Bund X) (s : Finset ι) :
    (total (∑ i ∈ s, cl (L i))).toMul.val = ∏ i ∈ s, totalChern (L i).obj := by
  simp [map_sum,total_cl]

private lemma coeff_top_aux {R : Type*} [CommRing R] (x : ι → R) (s : Finset ι)
    (d : ℕ) :
    coeff (s.card + d) (∏ i ∈ s, (1 + C (x i) * PowerSeries.X)) =
      if d = 0 then ∏ i ∈ s, x i else 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simp [coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      add_mul,one_mul,map_add,mul_assoc,coeff_C_mul,
      add_assoc,add_comm 1 d,ih, ← add_assoc,coeff_succ_X_mul,ih]
    split_ifs <;> simp_all

lemma top [Fintype ι] (M : Bund X) (L : ι → QC.Line X)
    (e : cl M = ∑ i, cl (L i).bund) :
    chern M.obj (Fintype.card ι) = ∏ i, c1 (L i) := by
  rw [← coeff_totalChern, ← total_cl, e, total_sum]
  simp_rw [totalChern_line]
  exact coeff_top_aux (fun i => c1 (L i)) .univ 0

end BK

open QC

private lemma eval_iso {k : Type} [CommRing k] {X : Space k}
    (L : Line X) (M : QC X) : IsIso (homObjEval L.bund M) := by
  let F := tensorRight L.sheaf
  refine (isIso_iff_yoneda_map_bijective _).mpr fun T => ?_
  let i := F.objObjPreimageIso T
  have h : Function.Bijective (fun f : F.objPreimage T ⟶ homObj L.bund M => F.map f) :=
    ⟨F.map_injective,F.map_surjective⟩
  apply ((i.homFromEquiv.bijective.comp h).of_comp_iff _).mp
  change Function.Bijective (fun f => (i.inv ≫ F.map f) ≫ homObjEval L.bund M)
  simp only [Category.assoc]
  exact i.homFromEquiv.bijective.comp (curryEquiv _ L.bund M).symm.bijective

lemma c1_homObj (L M : Line X) :
    chern (homObj L.bund M.sheaf) 1 = c1 M - c1 L := by
  let H : Line X := ⟨homObj L.bund M.sheaf,
    HasRank.homObj (E := L.bund) L.isLine M.isLine⟩
  change c1 H = _
  have := eval_iso L M.sheaf
  rw [eq_sub_iff_add_eq, ← c1_mul]
  exact c1_iso (asIso (homObjEval L.bund M.sheaf))

end OAI.NumberTheory.Langlands.AG
