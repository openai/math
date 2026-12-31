module

public import OAI.CategoryTheory.Langlands.TensorAll
import OAI.NumberTheory.Langlands.Ctx.Iso.IsoTrivial
import OAI.NumberTheory.Langlands.AcBasic

public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {I J K : Type*}

/-- Restrict an equivalence away from a point. -/
@[expose] def tAll.away (e : J ≃ I) (j : J) : {k // k ≠ j} ≃ {i // i ≠ e j} :=
  e.subtypeEquiv fun _ => e.injective.ne_iff.symm

variable {C : Ac} [Tensor C]
variable [Finite I] [Finite J] [Finite K]

/-- The coherence iso from a big tensor to any shape with matching labels
is unique. -/
lemma tAll.unique {Y : Ctx I} (f g : Ctx.Iso (ctx I) Y) : f = g := by
  apply Ctx.Iso.ext
  intro i
  apply g.equiv.symm.injective
  exact (index I).injective
    ((g.symm.lab _).trans ((f.lab i).trans ((g.lab i).symm.trans (g.symm.lab _).symm)))

open tAll Ctx.Iso

@[simp] lemma tAllPerm_refl (X : I → C) :
    tAllPerm X (.refl _) = .refl _ := by
  have := congrArg (fun f => f.coh X) (unique (.refl (ctx I)) (perm (Equiv.refl I)))
  exact this.symm.trans (coh_refl X _)

lemma tAllPerm_trans (X : I → C) (e : J ≃ I) (d : K ≃ J) :
    tAllPerm X (d.trans e) = (tAllPerm X e).trans (tAllPerm (fun j => X (e j)) d) := by
  refine Eq.trans (congrArg (fun f => f.coh X)
    (unique (perm (d.trans e)) ((perm e).trans ((perm d).relabel e)))) ?_
  exact (coh_trans ..).trans (congrArg _ (coh_relabel ..))

@[expose] def tAllRestPerm (X : I → C) (e : J ≃ I) (j : J) :
    IsoA (tAll fun i : {i // i ≠ e j} => X i) (tAll fun k : {k // k ≠ j} => X (e k)) :=
  tAllPerm (fun i => X i.val) (away e j)

lemma tAllPerm_peel (X : I → C) (e : J ≃ I) (j : J) :
    (tAllPerm X e).trans (tAllPeel (fun k => X (e k)) j) =
    (tAllPeel X (e j)).trans
      ((IsoA.refl _).tensor (tAllRestPerm X e j)) := by
  let h := ((perm (away e j)).relabel Subtype.val)
  have eq := unique
    ((perm e).trans ((peel j).relabel e))
    (((peel (e j)).trans ((refl _).pair h)).trans (relabelPair (Ctx.leaf j) (rest j) e))
  unfold h at eq
  have := congrArg (fun f => f.coh X) eq
  erw [coh_trans, coh_trans, coh_trans, coh_relabelPair, coh_pair, coh_refl, coh_relabel,
    coh_relabel] at this
  exact this.trans (IsoA.trans_refl _)

end OAI.CategoryTheory.Langlands
