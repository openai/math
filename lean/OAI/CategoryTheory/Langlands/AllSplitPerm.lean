module

public import OAI.CategoryTheory.Langlands.AllSplit
public import OAI.CategoryTheory.Langlands.AllPerm

import OAI.NumberTheory.Langlands.Ctx.Iso.IsoTrivial
import OAI.NumberTheory.Langlands.AcBasic

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open tAll Ctx.Iso

variable {C : Ac} [Tensor C] {I I' J J' K K' : Type*}
  [Finite I] [Finite I'] [Finite J] [Finite J'] [Finite K] [Finite K']

lemma tAllPerm_split (X : I → C) (p : I' ≃ I) (e : J ⊕ K ≃ I') :
    (tAllPerm X p).trans (tAllSplit (fun i => X (p i)) e) =
    tAllSplit X (e.trans p) := by
  have eq := unique
    ((perm p).trans ((split e).relabel p))
    ((split (e.trans p)).trans (relabelPair
      ((ctx J).relabel (fun j => e (.inl j)))
      ((ctx K).relabel (fun k => e (.inr k))) p))
  have := congrArg (fun f => f.coh X) eq
  erw [coh_trans, coh_relabel, coh_trans, coh_relabelPair, IsoA.trans_refl] at this
  exact this

lemma tAllSplit_perm (X : I → C) (e : J ⊕ K ≃ I) (p : J' ≃ J) (q : K' ≃ K) :
    (tAllSplit X e).trans
      ((tAllPerm (fun j => X (e (.inl j))) p).tensor
        (tAllPerm (fun k => X (e (.inr k))) q)) =
    tAllSplit X ((Equiv.sumCongr p q).trans e) := by

  have eq := unique
    ((split e).trans (((perm p).relabel (fun j => e (.inl j))).pair
      ((perm q).relabel (fun k => e (.inr k)))))
    (split ((Equiv.sumCongr p q).trans e))
  have := congrArg (fun f => f.coh X) eq
  erw [coh_trans, coh_pair, coh_relabel, coh_relabel] at this
  exact this

lemma tAllPerm_split_const (B : C) (p : I' ≃ I) (e : J' ⊕ K ≃ I') (f : J ⊕ K ≃ I)
    (q : J' ≃ J)
    (hl : ∀ j, p (e (.inl j)) = f (.inl (q j)))
    (hr : ∀ k, p (e (.inr k)) = f (.inr k)) :
    (tAllPerm (fun _ => B) p).trans (tAllSplit (fun _ => B) e) =
    (tAllSplit (fun _ => B) f).trans
      ((tAllPerm (fun _ => B) q).tensor (.refl _)) := by
  have h : e.trans p = (Equiv.sumCongr q (Equiv.refl K)).trans f := by
    ext (j|k)
    · exact hl j
    · exact hr k
  have eq := tAllSplit_perm (fun _ => B) f q (Equiv.refl K)
  rw [tAllPerm_refl] at eq
  exact (tAllPerm_split (fun _ => B) p e).trans
    ((congrArg (tAllSplit (fun _ => B)) h).trans eq.symm)

end OAI.CategoryTheory.Langlands
