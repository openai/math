module

public import OAI.CategoryTheory.Langlands.AllSplit
public import OAI.CategoryTheory.Langlands.AllLast

import OAI.CategoryTheory.Langlands.AllPerm
import OAI.NumberTheory.Langlands.Ctx.Iso.IsoTrivial
import OAI.NumberTheory.Langlands.AcBasic

public section

noncomputable section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open scoped Ac
open tAll Ctx.Iso

variable {C : Ac} [Tensor C] {I J K : Type*}
  [Finite I] [Finite J] [Finite K]

namespace tAll

@[expose] def last (i : I) : Ctx.Iso (ctx I) ((rest i).pair (.leaf i)) :=
  (peel i).trans (.braid ..)

lemma coh_last (X : I → C) (i : I) :
    (last i).coh X = tLast X i := by
  rw [last, coh_trans, coh_braid]
  rfl

lemma coh_last_factor (X : I → C) {Y : Ctx I} {i : I}
    (g : Ctx.Iso (ctx I) (Y.pair (.leaf i))) :
    ∃ h : IsoA (tRest X i) (Y.eval X),
      g.coh X = (tLast X i).trans (h.tensor (.refl _)) := by
  have hb : Function.Bijective (Y.pair (.leaf i)).lab :=
    (Function.Bijective.of_comp_iff _ g.equiv.bijective).mp (by
      erw [show _ ∘ _ = index I from funext g.lab]; exact (index I).bijective)
  have hn (p) : Y.lab p ≠ i :=
    fun h => Sum.inl_ne_inr (hb.1 (a₂ := .inr ()) (a₁ := .inl p) h)
  let f : Y.pos → {j // j ≠ i} := fun p => ⟨_, hn p⟩

  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have he : (Y.pair (.leaf i)).lab (.inl a) = (Y.pair (.leaf i)).lab (.inl b) :=
        congrArg Subtype.val h
      exact Sum.inl.inj (hb.1 he)
    · rintro ⟨j,hj⟩
      obtain ⟨p|_,hp⟩ := hb.2 j
      · exact ⟨p, Subtype.ext hp⟩
      · exact (hj hp.symm).elim
  let t : Ctx.Iso Y (rest i) := ⟨(Equiv.ofBijective f hf).trans (index _).symm,
    fun p => congrArg Subtype.val ((index _).apply_symm_apply (f p))⟩
  refine ⟨t.symm.coh X, ?_⟩
  rw [unique g ((last i).trans (t.symm.pair (.refl _))),
    coh_trans, coh_pair, coh_refl, coh_last]
  rfl

end tAll

lemma tAllSplit_braid (X : I → C) (e : J ⊕ K ≃ I) :
    (tAllSplit X e).trans (tBraid ..) =
    tAllSplit X ((Equiv.sumComm ..).trans e) := by
  have h := congrArg (fun f => f.coh X)
    (unique ((split e).trans (.braid ..)) (split ((Equiv.sumComm ..).trans e)))
  rw [coh_trans, coh_braid] at h
  exact h

lemma tAllSplit_last (X : I → C) (e : J ⊕ K ≃ I) (k : K) :
    ∃ h : IsoA (tRest X (e (.inr k)))
        ((tAll fun j => X (e (.inl j))) ⊗ₒ tRest (fun k => X (e (.inr k))) k),
      (tAllSplit X e).trans
        (tLastWith (tAll fun j => X (e (.inl j))) (fun k => X (e (.inr k))) k) =
        (tLast X (e (.inr k))).trans (h.tensor (.refl _)) := by
  let g := (last k).relabel (fun k => e (.inr k))
  let r := (relabelPair (rest k) (.leaf k) (fun k => e (.inr k))).symm
  obtain ⟨h, hh⟩ := coh_last_factor X
    ((split e).trans (((refl _).pair (g.trans r)).trans (assoc _ _ (.leaf (e (.inr k)))).symm))
  unfold g r at hh
  erw [coh_trans, coh_trans, coh_pair, coh_trans, coh_refl, coh_relabel, coh_last,
    coh_symm X (relabelPair ..), coh_relabelPair,
    IsoA.trans_refl, coh_symm X (assoc ..), coh_assoc] at hh
  exact ⟨h, hh⟩

end OAI.CategoryTheory.Langlands
