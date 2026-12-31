module

public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI

/-!
# Changing the cone point, and base change squares
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace InvSystem
open Space

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]
    {s : InvSystem k ι} {L : Space k} {π : (i : ι) → L ⟶ s.obj i}

lemma IsAffineLimit.recone (h : s.IsAffineLimit π) {U : Space k} (e : U ≅ L) :
    s.IsAffineLimit (fun j => e.hom ≫ π j) where
  stage := h.stage
  transition := h.transition
  comm a := by rw [Category.assoc, h.comm]
  lift x hx := by
    obtain ⟨y,hy⟩ := h.lift x hx
    exact ⟨e.inv.app y, fun i => by rw [← comp_app,Iso.inv_hom_id_assoc,hy]⟩
  uniq x y a := by
    have : e.hom.app x = e.hom.app y := h.uniq _ _ a
    simpa only [← comp_app,Iso.hom_inv_id,id_app] using congrArg e.inv.app this

set_option backward.isDefEq.respectTransparency.types false in
lemma IsLimit.baseChangeProj_pb {i : ι} [IsDirectedOrder ι]
    (h : s.IsLimit π) {X : Space k} (f : X ⟶ s.obj i) (j : Set.Ici i) :
    IsPullback (pb.fst (π i) f) (h.baseChangeProj f j) (π j.val) (pb.fst _ _) := by
  refine .of_bot ?_ ?_ (pb.isPullback (s.map j.prop) f)
  · simp only [baseChangeProj,h.comm]
    exact pb.isPullback _ _
  · rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma IsAffineLimit.exists_baseChange [Nonempty ι] [IsDirectedOrder ι] [AffineLimitLaw]
    (h : s.IsAffineLimit π) {i : ι} {X Y : Space k} [QcqsScheme X]
    {v : Y ⟶ L} {a : Y ⟶ X} {f : X ⟶ s.obj i}
    (sq : IsPullback v a (π i) f) :
    ∃ q : ∀ j, Y ⟶ (s.baseChange f).obj j, (s.baseChange f).IsAffineLimit q ∧
      ∀ j, IsPullback v (q j) (π j.val) (pb.fst _ _) ∧ q j ≫ pb.snd _ _ = a := by
  let e := sq.isoIsPullback _ _ (pb.isPullback _ _)
  refine ⟨_, (h.law.baseChange f inferInstance).recone e, fun j => ⟨?_, ?_⟩⟩
  · exact (h.baseChangeProj_pb f j).of_iso (e₁ := e.symm)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [e]) (by simp) (by simp) (by simp)
  · rw [Category.assoc]
    exact sq.isoIsPullback_hom_snd _ _ (pb.isPullback _ _)

end InvSystem
end OAI.NumberTheory.Langlands.AG
