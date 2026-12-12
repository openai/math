module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Targets
import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Span
import OAI.NumberTheory.Transcendence.Groups.Group.Descent

/-!
# FaithfulTensor target

Completes the proof via the representation on product columns.
-/

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor

open Matrix OAI.NumberTheory.Transcendence Groups Pink Function FaithfulTensor

public theorem exists_faithfulTensor : FaithfulTensorExists := by
  intro G conn red center
  have A : Adj G := ⟨conn, red, center⟩
  have := A.finite
  let := Fintype.ofFinite (Atom G)
  obtain ⟨F⟩ := exists_frame G
  let := G.closed.affine_subgroup
  let H : QGrp := {
    n := F.J
    sub := F.rep.range
    closed := F.regular.zClosed_monoidHom_range
    rational := by
      rintro σ _ _ ⟨g, rfl⟩
      exact ⟨G.gal σ g, (F.twist_rep σ g).symm⟩ }
  let f : G.Hom H := {
    hom := F.rep.rangeRestrict
    regular := regular_subtype_iff.mpr F.regular
    gal := fun σ g => Subtype.ext (F.twist_rep σ g).symm }
  have bij : Bijective f :=
    ⟨fun _ _ h => F.inj A (congrArg Subtype.val h), F.rep.rangeRestrict_surjective⟩
  let e : G ≃* H := .ofBijective f.hom bij
  let := H.closed.affine_subgroup
  have inv : Regular e.symm := Regular.symm_mulEquiv (f := e) f.regular
  have fixed (T : Subgroup (GL H.n ℂ)) (le : T ≤ H.sub) (tor : IsTorus T) :
      ∃ v : H.n → ℂ, v ≠ 0 ∧ ∀ t ∈ T, t.val *ᵥ v = v := by
    let r := e.symm.toMonoidHom.comp (Subgroup.inclusion le)
    let p := G.sub.subtype.comp r
    have tor' := tor.range p (inv.comp (regular_subtype_iff.mpr
      regular_subtype_val : Regular (Subgroup.inclusion le))).subtype_val
    have le' : p.range ≤ G.sub := by rintro _ ⟨t, rfl⟩; exact (r t).property
    choose x m n hx using A.fixed p.range le' tor'
    let y : Tuple G := fun i => ⟨x i, m i⟩
    refine ⟨F.col y, F.col_ne y fun i h => n i (congrArg Subtype.val h), fun t ht => ?_⟩
    let s : T := ⟨t, ht⟩
    have ys : Frame.act (r s) y = y :=
      funext fun i => Subtype.ext (hx i ⟨p s, s, rfl⟩)
    have val : F.mat (r s) = t.val :=
      congrArg (fun h : H => h.val.val) (e.apply_symm_apply (Subgroup.inclusion le s))
    rw [← val, F.apply_col, ys]
  refine ⟨H, f, bij, ?_, ?_, fixed⟩
  · apply top_unique
    exact (F.full A).ge.trans <| Submodule.span_mono (by
      rintro _ ⟨g, rfl⟩; exact ⟨f g, rfl⟩)
  · obtain ⟨v, n, _⟩ := fixed ⊥ bot_le .bot
    by_contra h
    exact n (funext fun i => (h ⟨i⟩).elim)

end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor
