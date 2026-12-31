module

public import OAI.NumberTheory.Langlands.FRep.Fixed
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Exactness of invariants over a semisimple restriction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G]
  {X Y Z : FRep k G} {i : X.Hom Y} {p : Y.Hom Z} (S : Subgroup G) [S.Normal]

theorem ShortExact.fixed (h : ShortExact i p) (hs : (Y.comp S.subtype).Semisimple) :
    ShortExact (i.fixed S) (p.fixed S) where
  injective := fun _ _ e => Subtype.ext (h.injective (congr_arg Subtype.val e))
  surjective z := by
    obtain ⟨s, he⟩ := hs.exists_rightInverse (p.restrict S.subtype) h.surjective
    refine ⟨⟨s z.1, ?_⟩, Subtype.ext (he _)⟩
    intro g
    exact (s.isIntertwining _ _ g z.1).symm.trans (congr_arg s (z.2 g))
  exact y := by
    constructor
    · intro e
      obtain ⟨x, hx⟩ := (h.exact y.1).mp (congr_arg Subtype.val e)
      refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
      intro g
      apply h.injective
      rw [i.isIntertwining, hx]
      exact y.2 g
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (h.zero _)

theorem SES.fixed (h : X.SES Y Z) (hs : (Y.comp S.subtype).Semisimple) :
    (X.fixed S).SES (Y.fixed S) (Z.fixed S) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.fixed S hs).ses

private theorem fixed_dual_aux (hs : (X.comp S.subtype).Semisimple) :
    (X.fixed S).dual.IsSubquotient (X.dual.fixed S) := by
  have h := X.ses_sub_quot (X.fixedSubrep S)
  have h' := h.dual.fixed S (by rw [comp_dual]; exact hs.dual)
  have hk : S ≤ (X.fixed S).dual.ρ.ker := by
    intro g hg
    change (X.fixed S).dual.ρ g = 1
    rw [ρ_dual, show (X.fixed S).ρ g⁻¹ = 1 from X.le_ker_fixed S (S.inv_mem hg)]
    rfl
  exact ((X.fixed S).dual.fixed_iso_of_le S hk).symm.isSubquotient.trans h'.isSubquotient_right

theorem fixed_dual (hs : (X.comp S.subtype).Semisimple) :
    (X.dual.fixed S).Iso (X.fixed S).dual := by
  apply IsSubquotient.antisymm _ (fixed_dual_aux S hs)
  have h := fixed_dual_aux (X := X.dual) S (by rw [comp_dual]; exact hs.dual)
  exact (X.dual.fixed S).dual_dual.symm.isSubquotient.trans
    (h.trans (X.dual_dual.fixed S).isSubquotient).dual

end OAI.NumberTheory.Langlands.FRep
