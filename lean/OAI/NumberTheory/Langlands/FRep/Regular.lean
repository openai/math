module

public import OAI.NumberTheory.Langlands.FRep.InductionCharacter

/-!
# Induce after restriction
-/

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
  (V : FRep k G) (f : H →* G) [f.range.FiniteIndex]

public theorem embeds_comp_ind : V.Embeds ((V.comp f).ind f) := by
  let m := (V.comp f).indAdj V f (.id _)
  have e (x : V) (g : G) : (V.comp f).indEval f g (m x) = V.ρ g x :=
    (V.comp f).indEval_adj V f (.id _) x g
  refine ⟨m,fun x y h => ?_⟩
  have := congrArg ((V.comp f).indEval f 1) h
  rwa [e, e, map_one, Module.End.one_apply, Module.End.one_apply] at this

open Classical

public theorem char_comp_ind [f.range.Normal] (hf : Function.Injective f) (g : G) :
    ((V.comp f).ind f).char g = if g ∈ f.range then f.range.index * V.char g else 0 := by
  have eq (i : G ⧸ f.range) : g • i = i ↔ g ∈ f.range := by
    change (g : G ⧸ f.range) * i = i ↔ _
    rw [mul_eq_right, QuotientGroup.eq_one_iff]
  split_ifs with hg
  · let := Fintype.ofFinite (G ⧸ f.range)
    let s : CosetSection f := default
    rw [char_ind _ hf s, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    have val (i : G ⧸ f.range) :
        (V.comp f).char (s.cocycle g i) = V.char g := by
      have h := s.mul_cocycle g i
      rw [(eq i).mpr hg] at h
      have c : f (s.cocycle g i) = (s i)⁻¹ * g * (s i)⁻¹⁻¹ := by
        rw [inv_inv, mul_assoc, ← h, inv_mul_cancel_left]
      rw [char_comp,c,char_conj]
    simp [eq,hg,val]
  · exact char_ind_zero _ hf (fun i => (eq i).not.mpr hg)

end OAI.NumberTheory.Langlands.FRep
