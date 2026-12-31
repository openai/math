module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Stem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Quay

/-!
Every Quay's unary embedding is a stem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Context
variable {k G : Type} [Field k] [Group G]

namespace Quay

variable (F : Frame k G) [Quay F]

lemma cart {X Y : (unarySite F).Test} (f : (deck F).incl.obj X ⟶ (deck F).incl.obj Y) :
    Cartesian ((plant F).map f) := by
  obtain ⟨z,h,g⟩ : ∃ z, ∃ h, f = (deck F).shift z X ≫ (deck F).incl.map h :=
    ⟨_,(deck F).factor _ _ rfl⟩
  rw [g,(plant F).map_comp]
  have : IsIso ((plant F).map ((deck F).shift z X)) := (plant F).functor.map_isIso ((deck F).shift z X)
  exact (Cartesian.of_iso _).comp (F.cartesian_of_total
    ((Pseudo.cartesian_incl_map_iff h).2 (IsPrest.cartesian h)))

lemma shift_bij : Function.Bijective (shift (free G 1)) :=
  Function.bijective_iff_has_inverse.mpr ⟨fun f => (f.label 0).z,fun _ => rfl,
    fun f => hom_ext (by
      intro i
      obtain rfl : i = 0 := Subsingleton.elim ..
      exact Label.ext (Subsingleton.elim ..) rfl)⟩

instance : Stem (plant F) where
  cart {X Y} := cart F (X := (deck F).up X) (Y := (deck F).up Y)
  ff := by
    intro X Y
    constructor
    · intro f g h
      have ht : (deck F).tag f = (deck F).tag g := shift_bij.1 (by
        rw [← plant_subst, ← plant_subst,h])
      exact Pseudo.DeckArr.ext ht h
    · intro f
      obtain ⟨z,hz⟩ := shift_bij.2 (F.subst f)
      exact ⟨⟨z,f,hz.symm⟩,rfl⟩
  not_bare X h := Nat.succ_ne_zero 0 ((bare F _).1 h)
  dichotomy X := by
    rw [bare]
    by_cases h : (F.idx X).n = 0
    · exact Or.inl h
    · let s := (coord (F.idx X) ⟨0,Nat.pos_of_ne_zero h⟩).toOne
      exact Or.inr ⟨(deck F).incl.obj (F.evalObj X s),⟨F.arr s (𝟙 _)⟩⟩

end Quay
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
