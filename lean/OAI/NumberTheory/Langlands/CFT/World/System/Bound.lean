module

public import OAI.NumberTheory.Langlands.CFT.World.System.Inflation
public import OAI.NumberTheory.Langlands.CFT.Sylow
import OAI.NumberTheory.Langlands.CFT.World.Tower
import OAI.NumberTheory.Langlands.RingHom.ExplicitEmb

/-! Reduction of the upper bound to the prime cyclic case. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.World.System

open Langlands

open Function

variable {W : World} {K L M : W.Obj}

variable (A : System W)

/-- Upper bound for the prospective class formation. -/
def Bound : Prop :=
  ∀ ⦃K L : W.Obj⦄ (f : Emb K L), f.IsGalois → BoundedH (A.act f)

theorem bound_of_prime
    (h : ∀ ⦃K L : W.Obj⦄ (f : Emb K L), f.IsGalois → f.degree.Prime → BoundedH (A.act f)) :
    A.Bound := by
  suffices ∀ n : ℕ, ∀ {K L : W.Obj} (f : Emb K L), f.IsGalois → f.degree = n →
      BoundedH (A.act f) from fun _ _ f hf => this _ f hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K L f hf e
    subst n
    have := f.finiteGal
    apply boundedH_induction
    · rw [f.card hf]
      exact h f hf
    · intro H hH
      obtain ⟨M, i, j, e, rfl, _⟩ := fixed hf H
      have hj := Emb.tower hf i j e
      apply A.bound_inc i f j e
      refine ih _ ?_ j hj rfl
      have hr : Nat.card (inc i f j e).range = Nat.card j.Gal :=
        Nat.card_range_of_injective (RingHom.galIncl_injective ..)
      rw [← f.card hf, ← j.card hj, ← hr]
      exact lt_of_le_of_ne
        (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _))
        (mt (Subgroup.card_eq_iff_eq_top _).mp hH)
    · intro H normal hb _ hH
      obtain ⟨M, i, j, e, he, hi⟩ := fixed hf H
      apply (A.inflation j e (hi normal) hf).boundedH
      · rw [ker_eq, show (inc i f j e).range = H from he]
        exact hH
      refine ih _ ?_ i (hi normal) rfl
      have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hb
      change i.hom.degree < _
      rw [← RingHom.index_galIncl i.hom j.hom (congrArg Emb.hom e) hf f.finite, he,
        ← f.card hf, ← H.card_mul_index]
      exact lt_mul_of_one_lt_left (Nat.pos_of_dvd_of_pos H.index_dvd_card Nat.card_pos)
        Finite.one_lt_card

end OAI.NumberTheory.Langlands.CFT.World.System
