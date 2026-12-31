module

public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
public import OAI.NumberTheory.Langlands.PPLength

/-!
# Descent to a quotient by comparing lengths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

universe u

variable {C : Ac.{u}} {S : RawPP C}
variable {R R' : Type} [AddCommGroup R] [PartialOrder R] [AddCommGroup R'] [PartialOrder R']
variable {T : RankPP C R} {T' : RankPP C R'}

theorem exists_factor
    (f : S.Hom T) (g : S.Hom T') (r : R → R') (hf : f.Surjective)
    (h : ∀ {a} (p : S.pred a), T'.len (g p) = r (T.len (f p))) :
    ∃ k : T.Hom T', ∀ ⦃a⦄ (p : S.pred a), k (f p) = g p := by
  apply g.exists_descend f hf
  intro a p q e
  have aux (p q : S.pred a) (e : f p = f q) : g p ≤ g q := by
    have he : T'.len (g (p ⊓ q)) = T'.len (g p) := by
      rw [h, h, f.app_inf, e, inf_idem]
    rcases (g.mono (inf_le_left (a := p) (b := q))).eq_or_lt with hp | hp
    · rw [← hp]
      exact g.mono inf_le_right
    · exact ((T'.strict hp).ne he).elim
  exact le_antisymm (aux p q e) (aux q p e.symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
