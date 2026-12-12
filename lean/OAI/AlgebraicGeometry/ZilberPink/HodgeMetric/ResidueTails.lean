module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Subspaces
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneTails

/-!
# Tails under residue
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

open OAI.NumberTheory.Transcendence.MumfordTate.Spec Groups

section
variable [World]

abbrev Fil (i : Ix) := ★ (Filtration i)

@[expose] def FR {i : Ix} (R : Link) (F G : Fil i) : Prop :=
  ∀ p : ★ ℤ, SR R ☆(F p) ☆(G p)
end

lemma f_tail : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) {W : Fil i} {b : ★ ℤ},
    FR f.red W W → ☆(W b = ⊥) → ∀ {d}, Standard d →
      ∀ (F F' G G' : Fil i), FR f.red F F' → FR f.red G G' →
      ☆(IsOpposed W F G) → ☆(IsOpposed W F' G') →
      ∀ p : ★ ℤ,
        SR f.red ☆(deligneTail W G (b+d) p) ☆(deligneTail W G' (b+d) p) := by
  eventually M =>
  intro i _ f W b w bot d sd
  refine Standard.induction ?_ ?_ sd
  · intro F F' G G' _ _ h h' p
    refine byEnds (‡s_bot f.cable.toStrand) ?_
    transfer [h,h',bot]
    simp only [Nat.cast_zero,add_zero]
    exact ⟨(bot_unique ((deligneTail_le_W h.monoW _ _).trans bot.le)).symm,
      (bot_unique ((deligneTail_le_W h'.monoW _ _).trans bot.le)).symm⟩

  · intro j _ ih F F' G G' u v h h' p
    let m := ☆(b + (↑(j+1 : ℕ) : ℤ))
    let q := ☆(m-p+1)
    have l := ‡s_inf (w m) (v q)
    have r := ‡s_inf (ih _ _ _ _ u v h h' p) (ih _ _ _ _ v u
      (by transfer [h]; exact h.swap) (by transfer [h']; exact h'.swap) q)
    have sum := ‡s_direct f l r (by
      transfer [h']
      exact ((h'.swap.disjoint_tail _ _).mono inf_le_right inf_le_right).eq_bot)
    refine byEnds sum ?_
    unfold q m
    transfer [h,h']
    constructor
    · simpa [← add_assoc] using (tail_cut h (b+↑(j+1 : ℕ)) p).symm
    · simpa [← add_assoc] using (tail_cut h' (b+↑(j+1 : ℕ)) p).symm

lemma f_conj : ∀ᵂ M, ∀ {i : Ix} {R}, EntryCorrespondence R →
    ∀ {F F' : Fil i}, FR R F F' →
      FR R ☆(fun j => conjSub (F j)) ☆(fun j => conjSub (F' j)) := by
  eventually M =>
  intro i R r F F' h p x x' g
  have t := h p (‡v_star r g)
  transfer [t]
  rw [mem_conjSub,mem_conjSub]
  exact t

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
