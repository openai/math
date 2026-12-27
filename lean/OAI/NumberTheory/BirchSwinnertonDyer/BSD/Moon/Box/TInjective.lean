module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unitor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TInjective.TInjectiveImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RightImpl

/-!
# Injectivity and primary torsion

Key purity lemma: the primary torsion part of an injective box is injective.
This is a Baer criterion argument with noetherian generators.
We also show that raw push preserves termwise primary boxes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section

namespace BSD.Moon.Box

open CategoryTheory

variable {X Y : Land} {B I : Box X}

theorem RawCart.rawPrimary {p : Nat.Primes} {f : Y ⟶ X}
    {C : Box Y} {e : (pull f B).raw C}
    (h : RawCart f e) (c : RawPrimary p C) : RawPrimary p B := by
  exact TInjective.push h c

variable (p : Nat.Primes)

theorem Inj.primary_part (i : Inj I) : Inj (boxdot p (U p X) I) := by
  exact TInjective.tors p i

theorem Inj.boxdot_ac {K : Type} [Field K] [Countable K] [IsAlgClosed K]
    (f : X ⟶ spec K) {A : Box (spec K)} (a : A.IsDivisible)
    (i : Inj I) : Inj (boxdot p (pull f A) I) := by
  exact TInjective.ac p f a i

end BSD.Moon.Box

end

/-!
# Primary resolutions
-/

public section

namespace BSD.Moon.Box

open CategoryTheory

variable {X : Land} {A : Box X} {p : Nat.Primes}

private theorem qi (h : Primary p A) : (boxdot.unit p A.resolve).QI 0 :=
  boxdot.qi_unit A.divisible_resolve.divMod (A.qi_embed.primary_iff.mp h)

theorem Primary.inj_rep (h : Primary p A) :
    ∃ I : Box X, ∃ s : A ⟶ I, I.Inj ∧ RawPrimary p I ∧ Deg 0 s ∧ IsIso s := by
  have := (qi h).iso
  exact ⟨_, dcl A.embed ≫ inv (dcl (boxdot.unit p A.resolve)),
    A.inj_resolve.primary_part p, rawPrimary_boxdot p _ _,
    A.deg_dcl_embed.comp boxdot.closed_unit.deg_dcl.inv₀, inferInstance⟩

theorem RawPrimary.embed (h : RawPrimary p A) :
    ∃ I : Box X, ∃ u : A.raw I, I.Inj ∧ RawPrimary p I ∧ u.QI 0 ∧ u.Monic ∧
      ∀ i, A.RawGE i → I.RawGE i := by
  obtain ⟨u,e⟩ := boxdot.monic_unit.exists_lift boxdot.closed_unit.deg A.embed
    (fun x t => boxdot.mem_range_unit.mpr ((h x t).map _))
  refine ⟨_,u,A.inj_resolve.primary_part p,rawPrimary_boxdot p _ _,?_,?_,?_⟩
  · exact (qi h.primary).of_comp_left
      (boxdot.monic_unit.closed boxdot.closed_unit (by rw [e]; exact A.closed_embed))
      (by rw [e]; exact A.qi_embed)
  · have m := A.monic_embed
    rw [← e] at m
    exact fun x _ _ g => m x (congrArg (boxdot.unit _ _ x) g)
  · intro i a
    simpa only [zero_add] using RawGE.boxdot p (rawSingle_U p X).ge a.resolve

end BSD.Moon.Box

end

/-! Thin dependency bridge for raw cartesian arrows on injectives. -/

public section

namespace BSD.Moon.Box

open CategoryTheory

theorem tensor_inj_cart {X Y : Land} {A : Box X} {B : Box Y}
    {f : Y ⟶ X} {u : (pull f A).raw B} (h : RawCart f u) (i : B.Inj) :
    Cart f (dcl u) ∧ A.Inj := by
  exact ⟨h.cart i,h.inj i⟩

end BSD.Moon.Box

end
end OAI.NumberTheory.BirchSwinnertonDyer
