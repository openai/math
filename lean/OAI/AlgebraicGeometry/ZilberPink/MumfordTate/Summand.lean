module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Load
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TranslateMatrices

/-!
# External summand
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

abbrev WeightSummand [M : World] (i : Ix) := ★(Summand i.α)

section
variable [M : World] [Arith M] [BandRules M]
variable {i : Ix}

-- need Nonempty FI yes.
abbrev WeightSummand.deck (S : WeightSummand i) : Ix := ☆(FI.of (↥S.s))

abbrev WeightSummand.posts (S : WeightSummand i) : Matrix i.E S.deck.E (★ℤ) :=
  asMat ℤ i.E S.deck.E ✧(S.incl)

abbrev lone (i : Ix) (v : iVec ℤ i.E) :=
  asMat ℤ i.E Unit ✧(sole v)
end

lemma finite_deck : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (S : WeightSummand i), Finite S.deck.E := by
  eventually M =>
  have := ‡indexWorld
  intro i _ S
  apply Ix.finite
  apply ((Ix.finite_iff i).mp inferInstance).of_le
  transfer
  exact Fintype.card_subtype_le _

local notation "O" => ℤ_[2]

lemma Wake.boat {I : Type} {G : Type*} [DecidableEq I] [Fintype I] [Group G] {ρ : G →* GL I O}
    {v : I → ℤ} {S : Summand I} {d : ℕ}
    (w : Wake ρ v S d) (g : ρ.range) :
    g.val.val * post S O * sole (back S v g.val) = (sole v).map (algebraMap ℤ O) := by
  ext i u
  have e : (g.val.val * post S O) *ᵥ back S v g.val = Int.cast ∘ v := by
    rw [←mulVec_mulVec,w.back_post,mulVec_mulVec,Units.mul_inv,one_mulVec]
  change _ = (algebraMap ℤ O) (v i)
  rw [eq_intCast]
  exact congrFun e i

lemma framing : ∀ᵂ M, ∀ [BandRules M] [JetComparison M]
    {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]
    {Z : ★Hall} {f : ★(Pass Z X.X.H)}
    {v : iVec ℤ (X.track e).E} {S : WeightSummand (X.track e)} [Finite S.deck.E] {d r : ★ℕ}
    {b : PacketSteps Z (singleAction S.deck)} {x : translateCoeffs S.deck},
    ☆(Wake (gammaOn X.X f e) v S d) →
    ☆(∀ j (p : HodgeBounds.Pick b.leaf j) k,
      PadicInt.toZModPow (2*r) (back S v (journey X.X f e b p).val k) =
        PadicInt.toZModPow (2*r) (x j k)) →
    ∀ i (p : CardAt (register b) i),
      Frame r S.posts (lone _ v) (returnMatrix X e f b p).val (translateMatrix S.deck x i) := by
  eventually M =>
  intro _ _ X e _ Z f v S _ d r b x wake h i p
  unfold Frame WeightSummand.posts oil returnMatrix lone
  constructor
  · lin_transfer [wake]
    intro w
    exact w.frame_move (journey X.X f e b p)
  refine ⟨asMat O S.deck.E Unit ✧(sole (back S v (journey X.X f e b p).val)),?_,?_⟩
  · lin_transfer [wake]
    intro w
    exact w.boat (journey X.X f e b p)
  intro K le
  apply JetComparison.congr _ _ _ _ le
  transfer [h]
  ext k u; exact h i p k

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
