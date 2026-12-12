module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Summand
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitContext

/-!
# The orbitTranslations argument
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

abbrev IntegralColumns [M : World] (X : InternalSystem) (e : ★TensorExpr) :=
  iVec ℤ (X.track e).E

def Within [M : World] (X : InternalSystem) {Z : ★Hall} (f : ★(Pass Z X.X.H))
    (m : ★(Z.Mark)) (C : ★ℝ) (y : Head X) : Prop :=
  ☆(∃ p, p ∈ sectorLocus X.X f m C ∧ f.lift p = y)

/-- Even pace `2*D` counts packets: `D` exceeds twice the `squares`. -/
def Deep [M : World] [Arith M] (X : InternalSystem) (e : ★TensorExpr) (D : ℕ) : Prop :=
  ∃ n : ℕ, (n : ★ℕ) = ☆(squares X.X e) ∧ 2*n < D

lemma deep : ∀ᵂ M, ∀ (X : InternalSystem) (e : ★TensorExpr) [Finite (X.track e).E],
    ∃ D, Deep X e D ∧ 0 < D := by
  eventually M =>
  intro X e _
  obtain ⟨n,h⟩ := ‡square_std X e
  exact ⟨_,⟨n,h,Nat.lt_succ_self _⟩,Nat.succ_pos _⟩

lemma sounding : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]
    {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}
    {v : IntegralColumns X e} {S : WeightSummand (X.track e)} [Finite S.deck.E] {d : ★ℕ}
    {R : ExpressionBounds X e} {δ N D r k},
    DyadicStep (2*D) r k → Deep X e D → OrbitContext X f m C → Subpower k C →
    ☆(Wake (gammaOn X.X f e) v S d) → Subpower k (d : ★ℝ) →
    Limited (level (sLog k) δ) →
    (∀ y, Within X f m C y → LoadControl R k δ N S.posts (lone _ v) y) →
    ¬ ☆(WeightStep (gammaOn X.X f e) v r) := by
  eventually M =>
  intro _ _ _ X e _ Z f m C v S _ d R δ N D r k pace deep bay cheap wake sub lim press stir
  have bar := bay.bar
  have good := R.scope.good
  obtain ⟨b,mail,x,h,eq⟩ : ∃ b : PacketSteps Z (singleAction S.deck),
      ☆(Mail X.X f m C (2 ^ (2*r * squares X.X e)) b) ∧
      ∃ x : translateCoeffs S.deck, ☆(swirl r d x) ∧
        ☆(∀ j (p : HodgeBounds.Pick b.leaf j) i,
          PadicInt.toZModPow (2*r) (back S v (journey X.X f e b p).val i) =
            PadicInt.toZModPow (2*r) (x j i)) := by
    transfer [bar,good,wake,stir]
    exact bar.orbitTranslations good wake stir
  have := ‡finite_bitIx
  have : Finite (singleAction S.deck).E := inferInstanceAs (Finite (bitIx.sum S.deck).E)
  obtain ⟨n,sq,lt⟩ := deep
  have u := pace.count (n := 2*n) (by omega)
  rw [‡two_radix,pow_mul] at u
  have c : Cost k (1/2) (☆((2 : ℕ) ^ (2*r * squares X.X e)) : ★ℕ) := by
    apply u.of_le
    transfer [sq]
    rw [Nat.cast_id] at sq
    rw [sq,← pow_mul,← pow_mul,← mul_assoc,mul_comm r]
    simp
  obtain ⟨B⟩ := ‡beacon R (b := b) (f := f) (m := m) bay.im (by transfer [bar]; exact bar.cost) (by transfer +merge [mail]; exact mail)
    pace.huge cheap c (by norm_num)
  exact freight pace B lim (fun j p => press _ (by
    unfold Within
    transfer [mail]
    exact ⟨_,mail.region p,rfl⟩)) (‡framing wake eq)
    (‡imbalanced _ x (by transfer +merge [h]; exact h) (by transfer [wake]; exact wake.pos) sub)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
