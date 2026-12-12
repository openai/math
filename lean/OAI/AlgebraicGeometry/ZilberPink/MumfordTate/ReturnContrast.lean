module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightTest

/-!
# Packet contrast
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band
variable [M : World] [Arith M]

structure SmallReturns {I : Type} [Fintype I] [DecidableEq I] (k : ★ℝ)
    (P : GL I (★ℂ)) (z : ★ℂ) : Prop where
  nz : z ≠ 0
  cost (β) : Limited β → 7/10 < st β →
    Both (Poly (swell k β)) P ∧ Holds (Poly (swell k β)) z ∧ Holds (Poly (swell k β)) (2*z)⁻¹

variable [BandRules M] [AutWorld M]
variable {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E] (R : ExpressionBounds X e)
local notation "W" => Ix.E (X.track e)

lemma quarrel {k α b₀ b₁} {K} {I : Ix} {L x u}
    (call : Call X I L k α b₀ b₁ K x u) {y : K}
    {s : Head X} {z : ★ℂ}
    (cheap : SmallReturns k (comparison X e s) z)
    {i j : W} (ne : i ≠ j)
    {v : Bool → Matrix W Unit (★ℤ)}
    (rib : ∀ b, DigitBand k i j R.d R.w (comparison X e s) (polarity z b) (v b))
    (low : ∀ a p, LowJump X k (u a p))
    (home : ∀ a p, landing X (u a p) = s)
    (fix : ∀ a p b, (jumpMove X e (u a p)).val * (v b).map (algebraMap (★ℤ) (★ℤ_[2])) = (v b).map (algebraMap (★ℤ) (★ℤ_[2])))
    (near : ∀ a, ∃ l, ∀ p : CardAt L l,
      Holds (Surf k) (rotate K (cardAut p) y - polarity z a)) : False := by
  obtain ⟨A⟩ := R.response call (flagDifference_high ne _ _ R.width y)
  choose l near using near
  obtain ⟨J,w⟩ := exists_wide call.interval.k (R.N (R.B+1))
  let y' l (p : CardAt L l) := rotate K (cardAut p) y
  let T b c := ValuedLattice.pull (J.zMap (v b)) ((A.meter c).run J
    (saucer k ne R.d R.w (comparison X e s) R.B (y' _ (A.pick c))))
  have exactD (c) := A.exact_low c (low _ _)
  have sync b : A.U.Sync (T b) := by
    apply ((A.read w.valid).pull (J.pMap ((v b).map (algebraMap (★ℤ) (★ℤ_[2])))) (w.valid.line Unit)).congr
    intro c
    rw [← pull_comp, ← pMap_mul,fix,pMap_int,exactD]
    unfold display awake
    rw [home,flagDifference_scale]; rfl
  obtain ⟨t,h,g⟩ := ((A.U.broadcast (sync false)).and (A.U.broadcast (sync true))).exists
  have run a b : T b (t,l a) = (A.meter _).run J (bell R.B a b) := by
    have lim := (A.meter (t,l a)).limited
    obtain ⟨p,c,z⟩ := cheap.cost _ lim
      (call.interval.floor.trans_le (Limited.st_mono call.interval.b₀_lim lim (A.interval t).1))
    exact test_pull ne (rib b) _ R.width
      (exactD (t,l a) ▸ (A.cost (t,l a)).relax (.cost (by exact_mod_cast R.price)))
      w (near a _) cheap.nz p c z
  have lt a b (h : a ≠ b) : size (T b (t,l a)) < size (T a (t,l a)) := by
    rw [run,run]; exact bell_gt _ w h
  have tt := lt true false (by decide)
  rw [h _ (l false),g _ (l false)] at tt
  exact tt.asymm (lt _ _ (by decide))

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
