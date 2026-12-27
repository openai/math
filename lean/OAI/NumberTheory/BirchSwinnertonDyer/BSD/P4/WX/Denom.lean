module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Denom.Amount
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CatCenter.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PinInversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpotCheck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Sep

/-!
# Denominators on leg slots

Log endpoints for legs; denominators apply to the full quotient
sheaf arrow. Thus also on sections, with scaled inverse in the
representation at wide twists. See `denom_pin` for pins,
`denom_interval` for leg intervals and `sweep` for the bound using successful shifts.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot LegTwist Leg

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

/-- Explicit denominator for pin increase against a leg. -/
theorem denom_pin (hb : W.b.Light) (hw : W.Valid w) (i : W.I)
    {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s)
    {A : Cut W.L} (hA : ∀ j, A.val j = m • Leg.band a b)
    {P : Cut W.P}
    (hP : ∀ j, P.val j = s • Pole.atBase (.finite (ratPlace p))) :
    CatCenter.Invertible (Denom.pin p a b m s)
      (increase (QSlot (W.XG (.clear _) w) [legCut i A]) (pinCut i P)) := by
  exact Fare.pin_const hb hw i hab m p hs hA hP

theorem denom_interval (hb : W.b.Light) (hl : W.Loose (.clear _)) (hw : W.Valid w) (i : W.I)
    (z : ℕ) (A B : Cut W.L)
    (h : ∀ j, ∃ a b c d : ℝ, ∃ m n : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
      Denom.Enough z a b c d m n ∧
      ((A.val j = m • Leg.band a b ∧ B.val j = n • Leg.band c d) ∨
       (B.val j = m • Leg.band a b ∧ A.val j = n • Leg.band c d))) :
    CatCenter.Invertible z
      (increase (QSlot (W.XG (.clear _) w) [legCut i A]) (legCut i B)) := by
  obtain ⟨s,e⟩ := interval_suite z h; exact clean_denominator hw hl i z s (W.sep_rat hb hw i _ _ e)

lemma sweep (hb : W.b.Bounded) (hw : W.Valid w) (i : W.I)
    {a b c d : ℝ} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    {m n : ℕ} {A B : Cut W.L}
    (hA : ∀ j, A.val j = m • Leg.band a b)
    (hB : ∀ j, B.val j = n • Leg.band c d) :
    CatCenter.Invertible (Denom.sweep (d-a) m n)
      (increase (QSlot (W.XG (.clear _) w) [legCut i A]) (legCut i B)) :=
  denom_interval hb.light (W.loose_bounded _ hb) hw i _ _ _ fun j =>
    ⟨_,_,_,_,_,_,ab,bc,cd,Denom.sweep_enough le_rfl m n, .inl ⟨hA j,hB j⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
