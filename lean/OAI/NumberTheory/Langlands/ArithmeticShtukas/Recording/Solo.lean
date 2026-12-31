module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Listen

/-!
# One moving generator

Fix choices once and for all to make comparisons more literal across
horizontal recipient, disk mission, and receiver.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
open Filter FundamentalCurve WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
  (r : Recording L D p) {J : Type} [Finite J]
  [L.CanFold] (y : J) (k : J → ℤ) {X : B.R.N}

def solo : (L.prod (Option J)).Spec (L.prod Bool) :=
  (r.exists_solo 1 y k).choose

theorem solo_ok : r.Solo 1 y k (r.solo y k) :=
  (r.exists_solo 1 y k).choose_spec

theorem solo_quiet (j : Option J) (hj : j ≠ some y) (x : L.unary.pred X) :
    (r.solo y k).sp (L.axis j x) =
      L.axis false (L.shift (r.turn 1 k j) x) := by
  rw [r.solo_ok y k j x]
  simp [channel, liftTurn, hj]

theorem solo_loud (x : L.unary.pred X) :
    (r.solo y k).sp (L.axis (some y) x) = L.axis true x := by
  rw [r.solo_ok y k _ x]
  simp [channel, liftTurn]

/-- FG sample. On a residual set each fixed finite list of tests
on these specializes to the corresponding tests on the solo by
the Echo property. No promise all cuts simultaneously! -/
def demo (x : (L.prod (Option J)).pred X) (z : Cyc.Pt p) : D.pred X :=
  r.duo.rep ((r.solo y k).sp x) z

theorem demo_quiet (j : Option J) (hj : j ≠ some y) (x : L.unary.pred X) :
    ∀ᶠ z in residual _, r.demo y k (L.axis j x) z =
      r.still (L.shift (r.turn 1 k j) x) := by
  simp only [demo, solo_quiet _ _ _ _ hj]
  exact r.quiet _

theorem demo_loud (x : L.unary.pred X) :
    ∀ᶠ z in residual _, r.demo y k (L.axis (some y) x) z = r.swing z x := by
  simp only [demo, solo_loud]
  exact r.loud x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
