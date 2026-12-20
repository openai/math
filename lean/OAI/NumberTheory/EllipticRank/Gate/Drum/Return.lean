module
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.Pair
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.Bounce
public import OAI.NumberTheory.EllipticRank.Gate.Drum.Path

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {A : Problem ι} {R I : Type} {k : ℕ}
variable {f f' : E.Ω → X A R I k} {g : E.Ω → Y A R}

variable [Finite R] [Finite I]
  (spirit : Spirit E) {a b M claim : ℝ}
  (ready : Ready A k a b M claim) (small : (Nat.card I : ℝ) * k ≤ M)
  (w : E.lex.Seat (fuel E A R))

include spirit ready small

lemma forwardH (tx : XTyped f)
    {τ : E.lex.Trace} {G : Exact E.Ω}
    (h : τ.Good G) (l : τ.Live G f) (n : w.root ∉ τ.roots) :
    val E R I k a b claim ≤
      (τ.enlarge {w.root}).H (G + tap w.sym) (output A f w.sym) +
        (2*k + 1/a) * (xCap E A R I k - τ.H G f) := by
  have j := spirit.lower ready small (w.add_good h n 0) (l.enlarge_left _ _)
    (.le Test.snd_le) tx (fuel_typed w)
  rwa [H_fresh w h n l, (fuel_open ..).rate, add_sub_add_right_eq_sub] at j

omit spirit ready small in
/-- Three scalar propagation checks. -/
structure Safe (a b : ℝ) (m u δ : ℝ) : Prop where
  nn : 0 ≤ δ
  fwd : ∀ q ∈ Set.Icc a b, 1+u ≤ (1+δ)*(1-q) + m*q
  down : ∀ q ∈ Set.Icc a b, -(1+u) ≤ (-1+δ)*(1-q) + (-m)*q
  up : ∀ q ∈ Set.Icc a b, 1 ≤ (1+δ)*(1-q) + 0*q

/-- Activation on an auxiliary pad supports a return-price bound;
use the LEX Trampoline. -/
lemma return_trip (tx : XTyped f) {m u δ} (safe : Safe a b m u δ) :
    Bounce w f (output A f w.sym) m u
      ((xCap E A R I k - val E R I k a b claim) + 3*(δ*xCap E A R I k)) := by
  have tw := fuel_typed w
  apply Trampoline.bounce (p := xPad E A R I k)
    (yp := fun z => output A z.sym w.sym) (cap := xCap E A R I k)
  exact {
    xknown _ := output_live tx tw (.le Test.fst_le) (.le Test.snd_le)
    pknown z _ := output_live (xPad_typed z) tw (.le Test.fst_le) (.le Test.snd_le)
    copy z _ := (tx.add (xPad_typed z)).cheap.unit _
    forward z τ := by
      simpa using (agreed_at (output_add tx (xPad_typed z) tw) _ τ).trans
        (output_may_fee (tx.add (xPad_typed z)) tw ready.range safe.nn safe.fwd τ)
    up z := output_may_fee (xPad_typed z) tw ready.range safe.nn safe.up
    down z := output_may_fee (xPad_typed z) tw ready.range safe.nn safe.down
    active z hz := by
      have h := forwardH spirit ready small w (xPad_typed z) (z.good 0) .refl (by simpa)
      rw [H_self, (xPad_open ..).rate,sub_self,mul_zero,add_zero, start_enlarge,
        Finset.union_comm, Finset.singleton_union] at h
      rw [add_comm]
      exact (sub_add_cancel _ _).ge.trans (add_le_add le_rfl h)
  }

omit spirit ready small in
lemma safe_zero (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    Safe a b 0 0 (2*b) := by
  have t : ∀ q ∈ Set.Icc a b, b ≤ 2*b*(1-q) := by
    intro q h
    nlinarith only [ha,hab,h.2.trans hb]
  constructor
  · linarith only [ha,hab]
  all_goals
    intro q h
    linarith only [ha,h.1,h.2,t q h]

/-- Activation return: entropy injection with fresh fuel. -/
lemma liftH (tx : XTyped f)
    {τ : E.lex.Trace} {G : Exact E.Ω}
    (h : τ.Good G) (l : τ.Live G f) (n : w.root ∉ τ.roots) :
    τ.H G f ≤
      (τ.enlarge {w.root}).H (G + tap w.sym) (output A f w.sym) +
        ((xCap E A R I k - val E R I k a b claim) + 3*(2*b*xCap E A R I k)) :=
  H_bounce (return_trip spirit ready small w tx (safe_zero ready.a_pos.le ready.a_le ready.b_le))
    n h l (output_live tx (fuel_typed w) (l.enlarge_left _ _) (.le Test.snd_le))
