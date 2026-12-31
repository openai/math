module

public import OAI.NumberTheory.Langlands.AR.Ladder
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankLimit
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Ultralimit traces on arithmetic rows

With rank & degree multipliers k, fixed window units and place weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open Filter

variable {I J : Type} {n : I → ℝ}

/-- In a tower of nonpositive degrees, a row suitable for the neutral ultralimit. -/
structure Admissible (U : UFrame J) (k : J → ℝ) (R : J → AR n) (X : ∀ i, (R i).C) :
    Prop where
  bound : ∃ M, ∀ᶠ i in U.f, k i * len (R i).G ((R i).gen (X i)) ≤ M
  top : Tendsto (fun i => (k i : EReal) * (R i).d (X i) ⊤) U.f (nhds 0)

/-- Ultralimit on one row. -/
structure TraceRow (U : UFrame J) (k : J → ℝ)
    (R : J → AR n) (X : ∀ i, (R i).C) (S : AR n) (Y : S.C) where
  gen : RankLimit U (fun i => Sb ((R i).gen (X i))) k (Sb (S.gen Y))
  win v a b : RankLimit U (fun i => Sb ((R i).win v (X i) a b)) k (Sb (S.win v Y a b))
  surj_gen : Function.Surjective gen
  surj_win v a b : Function.Surjective (win v a b)
  sp v x a b :
    win v a b (fun i => (R i).sp v (x i) a b) = S.sp v (gen x) a b
  win_push v {a b c d} (h : a ≤ c) (h' : b ≤ d) x :
    win v c d (fun i => (((R i).win v (X i)).ch a b c d).push (x i)) =
      ((S.win v Y).ch a b c d).push (win v a b x)
  win_pull v {a b c d} (h : a ≤ c) (h' : b ≤ d) x :
    win v a b (fun i => (((R i).win v (X i)).ch a b c d).pull (x i)) =
      ((S.win v Y).ch a b c d).pull (win v c d x)
  bound x {z} :
    Tendsto (fun i => (k i : EReal) * (R i).d (X i) (x i)) U.f (nhds z) →
      z ≤ S.d Y (gen x)
  attains y :
    ∃ x, gen x = y ∧
      Tendsto (fun i => (k i : EReal) * (R i).d (X i) (x i)) U.f (nhds (S.d Y y))

namespace TraceRow

variable {U : UFrame J} {k : J → ℝ} {R : J → AR n} {X X' : ∀ i, (R i).C}
  {S : AR n} {Y Y' : S.C}

/-- Compatibility with clocks. -/
def Clocks (t : TraceRow U k R X S Y)
    (c : ∀ i, (R i).Stationary) (d : S.Stationary) : Prop :=
  ∀ v s a b x,
    t.win v (a+s) (b+s) (fun i => ((c i).clock v (X i)).move s (x i)) =
      (d.clock v Y).move s (t.win v a b x)

/-- Compatibility of traces on rows with an arrow. -/
structure Arrow (t : TraceRow U k R X S Y) (s : TraceRow U k R X' S Y')
    (f : ∀ i, Mor (X i) (X' i)) (g : Mor Y Y') : Prop where
  gen_push x :
    s.gen (fun i => ((R i).gen.map (f i)).push (x i)) = (S.gen.map g).push (t.gen x)
  gen_pull x :
    t.gen (fun i => ((R i).gen.map (f i)).pull (x i)) = (S.gen.map g).pull (s.gen x)
  win_push v a b x :
    s.win v a b (fun i => ((((R i).win v).map (f i)).seg a b).push (x i)) =
      (((S.win v).map g).seg a b).push (t.win v a b x)
  win_pull v a b x :
    t.win v a b (fun i => ((((R i).win v).map (f i)).seg a b).pull (x i)) =
      (((S.win v).map g).seg a b).pull (s.win v a b x)

end TraceRow

end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.AR

variable {I J Ω : Type} {n : I → ℝ}

/-- Ladder valid except rows need not be neutral; all degrees still nonpositive. -/
structure Ladder.Nonpos (Z : Ladder n Ω) (L : Panel.Law Ω) : Prop where
  nonpos i X U : (Z.R i).d X U ≤ 0
  tower : Tower Z.R Z.clock Z.step L

theorem Ladder.Good.nonpos {Z : Ladder n Ω} {L : Panel.Law Ω} (h : Z.Good L) :
    Z.Nonpos L :=
  ⟨fun i => (h.flat i).d_nonpos, h.tower⟩

/-- Traces at a row on the bottom rung, and its passive extension. -/
structure TraceLadder (U : UFrame J) (k : J → ℝ)
    (Z : J → Ladder n Ω) (X : ∀ i, ((Z i).R 0).C) (W : Ladder n Ω) (Y : (W.R 0).C) where
  base : TraceRow U k (fun i => (Z i).R 0) X (W.R 0) Y
  pass : TraceRow U k (fun i => (Z i).R 1) (fun i => ((Z i).step 0).row (X i))
    (W.R 1) ((W.step 0).row Y)
  base_clock : base.Clocks (fun i => (Z i).clock 0) (W.clock 0)
  pass_clock : pass.Clocks (fun i => (Z i).clock 1) (W.clock 1)
  genSub x :
    pass.gen (fun i => ((Z i).step 0).genSub (x i)) = (W.step 0).genSub (base.gen x)
  winSub v a b x :
    pass.win v a b (fun i => ((Z i).step 0).winSub v (x i)) =
      (W.step 0).winSub v (base.win v a b x)
  op w : pass.Arrow pass (fun i => (((Z i).step 0).rowOp.eval w).app (X i))
    (((W.step 0).rowOp.eval w).app Y)

end OAI.NumberTheory.Langlands.AR
