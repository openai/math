module

public import OAI.NumberTheory.BSD.C06.Ice.Pay
public import OAI.NumberTheory.BSD.C06.Ice.Force
public import OAI.NumberTheory.BSD.C06.Pair.SourceLaw
import OAI.NumberTheory.BSD.C06.Pair.Normalized

/-!
Reduce the Ice inequality to paying each pattern's vertical score
using length at the target mixed width.
-/

set_option maxSynthPendingDepth 2

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
namespace OAI.NumberTheory.BSD.C06.Ice
open Pair C07 AG

public section

variable [RFClosed] {S : ArithSys} {E : Geo}
variable {ι : Type} [Fintype ι]

namespace Test
variable (T : Test ι) (D : Source S E .M ι) (x : T.Trial)

abbrev cut := D.cut T.S x T.f.pair
abbrev poly := D.poly T.S x T.f.pair

@[expose] def Pays : Prop :=
  ∀ a : Pattern N Dyad, a.Good turnDyad →
    T.score D x a * T.zUnit x ≤
      len (toDual ((T.cut D x).eval (T.V + T.W x)))

end Test

variable [CoupledCutsAPI] [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI] [EP.EulerAPI]

variable {D : Source S E .M ι} (hD : D.Valid)
include hD

private lemma scaled (T : Test ι) (x : T.Trial) (hx : T.Pays D x)
    (a) (ha : a.Good turnDyad) :
    T.score D x a * T.scale ≤ T.yUnit x * T.poly D x (T.path N) := by
  have hd := hD.display T.S x T.ready_small
  have m := T.margin x
  rw [← D.wt T.S x, ← T.smul_small_aa, ← T.smul_small_bb] at m
  have g := (T.V_good.mono T.S.y_sub).add ((T.W_good x).mono T.S.z_sub)
  apply T.score_scale
  rw [Test.poly, Source.poly, unit_mul_normalize, T.pull_path,
    LexMod.Cut.dualEuler_eval (hd.ambient.gen.of_pd g m) (hd.good.of_pd g m)]
  exact hx a ha

variable [VerticalPacketAPI] [LexRedAPI] [LexLength] [SlotAPI]
variable [AC.BarePlace.EvalGap] [BoardAPI]

private lemma test_case (p : Nat.Primes) (good : auxCurve.Good p) (inert : p.val % 4 = 3)
    (T : Test ι) (lo hi : T.Trial) (cross : Cross p lo hi)
    (hl : T.Pays D lo) (hh : T.Pays D hi) :
    T.free / 10^12 ≤ T.diff (T.poly D lo + T.poly D hi) T.target := by
  classical
  obtain ⟨a, b, ha, hb, pay⟩ := T.pay hD p good inert cross
  have dl := hD.diagLaw T.S lo T.f.pair
  refine T.derivative dl (hD.diagLaw T.S hi T.f.pair) ?_
  exact T.large cross (T.pos_path dl) zero_lt_one
    (scaled hD T lo hl a ha) (scaled hD T hi hh b hb)
    (le_of_eq (mul_one _).symm) (le_of_eq (mul_one _).symm)
    (by rw [one_mul]; exact pay)

lemma finish (pays : ∀ (T : Test ι) (x : T.Trial), T.Pays D x)
    (A : Span .M ι)
    (p : Nat.Primes) (good : auxCurve.Good p) (inert : p.val % 4 = 3)
    {δ s} (lo hi : Single δ s) (cross : Cross p lo hi) (f : Focus ι) :
    IceBound A δ f (D.poly A lo f.pair + D.poly A hi f.pair) := by
  intro a b ha hb
  let T : Test ι := ⟨A, f, δ, s, lo.small, Rat.cast_pos.mp lo.s_pos, a, b, ha, hb⟩
  exact test_case hD p good inert T lo hi cross (pays T lo) (pays T hi)

end
end OAI.NumberTheory.BSD.C06.Ice
