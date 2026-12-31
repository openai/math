module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sounding
public import OAI.NumberTheory.Langlands.Sunrise

/-!
# Zero yaw price narrows to bare price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)

open Season

namespace Season.Vase

variable {b : (Season.bare (x := x)).Vase s r U f D ι}

lemma sunrise_bare (p : b.Cargo) (h : b.office.Sunrise b.old.st p) (u) :
    b.ridgeLine p u = if u then ⊥ else ⊤ := by
  refine (h u).trans ?_
  cases u
  · exact (Season.dome .bare t U (x := x)).plan.sub_top _
  · refine Eq.trans ?_ ((Season.dome .bare t U (x := x)).plan.sub_bot _)
    refine congrArg _ (funext fun i => ?_)
    exact Mor.range_zero _ _

lemma dawnCut_true {a : j.Vase s r U f D ι} (p : a.Cargo) (i) :
    a.office.DawnCut p true i = (((x.shell t i).scalar (j.level i) (x.W i)).app _).range := by
  cases j with
  | bare =>
    exact congrArg Mor.range ((x.shell t i).scalar_kill _ _).symm
  | paid H => rfl

lemma sunrise_reach {a : j.Vase s r U f D ι} (p : a.Cargo) (h : a.office.Sunrise a.old.st p)
    (e : (Season.bare (x := x)).level ≤ j.level) (u) :
    a.ridgeLine p u = (Season.high t U e).reach (rd.quay p.box).wire
      (if u then ⊥ else ⊤) := by
  let l := Season.high t U e
  refine (h u).trans ?_
  cases u
  · exact Eq.trans ((j.dome t U).plan.sub_top _) (l.reach_top _).symm
  · refine Eq.trans ?_ (l.reach_bot _).symm
    unfold High.reduction
    rw [← ULPlan.sub_ker]
    refine congrArg _ (funext fun i => ?_)
    exact (dawnCut_true p i).trans ((x.shell t i).ker_reduce (e i) _).symm

end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
