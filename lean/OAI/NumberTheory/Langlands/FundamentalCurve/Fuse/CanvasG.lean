module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Canvas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadBasic

/-!
# Generic canvas for fusion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

variable [Ambient R]

def scaleG (C S : R.Bundle) : Jet.Scale S.Cut (C.tensor S).Cut where
  s := Ranked.subrank _
  r := Ranked.subrank _
  R := (tLeft C.gen).sub
  sup := (tLeft_exact _).sub_sup
  inf := (tLeft_exact _).sub_inf
  h := 0

namespace Pad

def flag (ha : Pad A) (X u) : Flag Unit (A.S X u).Cut where
  F := (tag A).slotK X u
  D f := f ≤ X.profile
  splits := by
    simpa using Profile.splits_all.restrict (fun f : Profile Unit => f ≤ X.profile)
      (fun _ _ _ _ k _ => k.trans)
  anti _ _ _ h le := (ha.slot.grade (ha.code le_rfl X).1 X u le h).antitone

def modelG (A B : Tape P L) (D X : Box L) (u v : ℝ) (z : TimeGroup Unit) :
    (sheet A B X u v).Cut :=
  (tRight (A.S X u).gen).sub (B.evG (D.shift z.1.toAdd) v).ker

lemma canvasG (ha : Pad A) (hb : Pad B) (D X u) (hv : 0 ≤ v) :
    Canvas (scaleG (B.T v) (A.S X u))
      (wall A B D X u v) (modelG A B D X u v) (ha.flag X u) X.profile where
  start := Profile.nonneg _
  stop := le_rfl
  top := ha.slot.top X u
  bot := ha.slot.bottom X u
  zero := Sb.rk_bot _
  thin z ε pe := by
    obtain ⟨U,mem,c,pos,k⟩ := ha.slot.thin (hb.code hv D).1 ε pe
    let F := ha.flag X u
    filter_upwards [Profile.edge_valid F.D z, Profile.edge_thin F.D z mem pos] with i hi th
    refine le_trans (gap_le_rdist _ _) ?_
    have b := k X u z hi.2.2 hi.2.1 th
    rw [hb.act hv, ← (ha.slot.grade (hb.code hv D).1 X u hi.2.2 hi.2.1).size, mul_comm] at b
    exact b

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
