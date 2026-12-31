module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CanvasG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.JetAperture
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalCorridor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-!
# Canvas at evaluations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

def scaleW {v : R.Place} (e : v.Eval) (a b : ℝ) (C S : R.Bundle) :
    Jet.Scale (Sb (v.reduce a b S.obj)) (Sb (v.reduce a b (C.tensor S).obj)) where
  s := e.subrank (v.isLocal_reduce ..)
  r := e.subrank (v.isLocal_reduce ..)
  R := v.rgt a b C S
  sup := v.rgt_sup a b C S
  inf := v.rgt_inf a b C S
  h := 0

variable {a b : ℝ}

local notation:max "s" => P.spec p
local notation:max "v₀" => P.place p
local notation:max "W" => P.reduce p a b
local notation:max "row" => Place.rgt (P.place p) a b
local notation:max "col" => Place.lft (P.place p) a b
local notation:max "loc" => Place.isLocal_reduce (P.place p) a b _


namespace Pad

def modelW (A B : Tape P L) (p : Nat.Primes) (a b : ℝ)
    (D X : Box L) (u v : ℝ) (z : TimeGroup Unit) :=
  (P.place p).lft a b (B.T v) (A.S X u)
    (P.sp p a b (B.T v) (B.evG (D.shift z.1.toAdd) v).ker)

private lemma scale_cost [EvalRank] [(P.spec p).Good]
    (e : (P.place p).Eval) (C S : R.Bundle) {I Y x y ε}
    (le : x ≤ y) (align : aperture.Aligned s a b C S I x y)
    (bound : gap ((scaleG C S).gr x y I)
      ((scaleG C S).gr x y ((tRight S.gen).sub Y)) ≤ ε * (rk y - rk x)) :
    let x' := (s).sp a b S x
    let y' := (s).sp a b S y
    let c := scaleW e a b C S
    c.r.gap (c.gr x' y' ((s).sp a b (C.tensor S) I))
        (c.gr x' y' (col C S ((s).sp a b C Y))) ≤ ε * (c.s y' - c.s x') := by
  have al := aperture.aligned_col s a b C S Y le
  unfold aperture.Aligned at align al
  dsimp only [scaleW, Jet.Scale.gr]
  rw [← Specialization.sp_lft, Sb.tensor_top,
    ← Specialization.sp_rgt, ← Specialization.sp_rgt, Sb.top_tensor, Sb.top_tensor,
    align, al, Place.Eval.subrank_gap, Place.Eval.subrank_apply, Place.Eval.subrank_apply,
    e.len_sp, e.len_sp, ← mul_sub, mul_left_comm]
  exact (e.gap_reduce_le ..).trans
    (mul_le_mul_of_nonneg_left bound (le_max_right ..))

lemma canvasW [Ambient R] [EvalRank] (ha : Pad A) (hb : Pad B)
    (e : (P.place p).Eval) (D X u) (hv : 0 ≤ v) :
    ∃ F, Canvas (scaleW e a b (B.T v) (A.S X u))
      ((s).sp a b (sheet A B X u v) (wall A B D X u v))
      (modelW A B p a b D X u v) F X.profile := by
  have := ha.good p
  let g := ha.flag X u
  let f : Flag Unit (Sb (W (A.S X u).obj)) :=
    { F := fun x => (s).sp a b _ (g.F x)
      D := g.D
      splits := g.splits
      anti := fun _ _ h k l => (s).sp_mono a b _ (g.anti h k l) }
  have c := ha.canvasG hb D X u hv
  refine ⟨f, ?_, c.start, c.stop,
    (congrArg _ c.top).trans ((s).sp_top ..),
    (congrArg _ c.bot).trans ((s).sp_bot ..),
    e.subrank_bot loc⟩
  intro z ε pe
  change ∀ᶠ i in Profile.edge g.D z, _
  filter_upwards [c.thin z ε pe, Profile.edge_valid g.D z] with i h hi
  exact scale_cost e (B.T v) (A.S X u) (g.anti hi.1 hi.2.1 hi.2.2)
    ((ha.slot.grade (hb.code hv D).1 X u hi.2.2 hi.2.1).sp s a b).symm h

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
