module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Encore

import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif

/-! One age step. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} {k : Keys t ι}
  {E U : B.R.Bundle}

namespace Trio
variable (r : Trio k E U)

variable (I : Box L)

abbrev up (_r : Trio k E U) (I : Box L) := ambL (t.S I 0) (E.tensor U)

def beat (_r : Trio k E U) (I : Box L) (y : (t.S I 0).Cut) (i) := y ⊓ k.cell I 0 i

def ahead (i) (x : ℝ → E.Cut) (j) := r.order i < r.order j ∧ ∀ a, x a ≤ r.pale j a

def boost (y) (i x) := ⨆ j, ⨆ (_ : r.ahead i x j), r.beat I y j

def Drops (V : (r.t'.S I 0).Cut) (y i x K) :=
  ∀ Y : E.Cut, (r.beat I y i).tensor (Y.tensor K) ≤
    V ⊔ (r.boost I y i x).tensor (Y.tensor ⊤)

structure Prelude (y : (t.S I 0).Cut) (d : ℝ) : Prop where
  holds : (k.shade I 0).Holds y
  price i : rk (r.beat I y i) = d * (t.c * k.weight i)
  loud a :
    rk (r.loud I a ⊓ r.up I y) = d * rate (play r.main) a
  lift a :
    rk (r.lift I a ⊓ r.up I y) = d * rate (play r.heavy) a


structure Verse (V : (r.t'.S I 0).Cut) (y : (t.S I 0).Cut)
    (K : ι → U.Cut) (pct : ℝ) : Prop where
  size i : Part U (K i) pct
  sub i : r.alt i ≤ K i
  weak i : r.Drops I V y i (r.pale i) (K i)
  strong i : r.Drops I V y i (r.dark i) (r.alt i)

lemma boost_dry (y i x a) :
    (r.boost I y i x).tensor ((x a).tensor ⊤) ≤ r.dry I a := by
  unfold boost
  rw [iSup_tensor]
  refine iSup_le fun j => ?_
  rw [iSup_tensor]
  refine iSup_le fun v => le_trans (Sb.tensor_mono inf_le_right ?_) (r.soft ..)
  rw [← ambL_eq E U]
  exact ((ambL _ _).monotone (v.2 a)).trans (r.pale_tip ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio
