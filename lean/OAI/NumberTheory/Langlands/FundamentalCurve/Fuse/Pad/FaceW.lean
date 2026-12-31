module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.FaceEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-!
# Window face laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D

variable {a b : ℝ}

local notation:max "s" => P.spec p
local notation:max "v₀" => P.place p
local notation:max "W" => P.reduce p a b
local notation:max "row" => Place.rgt (P.place p) a b
local notation:max "col" => Place.lft (P.place p) a b
local notation:max "loc" => Place.isLocal_reduce (P.place p) a b _

variable [CostsAPI]

local notation:max "Fg" => F A B D
local notation:max "Fw" => WF A B D p a b
local notation:max "S" => A.S
local notation:max "T" => B.T


private lemma squareW (hab : a ≤ b) {c d} (hcd : c ≤ d)
    (hv : D.mass < v)
    (i : Mor (W (S X u).obj) ((P.reduce p c d) (S Y w).obj))
    (j : Mor (W (Q₀ X u v).obj) ((P.reduce p c d) (Q₀ Y w v).obj))
    (h : (W).map (ep X u v) ≫ₐ j =
      (v₀).rgtMap (T v) (S X u) (S Y w) i ≫ₐ (P.reduce p c d).map (ep Y w v)) :
    ImageSquare r₀ (Fw X u v) (WF A B D p c d Y w v) i j where
  src := ha.expandsW hb hab p X u hv
  tgt := ha.expandsW hb hcd p Y w hv
  adj := R.gap_gc i
  adj' := R.gap_gc j
  push U := by
    symm
    unfold WF
    rw [← Mor.seq_push, h, Mor.seq_push, Place.rgtMap_push]

lemma faceW (hab : a ≤ b) : WindowFaceLaws A B D p a b where
  exp X u _ hv := ha.expandsW hb hab p X u hv
  len_eval e X u U ht _ hv := (ha.expansion hb hab X u hv U).2 (ht hv) e
  sp_tight := ha.sp_tight hb hab
  sp ht _ hv := ha.sp hb hab ht hv
  restriction h u _ hv := by
    apply ha.squareW hb hab hab hv
    unfold PrimePlaces.reduce
    rw [← AF.map_seq,ha.q_res hb h u hv, AF.map_seq, Place.rgtMap_reduce]
  crossing h u _ hv :=
    ha.squareW hb hab hab hv _ _ (ha.q_cross hb h u hv)
  radix r X _ _ _ hu hv := by
    apply ha.squareW hb hab hab hv
    unfold PrimePlaces.reduce
    rw [← AF.map_seq,ha.q_radA hb r X hu hv, AF.map_seq, Place.rgtMap_reduce]
  slide hcd X u _ hv := by
    apply ha.squareW hb hab hcd hv
    unfold PrimePlaces.reduce
    rw [Place.slide_nat]
    unfold Place.slide
    rw [Place.rgtMap_window]
    simp
  external {r} ne X u U ht v w hv h := by
    apply eq_of_le_of_rk_ge
    · unfold WF PrimePlaces.reduce
      rw [← Mor.seq_push, ← AF.map_seq, ha.q_radB hb r X u hv h, AF.map_seq, Mor.seq_push]
      apply Mor.push_mono
      simpa only [AF.map_aid, Mor.aid_push] using
        (v₀).map_rgt_le a b (T v) (S X u) (T w) (S X u) (B.radT r v w) (aid _) U
    · rw [ht (hv.trans_le h), ← ht hv, rk_sb, rk_sb,
        R.deg_push_of_monic (ha.win_radB hb ne hab X u hv h).monic]

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
