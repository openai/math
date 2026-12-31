module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Turn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowOrthogonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Naturality for restrictions and crossings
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

local notation:max "ra" => radA A B D
local notation:max "rb" => radB A B D
local notation:max "mx" => mix A B D
local notation:max "mw" => mixWide A B D
local notation:max "S" X:arg u:arg => Bundle.obj (A.S X u)
local notation:max "T" v:arg => Bundle.obj (B.T v)
local notation:max "SZ" Z:arg v:arg => Bundle.obj (B.S Z v)

local notation:max "rp" => tr A B D E
local notation:max "ep'" => q B A E
local notation:max "Q'" => Q B A E
local notation:max "Sh'" => sheet B A
local notation:max "ra'" => radA B A E
local notation:max "rb'" => radB B A E
local notation:max "TA" u:arg => Bundle.obj (A.T u)
local notation:max "st" => strike A B D
local notation:max "st'" => strike B A E
local notation:max "rw₀" => raw A B D

local notation:max "rst" => res A B D
local notation:max "rst'" => res B A E
variable {j k : ℤ} {a b : ℝ} {W : Box L}
local notation:max "v₀" => P.place p
local notation:max "red" => Place.reduce (P.place p) a b
local notation:max "win" => AF.map (red)
local notation:max "cr" => cross A B D p
local notation:max "cr'" => cross B A E p


lemma tRes (hx : Y ≤ X) (u) (hv : D.mass < v) :
    Tile (ep X u v) (ep Y u v) (T v ◁ₐ A.res X Y u) (rst X Y u v) :=
  ha.q_res hb hx u hv

lemma tCross (hx : Cross p j X Y a b) (u) (hv : D.mass < v) :
    Tile (win (ep X u v)) (win (ep Y u v))
      ((v₀).rgtMap (B.T v) (A.S X u) (A.S Y u) (A.cross p X Y u a b))
      (cr X Y u v a b) :=
  ha.q_cross hb hx u hv


lemma strike_res (hx : Y ≤ X) (hu : 0 ≤ u) (hv : D.mass < v) :
    st X u v ≫ₐ rst X Y u v = st Y u v := by
  unfold strike castOn
  rw [Mor.seq_assoc,(ha.tRes hb hx u hv).eq,← Mor.seq_assoc,← wl_seq,
    ha.valid.ev_res hx hu]

lemma strike_cross (hx : Cross p j X Y a b) (hu : 0 ≤ u) (hv : D.mass < v) :
    win (st X u v) ≫ₐ cr X Y u v a b = win (st Y u v) := by
  unfold strike castOn
  have e := ha.valid.ev_cross (ha.use p) hx hu
  unfold PrimePlaces.reduce at e
  rw [AF.map_seq,Mor.seq_assoc,(ha.tCross hb hx u hv).eq,← Mor.seq_assoc,
    ← Place.rgtMap_reduce _ _ _ (B.T v) (A.T u) (A.S X u),← Place.rgtMap_seq,e,
    Place.rgtMap_reduce,AF.map_seq]

lemma resA (hx : Y ≤ X) (p) (hu : u ≤ w) (hv : D.mass < v) :
    Tile (rst X Y u v) (rst X Y w v) (ra p X u w v) (ra p Y u w v) := by
  refine Tile.lower ?_ (ha.tA hb p X hu hv) (ha.tRes hb hx u hv)
    (ha.tRes hb hx w hv) (ha.tA hb p Y hu hv) (ha.proj hb _ _ hv).epic
  rw [Tile,← wl_seq,← wl_seq,ha.valid.radS_res (ha.use p) hx hu]


lemma resB (hx : Y ≤ X) (p u) (hv : D.mass < v) (hw : v ≤ w) :
    Tile (rst X Y u v) (rst X Y u w) (rb p X u v w) (rb p Y u v w) := by
  refine Tile.lower ?_ (ha.tB hb p X u hv hw) (ha.tRes hb hx u hv)
    (ha.tRes hb hx u (hv.trans_le hw)) (ha.tB hb p Y u hv hw) (ha.proj hb _ _ hv).epic
  rw [Tile,wl_seq_wr,wr_seq_wl]

lemma crossA (hx : Cross p j X Y a b) (r) (hu : u ≤ w) (hv : D.mass < v) :
    Tile (cr X Y u v a b) (cr X Y w v a b) (win (ra r X u w v)) (win (ra r Y u w v)) := by
  refine Tile.lower ?_ ((ha.tA hb r X hu hv).map _) (ha.tCross hb hx u hv)
    (ha.tCross hb hx w hv) ((ha.tA hb r Y hu hv).map _) ((ha.proj hb _ _ hv).win _ _ _)
  have e := ha.valid.radS_cross (ha.use p) (ha.use r) hx hu
  unfold PrimePlaces.reduce at e
  rw [Tile, ← Place.rgtMap_reduce _ _ _ (B.T v) (A.S X u) (A.S X w),
    ← Place.rgtMap_reduce _ _ _ (B.T v) (A.S Y u) (A.S Y w),
    ← Place.rgtMap_seq, ← Place.rgtMap_seq,e]

lemma crossB (hx : Cross p j X Y a b) (r u) (hv : D.mass < v) (hw : v ≤ w) :
    Tile (cr X Y u v a b) (cr X Y u w a b) (win (rb r X u v w)) (win (rb r Y u v w)) := by

  refine Tile.lower ?_ ((ha.tB hb r X u hv hw).map _) (ha.tCross hb hx u hv)
    (ha.tCross hb hx u (hv.trans_le hw)) ((ha.tB hb r Y u hv hw).map _)
    ((ha.proj hb _ _ hv).win _ _ _)
  exact (Place.rgtMap_natural ..).symm

variable [RectangleTheory] [CostsAPI] [KernelAPI]
variable (hd : DualLe D E) (hm : Margin X D Z) (hu : E.mass < u) (hv : D.mass < v)
include hd hm hu hv

lemma trRes (hn : Margin Y D W) (hx : Y ≤ X) (hz : W ≤ Z) :
    Tile (rp X Z u v) (rp Y W u v) (rst' Z W v u) (rst X Y u v) := by
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty
  obtain ⟨w,hw,hz'⟩ := high v Z.mass
  refine (ha.trB hb hd hm hu hv p hw).raise (ha.trB hb hd hn hu hv p hw)
    (hb.resA ha hz p hw hu) (ha.resB hb hx p u hv hw) (ha.bmono hb p Y u hv hw) ?_
  have dw := hv.trans_le hw
  apply (hb.strike_epic ha hz' hu).cancel.mp
  rw [← Mor.seq_assoc,(ha.strike_tr hb hd hm hu dw).eq,Mor.seq_assoc,
    ha.strike_res hb hx (E.mass_pos.trans hu).le dw,
    ← Mor.seq_assoc (st' _ _ _), hb.strike_res ha hz (D.mass_pos.trans dw).le hu,
    (ha.strike_tr hb hd hn hu dw).eq]

lemma trCross (hn : Margin Y D W) (hx : Cross p j X Y a b) (hz : Cross p k Z W a b) :
    Tile (win (rp X Z u v)) (win (rp Y W u v)) (cr' Z W v u a b) (cr X Y u v a b) := by
  obtain ⟨r,_,ne⟩ := ha.valid.exists_other p
  obtain ⟨w,hw,hz'⟩ := high v Z.mass
  refine ((ha.trB hb hd hm hu hv r hw).map _).raise ((ha.trB hb hd hn hu hv r hw).map _)
    (hb.crossA ha hz r hw hu) (ha.crossB hb hx r u hv hw)
    (ha.win_radB hb ne.symm hx.le Y u hv hw).monic ?_

  have dw := hv.trans_le hw
  apply (((v₀).reduce_rightExact a b).map_epic (hb.strike_epic ha hz' hu)).cancel.mp
  rw [← Mor.seq_assoc,((ha.strike_tr hb hd hm hu dw).map _).eq,Mor.seq_assoc,
    ha.strike_cross hb hx (E.mass_pos.trans hu).le dw,
    ← Mor.seq_assoc (win (st' _ _ _)), hb.strike_cross ha hz (D.mass_pos.trans dw).le hu,
    ((ha.strike_tr hb hd hn hu dw).map _).eq]

omit hm hu hv in
lemma trLaws : TrLaws A B D E where
  q_tr hm _ _ := ha.q_tr hb hd hm
  trG_epi hm _ _ := ha.trG_epi hb hd hm
  tr_radA hm p _ _ _ hu hw hv := ha.trA hb hd hm hu hv p hw
  tr_radB hm p _ _ _ hu hv hw := ha.trB hb hd hm hu hv p hw
  tr_res hm hn hx hz _ _ hu hv := ha.trRes hb hd hm hu hv hn hx hz
  tr_cross hm hn _ _ _ _ _ hx hz _ _ hu hv := ha.trCross hb hd hm hu hv hn hx hz

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
