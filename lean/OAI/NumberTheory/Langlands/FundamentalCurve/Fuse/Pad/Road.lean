module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Sheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Tile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Radial commutation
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


lemma tA (p X) (hu : u ≤ w) (hv : D.mass < v) :
    Tile (ep X u v) (ep X w v) (T v ◁ₐ A.radS p X u w) (ra p X u w v) :=
  ha.q_radA hb p X hu hv

lemma tB (p X u) (hv : D.mass < v) (hw : v ≤ w) :
    Tile (ep X u v) (ep X u w) (B.radT p v w ▷ₐ S X u) (rb p X u v w) :=
  ha.q_radB hb p X u hv hw

lemma ab (p r X) {u' : ℝ} (hu : u ≤ u') (hv : D.mass < v) (hw : v ≤ w) :
    Tile (ra p X u u' v) (ra p X u u' w) (rb r X u v w) (rb r X u' v w) := by
  refine Tile.lower ?_ (ha.tB hb r X u hv hw) (ha.tA hb p X hu hv)
    (ha.tA hb p X hu (hv.trans_le hw)) (ha.tB hb r X u' hv hw)
    (ha.proj hb _ _ hv).epic
  rw [Tile,wl_seq_wr,wr_seq_wl]


lemma bb (p r X u) {w' z : ℝ} (hv : D.mass < v) (hw : v ≤ w)
    (hw' : v ≤ w') (hz : w-v=z-w') :
    Tile (rb p X u v w) (rb p X u w' z) (rb r X u v w') (rb r X u w z) := by
  refine Tile.lower ?_ (ha.tB hb r X u hv hw') (ha.tB hb p X u hv hw)
    (ha.tB hb p X u (hv.trans_le hw') (by linarith)) (ha.tB hb r X u (hv.trans_le hw) (by linarith))
    (ha.proj hb _ _ hv).epic
  rw [Tile, ← wr_seq, ← wr_seq, hb.valid.radT_comm (hb.use p) (hb.use r)
    (D.mass_pos.trans hv).le hw hw' hz]

lemma b_chain (p X u) {z : ℝ} (hv : D.mass < v) (hw : v ≤ w) (hz : w ≤ z) :
    rb p X u v w ≫ₐ rb p X u w z = rb p X u v z := by
  apply (ha.proj hb X u hv).epic.cancel.mp
  rw [((ha.tB hb p X u hv hw).trans (ha.tB hb p X u (hv.trans_le hw) hz)).eq,
    ← wr_seq, hb.valid.radT_trans (hb.use p) (D.mass_pos.trans hv).le hw hz,
    ha.q_radB hb p X u hv (hw.trans hz)]

variable [CostsAPI]

lemma bmono (p X u) (hv : D.mass < v) (hw : v ≤ w) : (rb p X u v w).Monic :=
  (Bundle.monic_map_iff ..).mp ((ha.sheetLaws hb D).radB_iso p X u hv hw).monic

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
