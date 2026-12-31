module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Dual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Mix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Transition from one Q to the other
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

/-- Joint map from loom (tensor of sources). -/
abbrev strike (A B : Tape P L) (D X : Box L) (u v : ℝ) :=
  castOn A B X u v ≫ₐ q A B D X u v

abbrev raw (A B : Tape P L) (D X Z : Box L) (u v : ℝ) :=
  (tBraid ..).hom ≫ₐ (B.S Z v).obj ◁ₐ A.ev X u ≫ₐ mix A B D X Z u v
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


lemma strike_epic (hu : X.mass < u) (hv : D.mass < v) : (st X u v).Epic :=
  Mor.Epic.seq ((R.exact_left _).map_epic (ha.ev_epic hu)) (ha.proj hb X u hv).epic

variable [RectangleTheory] [CostsAPI]
variable (hd : DualLe D E)
variable (hm : Margin X D Z)
include hm

lemma rawA (p) (hu : 0 ≤ u) (hv : D.mass < v) (hw : u ≤ w) :
    Tile (rw₀ X Z u v) (rw₀ X Z w v)
      (A.radT p u w ▷ₐ SZ Z v) (ra p X u w v) :=
  (Tile.braid _ _).seq (((Tile.refl (aid _)).tensor (ha.ev_tile p X hu hw)).seq
    (ha.mixA hb hm p hw hv))

lemma rawB (p u) (hv : D.mass < v) (hw : v ≤ w) :
    Tile (rw₀ X Z u v) (rw₀ X Z u w)
      (TA u ◁ₐ B.radS p Z v w) (rb p X u v w) :=
  (Tile.braid _ _).seq (((Tile.unit _).tensor (Tile.refl _)).seq (ha.mixB hb hm p u hv hw))

lemma strike_raw (u) (hv : D.mass < v) :
    castOn B A Z v u ≫ₐ rw₀ X Z u v = (tBraid ..).hom ≫ₐ st X u v := by
  unfold castOn raw strike
  rw [← Mor.seq_assoc,tBraid_nat,Mor.seq_assoc,← Mor.seq_assoc (_ ▷ₐ _),
    wr_seq_wl,← wl_seq_wr,Mor.seq_assoc,ha.ev_mix hb hm u hv]


variable [KernelAPI] (hu : E.mass < u) (hv : D.mass < v)
include hd hu hv

lemma q_tr :
    ep' Z v u ≫ₐ rp X Z u v = rw₀ X Z u v := by
  have up := (E.mass_pos.trans hu).le
  refine (hb.proj ha Z v hu).desc (C := Q₀ X u v) (hb.kill_wall ha E up _ ?_)
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty
  filter_upwards [eventually_ge_atTop v] with w hw
  have dw := hv.trans_le hw
  refine ⟨p,Q₀ X u w,_,_, ha.rawB hb hm p u hv hw,
    ((ha.sheetLaws hb D).radB_iso p X u hv hw).monic,?_⟩
  rw [ha.strike_raw hb hm u dw, Bundle.map_seq _ (loom A B u w), Mor.ker_seq,
    ← Mor.push_le_iff]
  unfold loom
  rw [Bundle.map_tBraid_hom]
  exact (ha.swap_warp hb hd up (D.mass_pos.trans dw).le).trans (ha.kill_warp hb D X up dw)

lemma strike_tr :
    Tile (st' Z v u) (st X u v) (tBraid ..).hom (rp X Z u v) := by
  unfold Tile strike
  rw [Mor.seq_assoc,ha.q_tr hb hd hm hu hv]
  exact ha.strike_raw hb hm u hv

lemma trA (p) (hw : u ≤ w) :
    Tile (rp X Z u v) (rp X Z w v) (rb' p Z v u w) (ra p X u w v) := by
  apply (hb.tB ha p Z v hu hw).cancel (hb.proj ha Z v hu).epic
  rw [ha.q_tr hb hd hm hu hv, ha.q_tr hb hd hm (hu.trans_le hw) hv]

  exact ha.rawA hb hm p (E.mass_pos.trans hu).le hv hw

lemma trB (p) (hw : v ≤ w) :
    Tile (rp X Z u v) (rp X Z u w) (ra' p Z v w u) (rb p X u v w) := by
  apply (hb.tA ha p Z hw hu).cancel (hb.proj ha Z v hu).epic
  rw [ha.q_tr hb hd hm hu hv, ha.q_tr hb hd hm hu (hv.trans_le hw)]
  exact ha.rawB hb hm p u hv hw


lemma tr_epic (hx : X.mass < u) : (rp X Z u v).Epic := by
  apply Mor.Epic.of_seq (f := st' Z v u)
  rw [(ha.strike_tr hb hd hm hu hv).eq]
  exact (IsoA.hom_epic _).seq (ha.strike_epic hb hx hv)

lemma trG_epi : (trG A B D E X Z u v).Epic := by
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty
  obtain ⟨w,hw,hx⟩ := high u X.mass
  have a := (ha.sheetLaws hb D).radA_iso p X hw hv
  have b := (hb.sheetLaws ha E).radB_iso p Z v hu hw
  have k : (trG A B D E X Z u v ≫ₐ radAG A B D p X u w v).Epic := by
    rw [trG,radAG, ← Bundle.map_seq,(ha.trA hb hd hm hu hv p hw).eq,
      Bundle.map_seq _ (Q' Z v w)]
    exact b.epic.seq (Bundle.epic_map _ _ (ha.tr_epic hb hd hm (hu.trans_le hw) hv hx))
  rw [Mor.epic_iff_range]
  rw [← a.monic.pull_push (trG A B D E X Z u v).range, ← Mor.range_seq,k.range,Mor.pull_top]

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
