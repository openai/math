module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Turn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Composite of two transitions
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

variable [RectangleTheory] [CostsAPI] [KernelAPI]
variable {F : Box L} (hd : DualLe D E) (he : DualLe E F)
variable (hx : Margin X D Y) (hy : Margin Y E Z) (hle : X ≤ Z)
variable (hu : E.mass < u) (hv : D.mass < v) (hf : F.mass < v)
include hd he hx hy hle hu hv hf

local notation:max "ep₂" => q A B F
local notation:max "rp'" => tr B A E F


lemma compose_broad (hz : Z.mass < u) :
    ep₂ Z u v ≫ₐ rp' Y Z v u ≫ₐ rp X Y u v =
      T v ◁ₐ A.res Z X u ≫ₐ ep X u v := by
  have e : (castOn A B Z u v).Epic := (R.exact_left _).map_epic (ha.ev_epic hz)
  apply e.cancel.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc]
  change (strike A B F Z u v ≫ₐ _) ≫ₐ _ = _
  rw [(hb.strike_tr ha he hy hf hu).eq, Mor.seq_assoc,(ha.strike_tr hb hd hx hu hv).eq,
    ← Mor.seq_assoc,tSymmetry]
  refine (Mor.aid_seq (st X u v)).trans ?_
  unfold strike castOn
  rw [← Mor.seq_assoc,← wl_seq,ha.valid.ev_res hle (E.mass_pos.trans hu).le]


lemma compose :
    ep₂ Z u v ≫ₐ rp' Y Z v u ≫ₐ rp X Y u v =
      T v ◁ₐ A.res Z X u ≫ₐ ep X u v := by
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty
  obtain ⟨w,hw,hz⟩ := high u Z.mass
  apply ((Bundle.monic_map_iff ..).mp
    ((ha.sheetLaws hb D).radA_iso p X hw hv).monic).cancel.mp
  have rst : Tile (A.res Z X u) (A.res Z X w) (A.radS p Z u w) (A.radS p X u w) :=
    (ha.valid.radS_res (ha.use p) hle hw).symm
  rw [((ha.tA hb p Z hw hf).seq ((hb.trB ha he hy hf hu p hw).seq
      (ha.trA hb hd hx hu hv p hw))).eq,
    ha.compose_broad hb hd he hx hy hle (hu.trans_le hw) hv hf hz,
    (((Tile.refl (aid _)).tensor rst).seq (ha.tA hb p X hw hv)).eq]

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
