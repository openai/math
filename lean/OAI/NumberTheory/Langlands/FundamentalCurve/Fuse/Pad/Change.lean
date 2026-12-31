module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Turn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.ThreadMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Changes of tape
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


variable {A' B' : Tape P L} (ha' : Pad A') (hb' : Pad B')
variable (α : Map A A') (β : Map B B')

local notation:max "ch" => chMap α β D
local notation:max "ch'" => chMap β α E
local notation:max "s" X:arg u:arg v:arg => β.tape v ⊗ₐ α.slot X u
local notation:max "t" u:arg v:arg => β.tape v ⊗ₐ α.tape u
local notation:max "ep₁" => q A' B' D

omit ha hb [Ambient R] in
lemma cast_tile (X v) (hu : 0 ≤ u) :
    Tile (castOn A B X u v) (castOn A' B' X u v) (t u v) (s X u v) :=
  (Tile.unit _).tensor (α.ev X hu).symm

omit ha hb [Ambient R] in
lemma shift_tile (p X v) (hw : u ≤ w) :
    Tile (s X u v) (s X w v) (T v ◁ₐ A.radS p X u w)
      ((B'.T v).obj ◁ₐ A'.radS p X u w) :=
  (Tile.refl _).tensor (α.radS p X hw)

include ha' hb'
variable [CostsAPI]

lemma q_ch (X u) (hv : D.mass < v) :
    Tile (ep X u v) (ep₁ X u v) (s X u v) (ch X u v) := by
  have vh := (D.mass_pos.trans hv).le
  refine (ha.proj hb X u hv).desc (C := Q A' B' D X u v) (ha.kill_wall hb D vh _ ?_)
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty

  filter_upwards [eventually_ge_atTop u,eventually_ge_atTop 0] with w hw hw'
  refine ⟨p,Q A' B' D X w v,_,_, (shift_tile α β p X v hw).seq (ha'.tA hb' p X hw hv),
    ((ha'.sheetLaws hb' D).radA_iso p X hw hv).monic,?_⟩
  rw [← Mor.seq_assoc,(cast_tile α β X v hw').eq,Mor.seq_assoc,
    Bundle.map_seq _ (loom A' B' w v),Mor.ker_seq, ← Mor.push_le_iff]
  exact (ha.warp_map hb ha' hb' α β hw' vh D).trans (ha'.kill_warp hb' D X hw' hv)

lemma strike_ch (X) (hu : 0 ≤ u) (hv : D.mass < v) :
    Tile (st X u v) (strike A' B' D X u v) (t u v) (ch X u v) :=
  (cast_tile α β X v hu).seq (ha.q_ch hb ha' hb' α β X u hv)

lemma chA (p X) (hw : u ≤ w) (hv : D.mass < v) :
    Tile (ch X u v) (ch X w v) (ra p X u w v) (radA A' B' D p X u w v) :=
  (shift_tile α β p X v hw).lower (ha.tA hb p X hw hv)
    (ha.q_ch hb ha' hb' α β X u hv) (ha.q_ch hb ha' hb' α β X w hv)
    (ha'.tA hb' p X hw hv) (ha.proj hb X u hv).epic

lemma chB (p X u) (hv : D.mass < v) (hw : v ≤ w) :
    Tile (ch X u v) (ch X u w) (rb p X u v w) (radB A' B' D p X u v w) := by

  refine Tile.lower ?_ (ha.tB hb p X u hv hw)
    (ha.q_ch hb ha' hb' α β X u hv) (ha.q_ch hb ha' hb' α β X u (hv.trans_le hw))
    (ha'.tB hb' p X u hv hw) (ha.proj hb X u hv).epic
  exact Tile.tensor (β.radT p (D.mass_pos.trans hv).le hw) (Tile.refl _)

variable [RectangleTheory] [KernelAPI]

lemma ch_tr (hd : DualLe D E) (hm : Margin X D Z) (hu : E.mass < u) (hv : D.mass < v) :
    Tile (rp X Z u v) (tr A' B' D E X Z u v) (ch' Z v u) (ch X u v) := by
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty
  obtain ⟨w,hw,hz⟩ := high v Z.mass
  have dw := hv.trans_le hw
  exact (ha.trB hb hd hm hu hv p hw).raise (ha'.trB hb' hd hm hu hv p hw)
    (hb.chA ha hb' ha' β α p Z hw hu)
    (ha.chB hb ha' hb' α β p X u hv hw)
    (ha'.bmono hb' p X u hv hw)
    ((Tile.braid _ _).lower
      (hb.strike_ch ha hb' ha' β α Z (D.mass_pos.trans dw).le hu)
      (ha.strike_tr hb hd hm hu dw)
      (ha'.strike_tr hb' hd hm hu dw)
      (ha.strike_ch hb ha' hb' α β X (E.mass_pos.trans hu).le dw)
      (hb.strike_epic ha hz hu))

lemma change : ChangeLaws α β where
  ch_q X u _ := ha.q_ch hb ha' hb' α β X u
  ch_radA p X _ _ _ hw hv := (ha.chA hb ha' hb' α β p X hw hv).eq.symm

  ch_radB p X u _ _ hv hw := (ha.chB hb ha' hb' α β p X u hv hw).eq.symm
  ch_tr hd hm _ _ := ha.ch_tr hb ha' hb' α β hd hm

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
