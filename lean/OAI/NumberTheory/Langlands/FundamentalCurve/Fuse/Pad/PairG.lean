module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Product
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Turn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.FaceG
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Generic pairing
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

local notation:max "mg" => mixG A B D X Z
local notation:max "ag" => radAG A B D
local notation:max "bg" => radBG A B D

variable [RectangleTheory] [CostsAPI] 
variable (hd : DualLe D E) (hm : Margin X D Z) (hu : E.mass < u) (hv : D.mass < v)
include hm hv

omit ha hb hm hv [RectangleTheory] [CostsAPI] [Ambient R] in
private lemma pair_map {C C' S₁ S₂ H : R.Bundle} {f : Mor C.obj C'.obj}
    {g : Mor S₁.obj S₂.obj} {j : Mor (C'.tensor S₂).obj H.obj}
    (U V) :
    ((C.tensor S₁).map H (f ⊗ₐ g ≫ₐ j)).push (V.tensor U) =
      ((C'.tensor S₂).map H j).push (((C.map C' f).push V).tensor ((S₁.map S₂ g).push U)) := by
  rw [Bundle.map_seq _ (C'.tensor S₂),Bundle.map_tensor,Mor.seq_push,Sb.push_tensor]

lemma mix_eval_g (u U V) :
    (mg u v).push (((B.evG Z v).push V).tensor U) =
      (qG A B D X u v).push (V.tensor U) := by
  unfold qG sheet
  rw [← ha.ev_mix hb hm u hv,pair_map,Bundle.map_aid,Mor.aid_push]

lemma mix_bg (p u U V) (hw : v ≤ w) :
    (bg p X u v w).push ((mg u v).push (V.tensor U)) =
      (mg u w).push (((B.radSG p Z v w).push V).tensor U) := by
  unfold radBG mixG
  rw [← Mor.seq_push,← Bundle.map_seq,(ha.mixB hb hm p u hv hw).eq,pair_map,
    Bundle.map_aid,Mor.aid_push]


lemma right_g {U} (ht : Tight A B D X u U) :
    (mg u v).push (.tensor ⊤ U) = F A B D X u v U := by
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty
  obtain ⟨w,hw,hz⟩ := high v Z.mass
  apply ((ha.sheetLaws hb D).radB_iso p X u hv hw).monic.push_injective
  rw [ha.mix_bg hb hm hv p u U ⊤ hw, (ha.face hb D).external p ht hv hw,Mor.push_top,
    (hb.valid.radSG_iso (hb.use p) Z hw).epic.range]
  have e := ha.mix_eval_g hb hm (hv.trans_le hw) u U ⊤
  rw [Mor.push_top,(hb.evG_epic hz).range,Sb.top_tensor (X := (B.T w).gen)] at e
  exact e

variable [KernelAPI]
include hd hu

lemma other_wide_g (hx : X.mass < u) (V) :
    other A B D E X Z u v V = (mg u v).push (V.tensor ⊤) := by
  unfold other trG F qG sheet
  rw [← Mor.seq_push,← Bundle.map_seq,ha.q_tr hb hd hm hu hv]
  unfold raw
  rw [Bundle.map_seq _ ((B.S Z v).tensor (A.T u)),Mor.seq_push,Bundle.map_tBraid_hom,
    ← Sb.top_tensor,Sb.braid_push_tensor,pair_map,Bundle.map_aid,Mor.aid_push,
    Mor.push_top,(ha.evG_epic hx).range]


lemma left_g {V} (ht : Tight B A E Z v V) :
    (mg u v).push (V.tensor ⊤) = other A B D E X Z u v V := by
  obtain ⟨p,_⟩ := ha.valid.uses_nonempty
  obtain ⟨w,hw,hx⟩ := high u X.mass
  apply ((ha.sheetLaws hb D).radA_iso p X hw hv).monic.push_injective
  trans (mg w v).push (V.tensor ⊤)
  · unfold radAG mixG
    rw [← Mor.seq_push,← Bundle.map_seq,(ha.mixA hb hm p hw hv).eq,pair_map,
      Bundle.map_aid,Mor.aid_push,Mor.push_top,(ha.valid.radSG_iso (ha.use p) X hw).epic.range]
  · rw [← ha.other_wide_g hb hd hm (hu.trans_le hw) hv hx]
    unfold other trG radAG
    rw [← Mor.seq_push,← Bundle.map_seq,(ha.trA hb hd hm hu hv p hw).eq,
      Bundle.map_seq _ (Q' Z v w),Mor.seq_push,← (hb.face ha E).external p ht hu hw]


lemma pairing : PairingLaws A B D E X Z u v where
  right {U} ht := by rw [← Sb.top_tensor]; exact ha.right_g hb hm hv ht
  left {V} ht := by rw [← Sb.tensor_top]; exact ha.left_g hb hd hm hu hv ht
  bound {U V} hU hV r hr := by
    dsimp only
    obtain ⟨p,_⟩ := ha.valid.uses_nonempty
    obtain ⟨w,hw,hz⟩ := high v Z.mass
    have dw := hv.trans_le hw
    let K := (B.evG Z w).pull ((B.radSG p Z v w).push V)
    have ev := (hb.evG_epic hz).push_pull ((B.radSG p Z v w).push V)
    have g : (bg p X u v w).push (other A B D E X Z u v V) = rear A B D X u w K := by
      rw [← ha.left_g hb hd hm hu hv hV, ha.mix_bg hb hm hv p u _ V hw, ← ev,
        ha.mix_eval_g hb hm dw,Sb.tensor_top]
      rfl
    have mo := ((ha.sheetLaws hb D).radB_iso p X u hv hw).monic
    have iso {H T₀ : R.G} {f : Mor H T₀} (hf : f.Monic) (x) : rk (f.push x) = rk x := by
      rw [rk_push,hf.ker,gap,inf_bot_eq,Sb.rk_bot,sub_zero]
    rw [← iso mo (other ..), ← iso mo (_ ⊓ _), mo.push_inf,
      (ha.face hb D).external p hU hv hw,g]
    rw [← show rk (⊤ : (A.S X u).Cut) = (A.S X u).rank from Sb.rk_top _]
    refine ((CostsAPI.costs ha.toReady hb.toReady X u dw).generic (V := K) ?_).bound
      (ha.expands hb X u dw).bot (Sb.rk_bot _) (hU dw)
    intro z hl hh

    have le := hm.shift_le hl hh
    dsimp only [K]
    rw [← hb.valid.ev_resG le (Z.mass_pos.trans hz).le,Mor.seq_push,ev,← Mor.seq_push,
      hb.valid.radS_resG (hb.use p) le hw,Mor.seq_push,iso (hb.valid.radSG_iso (hb.use p) _ hw).monic]
    exact hr z hl hh

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
