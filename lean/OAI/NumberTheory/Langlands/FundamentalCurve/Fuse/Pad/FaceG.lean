module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Sheet
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Face laws, generic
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

open CategoryTheory.Langlands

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


lemma expands (X u) (hv : D.mass < v) :
    Expands r₀ (Fg X u v) := by
  have bot : Fg X u v ⊥ = ⊥ := by rw [F, AF.sub_bot, Mor.push_bot]
  have top : Fg X u v ⊤ = ⊤ := by
    rw [F, AF.sub_top, Mor.push_top]
    exact (ha.proj hb X u hv).gen.range
  refine ⟨bot,top,?_,?_,?_,?_⟩
  · intro U V
    unfold F
    rw [(tLeft_exact _).sub_sup, Mor.push_sup]
  · rw [ExactAt, bot, Sb.rk_bot, Sb.rk_bot, mul_zero]
  · rw [ExactAt, top, Sb.rk_top, Sb.rk_top]
    exact ha.rank hb X u hv
  · have h := (CostsAPI.costs ha.toReady hb.toReady X u hv).generic
      (r := 0) (V := ⊥) (fun _ _ _ => by rw [Mor.push_bot,Sb.rk_bot])
    exact h.expand

lemma square (hv : D.mass < v)
    (i : Mor (S X u).obj (S Y w).obj)
    (j : Mor (Q₀ X u v).obj (Q₀ Y w v).obj)
    (h : ep X u v ≫ₐ j = (T v).obj ◁ₐ i ≫ₐ ep Y w v) :
    ImageSquare r₀ (Fg X u v) (Fg Y w v) ((S X u).map (S Y w) i)
      ((Q₀ X u v).map (Q₀ Y w v) j) where
  src := ha.expands hb X u hv
  tgt := ha.expands hb Y w hv
  adj := Mor.gap_gc _
  adj' := Mor.gap_gc _
  push U := by
    symm
    unfold F qG sheet
    rw [← Mor.seq_push, ← Bundle.map_seq, h,
      Bundle.map_seq _ ((T v).tensor (S Y w)), Bundle.map_tensor, Bundle.map_aid,
      Mor.seq_push, ← Sb.top_tensor, ← Sb.top_tensor, Sb.push_tensor, Mor.aid_push]

lemma face (D) : FaceLaws A B D where
  exp X u _ := ha.expands hb X u
  restriction h u _ hv := ha.square hb hv _ _ (ha.q_res hb h u hv)
  radix p X _ _ _ hu hv := ha.square hb hv _ _ (ha.q_radA hb p X hu hv)
  external p X u U ht v w hv h := by
    apply eq_of_le_of_rk_ge
    · unfold F qG sheet radBG
      rw [← Mor.seq_push, ← Bundle.map_seq, ha.q_radB hb p X u hv h,
        Bundle.map_seq _ ((T w).tensor (S X u)), Bundle.map_tensor, Bundle.map_aid,
        Mor.seq_push, ← Sb.top_tensor, ← Sb.top_tensor, Sb.push_tensor, Mor.aid_push]
      exact Mor.push_mono _ (Sb.tensor_mono le_top le_rfl)
    · have mo := ((ha.sheetLaws hb D).radB_iso p X u hv h).monic
      rw [rk_push, mo.ker, gap, inf_bot_eq, Sb.rk_bot, sub_zero, ht hv, ht (hv.trans_le h)]

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
