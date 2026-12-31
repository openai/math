module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationMount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PlateAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Rich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Read

/-! # Using mounts for the fixed and pairing APIs -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands Geometry.Langlands
open Arith

class LiteralAPI : Prop where
  trim (B : Base) [B.Valid] :
    ∃ D : Base, ∃ r : Base.Relay dockU (fun _ => B) D, LiteralPower r ∧
      D.R.Trimmed ∧ D.R.Full ∧ r.p.T.IsDense

variable [RecognitionAPI.{0}] [MountAPI]

theorem fixed_of_mount [HaveSun] [Fire] [LiteralAPI] : FixedTheorem := by
  refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
  intro B _
  obtain ⟨D,r,h,t,f,_⟩ := LiteralAPI.trim B
  refine ⟨D,f,r,h,t,?_⟩
  intro o T C N _ _ P G _ k m W hm hw ratio hr
  exact (MountAPI.mount P G k hm hw hr).scalar D r

open Cardinal

theorem pair_of_mount [BoxBranchAPI] [ScoutTheory] [PNT.Chebotarev]
    [HaveGroupingKit] [Base.HaveHome] : PairAPI where
  offer { _ _ _ _ B _ _ _} G _ _ _ P := by
    have := G.blue
    have := readTheory
    refine ⟨P.medium (ScoutTheory.flashes ..) (rich _),
      P.primed (ScoutTheory.flashes ..) (rich _),?_,?_⟩
    · intro k m W hm hw ratio hr
      obtain ⟨r,_⟩ := B.exists_dense_home dockU
        ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum)
      obtain ⟨A,h⟩ := (MountAPI.mount P G k hm hw hr).scalar B r
      exact ⟨_,_,h.returns⟩
    · intro k m W g S hm hw hs ratio hr
      exact (MountAPI.mount P G k hm hw hr).survey S hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
