module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.VoyageOver
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongTestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Port.PortWire

/-! Upgrade by passing to trimmed ultrapowers. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Arith.Port

public theorem port [LimitsAPI] [DiagonalAPI] [WireLiftAPI] [StrongTestAPI] : PortAPI where
  upgrade {_ R E _ _ _ _ _} hr d := by
    let U := UFrame.omega
    obtain ⟨S,_,_,l,fs,ts,_⟩ := LimitsAPI.trim U (fun _ => R)
    obtain ⟨T,_,_,k,ft,tt,_⟩ := LimitsAPI.trim U (fun _ => E)
    obtain ⟨m,⟨dm⟩⟩ := DiagonalAPI.diag l.pass
    obtain ⟨n,⟨dn⟩⟩ := DiagonalAPI.diag k.pass
    let s := here l.pass
    let t := there l.pass k.pass d
    have onto := here_onto l
    obtain ⟨w,hw⟩ := wire k.pass d l
    obtain ⟨e⟩ := WireLiftAPI.lift s.ship t.ship w onto @hw
    have strong : e.m.Strong := by
      obtain ⟨v,hv⟩ := hr
      apply StrongTestAPI.strong _ (fun i => m.place (v i))
      · exact fun _ _ h => (m.coprime_iff rfl rfl).mpr (hv h)
      exact (WireLiftAPI.zero_iff e onto).mpr (tilt l.pass k.pass d)
    refine ⟨T,ft,tt,m.seq e.m,n,dm.strong.seq strong,dn.strong,?_⟩
    change Nonempty (TI (t.via.seq n.bundleT) (s.via.seq (m.seq e.m).bundleT))
    let h := diag l.pass
    refine ⟨(t.diagonal h dn).symm.trans ((e.cmp.symm.pre h.F).trans ?_)⟩
    refine TI.trans ?_ ((m.seqBundleTI e.m.toTMap).symm.pre s.via)
    rw [← TFun.seq_assoc, ← TFun.seq_assoc]
    exact (s.diagonal h dm).post e.m.bundleT
