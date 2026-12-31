module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.KernelStencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.ProjectKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.StencilPP

/-!
# Separation in the old geometry

A dense family of cuts (rational at Lie stages) can be separated:
after a battery they can be approximated in rectangle PP language.
Use stencils at the stage kernel source.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.Ambient] {T : Tower B}
variable {m : T.unary.Model} (s : OldSeat m) {X : B.R.N}

private noncomputable def scan (p : Sb (m.wire X)) : Sb (B.R.nGen X) := s.cut p

private theorem scan_sub (a : Sb X) : s.scan (m.wire.sub a) = B.R.nGen.sub a := by
  rw [scan, WireSquare.cut_apply, ← s.scales.exact.rightExact.seq_sub]
  exact s.iso.toAI.push_sub a

private theorem scan_range (x : B.R.wires.pred X) :
    (∃ p : Sb (m.wire X), s.scan p = x) ↔ T.D.sub.mem x := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [scan, s.cut_apply]
    exact T.D.sub.incl_mem _
  · intro h
    refine ⟨m.cut ⟨x, h⟩, ?_⟩
    erw [scan, s.cut_apply, m.read_cut]
    rfl

variable [TowerCompletionAPI] [KernelAPI] [RectanglesAPI] [HaveTapeSource]
variable [B.Valid] [T.Valid]

private theorem separate {p : Sb (m.wire X)} (i : LieQuotient T.K)
    (hp : (T.motion i).D.sub.mem (X := X) (s.scan p))
    (hr : (B.R.ofN X).Rational (s.scan p)) :
    Separate m.wire p := by
  intro ε hε
  obtain ⟨_, ec⟩ := B.exists_ec
  obtain ⟨t,l,-,phase⟩ := PrimeMotion.hasWitness_iff.mp (Tower.Valid.level i).hasWitness
  have hk := phase.source_good
  have ha := hk.sample.action
  have h := (ha.D_mem (X := X) (s.scan p)).mp hp
  obtain ⟨Y,L,hL,ι,f,a,b,st⟩ := kernel_stencil ec hk h (fun _ => hk.project h hr) hε
  obtain ⟨L, rfl⟩ := (s.scan_range (X := Y) L).mpr
    ((T.complete.quotient i).sub_le ((ha.D_mem _).mpr hL))
  have hst : Stencil p L (fun j => m.wire.sub (a j)) (fun j => m.wire.sub (b j)) ε := by
    apply (stencil_change s.scales (s.iso.app X) (s.iso.app Y)).mp
    change Stencil (s.scan p) (s.scan L) (fun j => s.scan (m.wire.sub (a j)))
      (fun j => s.scan (m.wire.sub (b j))) ε
    simpa only [scan_sub] using st
  exact ⟨L.quot, _, hst.project, stencil_pp m.wire.toAF a _ L⟩

theorem separation [LevelCoverAPI] (p : Sb (m.wire X)) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Sb (m.wire X), (len m.cat).sbDist p q < ε ∧
      s.corner.IsRational q ∧ Separate m.wire q := by
  have mem := (s.scan_range (X := X) _).mp ⟨p,rfl⟩
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := Metric.mem_closure_iff.mp
    ((T.complete.completedBy.mem_iff _).mp mem) _ (half_pos hε)
  let U := (T.motion i).D.sub
  let x' : U.sys.pred X := ⟨x, hi⟩
  have dense : U.CodesDense := (Tower.Level.lie i).dense
  obtain ⟨y, hr, hy⟩ := Metric.mem_closure_iff.mp (dense X x') _ (half_pos hε)
  obtain ⟨q, hq⟩ := (s.scan_range (U.incl y)).mpr
    ((T.complete.quotient i).sub_le (U.incl_mem y))
  have rat : (B.R.ofN X).Rational (s.scan q) := by
    rw [hq]
    exact Arith.Bundle.d_ne_bot.mp hr
  refine ⟨q, ?_, rat, s.separate i (by rw [hq]; exact U.incl_mem y) rat⟩
  rw [← Sb.dist_eq]
  have iso : dist p q = dist (s.scan p) (s.scan q) := (s.cut.dist_app p q).symm
  rw [iso, hq]
  refine (dist_triangle _ (U.incl x') _).trans_lt ?_
  exact (add_lt_add hx ((U.incl.dist_app x' y).trans_lt hy)).trans_le (add_halves ε).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat
