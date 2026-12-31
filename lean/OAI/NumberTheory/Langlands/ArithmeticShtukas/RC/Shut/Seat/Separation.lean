module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Seat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.KernelStencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
import OAI.NumberTheory.Langlands.WireSys.RightAct.IsContinuous.LieFix
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.ProjectKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.StencilPP

/-!
# Separation in the old geometry, locked variant

As `OldSeat.OldSeparation`, now taking care to approximate via a Lie
stage itself contained in the lock. The stencil uses only that stage.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Seat

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.Ambient] {T : Tower B}
variable {k : T.Lock} {m : k.unary.Model} (s : Seat m) {X : B.R.N}

private noncomputable def scan (p : Sb (m.wire X)) : Sb (B.R.nGen X) := s.cut p

private theorem scan_sub (a : Sb X) : s.scan (m.wire.sub a) = B.R.nGen.sub a := by
  rw [scan, WireSquare.cut_apply, ← s.scales.exact.rightExact.seq_sub]
  exact s.iso.toAI.push_sub a

private theorem scan_range (x : B.R.wires.pred X) :
    (∃ p : Sb (m.wire X), s.scan p = x) ↔ (T.D.fiber.fix k.H).mem x := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨p,rfl⟩ := m.surjective p
    rw [scan, s.scan_cut]
    exact ⟨_, p.property, rfl⟩
  · rintro ⟨y,h,rfl⟩
    refine ⟨m.cut ⟨y,h⟩, ?_⟩
    erw [scan, s.scan_cut]
    rfl

variable [TowerCompletionAPI] [B.Valid] [T.Valid]

private theorem lie_stage (i : LieQuotient T.K) :
    T.D.fiber.fix i.kernel = (T.motion i).D.sub :=
  (Tower.Level.lie i).fix_kernel

private theorem lie_approx {x : B.R.wires.pred X} (h : (T.D.fiber.fix k.H).mem x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i : LieQuotient T.K, (T.motion i).D.sub ≤ T.D.fiber.fix k.H ∧
      ∃ y, (T.motion i).D.sub.mem y ∧ dist x y < ε := by
  have hc : T.D.fiber.action.IsContinuous := T.complete.continuous.comp _
    (by change Continuous (fun g : T.K => ((1,g) : T.Z)); fun_prop)
  have : T.D.fiber.sub.sys.Complete := T.complete.complete
  let := k.normal
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨i,hi,y,hy,hy'⟩ := hc.approx_lie_invariant k.H k.closed h hε
  use i
  rw [← lie_stage]
  refine ⟨?_, _, ⟨y,hy,rfl⟩, (T.D.fiber.sub.incl.dist_app _ _).trans_lt hy'⟩
  rintro _ _ ⟨z,hz,rfl⟩
  exact ⟨z,fun g hg => hz g (hi hg),rfl⟩

variable [KernelAPI] [RectanglesAPI] [HaveTapeSource]

omit [TowerCompletionAPI] in
private theorem separate {p : Sb (m.wire X)} (i : LieQuotient T.K)
    (incl : (T.motion i).D.sub ≤ T.D.fiber.fix k.H)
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
    (incl ((ha.D_mem _).mpr hL))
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
  obtain ⟨i,incl,x,hi,hx⟩ := lie_approx mem (half_pos hε)
  let U := (T.motion i).D.sub
  let x' : U.sys.pred X := ⟨x, hi⟩
  have dense : U.CodesDense := (Tower.Level.lie i).dense
  obtain ⟨y, hr, hy⟩ := Metric.mem_closure_iff.mp (dense X x') _ (half_pos hε)
  obtain ⟨q, hq⟩ := (s.scan_range (U.incl y)).mpr
    (incl (U.incl_mem y))
  have rat : (B.R.ofN X).Rational (s.scan q) := by
    rw [hq]
    exact Arith.Bundle.d_ne_bot.mp hr
  refine ⟨q, ?_, rat, s.separate i incl (by rw [hq]; exact U.incl_mem y) rat⟩
  rw [← Sb.dist_eq]
  have iso : dist p q = dist (s.scan p) (s.scan q) := (s.cut.dist_app p q).symm
  rw [iso, hq]
  refine (dist_triangle _ (U.incl x') _).trans_lt ?_
  exact (add_lt_add hx ((U.incl.dist_app x' y).trans_lt hy)).trans_le (add_halves ε).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Seat
