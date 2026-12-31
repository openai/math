module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Seat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat.AxesMeeting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting.Pattern
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.FreshCollision
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# Meet a full copy, then restrict

As in `OldSeat.AxesPattern`. We require the fresh seed in the lock.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut

open ArithmeticIntersections FundamentalCurve
open Arith WireSys
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Lock}
  {m : L.unary.Model} (s : Seat m)
  {J : Type} [Finite J] {y i : J} {e : T.Active y}
  {X : B.R.N}

namespace Seat

section pull

variable {n : T.unary.Model} {t : OldSeat n}
  (D : t.corner.Meeting e.m) (a : WireSquare m.wire n.wire)

private abbrev pull : s.corner.Meeting e.m where
  low := a.emb.seq D.low
  iso := ((a.iso.post D.read).trans D.iso).copyEnds (by
    simp only [Corner.Meeting.read, TFun.seq_assoc]) rfl

private theorem pull_sub (h : D.low.Scales 1) (p : Sb (m.wire X)) :
    (pull s D a).sub p = D.sub (a.cut p) := by
  have x : D.read.Exact := h.exact.seq e.R.exact_nObj
  change (D.read.map (a.iso.app X).hom ≫ₐ _).push
    ((a.emb.toAF.seq D.read.toAF).sub p) = _
  rw [a.scales.exact.seq_sub, Mor.seq_push, ← x.sub_push]
  rfl

private theorem pull_Q (h : D.low.Scales 1)
    (ha : a.cut.comp m.cut = n.cut.comp L.unarySub.incl)
    (p : L.unary.pred X) :
    (pull s D a).Q (s.corner.double (m.cut p)) =
      D.Q (t.corner.double (n.cut (L.unarySub.incl p))) := by
  have hh : s.cut (m.cut p) = t.cut (n.cut (L.unarySub.incl p)) := by
    rw [s.scan_cut, t.cut_apply, n.read_cut]
    rfl
  have hl : a.cut (m.cut p) = n.cut (L.unarySub.incl p) := by
    change (a.cut.comp m.cut) p = _
    rw [ha]
    rfl
  change (e.m.c.sub ((B.R.ofN X).sat (s.cut (m.cut p))) ⊔ (pull s D a).sub (m.cut p)).quot = _
  rw [hh, pull_sub _ _ _ h, hl]
  rfl

end pull

variable [B.Valid] [e.Valid] [T.Valid] [SecondCountableTopology T.K]
  [RankQuotients.{0}] [ActiveAPI] [HaveDiagLength] [HasWireRealizations.{0}] [HasWireExtensions.{0}]
  {d : e.Diagonal} {hi : i ≠ y} {U : Profile.Cell T.K} {hU : 0 < U.size}
  {ζ : (d.box i hi U hU).Eval}

public theorem pattern (h : d.EvalLaws ζ) (h1 : d.addr ζ = 1)
    (seed : ∃ (X : B.R.N) (p : T.unary.pred X), L.unarySub.mem p ∧
      (B.R.ofN X).Rational p.val ∧ rk p < T.unary.mass X ∧ e.m.IsFresh (e.collision i p p)) :
    ∃ D : s.corner.Meeting e.m, D.Pattern ζ := by
  obtain ⟨n⟩ : Nonempty T.unary.Model := inferInstance
  obtain ⟨t⟩ : Nonempty (OldSeat n) := inferInstance
  obtain ⟨D,hs,hax⟩ := OldSeat.axes e t hi
  obtain ⟨a,ha⟩ := m.liftModel n L.unarySub.incl
  have slope {X} (p : T.unary.pred X) (hp : (B.R.ofN X).Rational p.val) :
      ζ.slope (D.Q (t.corner.double (n.cut p))) 0 = T.unary.mass X - rk p := by
    obtain ⟨ri,ry,Q⟩ := hax p hp
    rw [Q]
    refine (h.slope ri ry).trans ?_
    rw [h.tangent.fixed (T.axis_const hi.symm p),
      (T.diagLaws hi).residue_axis, h1, RightAct.act_one_app,
      sup_idem, Emb.rk_app, ← (T.axis i).mass_eq]
  refine ⟨pull s D a, a.scales.seq_one hs, ?_, ?_⟩
  · intro X p hp
    obtain ⟨p,rfl⟩ := m.surjective p
    change (B.R.ofN X).Rational (s.cut (m.cut p)) at hp
    rw [s.scan_cut] at hp
    have r : len m.cat (Sb.obj (m.cut p)) = rk p := m.cut.rk_app p
    rw [s.pull_Q D a hs ha, slope _ hp, m.len_eq, r]
    rfl
  · obtain ⟨X,p,hL,hp,lt,f⟩ := seed
    refine ⟨s.corner.double (m.cut ⟨p,hL⟩), ?_⟩
    erw [s.pull_Q D a hs ha,
      show L.unarySub.incl ⟨p,hL⟩ = p from rfl, slope p hp, (hax p hp).2.2]
    exact ⟨f, sub_pos.mpr lt⟩

end Seat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut
