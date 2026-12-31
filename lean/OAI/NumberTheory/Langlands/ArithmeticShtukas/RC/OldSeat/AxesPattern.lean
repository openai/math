module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat.AxesMeeting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting.Pattern
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagEval
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-! # Diagonal slopes at the meeting -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat

open ArithmeticIntersections Arith FundamentalCurve WireSys
open scoped Ac

variable [RankQuotients.{0}] [ActiveAPI] [HaveDiagLength] [HasWireExtensions.{0}]

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]
  {J : Type} [Finite J] {y i : J} {e : T.Active y} [e.Valid]

variable {m : T.unary.Model} (s : OldSeat m)
variable {d : e.Diagonal} {hi : i ≠ y} {U : Profile.Cell T.K} {hU : 0 < U.size}
  {ζ : (d.box i hi U hU).Eval}

theorem pattern (h : d.EvalLaws ζ) (h1 : d.addr ζ = 1)
    (seed : ∃ (X : B.R.N) (p : T.unary.pred X), (B.R.ofN X).Rational p.val ∧
      rk p < T.unary.mass X ∧
      e.m.IsFresh ((e.F.bundle X).sat (e.cut (T.axis i p)) ⊔
        (e.F.bundle X).sat (e.cut (T.axis y p))).quot) :
    ∃ D : s.corner.Meeting e.m, D.Pattern ζ := by
  obtain ⟨D,hs,hax⟩ := axes e s hi
  have slope {X} (p : T.unary.pred X) (hp : (B.R.ofN X).Rational p.val) :
      ζ.slope (D.Q (s.corner.double (m.cut p))) 0 = T.unary.mass X - rk p := by
    obtain ⟨ri,ry,Q⟩ := hax p hp
    rw [Q]
    refine (h.slope ri ry).trans ?_
    rw [h.tangent.fixed (T.axis_const hi.symm p),
      (T.diagLaws hi).residue_axis, h1, RightAct.act_one_app,
      sup_idem, Emb.rk_app, ← (T.axis i).mass_eq]
  refine ⟨D,hs,?_,?_⟩
  · intro X p hp
    obtain ⟨p,rfl⟩ := m.surjective p
    rw [s.rational_iff] at hp
    have r : len m.cat (Sb.obj (m.cut p)) = rk p := m.cut.rk_app p
    rw [slope p hp, m.len_eq, r]
  · obtain ⟨X,p,hp,lt,f⟩ := seed
    refine ⟨s.corner.double (m.cut p), (hax p hp).2.2.symm ▸ f, ?_⟩
    rw [slope p hp]
    exact sub_pos.mpr lt

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat
