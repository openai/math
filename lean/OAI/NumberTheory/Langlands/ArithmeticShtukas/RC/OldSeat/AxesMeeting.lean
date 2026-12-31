module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Comparing the two axes of an active product

Passive axis gives a low copy over the image of the wires by clear
descent. The high and low relations of a doubled pair read as saturations
in this realization.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat

open ArithmeticIntersections Arith FundamentalCurve WireSys
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {J : Type} [Finite J] {y i : J} (e : T.Active y) [e.Valid]

variable {m : T.unary.Model} (s : OldSeat m) {X : B.R.N}

private abbrev nSq : WireSquare e.neutral (e.F.seq e.R.genT) where
  emb := oldGen e.R
  scales := e.R.scales_nGen
  iso := (TI.refl (e.neutral.seq (oldGen e.R))).copyEnds rfl (by
    have h : e.neutral.seq e.R.nInclT = e.F := e.strong.neutral_seq
    rw [oldGen, ← TFun.seq_assoc, h])

private theorem nSq_cut (p : Sb (e.neutral X)) :
    (nSq e).cut p = e.R.nGen.sub p := by
  exact Mor.aid_push _

section low

variable [ActiveAPI] [B.Valid] [T.Valid] [HasWireExtensions.{0}]

private theorem low_square (m : T.unary.Model) (hi : i ≠ y) :
    ∃ a : WireSquare m.wire e.neutral, ∀ {X} (p : T.unary.pred X),
      e.R.nGen.sub (a.cut (m.cut p)) = e.cut (T.axis i p) := by
  let f := e.emb.comp (T.axis i)
  have h : f.range ≤ (nSq e).cut.range := by
    rw [Emb.range_le_iff]
    intro X p
    have hc := (e.clear_iff _).mpr (T.axis_const hi.symm p)
    obtain ⟨t,ht⟩ := (e.R.exists_sub_nGen_iff (e.neutral X) _).mpr hc
    exact ⟨t,(nSq_cut e t).trans ht⟩
  obtain ⟨a,ha⟩ := m.lift (f.liftThrough (nSq e).cut h)
  refine ⟨a,fun {X} p => ?_⟩
  rw [← nSq_cut]
  change (nSq e).cut ((a.cut.comp m.cut) p) = _
  rw [ha, Emb.app_liftThrough]
  rfl

end low

private theorem sub_sat {R S : Arith} (j : Map R S) (A : R.Bundle) {x : A.Cut} (h : A.Rational x) :
    (j.bundle A).IsSat (j.g.sub x) (j.c.sub (A.sat x)) := by
  have := h.isSat.2
  exact ⟨by rw [j.fiber_sub, h.isSat.1],
    IsBundle.of_iso (j.exactC.rightExact.quotComp_isIso _).iso⟩

private theorem active_sat (p : T.unary.pred X) (h : (B.R.ofN X).Rational p.val) :
    (e.F.bundle X).IsSat (e.cut (T.axis y p)) (e.m.c.sub ((B.R.ofN X).sat p.val)) := by
  rw [e.axis]
  exact sub_sat e.m _ h

private theorem high (p : T.unary.pred X) :
    s.corner.high (m.cut p) = p.val := by
  change s.cut (m.cut p) = _
  rw [s.cut_apply, m.read_cut]
  rfl

public theorem rational_iff (p : T.unary.pred X) :
    s.corner.IsRational (m.cut p) ↔ (B.R.ofN X).Rational p.val := by
  change (s.corner.bund X).Rational (s.corner.high (m.cut p)) ↔ _
  rw [high]
  rfl

private theorem coherent :
    e.neutral.seq e.R.nObjT = s.corner.coh.seq e.m.cT := by
  change _ = ((TFun.id _).seq B.R.nObjT).seq _
  rw [TFun.id_seq]
  refine TFun.hext (fun _ => rfl) (fun _ => .rfl)
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · let f := (e.m.tc.mul (B.R.nObj X) (B.R.nObj Y)).hom
    change aid _ ≫ₐ f = f ≫ₐ e.m.c.map (aid _)
    simp
  · let f := e.m.tc.unit.hom
    change aid _ ≫ₐ f = f ≫ₐ e.m.c.map (aid _)
    simp

private abbrev meeting (a : WireSquare m.wire e.neutral) : s.corner.Meeting e.m where
  low := a.emb
  iso := (a.iso.post e.R.nObjT).copyEnds (TFun.seq_assoc ..) (coherent e s)

private theorem sub (a : WireSquare m.wire e.neutral) (x : Sb (m.wire X)) :
    (meeting e s a).sub x = e.R.nObj.sub (a.cut x) := by
  rw [WireSquare.cut_apply, e.R.exact_nObj.sub_push, ← a.scales.exact.seq_sub]
  rfl

variable [ActiveAPI] [B.Valid] [T.Valid]

/-- The two saturations for the collision pair. -/
public theorem axes [HasWireExtensions.{0}] (hi : i ≠ y) :
    ∃ D : s.corner.Meeting e.m, D.low.Scales 1 ∧
      ∀ {X} (p : T.unary.pred X), (B.R.ofN X).Rational p.val →
        (e.F.bundle X).Rational (e.cut (T.axis i p)) ∧
        (e.F.bundle X).Rational (e.cut (T.axis y p)) ∧
        D.Q (s.corner.double (m.cut p)) =
          ((e.F.bundle X).sat (e.cut (T.axis i p)) ⊔
            (e.F.bundle X).sat (e.cut (T.axis y p))).quot := by
  obtain ⟨a,ha⟩ := low_square e m hi
  refine ⟨meeting e s a,a.scales,?_⟩
  intro X p hp
  have hh := active_sat e p hp
  have hl : (e.F.bundle X).Rational (e.cut (T.axis i p)) := by
    rw [← ha]
    exact ⟨_, e.R.fiber_nObj_sub (a.cut (m.cut p))⟩
  have sl : (e.F.bundle X).sat (e.cut (T.axis i p)) = (meeting e s a).sub (m.cut p) := by
    rw [← ha, sub]
    exact e.R.sat_nGen_sub (a.cut (m.cut p))
  refine ⟨hl,hh.rational,?_⟩
  rw [sup_comm, hh.sat_eq, sl]
  change (e.m.c.sub ((s.corner.bund X).sat (s.corner.high (m.cut p))) ⊔ _).quot = _
  rw [high]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat
