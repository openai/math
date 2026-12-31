module
import OAI.NumberTheory.Langlands.FunctorExt

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSat

/-! # Target of the P2 geometry part of RC -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve
open scoped Ac

abbrev oldGen (R : Arith) [R.NeutralTensor] : TFun R.N R.G :=
  R.nInclT.seq R.genT

theorem oldGen_eq (R : Arith) [R.NeutralTensor] : oldGen R = R.nGenT := by
  refine TFun.hext (fun _ => rfl) (fun _ => .refl _) (fun X Y => ?_) ?_
  · apply heq_of_eq
    apply IsoA.ext
    change aid _ ≫ₐ R.gen.map (aid (R.nIncl (X ⊗ₒ Y))) = _
    rw [Mor.aid_seq, AF.map_aid]
    rfl
  · apply heq_of_eq
    apply IsoA.ext
    change aid _ ≫ₐ R.gen.map (aid (R.nIncl (tUnit R.N))) = _
    rw [Mor.aid_seq, AF.map_aid]
    rfl

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- Placement of the unary model into old generics. -/
structure OldSeat (m : T.unary.Model) extends WireSquare m.wire (oldGen B.R) where
  compat : toWireSquare.cut.comp m.cut = T.D.sub.incl

namespace OldSeat

instance [HasWireExtensions.{0}] (m : T.unary.Model) : Nonempty (OldSeat m) := by
  obtain ⟨s,h⟩ := m.lift (a := (oldGen B.R)) T.D.sub.incl
  exact ⟨⟨s,h⟩⟩

variable {m : T.unary.Model} (s : OldSeat m)

/-- Geometry problem at the **full** arithmetic; no basedness burden. -/
@[instance_reducible]
def corner : Corner B.R m.wire where
  wire := .id _
  emb := s.emb
  iso := s.iso.copyEnds rfl ((oldGen_eq _).trans (TFun.id_seq _).symm)

theorem cut_apply {X : B.R.N} (p : m.wire.wireSys.pred X) :
    s.cut p = T.D.sub.incl (m.read p) := by
  rw [← s.compat]
  simp

end OldSeat

class GeometryAPI : Prop where
  sat {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
      {m : T.unary.Model} (s : OldSeat m) :
    OldSat s.corner

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
