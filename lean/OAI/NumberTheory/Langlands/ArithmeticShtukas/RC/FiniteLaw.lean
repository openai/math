module
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.WireSys.Model
public import OAI.NumberTheory.Langlands.TFun.Coeff

/-! # RC target on finite axes

External realization for separated finite placement of horizontal axes:
realize the entire categorical ranked ultrapower of the unary horizontal
category over the horizontal product law at these placements.

We split out the secant geometry input. No cardinal bound or incompleteness
assumption on the placement ultrapower. We use all levels (full
horizontals). The `WireSys.Model` uses all subquotients.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve

section
variable [Serre.Available.{0}] {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite J] {U : UFrame I}
    (k : (T.prod J).Model) (m : T.unary.Model)

def Places (z : I → J → T.Z) (s : WireSquare k.wire (m.diagonal U)) : Prop :=
  ∀ (j : J) {X} (p : T.unary.pred X),
    s.cut (k.cut (T.axis j p)) = (m.diagonalUL U).cls (fun i => T.D.action.act (z i j) p)

theorem places_iff (z : I → J → T.Z) (s : WireSquare k.wire (m.diagonal U)) :
    Places k m z s ↔ T.IsSecant z (m.diagonalUL U) (s.cut.comp k.cut) := Iff.rfl

theorem exists_places [T.SecantLaws] [HasWireExtensions.{0}]
    {z : I → J → T.Z} (h : T.Escapes z U.f) :
    ∃ s : WireSquare k.wire (m.diagonal U), Places k m z s := by
  obtain ⟨e, he⟩ := (h.secant (m.diagonalUL U)).exists
  obtain ⟨s, rfl⟩ := k.lift e
  exact ⟨s, he⟩
end

class FiniteLawAPI : Prop where
  external [Serre.Available.{0}] {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid]
      {I J : Type} [Finite J] {U : UFrame I}
      {k : (T.prod J).Model} {m : T.unary.Model} {z : I → J → T.Z}
      (h : T.Escapes z U.f)
      {s : WireSquare k.wire (m.diagonal U)} (p : Places k m z s) :
    s.emb.External

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
