module

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Density
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockCollapse
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.WireSys.ULSpec

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Passport: agreement of motion specialization with the passive square. -/

open ArithmeticIntersections FundamentalCurve WireSys
open scoped Ac
variable [Serre.Available.{0}] {B : Base} [B.R.NeutralTensor]
  {T : Tower B} [T.ProductLaws]
  {I J : Type} [Finite J] {U : UFrame I}
  {k : (T.prod J).op.Model} {m : T.unary.op.Model}
  {z : I → J → T.Z}


theorem passport {s : WireSquare k.wire (m.diagonal U)}
    (w : Retrolaw.PlacesV k m z s)
    (L : T.Lock) (f : I → (L.prod J).Spec T.unary)
    (h : ∀ i j {X} (p : L.unary.pred X),
      (f i).sp (L.axis j p) = T.D.action.act (z i j) (L.unarySub.incl p))
    {X} (p : (L.prod J).op.pred X) :
    s.cut (k.cut ((L.prodSub J).incl.op p)) =
      (m.diagonalUL U).cls (fun i => (f i).op.sp p) := by
  let e := ((s.cut.comp k.cut).comp (L.prodSub J).incl.op).op.comp (L.prod J).opOp
  let g := ((m.diagonalUL U).liftSpec (fun i => (f i).op)).op.comp (L.prod J).opOp.spec
  have r : g = e.spec := by
    apply L.spec_ext
    intro j Y q
    change (m.diagonalUL U).cls (fun i => T.unary.toOp _ ((f i).sp (L.axis j q))) =
      s.cut (k.cut ((T.prod J).toOp _ ((L.prodSub J).incl (L.axis j q))))
    simp only [h,L.incl_axis]
    exact (w j _).symm
  change e.spec.sp (X := X.unop) p = g.sp (X := X.unop) p
  rw [r]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open ArithmeticIntersections FundamentalCurve WireSys
open scoped Ac
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]

private theorem restricted {q : T.Level} {X} {p : (T.prod J).pred X}
    (h : (T.stages (fun _ => q)).mem p) (L : T.Lock) (w : L.H ≤ q.kernel) :
    (L.prodSub J).mem p := by
  classical
  let := Fintype.ofFinite J
  rw [L.mem_prodSub]
  intro k hk
  let z (s : Finset J) (i) : T.Z := if i ∈ s then (1,k i) else 1
  have a (s) : T.act (z s) p = p := by
    induction s using Finset.induction_on with
    | empty =>
        rw [show z ∅ = 1 by funext i; simp [z],T.act_one]
        rfl
    | @insert i s hi ih =>
        have e : z (insert i s) = z s * T.here i (1,k i) := by
          funext j
          by_cases hj : j = i
          · simp [z,hj,hi]
          · simp [z,hj,T.here_ne hj]
        rw [e,T.act_mul,ih]
        exact T.mem_stage.mp (T.mem_stages.mp h i) _ (w (hk i))
  simpa [z] using a Finset.univ

/-- Approximate any dual cut by one visible at sufficiently tight locks. -/
theorem tighten [T.ProductLaws] {X} (p : (T.prod J).op.pred X) {ε : ℝ} (h : 0 < ε) :
    ∃ q : LieQuotient T.K, ∀ L : T.Lock, L.H ≤ q.kernel →
      ∃ u, dist ((L.prodSub J).incl.op u) p < ε := by
  obtain ⟨q,v,hv,d⟩ := T.approx_stages (J := J) (X := X.unop) p ε h
  refine ⟨q,fun L w => ⟨⟨v,restricted hv L w⟩, ?_⟩⟩
  rw [dist_comm]
  exact lt_of_eq_of_lt ((T.prod J).dist_toOp (X := X.unop) p v) d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
