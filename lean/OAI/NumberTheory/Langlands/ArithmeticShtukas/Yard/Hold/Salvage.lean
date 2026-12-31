module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold

/-! Surjectivity of the component-cut shipper. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold
open scoped Ac
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable (s : Hold)

lemma salvager (X : s.N) : Function.Surjective (s.ship X) := by
  intro U
  obtain ⟨f,e⟩ := (s.U.bsub_surjective s.P s.w X.unop) ((s.B.op.spread s.w _ U).unop)
  refine ⟨fun i => (s.A.op.spread s.w _).symm ((f i).op), ?_⟩
  apply (s.B.op.spread s.w X).injective
  rw [spread_ship]
  refine Eq.trans ?_ ((congrArg Sb.op e).trans (Sb.op_unop _))
  exact congrArg (fun a => (s.U.bsub s.P s.w X.unop a).op)
    (funext fun i => (congrArg Sb.unop (OrderIso.apply_symm_apply ..)).trans (Sb.unop_op _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold
