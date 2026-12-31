module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb

/-! # Wire embedding for a map -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} (m : Map R S)

/-- Predicate embedding on the source wires. -/
def coreEmb : (R.wireOver (TFun.id R.B)).Emb (S.wireOver m.bundleT) :=
  (m.based ((TI.refl m.bundleT).copyEnds (TFun.id_seq _).symm rfl)).emb

theorem coreEmb_app {A : R.B} (p : (R.wireOver (TFun.id R.B)).pred A) :
    m.coreEmb p = m.g.sub p := by
  change (S.gen.map (aid (m.bundleT A))).push (m.g.sub p) = _
  rw [AF.map_aid, Mor.aid_push]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
