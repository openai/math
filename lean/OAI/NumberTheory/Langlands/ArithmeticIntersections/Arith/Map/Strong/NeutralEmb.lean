module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Wire embedding for a strong extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong

open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
    {m : Map R S} (h : m.Strong)

theorem neutral_seq :
    h.neutral.seq S.nInclT = R.nInclT.seq m.bundleT := by
  refine TFun.hext (fun _ => rfl) (fun _ => .rfl)
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · let f := (m.bundleT.mul (R.nIncl X) (R.nIncl Y)).hom
    change aid _ ≫ₐ f = f ≫ₐ m.bundleT.map (aid _)
    simp
  · let f := m.bundleT.unit.hom
    change aid _ ≫ₐ f = f ≫ₐ m.bundleT.map (aid _)
    simp

/-- Tautological based map over the functor on neutral bundles. -/
@[instance_reducible]
def neutralBased :
    BasedMap R.nInclT (h.neutral.seq S.nInclT) :=
  m.based ((TI.refl _).copyEnds rfl h.neutral_seq.symm)

theorem neutralBased_ciso (X : R.N) :
    h.neutralBased.ciso X = .refl (m.c (R.ofN X).obj) := rfl

theorem neutralBased_giso (X : R.N) :
    h.neutralBased.giso X = .refl (m.g (R.ofN X).gen) :=
  IsoA.ext (m.bundle (R.ofN X)).map_aid

theorem neutralBased_cut {X : R.N} (p : (R.ofN X).Cut) :
    h.neutralBased.cut (X := X) p = m.g.sub p := by
  rw [BasedAddMap.cut, neutralBased_giso]
  exact Mor.aid_push (m.g.sub p)

/-- Wire embedding over the functor on neutral bundles. -/
@[instance_reducible]
def wireEmb : R.wires.EmbOver h.neutral S.wires := h.neutralBased.embOver

theorem wireEmb_app {X : R.N} (p : (R.ofN X).Cut) :
    h.wireEmb.app (X := X) p = m.g.sub p := h.neutralBased_cut p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong
