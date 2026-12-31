module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.AbelRat
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Pebble

/-! # Represented scalars are eventually constant -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac


open Filter

variable {I : Type} {U : UFrame I} {R S : Arith}

lemma stone (u : ALim U (fun _ => R) (Map.id S))
    {s : Scalar S} (hs : s.Valid) {b : K0}
    {f : I → Mor R.unit.gen R.unit.gen}
    (h : u.pass.unit.GenMor u.pass.unit f (S.unit.map S.unit (s b))) :
    ∃ x, ∀ᶠ i in U.f, f i = x := by
  let E (R : Arith) := Mor R.unit.gen R.unit.gen
  let tr := u.pass.unit
  have good f (h : tr.gen tr f = 0) : ∀ᶠ i in U.f, f i = 0 := by
    by_contra k
    have k : ∀ᶠ i in U.f, f i ≠ 0 := Ultrafilter.eventually_not.mpr k
    have m := (tr.GenMor_gen tr f).monic (k.mono fun _ n => Mor.monic_of_tUnit n)
    rw [h] at m
    exact not_isZeroA_tUnit (m.cancel.mp (by simp))
  let g : (I → E R) →+* E S := {
    toFun := tr.gen tr
    map_zero' := (tr.GenMor_gen tr _).unique (tr.GenMor_zero _)
    map_one' := (tr.GenMor_gen tr _).unique tr.GenMor_aid
    map_add' := fun a b =>
      (tr.GenMor_gen tr _).unique ((tr.GenMor_gen tr a).add (tr.GenMor_gen tr b))
    map_mul' := fun a b =>
      (tr.GenMor_gen tr _).unique ((tr.GenMor_gen tr b).seq (tr.GenMor_gen tr a)) }
  have zero : s 0 = 0 := by
    simpa using (hs.add 0 0).symm
  let σ : K0 →+* E S := {
    toFun := fun a => S.unit.map S.unit (s a)
    map_zero' := by rw [zero, Bundle.map_zero]
    map_one' := by rw [hs.one]; exact Bundle.map_aid _
    map_add' := by intros; rw [hs.add, Bundle.map_add]
    map_mul' := by
      intro a b
      rw [mul_comm, hs.mul]
      exact Bundle.map_seq S.unit S.unit S.unit _ _ }
  let com (T : Arith) : CommRing (E T) :=
    { (inferInstance : Ring (E T)) with
      mul_comm := fun a b => tUnit_end_comm b a }
  have : Nontrivial (E R) := ⟨1, 0, not_isZeroA_tUnit⟩
  have : NoZeroDivisors (E R) := by
    constructor
    intro a b h
    refine or_iff_not_imp_left.mpr fun ne =>
      (Mor.monic_of_tUnit ne).cancel.mp ?_
    rw [Mor.zero_seq]
    exact h
  have := NoZeroDivisors.to_isDomain (E R)
  exact pebble U.ultra g good σ f b ((tr.GenMor_gen tr _).unique h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
