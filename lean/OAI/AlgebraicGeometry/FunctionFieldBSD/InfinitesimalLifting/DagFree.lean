module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.FFree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Scalar
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Regular.Free

/-! # Domain and freeness from reduction -/

public section

open OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k]
  {π : R →+* k}
  (wc : WC p R) (reg : IsRegular (p : R)) (red : Crystal.Reduction p π)

include wc reg red

private lemma regular_of_ann_red (a : R) (h : ∀ b, b * a = 0 → π b = 0)
    (b : R) (hb : b * a = 0) : b = 0 := by
  have aux (n : ℕ) : (p:R)^n ∣ b := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      obtain ⟨c,rfl⟩ := red.eq_zero.mp (h b hb)
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih c (reg.left (by dsimp only; rwa [← mul_assoc,mul_zero])))
  refine wc.hausdorff.haus b (fun n => ?_)
  simpa [SModEq.sub_mem, OAI.NumberTheory.Transcendence.powerIdeal,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] using aux n

lemma dagDomain [IsDomain k] : IsDomain R := by
  have : Nontrivial R := red.surjective.nontrivial
  have : NoZeroDivisors R := by
    constructor
    intro x y h
    by_cases hy : y = 0
    · exact Or.inr hy
    refine Or.inl (regular_of_ann_red wc reg red y ?_ x h)
    intro a ha
    by_contra hn
    exact hy (regular_of_ann_red wc reg red a
      (fun b hb => (mul_eq_zero.mp (by rw [← map_mul,hb,map_zero])).resolve_right hn) y
      (by rwa [mul_comm]))
  exact NoZeroDivisors.to_isDomain R

open scoped TensorProduct

lemma dagFree [IsNoetherianRing R] [IsDomain k] [IsPrincipalIdealRing k] :
    FFree R := by
  intro M _ _ _ _
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have r : IsSMulRegular M (p:R) := Module.Flat.isSMulRegular_of_isRegular reg
  apply (Module.free_quotSMulTop_iff_free R M wc.mem_jacobson r).mp
  let I : Ideal R := Ideal.span {(p:R)}
  have e : I = RingHom.ker π := by
    ext
    rw [RingHom.mem_ker, red.eq_zero]
    exact Ideal.mem_span_singleton
  have iso : Nonempty (R ⧸ I ≃+* k) := by
    rw [e]
    exact ⟨RingHom.quotientKerEquivOfSurjective red.surjective⟩
  obtain ⟨i⟩ := iso
  have : IsPrincipalIdealRing (R ⧸ I) :=
    IsPrincipalIdealRing.of_surjective i.symm i.symm.surjective
  have : IsDomain (R ⧸ I) := i.injective.isDomain _
  have := FFree.pid (R ⧸ I) ((R ⧸ I) ⊗[R] M)
  exact Module.Free.of_equiv (((QuotSMulTop.equivQuotTensor _ M).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective).symm)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
