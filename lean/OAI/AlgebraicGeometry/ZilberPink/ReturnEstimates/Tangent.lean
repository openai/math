module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Independence
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.RootTangents
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Field
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Tangents over tiny

Characterizing tangent vectors by derivations, and transporting
the tangent test.
uses OAI.NumberTheory.Transcendence.Shared.FieldDerivation,
see OAI credit there.
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

theorem tiny_degrees :
    ∀ᵂ M, ∀ {i : Ix} {u : ★ ℝ}, Huge u →
      ∀ {p : MP i}, MPay (.tiny u) p →
        LimitedDegree p ∧ Coeffs (· ∈ tinyField u) p := by
  eventually M =>
  intro i u hu p pay
  refine ⟨?_,(‡MPay.coeffs (strongTiny hu) pay).mono
    (fun _ hz => (‡tinyField_mem hu).mpr hz)⟩
  obtain ⟨d,h,hd,-,sp⟩ := pay
  apply standard_iff_limited.mpr
  apply (strongTiny hu).wide.lower hd
  · transfer; positivity
  · transfer [sp]; exact sp.deg

open EvalWorld in
theorem mv_map_der :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i →
      ∀ (f : ★ ℂ →+* ★ ℂ) {x y v w : Space i},
      (∀ j, f (atIdx x j) = atIdx y j) →
      (∀ j, f (atIdx v j) = atIdx w j) →
      ∀ {p : MP i}, LimitedDegree p → Coeffs (fun z ↦ f z = z) p →
        f (p.der x v) = p.der y w := by
  eventually M =>
  have := ‡evalWorld
  intro i hi f x y v w hy hw p deg coeffs
  refine (‡mv_induction hi _ (fun p ↦ f (p.eval x) = p.eval y ∧
    f (p.der x v) = p.der y w) ?_ ?_ ?_ ?_ p deg coeffs).2
  · simp only [eval_zero, der_zero, map_zero, and_self]
  · intro a ha
    simp only [eval_C, der_C, map_zero, and_true]
    exact ha
  · rintro p j ⟨pe,pd⟩
    simp only [eval_mul, der_mul, eval_X, der_X, map_add, map_mul, pe,pd,hy,hw,and_self]
  · rintro p q ⟨pe,pd⟩ ⟨qe,qd⟩
    simp only [eval_add, der_add, map_add, pe,pd,qe,qd,and_self]

open MvPolynomial in
theorem tan_iff :
    ∀ᵂ M, ∀ {i : Ix} {r : Chart i} {x v : Space i},
      ☆(v ∈ r.tan x) ↔ ∀ j, (r.raw j).up.der x v = 0 := by
  eventually M =>
  transfer
  intro i r x v
  rw [r.mem_tan]
  apply forall_congr'
  intro j
  have e : (fun y : i → ℂ => aeval y (r.raw j)) =
      (fun y => aeval y (map (algebraMap ℤ ℂ) (r.raw j))) := by
    ext y; rw [aeval_map_algebraMap]
  rw [e,df]
  simp only [aeval_eq_eval]

theorem transport :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {r : Chart i}, RootPay (.tiny u) r →
      ∀ (a : ★ ℂ ≃ₐ[tinyField u] ★ ℂ)
        {x y : Space i}, (∀ j, a (atIdx x j) = atIdx y j) →
      ∀ {v w : Space i}, (∀ j, a (atIdx v j) = atIdx w j) →
        (☆(v ∈ r.tan x) ↔ ☆(w ∈ r.tan y)) := by
  eventually M =>
  intro i hi u hu r pay a x y hy v w hw
  have iff := ‡tan_iff (i := i) (r := r) (x := x) (v := v)
  have iff' := ‡tan_iff (i := i) (r := r) (x := y) (v := w)
  rw [iff,iff']
  refine forall_congr' fun j => ?_
  obtain ⟨deg,c⟩ := ‡tiny_degrees hu (‡ZPay.up (strongTiny hu) (‡RootPay.raw pay j))
  have h := ‡mv_map_der hi a.toAlgHom.toRingHom hy hw deg
    (c.mono (fun z hz => a.commutes ⟨z,hz⟩))
  rw [← h,map_eq_zero]

theorem tangent :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {x : Space i} {r}, Captures (.tiny u) r x →
        ∀ v : Space i, ☆(v ∈ r.tan x) ↔
          ∃ D : Derivation (tinyField u) (★ ℂ) (★ ℂ), ∀ j, D (atIdx x j) = atIdx v j := by
  eventually M =>
  intro i hi u hu x r cap v
  have hx := cap.mem
  have incl (D : Derivation (tinyField u) (★ ℂ) (★ ℂ)) (w : Space i)
      (hw : ∀ j, D (atIdx x j) = atIdx w j) : ☆(w ∈ r.tan x) := by
    refine (‡tan_iff).mpr fun j => ?_
    obtain ⟨deg,c⟩ := ‡tiny_degrees hu (‡ZPay.up (strongTiny hu) (‡RootPay.raw cap.pay j))
    have h := ‡mv_deriv_eval hi (D.restrictScalars ℚ) hw deg
      (c.mono (fun z hz => D.map_algebraMap ⟨z,hz⟩))
    have zero : (r.raw j).up.eval x = 0 := by
      transfer [hx]
      rw [MvPolynomial.eval_map]
      exact (r.base_zeros hx j)
    rw [← h,zero,map_zero]
  refine ⟨?_,fun ⟨D,h⟩ => incl D v h⟩
  intro hv
  obtain ⟨D,hD⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.derivation_of_independent
    (‡Captures.tiny_independent hi hu cap) (atIdx (r.params v))
  obtain ⟨w,e⟩ := ‡surjective_atIdx hi (D ∘ atIdx x)
  have tan := incl D w (congrFun e.symm)
  have eq : ∀ j, atIdx (r.params w) j = atIdx (r.params v) j := by
    intro j
    obtain ⟨k,wk,xk⟩ : ∃ k, atIdx (r.params w) j = atIdx w k ∧
        atIdx (r.params x) j = atIdx x k := by transfer; exact ⟨_,rfl,rfl⟩
    rw [wk,e,Function.comp_apply,← xk,hD]
  have eq' : w = v := by
    transfer [hx,tan,hv,eq]
    exact r.param_injOn hx tan hv (funext eq)
  subst w
  exact ⟨D,congrFun e.symm⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
