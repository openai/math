module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormLip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI

/-!
EC form completeness by return from a countable ultrapower.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter

open Filter Cardinal Topology
open scoped Ac

variable {R S : Arith} {m : Map R S} {θ : Cardinal.{0}} (F : ReturnFilter m θ)

include F in
public theorem formComplete (h : ℵ₀ < θ) [FormComplete S] :
    FormComplete R := by
  constructor
  intro P
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro L hL
  obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete ((m.uniformContinuous_form P).comp_cauchySeq hL)
  have back : ∀ᶠ r in F.l, ∀ n, ∀ e : (r.backG P).IsIso,
      (r.form (m.form (L n))).reframe e.iso = L n :=
    (eventually_cardinal_forall (show #ℕ < θ by rwa [mk_nat])).mpr (fun n => F.back_form _)
  obtain ⟨r, br, hr⟩ := (back.and (F.isoG P)).exists
  have hc := (Form.isometry_reframe hr.iso).continuous.comp
    (r.uniformContinuous_form (m.g P)).continuous
  exact ⟨_, ((hc.tendsto M).comp hM).congr (fun n => br n hr)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal

public theorem FormComplete.of_ec [LimitsAPI] [DiagonalAPI] {R : Arith} {Λ} (h : R.EC Λ)
    (lim : ∀ {U : UFrame ℕ} [U.CI] {T L : Arith} {s : Map T L},
      ALim U (fun _ => R) s → FormComplete T) :
    FormComplete R := by
  let := h.full
  let := h.trimmed
  obtain ⟨T, L, s, l, _, ht, _, _, size, _⟩ := LimitsAPI.trim UFrame.omega (fun _ => R)
  have := lim l
  have bound := (aleph0_lt_continuum.trans h.large.continuum_lt).le
  have ht' := size Λ bound (fun _ => h.size)
  rw [mk_nat, h.large.power_aleph0] at ht'
  obtain ⟨m, ⟨d⟩⟩ := DiagonalAPI.diag l.pass
  obtain ⟨F⟩ := h.returns m d.strong ht ht'
  exact F.formComplete (aleph0_lt_continuum.trans h.large.cof_gt)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
