module

public import OAI.NumberTheory.Langlands.CompactBasic

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Locus
import OAI.NumberTheory.Langlands.SU2.CentralLift
import OAI.NumberTheory.Langlands.SU2.Lie
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Lifting the compact factor
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.CompactFactor

open LocalLaw _root_.MeasureTheory Set Topology Function

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

namespace Factor
variable (F : Factor D)

lemma isCompactLie : IsCompactLie F.G :=
  IsCompactLie.of_surjective F.σ F.surj

private def twist (d : D) : kerTime D →ₜ* kerTime D := by
  let r : kerTime D →ₜ* D :=
    { toFun := fun x => d*x*d⁻¹
      continuous_toFun := (continuous_const.mul continuous_subtype_val).mul continuous_const
      map_one' := by simp
      map_mul' := by simp [mul_assoc] }
  have h (x) : r x ∈ kerTime D := by
    change time (d*x*d⁻¹) = 0
    simp [time_mul,(mem_kerTime _).mp x.2]
  exact ⟨r.codRestrict _ h,(map_continuous r).subtype_mk h⟩

private lemma qtwist {d : D} (hd : F.q d = 1) (x : kerTime D) :
    F.q (twist d x) = F.q x := by
  change F.q (d * _ * _) = _
  simp [hd]

theorem lift :
    ∃ s : SU2 →ₜ* D, (∀ u, F.q (s u) = F.σ u) ∧
      ∀ d, F.q d = 1 → ∀ u, Commute d (s u) := by
  have := F.isCompactLie
  let i : kerTime D →ₜ* D := ⟨(kerTime D).subtype, continuous_subtype_val⟩
  have sur : Surjective (F.q.comp i) := by
    intro g
    obtain ⟨x,hx,e⟩ := F.ker_surj g
    exact ⟨⟨x,hx⟩,e⟩
  obtain ⟨f,h⟩ := SU2.exists_isCentralLift (F.q.comp i) sur F.σ
  refine ⟨i.comp f,h.proj,fun d hd u => ?_⟩
  have e : f = (twist d).comp f := by
    refine h.unique ⟨fun a => (F.qtwist hd _).trans (h.proj a), fun a y hy => ?_⟩
    have hy' : twist d (twist d⁻¹ y) = y := by
      ext
      change d * (d⁻¹ * (y:D) * d⁻¹⁻¹) * d⁻¹ = _
      simp [mul_assoc]
    have := (h.comm a (twist d⁻¹ y) ((F.qtwist (by simp [hd]) _).trans hy)).map (twist d)
    rwa [hy'] at this
  rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul]
  exact congrArg (fun p : SU2 →ₜ* kerTime D => i (p u)) e.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Factor
