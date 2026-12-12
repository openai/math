module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLift
import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal
import OAI.NumberTheory.Transcendence.Groups.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension

/-!
# Log monodromy and extension on a tube

Use the earlier corner extension theorem and its proof
(`OAI.NumberTheory.Transcendence.MumfordTate.Spec.V.Extension`). See also
`OAI.NumberTheory.Transcendence.IteratedPeriods.Reach.Ceiling`.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
variable {s : PureDomain} {V : PeriodQuotient s} {I : Type} [DecidableEq I] [Fintype I]

namespace TubeLift

variable (t : TubeLift V I)

open Pairing Groups

private def monoUnit (i : I) : GL s.n ℂ := (s.runit (t.γ i)).unit

private lemma unip (i : I) : IsUnip (t.monoUnit i) := by
  obtain ⟨k,hk,hu⟩ := t.tube.unipotent (fun j => by
    choose z hz using V.integral _ (t.mem j)
    exact ⟨of z, by ext; simpa [RingHom.mapMatrix_apply] using hz _ _⟩)
  have g : IsUnip ((t.monoUnit i)^k) := hu i
  refine isUnip_iff_roots.mpr fun x hx => ?_
  have h := mem_spectrum_iff_isRoot_charpoly.mpr hx
  have p := g.eq_one_of_root (mem_spectrum_iff_isRoot_charpoly.mp (spectrum.pow_mem_pow _ k h))
  let a := Units.mk0 x (ne_zero_of_isRoot_charpoly_gl hx)
  exact congrArg Units.val (V.neat _ (t.mem i) (t.monoUnit i) rfl a
    (Subgroup.subset_closure h)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Units.ext p⟩))

/-- Monodromy log. -/
def N (i : I) : Mat s.n := nilLog (t.monoUnit i)

lemma logs : s.B.Logs t.N where
  -- As in OAI.NumberTheory.Transcendence.MumfordTate.Spec.V.Monodromy
  nil i := isNilpotent_nilLog (t.unip i)
  comm i j := commute_nilLog (commute_nilLog (t.tube.comm j i) (g := t.monoUnit i)).symm
  skew i := skew_log (t.tube.isom i) (t.unip i)

lemma exp_log (i : I) : NormedSpace.exp (t.N i) = s.r (t.γ i) := by
  rw [exp_eq_nil (t.logs.nil i), N, nilExp_nilLog (t.unip i)]
  rfl

lemma zero_iff (i : I) : t.N i = 0 ↔ s.r (t.γ i) = 1 := by
  constructor <;> intro h
  · rw [← t.exp_log, h, NormedSpace.exp_zero]
  · rw [N, show t.monoUnit i = 1 from Units.ext h, nilLog_one]

lemma tube_exp : s.B.Tube (fun i => NormedSpace.exp (t.N i)) (s.F ∘ t.f) := by
  simp only [t.exp_log]; exact t.tube

lemma extension : ∃ u : (I → ℂ) → Mat s.n,
    (∀ᶠ q in 𝓝 0, AnalyticAt ℂ u q ∧ IsUnit (u q)) ∧
    (∀ᶠ z in deep I, s.F (t.f z) = push (shift t.N z * u (qexp z)) (s.F s.o)) ∧
    (∀ᶠ z in deep I, ∀ q, (∀ i, ‖q i‖ ≤ ‖qexp z i‖) →
      s.B.Positive (push (shift t.N z * u q) (s.F s.o))) := by
  have h : s.B.LogTube t.N (s.F ∘ t.f) (s.F s.o) := ⟨t.logs,t.tube_exp,t.variation⟩
  obtain ⟨u,e⟩ := h.exists_ext
  simp only [push_mul]
  exact ⟨u,e.local_good,e.period,e.pos⟩

end TubeLift
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
