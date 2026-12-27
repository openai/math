module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Relation


set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Common BSD.Common.ArtinRep BSD.P1

namespace BSDSpec.Trace.Pole

variable (K : Type) [Field K] [NumberField K] [Places K]

lemma exists_zeta_impl (S : Finset (FPlace K)) : ∃ u, IsZeta (standard K).q S u := by
  classical
  let A := triv K
  let f := MFunc.poleFactor A.invDim * Lambda A
  let y := Y (A.coind ℚ)
  obtain ⟨he, hf, _, _, hz⟩ := artin_entire A
  have hy (s : ℂ) (hs : 0 < s.re) : s * y s ≠ 0 :=
    mul_ne_zero (fun e ↦ by simp [e] at hs) (arch_ne _ _ _ hs)
  refine ⟨fun s ↦ f s / (s * y s) * A.euler.DS S s, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have h0 : 0 < s.re := by linarith
    have hay : AnalyticAt ℂ y s := arch_analytic _ _ _ h0
    exact ⟨((hf.analyticAt s).div (analyticAt_id.mul hay) (hy _ h0)).mul (Euler.analyticAt_DS ..),
      mul_ne_zero (div_ne_zero (fun e ↦ hs.ne' (hz _ e)) (hy _ h0))
        (A.euler_good.DS_ne_zero h0 S)⟩
  · have hs' : (0 : ℝ) + 1 < s.re := by simpa using hs
    convert (A.euler_good.without ↑S).hasProd_L hs' using 1
    · funext v
      change zeta FPlace.q S v s = _
      rw [Euler.D_without, zeta]
      by_cases hv : v ∈ S
      · simp [hv]
      · simp [hv, A, triv_D]
    · dsimp only
      rw [A.euler_good.L_without hs']
      have h1 : A.invDim = 1 := invDim_triv
      have eq : f s = s * (s-1) * y s * A.euler.L s := by
        simpa only [f, y, h1, pow_one] using he _ hs
      rw [eq, div_eq_iff (sub_ne_zero.mpr (show s ≠ 1 from fun e ↦ by simp [e] at hs)),
        div_mul_eq_mul_div, div_eq_iff (hy s (by linarith))]
      ring

end BSDSpec.Trace.Pole

end OAI.NumberTheory.BirchSwinnertonDyer
