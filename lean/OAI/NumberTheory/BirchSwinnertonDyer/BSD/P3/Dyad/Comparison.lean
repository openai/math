module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.WideIdeal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs

/-!
# Comparison formula for L via costs

This is the dyadic input to comparing L with D.
-/

public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated]

theorem L_comparison {X : Ban ℝ P} {f : X ⟶ X} [IsIso f] (hf : Trim (f - 𝟙 X)) :
    let t (n : ℕ) : ℝ := 2*2^n
    ∃ (p : Envelope) (K : ℕ → Ban ℝ P) (k : ∀ n, K n ⟶ X),
      (∀ n, (K n).rank ≤ ENNReal.ofReal (p n)) ∧
      (∀ n, ocost (k n) 0 = 0) ∧
      ∀ (u : ℕ → ℝ), (∀ n, u n ∈ Set.Icc (t n) (t n + Real.log 2)) →
        Tendsto (fun n =>
          (ocost (Ban.desc (𝟙 X - inv f) (k n) ≫ f) (-u n)).toReal -
          (ocost (Ban.desc (𝟙 X - inv f) (k n)) (-u n)).toReal) atTop (𝓝 (L f)) := by
  exact Internal.L_comparison hf

theorem L_eq_logDet {𝕜 : Type} [RCLike 𝕜] {X : Ban 𝕜 P} (f : X ⟶ X) [IsIso f]
    (h : X.Finite) : L f = logDet f.hom := by
  exact Internal.L_eq_logDet f h

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
