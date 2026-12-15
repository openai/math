module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Periods
public import OAI.NumberTheory.Beal.NeutralSubstitution.Coercive

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Spectral
open scoped Topology

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

/-- Auxiliary bands and rows for discount `d`, covering a period. -/
structure Aux (d : ℝ) (p : Nat.Primes) (m : ℕ) where
  D : Fin m → Band
  cover : Covers p D
  χ : Fin m → Module.Basis (Fin 2) K (Row K)
  admits : ∀ i j, Admits s φ S d (D i) (χ i j)

theorem auxiliary (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.band.width, ∃ z : ℝ, ∃ C > (0 : ℝ),
      ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧ ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
        ∀ B : ℝ, ∃ a : Aux s φ S d p m,
          (∀ i, B ≤ (a.D i).lo) ∧ (∀ i, (a.D i).lo / (a.D i).hi = z) := by
  filter_upwards [hasBasis_often s φ S hpnt hS] with d hd
  obtain ⟨g, hg, N, f, hf⟩ := hd
  obtain ⟨C, hC, h⟩ := covering hpnt f hg (fun t => HasBasis s φ S d (logBand hg t)) hf
  refine ⟨(exp g)⁻¹, C, hC, fun R => ?_⟩
  obtain ⟨p, hp, m, hm, h'⟩ := h R
  refine ⟨p, hp, m, hm, fun B => ?_⟩
  obtain ⟨t, ht, hc⟩ := h' B
  choose χ hχ using (fun i => (ht i).2)
  refine ⟨⟨_, hc, χ, hχ⟩, fun i => (ht i).1.trans
    ((lt_add_one _).le.trans (add_one_le_exp _)), fun i => ?_⟩
  change exp _ / (exp g * exp (t i)) = _
  field_simp

end OAI.NumberTheory.Beal.NeutralSubstitution
