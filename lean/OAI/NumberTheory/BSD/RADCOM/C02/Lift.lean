module
public import OAI.NumberTheory.HeckeWeil.EN.Host
public import OAI.NumberTheory.HeckeWeil.G.Gaussian

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G

variable {s : Scale} {P : Type} {ν : P → ℝ}

/-- A common Gaussian lift of the entropy geometry `S` into stage `T`. -/
structure GaussianLift (S : Sys s ν) (T : Stage ν) extends Hosting S T where
  /-- Exact heights. -/
  height_eq {A} (x : S.G A) : T.h (gen x) = S.h x
  normal {A} (x : S.G A) : Normal (gen x)

  /-- Roots, simultaneously for all generic entropy points of each register. -/
  refines (A : Reg s) (n : ℕ) (hn : 0 < n) :
    ∃ (B : T.F) (g : powReg B n ⟶ᵍ r A),
      ∀ x : S.G A, ∃ y : T.X B, Normal y ∧ g ▷ᵍ powPt y n = gen x
  /-- Augmented-cost minimizers agree. -/
  hn {A} (μ : P → ℝ) (hμ : 0 ≤ μ) (hμ' : μ ≤ ν)
      (V : Finset P) (z : ∀ v, S.L v A) (x : S.G A) :
    gen (hn (aug μ S.R S.h V z x)) =
      hn (aug μ T.R T.h V (fun v => loc v (z v)) (gen x))

end OAI.NumberTheory.BSD.RADCOM.C02
