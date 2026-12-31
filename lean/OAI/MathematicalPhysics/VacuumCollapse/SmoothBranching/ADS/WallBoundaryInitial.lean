module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCharges

/-!
# Reflecting initial data

Contracts for the reflecting initial data space and greatest developments.
In particular any smooth marked slice gives admissible data; every
admissible datum has a greatest development. The projection from compatible
(actual-germ) representatives is an open map in jet topology. We also record
compatibility of charges, and stress estimates for use on early slabs.
Cf. ADf1–3, ADb4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Elementwise

class InitialAPI : Prop where
  admissible {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} :
    W.Slice U σ → W.Local ∞ U → (W.data σ).Admissible

  mg {d : IData} :
    d.Admissible →
    ∃ (M : Mfd 4) (W : Wall M), ∃ U σ, Reg M ∞ ∧ W.MG U σ ∧ W.data σ = d

  open_ball {a : Rep} (ha : a.Germ) (j : ℕ) (r : ℝ) :
    IData.Open {d | ∃ b : Rep, b.Germ ∧ b.data = d ∧ Rep.size (b - a) j < r}

  charges {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} :
    W.Slice U σ → W.Good ∞ U → (W.data σ).charges = ADS.charges (W.stress U) 0

  charges_germ {a : Rep} :
    a.Germ → a.data.charges = ADS.charges a.stress 0

  stress_lip (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {a b : Rep} {D E : Set (V 4)}, a.wall.Good ∞ D → b.wall.Good ∞ E →
        ∀ q : cyl, cylMap q ∈ D → cylMap q ∈ E →
        jnorm (k+10) (a - bg) (cylMap q) ≤ δ →
        jnorm (k+10) (b - bg) (cylMap q) ≤ δ →
        stressSize k (a.stress - b.stress) q ≤ C * jnorm (k+10) (a - b) (cylMap q)

  stress_bg : Rep.stress bg = 0

  bg_germ : Rep.Germ bg

namespace IData
export InitialAPI (open_ball)
namespace Admissible
export InitialAPI (mg)
end Admissible
end IData

namespace Wall.Slice
export InitialAPI (admissible charges)
end Wall.Slice

namespace Rep
export InitialAPI (stress_lip)
alias Germ.charges := InitialAPI.charges_germ
end Rep

export InitialAPI (stress_bg bg_germ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
