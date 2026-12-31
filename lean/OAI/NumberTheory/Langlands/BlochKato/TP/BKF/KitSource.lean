module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing
public import OAI.NumberTheory.Langlands.PeriodOps
public import OAI.NumberTheory.Langlands.LocalConditions

/-!
## Existence of BKF kit for FIN

`Source` is the end-user Prop, for an extension wing with reads and
transport. It is specified at the universe of test rings to be used.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u

open Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def Realizes (ρ : Gp p →* Matrix ι ι ℤ_[p]) (X : FRep ℚ_[p] (Gp p))
    (b : Module.Basis ι ℚ_[p] X) : Prop :=
  ∀ g, LinearMap.toMatrix b b (X.ρ g) = (ρ g).map (algebraMap ℤ_[p] ℚ_[p])

variable [PeriodRings]

def Kit.Wing.Relevant {K : Kit p ι} (W : K.Wing) : Prop :=
  ∀ (X : FRep ℚ_[p] (Gp p)) (b : Module.Basis ι ℚ_[p] X), Realizes K.ρ X b →
    X.DCrisFixed (.id _) = ⊥ →
    ∃ e : (K.Pos → ℚ_[p]) →ₗ[ℚ_[p]] X.Z1,
      (∀ t g, b.equivFun (e t g) =
        ((W.cocycle g).map (algebraMap ℤ_[p] ℚ_[p])).mulVec t) ∧
      (∀ t, X.mkH1 (e t) ∈ X.pCondition (.id _) .e) ∧
      Function.Injective (X.mkH1.comp e)

structure Source : Prop where
  general {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
      (ρ : Gp p →* Matrix ι ι ℤ_[p]) (X : FRep ℚ_[p] (Gp p))
      (b : Module.Basis ι ℚ_[p] X) :
    Realizes ρ X b → X.DRAdmissible (.id _) →
    ∃ wt : ι → ℤ, ∀ n w : ℕ, n ≤ w → (∀ k, 0 ≤ wt k + n) → (∀ k, wt k + n ≤ w) →
      ∃ (K : Kit p ι) (W : K.Wing),
        K.ρ = ρ ∧ K.wt = wt ∧ K.n = n ∧ K.w = w ∧ W.Sound.{u} ∧ W.Relevant
  tate (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ (K : Kit p ι) (W : K.Wing), K.Tate ∧ W.Sound.{u} ∧ W.Relevant

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF

