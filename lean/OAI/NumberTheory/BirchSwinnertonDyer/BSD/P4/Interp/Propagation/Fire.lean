module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Venue

/-!
Fire: intrinsic propagation on a venue in a power line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic PowerSeries
open BasisRatio Metric
open Real (exp)
namespace Propagation
open Scene
variable {T : Tower} {S U : DivTable T} {C : Scene T}
  {σ : Emb} {n : ℕ+} {d : ℕ} {M : C.Mark S} {N : C.Mark U}

/-- Approximate zero to a prescribed order. -/
def Sound (s : Set ℂ) (r : ℕ) (D : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ e, AnalyticOnNhd ℂ e s ∧ (∀ x ∈ s, ‖e x‖ ≤ D) ∧
    ↑r ≤ (taylor 0 (f - e)).order


structure Form (C : Scene T) (S : DivTable T) (d : ℕ) where
  f : C.D → ℂ
  t : C.D → ℂ
  glue (y) (h : On T.refLow (C.foot y)) (h' : On S.low (C.foot y)) :
    t y = ratio T.refLow S.low (C.foot y) ^ d * f y

namespace Form

@[simp] lemma foot_act (C : Scene T) (l) (y) : C.foot (C.act l y) = C.foot y := congrArg (T.j.app C.τ) (C.π_act l y)

structure Local (φ : Form C S d) (R : ℝ) : Prop where
  anf {p s} (hp : IsPlot C.π p s) : ∀ z ∈ s, p z ∈ C.explore R →
    On S.low (C.foot (p z)) → AnalyticAt ℂ (φ.f ∘ p) z
  ant {p s} (hp : IsPlot C.π p s) : ∀ z ∈ s, p z ∈ C.explore R →
    On T.refLow (C.foot (p z)) → AnalyticAt ℂ (φ.t ∘ p) z

/-- Discrepancy with multiplier g. -/
def error (φ ψ : Form C S d) (g : C.D → ℂ) : Form C S d where
  f x := ψ.f x - g x * φ.f x
  t x := ψ.t x - g x * φ.t x
  glue y hr hs := by rw [φ.glue y hr hs, ψ.glue y hr hs]; ring


structure Ready (φ : Form C S d) (D : Stadium M) (m : ℕ) (R B E : ℝ) : Prop where
  regular : φ.Local R
  bound : ∀ y ∈ C.explore R, C.foot y ∈ D.safe → ‖φ.f y‖ ≤ exp B
  tests : ∀ l : C.Word, l.length ≤ R → ∀ a : S.I,
    Sound M.disk (S.mult a * (d+m)) (exp E) (φ.t ∘ C.act l ∘ M.d a)

end Form

def Lens (D : Stadium M) (K : ℝ) : Prop :=
  ∀ {d m : ℕ} {B E J : ℝ}, 1 ≤ J → K ≤ m → m ≤ d →
  ∀ (φ : Form C S d), φ.Ready D m (K*J^2) B E →
    ∀ x ∈ C.core, On T.refLow (C.foot x) →
      ‖φ.t x‖ ≤ exp (max (B - 10*J*m) E + K*d) *
        spanFS (ratio T.refLow S.low (C.foot x))^d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
