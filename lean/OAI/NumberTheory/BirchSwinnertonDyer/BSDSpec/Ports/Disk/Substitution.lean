module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Evaluates
public import Mathlib.Analysis.Analytic.Order

/-!
# Conventions: exponential means, holomorphic substitution
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal

open MeasureTheory TopologicalSpace

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

namespace Disk

def ExpMean (f : ℂ → ℝ) (p : ℂ) (L : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q →
    (∀ᶠ r in 𝓝[>] 0, IntegrableOn (fun z => Real.exp (q * |f z - L|) - 1) (Metric.ball p r)) ∧
    Tendsto (fun r => (∫ z in Metric.ball p r, Real.exp (q * |f z - L|) - 1) / (Real.pi * r^2))
      (𝓝[>] 0) (𝓝 0)

/-! ### Substitution and germ conventions -/

/-- Multiplicity count, including boundary. The theorem includes
finiteness assertions (to avoid ambiguity around `finsum` etc.). -/
def countZeros (g : ℂ → ℂ) (d : Closed) (w : ℂ) : ℝ :=
  ∑ᶠ z ∈ d.set, (analyticOrderNatAt (fun y => g y - w) z : ℝ)

/-- Substitution: nonconstant holomorphic on connected neighborhood. -/
structure Substitution (d : Closed) (U : Opens ℂ) (g : ℂ → ℂ) : Prop where
  contains : d.set ⊆ U
  conn : IsConnected (U : Set ℂ)
  hol : AnalyticOnNhd ℂ g U
  varies : ∃ x ∈ U, ∃ y ∈ U, g x ≠ g y

structure Counts (d : Closed) (U : Opens ℂ) (g : ℂ → ℂ) (μ : Mass) : Prop where
  finite (w) : {z ∈ d.set | g z = w}.Finite
  finite_order (w) (z) (hz : z ∈ d.set) :
    analyticOrderAt (fun y => g y - w) z ≠ ⊤
  integrable_pos : Integrable (countZeros g d) μ.pos
  integrable_neg : Integrable (countZeros g d) μ.neg
  image : Set.InjOn g (U : Set ℂ) → μ.integral (countZeros g d) = μ.val (g '' d.set)

variable {d : Closed} {i : Index} {W : Lens L i} {C : Canvas B}

/-- Chart disk contains d strictly in its interior. -/
def Chart.plate (p : Chart d) : Closed := ⟨d.c, p.r, p.pos.le⟩

/-- Action on representatives, in chart coordinates. -/
def advance {X Y : C.C} {p : Chart d} {U : W.R.S.T}
    (a : ℕ → (C.base X ⟶ C.base Y)) (x : Word C W p X U) : Word C W p Y U :=
  fun n j => ∑ k : Fin (size p n),
    if k ≤ j then readout L (B.draw.map (a (j.val-k.val))) (x n k) else 0

def Water.ActsAt (H : Water C W) (p : Chart d) {X Y : C.C}
    (a : ℕ → (C.base X ⟶ C.base Y))
    (f : (H.O d).obj X ⟶ (H.O d).obj Y) : Prop :=
  ∀ U (x : Word C W p X U) (hx : Rate 0 x),
    Loc W fun _ b =>
      ∃ h, H.put (pull b (advance a x)) h =
        res W.R b (readout W.R f (H.put x hx))

/-- Coefficients given for all centers/radii; on chart p use
the coefficients for its disk (already in unit coordinates). -/
def here (p : Chart d) {X Y : B.C}
    (a : Closed → ℕ → (X ⟶ Y)) : ℕ → (X ⟶ Y) :=
  a p.plate

/-- With holomorphic substitution: Taylor in chart coordinates.
Uses the given coefficients at g(center), radius one. -/
def after (p : Chart d) (g : ℂ → ℂ) {X Y : B.C}
    (a : Closed → ℕ → (X ⟶ Y)) (n : ℕ) : X ⟶ Y :=
  (p.r : ℂ)^n • ∑ k ∈ Finset.range (n+1),
    (iteratedDeriv n (fun z => (g z - g d.c)^k) d.c / n.factorial) •
      a ⟨g d.c, 1, zero_le_one⟩ k

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
