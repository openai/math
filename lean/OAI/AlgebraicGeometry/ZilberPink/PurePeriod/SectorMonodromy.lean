module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCChart
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftLog
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftUpper
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixHol

/-!
# SectorMonodromy data

We package what we need from a tube at a point of a compactification.
Here b records the through coordinates, vanishing at x. We use
one extra dummy punctured disc, to also handle the non-through coordinates
while staying near a full corner.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}
variable [DecidableEq I]

/-- Sector data in through coordinates. -/
structure SectorMonodromy (C : SNCModel V) (z : C.T → I → ℂ) (b : Finset I) (x : C.T) where
  sncChart : C.SNCChart z b x
  t : TubeLift V (Option I)
  q : C.T → Option I → ℂ
  hol : HolAt q x
  r : ℝ
  pos : 0 < r
  scale (y) : ∀ i ∈ b, q y (some i) = z y i / r
  extra (j) : j ∉ some '' (b : Set I) → q x j ∈ Complex.slitPlane
  support (j) : t.N j ≠ 0 ↔ j ∈ some '' (b : Set I)
  u : C.T → Mat s.n
  hol_u : HolAt u x
  unit : IsUnit (u x)
  valid : ∀ᶠ y in 𝓝 x, ∀ w, qexp w = q y →
    High 0 w ∧ C.p (t.f w) = y ∧ s.F (t.f w) = push (shift t.N w * u y) (s.F s.o)
  upper : ∃ A : ℝ, ∃ k : ℕ, ∀ᶠ y in 𝓝 x, ∀ w, qexp w = q y → narrow w →
    s.radius (t.f w) ≤ A * (2 + ‖w‖)^k
  lower : ∃ D : ℝ, ∀ᶠ y in 𝓝 x, ∀ w, qexp w = q y →
    ∀ i ∈ b, ∀ h ∈ V.Γ, (w (some i)).im ≤ D * s.radius (h • t.f w)^2

namespace SectorMonodromy

variable (g : C.SectorMonodromy z b x)

lemma r_ne : (g.r : ℂ) ≠ 0 := by exact_mod_cast g.pos.ne'

lemma slit : ∀ᶠ y in 𝓝 x, ∀ j, j ∉ some '' (b : Set I) → g.q y j ∈ Complex.slitPlane := by
  simp only [eventually_all]
  exact fun j h => (g.hol.apply j).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds (g.extra j h))

lemma ne : ∀ᶠ d in C.above x, ∀ j, g.q (C.p d) j ≠ 0 := by
  filter_upwards [g.sncChart.away_above, (C.tendsto_above x).eventually g.slit] with d hd he j
  by_cases h : j ∈ some '' (b : Set I)
  · obtain ⟨i,hi,rfl⟩ := h
    rw [g.scale _ i hi]
    exact div_ne_zero (hd i hi) g.r_ne
  · exact Complex.slitPlane_ne_zero (he j h)

end SectorMonodromy
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
