module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Sampling
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Comparison

/-!
# Scalar part of the measurement laws
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

/-- Conclusions on a single segment.
The quantifiers include the actual records of elapsed times `E`, `Δ`:
the geometric part gives the estimates `MarkScale`, `ClockScale` for them. -/
structure OnSegment (γ a : ℝ) (B : ℕ → ℝ) (peak : ℝ → ℝ) : Prop where
  emitter (E) : MarkScale γ E → Tendsto (exponent E) atTop (𝓝 γ)
  peak_bounds : InBounds (fun d => peak d / d)
  peak_acc : acc (fun d => peak d / d) = (a / ·) '' acc (fun n => B n / n)
  clock_bounds (Δ) : ClockScale a B Δ → InBounds (exponent Δ)
  same_limits (Δ) : ClockScale a B Δ → acc (exponent Δ) = acc (fun d => peak d / d)

structure Parameters where
  γ : ℝ
  r : ℝ
  σ : ℝ
  profile : Profile

/-- Both errors are little-oh of the square root, on one Brownian path for all measurements. -/
def Tracks (r σ a : ℝ) (B : ℕ → ℝ) (peak : ℝ → ℝ) (w : WPath) : Prop :=
  Tendsto (fun d => (peak d - (r * d + σ * w.val d)) / √d) atTop (𝓝 0) ∧
  ∀ Δ, ClockScale a B Δ → Tendsto
    (fun x => (Real.log (1 / Δ (Real.exp x)) -
        (x / r - (σ / r) * w.val (x / r))) / √x)
    atTop (𝓝 0)

/-- Conclusions for one disk (complementary coordinate held fixed).
The cluster-set formulation includes convergence: with the segment bounds,
cluster set equal to singleton iff convergence. -/
structure OnDisk (p : Parameters) (D : Set Plane) (a : ℝ)
    (B : Plane → ℕ → ℝ) (peak : Plane → ℝ → ℝ) : Prop where
  positive : 0 < p.profile.lo
  good : p.profile.Good p.r
  σ_pos : 0 < p.σ
  typical : ∀ᵐ y ∂volume, y ∈ D → acc (fun d => peak y d / d) = {p.r}
  spectrum : p.profile.Spectrum D fun y => acc (fun d => peak y d / d)
  exceptional : Broad D fun y => ¬ (acc (fun d => peak y d / d)).Subsingleton
  asip : UnderArea D fun y w => Tracks p.r p.σ a (B y) (peak y) w

lemma InBounds.tendsto_iff {g : ℝ → ℝ} (h : InBounds g) (r : ℝ) :
    Tendsto g atTop (𝓝 r) ↔ acc g = {r} := by
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · intro hr
    refine ⟨hr.mapClusterPt, fun x hx => ?_⟩
    obtain ⟨_, la, lb⟩ := mapClusterPt_iff_ultrafilter.mp hx
    exact tendsto_nhds_unique lb (hr.mono_left la)
  · rintro ⟨-, hh⟩
    obtain ⟨a, -, b, hb⟩ := h
    exact isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hb fun x _ => hh x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
