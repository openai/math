module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectralCounts

/-!
# Fitting settings and basin structure

Paper V Lemma 7.6 and Theorem 7.7. See the Paper V profile API for
the characterization of tracking triples as actual singularities with
unique site and pose.
-/

open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Filter Set Topology Function

/-! ### Analytic submersions

For subsets of Banach spaces. We give the **chart** meaning of a
submersion: here, the map is analytic into ambient space and has
surjective derivative in analytic coordinates on the target. -/

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Inverse analytic germs (using ambient extensions). In particular,
with `t = univ` this describes analytic coordinates for `s` at `x`. -/
structure GermIso (s : Set X) (t : Set Y) (f : X → Y) (g : Y → X) (x : X) : Prop where
  mem : x ∈ s
  analytic : AnalyticAt ℝ f x
  analytic_inv : AnalyticAt ℝ g (f x)
  left : ∀ᶠ z in 𝓝 x, z ∈ s → f z ∈ t ∧ g (f z) = z
  right : ∀ᶠ z in 𝓝 (f x), z ∈ t → g z ∈ s ∧ f (g z) = z

/-- Analytic submersion into an embedded manifold of dimension `n`. -/
structure SubmersiveAt (n : ℕ) (t : Set Y) (f : X → Y) (x : X) : Prop where
  analytic : AnalyticAt ℝ f x
  lands : ∀ᶠ z in 𝓝 x, f z ∈ t
  chart :
    ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : FiniteDimensional ℝ Z) (c : Y → Z) (d : Z → Y),
        Module.finrank ℝ Z = n ∧ GermIso t univ c d (f x) ∧
          Surjective (fderiv ℝ (c ∘ f) x)

/-- Real analytic submanifold of codimension `n`: at each point there
are local analytic coordinates on the ambient space in which the subset
is cut out by `n` independent continuous linear equations. -/
def IsAnalyticCodim (n : ℕ) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
    (_ : FiniteDimensional ℝ Z) (L : X →L[ℝ] Z) (c d : X → X),
      Module.finrank ℝ Z = n ∧ Surjective L ∧
        c x = 0 ∧ GermIso univ univ c d x ∧
          ∀ᶠ z in 𝓝 x, z ∈ s ↔ L (c z) = 0

end

/-! ### Statements -/

/-- Uniform tracking *and* envelope over the whole lifespan. -/
structure TracksBounded (B : ℝ) (f : E) (a : Settings) : Prop extends TracksWith B f a where
  envelope : ∀ t ∈ Ico 0 a.1, ∀ x, ‖(S t f).bcf x‖ ≤
    B * (1 + 1 / (Real.sqrt (a.1 - t) + ‖x - a.2.1‖))

class BasinTheory : Prop where
  /-- Lemma 7.6. -/
  fit {P : ProfileClass} (h : P.Stable) {L : Set Settings}
      (hc : IsCompact L) (hs : L ⊆ P.settings) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ B : ℝ, ∀ a ∈ L, ∀ f ∈ Metric.ball (slice a) δ,
      f ∈ P.basinE ∧ TracksWith B f (settingsMap f) ∧ settingsError (settingsMap f) a < ε ∧
        SubmersiveAt (4 + P.b) P.settings settingsMap f

  /-- Lipschitz bound on small balls about poses, for Corollary 7.9. -/
  fit_lipschitz {P : ProfileClass} (h : P.Stable) :
    ∃ δ > 0, ∃ C > 0, ∀ y ∈ P.poses, Metric.ball y δ ⊆ P.basinE ∧
      ∀ f ∈ Metric.ball y δ, ∀ g ∈ Metric.ball y δ,
        settingsError (settingsMap f) (settingsMap g) ≤ C * dist f g

  /- Theorem 7.7 -/

  /-- Realization of arbitrary settings by smooth compactly supported launches. -/
  realize (P : ProfileClass) {a : Settings} (ha : a ∈ P.settings) :
    ∃ f ∈ P.basin, H.IsTest f ∧ settingsMap (incl f) = a
  basin_nonempty (P : ProfileClass) : P.basin.Nonempty
  basin_meagre {P : ProfileClass} (h : ¬ P.Stable) : IsMeagre P.basin

  isOpen_basinE {P : ProfileClass} (h : P.Stable) : IsOpen P.basinE
  isOpen_basin {P : ProfileClass} (h : P.Stable) : IsOpen P.basin
  analytic_settings {P : ProfileClass} (h : P.Stable) {f : E} (hf : f ∈ P.basinE) :
    AnalyticAt ℝ settingsMap f
  basin_submersion {P : ProfileClass} (h : P.Stable) {f : H} (hf : f ∈ P.basin) :
    SubmersiveAt (4 + P.b) P.settings (settingsMap ∘ incl) f
  basin_fiber {P : ProfileClass} (h : P.Stable) (a : Settings) :
    IsAnalyticCodim (4 + P.b) {f ∈ P.basin | settingsMap (incl f) = a}

  /-- Uniform estimates near compact subsets of any of the open basins
  (or even of their union). -/
  compact_uniform {K : Set H} (hc : IsCompact K)
      (hs : ∀ f ∈ K, ∃ P : ProfileClass, P.Stable ∧ f ∈ P.basin) :
    ∃ B ≥ 1, ∀ᶠ f in 𝓝ˢ K, TracksBounded B (incl f) (settingsMap (incl f))

  /-- One-visit characterization (also for the basin in H via inclusion);
  isolation with the same radius. -/
  visit {P : ProfileClass} (h : P.Stable) :
    ∃ δ > 0,
      (∀ f, f ∈ P.basinE ↔ ∃ t ≥ (0 : ℝ), (t : EReal) < life f ∧
        ∃ z, ∃ r > 0, Metric.infDist (restart t z r f) P.poses < δ) ∧
      ∀ (Q : ProfileClass), ∀ y ∈ Q.poses, Metric.infDist y P.poses < δ → Q = P

  countable_stable : Set.Countable {P : ProfileClass | P.Stable}

namespace BasinTheory

theorem basin_uniform [BasinTheory] {P : ProfileClass} (h : P.Stable) {K : Set H}
    (hc : IsCompact K) (hs : K ⊆ P.basin) :
  ∃ U : Set H, IsOpen U ∧ K ⊆ U ∧ U ⊆ P.basin ∧
    ∃ B : ℝ, ∀ f ∈ U, TracksBounded B (incl f) (settingsMap (incl f)) := by
  obtain ⟨B, -, hb⟩ := compact_uniform hc (fun _ hf => ⟨P, h, hs hf⟩)
  obtain ⟨U, ho, hu, hv⟩ := mem_nhdsSet_iff_exists.mp hb
  exact ⟨U ∩ P.basin, ho.inter (isOpen_basin h), subset_inter hu hs,
    inter_subset_right, B, fun _ hf => hv hf.1⟩

end BasinTheory
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
