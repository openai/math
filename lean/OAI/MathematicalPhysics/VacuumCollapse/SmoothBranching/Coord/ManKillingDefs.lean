module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Killing witnesses

We test on open sets. Vanishing symmetric covariant gradient of the covector
and vanishing metric Lie derivative along the raised vector give the two
equivalent presentations of the Killing equation used below. We also test a
stronger witness condition ruling out infinitesimal homotheties; this is
useful towards excluding conformal Killing fields on a Ricci-flat region.

See `KillingAPI` for propagation and witness transfer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Twice the symmetrized covariant derivative of a covector field. -/
def symgrad (g : V 4 → Mat 4 4) (X : V 4 → V 4) (x : V 4) : Mat 4 4 :=
  Matrix.of fun i j => pd i X x j + pd j X x i - 2 * ∑ k, christ g x k i j * X x k

/-- Lie derivative of a covariant two-tensor along a vector field. -/
def lieDeriv (X : V 4 → V 4) (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  fderiv ℝ g x (X x) + ((jacmat X x)ᵀ * g x + g x * jacmat X x)

/-- Test that the only solution (a covector field) is zero. The flag
controls whether to rule out all infinitesimal homotheties or just
Killing fields. -/
def NoSymmetry (hom : Bool) (g : V 4 → Mat 4 4) (U : Set (V 4)) : Prop :=
  ∀ X c, (hom = false → c = (0 : ℝ)) →
    (∀ x ∈ U, ContDiffAt ℝ 2 X x) →
    Set.EqOn (symgrad g X) (c • g) U → Set.EqOn X 0 U

/-- There are no nonzero Killing fields. -/
abbrev NoKilling := NoSymmetry false

/-- There are no nonzero infinitesimal homotheties, including Killing fields. -/
abbrev NoHomothety := NoSymmetry true

variable {hom : Bool} {U U' : Set (V 4)} {g h : V 4 → Mat 4 4}
    {x : V 4} {X : V 4 → V 4} {c : ℝ}

lemma NoSymmetry.noKilling (h : NoSymmetry hom g U) : NoKilling g U :=
  fun X c hc => h X c (fun _ => hc rfl)

lemma noKilling_iff : NoKilling g U ↔
    ∀ X, (∀ x ∈ U, ContDiffAt ℝ 2 X x) → Set.EqOn (symgrad g X) 0 U → Set.EqOn X 0 U := by
  constructor
  · intro h X hX he
    exact h X 0 (fun _ => rfl) hX (by rwa [zero_smul])
  · intro h X c hc hX he
    rw [hc rfl, zero_smul] at he
    exact h X hX he

lemma noHomothety_iff : NoHomothety g U ↔
    ∀ X (c : ℝ), (∀ x ∈ U, ContDiffAt ℝ 2 X x) →
      Set.EqOn (symgrad g X) (c • g) U → Set.EqOn X 0 U :=
  ⟨fun h X c => h X c (by simp), fun h X c _ => h X c⟩

class KillingAPI : Prop where
  lieDeriv_eq_symgrad {g : V 4 → Mat 4 4} {X : V 4 → V 4} {x : V 4}
    (hg : IsMetricAt 1 g x) (hX : DifferentiableAt ℝ X x) :
    lieDeriv X g x = symgrad g (fun y => g y *ᵥ X y) x
  symgrad_eq_lieDeriv {g : V 4 → Mat 4 4} {X : V 4 → V 4} {x : V 4}
    (hg : IsMetricAt 1 g x) (hX : DifferentiableAt ℝ X x) :
    symgrad g X x = lieDeriv (fun y => (g y)⁻¹ *ᵥ X y) g x
  propagate {g : V 4 → Mat 4 4} {X : V 4 → V 4} {U : Set (V 4)} {c : ℝ} {x : V 4}
    (ho : IsOpen U) (hc : IsPreconnected U) (hg : ∀ x ∈ U, IsMetricAt 2 g x)
    (hX : ∀ x ∈ U, ContDiffAt ℝ 2 X x) (he : Set.EqOn (symgrad g X) (c • g) U)
    (hx : x ∈ U) (hx0 : X x = 0) (hx1 : fderiv ℝ X x = 0) : Set.EqOn X 0 U
  boot {g : V 4 → Mat 4 4} {X : V 4 → V 4} {c : ℝ} {x : V 4} {n : ℕ}
    (hg : IsMetricAt n g x) (hX : ContDiffAt ℝ 2 X x)
    (he : symgrad g X =ᶠ[𝓝 x] c • g) : ContDiffAt ℝ n X x
  transfer {hom : Bool} {g h : V 4 → Mat 4 4} {U U' : Set (V 4)} (w : NoSymmetry hom g U)
    (ho : IsOpen U) (hne : U.Nonempty) (ho' : IsOpen U') (hc : IsPreconnected U')
    (hh : ∀ x ∈ U', IsMetricAt 2 h x)
    (f : V 4 → V 4) (hf : Set.MapsTo f U U')
    (hf3 : ∀ x ∈ U, ContDiffAt ℝ 3 f x) (hfj : ∀ x ∈ U, (jacmat f x).det ≠ 0)
    {b : ℝ} (hb : b ≠ 0) (he : Set.EqOn g (b • pullback f h) U) : NoSymmetry hom h U'
  inset_ball {hom : Bool} {g : V 4 → Mat 4 4} {x : V 4} {r : ℝ}
    (w : NoSymmetry hom g (Metric.ball x r)) (h : 0 < r)
    (hg : ∀ z ∈ Metric.ball x r, IsMetricAt 2 g z) :
    ∃ s ∈ Set.Ioo 0 r, NoSymmetry hom g (Metric.ball x s)
  vector_iff {hom : Bool} {g : V 4 → Mat 4 4} {U : Set (V 4)}
    (hg : ∀ x ∈ U, IsMetricAt 2 g x) :
    NoSymmetry hom g U ↔ ∀ X c, (hom = false → c = (0 : ℝ)) →
      (∀ x ∈ U, ContDiffAt ℝ 2 X x) →
      Set.EqOn (lieDeriv X g) (c • g) U → Set.EqOn X 0 U
  infinitesimalRicci {g : V 4 → Mat 4 4} {X : V 4 → V 4} {x : V 4}
    (hg : IsMetricAt 4 g x) (hX : ContDiffAt ℝ 4 X x) :
    HasDerivAt (fun t : ℝ => ricci (g + t • lieDeriv X g) x) (lieDeriv X (ricci g) x) 0

namespace IsMetricAt
export KillingAPI (lieDeriv_eq_symgrad symgrad_eq_lieDeriv)
end IsMetricAt

namespace NoSymmetry
export KillingAPI (transfer inset_ball)

lemma larger [KillingAPI] (w : NoSymmetry hom g U) (ho : IsOpen U) (hne : U.Nonempty)
    (ho' : IsOpen U') (hc : IsPreconnected U') (hg : ∀ x ∈ U', IsMetricAt 2 g x)
    (h : U ⊆ U') : NoSymmetry hom g U' := by
  intro X c h0 hX he
  have hh : Set.EqOn X 0 U := w X c h0 (fun x hx => hX x (h hx)) (he.mono h)
  obtain ⟨x, hx⟩ := hne
  have heq : X =ᶠ[𝓝 x] 0 := hh.eventuallyEq_of_mem (ho.mem_nhds hx)
  refine KillingAPI.propagate ho' hc hg hX he (h hx) (hh hx) ?_
  rw [heq.fderiv_eq]
  simp

end NoSymmetry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord
