module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Setup
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Impl

/-!
# Holomorphic horizontal variation of the filtration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


open _root_.Topology Topology Filter
open scoped BSD.Common.Analytic

variable {U : Set ℂ}

namespace GM

theorem swings_line_disk (hU : IsOpen U) [ContractibleSpace U]
    (L : Line U) (X : QP L.R) (h : X.Proj) :
    Swings X L.σ := by
  exact swings_disk_impl hU L X h

theorem swings_line (hU : IsOpen U)
    (L : Line U) (X : QP L.R) (h : X.Proj) :
    Swings X L.σ := by
  apply swings_open
  intro z
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU z z.property
  have : ContractibleSpace (Metric.ball z.val r) :=
    (convex_ball _ _).contractibleSpace ⟨_,Metric.mem_ball_self hr⟩
  exact ⟨_, Metric.mem_ball_self hr, Metric.isOpen_ball, hs,
    swings_line_disk Metric.isOpen_ball (L.smaller hs) X h⟩

end GM
open GM

variable {R : Type} [CommRing R] {σ : Param R U} {X : QP R}

/-- Existence of analytic extensions respecting the filtration; transversal
derivative (i.e. it loses at most one step). Stated with values in a fixed
space via any parallel map. In particular one can use parallel coordinates,
locally, or pass to a projector on cohomology. -/
theorem QP.Proj.gm (h : X.Proj) (hU : IsOpen U) (ha : σ.OnLine)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : ∀ z : U, X.B (σ z) ℂ →ₗ[ℂ] V)
    (hl : ∀ (a b : U) (q : Path a b) (x), L b (X.motion σ ℂ q x) = L a x)
    (z : U) (p : ℤ) :
    ∀ v ∈ L z '' ((X.scene (σ z)).step p),
      ∃ f : ℂ → V, f z = v ∧ AnalyticAt ℂ f (z : ℂ) ∧
        (∀ᶠ w : U in 𝓝 z, f w ∈ L w '' ((X.scene (σ w)).step p)) ∧
        deriv f (z : ℂ) ∈ L z '' ((X.scene (σ z)).step (p-1)) := by
  have H : Swings X σ := by
    obtain ⟨D,a,he⟩ := ha
    rw [← swings_reset, ← (D.σ.pre a).reset_eq he, swings_reset, swings_pre]
    exact swings_line hU D (X.bc a) (h.bc a)
  exact (swings_iff X σ).mp H L hl z p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
