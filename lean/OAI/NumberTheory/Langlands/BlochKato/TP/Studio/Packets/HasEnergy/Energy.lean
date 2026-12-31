module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTrim

/-!
# Packet energy interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Packets

/-- Properties needed of energy on seams, balanced convention. -/
structure HasEnergy (P : Packets G) (e : Seam G → ℝ) : Prop where
  nonneg (p) : 0 ≤ e p
  smul (r : ℝ) (p) : e (r • p) = r^2 * e p
  flip (p : Seam G) : e p.flip = e p
  congr {p q : Seam G} : p - q ∈ P.null → e p = e q
  bound (K : OpenNormalSubgroup G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Seam G, p.Level K → e p ≤ C * p.size (1/4) 1 ^ 2

namespace HasEnergy

variable {P : Packets G} {e : Seam G → ℝ} (he : P.HasEnergy e)
include he

theorem zero : e 0 = 0 := by simpa using he.smul 0 0

theorem eq_zero {p} (hp : p ∈ P.null) : e p = 0 :=
  (he.congr (by simpa : p - 0 ∈ P.null)).trans he.zero

theorem trim_error (p : Seam G) :
    Tendsto (fun T => e (p.trim T - p)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := p.exists_level
  obtain ⟨C, _, H⟩ := he.bound K
  apply squeeze_zero (fun _ => he.nonneg _) (fun T => H _ ((hK.trim T).sub hK))
  simpa using ((p.size_trim_tendsto (show (1:ℝ)/4 < 4 by norm_num) 1).pow 2).const_mul C

theorem trim_null {p} (hp : p ∈ P.null) :
    Tendsto (fun T => e (p.trim T)) atTop (𝓝 0) := by
  apply (he.trim_error p).congr
  intro T
  exact (he.congr (by simpa : p.trim T - (p.trim T - p) ∈ P.null)).symm

end HasEnergy
end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
