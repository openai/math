module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spectrum

/-!
# From Fuse to a rink
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura

open ED Y Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}

private lemma enough (n : ℕ) : 2 ≤ mg n := by
  have hr := le_roof n
  have hf : 2 ≤ (roof n).factorial :=
    le_trans (by omega : 2 ≤ roof n) (Nat.self_le_factorial _)
  unfold mg dg
  change 1 < _
  exact one_lt_pow₀ (one_lt_pow₀ hf (by omega)) (by omega)

lemma StageLights.rink (h : A.StageLights R) (f : Y.Fuse A.D A.dye χ R)
    {z : ℕ} (hz : A.b z = 1) : ∃ r : A.Rink R χ, r.z = z := by
  obtain ⟨sm, oil, k, run⟩ := f
  choose play laws using fun n => run z hz _ (enough n)
  exact ⟨⟨z, h.lampOf sm oil, k, play, laws⟩, rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
