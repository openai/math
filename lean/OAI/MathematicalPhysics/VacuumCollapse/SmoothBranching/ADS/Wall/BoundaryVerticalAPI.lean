module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre

/-!
# Continuing a common part in the marked reflecting problem

Two ingredients of greatest development:

* `AdhereAPI`: adhesion along a slice, including at the timelike boundary,
  given matching physical data and marking
* `VerticalAPI`: continuation at a putative bad pair in the
  common-development argument, local version

Cf. proof of "greatest reflecting development" in ABV §15.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

class AdhereAPI : Prop where
  /-- Given matching spacelike sections to the wall, obtain an isometry
  extending the match. Applies also to partial sections, asked to match
  with margin in the disk. -/
  adherePart {M N : Mfd 4} {W : Wall M} {X : Wall N}
      {σ : V 3 → M} {τ : V 3 → N} {B S : Set (V 3)}
      (hσ : W.Section ∞ B σ) (hτ : X.Section ∞ B τ)
      (toFace : ∀ θ : sph 2, θ.val ∈ B → W.Ω (σ θ.val) = 0)
      (toFace' : ∀ θ : sph 2, θ.val ∈ B → X.Ω (τ θ.val) = 0)
      (first : EqOn (W.data σ).h (X.data τ).h B)
      (second : EqOn (W.data σ).k (X.data τ).k B)
      (mark : ∀ θ : sph 2, θ.val ∈ B → W.rim σ θ = X.rim τ θ)
      (subset_disk : B ⊆ disk)
      (compact : IsCompact S) (sub : S ⊆ B)
      (margin : ∀ z ∈ S, B ∈ 𝓝[disk] z) :
      ∃ f, W.Copy X ∞ (σ '' S) f ∧
        ∀ z ∈ S, f ∘ σ =ᶠ[𝓝[disk] z] τ

namespace Section
export AdhereAPI (adherePart)
end Section

theorem Span.adhere [AdhereAPI] {M N : Mfd 4} {W : Wall M} {X : Wall N}
    {σ : V 3 → M} {τ : V 3 → N} (hσ : W.Span σ) (hτ : X.Span τ)
    (data : W.data σ = X.data τ) (mark : W.rim σ = X.rim τ) :
    ∃ f, W.Copy X ∞ (σ '' disk) f ∧ EqOn (f ∘ σ) τ disk := by
  obtain ⟨f, hf, he⟩ := hσ.adherePart hτ.toSection
    (fun θ _ => hσ.toFace θ) (fun θ _ => hτ.toFace θ)
    (by rw [data]; exact fun _ _ => rfl) (by rw [data]; exact fun _ _ => rfl)
    (by rw [mark]; exact fun _ _ => rfl)
    Subset.rfl hσ.compact Subset.rfl (fun _ _ => self_mem_nhdsWithin)
  exact ⟨f, hf, fun z hz => (he z hz).self_of_nhdsWithin hz⟩

class VerticalAPI : Prop where
  /-- Suppose all strict predecessors near x are common, tending
  to y under the identification, and locally the common parts
  are past sets. Continue the identification to a neighborhood.
  The sets P and Q serve only to localize the assumptions. -/
  vertical {M N : Mfd 4} {W : Wall M} {X : Wall N} {U D P : Set M} {V Q : Set N}
      {x : M} {y : N} {f : M → N}
      (hw : W.Local ∞ U) (hv : X.Local ∞ V)
      (hd : RelOpen D U) (hf : W.Emb X ∞ D V f)
      (hx : x ∈ U) (hy : y ∈ V)
      (hp : P ∈ 𝓝[U] x) (hq : Q ∈ 𝓝[V] y)
      (past : W.h.PastSet P D) (past' : X.h.PastSet Q (f '' D))
      (strict : {z | W.h.Causal P z x ∧ z ≠ x} ⊆ D)
      (lim : Tendsto f (𝓝[{z | W.h.Causal P z x ∧ z ≠ x}] x) (𝓝 y)) :
      ∃ S g, x ∈ S ∧ RelOpen S U ∧ W.Emb X ∞ S V g ∧
        g x = y ∧ EqOn g f (S ∩ D) ∧ ∀ z ∈ S, (g z ∈ f '' D ↔ z ∈ D)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
