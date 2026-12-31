module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI

/-!
# Additional lemmas for wall pieces

* `Wall.ClockAPI`: cutting a collar by a single clock at a section
* `Lor.TemporalAPI`: compact temporal criterion (also used in the bulk, no wall)
* `Wall.Down`, `Wall.DownAPI`: methods to show short predecessors stay inside
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

section
namespace ADS.Wall

open Set Filter
open scoped Topology ContDiff

class ClockAPI : Prop where
  /-- A clock along a whole section; with the order of the section. -/
  exists_clock {M : Mfd 4} {W : Wall M} {k B σ} :
    W.Section k B σ → ∃ t, (∀ z ∈ B, W.Clock σ z t) ∧ CdNear M line k t (σ '' B)
  collar_clock {M : Mfd 4} {g : Lor M} {k O} {B} {σ : V 3 → M} :
    g.Regular k O → 2 ≤ k → k ≤ ∞ →
    IsCompact B → CdNear (flat 3) M k σ B → MapsTo σ B O → InjOn σ B →
    (∀ z ∈ B, (g.first (flat 3) σ z).PosDef) →
    ∃ t, g.TemporalOn t (σ '' B) ∧ CdNear M line k t (σ '' B) ∧
      ∀ z ∈ B, ∀ᶠ y in 𝓝 z, t (σ y) = 0

  start_clock {P : Piece} {k B σ} :
    P.Foot k B σ → P.Ok k →
    ∃ t, P.W.h.TemporalOn t P.K ∧ CdNear P.M line k t P.K ∧
      (∀ z ∈ B, P.W.Clock σ z t) ∧ ∀ x ∈ P.K \ P.E, 0 < t x

alias Section.exists_clock := ClockAPI.exists_clock

namespace Down

variable {M : Mfd 4} {W : Wall M} {K L : Set M} {x : M}

lemma mem (h : W.Down K x) (hx : 0 ≤ W.Ω x) : x ∈ K := by
  obtain ⟨U, hu, h⟩ := h
  exact h x (.refl (mem_of_mem_nhdsWithin hx hu))

lemma of_mem (h : K ∈ 𝓝[{y | 0 ≤ W.Ω y}] x) : W.Down K x :=
  ⟨_, h, fun _ hp => hp.left_mem⟩

lemma mono (h : W.Down K x) (hs : K ⊆ L) : W.Down L x := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨U, hu, fun _ hp => hs (h _ hp)⟩

lemma mono_near (h : W.Down K x)
    (hs : ∀ᶠ y in 𝓝[{y | 0 ≤ W.Ω y}] x, y ∈ K → y ∈ L) : W.Down L x := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨_, inter_mem hu hs, fun _ hp => hp.left_mem.2 (h _ (hp.mono inter_subset_left))⟩

lemma inter (h : W.Down K x) (h' : W.Down L x) : W.Down (K ∩ L) x := by
  obtain ⟨U, hu, h⟩ := h
  obtain ⟨V, hv, h'⟩ := h'
  exact ⟨_, inter_mem hu hv, fun _ hp =>
    ⟨h _ (hp.mono inter_subset_left), h' _ (hp.mono inter_subset_right)⟩⟩

lemma sublevel {f : M → ℝ} {a : ℝ}
    (h : ∀ᶠ y in 𝓝[{y | 0 ≤ W.Ω y}] x, W.h.WTimeAt f y) (hx : f x ≤ a) :
    W.Down {y | f y ≤ a} x := by
  refine ⟨_, h, ?_⟩
  rintro y ⟨p, hp, hm, rfl, rfl⟩
  exact (hp.test_le f zero_le_one Subset.rfl fun _ ht => hm ht).trans hx

/-- Along a causal path ending in K at a point where `Down` holds,
the final portion stays inside K. -/
lemma eventually {p : ℝ → M} {a b : ℝ}
    (h : W.Down K (p b))
    (hp : W.h.CausalOn p (Icc a b)) (hab : a ≤ b)
    (hΩ : ∀ t ∈ Icc a b, 0 ≤ W.Ω (p t)) :
    ∀ᶠ t in 𝓝[Icc a b] b, p t ∈ K := by
  obtain ⟨U, hu, h⟩ := h
  have ht : Tendsto p (𝓝[Icc a b] b) (𝓝[{y | 0 ≤ W.Ω y}] (p b)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hp.continuousOn _ ⟨hab, le_rfl⟩, eventually_nhdsWithin_of_forall hΩ⟩
  obtain ⟨⟨l, r⟩, ⟨hl, hr⟩, hs⟩ :=
    ((nhds_basis_Ioo b).inf_principal (Icc a b)).mem_iff.mp (ht hu)
  filter_upwards [inter_mem_nhdsWithin _ (Ioo_mem_nhds hl hr)] with t ht
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1.1 le_rfl
  refine h _ ((hp.mono hsub).causal ht.1.2 ?_)
  intro s hst
  exact hs ⟨⟨ht.2.1.trans_le hst.1, hst.2.trans_lt hr⟩, hsub hst⟩

end Down

class DownAPI : Prop where
  copy {M N : Mfd 4} {W : Wall M} {X : Wall N} {k A f K x} :
    W.Down K x → W.Copy X k A f → x ∈ A → X.Down (f '' K) (f x)
  preimage {M N : Mfd 4} {W : Wall M} {X : Wall N} {k A f K x} :
    X.Down K (f x) → W.Copy X k A f → x ∈ A → W.Down (f ⁻¹' K) x
  temporal {M : Mfd 4} {W : Wall M} {k U x} {t : M → ℝ} :
    W.Local k U → x ∈ U → W.h.TemporalAt t x →
    W.Down {y | y = x ∨ t y < t x} x
  temporalAt_copy {M N : Mfd 4} {W : Wall M} {X : Wall N} {k A f x t} :
    W.Copy X k A f → x ∈ A → X.h.TemporalAt t (f x) → W.h.TemporalAt (t ∘ f) x
  temporal_image {M N : Mfd 4} {W : Wall M} {X : Wall N} {k A f} :
    W.Copy X k A f → IsCompact A → (∃ t, W.h.TemporalOn t A) → ∃ t, X.h.TemporalOn t (f '' A)

alias Copy.temporalAt := DownAPI.temporalAt_copy
alias Copy.temporal_image := DownAPI.temporal_image
alias Down.copy := DownAPI.copy
alias Down.preimage := DownAPI.preimage
alias Local.down_temporal := DownAPI.temporal

end ADS.Wall
end

section
namespace Lor

open Set Filter
open scoped Topology ContDiff

/-- Existence of a time function in a compact region. -/
class TemporalAPI : Prop where
  temporal_near {M : Mfd 4} {g : Lor M} {K k} :
    g.GoodOn K → IsCompact K → (∀ p, ¬ g.Ray K p) →
    1 ≤ k → k ≤ ∞ → ADS.CdNear M M k id K →
    ∃ t, g.TemporalOn t K ∧ ADS.CdNear M line k t K
  exists_temporal {M : Mfd 4} {g : Lor M} {K} :
    g.GoodOn K → IsCompact K → (∀ p, ¬ g.Ray K p) →
    ∃ t, g.TemporalOn t K
  /-- One-sided seam criterion. -/
  temporal_union {M : Mfd 4} {g : Lor M} {A B} :
    g.GoodOn (A ∪ B) → IsCompact A → IsCompact B →
    (∃ t, g.TemporalOn t A) → (∃ t, g.TemporalOn t B) →
    (∀ x ∈ A ∩ B, ∃ t, g.TemporalAt t x ∧ ∀ᶠ y in 𝓝 x, y ∈ A → t y ≤ t x) →
    ∃ t, g.TemporalOn t (A ∪ B)
  /-- Extend a temporal clock at the bottom.
  Ray here refers to a future inextendible causal curve.
  We need no trapped ray in K; the starting section E may protrude. -/
  temporal_start {M : Mfd 4} {g : Lor M} {K E k} {t : M → ℝ} :
    g.GoodOn (K ∪ E) → IsCompact K → IsCompact E → (∀ p, ¬ g.Ray K p) →
    1 ≤ k → k ≤ ∞ → ADS.CdNear M M k id K →
    g.TemporalOn t E → ADS.CdNear M line k t E → (∀ x ∈ E, t x = 0) →
    (∀ x ∈ E, ∀ᶠ y in 𝓝 x, y ∈ K \ E → 0 < t y) →
    ∃ f, g.TemporalOn f (K ∪ E) ∧ ADS.CdNear M line k f (K ∪ E) ∧
      (∀ x ∈ E, f =ᶠ[𝓝 x] t) ∧ ∀ x ∈ K \ E, 0 < f x

alias Regular.collar_clock := ADS.Wall.ClockAPI.collar_clock

namespace GoodOn
export TemporalAPI (temporal_near exists_temporal temporal_union temporal_start)
end GoodOn

end Lor
end

alias ADS.Piece.Foot.start_clock := SmoothBranching.ADS.Wall.ClockAPI.start_clock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
