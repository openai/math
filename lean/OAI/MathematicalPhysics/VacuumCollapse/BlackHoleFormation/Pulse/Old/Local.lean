module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsManMore

/-!
# Local uniform tools in stability
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Set _root_.Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma nat_lt_smooth (k : ℕ) : (k : ℕ∞ω) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {l : Filter ℕ} {x : X} {y : Y} {P : ℕ × X → Prop}

/-- A local uniform assertion holds locally uniformly as a germ. -/
lemma egerm (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ q in 𝓝 z.2, P (z.1, q) :=
  h.eventually_snd

lemma enear (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ q in 𝓝 x, ∀ᶠ z in l ×ˢ 𝓝 q, P z := by
  obtain ⟨_, ha, _, hb, hp⟩ := eventually_prod_iff.mp h
  exact hb.eventually_nhds.mono fun _ hb => eventually_prod_iff.mpr ⟨_, ha, _, hb, hp⟩

lemma ealong {f : ℕ × Y → X} (hf : Tendsto f (l ×ˢ 𝓝 y) (𝓝 x))
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 y, P (z.1, f z) :=
  (tendsto_fst.prodMk hf).eventually h

lemma evia {f : Y → X} (hf : Tendsto f (𝓝 y) (𝓝 x)) (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 y, P (z.1, f z.2) :=
  ealong (hf.comp tendsto_snd) h

end

/-!
## Inverting along a compact set
-/

section
open SmoothBranching
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞ω} {f : E → F} {K : Set E}

lemma left_inverse_compact {l : Filter ℕ} {u : ℕ → E → F}
    (hK : IsCompact K) (hk : 1 ≤ k) (hi : InjOn f K)
    (hc : ∀ p ∈ K, TendsCAt k l u f p)
    (hd : ∀ p ∈ K, (fderiv ℝ f p).IsInvertible) :
    ∃ w : ℕ → F → E, ∀ p ∈ K,
      ∀ᶠ z in l ×ˢ 𝓝 p, w z.1 (u z.1 z.2) = z.2 := by
  obtain ⟨s, hs, he⟩ := eventually_injOn_of_locally hK hi (fun p hp => (hc p hp).tendsto)
    (fun p hp => (hc p hp).eventually_injOn hk (hd p hp))
  refine ⟨fun i => Function.invFunOn (u i) s, fun p hp => ?_⟩
  filter_upwards [tendsto_fst.eventually he,
    tendsto_snd.eventually (mem_nhdsSet_iff_forall.mp hs p hp)] with z hz hs
  exact hz.leftInvOn_invFunOn hs

lemma fixed_left_inverse [CompleteSpace E]
    (hK : IsCompact K) (hk : 1 ≤ k) (hi : InjOn f K)
    (hc : ∀ p ∈ K, ContDiffAt ℝ k f p)
    (hd : ∀ p ∈ K, (fderiv ℝ f p).IsInvertible) :
    ∃ w : F → E, ∀ p ∈ K, ContDiffAt ℝ k w (f p) ∧
      ∀ᶠ y in 𝓝 p, w (f y) = y := by
  have ht := fun p hp => (hc p hp).tendsCAt (l := pure (0 : ℕ))
  obtain ⟨w, hw⟩ := left_inverse_compact hK hk hi ht hd
  refine ⟨w 0, fun p hp => ?_⟩
  have h : ∀ᶠ y in 𝓝 p, w 0 (f y) = y := (hw p hp).curry
  exact ⟨((ht p hp).inverse hk (hd p hp) (hw p hp) h).contDiffAt, h⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
