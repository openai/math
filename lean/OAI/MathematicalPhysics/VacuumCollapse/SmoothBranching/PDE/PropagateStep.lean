module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# Sets of dependence

We use compact subsets of spacetime closed under small straight steps in
strict timelike directions back towards the data. We need only this local
property; it is insensitive to the parametrization of curves and does
not require constructing an entire light cone boundary.

* `PDE.PastStep g K p`, `FutureStep g K p`: the local property in
  oriented time coordinate 0 (we apply with `Sliced (g p)`).
* `SliceStep a g K p`: choose the direction towards slice `a`; false
  on the slice itself.
* `Depends g K B`: each point of K is contained in a compact subset with
  the property except in B. Boundary jets will be required on `K ∩ B`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open Set Filter Topology

/-- All sufficiently small straight steps into the timelike past land in K
(smallness may depend on direction). -/
def PastStep (g : V 4 → Mat 4 4) (K : Set (V 4)) (p : V 4) : Prop :=
  ∀ v : V 4, 0 < v 0 → bil (g p) v v < 0 → ∀ᶠ h in 𝓝[>] (0 : ℝ), p - h • v ∈ K

/-- Like `PastStep`, in the future direction. -/
def FutureStep (g : V 4 → Mat 4 4) (K : Set (V 4)) (p : V 4) : Prop :=
  ∀ v : V 4, 0 < v 0 → bil (g p) v v < 0 → ∀ᶠ h in 𝓝[>] (0 : ℝ), p + h • v ∈ K

/-- Local step property, directed towards a slice. -/
def SliceStep (a : ℝ) (g : V 4 → Mat 4 4) (K : Set (V 4)) (p : V 4) : Prop :=
  (a < p 0 ∧ PastStep g K p) ∨ (p 0 < a ∧ FutureStep g K p)

/-- A sufficient dependence relation for wave uniqueness.
Requires boundary data only on `K ∩ B`. No compactness of all of K required. -/
def Depends (g : V 4 → Mat 4 4) (K B : Set (V 4)) : Prop :=
  ∀ p ∈ K, ∃ k, IsCompact k ∧ p ∈ k ∧ k ⊆ K ∧
    ∃ a, ∀ q ∈ k, SliceStep a g k q ∨ q ∈ B

variable {g g' : V 4 → Mat 4 4} {K L B B' : Set (V 4)}
  {p : V 4} {a : ℝ}

lemma PastStep.of_mem_nhds (h : K ∈ 𝓝 p) : PastStep g K p := by
  intro v _ _
  have h0 : Tendsto (fun t : ℝ => p - t • v) (𝓝 0) (𝓝 p) := by
    simpa using! (continuous_const.sub (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => p - t • v)).tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds h

lemma FutureStep.of_mem_nhds (h : K ∈ 𝓝 p) : FutureStep g K p := by
  intro v _ _
  have h0 : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => p + t • v)).tendsto 0
  exact h0.mono_left nhdsWithin_le_nhds h

lemma PastStep.inter (h : PastStep g K p) (h' : PastStep g L p) : PastStep g (K ∩ L) p :=
  fun v ht hv => (h v ht hv).and (h' v ht hv)

lemma PastStep.mono (h : PastStep g K p) (h' : K ⊆ L) : PastStep g L p :=
  fun v ht hv => (h v ht hv).mono fun _ hu => h' hu

lemma PastStep.congr (h : PastStep g K p) (he : g p = g' p) : PastStep g' K p :=
  fun v ht hv => h v ht (he ▸ hv)

lemma FutureStep.inter (h : FutureStep g K p) (h' : FutureStep g L p) : FutureStep g (K ∩ L) p :=
  fun v ht hv => (h v ht hv).and (h' v ht hv)

lemma FutureStep.mono (h : FutureStep g K p) (h' : K ⊆ L) : FutureStep g L p :=
  fun v ht hv => (h v ht hv).mono fun _ hu => h' hu

lemma FutureStep.congr (h : FutureStep g K p) (he : g p = g' p) : FutureStep g' K p :=
  fun v ht hv => h v ht (he ▸ hv)

lemma SliceStep.congr (h : SliceStep a g K p) (he : g p = g' p) : SliceStep a g' K p :=
  h.imp (fun h => ⟨h.1, h.2.congr he⟩) (fun h => ⟨h.1, h.2.congr he⟩)

namespace Depends

lemma compact (hk : IsCompact K) (a : ℝ) (h : ∀ p ∈ K, SliceStep a g K p ∨ p ∈ B) :
    Depends g K B :=
  fun _ hp => ⟨K, hk, hp, le_rfl, a, h⟩

lemma forward (hk : IsCompact K) (h : ∀ p ∈ K, PastStep g K p ∨ p ∈ B) :
    Depends g K B := by
  obtain ⟨b, hb⟩ := (hk.image (continuous_apply 0)).bddBelow
  obtain ⟨a, ha⟩ := exists_lt b
  refine compact hk a fun p hp => (h p hp).imp_left fun hp' => ?_
  exact .inl ⟨ha.trans_le (hb (mem_image_of_mem _ hp)), hp'⟩

lemma backward (hk : IsCompact K) (h : ∀ p ∈ K, FutureStep g K p ∨ p ∈ B) :
    Depends g K B := by
  obtain ⟨b, hb⟩ := (hk.image (continuous_apply 0)).bddAbove
  obtain ⟨a, ha⟩ := exists_gt b
  refine compact hk a fun p hp => (h p hp).imp_left fun hp' => ?_
  exact .inr ⟨ha.trans_le' (hb (mem_image_of_mem _ hp)), hp'⟩

lemma mono (h : Depends g K B) (h' : K ∩ B ⊆ B') : Depends g K B' := by
  intro p hp
  obtain ⟨k, hc, hp, hsub, a, hs⟩ := h p hp
  exact ⟨k, hc, hp, hsub, a, fun q hq => (hs q hq).imp_right fun h => h' ⟨hsub hq, h⟩⟩

lemma congr (h : Depends g K B) (he : EqOn g g' K) : Depends g' K B := by
  intro p hp
  obtain ⟨k, hc, hp, hsub, a, hs⟩ := h p hp
  exact ⟨k, hc, hp, hsub, a, fun q hq => (hs q hq).imp_left fun h => h.congr (he (hsub hq))⟩

end Depends

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
