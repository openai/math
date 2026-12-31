module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Translations on the space of weights
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open Filter Topology

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

structure Climate (G W : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  shift : G → W →L[ℝ] W
  one : ∀ w, shift 1 w = w
  stack : ∀ g h w, shift g (shift h w) = shift (g*h) w
  continuous (w : W) : Continuous fun g => shift g w

namespace Climate

variable (t : Climate G W)

/-- All allowed averages of offsets in U. -/
def averages (U : Set G) (w : W) : Set W :=
  closedConvexHull ℝ ((fun g => t.shift g w) '' U)

/-- Averaging transformation for some mask. -/
def Average (U : Set G) (f : W → W) : Prop :=
  ∀ w, f w ∈ t.averages U w

/-- Minimum condition on a booked set of weights K. -/
def Booked (w : W) (K : Set W) : Prop :=
  ∃ U ∈ 𝓝 (1 : G), t.averages U w ⊆ K

lemma booking {w : W} {K : Set W} (hc : IsClosed K) (hv : Convex ℝ K)
    (h : ∀ᶠ g in 𝓝 (1 : G), t.shift g w ∈ K) : t.Booked w K :=
  ⟨_,h,closedConvexHull_min (by rintro _ ⟨g,hg,rfl⟩; exact hg) hv hc⟩


variable {t} {w : W} {S : Set W} {U : Set G} {g : G}

lemma shift_mem (hg : g ∈ U) : t.shift g w ∈ t.averages U w :=
  subset_closedConvexHull ⟨g,hg,rfl⟩

lemma sticky (hc : IsClosed S)
    (h : ∀ V ∈ 𝓝 g, (t.averages V w ∩ S).Nonempty) :
    t.shift g w ∈ S := by
  by_contra hn
  obtain ⟨r,hr,K⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨x,hx,hx'⟩ := h _ ((t.continuous w).tendsto g
    (Metric.nhds_basis_closedBall.mem_of_mem hr))
  exact K (closedConvexHull_min (Set.image_preimage_subset _ _)
    (convex_closedBall ..) Metric.isClosed_closedBall hx) hx'

lemma Average.bound {v} (a : t.Average U v)
    (f : W →L[ℝ] ℝ) {c r : ℝ} (h : ∀ g ∈ U, |f (t.shift g w) - c| ≤ r) :
    |f (v w) - c| ≤ r := by
  suffices v w ∈ f ⁻¹' Metric.closedBall c r from
    Real.dist_eq _ _ ▸ Metric.mem_closedBall.mp this
  exact closedConvexHull_min (by
      rintro _ ⟨g,hg,rfl⟩
      exact Metric.mem_closedBall.mpr (by rw [Real.dist_eq]; exact h g hg))
    ((convex_closedBall ..).linear_preimage f.toLinearMap)
    (Metric.isClosed_closedBall.preimage f.continuous) (a w)


variable [IsTopologicalGroup G]

/-- Smaller weight reserve and live addresses at the gaps. -/
lemma bands {K : Set W} (b : t.Booked w K) (n : S ∈ 𝓝 w) (u : U ∈ 𝓝 1) :
    ∃ W' ⊆ S, IsClosed W' ∧ Convex ℝ W' ∧
      (∀ᶠ g in 𝓝 (1 : G), t.shift g w ∈ W') ∧
    ∃ R : ℕ → Set G, ∀ i, 1 ∈ R i ∧ R i ⊆ U ∧
      (∀ g ∈ R i, ∀ z ∈ W', t.shift g z ∈ K) ∧
      (∀ᶠ h in 𝓝 (1 : G), ∀ g ∈ R (i+1), h⁻¹*g ∈ R i) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp n
  obtain ⟨A,hA,k⟩ := b
  obtain ⟨P,hp,Q,hq,j⟩ := mem_nhds_prod_iff.mp
    (continuous_mul.tendsto (1,1) (show A ∈ _ from by simpa using hA))
  refine ⟨t.averages Q w ∩ Metric.closedBall w r, fun _ h => hs h.2,
    isClosed_closedConvexHull.inter Metric.isClosed_closedBall,
    convex_closedConvexHull.inter (convex_closedBall ..),
    (((t.continuous w).tendsto 1).eventually
      (show ∀ᶠ z in _, z ∈ Metric.closedBall w r from
        by rw [t.one]; exact Metric.nhds_basis_closedBall.mem_of_mem hr)).mp
      (mem_of_superset hq fun _ h hx => ⟨shift_mem h,hx⟩),
    ?_⟩

  let N := { B : Set G // B ∈ 𝓝 1 ∧ B ⊆ P ∩ U }
  have step (B : N) : ∃ C : N, ∀ᶠ h in 𝓝 (1 : G), ∀ g ∈ C.1, h⁻¹*g ∈ B.1 := by
    obtain ⟨_,l,H,q,c⟩ := mem_nhds_prod_iff.mp
      ((continuous_fst.inv.mul continuous_snd).tendsto (1,1) (show B.1 ∈ _ from by simpa using B.2.1))
    refine ⟨⟨H ∩ B.1, inter_mem q B.2.1, fun _ h => B.2.2 h.2⟩, ?_⟩
    filter_upwards [l] with h hh g hg
    exact @c (h,g) ⟨hh,hg.1⟩
  choose F hF using step
  let R (i : ℕ) := F^[i] ⟨P ∩ U, inter_mem hp u, by rfl⟩
  refine ⟨fun i => (R i).1, fun i => ⟨mem_of_mem_nhds (R i).2.1, fun _ h => ((R i).2.2 h).2, ?_, ?_⟩⟩
  · intro g hg z hz
    apply k
    have hv := convex_closedConvexHull (s := (fun g => t.shift g w) '' A) (𝕜 := ℝ)
    exact closedConvexHull_min (by
        rintro _ ⟨h,hh,rfl⟩
        change t.shift g (t.shift h w) ∈ t.averages A w
        rw [t.stack]; exact shift_mem (@j (g,h) ⟨((R i).2.2 hg).1,hh⟩))
      (hv.linear_preimage (t.shift g).toLinearMap) (isClosed_closedConvexHull.preimage (t.shift g).continuous) hz.1
  · simpa [R, Function.iterate_succ_apply'] using hF (R i)

lemma preserve {p : W → ℝ}
    (h : ∀ᶠ g in 𝓝 (1 : G), ∀ w, p (t.shift g w) ≤ p w)
    (g : G) (hg : g ∈ connectedComponent (1:G)) (w : W) :
    p (t.shift g w) = p w := by
  have e : IsLocallyConstant fun g => p (t.shift g w) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have tx : Tendsto (fun y => y) (𝓝 x) (𝓝 x) := tendsto_id
    have a : Tendsto (fun y => y*x⁻¹) (𝓝 x) (𝓝 1) := by simpa using tx.mul_const x⁻¹
    have b : Tendsto (fun y => x*y⁻¹) (𝓝 x) (𝓝 1) := by simpa using tx.inv.const_mul x
    filter_upwards [a.eventually h, b.eventually h] with y i j
    apply le_antisymm
    · simpa only [t.stack, inv_mul_cancel_right] using i (t.shift x w)
    · simpa only [t.stack, inv_mul_cancel_right] using j (t.shift y w)
  simpa only [t.one] using e.apply_eq_of_isPreconnected
    isConnected_connectedComponent.isPreconnected hg mem_connectedComponent

end Climate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
