module

public import Mathlib.Analysis.Real.Sqrt

/-!
# A product-subgradient interface

As in [SP] §4.47, one can use symmetric powers and restriction to a near-maximal sector
to lower bound volume changes under score perturbations. Here we isolate just the
absolute-deviation bounds needed below. The multi version allows for an environment with many
copies of a vector, not necessarily treated symmetrically.
-/

@[expose] public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

noncomputable section

structure PGTest where
  a : ℝ
  b : ℝ
  d : ℝ
  hd : 0 ≤ d

def PGTest.fn (t : PGTest) (s : ℝ) : ℝ := t.a * s - t.d * |s - t.b|

def PGTest.bound (t : PGTest) (n : ℕ) (p : ℝ) : ℝ :=
  t.a * (n * p) - t.d * (Real.sqrt (n * p) + |n * p - t.b|)

theorem PGTest.continuous_bound (t : PGTest) (n : ℕ) : Continuous (t.bound n) := by
  unfold bound
  fun_prop

/-- A product-subgradient condition for the value `gain f` of adding the score
`f(∑ⱼ χ(cⱼ))` in a power of length `n`. -/
def PGSingle (n : ℕ) (gain : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ p ∈ Set.Icc (0 : ℝ) 1, ∀ t : PGTest, t.bound n p ≤ gain t.fn

variable {I : Type} [Fintype I]

/-- A product-subgradient condition for the value `gain f` of adding the score
`∑ᵢ fᵢ(∑ⱼ χᵢ(cⱼ))` in a power of length `n`. -/
def PGMulti (n : ℕ) (gain : (I → ℝ → ℝ) → ℝ) : Prop :=
  ∃ p : I → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ t : I → PGTest, ∑ i, (t i).bound n (p i) ≤ gain (fun i ↦ (t i).fn)

variable {n : ℕ} {g : (ℝ → ℝ) → ℝ} {gain : (I → ℝ → ℝ) → ℝ}

private theorem compact_pg {A T P : Type} [Nonempty P] [TopologicalSpace P]
    {l : Filter A} [l.NeBot] {r : T → P → ℝ} {s : Set P} {v : A → T → ℝ} {w : T → ℝ}
    (hs : IsCompact s) (hr : ∀ t, Continuous (r t))
    (h : ∀ᶠ a in l, ∃ p ∈ s, ∀ t, r t p ≤ v a t)
    (hw : ∀ t, Tendsto (v · t) l (𝓝 (w t))) :
    ∃ p ∈ s, ∀ t, r t p ≤ w t := by
  obtain ⟨u, hu, h⟩ := eventually_iff_exists_mem.mp h
  choose! p hp ht using h
  have hul : u ∈ (Ultrafilter.of l : Filter A) := Ultrafilter.of_le l hu
  obtain ⟨q, hq, hlim⟩ := hs.ultrafilter_le_nhds ((Ultrafilter.of l).map p)
    (le_principal_iff.mpr <| show p ⁻¹' s ∈ (Ultrafilter.of l : Filter A) from
      mem_of_superset hul fun a ha ↦ hp a ha)
  change Tendsto p (Ultrafilter.of l : Filter A) (𝓝 q) at hlim
  exact ⟨q, hq, fun t ↦ le_of_tendsto_of_tendsto (((hr t).tendsto q).comp hlim)
    ((hw t).mono_left (Ultrafilter.of_le l)) (mem_of_superset hul fun a ha ↦ ht a ha t)⟩

variable {A : Type} {l : Filter A} [l.NeBot]

theorem PGSingle.limit {v : A → (ℝ → ℝ) → ℝ} (h : ∀ᶠ a in l, PGSingle n (v a))
    (hv : ∀ f, Tendsto (v · f) l (𝓝 (g f))) : PGSingle n g :=
  compact_pg (r := fun (t : PGTest) ↦ t.bound n) (v := fun a t ↦ v a t.fn)
    (w := fun t ↦ g t.fn) isCompact_Icc (fun t ↦ t.continuous_bound n) h fun _ ↦ hv _

theorem PGMulti.limit {v : A → (I → ℝ → ℝ) → ℝ} (h : ∀ᶠ a in l, PGMulti n (v a))
    (hv : ∀ f, Tendsto (v · f) l (𝓝 (gain f))) : PGMulti n gain := by
  refine compact_pg (s := {p : I → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1})
    (r := fun (t : I → PGTest) (p : I → ℝ) ↦ ∑ i, (t i).bound n (p i))
    (v := fun a t ↦ v a (fun i ↦ (t i).fn)) (w := fun t ↦ gain (fun i ↦ (t i).fn))
    ?_ ?_ h (fun _ ↦ hv _)
  · exact isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
  · exact fun t ↦ continuous_finsetSum _ fun i _ ↦
      ((t i).continuous_bound n).comp (continuous_apply i)

theorem PGSingle.of_approx (h : ∀ ε : ℝ, 0 < ε → PGSingle n (fun f ↦ g f + ε)) :
    PGSingle n g := by
  apply limit (l := 𝓝[>] (0 : ℝ)) (v := fun ε f ↦ g f + ε)
  · filter_upwards [self_mem_nhdsWithin] using h
  · intro f
    simpa using (tendsto_const_nhds (x := g f)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0 : ℝ))))

theorem PGMulti.single [Nonempty I] (h : PGMulti n gain)
    (h' : ∀ f, gain f ≤ ∑ i, g (f i)) : PGSingle n g := by
  obtain ⟨p, hp, ht⟩ := h
  by_contra! hb
  unfold PGSingle at hb
  push Not at hb
  choose t ht' using fun i ↦ hb (p i) (hp i)
  exact (ht t).not_gt <| (h' _).trans_lt <|
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ht' i

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
