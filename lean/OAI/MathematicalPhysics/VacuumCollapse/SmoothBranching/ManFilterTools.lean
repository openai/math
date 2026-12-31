module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compactness proof helpers

Short wrappers for a common pattern:

1. To prove `∀ᶠ` (or find uniform constants), work on an arbitrary finer ultrafilter `u`.
2. For universally quantified variables use arbitrary `u`-families. Use
   `Ultrafilter.eventually_imp` etc. to commute logical connectives as needed.
3. Pass to limits in compact sets. Convergence hypotheses in product filters
   can be used with any converging families via `Tendsto.prodMk`.

See the lemma statements below. Mathlib also has `Filter.mem_iff_ultrafilter`,
`Filter.tendsto_iff_ultrafilter`, `IsCompact.ultrafilter_le_nhds'`,
`Filter.Frequently.eventually`, `Ultrafilter.of`, etc.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter Topology

variable {ι X : Type*} {l : Filter ι}

/-- Reduce to arbitrary finer ultrafilters. -/
lemma ev_ultra {p : ι → Prop} (h : ∀ u : Ultrafilter ι, ↑u ≤ l → ∀ᶠ i in u, p i) :
    ∀ᶠ i in l, p i :=
  mem_iff_ultrafilter.mpr h

/-- Skolemize a universal quantifier. -/
lemma ev_all {p : ι → X → Prop} (h : ∀ x : ι → X, ∀ᶠ i in l, p i (x i)) :
    ∀ᶠ i in l, ∀ x, p i x := by
  classical
  cases isEmpty_or_nonempty X
  · exact .of_forall fun _ => isEmptyElim
  · exact (h (fun i => Classical.epsilon fun x => ¬ p i x)).mono fun i hi x =>
      by_contra fun hx => Classical.epsilon_spec (p := fun y => ¬ p i y) ⟨x, hx⟩ hi

lemma ev_all_ultra {p : ι → X → Prop}
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l → ∀ x : ι → X, ∀ᶠ i in u, p i (x i)) :
    ∀ᶠ i in l, ∀ x, p i x :=
  ev_ultra fun u hu => ev_all (h u hu)

/-- Obtain a bound by considering ultrafilters along which `C → ∞`. -/
lemma bd_ultra {p : ℝ → ι → Prop}
    (h : ∀ u : Ultrafilter (ℝ × ι), Tendsto Prod.fst u.toFilter atTop → Tendsto Prod.snd u.toFilter l →
      ∀ᶠ z : ℝ × ι in u, p z.1 z.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, p C i := by
  have h' : ∀ᶠ z in atTop ×ˢ l, p z.1 z.2 :=
    ev_ultra fun u hu => h u (tendsto_fst.mono_left hu) (tendsto_snd.mono_left hu)
  exact ((eventually_gt_atTop 0).and h'.curry).exists

/-- Extract a limit in a compact set. -/
lemma compact_lim [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {u : Ultrafilter ι} {x : ι → X} (hx : ∀ᶠ i in u, x i ∈ K) :
    ∃ a ∈ K, Tendsto x u (𝓝 a) :=
  hK.ultrafilter_le_nhds' (u.map x) hx

lemma compact_lim_uIcc {u : Ultrafilter ι} {a b x : ι → ℝ} {A B : ℝ}
    (ha : Tendsto a u (𝓝 A)) (hb : Tendsto b u (𝓝 B))
    (hx : ∀ᶠ i in u, x i ∈ uIcc (a i) (b i)) :
    ∃ c ∈ uIcc A B, Tendsto x u (𝓝 c) := by
  obtain ⟨m, hm⟩ := exists_lt (min A B)
  obtain ⟨M, hM⟩ := exists_gt (max A B)
  have h : ∀ᶠ i in u, x i ∈ Icc m M := by
    filter_upwards [hx, (ha.min hb).eventually (le_mem_nhds hm), (ha.max hb).eventually
      (ge_mem_nhds hM)] with i hi hmi hMi
    exact ⟨le_trans hmi hi.1, le_trans hi.2 hMi⟩
  obtain ⟨c, -, hc⟩ := compact_lim isCompact_Icc h
  exact ⟨c, ⟨le_of_tendsto_of_tendsto (ha.min hb) hc (hx.mono fun _ hi => hi.1),
    le_of_tendsto_of_tendsto hc (ha.max hb) (hx.mono fun _ hi => hi.2)⟩, hc⟩

lemma ev_uIcc {a b : ι → ℝ} {A B : ℝ} {p : ι → ℝ → Prop}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (h : ∀ c ∈ uIcc A B, ∀ᶠ z in l ×ˢ 𝓝 c,
      z.2 ∈ uIcc (a z.1) (b z.1) → p z.1 z.2) :
    ∀ᶠ i in l, ∀ c ∈ uIcc (a i) (b i), p i c := by
  refine ev_all_ultra fun u hu x => Ultrafilter.eventually_imp.mpr fun hx => ?_
  obtain ⟨c, hc, t⟩ := compact_lim_uIcc (ha.mono_left hu) (hb.mono_left hu) hx
  exact hx.mp (((tendsto_id.mono_left hu).prodMk t).eventually (h c hc))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
