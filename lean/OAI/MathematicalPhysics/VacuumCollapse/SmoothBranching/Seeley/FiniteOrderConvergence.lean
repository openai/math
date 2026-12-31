module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Smooth convergence after Seeley extension -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley

set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff

variable {E F ι : Type} {l : Filter ι} {x : E} {z : ℝ}

private lemma propagate [TopologicalSpace E] (P : ι → (E × ℝ) → Prop)
    (h : ∀ t ∈ touch z, ∀ᶠ q in l ×ˢ 𝓝 (x,t), P q.1 q.2) :
    ∀ᶠ q in l ×ˢ 𝓝 (x,z), ∀ t ∈ touch q.2.2, P q.1 (q.2.1,t) := by
  let := (touch_finite z).fintype
  choose a ha b hb he using fun t : touch z => mem_prod_iff.mp (h t t.2)
  have u := eventually_touch (s := univ) (z := z) (x := x) (P := (· ∈ ⋃ t, b t)) fun t ht =>
    nhdsWithin_le_nhds (mem_of_superset (hb ⟨t,ht⟩) (subset_iUnion _ _))
  rw [univ_prod_univ, nhdsWithin_univ] at u
  filter_upwards [tendsto_fst.eventually (eventually_all.mpr ha), tendsto_snd.eventually u]
    with q hq hu t ht
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hu t ht)
  exact @he v (q.1,q.2.1,t) ⟨hq v,hv⟩

variable [Theory] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public theorem tendsCAt_extend_nat {f : ι → E × ℝ → F} {g : E × ℝ → F} {n : ℕ}
    (h : ∀ t ∈ touch z, TendsCAt n l f g (x,t)) :
    TendsCAt n l (fun i => extend (f i)) (extend g) (x,z) := by
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have ev := propagate (fun i q => ContDiffAt ℝ n (f i) q ∧ ContDiffAt ℝ n g q)
    fun t ht => ((h t ht).eventually_contDiffAt le_rfl (by simp)).and
      (tendsto_snd.eventually ((h t ht).contDiffAt.eventually (by simp)))
  apply TendsCAt.of_tendsto_jnorm_sub
  · exact contDiffAt_extend hn fun t ht => (h t ht).contDiffAt.contDiffWithinAt
  · exact ev.mono fun q hq =>
      contDiffAt_extend hn fun t ht => (hq t ht).1.contDiffWithinAt
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (jnorm_nonneg ..), ?_⟩
  intro ε hε
  have hc : 0 < cost n := zero_lt_one.trans_le (cost_one_le n)
  obtain ⟨δ,hδ,lt⟩ := exists_between (div_pos hε hc)
  filter_upwards [ev, propagate (fun i q => jnorm n (f i - g) q ≤ δ) fun t ht =>
    ((h t ht).tendsto_jnorm_sub le_rfl).eventually_le_const hδ] with q hq he
  have hd t ht := (hq t ht).1.sub (hq t ht).2
  rw [show extend (f q.1) - extend g = extend (f q.1 - g) from
    funext fun _ => (extend_sub ..).symm]
  refine lt_of_le_of_lt (jnorm_extend_le
    (fun t ht => (hd t ht).contDiffWithinAt) hδ.le ?_) ((lt_div_iff₀' hc).mp lt)
  intro t ht
  have u : UniqueDiffOn ℝ ((univ : Set E) ×ˢ Ici (0:ℝ)) :=
    UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Ici _)
  rw [jnormWithin_eq_jnorm u ⟨mem_univ _, nonneg_of_mem ht⟩ (hd t ht)]
  exact he t ht

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley
