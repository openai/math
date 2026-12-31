module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Analysis.Calculus.TangentCone.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeleyProof

/-!
# Smooth convergence through a half-space extension
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley

set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology

variable {ι : Type*} {l : Filter ι}

private lemma sample_event {X : Type*} [TopologicalSpace X] {x : X} {z : ℝ}
    {P : ι → X × ℝ → Prop}
    (h : ∀ t ∈ touch z, ∀ᶠ q in l ×ˢ 𝓝 (x, t), P q.1 q.2) :
    ∀ᶠ q in l ×ˢ 𝓝 (x, z), ∀ t ∈ touch q.2.2, P q.1 (q.2.1, t) := by
  have := (touch_finite z).fintype
  choose A ha B hb he using fun t : touch z => mem_prod_iff.mp (h t t.2)
  have hi : ∀ᶠ i in l, ∀ t, i ∈ A t := eventually_all.mpr ha
  have hx : ∀ᶠ y in 𝓝 (x, z), ∀ s ∈ touch y.2, (y.1, s) ∈ ⋃ t, B t := by
    rw [← nhdsWithin_univ, ← univ_prod_univ]
    apply eventually_touch
    intro t ht
    exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (hb ⟨t, ht⟩) (subset_iUnion _ _))
  filter_upwards [tendsto_fst.eventually hi, tendsto_snd.eventually hx] with q hi hx
  intro t ht
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hx t ht)
  exact @he s (q.1, q.2.1, t) ⟨hi s, hs⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E × ℝ → F} {g : E × ℝ → F}

/-- To pass smooth convergence through Seeley extension at `p`, it suffices to check at
each of the finitely many arguments used at `p`. -/
public lemma tendsCAt_extend {n : ℕ∞ω} (hn : n ≤ ∞)
    {p : E × ℝ}
    (h : ∀ t ∈ touch p.2, TendsCAt n l f g (p.1, t)) :
    TendsCAt n l (fun i => extend (f i)) (extend g) p := by
  have := makeTheory
  rcases p with ⟨x, z⟩
  apply TendsCAt.of_forall_nat hn
  intro k hk
  have hk' := hk.trans hn
  have hk'' : (k : ℕ∞ω) ≠ ∞ := by simp
  have reg : ∀ᶠ q in l ×ˢ 𝓝 (x, z), ∀ t ∈ touch q.2.2,
      ContDiffAt ℝ k (f q.1) (q.2.1, t) ∧ ContDiffAt ℝ k g (q.2.1, t) := by
    apply sample_event (P := fun i x ↦ ContDiffAt ℝ k (f i) x ∧ ContDiffAt ℝ k g x)
    intro t ht
    exact ((h t ht).eventually_contDiffAt hk hk'').and
      (tendsto_snd.eventually (((h t ht).of_le hk).contDiffAt.eventually hk''))
  apply TendsCAt.of_tendsto_jnorm_sub
  · exact contDiffAt_extend hk' (fun t ht ↦
      ((h t ht).of_le hk).contDiffAt.contDiffWithinAt)
  · exact reg.mono fun _ hq ↦ contDiffAt_extend hk'
      (fun t ht ↦ (hq t ht).1.contDiffWithinAt)
  apply tendsto_order.2
  refine ⟨fun _ r ↦ .of_forall (fun _ ↦ r.trans_le (jnorm_nonneg ..)), ?_⟩
  intro ε hε
  obtain ⟨ε', hε', lt⟩ := exists_between hε
  have pos : 0 < cost k := zero_lt_one.trans_le (cost_one_le _)
  have c := div_pos hε' pos
  have small := sample_event (P := fun i x ↦ jnorm k (f i - g) x ≤ ε' / cost k)
    (fun t ht ↦ ((h t ht).tendsto_jnorm_sub hk).eventually (ge_mem_nhds c))
  filter_upwards [reg, small] with q hq hs
  rw [show extend (f q.1) - extend g = extend (f q.1 - g)
    from funext fun p => (extend_sub _ _ p).symm]
  refine lt_of_le_of_lt ?_ lt
  rw [← mul_div_cancel₀ ε' pos.ne']
  refine jnorm_extend_le (fun t ht ↦
    ((hq t ht).1.sub (hq t ht).2).contDiffWithinAt) c.le (fun t ht ↦ ?_)
  rw [jnormWithin_le_iff]
  intro i hi
  have mem : (q.2.1, t) ∈ univ ×ˢ Ici 0 := ⟨trivial, nonneg_of_mem ht⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
    (((hq t ht).1.sub (hq t ht).2).of_le (Nat.cast_le.mpr hi)) mem]
  exact jnorm_le_iff.mp (hs t ht) _ hi

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley
