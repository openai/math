module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Convergence by frozen comparisons
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt

set_option autoImplicit false

open Filter Topology

/-- Compare jets to frozen models (`m` is allowed to depend on both index and point). -/
public lemma of_compare {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {l : Filter ι} {x : E} {k : ℕ}
    {m : ι × E → E → F} {g : E → F} {f : ι → E → F}
    (hm : TendsCAt k (l ×ˢ 𝓝 x) m g x)
    {err : ι × E → ℝ} (he : Tendsto err (l ×ˢ 𝓝 x) (𝓝 0))
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x,
      ContDiffAt ℝ k (f z.1) z.2 ∧ jnorm k (f z.1 - m z) z.2 ≤ err z) :
    TendsCAt k l f g x where
  contDiffAt := hm.contDiffAt
  eventually_contDiffAt h _ := hf.mono fun _ hz => hz.1.of_le h
  tendsto_jet j hj := by
    let L := l ×ˢ 𝓝 x
    have diag : Tendsto (fun z => (z,z.2)) L (L ×ˢ 𝓝 x) :=
      tendsto_id.prodMk tendsto_snd
    have tm : Tendsto (fun z => iteratedFDeriv ℝ j (m z) z.2) L
        (𝓝 (iteratedFDeriv ℝ j g x)) :=
      (hm.tendsto_jet _ hj).comp diag
    have tn : Tendsto (fun z =>
        iteratedFDeriv ℝ j (f z.1) z.2 - iteratedFDeriv ℝ j (m z) z.2) L (𝓝 0) := by
      refine squeeze_zero_norm' ?_ he
      filter_upwards [hf, diag.eventually (hm.eventually_contDiffAt hj (by simp))]
        with z h hz
      rw [← iteratedFDeriv_sub_apply (h.1.of_le hj) hz]
      exact (iteratedFDeriv_le_jnorm (Nat.cast_le.mp hj)).trans h.2
    simpa only [sub_add_cancel, zero_add] using tn.add tm

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt
