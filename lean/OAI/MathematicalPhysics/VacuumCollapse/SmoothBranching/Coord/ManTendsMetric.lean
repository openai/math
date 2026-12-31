module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Coordinate metric convergence and windows
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology

open Extensions

variable {ι : Type*} {n : ℕ}

/-- `TendsCAt` together with the metric conditions near the limit point. -/
structure TendsMetricAt (k : ℕ∞ω) (l : Filter ι) (f : ι → V n → Mat n n)
    (g : V n → Mat n n) (x : V n) : Prop where
  tends : TendsCAt k l f g x
  metric : IsMetricAt k g x
  ev_symm : ∀ᶠ p in l ×ˢ 𝓝 x, (f p.1 p.2).IsSymm

variable {k m : ℕ∞ω} {l : Filter ι} {f : ι → V n → Mat n n}
  {g : V n → Mat n n} {x : V n}

lemma IsMetricAt.tendsMetricAt (h : IsMetricAt k g x) :
    TendsMetricAt k l (fun _ => g) g x :=
  ⟨h.contDiffAt.tendsCAt, h, tendsto_snd.eventually h.eventually_isSymm⟩

namespace TendsMetricAt

lemma of_le (h : TendsMetricAt k l f g x) (hm : m ≤ k) : TendsMetricAt m l f g x :=
  ⟨h.tends.of_le hm, h.metric.of_le hm, h.ev_symm⟩

lemma reindex {κ : Type*} {l' : Filter κ} {a : κ → ι}
    (h : TendsMetricAt k l f g x) (ha : Tendsto a l' l) :
    TendsMetricAt k l' (fun i => f (a i)) g x :=
  ⟨h.tends.reindex ha, h.metric, (ha.prodMap tendsto_id).eventually h.ev_symm⟩

lemma filter_mono {l' : Filter ι} (h : TendsMetricAt k l f g x) (hl : l' ≤ l) :
    TendsMetricAt k l' f g x :=
  h.reindex (tendsto_id.mono_left hl)

lemma congr {f' : ι → V n → Mat n n} {g' : V n → Mat n n}
    (h : TendsMetricAt k l f g x)
    (hf : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 = f' p.1 p.2)
    (hg : g =ᶠ[𝓝 x] g') :
    TendsMetricAt k l f' g' x := by
  have ht := h.tends.congr hf hg
  refine ⟨ht, ⟨ht.contDiffAt, ?_, ?_⟩, ?_⟩
  · filter_upwards [hg, h.metric.eventually_isSymm] with y e h using e ▸ h
  · rw [← hg.eq_of_nhds]
    exact h.metric.det_ne
  · filter_upwards [hf, h.ev_symm] with p e h using e ▸ h

lemma eventually_isMetricAt (h : TendsMetricAt k l f g x) (hm : m ≤ k) (hfin : m ≠ ∞) :
    ∀ᶠ p in l ×ˢ 𝓝 x, IsMetricAt m (f p.1) p.2 := by
  have hd := (continuous_id.matrix_det.tendsto (g x)).comp h.tends.tendsto
  filter_upwards [h.tends.eventually_contDiffAt hm hfin, h.ev_symm.eventually_snd,
    hd.eventually_ne h.metric.det_ne] with p hc hs hd using ⟨hc, hs, hd⟩

end TendsMetricAt

/-- A time-translated and constant-rescaled metric. -/
def window (g : V 4 → Mat 4 4) (a L : ℝ) (x : V 4) : Mat 4 4 :=
  (L ^ 2)⁻¹ • g (tx a 0 + x)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord
