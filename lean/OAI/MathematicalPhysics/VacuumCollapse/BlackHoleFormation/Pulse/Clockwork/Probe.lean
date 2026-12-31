module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PulseChartShear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsPlots

/-!
# Smooth tests for joint continuity

Smooth curves on the Schwartz space detect the topology. Use this to check
continuity and `TendsCAt` statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter SNews
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {w : SNews}
variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {y : Y}

lemma eventually_via_curve {P : SNews × Y → Prop}
    (h : ∀ c : ℝ → SNews, PlotOn c univ → c 0 = w →
      ∀ᶠ z in 𝓝 0 ×ˢ 𝓝 y, P (c z.1, z.2)) :
    ∀ᶠ z in 𝓝 w ×ˢ 𝓝 y, P z := by
  by_contra! hf
  obtain ⟨u, hu, hp⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨c, t, s, hc, e, ht, hs, through, -⟩ := curve hu.fst
  have ev := h c (fun _ _ _ L => (hc L).contDiffOn) e
  obtain ⟨n, hn⟩ := ((ht.prodMk (hu.snd.comp hs.tendsto_atTop)).eventually ev).exists
  change P (c (t n), (u (s n)).2) at hn
  rw [through] at hn
  exact hp _ hn

variable {Z : Type*} [TopologicalSpace Z]

lemma cont_via_curve₂ {f : SNews × Y → Z}
    (h : ∀ c : ℝ → SNews, PlotOn c univ → c 0 = w →
      ContinuousAt (fun z : ℝ × Y => f (c z.1, z.2)) (0, y)) :
    ContinuousAt f (w, y) := by
  rw [ContinuousAt, nhds_prod_eq]
  intro s hs
  refine eventually_via_curve fun c hc e => ?_
  rw [← nhds_prod_eq]
  exact h c hc e (by simpa only [e])

lemma cont_via_curve {f : SNews → Z}
    (h : ∀ c : ℝ → SNews, PlotOn c univ → c 0 = w → ContinuousAt (f ∘ c) 0) :
    ContinuousAt f w := by
  have : ContinuousAt (f ∘ Prod.fst) (w, ()) :=
    cont_via_curve₂ (fun _ hc e => (h _ hc e).tendsto.comp (continuousAt_fst (p := (0, ()))))
  exact this.tendsto.comp (continuousAt_id.prodMk_nhds tendsto_const_nhds)

/-- Convenient maps out of an open set are automatically continuous. -/
lemma morph {g : SNews → SNews} {U : Set SNews} (ho : IsOpen U)
    (h : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {D : Set X} {n : X → SNews}, IsOpen D → PlotOn n D → MapsTo n D U → PlotOn (g ∘ n) D) :
    Morph g U := by
  refine ⟨fun w hw => (cont_via_curve ?_).continuousWithinAt, h⟩
  rintro c hc rfl
  have ope := ho.preimage (continuousOn_univ.mp hc.continuousOn)
  exact (h ope (hc.mono (subset_univ _)) (mapsTo_preimage ..)).continuousOn.continuousAt
    (ope.mem_nhds hw)

lemma tends_via_curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {f : SNews → E → F}
    (h : ∀ c : ℝ → SNews, PlotOn c univ → c 0 = w →
      TendsCAt ∞ (𝓝 0) (f ∘ c) (f w) x) :
    TendsCAt ∞ (𝓝 w) f (f w) x where
  contDiffAt := (h (fun _ => w) (.const _) rfl).contDiffAt
  eventually_contDiffAt hk hfin :=
    eventually_via_curve fun _ hc e => (h _ hc e).eventually_contDiffAt hk hfin
  tendsto_jet k hk _ hs := eventually_via_curve fun _ hc e => (h _ hc e).tendsto_jet k hk hs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork
