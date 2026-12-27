module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Expansions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Riesz

/-!
# Potential conventions in the analytic results
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local

open Filter MeasureTheory Set BSDSpec.Ports

variable {s : Set ℂ} {f : ℂ → EReal} {u : ℂ → ℝ} {μ ν : Measure ℂ}

lemma increment_spec (f : ℂ → EReal) : Appendix.increment f = increment f := rfl

lemma sh_spec (hs : IsOpen s) : Appendix.SubharmonicOn f s ↔ SH f s := by
  constructor
  · intro h
    refine ⟨hs, fun hz ↦ h.ne_top _ hz, fun hz ↦ h.usc _ hz, ?_⟩
    intro z r hz hr hsub
    obtain ⟨ha,hi,he⟩ := h.le_mean z r hr hsub hz
    refine ⟨?_,hi,he⟩
    exact (ha.and (ae_circ z hr.le)).mono fun _ hx ↦
      ⟨h.ne_top _ (hsub (Metric.sphere_subset_closedBall hx.2)),hx.1⟩
  · intro h
    refine ⟨fun _ ↦ h.ne_top, fun _ ↦ h.usc, fun z r hr hsub hz ↦ ?_⟩
    have hm := h.leMean_circ hz hr hsub
    exact ⟨hm.ae.mono (fun _ hx ↦ hx.2), hm.integrable, hm.le⟩

lemma SH.proper_of_ae (h : SH f s) (ha : ∀ᵐ z, z ∈ s → f z ≠ ⊥) :
    Proper f s := by
  refine ⟨h, fun {z} hz ↦ Frequently.filter_mono (Eventually.frequently ?_) (ap_le_nhds z)⟩
  exact Eventually.mp (ap_le_nhds z (h.isOpen.mem_nhds hz)) (ha.filter_mono (ap_le_ae z))

lemma curvature_spec (hs : IsOpen s) :
    Appendix.CurvatureOn u s μ ν ↔ HasCurvature u ⟨μ, ν⟩ s :=
  ⟨fun h ↦ ⟨hs, h.locallyIntegrableOn,
      ⟨fun _ hK hKs ↦ (h.finite _ hK hKs).1, fun _ hK hKs ↦ (h.finite _ hK hKs).2⟩, h.test⟩,
    fun h ↦ ⟨h.locallyIntegrable, fun _ hK hKs ↦ ⟨h.finite.pos hK hKs,h.finite.neg hK hKs⟩, h.test⟩⟩

lemma riesz_spec (hs : IsOpen s) :
    Appendix.Riesz f s μ ↔ Riesz f s μ :=
  ⟨fun h ↦ ⟨((sh_spec hs).mp h.toSubharmonicOn).proper_of_ae h.ae_ne_bot,
      (curvature_spec hs).mp h.curvature⟩,
    fun h ↦ ⟨(sh_spec hs).mpr h.toSH, h.ae_ne_bot, (curvature_spec hs).mpr h.curv⟩⟩

lemma copolar_spec (hs : IsOpen s) (p : ℂ → Prop) :
    Appendix.CopolarOn p s ↔ ∃ f, Proper f s ∧ ∀ z, z ∈ s → f z ≠ ⊥ → p z :=
  ⟨fun ⟨f,h,ha,hp⟩ ↦ ⟨f,((sh_spec hs).mp h).proper_of_ae ha,hp⟩,
   fun ⟨f,h,hp⟩ ↦ ⟨f,(sh_spec hs).mpr h.toSH,h.ae_ne_bot,hp⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local
