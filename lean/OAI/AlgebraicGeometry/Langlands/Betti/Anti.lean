module

public import OAI.AlgebraicGeometry.Langlands.Betti.Plot

/-!
Elementary antiholomorphic maps.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

section Star

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
  [NormedStarGroup E] [StarModule ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [StarAddMonoid F]
  [NormedStarGroup F] [StarModule ℂ F]

private def starSeries (p : FormalMultilinearSeries ℂ E F) :
    FormalMultilinearSeries ℂ E F := fun n =>
  { toFun := fun m => star (p n (star ∘ m))
    map_update_add' := by
      intros
      simp only [Function.comp_update, star_add,
        ContinuousMultilinearMap.map_update_add]
    map_update_smul' := by
      intros
      simp only [Function.comp_update, star_smul,
        ContinuousMultilinearMap.map_update_smul, star_star]
    cont := by
      change Continuous (fun m => star (p n (star m)))
      exact ((p n).cont.comp continuous_star).star }

lemma analyticAt_conjugate {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (star ∘ f ∘ star) (star x) := by
  obtain ⟨p,r,h⟩ := hf
  refine ⟨starSeries p, r, h.r_le.trans ?_, h.r_pos, ?_⟩
  · apply FormalMultilinearSeries.radius_le_of_le
    intro n
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    intro m
    change ‖star (p n (star ∘ m))‖ ≤ _
    rw [norm_star]
    simpa using (p n).le_opNorm (star ∘ m)
  · intro y hy
    simp only [Function.comp_apply, star_add, star_star]
    exact (h.hasSum (y := star y) (by
      simpa [Metric.mem_eball, edist_dist] using hy)).star

end Star

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] [TopologicalSpace Z] [PlotSpace Z]
  {f : X → Y} {g : Y → Z} {n : ℕ}

lemma anti_star : Anti (star : ℂ → ℂ) :=
  ⟨continuous_star, fun _ _ _ hp => analyticAt_conjugate hp⟩

lemma anti_starV : Anti (star : V n → V n) :=
  ⟨continuous_star, fun _ _ _ hp => analyticAt_conjugate hp⟩

lemma Anti.plot' (hf : Anti f) {p : V n → X} {z}
    (hp : Plot p (star z)) : Plot (f ∘ p ∘ star) z := by
  simpa using hf.plot hp

lemma Anti.comp_holo (hg : Anti g) (hf : Holo f) : Anti (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous,
    fun _ _ _ hp => hg.plot (hf.plot hp)⟩

lemma Holo.comp_anti (hg : Holo g) (hf : Anti f) : Anti (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous,
    fun _ _ _ hp => hg.plot (hf.plot hp)⟩

lemma Anti.comp (hg : Anti g) (hf : Anti f) : Holo (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, fun _ _ _ hp => ?_⟩
  simpa [Function.comp_def] using hg.plot (hf.plot hp)

lemma anti_const (x : X) : Anti (fun _ : Y => x) :=
  ⟨continuous_const, fun _ _ _ _ => plot_const ..⟩

lemma anti_subtype_iff {P : X → Prop} {f : Y → Subtype P} :
    Anti f ↔ Anti (Subtype.val ∘ f) :=
  ⟨fun hf => holo_val.comp_anti hf,
    fun h => ⟨Topology.IsInducing.subtypeVal.continuous_iff.mpr h.continuous, h.plot⟩⟩

lemma Anti.prodMk (hf : Anti f) {g : X → Z} (hg : Anti g) :
    Anti (fun x => (f x, g x)) :=
  ⟨hf.continuous.prodMk hg.continuous, fun _ _ _ hp => ⟨hf.plot hp, hg.plot hp⟩⟩

end OAI.AlgebraicGeometry.Langlands.Betti
