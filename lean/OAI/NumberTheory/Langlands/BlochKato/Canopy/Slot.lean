module

public import OAI.NumberTheory.Langlands.BlochKato.Canopy.Gradient

/-!
# Convergence of the discrete solutions within a phase space

For the means the gradients interpolate, and for the majorants they solve the
obstacle problem (SW:B:global).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Canopy

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def meanPoly (f : ℝ → Ω → ℝ) (M : Mesh) (w : Ω) : Curve M :=
  Curve.valueEquiv.symm (fun i => f i.val w)

def capPoly (f : ℝ → Ω → ℝ) (M : Mesh) (w : Ω) : Curve M :=
  Curve.canopy (fun i => f i.val w)


variable {f : ℝ → Ω → ℝ} {D : Ω → ℝ}

private lemma tuple (hm : ∀ s : ℝ, 0 < s → AEMeasurable (f s) μ) (M : Mesh) :
    AEStronglyMeasurable (fun w (i : M.Index) => f i.val w) μ :=
  (AEMeasurable.of_eval (fun i => hm _ i.pos)).aestronglyMeasurable

lemma tracks_mean (hD : Integrable D μ) (hm : ∀ s : ℝ, 0 < s → AEMeasurable (f s) μ)
    (hb : ∀ M, ∀ᵐ w ∂μ, ‖meanPoly f M w‖ ^ 2 ≤ D w) :
    ∃ g : Velocity (Slot μ), Tracks (meanPoly f) g := by
  apply tracks hD _ hb
  · intro M N i hi w
    have E : (meanPoly f N w).eval i.val = f i.val w :=
      Curve.eval_valueEquiv_symm _ (⟨_, hi⟩ : N.Index)
    simp only [E]
    rw [meanPoly, Curve.eval_valueEquiv_symm]
  · exact fun M =>
      Curve.valueEquiv.symm.toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable
        (tuple hm M)

variable {g : Velocity (Slot μ)}

lemma Tracks.mean (h : Tracks (meanPoly f) g) (s : ℝ) (hs : 0 < s) :
    (path g s : Slot μ) =ᵐ[μ] f s := by
  obtain ⟨x, hx, h⟩ := h
  have he : ∀ᶠ b in atTop, (path (x b) s : Slot μ) =ᵐ[μ] f s := by
    filter_upwards [mesh_finally hs] with b hb
    exact ((hx b).eval s hs.le).trans (.of_forall fun w =>
      Curve.eval_valueEquiv_symm _ (⟨s, hb⟩ : (mesh b).Index))
  obtain ⟨b, hb⟩ := he.exists
  have e : path g s = path (x b) s :=
    tendsto_nhds_unique ((continuous_path hs.le).continuousAt.tendsto.comp h)
      (tendsto_const_nhds.congr' (he.mono fun _ h' => Lp.ext (hb.trans h'.symm)))
  exact e.symm ▸ hb

/-! ## Obstacle -/

omit [MeasurableSpace Ω] in
private lemma major (M : Mesh) (w : Ω) {s} (hs : s ∈ M.rays) :
    f s w ≤ (capPoly f M w).eval s :=
  Curve.le_canopy (fun i => f i.val w) (⟨_, hs⟩ : M.Index)

omit [MeasurableSpace Ω] in
private lemma kkt (M : Mesh) (w : Ω) (i : M.Index) {u : ℝ} (hu : f i.val w ≤ u) :
    (capPoly f M w).curv i * (capPoly f M w).eval i.val ≤ (capPoly f M w).curv i * u := by
  unfold capPoly
  by_cases hn : (Curve.canopy (fun j => f j.val w)).curv i = 0
  · simp [hn]
  rw [Curve.canopy_contact _ i hn]
  exact mul_le_mul_of_nonneg_left hu (Curve.canopy_curv ..)

lemma tracks_cap (hD : Integrable D μ) (hm : ∀ s : ℝ, 0 < s → AEMeasurable (f s) μ)
    (hb : ∀ M, ∀ᵐ w ∂μ, ‖capPoly f M w‖ ^ 2 ≤ D w) :
    ∃ g : Velocity (Slot μ), Tracks (capPoly f) g :=
  tracks hD (fun M => Curve.continuous_canopy.comp_aestronglyMeasurable (tuple hm M)) hb
    (fun M N i hi w => kkt M w i (major N w hi))

lemma Tracks.height (h : Tracks (capPoly f) g) {s : ℝ} (hs : 0 < s)
    (hm : AEMeasurable (f s) μ) (hn : 0 ≤ᵐ[μ] f s) :
    ∃ v : Slot μ, v =ᵐ[μ] f s ∧ 0 ≤ v ∧ v ≤ path g s := by
  obtain ⟨x, hx, h⟩ := h
  have he : ∀ᶠ b in atTop, f s ≤ᵐ[μ] (path (x b) s : Slot μ) := by
    filter_upwards [mesh_finally hs] with b hb
    filter_upwards [(hx b).eval s hs.le] with w hw
    rw [hw]
    exact major _ _ hb
  have hLp : MemLp (f s) 2 μ := by
    obtain ⟨b, hb⟩ := he.exists
    refine (Lp.memLp (path (x b) s)).of_le hm.aestronglyMeasurable ?_
    filter_upwards [hn, hb] with w h1 h2
    change 0 ≤ _ at h1
    rw [Real.norm_eq_abs, abs_of_nonneg h1, Real.norm_eq_abs]
    exact h2.trans (le_abs_self _)
  refine ⟨hLp.toLp _, hLp.coeFn_toLp, ?_, ?_⟩
  · exact (Lp.coeFn_nonneg _).mp (hn.trans hLp.coeFn_toLp.symm.le)
  · exact ge_of_tendsto ((continuous_path hs.le).continuousAt.tendsto.comp h)
      (he.mono fun _ hb => (Lp.coeFn_le ..).mp (hLp.coeFn_toLp.le.trans hb))

lemma Tracks.variational (h : Tracks (capPoly f) g)
    (v : Velocity (Slot μ)) (hv : ∀ s : ℝ, 0 < s → f s ≤ᵐ[μ] (path v s : Slot μ)) :
    ‖g‖ ^ 2 ≤ ⟪g, v⟫ := by
  obtain ⟨x, hx, h⟩ := h
  refine le_of_tendsto_of_tendsto' (h.norm.pow 2) (h.inner tendsto_const_nhds)
    (fun b => (hx b).support _ (fun i => ?_))
  exact (hv _ i.pos).mono (fun w => kkt _ w i)

private lemma fieldCombo (a b : ℝ) (x y : Slot μ) :
    (a • x + b • y : Slot μ) =ᵐ[μ] fun w => a • x w + b • y w := by
  refine (Lp.coeFn_add ..).trans ?_
  filter_upwards [Lp.coeFn_smul a x, Lp.coeFn_smul b y] with w hx hy
  simp only [Pi.add_apply, hx, hy, Pi.smul_apply]

lemma Tracks.profile (h : Tracks (capPoly f) g) : Cap (path g) := by
  obtain ⟨x, hx, h⟩ := h
  have ht {s : ℝ} (hs : 0 ≤ s) : Tendsto (fun b => path (x b) s) atTop (𝓝 (path g s)) :=
    (continuous_path hs).continuousAt.tendsto.comp h
  have cv : Convex ℝ (Ici (0 : ℝ)) := convex_Ici _
  refine ⟨?_, cv, ?_⟩
  · intro s hs t ht' hst
    refine le_of_tendsto_of_tendsto' (ht hs) (ht ht') (fun b => (Lp.coeFn_le ..).mp ?_)
    filter_upwards [(hx b).eval _ hs, (hx b).eval _ ht'] with w he he'
    rw [he, he']
    exact Curve.canopy_mono _ hst
  · intro s hs t ht' a c ha hc hac
    have hz := cv hs ht' ha hc hac
    refine le_of_tendsto_of_tendsto' (((ht hs).const_smul a).add ((ht ht').const_smul c))
      (ht hz) (fun b => (Lp.coeFn_le ..).mp ?_)
    filter_upwards [(hx b).eval _ hs, (hx b).eval _ ht', (hx b).eval _ hz,
      fieldCombo a c (path (x b) s) (path (x b) t)] with w he he' hz' hl
    rw [hl, he, he', hz']
    exact (Curve.canopy_concave _).2 hs ht' ha hc hac

private lemma compare {u : ℝ → Slot μ} (hu : Cap u) (h₀ : u 0 = 0)
    (hf : ∀ s : ℝ, 0 < s → f s ≤ᵐ[μ] u s) (M : Mesh) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ w ∂μ, (capPoly f M w).eval s ≤ u s w := by
  let A := insert 0 M.rays
  have pos (a : {a // a ∈ A}) : 0 ≤ a.val := by
    rcases Finset.mem_insert.1 a.property with h | h
    · exact h.ge
    · exact (M.pos _ h).le
  have hm : ∀ᵐ w ∂μ, ∀ (a : {a // a ∈ A}), a.val ≤ s → u a.val w ≤ u s w := by
    refine ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun ha => ?_))
    exact (Lp.coeFn_le ..).mpr (hu.1 (pos a) hs ha)
  have hc : ∀ᵐ w ∂μ, ∀ (a : {a // a ∈ A}) (b : M.Index), a.val ≤ s → s < b.val →
      ((b.val-s)/(b.val-a.val)) • u a.val w + ((s-a.val)/(b.val-a.val)) • u b.val w ≤ u s w := by
    refine ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr
      (fun ha => ae_all_iff.mpr (fun hb => ?_))))
    exact (fieldCombo ..).symm.le.trans
      ((Lp.coeFn_le ..).mpr (Curve.secant_under hu.2 (pos a) ha hb))
  have hz : 0 ≤ᵐ[μ] u 0 := (Lp.coeFn_nonneg _).mpr h₀.ge
  filter_upwards [hm, hc, hz, ae_all_iff.mpr (fun i : M.Index => hf _ i.pos)]
    with w hm hc hz hf
  exact Curve.canopy_compare _ hs (fun t => u t w) hz hf
    (fun a ha => hm ⟨a,ha⟩) (fun a ha b hb => hc ⟨a,ha⟩ ⟨b,hb⟩)

lemma Tracks.least (h : Tracks (capPoly f) g)
    {u : ℝ → Slot μ} (hu : Cap u) (h₀ : u 0 = 0)
    (hf : ∀ s : ℝ, 0 < s → f s ≤ᵐ[μ] u s) {s : ℝ} (hs : 0 ≤ s) :
    path g s ≤ u s := by
  obtain ⟨x, hx, h⟩ := h
  exact le_of_tendsto' ((continuous_path hs).continuousAt.tendsto.comp h)
    (fun b => (Lp.coeFn_le ..).mp (((hx b).eval s hs).le.trans (compare hu h₀ hf _ hs)))

end OAI.NumberTheory.Langlands.BlochKato.Canopy
