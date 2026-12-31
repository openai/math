module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Geometric criteria and restrictions for moving windows
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {I J : Set ℝ} {s t : Set (X 4)} {g : X 4 → Mat 4} {σ : ℝ}

/-! ## Topology of slabs and windows -/

lemma slab_Icc_thick {a b : ℝ} (hab : a < b) :
    slab (Icc a b) ⊆ closure (interior (slab (Icc a b))) := /-impl-/ by
  rw [show slab _ = (fun x : X 4 => x 0) ⁻¹' Icc a b from rfl,
    ← (isOpenMap_eval _).preimage_interior_eq_interior_preimage (continuous_apply _),
    interior_Icc]
  intro x hx
  apply (isOpenMap_eval _).preimage_closure_subset_closure_preimage
  rw [closure_Ioo hab.ne]
  exact hx

lemma tendsto_slab_cons {a : ℝ} (ha : a ∈ I) (y : X 3) :
    Tendsto (X.cons a) (𝓝 y) (𝓝[slab I] (X.cons a y)) := /-impl-/
  tendsto_nhdsWithin_iff.mpr
    ⟨(show ContinuousAt (X.cons a) y by fun_prop), .of_forall fun _ => ha⟩

lemma slice_lim {x : X 4} (hx : x ∈ slab I) :
    Tendsto (X.cons (x 0)) (𝓝 x.tail) (𝓝[slab I] x) := /-impl-/ by
  simpa using tendsto_slab_cons (show x 0 ∈ I from hx) x.tail

namespace Energy
open Extensions

theorem Window.cut_open (h : Window I s) {a : ℝ} (ha : a ∈ I) :
    IsOpen (cut s a) := /-impl-/
  isOpen_iff_mem_nhds.mpr fun y hy => tendsto_slab_cons ha y (h.nhds _ hy)

theorem Window.inter (hs : Window I s)
    (ht : ∀ x ∈ s ∩ t, t ∈ 𝓝[s] x) : Window I (s ∩ t) := /-impl-/ by
  refine ⟨inter_subset_left.trans hs.sub, fun x hx => ?_, hs.bounded.subset inter_subset_left⟩
  have h := hs.nhds _ hx.1
  exact inter_mem h (nhdsWithin_le_iff.mpr h (ht x hx))

theorem Window.restrict (h : Window I s) (hJI : J ⊆ I) :
    Window J (s ∩ slab J) := /-impl-/ by
  exact ⟨inter_subset_right, fun x hx => inter_mem
    (nhdsWithin_mono x (show slab J ⊆ slab I from fun _ h => hJI h) (h.nhds x hx.1))
    self_mem_nhdsWithin,
    h.bounded.subset inter_subset_left⟩

lemma Window.relative (hw : Window I s) :
    ∃ u, IsOpen u ∧ s = u ∩ slab I := /-impl-/ by
  refine ⟨interior (s ∪ (slab I)ᶜ), isOpen_interior, Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_, hw.sub hx⟩
    filter_upwards [eventually_nhdsWithin_iff.mp (hw.nhds x hx)] with _ h using
      or_iff_not_imp_right.mpr (fun hn => h (not_not.mp hn))
  · exact fun _ hx => (interior_subset hx.1).resolve_right (not_not.mpr hx.2)

lemma Window.measurable (hw : Window I s) (hi : MeasurableSet I) :
    MeasurableSet s := /-impl-/ by
  obtain ⟨u, hu, rfl⟩ := hw.relative
  exact hu.measurableSet.inter (hi.preimage (measurable_pi_apply 0))

lemma Window.thick {a b : ℝ} (hw : Window (Icc a b) s) (hab : a < b) :
    s ⊆ closure (interior s) := /-impl-/ by
  obtain ⟨u, hu, rfl⟩ := hw.relative
  rw [interior_inter, hu.interior_eq]
  exact fun _ hx => hu.inter_closure ⟨hx.1, slab_Icc_thick hab hx.2⟩

/-! ## Escape criterion -/

theorem Escapes.inter (hs : Escapes g σ s) (ht : Escapes g σ t) :
    Escapes g σ (s ∩ t) := /-impl-/ by
  intro x hx hn v hv
  by_cases hm : x ∈ s
  · exact (ht x (closure_mono inter_subset_right hx) (fun h => hn ⟨hm, h⟩) v hv).mono
      fun _ h he => h he.2
  · exact (hs x (closure_mono inter_subset_left hx) hm v hv).mono fun _ h he => h he.1

theorem Escapes.restrict (h : Escapes g σ s) (ht : IsClosed t) :
    Escapes g σ (s ∩ t) := /-impl-/ by
  exact h.inter fun x hx hn => (hn (ht.closure_subset hx)).elim

lemma tendsto_ray_right (x v : X 4) :
    Tendsto (fun r : ℝ => x + r • v) (𝓝[>] 0) (𝓝 x) := /-impl-/ by
  simpa using ((hasDerivAt_affine x v 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))

/-- A differentiable support barrier, active only at the point, suffices.
No assumptions at points inside the domain. -/
theorem Escapes.of_barrier
    (hb : ∀ x ∈ closure s, x ∉ s →
      ∃ f : X 4 → ℝ, DifferentiableAt ℝ f x ∧
        (∀ᶠ y in 𝓝[s] x, f y ≤ f x) ∧
        ∀ v, Timelike (g x) dtCov v → 0 < σ * fderiv ℝ f x v) :
    Escapes g σ s := /-impl-/ by
  intro x hx hn v hv
  obtain ⟨f, hf, hs, h⟩ := hb x hx hn
  have d := Outflow.rises (hf.along_line (σ • v)).hasDerivWithinAt
    (by rw [map_smul]; exact h v hv)
  simp only [zero_smul, add_zero] at d
  filter_upwards [d, (tendsto_ray_right x (σ • v)).eventually
    (eventually_nhdsWithin_iff.mp hs)] with t ht he hm
  exact ht.not_ge (he (by rw [smul_smul, mul_comm]; exact hm))

theorem escapes_zero : Escapes g 0 s := /-impl-/ by
  intro x hx hn v hv; simpa

end Energy

/-! ## Getting escape from outflow -/

variable {p : X 4 → WP} {D : ℝ → Set (X 3)}

/-- The timelike-arc condition with arbitrary parametrizing interval. -/
lemma Outflow.backOn (h : Outflow p I D)
    {a b : ℝ} (hab : a ≤ b)
    (x v : ℝ → X 4) (hx : MapsTo x (Icc a b) (slab I))
    (c : ContinuousOn v (Icc a b))
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t ∧
      Timelike (p (x t)).metric dtCov (v t))
    (hb : x b ∈ tube D) : x a ∈ tube D := /-impl-/ by
  rcases hab.eq_or_lt with rfl | lt
  · exact hb
  have pos := sub_pos.mpr lt
  let f := fun r : ℝ => a + r • (b-a)
  have d (r) : HasDerivAt f (b-a) r := hasDerivAt_affine _ _ _
  have m : MapsTo f (Icc 0 1) (Icc a b) := fun r mr =>
    ⟨le_add_of_nonneg_right (mul_nonneg mr.1 pos.le),
      add_le_of_le_sub_left (mul_le_of_le_one_left pos.le mr.2)⟩
  rw [← show f 0 = a by simp [f]]
  refine h.back (x ∘ f) (fun r => (b-a) • v (f r)) (hx.comp m) ?_ ?_ (by simpa [f])
  · exact (continuousOn_const (c := b-a)).smul (c.comp
      (fun r _ => (d r).continuousAt.continuousWithinAt) m)
  · intro r mr
    obtain ⟨dx, tl⟩ := hv _ (m mr)
    exact ⟨dx.scomp _ (d r).hasDerivWithinAt m, tl.smul pos⟩

/-- Backward projection, locally about x, along lines parallel to v. -/
lemma Outflow.back_parallel (h : Outflow p I D)
    (hp : Energy.Regular p (slab I)) (hc : I.OrdConnected)
    {x v} (hx : x ∈ slab I) (hv : Timelike (p x).metric dtCov v) :
    ∀ᶠ w in 𝓝 (x, (0 : ℝ)), 0 ≤ w.2 → w.1 ∈ slab I → w.1 + w.2 • v ∈ slab I ∩ tube D →
      w.1 ∈ tube D := /-impl-/ by
  have cont := (hp.good x hx).cAt_metric.continuousAt.comp (hp.smooth x hx).continuousAt
  have lim : Tendsto (fun w => w.1 + w.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    have c : Continuous (fun w : X 4 × ℝ => w.1 + w.2 • v) := by fun_prop
    simpa using c.tendsto (x, 0)
  obtain ⟨u, hu, s, hs, box⟩ := mem_nhds_prod_iff.mp
    (((cont.tendsto.comp lim).prodMk_nhds tendsto_const_nhds).eventually hv.eventually)
  obtain ⟨l, r, hl, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  filter_upwards [prod_mem_nhds hu (gt_mem_nhds hl.2)]
  rintro ⟨y, t⟩ ⟨yu, tr⟩ ht ym ⟨zm, zt⟩
  suffices y + (0 : ℝ) • v ∈ tube D by simpa
  refine h.backOn ht (fun s => y + s • v) (fun _ => v) ?_ continuousOn_const ?_ zt
  · intro s m
    have pos : 0 ≤ v 0 := le_of_lt (by simpa using hv.2)
    exact hc.out ym zm ⟨le_add_of_nonneg_right (mul_nonneg m.1 pos),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right m.2 pos)⟩
  · intro s m
    exact ⟨(hasDerivAt_affine _ _ _).hasDerivWithinAt, @box (y, s)
      ⟨yu, sub ⟨hl.1.trans_le m.1, m.2.trans_lt tr⟩⟩⟩

namespace Energy

theorem escapes_outflow (h : Outflow p I D) (hp : Regular p (slab I))
    (hI : IsClosed I) (hc : I.OrdConnected) :
    Escapes (fun x => (p x).metric) 1 (slab I ∩ tube D) := /-impl-/ by
  intro x hx hn v hv
  have hm : x ∈ slab I :=
    (hI.preimage (continuous_apply 0)).closure_subset (closure_mono inter_subset_left hx)
  simp only [one_mul]
  have lim : Tendsto (fun t : ℝ => (x, t)) (𝓝[>] 0) (𝓝 (x, 0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, lim.eventually (h.back_parallel hp hc hm hv)]
    with t ht step endMem
  exact hn ⟨hm, step (le_of_lt ht) hm endMem⟩

end Energy

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
