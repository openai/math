module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones

-- internal

/-!
# Outflow barriers: change of variables and application on the torus

The barrier criterion is a local test in one copy of a spacetime
domain. Our wave theory uses torus domains specified slice by slice.
We implement the simple bridge, assuming the slice interior is cut
out by spacetime interior (accordingly on slab endpoints). This applies
in particular with horizontal cones.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false

open Set Filter Topology

variable {D D' : Set (X 4)}

namespace Barrier

variable {m : Mat 4} {x y : X 4}

lemma smaller (h : Barrier D m x) (hs : D' ⊆ D) : Barrier D' m x := by
  obtain ⟨f, hf, hmax, hpos⟩ := h
  exact ⟨f, hf, hmax.filter_mono (nhdsWithin_mono x hs), hpos⟩

private lemma change_domain {n : Mat 4} {g : X 4 → X 4} (h : Barrier D m x)
    (hg : DifferentiableAt ℝ g y) (he : g y = x)
    (hm : ∀ᶠ z in 𝓝[D'] y, g z ∈ D)
    (hp : ∀ v, Timelike n dtCov v → Timelike m dtCov (fderiv ℝ g y v)) :
    Barrier D' n y := by
  subst x
  obtain ⟨f, hf, hmax, hpos⟩ := h
  have hm' : Tendsto g (𝓝[D'] y) (𝓝[D] (g y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt.continuousWithinAt, hm⟩
  refine ⟨f ∘ g, hf.comp _ hg, hm'.eventually hmax, fun v hv => ?_⟩
  rw [fderiv_comp _ hf hg]
  exact hpos _ (hp _ hv)

variable {f g : X 4 → X 4} {M : X 4 → Mat 4}

private lemma timelike (ht : ∀ p, f p 0 = p 0) (hf : DifferentiableAt ℝ f x) (v : X 4) :
    Timelike (pullMetric f M x) dtCov v ↔
      Timelike (M (f x)) dtCov (fderiv ℝ f x v) := by
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have d := L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [show L ∘ f = (L : X 4 → ℝ) from funext ht] at d
  have he : fderiv ℝ f x v 0 = v 0 :=
    DFunLike.congr_fun (d.unique L.hasFDerivAt) v
  simp only [Timelike, pullMetric, Mat.pull_bil, jac_mv, dtCov, single_dotProduct, he]

lemma pull (h : Barrier (f '' D) (M (f x)) (f x))
    (ht : ∀ p, f p 0 = p 0) (hf : DifferentiableAt ℝ f x) :
    Barrier D (pullMetric f M x) x :=
  h.change_domain hf rfl (mem_of_superset self_mem_nhdsWithin (fun _ => mem_image_of_mem f))
    fun v => (timelike ht hf v).mp

lemma push_local (h : Barrier D (pullMetric f M x) x)
    (ht : ∀ p, f p 0 = p 0) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (hi : g (f x) = x)
    (he : f ∘ g =ᶠ[𝓝 (f x)] id)
    (hm : ∀ᶠ z in 𝓝[D'] (f x), g z ∈ D) :
    Barrier D' (M (f x)) (f x) := by
  refine h.change_domain hg hi hm (fun v hv => (timelike ht hf _).mpr ?_)
  have d := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rwa [hi]) hg, fderiv_id, hi] at d
  rw [show fderiv ℝ f x (fderiv ℝ g (f x) v) = v from DFunLike.congr_fun d v]
  exact hv

/-- Push a barrier through a time-preserving coordinate map. -/
lemma push (h : Barrier D (pullMetric f M x) x)
    (ht : ∀ p, f p 0 = p 0) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (hi : Function.LeftInverse g f)
    (hi' : Function.LeftInverse f g) :
    Barrier (f '' D) (M (f x)) (f x) := by
  apply h.push_local ht hf hg (hi x) (Eventually.of_forall hi')
  refine mem_of_superset self_mem_nhdsWithin ?_
  rintro _ ⟨p, hp, rfl⟩
  change g (f p) ∈ D
  rwa [hi p]

end Barrier

/-! ## Through alignment (local in time) -/

section

open Source

variable {c : Config} {z : ℝ → Pose c} {x y : X 4} {M : X 4 → Mat 4}

private lemma near_chart (hz : CAt 1 z (y 0)) (hv : (z (y 0)).Valid) :
    ∀ᶠ p in 𝓝 y, chart z (unchart z p) = p ∧
      (p ∈ chart z '' D ↔ unchart z p ∈ D) := /-impl-/ by
  have hc : Continuous (fun p : X 4 => p 0) := continuous_apply _
  filter_upwards [hc.continuousAt.eventually
    (hz.continuousAt.eventually hv.eventually)] with p hp
  refine ⟨chart_unchart hp, ?_, fun h => ⟨_, h, chart_unchart hp⟩⟩
  rintro ⟨q, hq, rfl⟩
  rw [chart_time] at hp
  rwa [unchart_chart hp]

lemma Barrier.chart (h : Barrier D (pullMetric (Source.chart z) M x) x)
    (hz : CAt 1 z (x 0)) (hv : (z (x 0)).Valid) :
    Barrier (Source.chart z '' D) (M (Source.chart z x)) (Source.chart z x) := /-impl-/ by
  have hz' : CAt 1 z (Source.chart z x 0) := by rwa [chart_time]
  have hv' : (z (Source.chart z x 0)).Valid := by rwa [chart_time]
  have he := near_chart (D := D) hz' hv'
  exact h.push_local (chart_time z)
    ((chart_reg hz hv).differentiableAt (by trivial))
    ((unchart_reg hz' hv').differentiableAt (by trivial)) (unchart_chart hv)
    (he.mono fun _ hp => hp.1)
    (eventually_nhdsWithin_iff.mpr (he.mono fun _ hp => hp.2.mp))

lemma unchart_frontier (hy : y ∈ frontier (chart z '' D))
    (hz : CAt 1 z (y 0)) (hv : (z (y 0)).Valid) :
    unchart z y ∈ frontier D := /-impl-/ by
  have he := near_chart (D := D) hz hv
  have hc := (unchart_reg hz hv).continuousAt
  constructor
  · refine mem_closure_of_frequently_of_tendsto ?_ hc
    exact ((mem_closure_iff_frequently.mp hy.1).and_eventually he).mono fun _ h =>
      h.2.2.mp h.1
  · exact fun h => hy.2 (mem_interior_iff_mem_nhds.mpr
      (((hc.eventually (mem_interior_iff_mem_nhds.mp h)).and he).mono
        fun _ h => h.2.2.mpr h.1))

lemma barrier_chart (hy : y ∈ frontier (chart z '' D))
    (hz : CAt 1 z (y 0)) (hv : (z (y 0)).Valid)
    (hb : ∀ x ∈ frontier D, x 0 = y 0 → Barrier D (pullMetric (chart z) M x) x) :
    Barrier (chart z '' D) (M y) y := /-impl-/ by
  have h := hb _ (unchart_frontier hy hz hv) (unchart_time z y)
  rw [← chart_unchart hv]
  exact h.chart (by rwa [unchart_time]) (by rwa [unchart_time])

end

/-! ## Outflow -/

open Wave Torus

variable {I : Set ℝ} {q : X 4 → WP}

/-- Outflow on the torus from barriers in the central copy. -/
lemma outflow_barrier
    (hs : ∀ t ∈ I, interior (X.cons t ⁻¹' D) = X.cons t ⁻¹' interior D)
    (hp : ∀ t ∈ I, Per (slice q t))
    (hb : ∀ x ∈ frontier D, x 0 ∈ I → Barrier D (q x).metric x) :
    Outflow q I (fun t => X.cons t ⁻¹' D) := by
  let move (k : Z 3) (x : X 4) := x + X.cons 0 (step k)
  have place k x : X.cons (x 0) (x.tail + step k) = move k x := by
    rw [← add_zero (x 0), X.cons_add, X.cons_tail]
  have mem (x) (hx : x ∈ slab I) :
      x ∈ tube (fun t => X.cons t ⁻¹' D) ↔ ∃ k, move k x ∈ interior D := by
    change (∃ k, x.tail + step k ∈ interior (X.cons (x 0) ⁻¹' D)) ↔ _
    simp only [hs _ hx, mem_preimage, place]
  have stay k x (hx : x ∈ slab I) : move k x ∈ slab I := by
    change (move k x) 0 ∈ I
    rwa [← place, X.cons_zero]
  have per k x (hx : x ∈ slab I) : q (move k x) = q x := by
    have e : q (X.cons _ _) = q (X.cons _ _) := hp _ hx x.tail k
    rwa [place, X.cons_tail] at e
  constructor
  · intro x hx h
    obtain ⟨k, hk⟩ := (mem x hx).mp h
    have hc : Continuous (move k) := continuous_id.add continuous_const
    exact mem_nhdsWithin_iff_eventually.mpr
      ((hc.continuousAt.eventually (isOpen_interior.eventually_mem hk)).mono
        fun y hy hys => (mem _ hys).mpr ⟨k, hy⟩)
  · intro x v hx _ hd hend
    obtain ⟨k, hk⟩ := (mem _ (hx (right_mem_Icc.mpr zero_le_one))).mp hend
    refine (mem _ (hx (left_mem_Icc.mpr zero_le_one))).mpr ⟨k, ?_⟩
    refine arc_back_of_barrier (g := fun y => (q y).metric) (x := move k ∘ x) (v := v)
      (fun _ _ h => mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds h)) ?_
      (fun _ ht => stay k _ (hx ht)) ?_ hk
    · intro y hy hcl hn
      have sub : slab I ∩ interior D ⊆ D := inter_subset_right.trans interior_subset
      exact (hb y ⟨closure_mono sub hcl, hn⟩ hy).smaller sub
    · intro t ht
      rw [Function.comp_apply, per k _ (hx ht)]
      exact ⟨(hd t ht).1.add_const _, (hd t ht).2⟩

lemma HCones.outflow {δ : ℝ} (h : HCones D δ) (hd : 0 < δ)
    (hp : ∀ t ∈ I, Per (slice q t))
    (hb : ∀ x ∈ frontier D, x 0 ∈ I → Barrier D (q x).metric x) :
    Outflow q I (fun t => X.cons t ⁻¹' D) := /-impl-/
  outflow_barrier (fun t _ => h.interior_slice hd t) hp hb

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
