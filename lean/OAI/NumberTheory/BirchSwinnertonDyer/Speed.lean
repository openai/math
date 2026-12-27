module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirCore

/-! # Metric differential: elementary facts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MetricSpace M]
  {f : E → M} {x u v : E} {K : ℝ≥0}

lemma speed_eq {a : ℝ}
    (h : Tendsto (fun t : ℝ ↦ dist (f (x + t • v)) (f x) / t)
      (𝓝[>] 0) (𝓝 a)) : speed f x v = a := h.limUnder_eq

lemma tendsto_add_tangent {ι : Type*} {l : Filter ι} {t : ι → ℝ} {U : ι → E}
    (x : E) (ht : Tendsto t l (𝓝[>] 0)) (hu : Tendsto U l (𝓝 u)) :
    Tendsto (fun i ↦ x + t i • U i) l (𝓝 x) := by
  simpa using (tendsto_const_nhds (x:=x)).add ((ht.mono_right nhdsWithin_le_nhds).smul hu)

lemma tendsto_ray (x v : E) : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
  tendsto_add_tangent x tendsto_id tendsto_const_nhds

lemma speed_congr {g : E → M} (h : f =ᶠ[𝓝 x] g) : speed f x = speed g x := by
  funext v
  unfold speed limUnder
  rw [Filter.map_congr (m₂:=fun t : ℝ ↦ dist (g (x+t • v)) (g x) / t)]
  filter_upwards [(tendsto_ray x v).eventually h] with t ht
  rw [ht,h.eq_of_nhds]

@[simp] lemma speed_zero : speed f x 0 = 0 := speed_eq (by simp)


lemma hasSpeed_of {s : E → ℝ}
    (h : ∀ u v, Tendsto (fun p : ℝ × E × E ↦
      dist (f (x + p.1 • p.2.1)) (f (x + p.1 • p.2.2)) / p.1)
      ((𝓝[>] 0) ×ˢ (𝓝 u ×ˢ 𝓝 v)) (𝓝 (s (u - v)))) :
    HasSpeed f x ∧ speed f x = s := by
  have he : speed f x = s := by
    funext v
    apply speed_eq
    simpa [Function.comp_def] using (h v 0).comp
      (tendsto_id.prodMk (tendsto_const_nhds.prodMk tendsto_const_nhds))
  exact ⟨by unfold HasSpeed; rw [he]; exact h,he⟩

namespace HasSpeed
variable (hf : HasSpeed f x)
include hf

lemma tendsto {ι : Type*} {l : Filter ι} {t : ι → ℝ} {U V : ι → E}
    (ht : Tendsto t l (𝓝[>] 0)) (hu : Tendsto U l (𝓝 u)) (hv : Tendsto V l (𝓝 v)) :
    Tendsto (fun i ↦ dist (f (x+t i • U i)) (f (x+t i • V i)) / t i)
      l (𝓝 (speed f x (u-v))) := by
  have H := (hf u v).comp (ht.prodMk (hu.prodMk hv))
  exact H

lemma tendsto_pair (u v : E) :
    Tendsto (fun t : ℝ ↦ dist (f (x+t • u)) (f (x+t • v)) / t)
      (𝓝[>] 0) (𝓝 (speed f x (u-v))) :=
  hf.tendsto tendsto_id tendsto_const_nhds tendsto_const_nhds


lemma tendsto_speed (v : E) :
    Tendsto (fun t : ℝ ↦ dist (f (x+t • v)) (f x) / t)
      (𝓝[>] 0) (𝓝 (speed f x v)) := by simpa using hf.tendsto_pair v 0

lemma congr {g : E → M} (h : f =ᶠ[𝓝 x] g) : HasSpeed g x := by
  intro u v
  rw [← speed_congr h]
  apply (hf u v).congr'
  filter_upwards [(tendsto_add_tangent x tendsto_fst tendsto_snd.fst).eventually h,
    (tendsto_add_tangent x tendsto_fst tendsto_snd.snd).eventually h] with p hu hv
  rw [hu,hv]

lemma nonneg (v : E) : 0 ≤ speed f x v :=
  ge_of_tendsto (hf.tendsto_speed v) (eventually_mem_nhdsWithin.mono
    (fun _ (ht : 0 < _) ↦ div_nonneg dist_nonneg ht.le))

lemma neg (v : E) : speed f x (-v) = speed f x v := by
  refine tendsto_nhds_unique ?_ (hf.tendsto_speed v)
  simpa [dist_comm] using hf.tendsto_pair 0 v

lemma add_le (u v : E) : speed f x (u+v) ≤ speed f x u + speed f x v := by
  have h := hf.tendsto_pair (u+v) v
  rw [add_sub_cancel_right] at h
  refine le_of_tendsto_of_tendsto (hf.tendsto_speed _) (h.add (hf.tendsto_speed _)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) ht.le


lemma smul (a : ℝ) (v : E) : speed f x (a • v) = |a| * speed f x v := by
  have hpos (b : ℝ) (hb : 0 < b) : speed f x (b • v) = b * speed f x v := by
    have ht : Tendsto (fun t ↦ t*b) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using (tendsto_id.mono_right (nhdsWithin_le_nhds (a:=(0:ℝ)))).mul_const b,
        eventually_mem_nhdsWithin.mono (fun _ h ↦ mul_pos h hb)⟩
    refine tendsto_nhds_unique (hf.tendsto_speed _) (((hf.tendsto_speed v).comp ht).const_mul b |>.congr ?_)
    intro t
    simp only [smul_smul, Function.comp_apply]
    rw [mul_comm b (_ / _), ← div_div, div_mul_cancel₀ _ hb.ne']
  rcases lt_trichotomy 0 a with ha|ha|ha
  · rw [hpos a ha,abs_of_pos ha]
  · simp [← ha]
  · rw [abs_of_neg ha, ← hpos (-a) (neg_pos.mpr ha), neg_smul, hf.neg]

def seminorm (hf : HasSpeed f x) : Seminorm ℝ E where
  toFun := speed f x
  map_zero' := speed_zero
  add_le' := hf.add_le
  neg' := hf.neg
  smul' := hf.smul

@[simp] lemma coe_seminorm : ⇑hf.seminorm = speed f x := rfl


lemma continuous : Continuous (speed f x) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨r,hr,hre⟩ := exists_between hε
  have h : Tendsto (fun p : ℝ × E ↦ dist (f (x+p.1 • p.2)) (f x) / p.1)
      ((𝓝[>] 0) ×ˢ 𝓝 v) (𝓝 (speed f x v)) := by
    simpa using hf.tendsto tendsto_fst (tendsto_snd (g:=𝓝 v)) (tendsto_const_nhds (x:=(0:E)))
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp (h (closedBall_mem_nhds _ hr))
  filter_upwards [ht] with w hw
  refine lt_of_le_of_lt (mem_closedBall.mp (isClosed_closedBall.mem_of_tendsto (hf.tendsto_speed w) ?_)) hre
  exact mem_of_superset hs fun y hy ↦ @hst (y,w) ⟨hy,hw⟩

lemma bound {K : ℝ} (h : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ K * dist y x) (v : E) :
    speed f x v ≤ K * ‖v‖ := by
  apply le_of_tendsto (hf.tendsto_speed v)
  filter_upwards [(tendsto_ray x v).eventually h, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.le] at ht
  exact (div_le_iff₀ ht').mpr (ht.trans (by ring_nf; exact le_rfl))

lemma bound_lip {s : Set E} (hs : s ∈ 𝓝 x) (h : LipschitzOnWith K f s) (v : E) :
    speed f x v ≤ K * ‖v‖ :=
  hf.bound (mem_of_superset hs fun y hy ↦ h.dist_le_mul y hy x (mem_of_mem_nhds hs)) v

end HasSpeed

lemma tangent_fderiv {ι : Type*} {l : Filter ι} {t : ι → ℝ} {U : ι → E}
    {g : E → F} {L : E →L[ℝ] F} (hg : HasFDerivAt g L x)
    (ht : Tendsto t l (𝓝[>] 0)) (hu : Tendsto U l (𝓝 u)) :
    Tendsto (fun i ↦ (t i)⁻¹ • (g (x+t i • U i) - g x)) l (𝓝 (L u)) := by
  refine (hasFDerivWithinAt_univ.mpr hg).lim ?_ (Eventually.of_forall fun _ ↦ trivial) ?_
  · simpa using (ht.mono_right nhdsWithin_le_nhds).smul hu
  · refine hu.congr' ?_
    filter_upwards [ht.eventually eventually_mem_nhdsWithin] with i (hi : 0 < t i)
    rw [inv_smul_smul₀ hi.ne']

lemma hasSpeed_id (x : E) : HasSpeed id x ∧ speed id x = norm := by
  refine hasSpeed_of fun u v ↦ ?_
  apply (tendsto_snd.fst.sub tendsto_snd.snd).norm.congr'
  filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with p (hp : 0 < p.1)
  simp [dist_eq_norm, ← smul_sub,norm_smul,abs_of_pos hp,mul_div_cancel_left₀ _ hp.ne']


section
variable {g : E → F} {L : E →L[ℝ] F} {f : F → M}

lemma HasSpeed.comp_eq (hf : HasSpeed f (g x)) (hg : HasFDerivAt g L x) :
    HasSpeed (f ∘ g) x ∧ speed (f ∘ g) x = fun v ↦ speed f (g x) (L v) := by
  refine hasSpeed_of fun u v ↦ ?_
  rw [map_sub]
  apply (hf.tendsto tendsto_fst (tangent_fderiv hg tendsto_fst tendsto_snd.fst)
    (tangent_fderiv hg tendsto_fst tendsto_snd.snd)).congr'
  filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with p (hp : 0 < p.1)
  simp [smul_inv_smul₀ hp.ne']

lemma HasSpeed.comp (hf : HasSpeed f (g x)) (hg : HasFDerivAt g L x) : HasSpeed (f ∘ g) x :=
  (hf.comp_eq hg).1

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.HasFDerivAt.hasSpeed (hg : HasFDerivAt g L x) : HasSpeed g x :=
  (hasSpeed_id _).1.comp hg

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.HasFDerivAt.speed_eq (hg : HasFDerivAt g L x) (v : E) :
    speed g x v = ‖L v‖ := by
  simpa [(hasSpeed_id _).2] using congrFun ((hasSpeed_id _).1.comp_eq hg).2 v

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
