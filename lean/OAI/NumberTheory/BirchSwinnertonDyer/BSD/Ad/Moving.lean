module
public import Mathlib.MeasureTheory.Integral.CircleAverage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.UL

/-!
# Continuous ultrafilter convergence

Diagonal principle and locally uniform convergence from moving points.
Also convenience lemmas for circle averages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set Filter
open scoped Topology

variable {I X Y Z : Type*} {l : Ultrafilter I}

section

variable {k : Filter X}

/-- Diagonal selection gives joint convergence in product with
a countably generated filter. -/
theorem joint_ultra (hl : ∃ f : I → ℕ, Tendsto f (l : Filter I) atTop)
    [k.IsCountablyGenerated] {P : I → X → Prop}
    (h : ∀ x : I → X, Tendsto x l k → ∀ᶠ i in l, P i (x i)) :
    ∀ᶠ z in (l : Filter I) ×ˢ k, P z.1 z.2 := by
  obtain ⟨s,hs⟩ := k.exists_antitone_basis
  by_contra bad
  have hbad (n) : ∀ᶠ i in l, ∃ x ∈ s n, ¬ P i x := by
    refine Ultrafilter.frequently_iff_eventually.mp (fun hh => bad ?_)
    push Not at hh
    exact eventually_prod_iff.mpr ⟨_,hh,_,hs.toHasBasis.mem_of_mem (i:=n) trivial,
      fun hx _ hy => hx _ hy⟩
  obtain ⟨_,x,_⟩ := (hbad 0).exists
  obtain ⟨f,hf⟩ := CAT.UL.diagonal hl (fun _ => x)
    (fun n i x => x ∈ s n ∧ ¬ P i x) (fun n => (hbad n).mono fun _ =>
      Exists.imp fun _ hx _ hm => ⟨hs.antitone hm.le hx.1,hx.2⟩)
  have hf' := h f (hs.toHasBasis.tendsto_right_iff.mpr fun n _ => (hf n).mono fun _ => And.left)
  obtain ⟨_,hx,_,hn⟩ := (hf'.and (hf 0)).exists
  exact hn hx

theorem tendsto_joint_ultra (hl : ∃ f : I → ℕ, Tendsto f (l : Filter I) atTop)
    [k.IsCountablyGenerated] {F : I → X → Y} {v : Filter Y}
    (h : ∀ x : I → X, Tendsto x l k → Tendsto (fun i => F i (x i)) l v) :
    Tendsto (Function.uncurry F) ((l : Filter I) ×ˢ k) v :=
  tendsto_def.2 fun s hs => joint_ultra (P:=fun i x => F i x ∈ s) hl (fun x hx => h x hx hs)

end

section

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Passing through moving parameters in a set. -/
def Passes (F : I → X → Y) (f : X → Y) (l : Ultrafilter I) (s : Set X) :=
  ∀ x ∈ s, ∀ z : I → X, Tendsto z l (𝓝[s] x) →
    Tendsto (fun i => F i (z i)) l (𝓝 (f x))

namespace Passes

variable {F : I → X → Y} {f : X → Y} {s : Set X} (h : Passes F f l s)
include h

theorem tendsto {x} (hx : x ∈ s) : Tendsto (fun i => F i x) l (𝓝 (f x)) :=
  h x hx _ (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_const_nhds (Eventually.of_forall fun _ => hx))

theorem mono {t} (ht : t ⊆ s) : Passes F f l t :=
  fun _ hx _ hz => h _ (ht hx) _ (hz.mono_right (nhdsWithin_mono _ ht))

theorem comp [TopologicalSpace Z] {G : I → Z → X} {g : Z → X} {t}
    (hg : Passes G g l t) (m : MapsTo g t s) (m' : ∀ᶠ i in l, MapsTo (G i) t s) :
    Passes (fun i => F i ∘ G i) (f ∘ g) l t := by
  intro x hx z hz
  refine h _ (m hx) (fun i => G i (z i)) (tendsto_nhdsWithin_iff.mpr ⟨hg x hx z hz,?_⟩)
  filter_upwards [m', hz.eventually self_mem_nhdsWithin] with i hm hi using hm hi

variable [FirstCountableTopology X]
variable (hl : ∃ f : I → ℕ, Tendsto f (l : Filter I) atTop)
include hl

theorem joint {x} (hx : x ∈ s) :
    Tendsto (Function.uncurry F) ((l : Filter I) ×ˢ 𝓝[s] x) (𝓝 (f x)) :=
  tendsto_joint_ultra hl (h x hx)

theorem continuousOn [RegularSpace Y] : ContinuousOn f s := by
  intro x hx
  refine (closed_nhds_basis (f x)).tendsto_right_iff.mpr ?_
  rintro t ⟨ht,hc⟩
  obtain ⟨a,ha,b,hb,w⟩ := eventually_prod_iff.mp ((h.joint hl hx).eventually ht)
  filter_upwards [hb, self_mem_nhdsWithin] with y hy hys
  exact hc.mem_of_tendsto (h.tendsto hys) (ha.mono fun _ hi => w hi hy)

end Passes
end

namespace Passes

variable [TopologicalSpace X] [FirstCountableTopology X] [UniformSpace Y]
variable {F : I → X → Y} {f : X → Y} {s : Set X} (h : Passes F f l s)
variable (hl : ∃ f : I → ℕ, Tendsto f (l : Filter I) atTop)
include h hl

theorem locally_uniform : TendstoLocallyUniformlyOn F f l s :=
  tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun _ hx =>
    (((h.continuousOn hl _ hx).tendsto.comp tendsto_snd).prodMk_nhds (h.joint hl hx)).mono_right
      (nhds_le_uniformity _)

theorem uniform (hs : IsCompact s) : TendstoUniformlyOn F f l s :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp (h.locally_uniform hl)

end Passes

section

open Real Metric
variable {c : ℂ} {r : ℝ} {f g : ℂ → ℝ} {F : I → ℂ → ℝ}

theorem disk_mean_dist_le (hr : 0 ≤ r) (hf : CircleIntegrable f c r)
    (hg : CircleIntegrable g c r)
    {d : ℝ} (hd : ∀ z ∈ sphere c r, dist (f z) (g z) ≤ d) :
    dist (circleAverage f c r) (circleAverage g c r) ≤ d := by
  simp only [Real.dist_eq, abs_sub_le_iff] at hd ⊢
  rw [← circleAverage_fun_sub hf hg, ← circleAverage_fun_sub hg hf]
  constructor
  · apply circleAverage_mono_on_of_le_circle (hf.sub hg)
    rw [abs_of_nonneg hr]
    exact fun z hz => (hd z hz).1
  · apply circleAverage_mono_on_of_le_circle (hg.sub hf)
    rw [abs_of_nonneg hr]
    exact fun z hz => (hd z hz).2

theorem tendsto_disk_mean {v : Filter I} (hr : 0 ≤ r)
    (h : TendstoUniformlyOn F f v (sphere c r))
    (hc : ∀ᶠ i in v, ContinuousOn (F i) (sphere c r)) :
    Tendsto (fun i => circleAverage (F i) c r) v (𝓝 (circleAverage f c r)) := by
  rcases eq_or_ne v ⊥ with rfl | hv
  · exact tendsto_bot
  have : v.NeBot := ⟨hv⟩
  have hf := (h.continuousOn hc.frequently).circleIntegrable hr
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε), hc] with i hi hc
  rw [dist_comm]
  exact (disk_mean_dist_le hr hf (hc.circleIntegrable hr)
    (fun z hz => (hi z hz).le)).trans_lt (half_lt_self hε)

theorem Passes.disk_mean (h : Passes F f l (sphere c r))
    (hl : ∃ e : I → ℕ, Tendsto e (l : Filter I) atTop)
    (hr : 0 ≤ r) (hc : ∀ᶠ i in l, ContinuousOn (F i) (sphere c r)) :
    Tendsto (fun i => circleAverage (F i) c r) l (𝓝 (circleAverage f c r)) :=
  tendsto_disk_mean hr (h.uniform hl (isCompact_sphere ..)) hc

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
