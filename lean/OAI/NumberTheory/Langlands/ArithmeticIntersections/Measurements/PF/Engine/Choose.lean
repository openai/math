module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Tuning a plan
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Filter _root_.MeasureTheory Wide Meters
open scoped Topology

variable {I J W L : Type} {K : GField}

private lemma tendsto_aperture {m : Model I J W} [Finite W] [Nonempty W]
    (hm : m.Valid) (i : I) :
    Tendsto (fun d => (Λ Plane).real (m.aperture i d)) (𝓝[≥] 0) (𝓝 (m.A i)) := by
  have h0 := hm.h_neg i
  have e : m.A i = (Λ Plane).real (m.aperture i 0) := by simp [Model.A, Model.aperture]
  obtain ⟨r,h1,h2⟩ := exists_between (neg_pos.mpr h0)
  rw [e]
  refine (ENNReal.tendsto_toReal (m.aperture_lt (by simpa using h0)).ne).comp ?_
  refine tendsto_measure_of_tendsto_indicator _ (m.measurableSet_aperture i)
    (m.measurableSet_aperture i r) (m.aperture_lt (by linarith)).ne ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h1)] with d hd q hq
    exact (show m.g q ≤ m.head i q + d from hq).trans (add_le_add_right hd.le _)
  intro q
  simp only [Model.aperture, Set.mem_ofPred_eq, add_zero]
  rcases le_or_gt (m.g q) (m.head i q) with h|h
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact iff_of_true (h.trans (le_add_of_nonneg_right hd)) h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr h))] with d hd
  exact iff_of_false (not_le.mpr (by linarith)) h.not_ge

variable [Fintype I] [Fintype J]

namespace Job.OK

variable {j : Job I J W L K} (hj : j.OK)

private lemma cut [Finite L] {T : I → Bool → J → ℝ}
    (h : ∀ i, (∑ s, ∑ k, Real.exp (-T i s k)) < j.o.L i) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ i, 2 * Real.exp (-C) + (∑ s, ∑ k, Real.exp (-T i s k)) ≤ j.o.L i) ∧
      ∀ (σ : K →+* ℂ) i l,
        Real.exp (j.o.D i σ) + ‖σ (j.y i l)‖ ≤ Real.exp (j.o.D i σ + C) := by
  apply Eventually.exists (f := atTop)
  refine (eventually_ge_atTop 0).and (Eventually.and (eventually_all.mpr fun i => ?_) ?_)
  · have hs : Tendsto (fun C => 2 * Real.exp (-C)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
    exact (hs.add_const _).eventually (ge_mem_nhds (by simpa using h i))
  simp only [eventually_all]
  intro σ i l
  exact (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)).eventually
    (eventually_ge_atTop _)

include hj
variable [Nonempty J] [Fintype W] [Nonempty W]

private lemma collar (i : I) {e κ : ℝ} (he : 0 < e) (hk : 0 < κ)
    {t : Bool → J → ℝ} (ht : ∀ s k, 0 < t s k) (h : j.m.leakage i t ≤ j.o.G i + e) (D : ℝ) :
    ∃ η > (0:ℝ), j.m.h i + η < 0 ∧
      (Λ Plane).real (j.m.aperture i η) ≤ j.o.A i + κ ∧
      (Λ Plane).real (j.m.contact i η) * D ≤ j.m.exposure i * D + e ∧
      (∫ q, j.m.wash i t η q ∂Λ Plane) ≤ j.o.G i + 2 * e := by
  have hh := hj.model.h_neg i
  have hw := j.m.tendsto_wash i t (fun _ _ => (ht ..).le) hh
  apply Eventually.exists (f := 𝓝[>] 0)
  refine (show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and ?_
  apply (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
  · exact (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_add _)).eventually
      (gt_mem_nhds (by simpa))
  · exact (tendsto_aperture hj.model i).eventually (ge_mem_nhds
      ((hj.quoteOK.aperture i).trans_lt (lt_add_of_pos_right _ hk)))
  · exact ((hj.model.tendsto_contact i).mul_const D).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ he))
  · exact hw.eventually (ge_mem_nhds (by linarith))

private lemma exists_ready [Finite L] {e} (he : 0 < e) :
    ∃ p : Plan I J W L K, p.toJob = j ∧ p.e = e ∧ p.Ready := by
  choose T hT hT' hT'' using fun i => (hj.quoteOK.disk.permits i).2 e he
  obtain ⟨C,hC,hC',hC''⟩ := cut hT'
  have : ∃ H : ℝ, 0 ≤ H ∧ ∀ i σ l, j.o.Y i σ l ≤ H := by
    apply Eventually.exists (f := atTop)
    refine (eventually_ge_atTop 0).and ?_
    simp only [eventually_all]
    exact fun _ _ _ => eventually_ge_atTop _
  obtain ⟨H,hH,hH'⟩ := this
  have : ∃ κ : ℝ, 0 < κ ∧ (2 * κ) * H ≤ e := by
    apply Eventually.exists (f := 𝓝[>] 0)
    refine Eventually.and self_mem_nhdsWithin ?_
    exact ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul 2)).mul_const H).eventually
      (ge_mem_nhds (by simpa))
  obtain ⟨κ,hk,hk'⟩ := this
  choose η pn ga ap co wa using
    fun i => collar hj i he hk (hT i) (hT'' i) (favg (j.o.D i) - j.o.d i)⁺
  have : ∃ r : ℝ, 0 < r ∧ ∀ i, 6 * (j.t * (r * -j.m.h i)) ≤ j.t * η i := by
    apply Eventually.exists (f := 𝓝[>] 0)
    refine Eventually.and self_mem_nhdsWithin (eventually_all.mpr fun i => ?_)
    exact ((((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _).const_mul _).const_mul
      _).eventually (ge_mem_nhds (by simpa using mul_pos hj.t_pos (pn i)))
  obtain ⟨r,hr,hr'⟩ := this
  exact ⟨⟨j,e,T,C,H,κ,η,r,0⟩, rfl, rfl,
    hj,he,hT,hC,hC',hC'',hH,hH',hk,hk',pn,ga,ap,co,wa,hr,hr'⟩

end Job.OK

namespace Plan.Ready

variable {p : Plan I J W L K} (hp : p.Ready)
include hp

lemma update (δ) : ({p with δ} : Plan I J W L K).Ready := by
  cases hp
  constructor <;> assumption

private lemma weight :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i z, p.o.Lower i z →
      0 < p.o.diff ({p with δ} : Plan I J W L K).head i z := by
  refine eventually_all.mpr fun i => ?_
  have hfin : {z | p.o.Lower i z}.Finite :=
    (p.o.Q i).support.finite_toSet.subset (fun _ h => MvPolynomial.mem_support_iff.mpr h.2)
  apply (eventually_all_finite hfin).mpr
  intro z hz
  let f (δ : ℝ) := p.o.diff ({p with δ} : Plan I J W L K).head i z
  have hf : Continuous f := by
    unfold f Gauges.diff head shift θ
    dsimp
    fun_prop
  apply (hf.tendsto _).mono_left nhdsWithin_le_nhds |>.eventually
  apply lt_mem_nhds
  have e : f 0 = p.t * p.o.diff p.m.h i z := by
    simp only [f,head,shift,Gauges.diff,neg_zero,zero_mul,add_zero]
    rw [mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)
      (mul_left_comm ..)
  exact e.symm ▸ mul_pos hp.t_pos (hp.quoteOK.disk.gauges.triangular _ _ hz)


lemma eventually_valid :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ({p with δ} : Plan I J W L K).Valid := by
  let r (δ : ℝ) := δ / (1 - δ * p.r.rate)
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn (D : ℝ) : Tendsto (fun δ : ℝ => -δ * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.neg.mul_const D
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    simpa using! ht.div (tendsto_const_nhds.sub (ht.mul_const p.r.rate))
      (show (1:ℝ) - 0 * p.r.rate ≠ 0 by simp)
  have ho : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, -δ * p.o.d i ≤ p.b i :=
    eventually_all.mpr fun i => (hn _).eventually (ge_mem_nhds (hp.b_pos i))
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, -δ * p.θ i ∈ Set.Ioc (-p.b i) (p.b i) :=
    eventually_all.mpr fun i =>
      (hn _).eventually (Ioc_mem_nhds (neg_lt_zero.mpr (hp.b_pos i)) (hp.b_pos i))
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i s j, p.t * p.pad i s j + -δ * p.θ i < 0 := by
    simp only [eventually_all]
    intro i s j
    exact ((hn _).const_add _).eventually
      (gt_mem_nhds (by simpa using mul_neg_of_pos_of_neg hp.t_pos (hp.pad_neg i s j)))
  have hl : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i s j, r δ * p.T i s j < p.b i := by
    simp only [eventually_all]
    intro i s j
    exact (hr.mul_const _).eventually (gt_mem_nhds (by simpa using hp.b_pos i))
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i s j k, p.T i s j < p.T i s k →
      p.t * p.pad i s j - r δ * p.T i s j < p.t * p.pad i s k - r δ * p.T i s k := by
    simp only [eventually_all]
    intro i s j k h
    refine Tendsto.eventually_lt (tendsto_const_nhds.sub (hr.mul_const _))
      (tendsto_const_nhds.sub (hr.mul_const _)) ?_
    simpa using mul_lt_mul_of_pos_left (hp.pad_priority _ _ _ _ h) hp.t_pos
  filter_upwards [self_mem_nhdsWithin,
    (ht.mul_const p.r.rate).eventually (gt_mem_nhds (by simp : (0:ℝ)*p.r.rate < 1)),
    ho, hs, hd, hl, he, hp.weight] with δ hδ hw h1 h2 h3 h4 h5 h6
  exact ⟨hp.update δ,hδ,hw,h1,h2,h3,h4,h5,h6⟩

end Plan.Ready

lemma Job.OK.choose [Nonempty J] [Fintype W] [Nonempty W] [Finite L] {j : Job I J W L K} (hj : j.OK)
    {e} (he : 0 < e) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ p : Plan I J W L K,
      p.toJob = j ∧ p.e = e ∧ p.δ = δ ∧ p.Valid := by
  obtain ⟨p,rfl,rfl,h⟩ := hj.exists_ready he
  exact h.eventually_valid.mono fun δ hp => ⟨{p with δ},rfl,rfl,rfl,hp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
