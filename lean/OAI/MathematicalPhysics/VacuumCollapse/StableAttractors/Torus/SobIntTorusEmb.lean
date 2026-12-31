module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import Mathlib.Analysis.Calculus.ContDiff.Comp -- internal
import Mathlib.Analysis.Normed.Module.HahnBanach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyField

-- internal

/-!
# Embedding and completeness for continuous torus fields

The estimates of `Sob.Fourier` transfer to vector fields by evaluating
on a linear functional at a time. For finite-dimensional target, this
gives C^k embedding `Bd.embed` if order s > d/2 + k. (Regaining genuine
C^k uses finite dimensionality, but the estimate is dimension-free in
the fiber.) Even for arbitrary Banach target there is a C⁰ estimate
`Bd.eval` above d/2, so that Cauchy sequences converge uniformly; via
`bd_of_uniform`, this gives `torus_complete`.

Compactness at order s > d/2 in finite dimensions: watch the coefficients
of the components in an Auerbach basis. Always in a product `pack` of
compacta (Fourier balls), they can be assembled back to a field, with a
Sobolev bound for the error under change in coefficients (`error`). If
they converge coefficientwise to some new coefficients in the pack, then
in fact they converge in ℓ² of any lower weight; the fields converge in
any lower Sobolev norm and, in particular, uniformly. And therefore the
order-s bound passes to the limit (`bd_of_uniform`). This logic applies
also with filters, so we get both a subsequence result `torus_compact`
and e.g. `isCompact_bd` (topology of pointwise convergence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

open Filter Set
open scoped ContDiff Topology

public section
noncomputable section
set_option autoImplicit false
open scoped Accelerate FastAdditive

variable {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t r : ℝ} {k : ℕ} {f : X d → E}

lemma bd_const (s : ℝ) (a : E) : Bd s (fun _ : X d => a) ‖a‖ := /-impl-/ by
  refine bd_of_proj (fun _ _ => rfl) continuous_const ?_
  intro L hL
  rw [fcr, fc_const]
  apply (bd_single ..).mono
  simpa using L.le_of_opNorm_le hL a

-- begin internal

-- Complex-valued projection

private def ιL (L : E →L[ℝ] ℝ) := Complex.ofRealCLM.comp L

private lemma norm_ιL {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) (x : E) : ‖ιL L x‖ ≤ ‖x‖ := by
  simpa [ιL] using L.le_of_opNorm_le hL x

private lemma dualL (x : E) : ∃ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧ ‖x‖ = ‖ιL L x‖ := by
  obtain ⟨L, hL, h⟩ := exists_dual_vector'' ℝ x
  exact ⟨L, hL, by simp [ιL, h]⟩

-- end internal

lemma Bd.eq_zero (hf : Bd s f 0) : f = 0 := /-impl-/ by
  funext x
  obtain ⟨L, hL, h⟩ := dualL (f x)
  have he : (fun x => ιL L (f x)) = (0 : X d → ℂ) := by
    apply eq_of_fc_eq (hf.has.per.comp (ιL L)) ((ιL L).continuous.comp hf.has.cont)
      (fun _ _ => rfl) continuous_const
    erw [fc_zero]
    exact (hf.proj_unit hL).eq_zero
  apply norm_eq_zero.mp
  rw [h, show ιL L (f x) = 0 from congrFun he x, norm_zero]

lemma Has.hnorm_eq_zero (hf : Has s f) : hnorm s f = 0 ↔ f = 0 := /-impl-/
  ⟨fun h => Bd.eq_zero ⟨hf, h.le⟩, fun h => h.symm ▸ hnorm_zero _⟩

-- begin internal

private lemma bd_relax {ι : Type*} {l : Filter ι} {u : ι → X d → E} {b : ι → ℝ}
    (hu : ∀ᶠ i in l, Bd s (u i) (b i)) (hb : Tendsto b l (𝓝 r))
    (h : ∀ a, (∀ᶠ i in l, Bd s (u i) a) → Bd s f a) : Bd s f r := by
  have H (a) (ha : r < a) : Bd s f a := h a <|
    (hu.and (hb.eventually (ge_mem_nhds ha))).mono fun i hi => hi.1.mono hi.2
  exact ⟨(H _ (lt_add_one r)).has,
    le_of_forall_gt_imp_ge_of_dense (fun a ha => (H a ha).le)⟩

-- end internal

/-- Closed balls are closed under uniform convergence. -/
lemma bd_of_uniform {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → X d → E}
    {b : ι → ℝ} (hu : ∀ᶠ i in l, Bd s (u i) (b i))
    (hb : Tendsto b l (𝓝 r)) (hf : TendstoUniformly u f l) :
    Bd s f r := /-impl-/ by
  have hc := hf.continuous (hu.mono (fun i hi => hi.has.cont)).frequently
  have hp : Per f := fun x k =>
    tendsto_nhds_unique_of_eventuallyEq (hf.tendsto_at _) (hf.tendsto_at _)
      (hu.mono fun i hi => hi.has.per x k)
  refine bd_relax hu hb fun a ha => bd_of_proj hp hc fun L hL =>
    HScale.bd_of_tendsto (ha.mono fun i hi => hi.proj_unit hL) ?_
  intro k
  change Tendsto (fun i => fc (ιL L ∘ u i) k) l (𝓝 (fc (ιL L ∘ f) k))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu, Metric.tendstoUniformly_iff.mp hf (ε/2) (half_pos hε)] with i hi hdist
  have int {g : X d → E} (h : Continuous g) := integrable_μ ((ιL L).continuous.comp h)
  erw [dist_comm, dist_eq_norm, ← Pi.sub_apply]
  erw [← fc_sub (int hc) (int hi.has.cont)]
  apply lt_of_le_of_lt (norm_fc_le _ _)
  open MeasureTheory in
    calc
      _ ≤ ∫ _ : X d, ε/2 ∂μ d :=
        integral_mono ((int hc).sub (int hi.has.cont)).norm (integrable_const _)
          (fun x => by
            dsimp only [Pi.sub_apply, Function.comp_apply]
            rw [← map_sub]
            exact (norm_ιL hL _).trans (by rw [← dist_eq_norm]; exact (hdist x).le))
      _ < _ := by simpa using half_lt_self hε

/-- Constant for C^k embedding, uniform in the target. -/
def embedCost (d k : ℕ) (s : ℝ) : ℝ := /-impl-/
  if h : k + d / 2 < s then (cBd_syn_of_bd d k h).choose else 1

-- begin internal

private lemma embedCost_pos (d k : ℕ) (s : ℝ) : 0 < embedCost d k s := by
  unfold embedCost
  split
  · exact (cBd_syn_of_bd _ _ (by assumption)).choose_spec.1
  · exact zero_lt_one

-- end internal

lemma embedCost_nonneg (d k : ℕ) (s : ℝ) : 0 ≤ embedCost d k s := /-impl-/
  (embedCost_pos ..).le

-- begin internal

private lemma projEmbed (hf : Bd s f r) (hs : d / 2 + k < s)
    {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) :
    CBd k (fun x => ιL L (f x)) (embedCost d k s * r) := by
  rw [add_comm] at hs
  have h : (tor d).Bd s (fc fun x => ιL L (f x)) r := hf.proj_unit hL
  rw [← syn_fc (hf.has.per.comp (ιL L)) ((ιL L).continuous.comp hf.has.cont)
    (h.has.tor_summable (lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg _)) hs)),
    embedCost, dite_eq_left hs]
  exact (cBd_syn_of_bd _ _ hs).choose_spec.2 h

-- end internal

lemma Bd.eval (hf : Bd s f r) (hs : d / 2 < s) (x : X d) :
    ‖f x‖ ≤ embedCost d 0 s * r := /-impl-/ by
  obtain ⟨L, hL, he⟩ := dualL (f x)
  rw [he]
  exact (projEmbed (k := 0) hf (by simpa using hs) hL).le x

lemma torus_complete [CompleteSpace E] (hs : d / 2 < s)
    {u : ℕ → X d → E} (hu : ∀ i, Has s (u i))
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ i ≥ N, ∀ j ≥ N, hnorm s (u i - u j) < ε) :
    ∃ f, Has s f ∧ Tendsto (fun i => hnorm s (u i - f)) atTop (𝓝 0) := /-impl-/ by
  have he := embedCost_pos d 0 s
  have hc' : UniformCauchySeqOn u atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / embedCost d 0 s) (by positivity)
    refine ⟨N, fun i hi j hj x _ => ?_⟩
    rw [dist_eq_norm]
    apply (((hu i).sub (hu j)).bd.eval hs x).trans_lt
    exact (lt_div_iff₀' he).mp (hN i hi j hj)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc'.cauchySeq (mem_univ x))
  have lim : TendstoUniformly u f atTop := tendstoUniformlyOn_univ.mp
    (hc'.tendstoUniformlyOn_of_tendsto fun x _ => hf x)
  have bd (ε) (hε : 0 < ε) : ∀ᶠ i in atTop, Bd s (u i - f) ε := by
    obtain ⟨N, hN⟩ := hc ε hε
    filter_upwards [eventually_ge_atTop N] with i hi
    have cn : TendstoUniformly (fun _ : ℕ => u i) (u i) atTop :=
      Metric.tendstoUniformly_iff.mpr fun δ hδ => Eventually.of_forall fun _ _ => by simpa
    refine bd_of_uniform (u := fun j => u i - u j) ?_ tendsto_const_nhds
      (cn.sub lim)
    exact (eventually_ge_atTop N).mono fun j hj =>
      ⟨(hu i).sub (hu j), (hN i hi j hj).le⟩
  obtain ⟨i, hi⟩ := (bd _ one_pos).exists
  refine ⟨f, by simpa using (hu i).sub hi.has, ?_⟩
  exact tendsto_order.2
    ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (hnorm_nonneg ..),
      fun ε h => (bd _ (half_pos h)).mono fun _ h' => h'.le.trans_lt (half_lt_self h)⟩

lemma Bd.pd_of_c1 (hf : Bd s f r) (hc : ContDiff ℝ 1 f) (i : Fin d) :
    Bd (s - 1) (pd i f) r := /-impl-/ by
  have hcont : Continuous (StableAttractors.pd i f) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine bd_of_proj (hf.has.per.pd i) hcont ?_
  intro L hL
  rw [fcr_pd_probe hf.has.per hc]
  exact (hf.proj_unit hL).dp i

lemma Has.pd_of_c1 (hf : Has s f) (hc : ContDiff ℝ 1 f) (i : Fin d) :
    Has (s - 1) (pd i f) := /-impl-/ (hf.bd.pd_of_c1 hc i).has

lemma Bd.pds_of_contDiff (hf : Bd s f r) (w : List (Fin d))
    (hc : ContDiff ℝ w.length f) :
    Bd (s - w.length) (pds w f) r := /-impl-/ by
  induction w using List.reverseRecOn generalizing f s with
  | nil => simpa [pds] using hf
  | append_singleton w i ih =>
    have hi : ContDiff ℝ w.length (StableAttractors.pd i f) :=
      (hc.fderiv_right (by simp)).clm_apply contDiff_const
    have h1 : ContDiff ℝ 1 f := hc.of_le (by simp)
    simpa only [pds_append, pds_cons, pds_nil, List.length_append, List.length_singleton,
      Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub_swap] using ih (hf.pd_of_c1 h1 i) hi

lemma has_of_smooth (s : ℝ) (hp : Per f) (hc : ContDiff ℝ ∞ f) : Has s f := /-impl-/ by
  refine ⟨hp, hc.continuous, fun L => ?_⟩
  have t : Test (fun x => ιL L (f x)) := ⟨hp.comp _, (ιL L).contDiff.comp hc⟩
  exact t.has _

lemma Bd.interp {q θ : ℝ} (hf : Bd s f r) (hf' : Bd t f q)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Bd ((1 - θ) * s + θ * t) f (r ^ (1 - θ) * q ^ θ) := /-impl-/ by
  refine bd_of_proj hf.has.per hf.has.cont ?_
  intro L hL
  exact (hf.proj_unit hL).interp (hf'.proj_unit hL) ⟨h0, h1⟩

lemma Bd.of_pd {q : Fin d → ℝ} (hf : Bd s f r) (hc : ContDiff ℝ 1 f)
    (hd : ∀ i, Bd s (StableAttractors.pd i f) (q i)) :
    Bd (s+1) f (r + ∑ i, q i) := /-impl-/ by
  refine bd_of_proj hf.has.per hf.has.cont ?_
  intro L hL
  have hp := bd_of_dp (b := q) (hf.proj_unit hL) (fun i => by
    rw [← fcr_pd_probe hf.has.per hc]
    exact (hd i).proj_unit hL)
  apply hp.mono
  have hq (i) := (hd i).nonneg
  have hr := hf.nonneg
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hq i)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hr hsum, ?_⟩
  rw [add_sq]
  exact add_le_add (le_add_of_nonneg_right (by positivity))
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hq i)

variable [FiniteDimensional ℝ E]

lemma Bd.embed (hf : Bd s f r) (hs : d / 2 + k < s) :
    CBd k f (embedCost d k s * r) := /-impl-/ by
  have hc : ContDiff ℝ k f := by
    rw [← Auer.sum_fun f, Finset.sum_fn]
    apply ContDiff.sum
    intro i _
    exact ((Auer.incl E i).comp Complex.reCLM).contDiff.comp
      (projEmbed hf hs (Auer.proj_le E i)).reg
  refine ⟨hc, fun w hw x => ?_⟩
  obtain ⟨L, hL, he⟩ := dualL (pds w f x)
  have hw' : CAt w.length f x := hc.contDiffAt.of_le (by exact_mod_cast hw)
  rw [he, ← pds_clm (ιL L) w hw']
  exact (projEmbed hf hs hL).bound w hw x

lemma Has.contDiff (hf : Has s f) (hs : d / 2 + k < s) :
    ContDiff ℝ k f := /-impl-/
  (hf.bd.embed hs).reg

lemma Bd.pd (hf : Bd s f r) (hs : d / 2 + 1 < s) (i : Fin d) :
    Bd (s - 1) (StableAttractors.pd i f) r := /-impl-/
  hf.pd_of_c1 (by simpa using hf.has.contDiff (k := 1) (by simpa using hs)) i

lemma Has.pd (hf : Has s f) (hs : d / 2 + 1 < s) (i : Fin d) :
    Has (s - 1) (StableAttractors.pd i f) := /-impl-/
  (hf.bd.pd hs i).has

-- begin internal

private abbrev Ind (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

private def parts (f : X d → E) (i : Ind E) :=
  fcr fun x => Auer.proj E i (f x)

private def assemble (q : Ind E → D d) :=
  ∑ i, fun x => Auer.incl E i (syn (q i) x).re

private lemma error (hf : Has t f) (q : Ind E → D d) (hq : ∀ i, (tor d).Has t (q i))
    (hs : ∀ i, Summable (q i)) :
    Bd t (f - assemble q) (∑ i, (tor d).norm t (parts f i - q i)) := by
  unfold assemble
  conv_lhs => rw [← Auer.sum_fun f]
  rw [← Finset.sum_sub_distrib]
  apply bd_sum
  intro i _
  let L := Auer.proj E i
  have hc := (ιL L).continuous.comp hf.cont
  have hd := continuous_syn (hs i)
  let g := fun x => ιL L (f x) - syn (q i) x
  have eq : fc g = parts f i - q i :=
    (fc_sub (integrable_μ hc) (integrable_μ hd)).trans (by rw [fc_syn (hs i)]; rfl)
  have hb : (tor d).Bd t (fc g) ((tor d).norm t (parts f i - q i)) := by
    rw [eq]
    exact ((hf.proj L).sub (hq i)).bd
  have h := (hb.torus_re ((hf.per.comp _).sub (per_syn _)) (hc.sub hd)).clm_unit
    _ (Auer.incl_le E i)
  simp only [g, Complex.sub_re, map_sub] at h
  exact h

private def pack (s r : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) :
    Set (Ind E → D d) :=
  univ.pi (fun _ => {q | (tor d).Bd s q r})

omit [FiniteDimensional ℝ E] in
private lemma compact_pack : IsCompact (pack s r E d) := by
  apply isCompact_univ_pi
  intro _
  have h : IsCompact (id '' {q | (tor d).Bd s q r}) :=
    (tor d).compact_read_ball s r
  simpa using h

private lemma in_pack (hf : Bd s f r) : parts f ∈ pack s r E d :=
  fun i _ => hf.proj_unit (Auer.proj_le E i)

private lemma lim_pack {α : Type*} {l : Filter α} [NeBot l] {u : α → X d → E}
    (hs : d / 2 < s)
    (hu : ∀ᶠ i in l, Bd s (u i) r)
    {q : Ind E → D d} (hq : q ∈ pack s r E d)
    (h : Tendsto (fun i => parts (u i)) l (𝓝 q)) :
    Bd s (assemble q) r ∧ Tendsto u l (𝓝 (assemble q)) ∧
      ∀ t < s, Tendsto (fun i => hnorm t (u i - assemble q)) l (𝓝 0) := by
  have hq' (j) : (tor d).Has s (q j) := (show (tor d).Bd s (q j) r from hq j trivial).has
  have bd (t) (ht : t < s) := hu.mono fun _ hi =>
    error (hi.has.lower ht.le) q (fun j => (hq' j).lower ht.le)
      (fun j => (hq' j).tor_summable hs)
  have cv (t) (ht : t < s) : Tendsto (fun i => hnorm t (u i - assemble q)) l (𝓝 0) := by
    have cvj (j) : Tendsto (fun i => (tor d).norm t (parts (u i) j - q j)) l (𝓝 0) :=
      (proper_tor d).tendsto_norm_sub ht (hq' j)
        (hu.mono (fun i hi => hi.proj_unit (Auer.proj_le E j)))
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h j))
    have cvs := tendsto_finsetSum Finset.univ (fun j _ => cvj j)
    rw [Finset.sum_const_zero] at cvs
    refine squeeze_zero' (Eventually.of_forall fun _ => hnorm_nonneg ..) ?_ cvs
    exact (bd t ht).mono fun _ hi => hi.le
  obtain ⟨t, ht0, ht⟩ := exists_between hs
  have unif : TendstoUniformly u (assemble q) l := by
    have c := (cv t ht).const_mul (embedCost d 0 t)
    rw [mul_zero] at c
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [bd t ht, c.eventually (gt_mem_nhds hε)] with i hi hε' x
    rw [dist_comm, dist_eq_norm]
    exact (hi.has.bd.eval ht0 x).trans_lt hε'
  exact ⟨bd_of_uniform hu tendsto_const_nhds unif, tendsto_pi_nhds.mpr unif.tendsto_at, cv⟩

-- end internal

lemma torus_compact (hs : d / 2 < s) (ht : t < s)
    {u : ℕ → X d → E} (hu : ∀ i, Bd s (u i) r) :
    ∃ f, ∃ (φ : ℕ → ℕ), Bd s f r ∧ StrictMono φ ∧
      Tendsto (fun i => hnorm t (u (φ i) - f)) atTop (𝓝 0) := /-impl-/ by
  obtain ⟨q, hq, φ, hφ, h⟩ := compact_pack.tendsto_subseq (fun i => in_pack (hu i))
  obtain ⟨bd, _, cv⟩ := lim_pack hs (Eventually.of_forall fun i => hu (φ i)) hq h
  exact ⟨_, _, bd, hφ, cv t ht⟩

-- begin internal

private lemma ultra {α : Type*} (l : Ultrafilter α) {u : α → X d → E}
    (hs : d / 2 < s) (hu : ∀ᶠ i in (l : Filter α), Bd s (u i) r) :
    ∃ g, Bd s g r ∧ Tendsto u (l : Filter α) (𝓝 g) ∧
      ∀ t < s, Tendsto (fun i => hnorm t (u i - g)) (l : Filter α) (𝓝 0) := by
  obtain ⟨q, hq, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp compact_pack
    (l.map (fun i => parts (u i)))
    (le_principal_iff.mpr (hu.mono fun i hi => in_pack hi))
  exact ⟨_, lim_pack hs hu hq h⟩

-- end internal

lemma isCompact_bd (hs : d / 2 < s) (r : ℝ) :
    IsCompact {f : X d → E | Bd s f r} := /-impl-/ by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l hl
  obtain ⟨g, hg, h, _⟩ := ultra l (u := id) hs (le_principal_iff.mp hl)
  exact ⟨g, hg, tendsto_id'.mp h⟩

variable {ι : Type*} {l : Filter ι} {u : ι → X d → E}

lemma bd_of_pointwise [NeBot l] (hs : d / 2 < s) {b : ι → ℝ}
    (hu : ∀ᶠ i in l, Bd s (u i) (b i)) (hb : Tendsto b l (𝓝 r))
    (hf : ∀ x, Tendsto (fun i => u i x) l (𝓝 (f x))) :
    Bd s f r := /-impl-/ by
  exact bd_relax hu hb fun a =>
    (isCompact_bd hs a).isClosed.mem_of_tendsto (tendsto_pi_nhds.mpr hf)

lemma tendsto_of_pointwise (hs : d / 2 < s) (ht : t < s)
    (hu : ∀ᶠ i in l, Bd s (u i) r)
    (hf : ∀ x, Tendsto (fun i => u i x) l (𝓝 (f x))) :
    Tendsto (fun i => hnorm t (u i - f)) l (𝓝 0) := /-impl-/ by
  rw [tendsto_iff_ultrafilter]
  intro p hp
  obtain ⟨g, _, h, cv⟩ := ultra p hs (hu.filter_mono hp)
  rw [tendsto_nhds_unique ((tendsto_pi_nhds.mpr hf).mono_left hp) h]
  exact cv t ht

lemma Has.exists_smooth_sub_le (hf : Has s f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Per g ∧ ContDiff ℝ ∞ g ∧ Bd s (f - g) ε := /-impl-/ by
  obtain ⟨δ, hd, hle⟩ :=
    (countable_univ (α := Ind E)).exists_pos_forall_sum_le hε
  have approx (i) : ∃ q : D d, Fast q ∧ (tor d).norm s (parts f i - q) ≤ δ i := by
    let x : (tor d).Space s := ⟨parts f i, hf.proj _⟩
    obtain ⟨y, hy, he⟩ := ((tor d).dense_fast s).exists_dist_lt x (hd i)
    rw [dist_eq_norm] at he
    exact ⟨y.val, HScale.Fast.torus hy, he.le⟩
  choose q hq he using approx
  have bd := error hf q (fun i => (hq i).has s)
    (fun i => ((hq i).has (d/2 + 1)).tor_summable (lt_add_one _))
  have hp : Per (assemble q) := by
    simpa using hf.per.sub bd.has.per
  refine ⟨assemble q, hp, ?_, bd.mono ?_⟩
  · rw [assemble, Finset.sum_fn]
    apply ContDiff.sum
    intro i _
    exact ((Auer.incl E i).comp Complex.reCLM).contDiff.comp (hq i).test.2
  · exact (Finset.sum_le_sum fun i _ => he i).trans (hle _ (subset_univ _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
