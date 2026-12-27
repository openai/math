module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Resolve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirMirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive.Store
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Flat limit on closed surfaces

Given an asymptotic Euclidean flat, and maps on a fixed closed surface
with values asymptotically in this flat and uniform convergence
of scaled distances, the liminf of total energy divided by scale²
is at least Dirichlet energy in the flat.
Indeed, on each fixed sample we know the limit via the graph formula;
then send the sample through the sampling limit on both sides.
Apply again on mirror to force energy convergence if Dirichlet energies converge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W
namespace FlatLimit
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def graphVal (s : Sample S) (d : S → S → ℝ) :=
  graph s.H (fun i k => d (s.center i) (s.center k))

/-- A cost exact everywhere, sampled by graph values. -/
def Sampled (c : Cost S) : Prop :=
  c.Exact univ ∧ c.mass univ < ∞ ∧
    Tendsto (fun s => graphVal s c.dsq) (feed S) (𝓝 (c.mass.real univ))

lemma scalar {g : S → ℝ} (hg : ∀ z, NiceAt g z) :
    Sampled (cost g) := by
  refine ⟨Cost.exact_cost (fun z _ => hg z), dir_finite hg, (scalar_limit hg).congr ?_⟩
  intro s
  rw [← graph_sq,graphVal]
  simp [Real.dist_eq]

omit [GoodMetric S] [BorelSpace S] in
lemma Sampled.add {c d : Cost S} (hc : Sampled c) (hd : Sampled d) :
    Sampled (c + d) := by
  have e := Cost.add_mass c d
  refine ⟨hc.1.add hd.1, ?_, ?_⟩
  · rw [e, Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hc.2.1,hd.2.1⟩
  · rw [e, measureReal_def,Measure.add_apply,ENNReal.toReal_add hc.2.1.ne hd.2.1.ne]
    refine (hc.2.2.add hd.2.2).congr (fun s => ?_)
    rw [graphVal,graphVal,← map_add]
    rfl

lemma euclid_limit {f : S → E} (hf : ∀ z, NiceAt f z) :
    Tendsto (fun s => graphVal s (fun x y => dist (f x) (f y)^2)) (feed S)
      (𝓝 (((dir E).mass f).real univ)) := by
  let b := stdOrthonormalBasis ℝ E
  let g i x := Inner.inner ℝ (b i) (f x)
  have aux (s : Finset _) : ∃ c : Cost S, Sampled c ∧
      ∀ x y, c.dsq x y = ∑ i ∈ s, dist (g i x) (g i y)^2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, scalar (g:=fun _ => 0) (fun _ => niceAt_const), by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,he⟩ := ih
      have hs := scalar (g:=g i) (fun z =>
        (innerSL ℝ (b i)).lipschitzWith.lipAt.comp_nice (hf z))
      exact ⟨_,hs.add hc,by simp [he,hi]⟩
  obtain ⟨c,hc,he⟩ := aux Finset.univ
  have hd x y : c.dsq x y = (cost f).dsq x y := by
    rw [he,cost_dsq]
    simp_rw [g, dist_eq_norm_sub, ← inner_sub_right]
    exact b.sum_sq_norm_inner_right _
  have ef := Cost.exact_cost (s:=univ) (fun z _ => hf z)
  have e : c.mass univ = (dir E).mass f univ :=
    (hc.1.attained.le ef.ready MeasurableSet.univ (fun _ _ _ _ => (hd ..).le)).antisymm
      (ef.attained.le hc.1.ready MeasurableSet.univ (fun _ _ _ _ => (hd ..).ge))
  rw [measureReal_def,← e, show (fun x y => dist (f x) (f y)^2) = c.dsq from
    funext fun x => funext fun y => (hd x y).symm]
  exact hc.2.2

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {ι : Type*}

structure Asymptotic (l : Filter ι) (h : ι → ℝ) (q : ι → E → X)
    (f : S → E) (F : ι → S → X) : Prop where
  pos : ∀ᶠ i in l, 0 < h i
  frame : ∀ x y, Tendsto (fun i => dist (q i x) (q i y) / h i) l (𝓝 (dist x y))
  nice : ∀ z, NiceAt f z
  nice' : ∀ᶠ i in l, ∀ z, NiceAt (F i) z
  point : ∀ z, Tendsto (fun i => dist (F i z) (q i (f z)) / h i) l (𝓝 0)
  upper : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x y,
    dist (F i x) (F i y) / h i ≤ dist (f x) (f y) + ε

namespace Asymptotic
variable {l : Filter ι} {h : ι → ℝ} {q : ι → E → X}
    {f : S → E} {F : ι → S → X}
variable (a : Asymptotic l h q f F)
include a

omit [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℝ E] in
lemma sample (s : Sample S) :
    Tendsto (fun i => s.cost (F i) / h i ^ 2) l
      (𝓝 (graphVal s (fun x y => dist (f x) (f y)^2))) := by
  refine tendsto_flat s.H (f ∘ s.center) Norm.norm
    (fun t x => norm_smul t x) q a.pos ?_ (fun _ => a.point _) ?_
  · simpa [dist_eq_norm_sub] using a.frame
  · intro Y _ _ _ _ b hb
    simp only [Function.comp_def]
    rw [hb.flat.j_eq _ (fun _ => mem_range_self _),graphVal]
    simp [hb.dist_eq,dist_eq_norm_sub]

lemma lower {d} (hd : d < ((dir E).mass f).real univ) :
    ∀ᶠ i in l, d < energy (F i) / h i ^ 2 := by
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  obtain ⟨s,hg,hr,u,he,hu⟩ := (((euclid_limit a.nice).eventually (lt_mem_nhds hb')).and
    (feed_error a.nice (2*π/1) (by positivity) (sub_pos.mpr hb))).exists
  obtain ⟨δ,hδ,he'⟩ : ∃ δ > 0, (2*π/1) * ∑ k, (u k + δ)^2 < b-d := by
    have hc : Continuous (fun δ => (2*π/1) * ∑ k, (u k + δ)^2) := by fun_prop
    exact (eventually_mem_nhdsWithin.and
      (((hc.tendsto 0).comp tiny_tendsto).eventually (gt_mem_nhds (by simpa using he)))).exists
  rw [← mul_one 2] at hr hu
  filter_upwards [a.pos,a.nice',a.upper δ hδ,(a.sample s).eventually (lt_mem_nhds hg)]
    with i hi hn hd hs
  have hc := (finite hn).bound (.hole s.H (F i ∘ s.center) 1 zero_lt_one hr
    (fun k => (u k + δ) * h i) (fun k z hz =>
      (div_le_iff₀ hi).mp ((hd ..).trans (add_le_add (hu k z hz) le_rfl))))
  rw [finsum_eq_sum_of_fintype] at hc
  simp_rw [mul_pow,← Finset.sum_mul,← mul_assoc] at hc
  rw [Sample.cost,lt_div_iff₀ (by positivity)] at hs
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hc,hs,mul_lt_mul_of_pos_right he' (pow_pos hi 2)]

lemma limit
    (hd : Tendsto (fun i => ((dir X).mass (F i)).real univ / h i ^ 2) l
      (𝓝 (((dir E).mass f).real univ))) :
    Tendsto (fun i => energy (F i) / h i ^ 2) l
      (𝓝 (((dir E).mass f).real univ)) := by
  have am : Asymptotic l h q (f ∘ ofMirror) (fun i => F i ∘ ofMirror) :=
    ⟨a.pos,a.frame,mirror_nice a.nice,a.nice'.mono (fun _ => mirror_nice),
      (fun _ => a.point _),fun ε hε => (a.upper ε hε).mono fun _ hi _ _ => hi ..⟩
  refine tendsto_order.mpr ⟨fun _ => a.lower,fun d hd' => ?_⟩
  let e := ((dir E).mass f).real univ
  have hm : ((dir E).mass (f ∘ ofMirror)).real univ = e :=
    congrArg ENNReal.toReal (dir_mass_mirror f univ)
  change e < d at hd'
  have h₁ : (3*e-d)/2 < ((dir E).mass (f ∘ ofMirror)).real univ := by rw [hm]; linarith
  have h₂ : e < (3*e+d)/4 := by linarith
  filter_upwards [am.lower h₁,hd.eventually (gt_mem_nhds h₂),a.nice'] with i hm hd hn
  have h := congrArg (· / (h i)^2) (resolved hn).reflection
  rw [add_div,mul_div_assoc] at h
  linarith only [hm,hd,h]

end Asymptotic
end FlatLimit
end W

namespace Primitive.FlatLimit
open W

/-! ### Compactly supported transfer from the plane -/

section
variable {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
variable {Y : Type*} [MetricSpace Y]

lemma total (e : Charge Y) {f : S → Y} {K} (hK : IsClosed K)
    {o} (hf : ∀ z ∉ K, f z = o) (he : e.mass (fun _ : S => o) = 0) :
    e.mass f univ = e.mass f K := by
  rw [← measure_add_measure_compl hK.measurableSet]
  rw [e.congr hK.measurableSet.compl (g:=fun _ => o) (fun z hz =>
    (hK.isOpen_compl.eventually_mem hz).mono (fun z hz => hf z hz)), he]
  simp

end
section
variable {Y : Type*} [MetricSpace Y]

open Classical in
/-- Send a map constant off K, using even a common discontinuous
reindexing shared by all targets (range restricted to a compact set). -/
lemma reindex {K : Set ℂ} (hK : IsCompact K) (p : Patch ℂ Torus) (hp : K ⊆ p.source)
    {w : ℂ} (hw : w ∉ K) (r : Torus → ℂ)
    (hr : ∀ x, if x ∈ p '' K then r x = p.symm x else r x = w)
    {f : ℂ → Y} (hf : ∀ z, NiceAt f z) (hs : ∃ o, ∀ z ∉ K, f z = o) :
    (∀ x, NiceAt (f ∘ r) x) ∧
    (∀ e : Charge Y, (∀ y, e.mass (fun _ : ℂ => y) = 0) →
      (∀ y, e.mass (fun _ : Torus => y) = 0) →
      (e.mass (f ∘ r)).real univ = (e.mass f).real univ) := by
  obtain ⟨o,hs⟩ := hs
  rw [show f ∘ r = send p o f by
    funext x
    specialize hr x
    split at hr
    · next hx =>
        obtain ⟨z,hz,rfl⟩ := hx
        rw [Function.comp_apply, hr, p.left_inv (hp hz),send_on _ _ _ (hp hz)]
    · next hx => rw [Function.comp_apply,hr,hs w hw,send_off p hs x hx]]
  refine ⟨nice_send p hK hp (fun z _ => hf z) hs, ?_⟩
  intro e hc ht
  have rel := rel_send p o f hp
  rw [measureReal_def,measureReal_def,total e hK.isClosed hs (hc o),
    total e (rel.compact hK).isClosed (send_off p hs) (ht o),
    rel.mass e hK.measurableSet]

end
section
variable {X E : Type*} [MetricSpace X] [MetricSpace E]
    {ι : Type*} {l : Filter ι} {h : ι → ℝ}

lemma upper (hh : ∀ᶠ i in l, 0 < h i)
    (q : ι → E → X)
    (hq : ∀ x y, Tendsto (fun i => dist (q i x) (q i y) / h i) l (𝓝 (dist x y)))
    {f : ℂ → E} (hf : Continuous f) {F : ι → ℂ → X} (C : ℝ)
    (hF : ∀ᶠ i in l, LipschitzWith (C * h i).toNNReal (F i))
    (hp : ∀ z, Tendsto (fun i => dist (F i z) (q i (f z)) / h i) l (𝓝 0))
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ K, dist (F i p.1) (F i p.2) / h i ≤ dist (f p.1) (f p.2) + ε := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · simp
  · intro _ _ h ht; exact ht.mono fun _ hi _ hx => hi _ (h hx)
  · intro _ _ h₁ h₂; exact (h₁.and h₂).mono fun _ hi _ hx => hx.elim (hi.1 _) (hi.2 _)
  · intro z _
    let e (p : ℂ × ℂ) :=
      |C| * dist p.1 z.1 + |C| * dist z.2 p.2 +
      dist (f z.1) (f z.2) - dist (f p.1) (f p.2)
    have he : Continuous e := by unfold e; fun_prop
    have ez : e z < ε/2 := by simp [e,hε]
    refine ⟨{p | e p < ε/2}, nhdsWithin_le_nhds ((he.tendsto z).eventually (gt_mem_nhds ez)), ?_⟩
    have h0 : 0 + dist (f z.1) (f z.2) + 0 < dist (f z.1) (f z.2) + ε/2 := by linarith
    filter_upwards [hh,hF,
      (((hp z.1).add (hq (f z.1) (f z.2))).add (hp z.2)).eventually
        (gt_mem_nhds h0)] with i hi hF hz p he
    have bound x y : dist (F i x) (F i y) / h i ≤ |C| * dist x y := by
      rw [div_le_iff₀ hi,mul_right_comm]
      apply (hF.dist_le_mul ..).trans
      rw [Real.coe_toNNReal']
      exact mul_le_mul_of_nonneg_right
        (max_le (mul_le_mul_of_nonneg_right (le_abs_self C) hi.le) (by positivity))
        dist_nonneg
    have tri x y z w := div_le_div_of_nonneg_right (dist_triangle4 (α:=X) x y z w) hi.le
    have h₁ := tri (F i z.1) (q i (f z.1)) (q i (f z.2)) (F i z.2)
    have h₂ := tri (F i p.1) (F i z.1) (F i z.2) (F i p.2)
    rw [dist_comm (F i z.2)] at hz
    rw [add_div,add_div] at h₁ h₂
    change e p < _ at he; unfold e at he
    linarith only [bound p.1 z.1,bound z.2 p.2,h₁,h₂,hz,he]

end

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

lemma flat_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (e : ι → Primitive X)
    {l : Filter ι} {h : ι → ℝ} (hh : ∀ᶠ i in l, 0 < h i)
    (q : ι → E → X)
    (hq : ∀ x y, Tendsto (fun i => dist (q i x) (q i y) / h i) l (𝓝 (dist x y)))
    {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → E} {L} (hf : LipschitzWith L f) (hf' : ∃ x, ∀ z ∉ K, f z = x)
    {F : ι → ℂ → X} (C : ℝ)
    (hF : ∀ᶠ i in l, LipschitzWith (C * h i).toNNReal (F i) ∧ ∃ x, ∀ z ∉ K, F i z = x)
    (hp : ∀ z, Tendsto (fun i => dist (F i z) (q i (f z)) / h i) l (𝓝 0))
    (hd : Tendsto (fun i => ((dir X).mass (F i)).real univ / h i ^ 2) l
      (𝓝 (((dir E).mass f).real univ))) :
    Tendsto (fun i =>
      (((e i).mass (F i)).real univ - ((dir X).mass (F i)).real univ) / h i ^ 2)
      l (𝓝 0) := by
  classical
  obtain ⟨w,hw⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hK.ne_univ)
  obtain ⟨p,hp'⟩ := patch_exists_compact (T:=Torus) hK
  let r x := if x ∈ p '' K then p.symm x else w
  have hr x : if x ∈ p '' K then r x = p.symm x else r x = w := by unfold r; split <;> rfl
  have ran x : r x ∈ insert w K := by
    unfold r
    split
    · next hx =>
        obtain ⟨z,hz,rfl⟩ := hx
        rw [p.left_inv (hp' hz)]
        exact Or.inr hz
    exact Or.inl rfl
  obtain ⟨hn,he⟩ := reindex hK p hp' hw r hr (fun _ => hf.lipAt.niceAt) hf'
  have hfD := he (dir E) (fun _ => dir_const _) (fun _ => dir_const _)
  have ht : ∀ᶠ i in l,
      (∀ x, NiceAt (F i ∘ r) x) ∧
      ((dir X).mass (F i ∘ r)).real univ = ((dir X).mass (F i)).real univ ∧
      energy (F i ∘ r) = ((e i).mass (F i)).real univ := by
    filter_upwards [hF] with i hi
    obtain ⟨hn,he⟩ := reindex hK p hp' hw r hr (fun _ => hi.1.lipAt.niceAt) hi.2
    rw [← (e i).total hn]
    exact ⟨hn,he _ (fun _ => dir_const _) (fun _ => dir_const _),
      he _ (Store.mass_const _) (Store.mass_const _)⟩
  have a : W.FlatLimit.Asymptotic l h q (f ∘ r) (fun i => F i ∘ r) := by
    refine ⟨hh,hq,hn,ht.mono (fun _ hi => hi.1),fun _ => hp _,fun ε hε => ?_⟩
    filter_upwards [upper hh q hq hf.continuous C (hF.mono fun _ hi => hi.1) hp
      ((hK.insert w).prod (hK.insert w)) hε] with i hi x y using hi (r x,r y) ⟨ran x,ran y⟩
  rw [← hfD] at hd
  have lim := a.limit (hd.congr' <| ht.mono fun i hi => by rw [← hi.2.1])
  have both := lim.sub hd
  rw [sub_self] at both
  exact both.congr' <| ht.mono fun i hi => by rw [hi.2.2, ← sub_div]

end Primitive.FlatLimit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
