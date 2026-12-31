module

public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegArc
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegStep
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Normalize
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# The regularized flow

* Imports `RegCharts` (charts) and `RegArc` (criteria for passage).
* Here: any regularized orbit through isolated binary collisions (as defined in
  `RegSys.Arc`) is locally the canonical regularized flow. We prove uniqueness,
  existence and group properties. Also, contact preserves the limiting unit
  separation vector (`Arc.tendsto_unit`).
* See `RegPass` for joint continuity, analytic continuation through contacts,
  and preservation of extended symplectic forms.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {R : RegSys ι d Z} {h : ℝ}
variable {i j : ι} {c : Option ι} {x y : RegPoint ι Z} {z : Z}
variable [Fintype ι]
variable {I J : Set ℝ} {f g : ℝ → RegPoint ι Z} {a b s t : ℝ}
variable [FiniteDimensional ℝ Z]

/-! ## Uniqueness, even starting at contact -/

/-- Continuation principle on an interval. -/
theorem propagate (hI : I.OrdConnected) {P : ℝ → Prop} (ha : a ∈ I) (ha' : P a)
    (hc : ∀ s ∈ I, (∃ᶠ t in 𝓝[I] s, P t) → P s)
    (ho : ∀ s ∈ I, P s → ∀ᶠ t in 𝓝[I] s, P t)
    {b : ℝ} (hb : b ∈ I) : P b := by
  have ht (s : I) : Tendsto Subtype.val (𝓝 s) (𝓝[I] s.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Eventually.of_forall fun t => t.property⟩
  have h : IsClopen {s : I | P s} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s hs
      have hn := mt (hc s s.property) hs
      exact (ht s).eventually (not_frequently.mp hn)
    · rw [isOpen_iff_mem_nhds]
      exact fun s hs => (ht s).eventually (ho s s.property hs)
  have := isPreconnected_iff_preconnectedSpace.mp hI.isPreconnected
  change (⟨b, hb⟩ : I) ∈ {s : I | P s}
  rw [h.eq_univ ⟨⟨a, ha⟩, ha'⟩]
  trivial

private theorem eventually_uIcc (hI : I.OrdConnected) (ha : a ∈ I)
    {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[I] a, P t) :
    ∀ᶠ t in 𝓝[I] a, ∀ u ∈ uIcc a t, P u := by
  obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨b, c, hb, hn, hi⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hn] with t ht htI u hu
  exact hs ⟨hi (ordConnected_Icc.uIcc_subset hb ht hu), hI.uIcc_subset ha htI hu⟩

private def ordVF (hR : R.Valid) : VF Z where
  dom := R.ordinary
  vec := R.vec
  isOpen := hR.isOpen_ordinary
  contDiff := fun _ hz => (hR.analyticAt_vec hz).contDiffAt.contDiffWithinAt

private theorem Arc.solves (hf : R.Arc h f I) (hR : R.Valid)
    (ho : ∀ t ∈ I, (f t).Ordinary) :
    (ordVF hR).SolvesOn (fun t => (f t).read none) I :=
  ⟨fun t ht => (hf.good ht).mem_ordinary hR (ho t ht),
    fun t ht => hf.deriv ht (ho t ht)⟩

private theorem Arc.unique_ordinary (hf : R.Arc h f I) (hg : R.Arc h g I) (hR : R.Valid)
    (hI : I.OrdConnected) (ha : a ∈ I) (he : f a = g a)
    (ho : ∀ t ∈ I, (f t).Ordinary) :
    EqOn f g I := by
  intro b hb
  refine propagate hI (P := fun t => f t = g t) ha he
    (fun s hs => tendsto_nhds_unique_of_frequently_eq (hf.continuous s hs)
      (hg.continuous s hs)) ?_ hb
  intro s hs h
  have ho' : ∀ᶠ t in 𝓝[I] s, (g t).Ordinary :=
    hg.continuous s hs (RegPoint.isOpen_ordinary.mem_nhds (h ▸ ho s hs))
  filter_upwards [eventually_uIcc hI hs ho', self_mem_nhdsWithin] with t ht' ht
  have hsub := hI.uIcc_subset hs ht
  rw [← (hf.good ht).ofOrd_read hR (ho t ht),
    ← (hg.good ht).ofOrd_read hR (ht' _ right_mem_uIcc)]
  exact congrArg _ (((hf.solves hR ho).mono hsub).unique ((hg.mono hsub).solves hR ht')
    ordConnected_uIcc left_mem_uIcc (congrArg _ h) right_mem_uIcc)

omit [FiniteDimensional ℝ Z] in
/-- Use absolute rather than elapsed times. -/
theorem Pass.arc (hp : R.Pass h x y (t - s)) :
    ∃ f, R.Arc h f (uIcc s t) ∧ f s = x ∧ f t = y := by
  obtain ⟨f, hf, rfl, rfl⟩ := hp
  refine ⟨_, hf.shift (-s) ?_, congrArg f (add_neg_cancel _), rfl⟩
  rw [mapsTo_iff_subset_preimage, preimage_add_const_uIcc, zero_sub, neg_neg,
    sub_neg_eq_add, sub_add_cancel]

/-- Uniqueness from an initial contact. Compare the given arc with the candidate
solution (one chart step). Any perturbation can still hit the same target time via
a nearby step (`covers`, by IVT); in particular we can perturb the starting
point along the given arc, where ordinary uniqueness applies. -/
private theorem Arc.eq_step (hf : R.Arc h f (uIcc a t)) (hat : a ≠ t)
    (ho : ∀ s ∈ uIcc a t, s ≠ a → (f s).Ordinary)
    {σ : ℝ} (hs : R.StepOK c σ (f a, h, a)) (ht : (R.step c σ (f a, h, a)).2.2 = t) :
    f t = (R.step c σ (f a, h, a)).1 := by
  refine Specializes.eq (specializes_iff_forall_open.mpr fun U hU hstep => ?_)
  have hnb : (𝓝[uIoo a t] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_uIoo hat]
    exact left_mem_uIcc
  have hc : Tendsto (fun s => ((f s, h, s), t)) (𝓝[uIoo a t] a) (𝓝 ((f a, h, a), t)) :=
    (((hf.continuous a left_mem_uIcc).mono uIoo_subset_uIcc_self).prodMk
      (continuousWithinAt_const.prodMk continuousWithinAt_id)).prodMk continuousWithinAt_const
  have hP : ∀ᶠ p in 𝓝 (σ, (f a, h, a)), (R.step c p.1 p.2).1 ∈ U :=
    hs.analytic.continuousAt.fst (hU.mem_nhds hstep)
  have he := hs.covers hP
  rw [ht] at he
  obtain ⟨s, ⟨τ, ⟨hok, hu⟩, ht'⟩, hsi⟩ :=
    ((hc.eventually he).and self_mem_nhdsWithin).exists
  have hsi' := uIoo_subset_uIcc_self hsi
  have hsub := uIcc_subset_uIcc_right hsi'
  have hp := (hok.pass (hf.good hsi')).2
  rw [ht'] at hp
  obtain ⟨g, hg, hgs, hgt⟩ := hp.arc
  have heq : f t = g t := (hf.mono hsub).unique_ordinary hg hs.valid ordConnected_uIcc
    left_mem_uIcc hgs.symm (fun u hu => ho u (hsub hu) (by
      obtain ⟨h1, h2⟩ := hsi
      rw [mem_uIcc] at hu
      clear * - hu h1 h2
      grind)) right_mem_uIcc
  rw [heq, hgt]
  exact hu

theorem Arc.unique (hf : R.Arc h f I) (hg : R.Arc h g I) (hR : R.Valid)
    (hI : I.OrdConnected) (ha : a ∈ I) (he : f a = g a) :
    EqOn f g I := by
  intro b hb
  refine propagate hI (P := fun t => f t = g t) ha he
    (fun s hs => tendsto_nhds_unique_of_frequently_eq (hf.continuous s hs)
      (hg.continuous s hs)) ?_ hb
  intro s hs he
  have hx : R.Shell (f s, h, s) := hf.good hs
  obtain ⟨c, hc⟩ := (hf.good hs).exists_has hR
  filter_upwards [self_mem_nhdsWithin, eventually_uIcc hI hs (hf.isolated hs),
    eventually_uIcc hI hs (hg.isolated hs),
    (hx.hits hR hc univ_mem).filter_mono nhdsWithin_le_nhds]
  rintro t ht hf' hg' ⟨σ, _, hσ, heσ⟩
  obtain rfl | hne := eq_or_ne s t
  · exact he
  have hsub := hI.uIcc_subset hs ht
  rw [(hf.mono hsub).eq_step hne hf' hσ heσ]
  rw [he] at hσ heσ ⊢
  exact ((hg.mono hsub).eq_step hne hg' hσ heσ).symm

/-! ## Passage groupoid -/

namespace Pass

theorem unique (hp : R.Pass h x y t) {y' : RegPoint ι Z} (hp' : R.Pass h x y' t)
    (hR : R.Valid) : y = y' := by
  obtain ⟨f, hf, rfl, rfl⟩ := hp
  obtain ⟨g, hg, he, rfl⟩ := hp'
  exact hf.unique hg hR ordConnected_uIcc left_mem_uIcc he.symm right_mem_uIcc

theorem trans (hp : R.Pass h x y t) {w : RegPoint ι Z} (hp' : R.Pass h y w s)
    (hR : R.Valid) : R.Pass h x w (t + s) := by
  classical
  obtain ⟨f, hf, rfl, rfl⟩ := hp
  obtain ⟨g, hg, he, rfl⟩ := Pass.arc (t := t + s) (s := t)
    (x := f t) (y := w) (R := R) (h := h) (by rwa [add_sub_cancel_left])
  let k := (uIcc 0 t).piecewise f g
  have h₁ : EqOn k f (uIcc 0 t) := fun _ hu => ite_eq_left hu
  have h₂ : EqOn k g (uIcc t (t + s)) := by
    intro u hu
    by_cases hu' : u ∈ uIcc 0 t
    · rw [h₁ hu']
      exact (hf.mono inter_subset_left).unique (hg.mono inter_subset_right) hR
        (ordConnected_uIcc.inter ordConnected_uIcc)
        ⟨right_mem_uIcc, left_mem_uIcc⟩ he.symm ⟨hu', hu⟩
    · exact ite_eq_right hu'
  have hk := (hf.congr h₁).union (hg.congr h₂) isClosed_Icc isClosed_Icc
  exact ⟨k, hk.mono uIcc_subset_uIcc_union_uIcc, h₁ left_mem_uIcc, h₂ right_mem_uIcc⟩

theorem flow (hp : R.Pass h x y t) (hR : R.Valid) : R.flow h t x = y :=
  (R.pass_flow hp.mem_times).unique hp hR

end Pass

namespace PassOrd

variable {u v w : Z}

theorem unique (hp : R.PassOrd u v t) (hp' : R.PassOrd u w t)
    (hR : R.Valid) : v = w := by
  rw [← read_ofOrd hp.right_mem, ← read_ofOrd hp'.right_mem, hp.pass.unique hp'.pass hR]

theorem trans (hp : R.PassOrd u v t) (hp' : R.PassOrd v w s)
    (hR : R.Valid) : R.PassOrd u w (t + s) := by
  refine ⟨hp.left_mem, hp'.right_mem, hp.pass.trans ?_ hR⟩
  rw [← hp.energy hR]
  exact hp'.pass

theorem flowOrd (hp : R.PassOrd u v t) (hR : R.Valid) : R.flowOrd t u = v := by
  rw [RegSys.flowOrd, hp.pass.flow hR, read_ofOrd hp.right_mem]

end PassOrd

namespace Valid

variable (hR : R.Valid)
include hR

theorem mem_times_flow (ht : t ∈ R.times h x) :
    s ∈ R.times h (R.flow h t x) ↔ s + t ∈ R.times h x := by
  constructor
  · rintro ⟨y, hp⟩
    rw [add_comm]
    exact ((R.pass_flow ht).trans hp hR).mem_times
  · rintro ⟨y, hp⟩
    have hu := ((R.pass_flow ht).symm.trans hp hR).mem_times
    rwa [add_comm s, neg_add_cancel_left] at hu

theorem flow_add (ht : t ∈ R.times h x) (hst : s + t ∈ R.times h x) :
    R.flow h (s + t) x = R.flow h s (R.flow h t x) := by
  rw [add_comm]
  exact ((R.pass_flow ht).trans (R.pass_flow ((hR.mem_times_flow ht).mpr hst)) hR).flow hR

theorem pass_flow_sub (hs : s ∈ R.times h x) (ht : t ∈ R.times h x) :
    R.Pass h (R.flow h s x) (R.flow h t x) (t - s) := by
  rw [sub_eq_neg_add]
  exact (R.pass_flow hs).symm.trans (R.pass_flow ht) hR

theorem isOpen_times (h : ℝ) (x : RegPoint ι Z) : IsOpen (R.times h x) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨y, hp⟩
  have hy : R.Shell (y, h, t) := hp.good_right
  obtain ⟨c, hc⟩ := hp.good_right.exists_has hR
  filter_upwards [hy.hits hR hc univ_mem]
  rintro s ⟨σ, _, hs, rfl⟩
  have hst := hp.trans (hs.pass hy).2 hR
  dsimp only at hst
  rw [add_sub_cancel] at hst
  exact hst.mem_times

theorem arc_flow (h : ℝ) (x : RegPoint ι Z) :
    R.Arc h (fun t => R.flow h t x) (R.times h x) := by
  have aux {t} (ht : t ∈ R.times h x) :
      ∃ I ∈ 𝓝 t, R.Arc h (fun s => R.flow h s x) I := by
    have ht' := (hR.isOpen_times h x).mem_nhds ht
    obtain ⟨a, b, ht, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds ht'
    rw [← uIcc_of_le (ht.1.trans ht.2)] at hn hs
    obtain ⟨f, hf, ha, _⟩ := (hR.pass_flow_sub (hs left_mem_uIcc) (hs right_mem_uIcc)).arc
    refine ⟨_, hn, hf.congr fun s hsi =>
      (hR.pass_flow_sub (hs left_mem_uIcc) (hs hsi)).unique ?_ hR⟩
    rw [← ha]
    exact hf.pass ordConnected_uIcc left_mem_uIcc hsi
  refine ⟨fun _ ht => (R.pass_flow ht).good_right, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨I, hI, hf⟩ := aux ht
    exact ((hf.continuous t (mem_of_mem_nhds hI)).continuousAt hI).continuousWithinAt
  · intro t ht
    obtain ⟨I, hI, hf⟩ := aux ht
    refine (hf.isolated (mem_of_mem_nhds hI)).filter_mono ?_
    rw [nhdsWithin_eq_nhds.mpr hI]
    exact nhdsWithin_le_nhds
  · intro t ht ho
    obtain ⟨I, hI, hf⟩ := aux ht
    exact ((hf.deriv (mem_of_mem_nhds hI) ho).hasDerivAt hI).hasDerivWithinAt

theorem closure_reachable_ordinary (hx : R.Good h x) :
    x ∈ closure {y | y.Ordinary ∧ ∃ t, R.Pass h x y t} := by
  have ht := zero_mem_times.mpr hx
  have hn := (hR.isOpen_times h x).mem_nhds ht
  have hf := hR.arc_flow h x
  have hc : Tendsto (fun t => R.flow h t x) (𝓝[≠] 0) (𝓝 x) := by
    rw [← show 𝓝 (R.flow h 0 x) = 𝓝 x from congrArg _ (flow_zero hx)]
    exact ((hf.continuous 0 ht).continuousAt hn).continuousWithinAt
  apply mem_closure_of_tendsto hc
  have ho := hf.isolated ht
  rw [nhdsWithin_eq_nhds.mpr hn] at ho
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ho, hn] with t ho ht hne
  exact ⟨ho hne, t, R.pass_flow ht⟩

/-- Ordinary points are dense on the regularized energy surface. -/
theorem closure_ordinary (hx : R.Good h x) :
    x ∈ closure {y | R.Good h y ∧ y.Ordinary} := by
  refine closure_mono ?_ (hR.closure_reachable_ordinary hx)
  rintro y ⟨ho, _, hp⟩
  exact ⟨hp.good_right, ho⟩

/-- Existence of local analytic regularized chart solutions. Together with
`strictMonoOn_clock`, `pass_of_chart` and uniqueness, this describes **any**
passage locally, including at contact. -/
theorem exists_chart (h : ℝ) (hz : z ∈ R.chartDom c) :
    ∃ (g : ℝ → Z) (T : ℝ → ℝ), g 0 = z ∧ T 0 = 0 ∧
      AnalyticAt ℝ g 0 ∧ AnalyticAt ℝ T 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), g s ∈ R.chartDom c ∧
        HasDerivAt g (R.XK c h (g s)) s ∧
        HasDerivAt T (R.clock c (g s)) s := by
  have h0 : 0 ∈ (R.chartVF c).times (z, h, 0) := (R.chartVF c).zero_mem_times.mpr ⟨hR, hz⟩
  have han : AnalyticAt ℝ (R.chartSol c (z, h, 0)) 0 := by
    exact (hR.familyOn.chartSol_param (mem_univ (0 : ℝ)) h0).2.comp
      (f := fun t => ((0 : ℝ), t, z, h, (0 : ℝ)))
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
  refine ⟨_, _, ?_, ?_, analyticAt_fst.comp han, analyticAt_snd.comp (analyticAt_snd.comp han), ?_⟩
  · simp only [Function.comp_apply, chartSol_zero]
  · simp only [Function.comp_apply, chartSol_zero]
  · exact (((R.chartVF c).isOpen_times _).eventually_mem h0).mono fun _ hs =>
      ⟨chartSol_mem hs, chartSol_deriv_fst hs, chartSol_deriv_time hs⟩

end Valid

/-! ## Direction through contact -/

open NormedSpace renaming normalize → unitV

private theorem tendsto_unit_invert {Q P : ℝ → V d} {u : V d} (hu : u ≠ 0)
    (hQ : Tendsto Q (𝓝[≠] 0) (𝓝 u))
    (hP : Tendsto (fun s => s⁻¹ • P s) (𝓝[≠] 0) (𝓝 (-(2 * ‖u‖)⁻¹ • u))) :
    Tendsto (fun s => unitV (Kepler.invert (Q s, P s)).1) (𝓝[≠] 0) (𝓝 (-unitV u)) := by
  let D (s : ℝ) := (Kepler.invert (Q s, s⁻¹ • P s)).1
  have hd : Tendsto D (𝓝[≠] 0) (𝓝 ((-1 / 4 : ℝ) • u)) := by
    have he : (-1 / 4 : ℝ) • u = (Kepler.invert (u, -(2 * ‖u‖)⁻¹ • u)).1 := by
      simp only [Kepler.invert, ← real_inner_self_eq_norm_sq]
      vector [real_inner_self_eq_norm_sq u, norm_ne_zero_iff.mpr hu]
    rw [he]
    exact ((hP.norm.pow 2).smul hQ).sub ((tendsto_const_nhds.mul (hQ.inner hP)).smul hP)
  have ht : Tendsto (fun s => unitV (D s)) (𝓝[≠] 0) (𝓝 (-unitV u)) := by
    have hn : (-1 / 4 : ℝ) < 0 := by norm_num
    rw [← NormedSpace.normalize_smul_of_neg hn]
    exact (hd.norm.inv₀ (norm_ne_zero_iff.mpr (smul_ne_zero hn.ne hu))).smul hd
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : D s = s⁻¹ ^ 2 • (Kepler.invert (Q s, P s)).1 := by
    simp only [D, Kepler.invert, ← real_inner_self_eq_norm_sq]
    vector
  rw [he, NormedSpace.normalize_smul_of_pos (sq_pos_of_ne_zero (inv_ne_zero hs))]

/-- On either side of a contact along an arc, the unit separation vector tends
to `-Q / ‖Q‖`. In particular, collinear contact preserves particle order. -/
theorem Arc.tendsto_unit (hf : R.Arc h f I) (hR : R.Valid) (hI : I.OrdConnected)
    (ha : a ∈ I) (hi : (f a).Contact i) :
    let Q := R.q i ((f a).read (some i))
    Tendsto (fun t => let q := R.q i ((f t).read none); ‖q‖⁻¹ • q)
      (𝓝[I \ {a}] a) (𝓝 (-(‖Q‖⁻¹ • Q))) := by
  have hx : R.Shell (f a, h, a) := hf.good ha
  let z s := (R.step (some i) s (f a, h, a)).1.read (some i)
  have hz : z 0 = (f a).read (some i) := by simp only [z, hx.step_zero hR hi.1]
  dsimp only
  rw [← hz]
  have hm : z 0 ∈ R.chartDom (some i) := hz ▸ (hf.good ha).mem hR hi.1
  have hp : R.p i (z 0) = 0 := hz ▸ (hf.good ha).p_zero hR hi
  have hd : HasDerivAt z (R.XK (some i) h (z 0)) 0 := by
    exact hasFDerivAt_fst.comp_hasDerivAt _ (hx.ok_zero hR hi.1).deriv
  have ht : Tendsto (fun s => unitV (R.q i (R.invert i (z s)))) (𝓝[≠] 0)
      (𝓝 (-unitV (R.q i (z 0)))) := by
    simp only [q, hR.proj_invert]
    have hproj := (R.proj i).hasFDerivAt.comp_hasDerivAt _ hd
    apply tendsto_unit_invert (Q := fun s => R.q i (z s)) (P := fun s => R.p i (z s)) hm.1
      hproj.continuousAt.fst.continuousWithinAt
    rw [hR.XK_of_zero hm hp, hR.proj_inj] at hproj
    unfold p at hp
    simpa only [zero_add, Function.comp_apply, hp, sub_zero] using!
      (hasFDerivAt_snd.comp_hasDerivAt _ hproj).tendsto_slope_zero
  intro U hU
  obtain ⟨V, hV, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ht hU)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hx.hits hR hi.1 hV, eventually_nhdsWithin_iff.mp (hf.isolated ha)]
  rintro t ⟨s, hsv, hok, he⟩ ho ⟨htI, hne⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [hx.step_zero hR hi.1] at he
    exact hne he.symm
  have hp' := (hok.pass hx).2
  rw [he] at hp'
  have heq := (hf.pass hI ha htI).unique hp' hR
  have hc : (f t).Has (some i) := heq ▸ hok.has
  change unitV (R.q i ((f t).read none)) ∈ U
  rw [← R.phys_of_ordinary (ho htI hne), (hf.good htI).phys_of_has hR hc, heq]
  exact hs ⟨hsv, hs0⟩

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
