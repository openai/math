module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaProfile
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Localization and dyadic sampling

* Constructing a sampling stencil. Use a finite cover of the torus; at each
  center shrink the directions by positive scaling, to meet both the
  requested cone size and the buffer requirement.
* Vanishing of distributions; localization by smooth cutoffs.
* Gluing with the smooth partition of unity and Sobolev estimates.
* Sampling identity via periodized test functions. Gives exact locality,
  and representation by actual integrals for bounded measurable inputs.
* Value and gradient bounds using only the prescribed cones. Taylor
  cancellation on cones.
* Smoothing estimates; density and vanishing duality.

See V.A3.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed ComplexConjugate

variable {n : ℕ} {x y z : V n} {s t : ℝ} {O U : Set (V n)}

/-! ## Periodic cutoffs -/

theorem ParaLocal.tsupport_periodSum {E : Type*} [NormedAddCommGroup E]
    {f : V n → E} (hf : HasCompactSupport f) (hx : x ∈ tsupport (periodSum f)) :
    ∃ k, x + grid k ∈ tsupport f := by
  by_contra! h
  obtain ⟨S, hs⟩ := (eventuallyEq_periodSum hf x).exists
  have he : ∀ᶠ y in 𝓝 x, ∀ k ∈ S, f (y + grid k) = 0 :=
    (eventually_all_finset S).mpr fun k _ =>
      (tendsto_id.add_const (grid k)).eventually (notMem_tsupport_iff_eventuallyEq.mp (h k))
  refine notMem_tsupport_iff_eventuallyEq.mpr (hs.trans ?_) hx
  exact he.mono fun _ hy => Finset.sum_eq_zero hy

private theorem cutoff (hx : O ∈ 𝓝 x) :
    ∃ f : V n → ℝ, TPer f ∧ ContDiff ℝ ∞ f ∧ (∀ y, 0 ≤ f y) ∧ 0 < f x ∧
      (∀ y ∈ tsupport f, ∃ k, y + grid k ∈ O) := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have ge (y) : b y ≤ periodSum b y := by
    simpa using le_hasSum (hasSum_period b.hasCompactSupport y) 0 (fun _ _ => b.nonneg)
  have hx' : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  refine ⟨_, tper_periodSum _, contDiff_periodSum b.hasCompactSupport b.contDiff,
    fun y => b.nonneg.trans (ge y), lt_of_lt_of_le (hx'.symm ▸ one_pos) (ge x), fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := ParaLocal.tsupport_periodSum b.hasCompactSupport hy
  exact ⟨k, hs (b.tsupport_eq ▸ hk)⟩

theorem TorOpen.para_cutoff (h : TorOpen O) (hx : x ∈ O) :
    ∃ f : V n → ℝ, TPer f ∧ ContDiff ℝ ∞ f ∧ 0 < f x ∧ tsupport f ⊆ O :=
  let ⟨f, hp, hd, _, hf, hs⟩ := cutoff (h.isOpen.mem_nhds hx)
  ⟨f, hp, hd, hf, fun _ hy => let ⟨k, hk⟩ := hs _ hy; (h.shift _ k).mp hk⟩

/-! ## Geometry -/

namespace Patch

variable (p : Patch n)

theorem cone_mono (h : s ≤ t) : p.cone x s ⊆ p.cone x t := by
  rintro _ ⟨y, hy, a, ha, e⟩
  exact ⟨y, hy, a, ⟨ha.1, ha.2.trans h⟩, e⟩

open scoped Pointwise in
theorem cone_add (hy : y ∈ p.cone x s) : p.cone y t ⊆ p.cone x (s+t) := by
  obtain ⟨u, hu, a, ha, rfl⟩ := hy
  rintro _ ⟨v, hv, b, hb, rfl⟩
  have hd : Convex ℝ p.dirs := convex_ball ..
  have hadd : a • u + b • v ∈ (a+b) • p.dirs := by
    rw [hd.add_smul ha.1.le hb.1.le]
    exact add_mem_add (smul_mem_smul_set hu) (smul_mem_smul_set hv)
  obtain ⟨w, hw, e⟩ := hadd
  exact ⟨w, hw, a+b, ⟨add_pos ha.1 hb.1, add_le_add ha.2 hb.2⟩, by rw [add_assoc, ← e]⟩

theorem torOpen_buffer : TorOpen p.buffer := by
  refine ⟨isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball, ?_⟩
  have step (x) (k) : x ∈ p.buffer → x + grid k ∈ p.buffer := by
    intro hx
    obtain ⟨y, hy, hd⟩ := mem_iUnion₂.mp hx
    let e := Homeomorph.addRight (grid k)
    have he : e ⁻¹' Function.support p.χ = Function.support p.χ :=
      Set.ext fun z => by simp [e, p.per z k]
    have h : y + grid k ∈ tsupport p.χ := by
      change y ∈ e ⁻¹' closure _
      rwa [e.preimage_closure, he]
    exact mem_iUnion₂.mpr ⟨_, h, by simpa [Metric.mem_ball] using hd⟩
  exact fun x k => ⟨fun h => by simpa using step _ (-k) h, step x k⟩

theorem isOpen_mask (h : IsOpen O) : IsOpen (p.mask O) :=
  h.inter p.torOpen_buffer.isOpen

theorem torOpen_mask (h : TorOpen O) : TorOpen (p.mask O) :=
  h.inter p.torOpen_buffer

end Patch

theorem Stencil.Samples.cone_mask {st : Stencil n} (h : st.Samples O U)
    (i : Fin st.size) (hx : x ∈ U) (hs : x ∈ tsupport (st.patch i).χ) :
    (st.patch i).cone x 1 ⊆ (st.patch i).mask O :=
  fun _ hy =>
    ⟨h.sub i hx ((st.patch i).tsupport_subset_buffer hs) hy,
     mem_iUnion₂.mpr ⟨_, hs, (st.patch i).cone_subset_ball _ le_rfl hy⟩⟩

/-! ## Constructing stencils -/

namespace ParaLocal

private theorem makePatch (χ : V n → ℝ) (hper : TPer χ)
    (hn : ∀ x, 0 ≤ χ x) (hc : ContDiff ℝ ∞ χ)
    (a : V n) {r : ℝ} (hr : 0 < r) :
    ∃ p : Patch n, p.χ = χ ∧ p.center = a ∧ p.radius = r := by
  have hr' := half_pos hr
  let f : ContDiffBump a :=
    { rIn := (r/2)/2
      rOut := r/2
      rIn_pos := half_pos hr'
      rIn_lt_rOut := half_lt_self hr' }
  refine ⟨⟨χ, hper, hn, hc, a, r, hr, f.normed volume, f.contDiff_normed,
    ?_, f.integral_normed⟩, rfl, rfl, rfl⟩
  rw [f.tsupport_normed_eq]
  exact Metric.closedBall_subset_ball (half_lt_self hr)

variable {A : Type} {ε : ℝ}

private def Covers (p : Patch n) (R : V n → V n → Prop) : Prop :=
  ∀ z ∈ p.buffer, ∀ y ∈ p.dirs, ∀ t ∈ Ioc (0 : ℝ) 1, R z (t • y)

open scoped Pointwise in
private theorem patch (l : Filter A) (R : A → V n → V n → Prop)
    (hs : ∀ᶠ a in l, ∀ z k y, R a (z + grid k) y → R a z y)
    (hl : ∃ v ∈ 𝓝 x, ∃ c, ∃ r : ℝ, 0 < r ∧
      ∀ᶠ a in l, ∀ z ∈ v, ∀ y ∈ Metric.ball c r, ∀ t ∈ Ioc (0 : ℝ) 1, R a z (t • y))
    (he : 0 < ε) :
    ∃ p : Patch n, 0 < p.χ x ∧ p.reach < ε ∧ ∀ᶠ a in l, Covers p (R a) := by
  obtain ⟨v, hv, c, r, hr, h⟩ := hl
  obtain ⟨d, hd, hv⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨f, hp, hf, hn, hx, hcut⟩ := cutoff (Metric.ball_mem_nhds x (half_pos hd))
  obtain ⟨a, ha, ha'⟩ := exists_between (show 0 < min (min ε (d/2) / (‖c‖+r)) 1 by positivity)
  obtain ⟨ha', ha1⟩ := lt_min_iff.mp ha'
  obtain ⟨p, e, ec, er⟩ := makePatch f hp hn hf (a • c) (mul_pos (norm_pos_iff.mpr ha.ne') hr)
  have hrch : p.reach < min ε (d/2) := by
    rw [Patch.reach, ec, er, norm_smul, ← mul_add, Real.norm_of_nonneg ha.le]
    exact (lt_div_iff₀ (by positivity)).mp ha'
  refine ⟨p, e.symm ▸ hx, (lt_min_iff.mp hrch).1, ?_⟩
  filter_upwards [hs, h] with i hs h z hz y hy t ht
  obtain ⟨w, hw, hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨k, hk⟩ := hcut w (e ▸ hw)
  have hv' : z + grid k ∈ v := by
    refine hv (Metric.mem_ball.mpr ((dist_triangle _ (w+grid k) _).trans_lt ?_))
    rw [dist_add_right]
    exact (add_lt_add ((Metric.mem_ball.mp hz).trans (lt_min_iff.mp hrch).2)
      (Metric.mem_ball.mp hk)).trans_le (add_halves _).le
  rw [Patch.dirs, ec, er, ← smul_ball ha.ne'] at hy
  obtain ⟨u, hu, hy⟩ := hy
  change a • u = y at hy
  rw [← hy, smul_smul]
  exact hs z k _ (h _ hv' u hu _ ⟨mul_pos ht.1 ha, (mul_le_of_le_one_left ha.le ht.2).trans ha1.le⟩)

private theorem normalize (l : Filter A) (R : A → V n → V n → Prop)
    {m : ℕ} (p : Fin m → Patch n)
    (h : ∀ i, (p i).reach < ε ∧ ∀ᶠ a in l, Covers (p i) (R a))
    (hc : ∀ x, ∃ i, 0 < (p i).χ x) :
    ∃ st : Stencil n, st.Narrow ε ∧ ∀ᶠ a in l, ∀ i, Covers (st.patch i) (R a) := by
  let f := fun x => ∑ i, (p i).χ x
  have hf (x) : 0 < f x :=
    Finset.sum_pos' (fun i _ => (p i).nonneg x) ((hc x).imp fun _ hi => ⟨Finset.mem_univ _, hi⟩)
  have hp : TPer f := fun x k => Finset.sum_congr rfl fun i _ => (p i).per x k
  have hd : ContDiff ℝ ∞ f := ContDiff.sum fun i _ => (p i).smooth
  let q (i) : Patch n := { p i with
    χ := fun x => (p i).χ x / f x
    nonneg := fun x => div_nonneg ((p i).nonneg x) (hf x).le
    per := fun x k => congrArg₂ _ ((p i).per x k) (hp x k)
    smooth := (p i).smooth.div hd fun x => (hf x).ne'
  }
  have ht (x) : ∑ i, (q i).χ x = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self (hf x).ne'
  refine ⟨⟨m, q, ht⟩, fun i => (h i).1, eventually_all.mpr fun i => (h i).2.mono ?_⟩
  intro a ha z hz
  obtain ⟨w, hw, hz⟩ := mem_iUnion₂.mp hz
  have hsub : tsupport (q i).χ ⊆ tsupport (p i).χ := by
    apply closure_mono
    simp only [q, Function.support_div]
    exact inter_subset_left
  exact ha z (mem_iUnion₂.mpr ⟨w, hsub hw, hz⟩)

private theorem stencil (l : Filter A) (R : A → V n → V n → Prop)
    (hs : ∀ᶠ a in l, ∀ z k y, R a (z + grid k) y → R a z y)
    (hl : ∀ x, ∃ v ∈ 𝓝 x, ∃ c, ∃ r : ℝ, 0 < r ∧
      ∀ᶠ a in l, ∀ z ∈ v, ∀ y ∈ Metric.ball c r, ∀ t ∈ Ioc (0 : ℝ) 1, R a z (t • y))
    (he : 0 < ε) :
    ∃ st : Stencil n, st.Narrow ε ∧ ∀ᶠ a in l, ∀ i, Covers (st.patch i) (R a) := by
  choose p hp using fun x => patch l R hs (hl x) he
  have hc : IsCompact (Icc (0 : V n) (0+1)) := isCompact_Icc
  obtain ⟨t, _, ht⟩ := hc.elim_nhds_subcover (fun x => {z | 0 < (p x).χ z})
    (fun x _ => (p x).smooth.continuous.continuousAt (Ioi_mem_nhds (hp x).1))
  refine normalize l R (fun i => p (t.equivFin.symm i)) (fun i => (hp _).2) fun x => ?_
  obtain ⟨k, hk⟩ := exists_grid_Icc 0 x
  obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (ht hk)
  exact ⟨t.equivFin ⟨y, hy⟩, by simpa [(p y).per x k] using h⟩

end ParaLocal

theorem exists_stencil_cone' {n : ℕ} (R : V n → V n → Prop)
    (hshift : ∀ x k y, R (x + grid k) y ↔ R x y)
    (hlocal : ∀ x, ∃ v ∈ 𝓝 x, ∃ c, ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ v, ∀ y ∈ Metric.ball c r, ∀ t ∈ Ioc (0 : ℝ) 1, R z (t • y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ st : Stencil n, st.Narrow ε ∧ ∀ i, ∀ x ∈ (st.patch i).buffer,
      ∀ y ∈ (st.patch i).dirs, ∀ t ∈ Ioc (0 : ℝ) 1, R x (t • y) := by
  simpa only [eventually_pure, ParaLocal.Covers] using
    ParaLocal.stencil (pure ()) (fun _ => R)
      (eventually_pure.mpr fun x k y => (hshift x k y).mp)
      (by simpa only [eventually_pure]) hε

theorem exists_stencil_eventually' {n : ℕ} {A : Type} (l : Filter A)
    (R : A → Set (V n) → Set (V n) → Prop)
    (hd : ∀ᶠ a in l, ∀ O U, R a O U →
      TorOpen O ∧ ∀ (x : V n) (k : Λ n), x + grid k ∈ U ↔ x ∈ U)
    (hlocal : ∀ x : V n, ∃ v ∈ 𝓝 x, ∃ c : V n, ∃ r : ℝ, 0 < r ∧
      ∀ᶠ a in l, ∀ O U, R a O U → ∀ z ∈ v ∩ U, ∀ y ∈ Metric.ball c r,
        ∀ t ∈ Ioc (0 : ℝ) 1, z + t • y ∈ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ st : Stencil n, st.Narrow ε ∧ ∀ᶠ a in l, ∀ O U, R a O U → st.Samples O U := by
  let P (a : A) (z y : V n) := ∀ O U, R a O U → z ∈ U → z + y ∈ O
  have hs : ∀ᶠ a in l, ∀ z k y, P a (z + grid k) y → P a z y := by
    refine hd.mono fun a ha z k y hz O U h hu => ?_
    obtain ⟨ho, he⟩ := ha O U h
    exact (ho.shift _ k).mp (by rw [add_right_comm]; exact hz O U h ((he z k).mpr hu))
  obtain ⟨st, hw, hc⟩ := ParaLocal.stencil l P hs (fun x =>
      let ⟨v, hv, c, r, hr, h⟩ := hlocal x
      ⟨v, hv, c, r, hr, h.mono fun _ ha z hz y hy t ht O U h hu =>
        ha O U h z ⟨hz, hu⟩ y hy t ht⟩) hε
  refine ⟨st, hw, ?_⟩
  filter_upwards [hd, hc] with a ha hc O U h
  refine ⟨(ha O U h).1, fun i z hu hz => ?_⟩
  rintro _ ⟨y, hy, t, ht, rfl⟩
  exact hc i z hz y hy t ht O U h hu

/-! ## Distributional vanishing -/

variable {u : Arr (Λ n)}

theorem Rapid.smooth (hu : Rapid u) : ContDiff ℝ ∞ (synth u) :=
  smooth_synth hu

theorem Rapid.gone (hu : Rapid u) (hz : EqOn (synth u) 0 O) : Gone O u :=
  analyze_synth hu.summable ▸ Gone.of_memLp (memLp_tvol hu.smooth.continuous _) hz

theorem Rapid.pd (hu : Rapid u) (i : Fin n) :
    pd i (synth u) = synth (diffOp i u) :=
  pd_synth hu.summable (fun j => (hu.diff j).summable) i

theorem Gone.test_analyze (hu : Gone O u) {f : V n → ℂ} (hp : TPer f)
    (hc : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ O) :
    pair (analyze f) u = 0 :=
  hu.test (fits_analyze_smooth hp hc) (by rwa [synth_analyze_smooth hp hc])

theorem Gone.eqOn_of_analyze (hO : TorOpen O)
    {f : V n → ℂ} (hp : TPer f) (hc : ContinuousOn f O)
    (hi : MemLp f 2 tvol) (hz : Gone O (analyze f)) : EqOn f 0 O := by
  intro x hx
  obtain ⟨b, pb, db, bx, hs⟩ := hO.para_cutoff hx
  have cb : ContDiff ℝ ∞ (fun y => (b y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp db
  let g y := (b y : ℂ) * f y
  have pg : TPer g := fun y l => by simp only [g, pb y l, hp y l]
  have cg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases h : y ∈ tsupport b
    · exact cb.continuous.continuousAt.mul (hc.continuousAt (hO.isOpen.mem_nhds (hs h)))
    · refine continuousAt_const (y := (0:ℂ)) |>.congr ?_
      exact (notMem_tsupport_iff_eventuallyEq.mp h).mono fun z hz => by simp [g, hz]
  have az : analyze g = 0 := by
    funext k
    let ψ y := osc k y * (b y : ℂ)
    have pp : TPer ψ := fun y l => by simp only [ψ, pb y l, tper_osc k y l]
    have cp : ContDiff ℝ ∞ ψ := (contDiff_osc k).mul cb
    have sp : tsupport ψ ⊆ O :=
      tsupport_mul_subset_right.trans
        ((tsupport_comp_subset Complex.ofReal_zero b).trans hs)
    rw [analyze_eq (integrable_tvol cg), Pi.zero_apply, ← hz.test_analyze pp cp sp,
      pair_analyze (memLp_tvol cp.continuous _) hi]
    simp [ψ, g, conj_osc, mul_assoc]
  have e : g = 0 := eq_of_analyze pg cg (fun _ _ => rfl) continuous_const
    (by rwa [map_zero])
  exact (mul_eq_zero.mp (congrFun e x)).resolve_left (by exact_mod_cast bx.ne')

theorem gone_analyze_iff' {n : ℕ} {O : Set (V n)} (hO : TorOpen O)
    {f : V n → ℂ} (hp : TPer f) (hc : Continuous f) :
    Gone O (analyze f) ↔ EqOn f 0 O :=
  ⟨Gone.eqOn_of_analyze hO hp hc.continuousOn (memLp_tvol hc _),
   Gone.of_memLp (memLp_tvol hc _)⟩

theorem vanish_vanalyze_iff' {n : ℕ} {O : Set (V n)} (hO : TorOpen O)
    {I : Type} {f : V n → I → ℂ} (hp : TPer f) (hc : Continuous f) :
    Vanish O (vanalyze f) ↔ EqOn f 0 O := by
  have hh (i) : Gone O (pr i (vanalyze f)) ↔ EqOn (fun x => f x i) 0 O := by
    rw [pr_vanalyze]
    exact gone_analyze_iff' hO (fun x k => congrFun (hp x k) i)
      ((continuous_apply i).comp hc)
  exact ⟨fun h x hx => funext fun i => (hh i).mp (h i) hx,
         fun h i => (hh i).mpr fun _ hx => congrFun (h hx) i⟩

theorem Gone.diff' (h : Gone O u) (i : Fin n) : Gone O (diffOp i u) := by
  refine ⟨h.distr.diff i, fun {v} hv hs => ?_⟩
  rw [← neg_eq_zero, ← pair_diffOp]
  apply h.test (hv.diff i)
  rw [← hv.pd]
  refine subset_trans ?_ ((tsupport_fderiv_subset ℝ).trans hs)
  apply closure_mono
  intro x hx hz
  exact hx (by rw [SmoothBranching.pd, hz]; rfl)

theorem Vanish.diff' {I : Type} {v : FSeq n I} (h : Vanish O v)
    (i : Fin n) : Vanish O (vdiffOp i v) :=
  fun j => pr_vdiffOp i v j ▸ (h j).diff' i

/-! ## Weights -/

namespace Patch

variable (p : Patch n)

def χC (x : V n) : ℂ := p.χ x

theorem χC_per : TPer p.χC :=
  fun x k => congrArg Complex.ofReal (p.per x k)

theorem χC_smooth : ContDiff ℝ ∞ p.χC :=
  Complex.ofRealCLM.contDiff.comp p.smooth

theorem weight_maps (r : ℝ) : Maps (sob r) (sob r) p.weight :=
  maps_mulOp_sob p.χC_per (p.χC_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) (Nat.le_ceil |r|)

theorem weight_rapid (hu : Rapid u) : Rapid (p.weight u) :=
  fun _ => (p.weight_maps _).ap (hu _)

theorem flip_weight (u : Arr (Λ n)) :
    flipConj (p.weight u) = p.weight (flipConj u) := by
  change flipConj (mulOp p.χC u) = _
  have e : star p.χC = p.χC := funext fun _ => Complex.conj_ofReal _
  rw [flipConj_mulOp, e]
  rfl

theorem synth_weight (hu : Fits (sob s) u) (hs : (n:ℝ)/2 < s) :
    synth (p.weight u) = p.χC * synth u :=
  hu.synth_mulOp hs p.χC_per (p.χC_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) (Nat.le_ceil _)

theorem synth_weight_rapid (hu : Rapid u) :
    synth (p.weight u) = p.χC * synth u :=
  p.synth_weight (hu _) (lt_add_one _)

theorem gone_weight (hu : Rapid u)
    (hz : ∀ x ∈ O, x ∈ tsupport p.χ → synth u x = 0) :
    Gone O (p.weight u) := by
  apply (p.weight_rapid hu).gone
  intro x hx
  rw [p.synth_weight_rapid hu, Pi.mul_apply]
  by_cases h : x ∈ tsupport p.χ
  · simp [hz x hx h]
  · simp [χC, image_eq_zero_of_notMem_tsupport h]

end Patch

namespace Stencil

variable (st : Stencil n)

/-- Blend outputs patch-by-patch. -/
def blend : (Patch n → Arr (Λ n)) →ₗ[ℂ] Arr (Λ n) :=
  ∑ i, (st.patch i).weight ∘ₗ LinearMap.proj (st.patch i)

theorem blend_eq (a : Patch n → Arr (Λ n)) :
    st.blend a = ∑ i, (st.patch i).weight (a (st.patch i)) :=
  LinearMap.sum_apply ..

theorem glue_apply (A : Patch n → Op (Λ n) (Λ n)) (u : Arr (Λ n)) :
    st.glue A u = st.blend (fun p => A p u) := by
  rw [glue_eq, LinearMap.sum_apply, blend_eq]; rfl

theorem blend_const (u : Arr (Λ n)) : st.blend (fun _ => u) = u := by
  have he : ∑ i, (st.patch i).χC = fun _ => 1 := by
    funext x
    rw [Finset.sum_apply]
    simp [Patch.χC, ← Complex.ofReal_sum, st.total]
  rw [blend_eq, ← LinearMap.sum_apply]
  change (∑ i, mulOp (st.patch i).χC) u = u
  rw [← map_sum, he, mulOp_const]
  exact funext fun _ => one_mul _

theorem glue_const (A : Op (Λ n) (Λ n)) :
    st.glue (fun _ => A) = A := by
  ext1 u
  rw [glue_apply, blend_const]

theorem flip_blend (a : Patch n → Arr (Λ n)) :
    flipConj (st.blend a) = st.blend (fun p => flipConj (a p)) := by
  simp only [blend_eq, map_sum, Patch.flip_weight]

theorem rapid_blend {a : Patch n → Arr (Λ n)}
    (ha : ∀ i, Rapid (a (st.patch i))) : Rapid (st.blend a) := by
  rw [blend_eq]
  exact Rapid.sum fun i _ => (st.patch i).weight_rapid (ha i)

theorem gone_blend {a : Patch n → Arr (Λ n)} (ha : ∀ i, Rapid (a (st.patch i)))
    (hz : ∀ i, ∀ x ∈ O, x ∈ tsupport (st.patch i).χ → synth (a (st.patch i)) x = 0) :
    Gone O (st.blend a) := by
  rw [blend_eq]
  exact Gone.sum fun i _ => (st.patch i).gone_weight (ha i) (hz i)

theorem synth_blend {a : Patch n → Arr (Λ n)}
    (ha : ∀ i, Fits (sob s) (a (st.patch i))) (hs : (n:ℝ)/2 < s) :
    synth (st.blend a) = ∑ i, (st.patch i).χC * synth (a (st.patch i)) := by
  rw [blend_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => (st.patch i).synth_weight (ha i) hs

theorem support_blend {a : Patch n → Arr (Λ n)} (ha : ∀ i, Rapid (a (st.patch i)))
    (hz : ∀ i, ∀ x ∈ O, x ∈ tsupport (st.patch i).χ →
      synth (a (st.patch i)) =ᶠ[𝓝 x] 0) :
    tsupport (synth (st.blend a)) ⊆ Oᶜ := by
  rw [st.synth_blend (fun i => ha i _) (lt_add_one _)]
  intro x hx ho
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  have he : ∀ᶠ y in 𝓝 x, ∀ i, (st.patch i).χC y * synth (a (st.patch i)) y = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : x ∈ tsupport (st.patch i).χ
    · exact (hz i x ho h).mono fun _ hy => by simp [hy]
    · exact (notMem_tsupport_iff_eventuallyEq.mp h).mono fun _ hy => by simp [Patch.χC, hy]
  exact he.mono fun _ hy => by simp [hy]

theorem patch_exists : Nonempty (Fin st.size) := by
  by_contra h
  have := not_nonempty_iff.mp h
  simpa using st.total 0

theorem ball_blend (s : ℝ) {c : Patch n → ℝ} (hc : ∀ p, 0 < c p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a r},
      (∀ i, Ball (sob s) (a (st.patch i)) (c (st.patch i) * r)) →
      Ball (sob s) (st.blend a) (C*r) := by
  choose d hd using fun i => (st.patch i).weight_maps s
  have := st.patch_exists
  refine ⟨∑ i, (d i + 1) * c (st.patch i), ?_, fun ha => ?_⟩
  · exact Finset.sum_pos (fun i _ =>
      mul_pos (add_pos_of_nonneg_of_pos (hd i).nonneg one_pos) (hc _)) Finset.univ_nonempty
  rw [blend_eq, Finset.sum_mul]
  refine Ball.sum fun i _ => ?_
  rw [mul_assoc]
  exact ((hd i).mono (le_add_of_nonneg_right zero_le_one)).ap (ha i)

theorem bd_glue (t : ℝ) {c : Patch n → ℝ} (hc : ∀ p, 0 < c p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s A r},
      (∀ i, Bd (sob s) (sob t) (A (st.patch i)) (c (st.patch i) * r)) →
      Bd (sob s) (sob t) (st.glue A) (C*r) := by
  obtain ⟨C, hC, h⟩ := st.ball_blend t hc
  refine ⟨C, hC, fun hA => ⟨?_, fun hu => ?_⟩⟩
  · obtain ⟨i⟩ := st.patch_exists
    exact mul_nonneg hC.le (nonneg_of_mul_nonneg_right (hA i).nonneg (hc _))
  rw [glue_apply, mul_assoc]
  exact h fun i => by rw [← mul_assoc]; exact (hA i).ap hu

end Stencil

/-! ## Weak limits -/

namespace ParaLocal

/-- Pointwise convergence with uniform Sobolev bound. -/
structure WeakAt {A : Type*} (s : ℝ) (f : A → Arr (Λ n))
    (l : Filter A) (u : Arr (Λ n)) : Prop where
  tendsto : Tendsto f l (𝓝 u)
  bounded : ∃ r, ∀ᶠ a in l, Ball (sob s) (f a) r

namespace WeakAt

variable {A : Type*} {l : Filter A} {v : Arr (Λ n)} {f g : A → Arr (Λ n)}

theorem fits [l.NeBot] (h : WeakAt s f l u) : Fits (sob s) u :=
  let ⟨_, hb⟩ := h.bounded
  (Ball.of_tendsto h.tendsto hb).fits

theorem sub (h : WeakAt s f l u) (j : WeakAt s g l v) :
    WeakAt s (fun a => f a - g a) l (u - v) :=
  let ⟨_, hb⟩ := h.bounded
  let ⟨_, jb⟩ := j.bounded
  ⟨h.tendsto.sub j.tendsto, _, (hb.and jb).mono fun _ hh => hh.1.sub hh.2⟩

theorem sum {ι : Type*} {z : Finset ι} {x : ι → Arr (Λ n)} {y : ι → A → Arr (Λ n)}
    (h : ∀ i, WeakAt s (y i) l (x i)) :
    WeakAt s (fun a => ∑ i ∈ z, y i a) l (∑ i ∈ z, x i) := by
  choose r hr using fun i => (h i).bounded
  refine ⟨tendsto_finsetSum _ fun i _ => (h i).tendsto, ∑ i ∈ z, r i, ?_⟩
  exact ((eventually_all_finset z).mpr fun i _ => hr i).mono fun _ hi => Ball.sum hi

theorem map (h : WeakAt s f l u) {T : Op (Λ n) (Λ n)} (ht : Maps (sob s) (sob t) T) :
    WeakAt t (fun a => T (f a)) l (T u) :=
  let ⟨_, hb⟩ := h.bounded
  ⟨ht.tendsto h.tendsto hb, _, hb.mono fun _ ha => ht.self.ap ha⟩

theorem gone [l.NeBot] (h : WeakAt s f l u) (hz : ∀ᶠ a in l, Gone O (f a)) : Gone O u :=
  let ⟨_, hb⟩ := h.bounded
  Gone.of_tendsto h.tendsto hb hz

theorem blend (st : Stencil n) {x : Patch n → Arr (Λ n)} {y : A → Patch n → Arr (Λ n)}
    (h : ∀ i, WeakAt s (fun a => y a (st.patch i)) l (x (st.patch i))) :
    WeakAt s (fun a => st.blend (y a)) l (st.blend x) := by
  simp only [Stencil.blend_eq]
  exact sum fun i => (h i).map ((st.patch i).weight_maps s)

end WeakAt
end ParaLocal

/-! ## Sampling against an individual bump -/

namespace ParaLocal

variable {f g b : V n → ℂ} {a : ℝ}

/-- Bounded measurable periodic function. -/
structure BMF (f : V n → ℂ) : Prop where
  per : TPer f
  meas : Measurable f
  bounded : ∃ C, ∀ x, ‖f x‖ ≤ C

namespace BMF

theorem of_cont (hp : TPer f) (hc : Continuous f) : BMF f :=
  ⟨hp, hc.measurable, hp.exists_bound hc⟩

theorem of_rapid (h : Rapid u) : BMF (synth u) :=
  of_cont (tper_synth _) h.smooth.continuous

theorem sub (hf : BMF f) (hg : BMF g) : BMF (f - g) where
  per x k := congrArg₂ (· - ·) (hf.per x k) (hg.per x k)
  meas := hf.meas.sub hg.meas
  bounded :=
    let ⟨C, hC⟩ := hf.bounded
    let ⟨D, hD⟩ := hg.bounded
    ⟨C+D, fun _ => (norm_sub_le ..).trans (add_le_add (hC _) (hD _))⟩

theorem indicator (hf : BMF f) (h : TorOpen O) : BMF (O.indicator f) :=
  ⟨h.per_indicator hf.per, hf.meas.indicator h.isOpen.measurableSet,
    hf.bounded.imp fun _ hb x => (norm_indicator_le_norm_self ..).trans (hb x)⟩

theorem lp (hf : BMF f) : MemLp f 2 tvol :=
  let ⟨_, hb⟩ := hf.bounded
  MemLp.of_bound hf.meas.aestronglyMeasurable _ (.of_forall hb)

theorem distr (hf : BMF f) : Distr (analyze f) :=
  ⟨0, by rw [sob_zero]; exact fits_analyze hf.lp⟩

theorem integrable_mul (hf : BMF f) (hb : Integrable b)
    {v : V n → V n} (hv : Continuous v) :
    Integrable (fun y => b y * f (v y)) := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact (hb.norm.mul_const C).mono'
    (hb.1.mul (hf.meas.comp hv.measurable).aestronglyMeasurable)
    (.of_forall fun _ =>
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)))

end BMF

def kernel (b : V n → ℂ) (a : ℝ) (x z : V n) :=
  (a ^ Module.finrank ℝ (V n))⁻¹ • b (a⁻¹ • (z-x))

def test (b : V n → ℂ) (a : ℝ) (x : V n) :=
  fun z => conj (periodSum (kernel b a x) z)

def sample (b : V n → ℂ) (a : ℝ) (u : Arr (Λ n)) (x : V n) :=
  pair (analyze (test b a x)) u

private theorem kernel_integral (ha : 0 < a) :
    ∫ z, kernel b a x z * f z = ∫ y, b y * f (x + a • y) := by
  simp only [kernel, smul_mul_assoc]
  rw [integral_smul, ← integral_add_left_eq_self _ x,
    ← Measure.integral_comp_smul_of_nonneg _ _ _ (hR := ha.le)]
  simp [inv_smul_smul₀ ha.ne']

/-- A test bump supported in a patch's directions. -/
structure Bump (p : Patch n) (b : V n → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ b
  support : tsupport b ⊆ p.dirs

namespace Bump
open SmoothBranching.Extensions

variable {p : Patch n}

theorem main (p : Patch n) : Bump p p.bfun :=
  ⟨p.bfun_smooth, (tsupport_comp_subset Complex.ofReal_zero _).trans p.bump_support⟩

theorem compact (hb : Bump p b) : IsCompact (tsupport b) :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _)
    (hb.support.trans Metric.ball_subset_closedBall)

theorem integrable (hb : Bump p b) : Integrable b :=
  hb.smooth.continuous.integrable_of_hasCompactSupport hb.compact

private theorem kt (hb : Bump p b) (ha : 0 < a) :
    tsupport (kernel b a x) ⊆ (fun y => x + a • y) '' tsupport b := by
  refine closure_minimal (fun z hz => ?_)
    (hb.compact.image (by fun_prop)).isClosed
  refine ⟨a⁻¹ • (z-x), subset_tsupport _ ?_, by simp [smul_inv_smul₀ ha.ne']⟩
  intro h
  exact hz (by rw [kernel, h, smul_zero])

private theorem kc (hb : Bump p b) (ha : 0 < a) : HasCompactSupport (kernel b a x) :=
  (hb.compact.image (by fun_prop)).of_isClosed_subset (isClosed_tsupport _) (hb.kt ha)

private theorem kd (hb : Bump p b) : ContDiff ℝ ∞ (kernel b a x) :=
  contDiff_const.smul (hb.smooth.comp (by fun_prop))

private theorem test_per : TPer (test b a x) :=
  fun z k => congrArg conj (tper_periodSum _ z k)

private theorem test_smooth (hb : Bump p b) (ha : 0 < a) : ContDiff ℝ ∞ (test b a x) :=
  Complex.conjCLE.contDiff.comp (contDiff_periodSum (hb.kc ha) hb.kd)

theorem sample_analyze (hb : Bump p b) (ha : 0 < a) (hf : BMF f) (x) :
    sample b a (analyze f) x = ∫ y, b y * f (x + a • y) := by
  have hi : Integrable (kernel b a x) :=
    hb.kd.continuous.integrable_of_hasCompactSupport (hb.kc ha)
  have hm : Integrable (fun z => kernel b a x z * f z) :=
    hf.integrable_mul hi continuous_id
  rw [sample, pair_analyze (memLp_tvol (hb.test_smooth ha).continuous _) hf.lp,
      ← kernel_integral ha, ← integral_periodSum hm]
  apply integral_congr_ae
  exact .of_forall fun z => by simp [test, periodSum, hf.per z, tsum_mul_right]

private theorem test_coeff (hb : Bump p b) (ha : 0 < a) (l : Λ n) :
    conj (analyze (test b a x) l) = osc l x * ft b ((-a) • freq l) := by
  rw [← pair_unit_right, ← analyze_osc, ← sample,
    hb.sample_analyze ha (BMF.of_cont (tper_osc l) (continuous_osc l)),
    ft, ← integral_const_mul]
  simp only [osc, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    neg_mul, neg_neg, cis_add]
  exact integral_congr_ae (.of_forall fun _ => by dsimp; ac_rfl)

theorem hasSum (hb : Bump p b) (ha : 0 < a) (hu : Distr u) (x) :
    HasSum (fun l => osc l x * ft b ((-a) • freq l) * u l) (sample b a u x) := by
  obtain ⟨s, hu⟩ := hu
  have ht : Rapid (analyze (test b a x)) :=
    fits_analyze_smooth test_per (hb.test_smooth ha)
  simpa only [sample, hb.test_coeff ha] using (ht.inv s).hasSum_pair hu

theorem vanish (hb : Bump p b) (ha : a ∈ Ioc (0 : ℝ) t)
    (hO : TorOpen O) (hu : Gone O u) (hx : p.cone x t ⊆ O) :
    sample b a u =ᶠ[𝓝 x] 0 := by
  have h : IsOpen ((fun w : V n × V n => w.1 + a • w.2) ⁻¹' O) :=
    hO.isOpen.preimage (by fun_prop)
  obtain ⟨v, w, hv, _, hxv, hw, hvw⟩ := generalized_tube_lemma (s := {x})
    isCompact_singleton hb.compact h (by
      rintro ⟨z, y⟩ ⟨rfl, hy⟩
      exact hx ⟨y, hb.support hy, a, ha, rfl⟩)
  filter_upwards [hv.mem_nhds (hxv rfl)] with z hz
  refine hu.test_analyze test_per (hb.test_smooth ha.1) ?_
  intro y hy
  obtain ⟨k, hk⟩ := tsupport_periodSum (hb.kc ha.1)
    (tsupport_comp_subset (map_zero conj) _ hy)
  obtain ⟨j, hj, e⟩ := hb.kt ha.1 hk
  exact (hO.shift y k).mp (e ▸ hvw (a := (z, j)) ⟨hz, hw hj⟩)

theorem deriv (hb : Bump p b) (i : Fin n) : Bump p (pd i b) :=
  ⟨hb.smooth.pd i (by simp), (tsupport_pds [i]).trans hb.support⟩

theorem sample_diff (hb : Bump p b) (ha : 0 < a) (hu : Distr u) (i : Fin n) (x) :
    sample b a (diffOp i u) x = (-a⁻¹) • sample (pd i b) a u x := by
  refine (hb.hasSum ha (hu.diff i) x).unique
    ((((hb.deriv i).hasSum ha hu x).const_smul _).congr_fun fun l => ?_)
  rw [diffOp_apply, ft_pd (hb.smooth.differentiable (by simp)) hb.integrable
    (hb.deriv i).integrable, Complex.real_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  push_cast
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

end Bump

def price (b : V n → ℂ) : ℝ := 1 + ∫ y, ‖b y‖

theorem price_pos (b : V n → ℂ) : 0 < price b :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => norm_nonneg _)

theorem Bump.bound {p : Patch n} (hb : Bump p b)
    {A : ℝ} (hA : 0 ≤ A) (hg : ∀ y ∈ p.dirs, ‖g y‖ ≤ A) :
    ‖∫ y, b y * g y‖ ≤ price b * A := by
  calc
    _ ≤ ∫ y, ‖b y‖ * A := by
      refine norm_integral_le_of_norm_le (hb.integrable.norm.mul_const A) ?_
      refine .of_forall fun y => ?_
      by_cases h : b y = 0
      · simp [h]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hg y (hb.support (subset_tsupport _ h))) (norm_nonneg _)
    _ ≤ price b * A := by rw [integral_mul_const, price, add_mul]; simpa using hA

end ParaLocal

/-! ## Sampling for patch smoothers -/

open ParaLocal

namespace Patch

open Booster

variable (p : Patch n) {k m : ℕ}

theorem synth_low (hu : Distr u) (k) (x) :
    synth (p.low k u) x = ∑ j : Node k, w j • sample p.bfun (step j) u x := by
  refine (hasSum_synth (p.rapid_low k hu).summable x).unique
    ((hasSum_sum fun j _ =>
      ((Bump.main p).hasSum (step_pos j) hu x).const_smul (w j)).congr_fun ?_)
  intro l
  rw [low, diagOp_apply, μ_eq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_smul_comm, mul_assoc]

theorem low_vanish (hO : TorOpen O) (hu : Gone O u)
    (hx : p.cone x (1/8) ⊆ O) (k) :
    synth (p.low k u) =ᶠ[𝓝 x] 0 := by
  have h : ∀ᶠ y in 𝓝 x, ∀ j : Node k, sample p.bfun (step j) u y = 0 :=
    eventually_all.mpr fun j => (Bump.main p).vanish ⟨step_pos j, step_le j⟩ hO hu hx
  exact h.mono fun y hy => by simp [p.synth_low hu.distr, hy]

theorem band_zero : p.band 0 = p.low 0 := by simp [band, δ, low, prev_zero]

theorem band_succ (k) : p.band (k+1) = p.low (k+1) - p.low k := by
  ext
  simp [band, low, δ, prev_succ, diagOp_apply, sub_mul]

theorem band_vanish (hO : TorOpen O) (hu : Gone O u)
    (hx : p.cone x (1/8) ⊆ O) (k) :
    synth (p.band k u) =ᶠ[𝓝 x] 0 := by
  cases k with
  | zero => rw [band_zero]; exact p.low_vanish hO hu hx _
  | succ k =>
    rw [band_succ, LinearMap.sub_apply, map_sub]
    simpa using (p.low_vanish hO hu hx (k+1)).sub (p.low_vanish hO hu hx k)

end Patch

namespace ParaLocal

structure Here (k : ℕ) (x : V n) (u : Arr (Λ n)) (A : ℝ) : Prop where
  val : ‖synth u x‖ ≤ A
  grad (i : Fin n) : ‖synth (diffOp i u) x‖ ≤ dyad k * A

namespace Here

variable {k : ℕ} {A B : ℝ} {v : Arr (Λ n)}

theorem nonneg (h : Here k x u A) : 0 ≤ A := (norm_nonneg _).trans h.val

theorem succ (h : Here k x u A) : Here (k+1) x u A :=
  ⟨h.val, fun i => (h.grad i).trans (mul_le_mul_of_nonneg_right
    (by rw [dyad_succ]; linarith [dyad_pos k]) h.nonneg)⟩

theorem mono (h : Here k x u A) (hab : A ≤ B) : Here k x u B :=
  ⟨h.val.trans hab, fun i => (h.grad i).trans (mul_le_mul_of_nonneg_left hab (dyad_pos k).le)⟩

theorem zero (h : 0 ≤ A) : Here k x 0 A :=
  ⟨by simpa, fun _ => by simpa using mul_nonneg (dyad_pos k).le h⟩

theorem add (h : Here k x u A) (g : Here k x v B) :
    Here k x (u+v) (A+B) := by
  constructor
  · rw [map_add, Pi.add_apply]
    exact (norm_add_le ..).trans (add_le_add h.val g.val)
  · intro i
    rw [map_add, map_add, Pi.add_apply, mul_add]
    exact (norm_add_le ..).trans (add_le_add (h.grad i) (g.grad i))

theorem neg (h : Here k x u A) : Here k x (-u) A :=
  ⟨by simpa using h.val, fun i => by simpa using h.grad i⟩

theorem sub (h : Here k x u A) (g : Here k x v B) :
    Here k x (u-v) (A+B) :=
  sub_eq_add_neg u v ▸ h.add g.neg

end Here
end ParaLocal

namespace Patch

open Booster

variable (p : Patch n) {f : V n → ℂ} {A : ℝ}

def fee : ℝ :=
  price p.bfun + 8 * ∑ i, price (pd i p.bfun)

private theorem price_le : price p.bfun ≤ p.fee :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => (price_pos _).le))

private theorem price_pd_le (i) : 8 * price (pd i p.bfun) ≤ p.fee :=
  le_add_of_nonneg_of_le (price_pos _).le (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => (price_pos (pd j p.bfun)).le) (Finset.mem_univ i)) (by norm_num))

private theorem fee_pos : 0 < p.fee := (price_pos _).trans_le p.price_le

def hereCost : ℝ := cost 0 * p.fee

theorem hereCost_pos : 0 < p.hereCost := mul_pos (cost_pos _) p.fee_pos

theorem here_low (k) (hf : BMF f) (hA : 0 ≤ A)
    (hx : ∀ y ∈ p.cone x (1/8), ‖f y‖ ≤ A) :
    Here k x (p.low k (analyze f)) (p.hereCost * A) := by
  have hb {b} (h : Bump p b) (j : Node k) :
      ‖sample b (step j) (analyze f) x‖ ≤ price b * A := by
    rw [h.sample_analyze (step_pos j) hf]
    exact h.bound hA fun y hy =>
      hx _ ⟨y, hy, _, ⟨step_pos j, step_le j⟩, rfl⟩
  have h1 := mul_nonneg p.fee_pos.le hA
  have hk := dyad_pos k
  rw [hereCost, mul_assoc]
  constructor
  · rw [p.synth_low hf.distr]
    exact Booster.sum_le _ h1 fun j =>
      (hb (Bump.main p) j).trans (mul_le_mul_of_nonneg_right p.price_le hA)
  · intro i
    have e (u) : diffOp i (p.low k u) = p.low k (diffOp i u) :=
      funext fun l => by simp only [diffOp_apply, low, diagOp_apply]; exact mul_left_comm ..
    rw [e, p.synth_low (hf.distr.diff i), mul_left_comm]
    refine Booster.sum_le _ (mul_nonneg hk.le h1) fun j => ?_
    rw [(Bump.main p).sample_diff (step_pos j) hf.distr, norm_smul, norm_neg,
      Real.norm_of_nonneg (inv_pos.mpr (step_pos j)).le]
    have he : (step j)⁻¹ ≤ 8 * dyad k := by
      rw [step, inv_div]
      exact div_le_self (by positivity) (d_range j).1
    refine (mul_le_mul he (hb ((Bump.main p).deriv i) j) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_comm 8 (dyad k), mul_assoc, ← mul_assoc 8]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (p.price_pd_le i) hA) hk.le

def prevLow (k : ℕ) : Op (Λ n) (Λ n) :=
  diagOp fun l => p.prev k (freq l)

theorem prevLow_zero : p.prevLow 0 = 0 := by
  ext
  simp [prevLow, diagOp_apply, prev_zero]

theorem prevLow_succ (k) : p.prevLow (k+1) = p.low k := by
  simp [prevLow, low, prev_succ]

theorem rapid_prevLow (k) (hu : Distr u) : Rapid (p.prevLow k u) := by
  cases k with
  | zero => rw [prevLow_zero]; exact Rapid.zero
  | succ k => rw [prevLow_succ]; exact p.rapid_low k hu

theorem here_prevLow (k) (hf : BMF f) (hA : 0 ≤ A)
    (hx : ∀ y ∈ p.cone x (1/8), ‖f y‖ ≤ A) :
    Here k x (p.prevLow k (analyze f)) (p.hereCost * A) := by
  cases k with
  | zero => rw [prevLow_zero]; exact Here.zero (mul_nonneg p.hereCost_pos.le hA)
  | succ k => rw [prevLow_succ]; exact (p.here_low k hf hA hx).succ

theorem here_band (k) (hf : BMF f) (hA : 0 ≤ A)
    (hx : ∀ y ∈ p.cone x (1/8), ‖f y‖ ≤ A) :
    Here k x (p.band k (analyze f)) (2 * p.hereCost * A) := by
  have e : p.band k = p.low k - p.prevLow k := by
    cases k <;> simp [band_zero, band_succ, prevLow_zero, prevLow_succ]
  rw [e, LinearMap.sub_apply, mul_assoc, two_mul]
  exact (p.here_low k hf hA hx).sub (p.here_prevLow k hf hA hx)

theorem partner_eq (k) (u : Arr (Λ n)) :
    p.partner k u =
      let L := p.low k
      let P := p.prevLow k
      let v := L u + P u
      let w := L (L u) + L (P u) + P (P u)
      v + v + v - (w + w) := by
  ext
  simp only [partner, low, prevLow, diagOp_apply, part, Pi.sub_apply, Pi.add_apply]
  ring

def partnerCost : ℝ := 6 * p.hereCost * (1 + p.hereCost)

theorem partnerCost_pos : 0 < p.partnerCost := by
  unfold partnerCost
  have := p.hereCost_pos
  positivity

theorem here_partner (k) (hf : BMF f) (hA : 0 ≤ A)
    (hx : ∀ y ∈ p.cone x (1/4), ‖f y‖ ≤ A) :
    Here k x (p.partner k (analyze f)) (p.partnerCost * A) := by
  have hx1 : ∀ y ∈ p.cone x (1/8), ‖f y‖ ≤ A :=
    fun y hy => hx y (p.cone_mono (by norm_num) hy)
  have hx2 {y} (hy : y ∈ p.cone x (1/8)) : ∀ z ∈ p.cone y (1/8), ‖f z‖ ≤ A :=
    fun z hz => hx z (p.cone_mono (by norm_num) (p.cone_add hy hz))
  let D := p.hereCost * (p.hereCost * A)
  have second {v} (hv : Rapid v)
      (hb : ∀ y ∈ p.cone x (1/8), Here k y v (p.hereCost * A)) :
      Here k x (p.low k v) D ∧ Here k x (p.prevLow k v) D := by
    have hn := mul_nonneg p.hereCost_pos.le hA
    rw [← analyze_synth hv.summable]
    exact ⟨p.here_low k (.of_rapid hv) hn (fun y hy => (hb y hy).val),
      p.here_prevLow k (.of_rapid hv) hn (fun y hy => (hb y hy).val)⟩
  have hll := (second (p.rapid_low k hf.distr)
    (fun _ hy => p.here_low k hf hA (hx2 hy))).1
  obtain ⟨hlp, hpp⟩ := second (p.rapid_prevLow k hf.distr)
    (fun _ hy => p.here_prevLow k hf hA (hx2 hy))
  have hw := (hll.add hlp).add hpp
  have hv := (p.here_low k hf hA hx1).add (p.here_prevLow k hf hA hx1)
  rw [partner_eq]
  refine (((hv.add hv).add hv).sub (hw.add hw)).mono ?_
  exact le_of_eq (by unfold partnerCost D; ring)

/-! ## Taylor cancellation on cones -/

def ConeJet (m : ℕ) (x : V n) (f : V n → ℂ) (A : ℝ) : Prop :=
  ∀ y ∈ insert x (p.cone x (1/8)),
    ContDiffAt ℝ m f y ∧ ‖iteratedFDeriv ℝ m f y‖ ≤ A

private theorem err_eq (hf : BMF f) (k : ℕ) (x) :
    synth (p.low k (analyze f)) x - f x =
      ∫ y, p.bfun y * ((∑ j : Node k, w j • f (x + step j • y)) - f x) := by
  have hb := Bump.main p
  have hi (j : Node k) :
      Integrable (fun y => w j • (p.bfun y * f (x + step j • y))) :=
    (hf.integrable_mul hb.integrable (by fun_prop)).smul _
  have hm : ∫ y, p.bfun y = 1 := by simp [bfun, integral_complex_ofReal, p.mass]
  simp only [mul_sub, Finset.mul_sum, mul_smul_comm]
  rw [integral_sub (integrable_finsetSum _ fun j _ => hi j) (hb.integrable.mul_const _),
    integral_finsetSum _ (fun j _ => hi j), integral_mul_const, hm, one_mul, p.synth_low hf.distr]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [integral_smul, hb.sample_analyze (step_pos j) hf]

def errCost (m : ℕ) : ℝ := price p.bfun * cost m * p.reach ^ m

theorem errCost_pos (m : ℕ) : 0 < p.errCost m :=
  mul_pos (mul_pos (price_pos _) (cost_pos _)) (pow_pos p.reach_pos _)

theorem err_bound {m k : ℕ} (hf : BMF f) (hm : 0 < m) (hk : m ≤ k+1)
    (h : p.ConeJet m x f A) :
    ‖synth (p.low k (analyze f)) x - f x‖ ≤ p.errCost m * (A / dyad k ^ m) := by
  have hA := (norm_nonneg _).trans (h x (mem_insert _ _)).2
  have hn := pow_nonneg (div_nonneg p.reach_pos.le (dyad_pos k).le) m
  rw [p.err_eq hf]
  calc
    _ ≤ price p.bfun * (cost m * (A * (p.reach / dyad k)^m)) := by
      refine (Bump.main p).bound (mul_nonneg (cost_pos _).le (mul_nonneg hA hn)) fun y hy => ?_
      simpa only [add_zero] using Booster.approx (f := fun z => f (x+z)) (C := A)
        (p.norm_lt_reach hy).le hm hk (fun t ht => by
          rw [iteratedFDeriv_comp_add_left]
          have hz := h (x+t•y) (by
            rcases ht.1.eq_or_lt with h|h
            · simp [← h]
            · exact Or.inr ⟨y, hy, t, ⟨h, ht.2⟩, rfl⟩)
          exact ⟨hz.1.comp _ (contDiffAt_const.add contDiffAt_id), hz.2⟩)
    _ = _ := by rw [errCost, div_pow]; ring

theorem band_taylor {m k : ℕ} (hf : BMF f) (hm : 0 < m) (hk : m ≤ k)
    (h : p.ConeJet m x f A) :
    ‖synth (p.band k (analyze f)) x‖ ≤
      p.errCost m * (1+2^m) * (A / dyad k ^ m) := by
  obtain _|k := k
  · omega
  rw [band_succ, LinearMap.sub_apply, map_sub, Pi.sub_apply,
    ← sub_sub_sub_cancel_right _ _ (f x)]
  refine (norm_sub_le ..).trans ((add_le_add (p.err_bound hf hm (by omega) h)
    (p.err_bound hf hm hk h)).trans (le_of_eq ?_))
  rw [dyad_succ, mul_pow]
  have := dyad_pos k
  field_simp

def bandCost (m : ℕ) :=
  max (p.errCost m * (1+2^m)) (2 * p.hereCost * dyad m ^ m)

theorem bandCost_pos (m) : 0 < p.bandCost m :=
  lt_of_lt_of_le (mul_pos (p.errCost_pos _) (by positivity)) (le_max_left ..)

theorem band_bound {m : ℕ} (k) (hf : BMF f) (h : p.ConeJet m x f A)
    (hx : ∀ y ∈ p.cone x (1/8), ‖f y‖ ≤ A) :
    ‖synth (p.band k (analyze f)) x‖ ≤ p.bandCost m * (A / dyad k ^ m) := by
  have hA := (norm_nonneg _).trans (h x (mem_insert _ _)).2
  have hk := pow_pos (dyad_pos k) m
  by_cases hm : 0 < m ∧ m ≤ k
  · exact (p.band_taylor hf hm.1 hm.2 h).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hd : dyad k ^ m ≤ dyad m ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl|hp
    · simp
    · exact pow_le_pow_left₀ (dyad_pos _).le
        (pow_le_pow_right₀ (by norm_num) (by omega)) _
  refine (p.here_band k hf hA hx).val.trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hk, mul_right_comm _ A]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right ..)) hA
  exact mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) p.hereCost_pos.le)

end Patch

/-! ## Smoothing -/

namespace Stencil

theorem bd_ssmooth' {n : ℕ} (st : Stencil n) {s t : ℝ} (h : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Bd (sob s) (sob t) (st.ssmooth k) (C * dyad k ^ (t - s)) := by
  choose c hc hb using fun p : Patch n => p.bd_low h
  obtain ⟨C, hC, hg⟩ := st.bd_glue t hc
  exact ⟨C, hC, fun k => hg (fun i => hb _ k)⟩

theorem bd_sub_ssmooth' {n : ℕ} (st : Stencil n) {s t : ℝ} (h : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Bd (sob s) (sob t)
      (LinearMap.id - st.ssmooth k) (C * dyad k ^ (t - s)) := by
  choose c hc hb using fun p : Patch n => p.bd_sub_low h
  obtain ⟨C, hC, hg⟩ := st.bd_glue t hc
  refine ⟨C, hC, fun k => ?_⟩
  rw [← st.glue_const LinearMap.id, ssmooth, ← map_sub]
  exact hg (fun i => hb _ k)

theorem rapid_ssmooth' {n : ℕ} (st : Stencil n) (k : ℕ) {u : Arr (Λ n)}
    (hu : Distr u) : Rapid (st.ssmooth k u) := by
  rw [ssmooth, glue_apply]
  exact st.rapid_blend fun i => (st.patch i).rapid_low _ hu

theorem flip_ssmooth' {n : ℕ} (st : Stencil n) (k : ℕ) (u : Arr (Λ n)) :
    flipConj (st.ssmooth k u) = st.ssmooth k (flipConj u) := by
  rw [ssmooth, glue_apply, glue_apply, flip_blend]
  simp only [Patch.flip_low]

theorem rapid_smooth' {n : ℕ} (st : Stencil n) (k : ℕ) {I : Type} {u : FSeq n I}
    (hu : VDistr u) : VRapid (st.smooth k u) := by
  obtain ⟨s, hs⟩ := hu
  intro t
  obtain ⟨_, _, hb⟩ := st.bd_ssmooth' (min_le_right s t)
  exact (component_bd' I (hb k)).maps.ap (hs.vmono (min_le_left ..))

theorem support_ssmooth' {n : ℕ} {st : Stencil n} {O U : Set (V n)}
    (h : st.Samples O U) (k : ℕ) {u : Arr (Λ n)} (hu : Gone O u) :
    tsupport (synth (st.ssmooth k u)) ⊆ Uᶜ := by
  rw [ssmooth, glue_apply]
  refine st.support_blend (fun i => (st.patch i).rapid_low _ hu.distr)
    (fun i x hx hs => (st.patch i).low_vanish h.torOpen hu ?_ _)
  exact ((st.patch i).cone_mono (show 1/8 ≤ (1:ℝ) by norm_num)).trans
    (h.sub i hx ((st.patch i).tsupport_subset_buffer hs))

theorem gone_ssmooth' {n : ℕ} {st : Stencil n} {O U : Set (V n)}
    (h : st.Samples O U) (k : ℕ) {u : Arr (Λ n)} (hu : Gone O u) :
    Gone U (st.ssmooth k u) :=
  (st.rapid_ssmooth' k hu.distr).gone fun _ hx =>
    image_eq_zero_of_notMem_tsupport fun hs => support_ssmooth' h k hu hs hx

private theorem wt_approx {I : Type} (w : ℝ → Wt I) (A : ℕ → Op I I)
    (lo : ∀ {s t}, s ≤ t → ∃ C : ℝ, 0 < C ∧
      ∀ k, Bd (w s) (w t) (A k) (C * dyad k ^ (t-s)))
    (hi : ∀ {s t}, t ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ k, Bd (w s) (w t) (LinearMap.id - A k) (C * dyad k ^ (t-s)))
    {x : Arr I} (hx : Fits (w s) x) :
    WTendsto (w s) (fun k => A k x) atTop x := by
  obtain ⟨B, _, hb⟩ := lo (le_refl s)
  simp only [sub_self, Real.rpow_zero, mul_one] at hb
  refine wtendsto_apply_columns (T := LinearMap.id)
    (.of_forall hb) Bd.id.maps.byRows (fun i ε hε => ?_) .const hx
  obtain ⟨C, _, hc⟩ := hi (le_add_of_nonneg_right (a := s) zero_le_one)
  simp only [show s - (s+1) = -1 by ring, Real.rpow_neg_one] at hc
  obtain ⟨r, hr⟩ := (FinSupp.unit i).fits (w (s+1))
  have ht : Tendsto (fun k => C * (dyad k)⁻¹ * r) atTop (𝓝 0) := by
    simpa using (tendsto_dyad.inv_tendsto_atTop.const_mul C).mul_const r
  filter_upwards [ht.eventually_le_const hε] with k hk
  simpa using (((hc k).ap hr).mono hk).neg

theorem wt_ssmooth (st : Stencil n) (hu : Fits (sob s) u) :
    WTendsto (sob s) (fun k => st.ssmooth k u) atTop u :=
  wt_approx sob st.ssmooth st.bd_ssmooth' st.bd_sub_ssmooth' hu

theorem tendsto_ssmooth' {n : ℕ} (st : Stencil n) {s : ℝ} {u : Arr (Λ n)}
    (h : Fits (sob s) u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Ball (sob s) (st.ssmooth k u - u) ε :=
  st.wt_ssmooth h ε hε

theorem wt_smooth {I : Type} (st : Stencil n) {v : FSeq n I} (hv : Fits (vsob s) v) :
    WTendsto (vsob s) (fun k => st.smooth k v) atTop v :=
  wt_approx vsob st.smooth
    (fun h =>
      let ⟨C, hC, hb⟩ := st.bd_ssmooth' h
      ⟨C, hC, fun k => component_bd' I (hb k)⟩)
    (fun h =>
      let ⟨C, hC, hb⟩ := st.bd_sub_ssmooth' h
      ⟨C, hC, fun k => component_bd' I (hb k)⟩)
    hv

theorem tendsto_smooth' {n : ℕ} (st : Stencil n) {s : ℝ} {I : Type} [Fintype I]
    {u : FSeq n I} (h : Fits (vsob s) u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Ball (vsob s) (st.smooth k u - u) ε :=
  st.wt_smooth h ε hε

theorem pair_gone' {n : ℕ} {st : Stencil n} {O : Set (V n)} (h : st.Inward O) {s : ℝ}
    {u v : Arr (Λ n)} (hu : Gone O u) (hv : Gone (closure O)ᶜ v)
    (fu : Fits (sob s) u) (fv : Fits (sob (-s)) v) :
    pair u v = 0 := by
  have hu' : Fits (sob (-s))⁻¹ u := by simpa [sob_neg]
  have ht : WTendsto (sob (-s))⁻¹ (fun k => st.ssmooth k u) atTop u := by
    simpa [sob_neg] using st.wt_ssmooth fu
  refine tendsto_nhds_unique_of_eventuallyEq
    (ht.pair_weak hu' tendsto_const_nhds (.of_forall fun _ => fv.self))
    tendsto_const_nhds (.of_forall fun k => ?_)
  exact hv.test (st.rapid_ssmooth' k hu.distr) (support_ssmooth' h k hu)

theorem pair_vanish' {n : ℕ} {st : Stencil n} {O : Set (V n)} (h : st.Inward O) {s : ℝ}
    {I : Type} [Fintype I] {u v : FSeq n I} (hu : Vanish O u) (hv : Vanish (closure O)ᶜ v)
    (fu : Fits (vsob s) u) (fv : Fits (vsob (-s)) v) :
    pair u v = 0 := by
  have hu' : Fits (vsob (-s))⁻¹ u := by simpa [vsob_neg]
  rw [hu'.pair_sum_pr fv]
  exact Finset.sum_eq_zero fun i _ => pair_gone' h (hu i) (hv i) (fu.pr i) (fv.pr i)

end Stencil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
