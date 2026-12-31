module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SmoothPropagation.PropagateSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Resid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Smooth persistence

This proves the PDE smooth persistence step of Aj2.3, abstracted from the generator
geometry: if a finite-regularity solution is smooth near the inflow of a compact dependence
region, it is smooth near the whole region (precise statement: `SmoothPropagation`).

As there, we compare over short steps to a smooth solution constructed by extending data
that are smooth near the compact feet; smooth approximations outside; a cutoff so as
to retain exact agreement on slightly smaller neighborhoods. We use dependence-domain
uniqueness with the metric of the *given* solution.

Here we organize the short steps as one step at a putative earliest non-smooth point.
The comparison construction is then local. Globalize the original solution (and the
parameters in the equation) around the point to be spatially periodic. The residual of the
globalized solution need not be zero or even smooth globally; that's fine, we do the
approximation/cutoff construction also for the **source**, retaining agreement on the
whole needed domain (again, on neighborhoods). With approximations sufficiently accurate we
can solve on a slab of the desired length, by the periodic Cauchy theory around the globalized
solution. This avoids tracking uniform step lengths here.

The main construction and finite propagation are used via:
* `WaveSmoothAPI.solve` (periodic tracking; here we don't need scaling);
* `FinitePropagation`, including its past localization lemma and uniqueness on neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SmoothPropagation

set_option autoImplicit false

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def SmoothNear (f : V 4 → E) (x : V 4) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

private lemma SmoothNear.congr {f g : V 4 → E} {x : V 4}
    (h : SmoothNear f x) (h' : g =ᶠ[𝓝 x] f) : SmoothNear g x :=
  (h.and h'.eventuallyEq_nhds).mono fun _ hy => hy.1.congr_of_eventuallyEq hy.2

private lemma isOpen_smoothNear (f : V 4 → E) : IsOpen {x | SmoothNear f x} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx

/-! ## Smooth approximation -/

private lemma periodic_locus {f : V 4 → E} (hf : PerOn univ f) :
    IsPeriodicSet4 {x | ContDiffAt ℝ ∞ f x} := by
  have step (x v : V 4) (hv : Function.Periodic f v) (h : ContDiffAt ℝ ∞ f (x + v)) :
      ContDiffAt ℝ ∞ f x :=
    (h.comp x (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (hv y).symm)
  intro x n
  have hn : Function.Periodic f (latt4 n) := fun _ => hf.add_latt4 trivial n
  refine ⟨step x _ hn, fun h => step _ _ hn.neg ?_⟩
  rw [add_neg_cancel_right]
  exact h

variable [FiniteDimensional ℝ E]

/-- Smooth periodic approximation that leaves a compact smooth part untouched. -/
private lemma approximate {f : V 4 → E} {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hp : PerOn univ f)
    {K : Set (V 4)} (hK : IsCompact K) (hS : ∀ x ∈ K, SmoothNear f x) :
    ∃ g : ℕ → V 4 → E,
      TendsCOn n atTop (fun i => g i - f) 0 univ ∧
      (∀ i, ContDiff ℝ ∞ (g i)) ∧ (∀ i, PerOn univ (g i)) ∧
      ∀ i x, x ∈ K → f =ᶠ[𝓝 x] g i := by
  -- Put the cutoff inside the smooth region; only there will we use the original function.
  let U := interior {x | ContDiffAt ℝ ∞ f x}
  have hKU : K ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (hS x hx)
  obtain ⟨χ, hχp, hχ, -, hχK, hχU⟩ := exists_contDiff_cutoff4_of_isCompact hK
    (periodic_locus hp).interior.compl isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKU)
  obtain ⟨g, hg, ht, hgp⟩ := smoothApprox hf
  -- Blend it with global smooth approximants.
  refine ⟨fun i x => g i x + χ x • (f x - g i x), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hm := ht x hx
    have hc : TendsCAt n (atTop : Filter ℕ) (fun _ => f) f x := hf.contDiffAt.tendsCAt
    have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have h := (hm.add ((hχ.of_le hn).contDiffAt.tendsCAt.smul (hc.sub hm))).sub hc
    simpa only [sub_self, smul_zero, add_zero] using! h
  · intro i
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have hi := (hg i).contDiffAt (x := x)
    by_cases hx : x ∈ U
    · have hx' : ContDiffAt ℝ ∞ f x := interior_subset hx
      exact hi.add (hχ.contDiffAt.smul (hx'.sub hi))
    · refine hi.congr_of_eventuallyEq ?_
      filter_upwards [hχU.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
      rw [hy, zero_smul, add_zero]
  · intro i
    have hi : PerOn univ (g i) :=
      PerOn.mk fun x _ k => hgp i _ (fun _ => hp.add_latt4 trivial k) x
    exact hi.add (hχp.smul (hp.sub hi))
  · intro i x hx
    filter_upwards [hχK.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, one_smul, add_sub_cancel]

/-- The resulting approximations on the initial data slice. -/
private lemma approximate_slice {f : V 4 → E} {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hp : PerOn univ f) {τ : ℝ}
    {K : Set (V 4)} (hK : IsCompact K) (hS : ∀ x ∈ K, x 0 = τ → SmoothNear f x) :
    ∃ d : ℕ → V 3 → E,
      TendsCOn n atTop (fun i => d i - slice f τ) 0 univ ∧
      (∀ i, ContDiff ℝ ∞ (d i)) ∧ (∀ i, IsPeriodic (d i)) ∧
      ∀ i x, x ∈ K → x 0 = τ → slice f τ =ᶠ[𝓝 (sp x)] d i := by
  have hc : IsClosed {x : V 4 | x 0 = τ} := isClosed_eq (continuous_apply _) continuous_const
  obtain ⟨g, ht, hg, hgp, he⟩ := approximate hf hp (hK.inter_right hc) (fun x h => hS x h.1 h.2)
  have htx {k : ℕ∞ω} : ContDiff ℝ k (tx τ : V 3 → V 4) :=
    (txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun i => slice (g i) τ, ?_, fun i => (hg i).comp htx, fun i => hgp i τ trivial, ?_⟩
  · intro x _
    exact htx.contDiffAt.tendsCAt.andThen (ht (tx τ x) trivial)
  · rintro i x hx rfl
    have h : Tendsto (tx (x 0)) (𝓝 (sp x)) (𝓝 x) := by
      simpa only [tx_sp] using (htx (k := 0)).continuous.tendsto (sp x)
    exact (he i x ⟨hx, rfl⟩).comp_tendsto h

/-! ## Global periodic comparison -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (W : Wave P E) {p : V 4 → P} {u : V 4 → E}

/-- For a global periodic solution, produce a smooth comparison solution near `K`
whose source and slice data agree there exactly (as germs). The original solution
itself serves as candidate in `WaveSmoothAPI.solve`. -/
private lemma comparison [WaveSmoothAPI] {K : Set (V 4)} (hK : IsCompact K) (τ : ℝ)
    (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ 22 u)
    (hpp : PerOn univ p) (hup : PerOn univ u)
    (hdom : ∀ x, (p x, u x) ∈ W.dom)
    (hres : ∀ x ∈ K, SmoothNear (W.resid p u) x)
    (hfeet : ∀ x ∈ K, x 0 = τ → SmoothNear u x) :
    ∃ v, (∀ x ∈ K, SmoothNear v x) ∧ (∀ x ∈ K, (p x, v x) ∈ W.dom) ∧
      (∀ x ∈ K, W.resid p u =ᶠ[𝓝 x] W.resid p v) ∧
      (∀ x ∈ K, x 0 = τ → slice u τ =ᶠ[𝓝 (sp x)] slice v τ) ∧
      (∀ x ∈ K, x 0 = τ → slice (pd 0 u) τ =ᶠ[𝓝 (sp x)] slice (pd 0 v) τ) := by
  have hp20 : ContDiff ℝ 20 p := hp.of_le (by decide)
  have hu20 : ContDiff ℝ 20 u := hu.of_le (by decide)
  have hr20 : ContDiff ℝ 20 (W.resid p u) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      W.contDiffAt_resid (by decide) hp20.contDiffAt
        (hu.contDiffAt.of_le (by decide)) (hdom x)
  -- Approximate source and data to order 20.
  obtain ⟨r, tr, cr, pr, er⟩ :=
    approximate (n := 20) hr20 (W.perOn_resid isOpen_univ hpp hup) hK hres
  obtain ⟨d, td, cd, pd', ed⟩ := approximate_slice (n := 20) hu20 hup hK hfeet
  obtain ⟨e, te, ce, pe, ee⟩ := approximate_slice (n := 20) (τ := τ)
    (hu.pd 0 (by decide)) (hup.pd isOpen_univ 0) hK
    (fun x hx hxτ => (hfeet x hx hxτ).mono fun _ hy => hy.pd 0 (by decide))
  -- Choose a slab containing K and the data slice.
  obtain ⟨b, hb⟩ :=
    ((hK.image (continuous_apply 0)).insert τ).isBounded.subset_ball (0 : ℝ)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hb
  have hτ : τ ∈ Ioo (-b) b := hb (mem_insert _ _)
  have hk : K ⊆ slab (Ioo (-b) b) :=
    fun x hx => hb (.inr ⟨x, hx, rfl⟩)
  -- Solve with these sources and data, with no scaling clause needed (t = 1).
  obtain ⟨v, -, hv⟩ := WaveSmoothAPI.solve W le_rfl (by decide) (.inl rfl) isOpen_univ
    (subset_univ _) hτ (l := atTop) (d := d) (e := e) (r := r)
    (fun _ _ => hp20.contDiffAt.tendsCAt) (fun _ _ => hu20.contDiffAt.tendsCAt)
    (fun x _ => hdom x) (t := fun _ => 1) (C := 1)
    (Eventually.of_forall fun _ => ⟨one_ne_zero, (abs_one (α := ℝ)).le⟩)
    (by simpa only [inv_one, one_smul] using! td)
    (by simpa only [inv_one, one_smul] using! te)
    (by intro x _; simpa only [inv_one, one_smul] using! tr x trivial)
    (Eventually.of_forall fun i => ⟨hpp, hup, pr i, pd' i, pe i,
      hp.contDiffOn, (cr i).contDiffOn, cd i, ce i⟩)
  obtain ⟨i, -, cv, domv, hvd, hve, hvr⟩ := hv.exists
  refine ⟨v i, ?_, fun x hx => domv x (hk hx), ?_, ?_, ?_⟩
  · intro x hx
    have hopen := isOpen_slab (isOpen_Ioo (a := -b) (b := b))
    exact (hopen.eventually_mem (hk hx)).mono fun _ hy => cv.contDiffAt (hopen.mem_nhds hy)
  · intro x hx
    exact (er i x hx).trans
      (hvr.symm.eventuallyEq_of_mem ((isOpen_slab isOpen_Ioo).mem_nhds (hk hx)))
  · rw [hvd]
    exact ed i
  · rw [hve]
    exact ee i

/-- Smoothness transfer for the global periodic setting: finite propagation compares with
the preceding smooth solution. -/
private lemma smooth_periodic [WaveSmoothAPI] [FinitePropagation]
    {K : Set (V 4)} (hK : IsCompact K) (τ : ℝ)
    (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ 22 u)
    (hpp : PerOn univ p) (hup : PerOn univ u)
    (hdom : ∀ x, (p x, u x) ∈ W.dom)
    (hdep : Depends (W.metric p u) K {x | x 0 = τ})
    (hres : ∀ x ∈ K, SmoothNear (W.resid p u) x)
    (hfeet : ∀ x ∈ K, x 0 = τ → SmoothNear u x) :
    ∀ x ∈ K, SmoothNear u x := by
  obtain ⟨v, cv, domv, hr, hd, he⟩ := comparison W hK τ hp hu hpp hup hdom hres hfeet
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by decide)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by decide)
  have cv2 : ∀ x ∈ K, ContDiffAt ℝ 2 v x :=
    fun x hx => (cv x hx).self_of_nhds.of_le (by decide)
  -- Equality of germs on the slice ...
  have hb : ∀ x ∈ K ∩ {x | x 0 = τ}, u =ᶠ[𝓝 x] v := by
    rintro x ⟨hx, rfl⟩
    exact W.local_unique hp1.contDiffAt hu2.contDiffAt (cv2 x hx) (hdom x) (domv x hx)
      (hr x hx) (hd x hx rfl) (he x hx rfl)
  -- ... hence on K.
  have huv := W.nhds_unique hdep (isClosed_eq (continuous_apply _) continuous_const)
    (fun _ _ => hp1.contDiffAt) (fun _ _ => hu2.contDiffAt) cv2
    (fun x _ => hdom x) domv hr hb
  exact fun x hx => (cv x hx).congr (huv x hx)

/-! ## Localization and conclusion -/

/-- Now we apply the periodic result after localizing near a putative earliest non-smooth
point. -/
public theorem make [WaveSmoothAPI] [FinitePropagation] : SmoothPropagation := by
  constructor
  intro P E _ _ _ _ _ _ W K B hK hB p u hu hp dom hr past inflow
  change ∀ x ∈ K, SmoothNear u x
  by_contra! h
  obtain ⟨x, ⟨hx, hbad⟩, hmin⟩ :=
    (hK.inter_right (isOpen_smoothNear u).isClosed_compl).exists_isMinOn h
      (continuous_apply 0).continuousOn
  have hxB : x ∉ B := fun hxB => hbad (inflow x ⟨hx, hxB⟩)
  have hp' := (hp x hx).self_of_nhds
  -- Globalize locally.
  obtain ⟨φ, hφp, hφ, hφr, hφx⟩ := exists_contDiff_periodic_local_id4
    (((hp x hx).and ((hu x hx).eventually (by decide))).and
      ((hp'.continuousAt.prodMk_nhds (hu x hx).continuousAt).eventually
        (W.open_dom.eventually_mem (dom x hx))))
  have hpφ : ContDiff ℝ ∞ (p ∘ φ) :=
    contDiff_iff_contDiffAt.mpr fun y => (hφr y).1.1.comp y hφ.contDiffAt
  have huφ : ContDiff ℝ 22 (u ∘ φ) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (hφr y).1.2.comp y (hφ.contDiffAt.of_le (by decide))
  -- Choose a small domain K' in the region of germ agreement.
  have hstep : ∀ᶠ y in 𝓝 x, y ∈ K → PastStep (W.metric p u) K y :=
    (hB.isOpen_compl.eventually_mem hxB).mono fun y hy hyK => past y hyK hy
  have hg : ContinuousAt (W.metric p u) x :=
    (W.contDiffAt_metric (by decide) (hp'.of_le (by decide)) (hu x hx) (dom x hx)).continuousAt
  obtain ⟨τ, hτ, K', hK', hx', hsub, hdep⟩ :=
    ((show ∀ᶠ t in 𝓝[<] (x 0), t < x 0 from self_mem_nhdsWithin).and
      (Depends.localize hK.isClosed hx hg (W.sliced _ (dom x hx)) hstep
        hφx.eventuallyEq_nhds)).exists
  have hpy (y) (hy : y ∈ K') : p ∘ φ =ᶠ[𝓝 y] p := (hsub hy).2.fun_comp p
  have huy (y) (hy : y ∈ K') : u ∘ φ =ᶠ[𝓝 y] u := (hsub hy).2.fun_comp u
  have hdep' := hdep.congr (fun y hy => (W.metric_congr (hpy y hy) (huy y hy)).eq_of_nhds.symm)
  have hr' (y) (hy : y ∈ K') : SmoothNear (W.resid (p ∘ φ) (u ∘ φ)) y :=
    SmoothNear.congr (hr y (hsub hy).1) (W.resid_congr (hpy y hy) (huy y hy))
  -- The feet are smooth by minimality.
  have hfeet (y) (hy : y ∈ K') (hyτ : y 0 = τ) : SmoothNear (u ∘ φ) y := by
    have : SmoothNear u y := by
      by_contra hn
      exact not_le_of_gt (hyτ.trans_lt hτ) (hmin ⟨(hsub hy).1, hn⟩)
    exact this.congr (huy y hy)
  have hgood := smooth_periodic W hK' τ hpφ huφ (hφp.comp p) (hφp.comp u)
    (fun y => (hφr y).2) hdep' hr' hfeet x hx'
  exact hbad (hgood.congr (huy x hx').symm)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.SmoothPropagation.make

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SmoothPropagation
