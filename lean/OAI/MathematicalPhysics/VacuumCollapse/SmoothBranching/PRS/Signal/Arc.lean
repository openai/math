module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathSignalFanTest
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Arc test and slab kernel estimates

We push a fan test on a short interior arc, comparing with density in optical
labels via two changes of variables. Then apply the finite-order launch test
contract to get local estimates on the link kernel, regular for no contact,
noisy at a planned contact.

At the vertex we pass to ordinary densities: by construction of the slab and
the rear geometry, the vertex test in Shard applies. We integrate over shrinking
truncation at the vertex to reach limiting estimates. Finally partition into
that piece, regular interior arc pieces, and (for an impact) one noisy contact piece.
The result is stated in terms of the local testing operation, not a particular
representation of a fundamental solution.

Endpoint: `Sound.heard`, `Tuned.amplified`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Stab.Port Ultra Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Shard (Test Tame Scene)

/-! ## Localization -/

def mask (a : ℝ → ℝ) (f : V 4 → Ten ℝ) (x : V 4) : Ten ℝ := a (x 0) • f x

def piece (W : Fan.Tester) (a : ℝ → ℝ) : Fan.Tester := W ∘ mask a

namespace Stage

variable (s : Stage)

/-- Kernel value after localizing the reading by time. -/
def Sounding (a : ℝ → ℝ) : Hy (Dial × V 3 → ℝ → Prop) :=
  fun z ↦ (s.f z.1).Probe (piece (s.W z.1) a) z.2

/-- Truncated version. -/
def Clipped (a : ℝ → ℝ) : Hy (ℝ → Dial × V 3 → ℝ → Prop) :=
  fun δ z ↦ (s.f z.1).Fit (piece (s.W z.1) a) δ z.2

/-- Two local estimates on a kernel, near the central labels. One gives a
kernel for the limiting reading (truncation removed). One gives boundedness
with designated truncation scale `δ`. To extract a uniform bound later we
prove this for arbitrary positive `δ` (see `bounded_at`). -/
structure Resolved (k : ℕ) (δ : Hy ℝ) (a : ℝ → ℝ) : Prop where
  regular : ∃ K : Hy (Dial × V 3 → ℝ), Rich k K 0 ∧
    Cloud (0 : Dial × V 3) (fun z ↦ s.Sounding a z (K z))
  clip (z : Hy (Dial × V 3)) : Near (𝓝 0) z →
    ∃ v : Hy ℝ, v ≲ 1 ∧ Ev (s.Clipped a δ z v)

/-- At the marked contact, local germ with a specified noisy component. -/
def Ringing (m : Mark) (a : ℝ → ℝ) : Prop :=
  ∃ K : Hy (Dial × V 3 → ℝ), Bell m.ε (s.impact m) K (m.c.spark / 6) ∧
    Ev (∀ᶠ z in 𝓝 0, s.Sounding a z (K z))

end Stage

/-! ## Integral helpers -/

section

variable {E F : Type} [TopologicalSpace E] [NormedAddCommGroup F]
    {f : E → ℝ} {g : E → F}

lemma continuous_on_support {S : Set E} (hs : tsupport g ⊆ S)
    (hc : ∀ x ∈ S, ContinuousAt g x) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ tsupport g
  · exact hc x (hs hx)
  exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

lemma integral_smul_ok [MeasurableSpace E] [OpensMeasurableSpace E] [NormedSpace ℝ F]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hf : HasCompactSupport f) (hc : Continuous f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) :
    Integrable (fun x ↦ f x • g x) μ :=
  (continuous_on_support (tsupport_smul_subset_left f g)
    (fun x hx ↦ hc.continuousAt.smul (hg x hx))).integrable_of_hasCompactSupport hf.smul_right

end

lemma integral_test_ok {U : Set (V 3)} {ψ K : V 3 → ℝ} (ho : IsOpen U)
    (hψ : Test U ψ) (hk : ContinuousOn K U) : Integrable (fun l ↦ K l * ψ l) := by
  simp_rw [mul_comm _ (ψ _)]
  exact integral_smul_ok hψ.compact hψ.cd.continuous
    (fun l hl ↦ hk.continuousAt (ho.mem_nhds (hψ.supp hl)))

/-! ## Change of labels -/

namespace Shear

def rewind (a : Shear) (l : V 3) : V 3 :=
  tx (l 0) ((a.S (l 0)).inverse (sp l) + a.o (l 0))

structure Ready (a : Shear) (t : ℝ) : Prop where
  inv : (a.S t).IsInvertible
  o : ContDiffAt ℝ ∞ a.o t
  S : ContDiffAt ℝ ∞ a.S t

variable {a : Shear} {l : V 3}

lemma Ready.left (h : a.Ready (l 0)) : a.rewind (a.run l) = l := by
  rw [rewind, run, tx_zero, sp_tx, h.inv.inverse_apply_eq.mpr rfl, sub_add_cancel, tx_sp]

lemma Ready.right (h : a.Ready (l 0)) : a.run (a.rewind l) = l := by
  rw [run, rewind, tx_zero, sp_tx, add_sub_cancel_right,
    ← h.inv.inverse_apply_eq.mp rfl, tx_sp]

lemma Ready.cd (h : a.Ready (l 0)) :
    ContDiffAt ℝ ∞ a.run l ∧ ContDiffAt ℝ ∞ a.rewind l ∧ ContinuousAt a.cost l := by
  have hf : ContDiffAt ℝ ∞ (fun z ↦ z 0) l :=
    (ContinuousLinearMap.proj 0 : V 3 →L[ℝ] ℝ).contDiff.contDiffAt
  have ho := pipe hf h.o
  have hs := pipe hf h.S
  have hg := (spCLM 2).contDiff (n := ∞) |>.contDiffAt (x := l)
  exact ⟨pipe (hf.prodMk (hs.clm_apply (hg.sub ho))) (txCLE 2).contDiff.contDiffAt,
    pipe (hf.prodMk (((pipe hs h.inv.contDiffAt_map_inverse).clm_apply hg).add ho))
      (txCLE 2).contDiff.contDiffAt,
    (cd_det.continuous.continuousAt.comp hs.continuousAt).abs⟩

def test (a : Shear) (ψ : V 3 → ℝ) (v : V 3) : ℂ := ψ (a.rewind v)

variable {ψ : V 3 → ℝ} (hr : ∀ l ∈ tsupport ψ, a.Ready (l 0))
include hr

lemma test_run (l) : a.test ψ (a.run l) = ψ l := by
  unfold test
  by_cases h : a.Ready (l 0)
  · rw [h.left]
  have hz (v : V 3) (he : v 0 = l 0) : ψ v = 0 :=
    of_not_not fun hne ↦ h (he ▸ hr v (subset_tsupport ψ hne))
  rw [hz _ rfl, hz (a.rewind (a.run l)) rfl]

lemma test_ok (hp : Test univ ψ) : Test univ (a.test ψ) := by
  have hk := (show IsCompact (tsupport ψ) from hp.compact).image_of_continuousOn
    (fun l hl ↦ (hr l hl).cd.1.continuousAt.continuousWithinAt)
  have hs : tsupport (a.test ψ) ⊆ a.run '' tsupport ψ := by
    refine closure_minimal (fun l hl ↦ ?_) hk.isClosed
    have hn : ψ (a.rewind l) ≠ 0 := fun he ↦ hl (by rw [test, he, Complex.ofReal_zero])
    have hv := subset_tsupport ψ hn
    have h : a.Ready (l 0) := hr (a.rewind l) hv
    exact ⟨_, hv, h.right⟩
  refine ⟨contDiff_iff_contDiffAt.mpr (fun l ↦ ?_),
    hk.of_isClosed_subset (isClosed_tsupport _) hs, subset_univ _⟩
  by_cases hl : l ∈ tsupport (a.test ψ)
  · obtain ⟨v, hv, rfl⟩ := hs hl
    have h : a.Ready (a.run v 0) := hr v hv
    exact pipe (pipe h.cd.2.1 hp.cd.contDiffAt) Complex.ofRealCLM.contDiff.contDiffAt
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hl)

omit hr in
lemma slice (t : ℝ) (h : a.Ready t) (g : V 3 → ℝ) :
    (∫ v, g (tx t v)) = ∫ v, a.cost (tx t v) * g (a.run (tx t v)) := by
  let f := fun v ↦ a.S t (v - a.o t)
  have hi : Function.Injective f := fun _ _ he ↦ sub_left_inj.mp (h.inv.injective he)
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨v, rfl⟩ := h.inv.surjective w
    exact ⟨v + a.o t, by simp [f]⟩
  have hd : ∀ v ∈ (univ : Set (V 2)), HasFDerivWithinAt f (a.S t) univ v :=
    fun v _ ↦ ((a.S t).hasFDerivAt.comp v ((hasFDerivAt_id _).sub_const _)).hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hd hi.injOn (fun w ↦ g (tx t w))
  rw [image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ] at he
  simp only [cost, run, tx_zero, sp_tx]
  exact he

lemma adjust {D : V 3 → ℂ} (hp : Test univ ψ) (hi : Integrable D)
    (hk : Integrable (fun l ↦ a.cost l * (D (a.run l)).re * ψ l)) :
    (∫ y, D y * a.test ψ y).re = ∫ l, a.cost l * (D (a.run l)).re * ψ l := by
  have ht := test_ok hr hp
  obtain ⟨_, hb⟩ := ht.compact.exists_bound_of_continuous ht.cd.continuous
  have h := hi.mul_bdd ht.cd.continuous.aestronglyMeasurable (.of_forall hb)
  refine (integral_re h).symm.trans ?_
  change (∫ y, (D y * a.test ψ y).re) = _
  have hd : Integrable (fun y ↦ (D y * a.test ψ y).re) := h.re
  rw [integral_tx_left hd, integral_tx_left hk]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ha : a.Ready t
  · refine (slice t ha (fun y ↦ (D y * a.test ψ y).re)).trans
      (integral_congr_ae (Eventually.of_forall fun v ↦ ?_))
    simp [test_run hr, mul_assoc]
  have hz (l : V 3) (he : l 0 = t) : ψ l = 0 :=
    of_not_not fun hne ↦ ha (he ▸ hr l (subset_tsupport ψ hne))
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [test, hz (tx t v) rfl, hz (a.rewind (tx t v)) rfl]
  simp

end Shear

/-! ## Spatial test of an arc -/

lemma mask_cd {a : ℝ → ℝ} (ha : Continuous a) {f : V 4 → Ten ℝ}
    (hf : Continuous f) : Continuous (mask a f) :=
  (ha.comp (continuous_apply 0)).smul hf

lemma push_mask {F : Fan} {a : ℝ → ℝ} (ha : Continuous a)
    {δ : ℝ} {ψ : V 3 → ℝ} {f : V 4 → Ten ℝ} (hp : F.Push δ ψ f)
    (b : V 4 → Ten ℝ) (hb : Continuous b) :
    (∫ x, mask a f x ⬝ᵥ b x) =
      ∫ y, ψ (sp y) * ((a (y 0) • F.weight δ y) ⬝ᵥ b (F.x y)) := by
  simpa only [mask, smul_dotProduct, dotProduct_smul, F.time_x] using hp (mask a b) (mask_cd ha hb)

/-- Local formula for the testing profile on a label patch `L`. By change of
variables, fan test localized by mask `a` agrees with pairing in spacetime
against the profile `χ` and label test (`identify`). Thus, if we have density
in shear-adjusted label coordinates, this computes the reading (`fit`). -/
structure Raster (F : Fan) (Y : V 4 → V 4) (a : ℝ → ℝ) (δ : ℝ)
    (χ : V 4 → Ten ℝ) (L : Set (V 3)) (U : Set (V 4)) : Prop where
  open_U : IsOpen U
  supp : tsupport χ ⊆ U
  cont : Continuous χ
  back (x) : x ∈ U → Unwind Y F.x x (Y x)
  cover (y) : sp y ∈ L → a (y 0) ≠ 0 → y ∈ Y '' U
  value (x) : x ∈ U → sp (Y x) ∈ L →
    χ x = |(fderiv ℝ Y x).det| • a (Y x 0) • F.weight δ (Y x)

namespace Raster

variable [Fan.API] {F : Fan} {Y : V 4 → V 4} {a : ℝ → ℝ} {δ : ℝ}
    {χ : V 4 → Ten ℝ} {L : Set (V 3)} {U : Set (V 4)}
    (h : Raster F Y a δ χ L U) (ha : Continuous a)
include h ha

lemma identify {ψ : V 3 → ℝ} {f : V 4 → Ten ℝ}
    (hp : Test L ψ) (hf : Test univ f) (he : F.Push δ ψ f) :
    mask a f = fun x ↦ ψ (sp (Y x)) • χ x := by
  have hc : Continuous (fun x ↦ ψ (sp (Y x)) • χ x) := by
    refine continuous_on_support
      ((tsupport_smul_subset_right (fun x ↦ ψ (sp (Y x))) χ).trans h.supp) ?_
    intro x hx
    exact (hp.cd.continuous.continuousAt.comp
      ((spCLM 3).continuous.continuousAt.comp (h.back x hx).fd.continuousAt)).smul
      h.cont.continuousAt
  refine Fan.API.unique (mask_cd ha hf.cd.continuous) hc (fun b hb ↦ ?_)
  let g := fun y ↦ ψ (sp y) * ((a (y 0) • F.weight δ y) ⬝ᵥ b (F.x y))
  have hl : LeftInvOn F.x Y U := fun x hx ↦ (h.back x hx).backward
  rw [push_mask ha he b hb]
  have hi : (∫ y, g y) = ∫ y in Y '' U, g y := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ ?_)).symm
    unfold g
    by_cases hz : ψ (sp y) = 0
    · rw [hz, zero_mul]
    have ht : a (y 0) = 0 :=
      of_not_not fun hn ↦ hy (h.cover y (hp.supp (subset_tsupport ψ hz)) hn)
    rw [ht, zero_smul, zero_dotProduct, mul_zero]
  have ho := h.open_U.measurableSet
  refine hi.trans ((integral_image_eq_integral_abs_det_fderiv_smul volume ho
    (fun x hx ↦ (h.back x hx).fd.hasFDerivAt.hasFDerivWithinAt) hl.injOn g).trans ?_)
  refine Eq.trans (setIntegral_congr_fun ho ?_)
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ ?_))
  · intro x hx
    dsimp only [g]
    rw [hl hx]
    by_cases hz : ψ (sp (Y x)) = 0
    · simp [hz]
    rw [h.value x hx (hp.supp (subset_tsupport ψ hz))]
    simp only [smul_dotProduct, smul_eq_mul]
    ac_rfl
  · have hz : χ x = 0 := of_not_not fun hn ↦ hx (h.supp (subset_tsupport χ hn))
    rw [hz, smul_zero, zero_dotProduct]

lemma fit {w : (V 4 → Ten ℂ) → ℂ} {b : Shear} {D : V 3 → ℂ} {l : V 3}
    (hi : Integrable D)
    (hw : ∀ φ, Test univ φ →
      w (fun x ↦ φ (b.run (sp (Y x))) • up (χ x)) = ∫ v, D v * φ v)
    (hl : L ∈ 𝓝 l) (hr : ∀ᶠ u in 𝓝 l, b.Ready (u 0))
    (hc : ∀ᶠ v in 𝓝 (b.run l), ContinuousAt D v) :
    F.Fit (piece (fun f ↦ (w (up ∘ f)).re) a) δ l (b.cost l * (D (b.run l)).re) := by
  let K := fun u ↦ b.cost u * (D (b.run u)).re
  have hk : ∀ᶠ u in 𝓝 l, ContinuousAt K u := by
    filter_upwards [hr, hr.self_of_nhds.cd.1.continuousAt.eventually hc] with u hu hd
    exact hu.cd.2.2.mul (Complex.continuous_re.continuousAt.comp (hd.comp hu.cd.1.continuousAt))
  obtain ⟨O, hs, ho, hl'⟩ := mem_nhds_iff.mp (inter_mem hl (hr.and hk))
  have hK : ContinuousOn K O := fun _ hu ↦ (hs hu).2.2.continuousWithinAt
  refine ⟨O, ho, hl', K, rfl, hK, ?_⟩
  intro ψ f hp hf he
  have hd : ∀ u ∈ tsupport ψ, b.Ready (u 0) := fun _ hu ↦ (hs (hp.supp hu)).2.1
  have hm : up ∘ mask a f = fun x ↦ b.test ψ (b.run (sp (Y x))) • up (χ x) := by
    rw [h.identify ha (hp.mono (hs.trans inter_subset_left)) hf he]
    funext x
    rw [Function.comp_apply, map_smul, Shear.test_run hd, Complex.coe_smul]
  change (w (up ∘ mask a f)).re = _
  rw [hm, hw _ (Shear.test_ok hd hp.univ)]
  exact Shear.adjust hd hp.univ hi (integral_test_ok ho hp hK)

end Raster

/-! ## Cutoffs -/

section

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {f : Hy (E → F)} {x : E} {y : Hy E} {U : Set E}

lemma Fresh.zero : Fresh k (fun _ ↦ (0 : F)) y :=
  .of_jet .zero (.of_forall contDiffAt_const)

lemma bump [FiniteDimensional ℝ E] (hU : U ∈ 𝓝 x) :
    ∃ a : E → ℝ, Test U a ∧ a =ᶠ[𝓝 x] 1 := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨b, ⟨b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact hs⟩,
    b.eventuallyEq_one⟩

/-- Smooth Hy function, bounded jets and support in a fixed compact. -/
structure Coat (k : ℕ) (U : Set E) (f : Hy (E → F)) : Prop where
  compact : ∃ K, IsCompact K ∧ K ⊆ U ∧ Ev (tsupport f ⊆ K)
  rich (x : E) : Rich k f x

namespace Coat

lemma supp (h : Coat k U f) : Ev (tsupport f ⊆ U) :=
  let ⟨_, _, hs, he⟩ := h.compact
  he.mono fun hi ↦ hi.trans hs

lemma fresh (h : Coat k U f) (y : Hy E) : Fresh k f y := by
  obtain ⟨K, hc, _, he⟩ := h.compact
  by_cases hy : Ev (y ∈ K)
  · obtain ⟨x, _, hn⟩ := hc.exists_near hy
    exact h.rich x hn
  exact Fresh.zero.congr ((he.and (ev_not.mpr hy)).mono fun hi ↦
    notMem_tsupport_iff_eventuallyEq.mp fun hn ↦ hi.2 (hi.1 hn))

lemma cd (h : Coat k U f) : Ev (ContDiff ℝ ∞ f) :=
  (ev_forall.mpr fun y ↦ (h.fresh y).cd).mono fun hi ↦ contDiff_iff_contDiffAt.mpr hi

lemma smul (h : Coat k U f) {a : E → ℝ} (ha : ContDiff ℝ ∞ a) :
    Coat k U (fun z ↦ a z • f z) := by
  obtain ⟨K, hc, hs, he⟩ := h.compact
  exact ⟨⟨K, hc, hs, he.mono fun hi ↦ (tsupport_smul_subset_right ..).trans hi⟩,
    fun x ↦ (Strong.fixed' ha).rich.smul (h.rich x)⟩

end Coat

lemma Rich.coat [FiniteDimensional ℝ E] (h : Rich k f x) (hU : U ∈ 𝓝 x) :
    ∃ g : Hy (E → F), Coat k U g ∧ Cloud x (fun y ↦ g y = f y) := by
  obtain ⟨a, ha, hx⟩ := bump (inter_mem hU h.eventually)
  refine ⟨fun y ↦ a y • f y,
    ⟨⟨_, ha.compact, ha.supp.trans inter_subset_left,
      .of_forall fun h ↦ tsupport_smul_subset_left a f h⟩,
      ?_⟩, ?_⟩
  · intro z
    by_cases hz : z ∈ tsupport a
    · exact (Strong.fixed' ha.cd).rich.smul (ha.supp hz).2
    have hz' : Cloud z (fun y ↦ a y = 0) :=
      cloud_const.mpr (notMem_tsupport_iff_eventuallyEq.mp hz)
    exact (Strong.const (.const 0)).rich.congr
      fun _ hy ↦ (hz' hy).mono fun hi ↦ by dsimp only; rw [hi, zero_smul]
  · intro y hy
    have he : Ev (a y = 1) := hy.mem hx
    exact he.mono fun hi ↦ by dsimp only; rw [hi, one_smul]

end

lemma ramp_one {F : Fan} (h : F.lo < F.hi) {t : ℝ} (ht : F.hi ≤ t) :
    F.ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (sub_pos.mpr h), one_mul, sub_le_sub_iff_right]; exact ht)

lemma weight_base {F : Fan} {δ : ℝ} (hδ : 0 < δ) {y : V 4}
    (hy : 2 * δ ≤ F.stop (sp y) - y 0) :
    F.weight δ y = F.base y := by
  rw [Fan.weight, Real.smoothTransition.one_of_one_le, one_smul]
  rwa [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]

lemma weight_clamp {F : Fan} {r δ : ℝ} (hδ : 0 < δ) {y : V 4}
    (hy : 2 * r ≤ F.stop (sp y) - y 0) :
    F.weight (max r δ) y = F.weight δ y := by
  rcases le_total r δ with h | h
  · rw [max_eq_right h]
  rw [max_eq_left h, weight_base (hδ.trans_le h) hy,
    weight_base hδ ((mul_le_mul_of_nonneg_left h zero_le_two).trans hy)]

namespace Stage

variable (s : Stage)

/-- Near the point at interior time `t`, truncation below this threshold has
no effect. So we will use scales clamped at `delay` for good jet bounds.
In particular, in `Prepared` put `δ = 0` for reading all sufficiently small
scales with a single test amplitude. -/
def delay (t : ℝ) := (s.stop - t) / 4

def raw (δ : Hy ℝ) : Hy (Dial × V 4 → Ten ℝ) :=
  fun z ↦ |(fderiv ℝ (s.Y z.1) z.2).det| • (s.f z.1).weight δ (s.Y z.1 z.2)

variable {s} {k d : ℕ} {t : ℝ}

lemma delay_pos (ht : t < s.stop) : 0 < s.delay t :=
  div_pos (sub_pos.mpr ht) (by norm_num)

namespace Sound

variable (h : s.Sound k d)
include h

lemma base (ht : t ∈ Icc s.e s.stop) :
    Rich (high k d) (fun z ↦ (s.f z.1).base z.2) (0, axis t) := by
  have hz := Strong.id (k := high k d) (x := ((0 : Dial), axis t))
  have hu := hz.snd.clm (.proj 0)
  have hl := hz.fst.post h.lo
  have hw := (hz.fst.post h.hi).sub hl
  have hd := ((hu.sub hl).pair hw).post
    (.analytic (contDiffAt_fst.div contDiffAt_snd (sub_pos.mpr h.lt_hi).ne'))
  exact (hd.post_fixed Real.smoothTransition.contDiff).rich.smul (h.amp _ ht)

lemma age :
    Strong (high k d)
      (fun z ↦ (s.f z.1).stop (sp z.2) - z.2 0)
      (fun z ↦ (s.f₀ z.1).stop (sp z.2) - z.2 0)
      (0, axis t) := by
  have hz := Strong.id (k := high k d) (x := ((0 : Dial), axis t))
  have hg := hz.snd.clm (spCLM 3)
  exact ((hz.fst.pair hg).to h.stop (Prod.ext rfl (sp_tx t 0))).sub (hz.snd.clm (.proj 0))

lemma waits (ht : t < s.stop) :
    Cloud (0, axis t) (fun z ↦ 2 * s.delay t ≤ (s.f z.1).stop (sp z.2) - z.2 0) := by
  intro z hz
  have he : (s.f₀ 0).stop (sp (axis t)) - axis t 0 = s.stop - t := by
    rw [axis, sp_tx, tx_zero]; rfl
  have hl : 2 * s.delay t < s.stop - t := by unfold delay; linarith
  exact (h.age.nears hz he).mem (le_mem_nhds hl)

lemma weight (ht : t ∈ Icc s.e s.stop) {r : ℝ} (hr : 0 < r) (δ : Hy ℝ) :
    Rich (high k d) (fun z ↦ (s.f z.1).weight (max r δ) z.2) (0, axis t) := by
  have hi : Ev ((max r δ)⁻¹ ∈ Icc 0 r⁻¹) :=
    .of_forall ⟨inv_nonneg.mpr (hr.le.trans (le_max_left ..)),
      inv_anti₀ hr (le_max_left ..)⟩
  obtain ⟨_, _, hn⟩ := isCompact_Icc.exists_near hi
  have hf := ((h.age (t := t)).smul (.const hn)).sub (.const (.const 1))
  unfold Fan.weight
  simp only [div_eq_mul_inv]
  exact (hf.post_fixed Real.smoothTransition.contDiff).rich.smul (h.base ht)

lemma jac (ht : t ∈ Ico s.e s.stop) :
    Strong (mid k d)
      (fun z ↦ |(fderiv ℝ (s.Y z.1) z.2).det|)
      (fun z ↦ |(fderiv ℝ (s.Y₀ z.1) z.2).det|)
      (0, s.place t) :=
  let hd := (h.duplex ht).2
  (hd.forth.diff₂ Tuned.mid_succ).post
    (.analytic (cd_abs cd_det.contDiffAt (invertible_iff_det.mp hd.pair.inv)))

lemma raw_rich (ht : t ∈ Ico s.e s.stop) (δ : Hy ℝ) :
    Rich (mid k d) (s.raw (max (s.delay t) δ)) (0, s.place t) := by
  have hw := h.weight (Ico_subset_Icc_self ht) (delay_pos ht.2) δ
  rw [← h.back ht] at hw
  exact (h.jac ht).rich.smul
    (((Strong.id.fst.pair (h.duplex ht).2.forth).pull hw).of_le mid_high)

end Sound

variable (s)

def same (t δ ε : ℝ) := 0 < ε ∧ max (s.delay t) δ = max (s.delay t) ε

/-- Globalized arc test realizing all readings whose truncation agrees above threshold. -/
structure Prepared (k d : ℕ) (t : ℝ) (δ : Hy ℝ) (U : Set (V 4)) (a : ℝ → ℝ)
    (χ : Hy (Dial × V 4 → Ten ℝ)) : Prop where
  cont : Continuous a
  coat : Coat (mid k d) (univ ×ˢ U) χ
  core : Cloud (0, s.place t)
    (fun z ↦ χ z = a (z.2 0) • s.raw (max (s.delay t) δ) z)
  raster : Cloud (0 : Dial × V 3) (fun z ↦
    ∃ L ∈ 𝓝 z.2, ∃ V, ∀ ε, s.same t δ ε →
      Raster (s.f z.1) (s.Y z.1) a ε (fun x ↦ χ (z.1, x)) L V)

variable {s}

private lemma make_raster {F : Fan} {Y : V 4 → V 4} {L : Set (V 3)} {U : Set (V 4)}
    {I : Set ℝ} {a : ℝ → ℝ} {g : V 4 → Ten ℝ} {r δ ε : ℝ}
    (ha : Test I a) (ho : IsOpen U) (hg : Continuous g) (hs : tsupport g ⊆ U)
    (hu : ∀ x ∈ U, Unwind Y F.x x (Y x))
    (hf : ∀ y : V 4, y 0 ∈ I → sp y ∈ L →
      Y (F.x y) = y ∧ F.x y ∈ U ∧
      g (F.x y) = |(fderiv ℝ Y (F.x y)).det| • F.weight (max r δ) (Y (F.x y)) ∧
      2 * r ≤ F.stop (sp y) - y 0)
    (he : 0 < ε ∧ max r δ = max r ε) :
    Raster F Y a ε (mask a g) L U := by
  refine ⟨ho, (tsupport_smul_subset_right (fun (x : V 4) ↦ a (x 0)) g).trans hs,
    mask_cd ha.cd.continuous hg, hu, ?_, ?_⟩
  · intro y hl hn
    obtain ⟨e, h, _⟩ := hf y (ha.supp (subset_tsupport a hn)) hl
    exact ⟨_, h, e⟩
  · intro x hx hl
    have hb := (hu x hx).backward
    have ht : x 0 = Y x 0 := (congrFun hb 0).symm.trans (F.time_x _)
    rw [mask, ht, smul_comm]
    by_cases hz : a (Y x 0) = 0
    · simp [hz]
    obtain ⟨_, _, h, hw⟩ := hf _ (ha.supp (subset_tsupport a hz)) hl
    rw [hb, he.2, weight_clamp he.1 hw] at h
    rw [h]

lemma box {P : Hy (Dial × V 4 → Prop)} (h : Cloud (0, axis t) P) :
    ∃ I ∈ 𝓝 t, ∃ L, IsOpen L ∧ 0 ∈ L ∧
      Cloud 0 (fun θ ↦ ∀ y : V 4, y 0 ∈ I → sp y ∈ L → P (θ, y)) := by
  obtain ⟨S, hs, he⟩ := h.patch
  obtain ⟨A, hA, V, hV, hv⟩ := mem_nhds_prod_iff.mp hs
  have hu : (txCLE 3) ⁻¹' V ∈ 𝓝 (t, 0) := (txCLE 3).continuous.continuousAt hV
  obtain ⟨I, L, ho, ht, hl, hz, hi⟩ := mem_nhds_prod_iff'.mp hu
  refine ⟨I, ho.mem_nhds ht, L, hl, hz, ?_⟩
  intro θ hθ
  filter_upwards [he, hθ.mem hA] with i he' ha y hy hyl
  have hy' : tx (y 0) (sp y) ∈ V := hi (a := (y 0, sp y)) ⟨hy, hyl⟩
  rw [tx_sp] at hy'
  exact he' _ (hv ⟨ha, hy'⟩)

lemma Sound.prepare (h : s.Sound k d) (ht : t ∈ Ico s.e s.stop) (δ : Hy ℝ)
    {U : Set (V 4)} (hU : U ∈ 𝓝 (s.place t)) :
    ∃ I ∈ 𝓝 t, ∀ a, Test I a → ∃ χ, s.Prepared k d t δ U a χ := by
  have hd := h.duplex ht
  obtain ⟨V, ⟨ho, hp⟩, hv, he⟩ := ((patches_center _).and
    ((patches_subset hU).and hd.2.motion.patches₂)).exists
  obtain ⟨A, ⟨hoa, ha⟩, hu⟩ := ((patches_center _).and he).exists
  obtain ⟨g, hg, hc⟩ := (h.raw_rich ht δ).coat
    (prod_mem_nhds univ_mem (ho.mem_nhds hp))
  have hz : Cloud (0, axis t) (fun z : Dial × SmoothBranching.V 4 ↦
      s.Y z.1 (s.X z.1 z.2) = z.2 ∧ s.X z.1 z.2 ∈ V ∧
      g (z.1, s.X z.1 z.2) = s.raw (max (s.delay t) δ) (z.1, s.X z.1 z.2) ∧
      2 * s.delay t ≤ (s.f z.1).stop (sp z.2) - z.2 0) := by
    intro z hz
    have hx := hd.1.forth.near hz
    filter_upwards [hd.1.motion hz, hx.mem (ho.mem_nhds hp),
      hc (hz.fst.prodMk hx), h.waits ht.2 hz] with i a b c d
    exact ⟨a.backward, b, c, d⟩
  obtain ⟨I, hI, L, hl, hl0, hf⟩ := box hz
  refine ⟨I, hI, fun a ha' ↦ ⟨fun z ↦ a (z.2 0) • g z, ha'.cd.continuous, ?_, ?_, ?_⟩⟩
  · have hm : ContDiff ℝ ∞ (fun z : Dial × SmoothBranching.V 4 ↦ a (z.2 0)) :=
      ha'.cd.comp ((ContinuousLinearMap.proj 0 : SmoothBranching.V 4 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
    obtain ⟨K, hk, hs, he⟩ := (hg.smul hm).compact
    exact ⟨⟨K, hk, hs.trans (prod_mono Subset.rfl hv), he⟩, (hg.smul hm).rich⟩
  · intro z hz
    exact (hc hz).mono fun hi ↦ congrArg (_ • ·) hi
  · intro z hz
    filter_upwards [hg.cd, hg.supp, hz.fst.mem (hoa.mem_nhds ha), hu, hf hz.fst,
      hz.snd.mem (hl.mem_nhds hl0)] with i hd hs hθ hw hfw hL
    refine ⟨L, hl.mem_nhds hL, V, fun ε he ↦ ?_⟩
    have hsl : Continuous (fun x : SmoothBranching.V 4 ↦ (z.1, x)) :=
      continuous_const.prodMk continuous_id
    exact make_raster ha' ho (hd.continuous.comp hsl)
      (fun _ hx ↦ (hs (tsupport_comp_subset_preimage _ hsl hx)).2)
      (fun x hx ↦ hw (z.1, x) ⟨hθ, hx⟩) hfw he

end Stage

namespace Ink

variable (i : Ink)

def move : Hy (Dial × V 3 → Dial × V 3) :=
  fun z ↦ (z.1, (i.b z.1).run z.2)

def move₀ (z : Dial × V 3) := (z.1, (i.b₀ z.1).run z.2)

def kernel (D : Hy (Dial × V 3 → ℂ)) : Hy (Dial × V 3 → ℝ) :=
  fun z ↦ (i.b z.1).cost z.2 * (D (i.move z)).re

namespace Good

variable {i} {k : ℕ} (h : i.Good k)
include h

lemma move : Strong k i.move i.move₀ 0 := Strong.id.fst.pair h.run

lemma near {z : Hy (Dial × V 3)} (hz : Near (𝓝 0) z) : Near (𝓝 0) (i.move z) :=
  h.move.nears hz (Prod.ext rfl h.center)

lemma kernel {D : Hy (Dial × V 3 → ℂ)} (hd : Rich k D 0) :
    Rich k (i.kernel D) 0 := by
  have hz : i.move₀ 0 = 0 := Prod.ext rfl h.center
  rw [← hz] at hd
  exact h.cost.rich.smul ((h.move.pull hd).map Complex.reCLM)

lemma ready : Cloud (0 : Dial × V 3) (fun z ↦ (i.b z.1).Ready (z.2 0)) := by
  intro z hz
  have hw := hz.fst.prodMk (hz.snd.apply 0)
  have hd := (h.S.near hw).map_nhds cd_det.continuous.continuousAt
  filter_upwards [hd.mem (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
    (invertible_iff_det.mp h.inv)), h.o.cd hw, h.S.cd hw] with _ hi ho hs
  exact ⟨invertible_iff_det.mpr hi, Stage.Tuned.slice ho, Stage.Tuned.slice hs⟩

end Good

end Ink

namespace Stage

variable {s : Stage} {k d : ℕ} {t : ℝ}
  {i : Ink} {a : ℝ → ℝ} {U : Set (V 4)} {A B : Set Dial} {δ : Hy ℝ}
  {χ : Hy (Dial × V 4 → Ten ℝ)} {D : Hy (Dial × V 3 → ℂ)}

namespace Prepared

variable (h : s.Prepared k d t δ U a χ)
include h

lemma tame : Tame (Shard.loss k d) (A ×ˢ univ) (up ∘ χ) :=
  tame_iff.mpr fun z _ ↦ ((h.coat.fresh z).of_le loss_mid).map up

lemma supp : Ev (∀ θ ∈ A, tsupport (fun x ↦ (up ∘ χ) (θ, x)) ⊆ U) := by
  refine h.coat.supp.mono ?_
  intro _ hs θ _ x hx
  have hc : Continuous (fun x : V 4 ↦ (θ, x)) :=
    continuous_const.prodMk continuous_id
  have hu : (θ, x) ∈ tsupport (up ∘ χ) := tsupport_comp_subset_preimage _ hc hx
  exact (hs (tsupport_comp_subset (map_zero up) χ hu)).2

lemma use_density [Fan.API]
    (hi : i.Good k) (hB : B ∈ 𝓝 0)
    (hd : (s.scene (s.place t) A).IsDensity (s.L i) B (up ∘ χ) D) :
    Cloud (0 : Dial × V 3) (fun z ↦
      ContDiffAt ℝ ∞ D (i.move z) → ∀ ε, s.same t δ ε →
      s.Clipped a ε z (i.kernel D z)) := by
  intro z hz
  filter_upwards [hz.fst.mem hB, hd, hi.ready.germ hz, h.raster hz]
    with _ hz' he hr hav hc ε hε
  obtain ⟨L, hl, _, hx⟩ := hav
  obtain ⟨hint, hw⟩ := he _ hz'
  have hs : Tendsto (fun u ↦ (z.1, u)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have hv := ((Tuned.slice hc).of_le (by decide : (0 : ℕ∞ω) ≤ ∞)).eventually (by decide)
  exact (hx ε hε).fit h.cont (b := i.b z.1) (w := s.w z.1) hint hw hl (hs.eventually hr)
    (hv.mono fun _ hq ↦ hq.continuousAt)

end Prepared

private lemma sound_of_clip [UIdx] {z : Dial × V 3} {v : ℝ} (ht : t < s.stop)
    (h : ∀ ε, s.same t 0 ε → s.Clipped a ε z v) : s.Sounding a z v := by
  refine ⟨fun _ ↦ v, tendsto_const_nhds, ?_⟩
  have hp := delay_pos ht
  filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
  exact h ε ⟨hε.1, by rw [max_eq_left hp.le, max_eq_left hε.2.le]⟩

/-! ## Miss estimate -/

private lemma arc_clip [Shard.API] [Fan.API] (h : s.Sound k d)
    (ht : t ∈ Ioo s.e s.stop) (hm : s.Miss t) (δ : Hy ℝ) :
    ∃ I ∈ 𝓝 t, ∀ a, Test I a →
      ∃ K : Hy (Dial × V 3 → ℝ), Rich k K 0 ∧
        Cloud (0 : Dial × V 3) (fun z ↦ ∀ ε, s.same t δ ε → s.Clipped a ε z (K z)) := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨A, hg, hl, hc⟩ :=
    ((h.patches_good ht').and ((h.along_plain ht).and (h.clear ht' hm))).exists
  obtain ⟨B, ho, hp, _, U, hu, hv, _, hd⟩ := Shard.API.arc hg hl hc
  have hB : B ∈ 𝓝 0 := ho.mem_nhds hp
  obtain ⟨I, hI, hw⟩ := h.prepare (Ioo_subset_Ico_self ht) δ (hu.mem_nhds hv)
  refine ⟨I, hI, ?_⟩
  intro a ha
  obtain ⟨χ, he⟩ := hw a ha
  obtain ⟨D, hy, hD⟩ := hd (up ∘ χ) he.tame he.supp
  have hr := rich_of_tame hD (prod_mem_nhds hB (univ_mem (f := 𝓝 0)))
  have hi := Ink.plain_good k
  refine ⟨_, hi.kernel hr, fun z hz ↦ ?_⟩
  exact (hr (hi.near hz)).cd.mp (he.use_density hi hB hy hz)

lemma Sound.arc [Shard.API] [Fan.API] (h : s.Sound k d)
    (ht : t ∈ Ioo s.e s.stop) (hm : s.Miss t) (hδ : Ev (0 < δ)) :
    ∃ I ∈ 𝓝 t, ∀ a, Test I a → s.Resolved k δ a := by
  obtain ⟨I, hI, hx⟩ := arc_clip h ht hm 0
  obtain ⟨J, hJ, hy⟩ := arc_clip h ht hm δ
  refine ⟨_, inter_mem hI hJ, ?_⟩
  intro a ha
  obtain ⟨K, hk, hu⟩ := hx a (ha.mono inter_subset_left)
  obtain ⟨F, hf, hv⟩ := hy a (ha.mono inter_subset_right)
  refine ⟨⟨K, hk, fun _ hz ↦ (hu hz).mono (sound_of_clip ht.2)⟩, fun z hz ↦ ⟨F z, ?_, ?_⟩⟩
  · simpa only [Bound, Real.norm_eq_abs, abs_abs] using (hf hz).val
  · exact ((hv hz).and hδ).mono fun hi ↦ hi.1 δ ⟨hi.2, rfl⟩

end Stage

section

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {f : Hy (E → F)} {x : E} {y : Hy E}

lemma Rich.pair {g : Hy (E → G)} (hf : Rich k f x) (hg : Rich k g x) :
    Rich k (fun y ↦ (f y, g y)) x :=
  fun _ hy ↦ Fresh.of_jet ((hf hy).jet.prodMk (hg hy).jet)
    (((hf hy).cd.and (hg hy).cd).mono fun hi ↦ hi.1.prodMk hi.2)

omit [NormedSpace ℝ F] in
lemma finite_near [ProperSpace F] {v : Hy F} (h : ‖v‖ ≲ 1) : ∃ w, Near (𝓝 w) v := by
  obtain ⟨c, hc⟩ := bound_one_iff.mp h
  have hb : Ev (v ∈ Metric.closedBall 0 c) := by simpa using hc
  obtain ⟨w, _, hn⟩ := (isCompact_closedBall ..).exists_near hb
  exact ⟨w, hn⟩

@[elab_without_expected_type]
lemma Rich.post [ProperSpace F] {g : F → G}
    (hf : Rich k f x) (hg : ContDiff ℝ ∞ g) : Rich k (g ∘ f) x :=
  fun _ hy ↦
    let ⟨_, hn⟩ := finite_near (hf hy).val
    (hf hy).post ((Strong.fixed' hg).rich hn)

lemma Unwind.det {f g : E → E} {x' : E} (h : Unwind f g x x') :
    |(fderiv ℝ g x').det| = |(fderiv ℝ f x).det|⁻¹ := by
  have e : (fderiv ℝ g x').toLinearMap.comp (fderiv ℝ f x).toLinearMap = LinearMap.id :=
    LinearMap.ext h.chain
  have p : (fderiv ℝ g x').det * (fderiv ℝ f x).det = 1 :=
    (LinearMap.det_comp ..).symm.trans (by rw [e, LinearMap.det_id])
  exact (inv_eq_of_mul_eq_one_left (by rw [← abs_mul, p, abs_one])).symm

lemma cd_dot : ContDiff ℝ ∞ (fun z : Ten ℂ × Ten ℂ ↦ z.1 ⬝ᵥ z.2) := by
  unfold dotProduct
  apply ContDiff.sum
  exact fun i _ ↦ ((contDiff_apply ℝ ℂ i).comp contDiff_fst).mul
    ((contDiff_apply ℝ ℂ i).comp contDiff_snd)

lemma up_apply (v : Ten ℝ) (i : Fin 10) : up v i = v i := rfl

lemma up_dot (v w : Ten ℝ) : (up v ⬝ᵥ up w) = ((v ⬝ᵥ w : ℝ) : ℂ) := by
  simp [dotProduct, up_apply]

end

/-! ## Contact estimate -/

namespace Stage

variable (s : Stage) (m : Mark)

/-- Contact coefficient in density coordinates. -/
def chime (χ : Hy (Dial × V 4 → Ten ℝ)) : Hy (Dial × V 3 → ℂ) :=
  fun z ↦
    let q := (z.1, z.2 0)
    (-(2 * Real.pi)⁻¹) • (s.b m q ⬝ᵥ up (χ (q.1, s.edge m q)))

lemma rem_eq (χ : Hy (Dial × V 4 → Ten ℝ)) [UIdx] (D : Dial × V 3 → ℂ) (z : Dial × V 3) :
    Scene.rem (s.edge m) (s.b m) (up ∘ χ) D z =
      D z - logr (toComplex z.2) • s.chime m χ z := by
  have hn : ‖toComplex z.2‖ = rad (sp z.2) := complex_norm _
  simp only [Scene.rem, chime, logr, Function.comp_apply, hn, neg_smul,
    smul_neg, sub_neg_eq_add, smul_smul, div_eq_mul_inv]

variable {s m} {k d : ℕ}
  {a : ℝ → ℝ} {U : Set (V 4)} {χ : Hy (Dial × V 4 → Ten ℝ)}

namespace Tuned

variable (h : s.Tuned m k d) (hc : s.Prepared k d m.t 0 U a χ)
include h hc

lemma chime_rich : Rich (mid k d) (s.chime m χ) 0 :=
  let hz := Strong.id (k := mid k d) (x := (0 : Dial × V 3))
  let he := hz.fst.pair (hz.snd.clm (.proj 0))
  let hx := (hz.fst.pair (he.post (h.edge.of_le mid_high))).pull (hc.coat.rich _)
  let hd := ((he.pull h.b).pair (hx.map up)).post cd_dot
  (Strong.const (.const (-(2 * Real.pi)⁻¹))).rich.smul hd

omit hc in
lemma receives {y : Hy (V 4)} (hy : Near (𝓝 (axis m.t)) y) :
    Near (𝓝 (Coeff.read m.c.G m.c.p)) ((s.f 0).weight (s.delay m.t) y) := by
  have hz : Near (𝓝 m.t) (y 0) := hy.apply 0
  have hh := h.sound.hi.near (.const _)
  refine (h.mark.receive hy).congr ?_
  filter_upwards [h.sound.waits h.on.2 ((Near.const 0).prodMk hy),
    (h.sound.lo.near (.const _)).eventually_lt hh h.sound.lt_hi,
    hh.eventually_lt hz h.mark.interior.1] with i he hl hu
  rw [weight_base (delay_pos h.on.2) he, Fan.base, ramp_one hl hu.le, one_smul]

lemma test_limit (ha : a m.t = 1) :
    Near (𝓝 (|m.c.J.det|⁻¹ • Coeff.read m.c.G m.c.p)) (χ (0, s.edge m 0)) := by
  have hx := h.edge.nears (.const _) h.edge_eq
  have hz := (Near.const (0 : Dial)).prodMk hx
  have hw := h.sound.duplex h.on
  have hr := h.receives (hw.2.forth.nears hz (h.sound.back h.on))
  have hd := (h.sound.jac h.on).nears hz
    (show _ = |m.c.J.det|⁻¹ by rw [h.mark.rx]; exact hw.1.pair.det)
  have ht : Near (𝓝 1) (a (s.edge m 0 0)) := by
    rw [← ha]
    simpa only [place_time] using (hx.apply 0).map_nhds hc.cont.continuousAt
  have hn := ht.smul (hd.smul hr)
  rw [one_smul] at hn
  refine hn.congr ((hc.core hz).mono fun hi ↦ ?_)
  dsimp only at hi
  rw [max_eq_left (delay_pos h.on.2).le] at hi
  exact hi.symm

lemma chime_limit (ha : a m.t = 1) :
    Near (𝓝 (m.c.spark / 6)) ((s.ink m).kernel (s.chime m χ) 0) := by
  have hd := (h.b_limit.prodMk ((h.test_limit hc ha).map_nhds up.continuous.continuousAt)).map_nhds
    cd_dot.continuous.continuousAt
  have hr := ((Near.const (-(2 * Real.pi)⁻¹)).smul hd).map_nhds Complex.continuous_re.continuousAt
  have hs := h.ink.cost.near (.const _)
  refine Eq.mp (congrArg (fun r ↦ Near (𝓝 r) _) ?_) (hs.mul hr)
  dsimp only [Shear.cost, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  rw [h.S_eq, ← map_smul, up_dot, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold Stats.spark logCoef
  ring

lemma bell {D : Hy (Dial × V 3 → ℂ)}
    (ha : a m.t = 1) (hd : Ev (ContDiffAt ℝ ∞ D ((s.ink m).move 0)))
    (hb : ‖sp ((s.ink m).move 0).2‖ ^ 4 *
      jnorm 4 (Scene.rem (s.edge m) (s.b m) (up ∘ χ) D) ((s.ink m).move 0) ≺ 1) :
    Bell m.ε (s.impact m) ((s.ink m).kernel D) (m.c.spark / 6) := by
  have hj : 4 ≤ mid k d := (by decide : 4 ≤ 5).trans h.mid_five
  have hi := h.ink.of_le hj
  have hx := (h.chime_rich hc).of_le hj
  have hn := hi.near (.const _)
  have hm : Mild m.ε (Scene.rem (s.edge m) (s.b m) (up ∘ χ) D) ((s.ink m).move 0) := by
    refine Mild.intro ?_ (((h.offset_bound.pow _).mul (by rfl)).trans_strict hb)
    filter_upwards [hd, (hx hn).cd, h.offset_ne] with i hd' hc' hz
    rw [funext (s.rem_eq m χ D)]
    have hl := pipe (pipe (contDiffAt_snd (p := (s.ink m).move 0) (n := ∞))
      toComplex.contDiff.contDiffAt) (cd_logr (complex_ne hz))
    exact (hd'.sub (hl.smul hc')).of_le (by decide)
  refine ⟨_, hi.kernel hx (.const _), h.chime_limit hc ha, ?_⟩
  have hv := Mild.smul (hi.cost.rich (.const _))
    ((hm.pull (hi.move.rich (.const _))).map Complex.reCLM)
  refine hv.congr (.of_forall (Eventually.of_forall fun z ↦ ?_))
  dsimp only [Ink.kernel, Complex.reCLM_apply]
  rw [s.rem_eq m χ D, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul]
  rw [smul_eq_mul, mul_sub, mul_assoc, mul_comm _ (logr _)]
  rfl

end Tuned

lemma Tuned.contact [Shard.API] [Fan.API] (h : s.Tuned m k d) :
    ∃ I ∈ 𝓝 m.t, ∀ a, Test I a → a m.t = 1 → s.Ringing m a := by
  obtain ⟨J, _, hj, hx⟩ := h.touch
  obtain ⟨A, hg, hl, ht⟩ := ((h.sound.patches_good (Ico_subset_Icc_self h.on)).and
    (h.along.and hx)).exists
  obtain ⟨B, ho, hp, _, U, hu, hv, _, hs⟩ := Shard.API.contact hg hl ht
  have hB : B ∈ 𝓝 0 := ho.mem_nhds hp
  obtain ⟨I, hI, hw⟩ := h.sound.prepare h.on 0 (hu.mem_nhds hv)
  refine ⟨I, hI, ?_⟩
  intro a ha he
  obtain ⟨χ, hc⟩ := hw a ha
  obtain ⟨D, hy, hd, hb⟩ := hs (up ∘ χ) hc.tame hc.supp
  have hi := h.ink.of_le k_mid
  have hr : Ev (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ D ((s.ink m).move z)) := by
    filter_upwards [hd, h.offset_ne, hi.move.cd (.const _)] with i hd' hz hm
    have hopen : IsOpen (B ×ˢ {y : V 3 | sp y ≠ 0}) :=
      ho.prod (isOpen_ne_fun (spCLM 2).continuous continuous_const)
    have hmem : (s.ink m).move 0 ∈ B ×ˢ {y | sp y ≠ 0} := ⟨hp, hz⟩
    filter_upwards [hm.continuousAt.eventually (hopen.mem_nhds hmem)] with z hz'
    exact hd'.contDiffAt (hopen.mem_nhds hz')
  refine ⟨_, h.bell hc he (hr.mono fun hx ↦ hx.self_of_nhds) ?_, ?_⟩
  · have hn : Near (𝓝 0) ((s.ink m).move 0).2 := (hi.near (.const _)).snd
    have hl := (hn.map_nhds (spCLM 2).continuous.continuousAt).norm
    rw [map_zero, norm_zero] at hl
    exact (hb 0 (.of_forall hp) ((s.ink m).move 0).2
      (h.offset_ne.and (.of_forall hj)) (finite_of_near hn.norm) 4
      ((by decide : 4 ≤ 5).trans h.sound.high_k)).2 (by decide) (near_zero_iff.mp hl)
  · filter_upwards [hr, (hc.use_density hi hB hy).germ (.const _)] with i hc' hv
    filter_upwards [hc', hv] with z hz hf
    exact sound_of_clip h.on.2 (hf hz)

end Stage

/-! ## Vertex piece -/

lemma mask_test {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {f : V 4 → Ten ℝ} {U} (hf : Test U f) : Test U (mask a f) :=
  hf.smul_left (ha.comp (contDiff_apply ℝ ℝ 0))

def shutter (δ r : ℝ) := Real.smoothTransition (r/δ - 1)

open Real.smoothTransition

lemma shutter_cont (δ : ℝ) : Continuous (shutter δ) :=
  (Real.smoothTransition.contDiff (n := 0)).continuous.comp
    ((continuous_id.div_const δ).sub (continuous_const (y := 1)))

lemma shutter_zero {δ r : ℝ} (hd : 0 < δ) (hr : r ≤ 0) : shutter δ r = 0 :=
  zero_of_nonpos (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg hr hd.le).trans zero_le_one))

lemma shutter_le (δ r : ℝ) : ‖shutter δ r‖ ≤ 1 :=
  (Real.norm_of_nonneg (nonneg _)).trans_le (le_one _)

lemma shutter_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ ↦ shutter δ r) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with δ hd
  exact (one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hd.1]; linarith [hd.2])).symm

namespace Tip

def sample (F : Fan) (q : V 4 → ℝ) (l : V 3) (r : ℝ) := q (tx (F.stop l - r) l)

def partialK (F : Fan) (q : V 4 → ℝ) (δ : ℝ) (l : V 3) :=
  ∫ r in Icc (0:ℝ) 2, sample F q l r * shutter δ r

def fullK (F : Fan) (q : V 4 → ℝ) (l : V 3) :=
  ∫ r in Icc (0:ℝ) 2, sample F q l r

variable {F : Fan} {q : V 4 → ℝ} {l : V 3} {δ : ℝ}

lemma cont (hs : ContDiffAt ℝ ∞ F.stop l) (hq : ContDiff ℝ ∞ q) :
    ContinuousAt (partialK F q δ) l := by
  have hc : ContDiff ℝ ∞ (shutter δ) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).sub contDiff_const)
  refine (contDiffAt_setIntegral_compact (n := ∞) isCompact_Icc ?_ (by decide)).continuousAt
  intro r _
  have hf := contDiffAt_fst (𝕜 := ℝ) (p := (l, r)) (n := ∞)
  have ht := ((pipe hf hs).sub contDiffAt_snd).prodMk hf
  exact (pipe (pipe ht (txCLE 3).contDiff.contDiffAt) hq.contDiffAt).mul
    (pipe contDiffAt_snd hc.contDiffAt)

lemma tends (hq : Continuous q) :
    Tendsto (fun δ ↦ partialK F q δ l) (𝓝[>] 0) (𝓝 (fullK F q l)) := by
  have ht : Continuous (fun r ↦ (F.stop l - r, l)) :=
    (continuous_const.sub continuous_id).prodMk continuous_const
  have hg : Continuous (sample F q l) := hq.comp ((txCLE 3).continuous.comp ht)
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun δ ↦
    (hg.mul (shutter_cont δ)).aestronglyMeasurable) ?_
    (hg.norm.continuousOn.integrableOn_compact isCompact_Icc) ?_
  · refine .of_forall fun δ ↦ .of_forall fun r ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (shutter_le ..)
  · rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simpa using (tendsto_const_nhds (x := sample F q l r)).mul (shutter_tendsto hr.1)

lemma all_time (hd : 0 < δ) (hv : ∀ t, 2 < F.stop l - t → q (tx t l) = 0) :
    (∫ t, q (tx t l) * shutter δ (F.stop l - t)) = partialK F q δ l := by
  rw [← integral_sub_left_eq_self _ _ (F.stop l)]
  simp only [sub_sub_cancel]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr ↦ ?_)).symm
  by_cases ht : r ≤ 2
  · rw [shutter_zero hd (le_of_not_ge (fun h ↦ hr ⟨h, ht⟩)), mul_zero]
  · rw [hv _ (by rw [sub_sub_cancel]; exact not_le.mp ht), zero_mul]

end Tip

lemma mask_support [Fan.API] {F : Fan} {a : ℝ → ℝ} {δ : ℝ}
    {f : V 4 → Ten ℝ} {L : Set (V 3)} {ψ : V 3 → ℝ}
    (hp : Test L ψ) (hf : Test univ f) (he : F.Push δ ψ f)
    (ha : Continuous a)
    {K : Set (V 4)} (hk : IsClosed K)
    (hu : ∀ y : V 4, sp y ∈ L → a (y 0) ≠ 0 → F.weight δ y ≠ 0 → F.x y ∈ K) :
    tsupport (mask a f) ⊆ K := by
  refine Fan.API.supp (mask_cd ha hf.cd.continuous) hk (fun b hb hz ↦ ?_)
  rw [push_mask ha he b hb]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun y ↦ ?_
  dsimp only
  by_cases h : ψ (sp y) = 0
  · simp [h]
  by_cases ht : a (y 0) = 0
  · simp [ht]
  by_cases hw : F.weight δ y = 0
  · simp [hw]
  rw [hz (hu y (hp.supp (subset_tsupport ψ h)) ht hw), Pi.zero_apply, dotProduct_zero, mul_zero]
  rfl

namespace Tip

variable [Fan.API]

structure Valid (F : Fan) (W : Fan.Tester) (a : ℝ → ℝ) (q : V 4 → ℝ)
    (L : Set (V 3)) (K : Set (V 4)) (D : V 4 → Ten ℝ) : Prop where
  mask : ContDiff ℝ ∞ a
  closed_K : IsClosed K
  cd_stop (l) : l ∈ L → ContDiffAt ℝ ∞ F.stop l
  test : Test univ q
  cont : Continuous D
  density (f) : Test K f → W f = ∫ x, f x ⬝ᵥ D x
  cover (y : V 4) : sp y ∈ L → a (y 0) ≠ 0 → F.x y ∈ K ∧ F.stop (sp y) - y 0 ≤ 2
  value (y : V 4) : sp y ∈ L → q y = a (y 0) * (F.base y ⬝ᵥ D (F.x y))

lemma Valid.fit {F : Fan} {W : Fan.Tester} {a : ℝ → ℝ} {q : V 4 → ℝ}
    {L : Set (V 3)} {K : Set (V 4)} {D : V 4 → Ten ℝ}
    (h : Valid F W a q L K D) {δ : ℝ} (hd : 0 < δ) (ho : IsOpen L) {l : V 3} (hl : l ∈ L) :
    F.Fit (piece W a) δ l (partialK F q δ l) := by
  refine ⟨L, ho, hl, _, rfl,
    fun v hv ↦ (Tip.cont (h.cd_stop v hv) h.test.cd).continuousWithinAt, ?_⟩
  intro ψ f hp hf he
  have hm := mask_test h.mask hf
  have hs := mask_support hp hf he h.mask.continuous h.closed_K
    (fun y hy ha _ ↦ (h.cover y hy ha).1)
  refine (h.density _ ⟨hm.cd, hm.compact, hs⟩).trans ?_
  rw [push_mask h.mask.continuous he D h.cont]
  let g := fun y : V 4 ↦ ψ (sp y) * shutter δ (F.stop (sp y) - y 0)
  have hg : Continuous g := by
    refine continuous_on_support ((tsupport_smul_subset_left (fun y : V 4 ↦ ψ (sp y))
      (fun y ↦ shutter δ (F.stop (sp y) - y 0))).trans
      (tsupport_comp_subset_preimage ψ (spCLM 3).continuous)) ?_
    intro y hy
    have hu := (h.cd_stop _ (hp.supp hy)).continuousAt
    have hc := (spCLM 3).continuous.continuousAt (x := y)
    exact (hp.cd.continuous.continuousAt.comp hc).mul ((shutter_cont δ).continuousAt.comp
      ((hu.comp hc).sub (continuous_apply 0).continuousAt))
  have hi := integral_smul_ok (μ := volume) h.test.compact h.test.cd.continuous
    (fun _ _ ↦ hg.continuousAt)
  rw [show (fun y ↦ ψ (sp y) * ((a (y 0) • F.weight δ y) ⬝ᵥ D (F.x y))) =
    fun y ↦ q y • g y by
      funext y
      unfold g
      by_cases hz : ψ (sp y) = 0
      · rw [hz, zero_mul, zero_mul, smul_zero]
      rw [h.value y (hp.supp (subset_tsupport ψ hz)), Fan.weight, smul_dotProduct,
        smul_dotProduct, shutter]
      simp only [smul_eq_mul]; ac_rfl,
    integral_tx_right hi]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [g, sp_tx, tx_zero, mul_comm (ψ u), smul_eq_mul, ← mul_assoc, integral_mul_const]
  by_cases hz : ψ u = 0
  · rw [hz, mul_zero, mul_zero]
  rw [all_time hd]
  intro t ht
  have hu : sp (tx t u) ∈ L := by rw [sp_tx]; exact hp.supp (subset_tsupport ψ hz)
  rw [h.value (tx t u) hu]
  have ha : a (tx t u 0) = 0 := by
    by_contra hn
    have hl' := (h.cover (tx t u) hu hn).2
    rw [sp_tx, tx_zero] at hl'
    exact ht.not_ge hl'
  rw [ha, zero_mul]

end Tip

def down : Ten ℂ →L[ℝ] Ten ℝ :=
  ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp (ContinuousLinearMap.proj i)

lemma down_pair (v : Ten ℂ) (f : Ten ℝ) : (v ⬝ᵥ up f).re = f ⬝ᵥ down v := by
  rw [dotProduct_comm]
  simp only [dotProduct, up_apply, Complex.re_sum, Complex.re_ofReal_mul]
  rfl

lemma real_density {w : (V 4 → Ten ℂ) → ℂ} {F G : V 4 → Ten ℂ} {K : Set (V 4)}
    (hh : ∀ f, Test K f → w f = ∫ x, F x ⬝ᵥ f x)
    (he : EqOn G F K) (hg : Continuous G) {f : V 4 → Ten ℝ} (hf : Test K f) :
    (w (up ∘ f)).re = ∫ x, f x ⬝ᵥ down (G x) := by
  have hu : Test K (up ∘ f) :=
    ⟨up.contDiff.comp hf.cd, hf.compact.comp_left (map_zero up),
      (tsupport_comp_subset (map_zero up) _).trans hf.supp⟩
  have hi : Integrable (fun x ↦ G x ⬝ᵥ up (f x)) := by
    refine (hg.dotProduct hu.cd.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hu.compact ?_)
    intro x hx
    exact subset_tsupport _ (fun hn ↦ hx (by dsimp only; rw [hn, dotProduct_zero]))
  rw [hh _ hu, show (fun x ↦ F x ⬝ᵥ (up ∘ f) x) = (fun x ↦ G x ⬝ᵥ up (f x)) from ?_]
  · exact (integral_re hi).symm.trans (integral_congr_ae (.of_forall fun x ↦ down_pair _ _))
  · funext x
    simp only [Function.comp_apply]
    by_cases hz : f x = 0
    · simp [hz]
    rw [he (hf.supp (subset_tsupport f hz))]

section

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ}

lemma Coat.slices {U : Set (E × F)} {f : Hy (E × F → G)} (h : Coat k U f) :
    Ev (∀ x, Test univ (fun y ↦ f (x, y))) := by
  obtain ⟨K, hk, _, hs⟩ := h.compact
  filter_upwards [h.cd, hs] with _ hc hs' x
  refine ⟨hc.comp (f := fun y ↦ (x, y)) (contDiff_const.prodMk contDiff_id),
    HasCompactSupport.of_support_subset_isCompact (hk.image continuous_snd) ?_,
    subset_univ _⟩
  exact fun y hy ↦ ⟨(x, y), hs' (subset_tsupport f hy), rfl⟩

lemma Coat.bound {U : Set E} {f : Hy (E → F)} (h : Coat k U f) :
    ∃ C : ℝ, Ev (∀ x, ‖f x‖ ≤ C) := by
  obtain ⟨C, _, he⟩ := uniformizeBound (fun _ ↦ True) (fun x ↦ ‖f x‖) (fun _ ↦ 1)
    (fun x _ ↦ (h.fresh x).val)
  exact ⟨C, by simpa using he⟩

end

namespace Stage

variable {s : Stage} {k d : ℕ} {δ : Hy ℝ} {a : ℝ → ℝ}
    {q : Hy (Dial × V 4 → ℝ)}

namespace Sound
open SmoothBranching.Extensions

variable (h : s.Sound k d)
include h

open Tip

lemma full_rich (hq : Coat k univ q) :
    Rich k (fun z ↦ fullK (s.f z.1) (fun y ↦ q (z.1, y)) z.2) (0 : Dial × V 3) := by
  have he := h.stop.of_le (k_mid.trans mid_high)
  let p : Hy ((Dial × V 3) × ℝ → ℝ) :=
    fun z ↦ sample (s.f z.1.1) (fun y ↦ q (z.1.1, y)) z.1.2 z.2
  refine Rich.setIntegral (u := p) isCompact_Icc (fun r _ ↦ ?_)
  have hz := Strong.id (k := k) (x := ((0 : Dial × V 3), r))
  have ht := ((hz.fst.post he).sub hz.snd).pair hz.fst.snd
  exact (hz.fst.fst.pair (ht.clm (txCLE 3).toContinuousLinearMap)).pull (hq.rich _)

lemma tip [Fan.API] (hδ : Ev (0 < δ)) (hq : Coat k univ q)
    (hv : Cloud (0 : Dial × V 3) (fun z ↦
      ∃ L, IsOpen L ∧ z.2 ∈ L ∧ ∃ K D,
        Valid (s.f z.1) (s.W z.1) a (fun y ↦ q (z.1, y)) L K D)) :
    s.Resolved k δ a := by
  refine ⟨⟨_, h.full_rich hq, fun z hz ↦ (hv hz).mono ?_⟩, ?_⟩
  · rintro _ ⟨_, ho, hl, _, _, hh⟩
    refine ⟨_, tends hh.test.cd.continuous, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ hd
    exact hh.fit hd ho hl
  · intro z hz
    refine ⟨partialK (s.f z.1) (fun y ↦ q (z.1, y)) δ z.2, ?_, ?_⟩
    · obtain ⟨C, hc⟩ := hq.bound
      refine bound_one_iff.mpr ⟨C * volume.real (Icc (0:ℝ) 2), hc.mono ?_⟩
      intro _ hi
      rw [← Real.norm_eq_abs, partialK]
      refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top (fun r _ ↦ ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (shutter_le δ r)).trans (hi _)
    · filter_upwards [hδ, hv hz] with _ hd hv'
      obtain ⟨_, ho, hl, _, _, hh⟩ := hv'
      exact hh.fit hd ho hl

lemma real_patch [Shard.API] (hm : s.Miss s.stop) :
    ∃ K ∈ 𝓝 (s.place s.stop), IsClosed K ∧
      ∃ D : Hy (Dial × V 4 → Ten ℝ), Rich k D (0, s.place s.stop) ∧
        Cloud 0 (fun θ ↦ Continuous (fun x ↦ D (θ, x)) ∧
          ∀ f, Test K f → s.W θ f = ∫ x, f x ⬝ᵥ D (θ, x)) := by
  have ht := right_mem_Icc.mpr h.e_lt.le
  obtain ⟨A, hg, hc⟩ := ((h.patches_good ht).and (h.clear ht hm)).exists
  obtain ⟨B, ho, hp, _, U, hu, hv, _, F, hF, he⟩ := Shard.API.vertex hg h.vertex hc
  have hB : B ∈ 𝓝 0 := ho.mem_nhds hp
  have hU : U ∈ 𝓝 (s.place s.stop) := hu.mem_nhds hv
  obtain ⟨G, hG, heq⟩ := (rich_of_tame hF (prod_mem_nhds hB hU)).coat univ_mem
  obtain ⟨_, hn, hh⟩ := heq.patch
  obtain ⟨_, ha, _, hw, hs⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨K, hk, hcl, hkv⟩ := exists_mem_nhds_isClosed_subset (inter_mem hw hU)
  refine ⟨K, hk, hcl, down ∘ G, (hG.rich _).map down, ?_⟩
  intro θ hθ
  filter_upwards [he, hh, hθ.mem ha, hθ.mem hB, hG.slices] with i hi hh' ha' hb hg'
  refine ⟨down.continuous.comp (hg' θ).cd.continuous, ?_⟩
  intro f hf
  exact real_density (F := fun x ↦ F (θ, x)) (w := s.w θ)
    (fun g hg ↦ hi _ hb g (hg.mono (hkv.trans inter_subset_right)))
    (fun x hx ↦ hh' _ (hs ⟨ha', (hkv hx).1⟩)) (hg' θ).cd.continuous hf

lemma tip_resolved [Shard.API] [Fan.API] (hm : s.Miss s.stop) (hδ : Ev (0 < δ)) :
    ∃ I ∈ 𝓝 s.stop, ∀ a, Test I a → s.Resolved k δ a := by
  obtain ⟨K, hk, hcl, D, hr, hd⟩ := h.real_patch hm
  have ht := right_mem_Icc.mpr h.e_lt.le
  have hx := h.x _ ht
  have hj : k ≤ high k d := k_mid.trans mid_high
  have hp := ((h.base ht).of_le hj).pair
    ((Strong.id.fst.pair (hx.of_le hj)).pull hr)
  obtain ⟨w, hw, he⟩ :=
    (hp.post (contDiff_fst.dotProduct contDiff_snd)).coat univ_mem
  have hz : Cloud (0, axis s.stop) (fun z : Dial × V 4 ↦
      ContDiffAt ℝ ∞ (s.f z.1).stop (sp z.2) ∧
      (((s.f z.1).x z.2) ∈ K ∧ (s.f z.1).stop (sp z.2) - z.2 0 ≤ 2) ∧
      w z = (s.f z.1).base z.2 ⬝ᵥ D (z.1, (s.f z.1).x z.2)) := by
    intro z hz
    have hl : Near (𝓝 0) (sp z.2) := by
      have hn : Near (𝓝 (sp (axis s.stop))) (sp z.2) :=
        hz.snd.map_nhds (spCLM 3).continuous.continuousAt
      rwa [axis, sp_tx] at hn
    have he' : (s.f₀ 0).stop (sp (axis s.stop)) - axis s.stop 0 = 0 := by
      rw [axis, sp_tx, tx_zero, Stage.stop, sub_self]
    filter_upwards [h.stop.cd (hz.fst.prodMk hl), (hx.near hz).mem hk,
      (h.age.nears hz he').mem (ge_mem_nhds zero_lt_two), he hz] with i hs hu ht he
    exact ⟨Tuned.slice hs, ⟨hu, ht⟩, he⟩
  obtain ⟨I, hI, L, ho, hp, hi⟩ := box hz
  refine ⟨I, hI, ?_⟩
  intro a ha
  have hm : ContDiff ℝ ∞ (fun z : Dial × V 4 ↦ a (z.2 0)) :=
    ha.cd.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)
  have hq := hw.smul hm
  refine h.tip hδ hq ?_
  intro z hn
  filter_upwards [hn.snd.mem (ho.mem_nhds hp), hi hn.fst, hd hn.fst, hq.slices]
    with i hl hh hd' hu
  refine ⟨L, ho, hl, K, fun x ↦ D (z.1, x),
    ha.cd, hcl, ?_, hu _, hd'.1, hd'.2, ?_, ?_⟩
  · intro l hl
    have hc := (hh (tx s.stop l) (mem_of_mem_nhds hI) (by rwa [sp_tx])).1
    rwa [sp_tx] at hc
  · exact fun y hy hn ↦ (hh y (ha.supp (subset_tsupport a hn)) hy).2.1
  · intro y hy
    change a (y 0) * w (z.1, y) = _
    by_cases ht : a (y 0) = 0
    · rw [ht, zero_mul, zero_mul]
    rw [(hh y (ha.supp (subset_tsupport a ht)) hy).2.2]

end Sound

end Stage

/-! ## Piece gluing -/

section

variable {F : Fan} {W : Fan.Tester} {l : V 3} {δ v w : ℝ} {a b : ℝ → ℝ}

lemma piece_one : piece W 1 = W := by unfold piece mask Function.comp; simp

lemma fit_add (hw : Fan.Linear W)
    (ha : F.Fit (piece W a) δ l v) (hb : F.Fit (piece W b) δ l w) :
    F.Fit (piece W (a + b)) δ l (v + w) := by
  obtain ⟨A, ho, hl, K, rfl, hk, hf⟩ := ha
  obtain ⟨B, ho', hl', K', rfl, hk', hf'⟩ := hb
  refine ⟨A ∩ B, ho.inter ho', ⟨hl, hl'⟩, K + K', rfl,
    (hk.mono inter_subset_left).add (hk'.mono inter_subset_right), ?_⟩
  intro ψ f hp h he
  have ha := hp.mono inter_subset_left
  have hb := hp.mono inter_subset_right
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integral_test_ok ho ha hk) (integral_test_ok ho' hb hk'),
    ← hf ha h he, ← hf' hb h he]
  have hm : mask (a + b) f = (1:ℝ) • mask a f + mask b f := by
    rw [one_smul]
    funext x
    exact add_smul (a (x 0)) (b (x 0)) (f x)
  simp only [piece, Function.comp_apply, hm]
  rw [hw, one_mul]

lemma probe_add (hw : Fan.Linear W)
    (ha : F.Probe (piece W a) l v) (hb : F.Probe (piece W b) l w) :
    F.Probe (piece W (a + b)) l (v + w) := by
  obtain ⟨_, ht, he⟩ := ha
  obtain ⟨_, ht', he'⟩ := hb
  exact ⟨_, ht.add ht', (he.and he').mono fun _ hi ↦ fit_add hw hi.1 hi.2⟩

lemma covered {y : V 4} (hf : F.lo < F.hi) (hd : 0 < δ) (hw : F.weight δ y ≠ 0) : F.cover y := by
  refine ⟨le_of_not_gt fun ht ↦ hw ?_, le_of_not_gt fun ht ↦ hw ?_⟩
  · have hr : F.ramp (y 0) = 0 :=
      zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (sub_nonneg.mpr hf.le))
    rw [Fan.weight, Fan.base, hr, zero_smul, smul_zero]
  · change shutter δ (F.stop (sp y) - y 0) • F.base y = 0
    rw [shutter_zero hd (sub_nonpos.mpr ht.le), zero_smul]

lemma fit_zero [Fan.API] (hw : Fan.Linear W) (ha : Continuous a) (hd : 0 < δ)
    (hf : F.lo < F.hi) (hz : ∀ᶠ u in 𝓝 l, ∀ t ∈ Icc F.lo (F.stop u), a t = 0) :
    F.Fit (piece W a) δ l 0 := by
  have hn : W 0 = 0 := by simpa using hw 1 0 0
  obtain ⟨L, hs, ho, hl⟩ := mem_nhds_iff.mp hz
  refine ⟨L, ho, hl, fun _ ↦ 0, rfl, continuousOn_const, ?_⟩
  intro ψ f hp ht he
  have hm := mask_support hp ht he ha isClosed_empty
    (fun y hy hv hne ↦ (hv (hs hy _ (covered hf hd hne))).elim)
  have hu : mask a f = 0 := funext fun _ ↦ of_not_not fun hv ↦
    hm (subset_tsupport _ hv)
  simp [piece, hu, hn]

end

lemma compact_segment {a b : ℝ} {u v t : Hy ℝ}
    (hu : Near (𝓝 a) u) (hv : Near (𝓝 b) v) (ht : Ev (t ∈ Icc u v)) :
    ∃ x ∈ Icc a b, Near (𝓝 x) t := by
  obtain ⟨l, hl⟩ := exists_lt a
  obtain ⟨r, hr⟩ := exists_gt b
  have hn : Ev (t ∈ Icc l r) := by
    filter_upwards [hu.mem (le_mem_nhds hl), hv.mem (ge_mem_nhds hr), ht] with _ h₁ h₂ hi
    exact ⟨le_trans h₁ hi.1, hi.2.trans h₂⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_near hn
  exact ⟨x, ⟨hu.le hx ht.left, hx.le hv ht.right⟩, hx⟩

namespace Stage

variable {s : Stage} {k d : ℕ} {δ : Hy ℝ} {a b : ℝ → ℝ} {m : Mark}

lemma Resolved.add (ha : s.Resolved k δ a) (hb : s.Resolved k δ b) (h : s.Sound k d) :
    s.Resolved k δ (a + b) := by
  obtain ⟨_, hc, he⟩ := ha.regular
  obtain ⟨_, hc', he'⟩ := hb.regular
  refine ⟨⟨_, hc.add hc', ?_⟩, ?_⟩
  · intro z hz
    filter_upwards [h.linear hz.fst, he hz, he' hz] with _ hw hu hv
    exact probe_add hw hu hv
  · intro z hz
    obtain ⟨v, hv, ht⟩ := ha.clip z hz
    obtain ⟨w, hw, ht'⟩ := hb.clip z hz
    refine ⟨_, hv.add hw, ?_⟩
    filter_upwards [h.linear hz.fst, ht, ht'] using fun _ ↦ fit_add

lemma Ringing.add (ha : s.Ringing m a) (hb : s.Resolved k δ b) (h : s.Tuned m k d) :
    s.Ringing m (a + b) := by
  obtain ⟨_, hr, he⟩ := ha
  obtain ⟨_, hc, he'⟩ := hb.regular
  have hj : 4 ≤ k := (by decide : 4 ≤ 5).trans h.sound.high_k
  refine ⟨_, hr.add (Mild.of_fresh h.little ((hc.of_le hj) (.const _))), ?_⟩
  filter_upwards [h.sound.linear.germ (.const _), he, he'.germ (.const _)]
    with i hw hu hv
  filter_upwards [continuousAt_fst.eventually hw, hu, hv] with z hw' hu' hv'
  exact probe_add hw' hu' hv'

namespace Sound

variable [Fan.API] (h : s.Sound k d) (hδ : Ev (0 < δ))
include h hδ

lemma silent (ha : Continuous a) (hz : ∀ t ∈ Icc (s.f₀ 0).lo s.stop, t ∉ tsupport a) :
    s.Resolved k δ a := by
  have hz' : Cloud (0 : Dial × V 3) (fun z ↦
      ∀ t ∈ Icc (s.f z.1).lo ((s.f z.1).stop z.2), a t = 0) := by
    intro z hn
    refine ev_forall.mpr fun t ↦ ev_imp.mpr fun ht ↦ ?_
    obtain ⟨x, hx, ht'⟩ := compact_segment (h.lo.near hn.fst) (h.stop.near hn) ht
    exact ht'.mem (notMem_tsupport_iff_eventuallyEq.mp (hz x hx))
  have he : Cloud (0 : Dial × V 3) (fun z ↦ ∀ ε, 0 < ε → s.Clipped a ε z 0) := by
    intro z hn
    filter_upwards [hz'.germ hn, h.linear hn.fst,
      (h.lo.near hn.fst).eventually_lt (h.hi.near hn.fst) h.lt_hi] with i ht hw hl ε hε
    have hc : Tendsto (fun l ↦ (z.1, l)) (𝓝 z.2) (𝓝 z) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    exact fit_zero hw ha hε hl (hc.eventually ht)
  refine ⟨⟨_, (Strong.const (.const 0)).rich, ?_⟩,
    fun _ hn ↦ ⟨0, .const 0, ((he hn).and hδ).mono fun hi ↦ hi.1 _ hi.2⟩⟩
  exact fun _ hn ↦ (he hn).mono fun hi ↦
    ⟨_, tendsto_const_nhds,
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono hi⟩

variable [Shard.API]

/-- Successively remove from the mask's support pieces we can already handle. -/
lemma partition (ha : ContDiff ℝ ∞ a)
    (hm : ∀ t ∈ Icc (s.f₀ 0).lo s.stop, t ∈ tsupport a → s.Miss t) :
    s.Resolved k δ a := by
  let K := Icc (s.f₀ 0).lo s.stop ∩ tsupport a
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_tsupport _)
  let P (D : Set ℝ) : Prop :=
    ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      tsupport g ⊆ tsupport f \ D ∧ (s.Resolved k δ g → s.Resolved k δ f)
  suffices hK : P K by
    obtain ⟨g, hg, hs, hr⟩ := hK a ha
    exact hr (h.silent hδ hg.continuous (fun t ht hz ↦ (hs hz).2 ⟨ht, (hs hz).1⟩))
  refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact fun _ hf ↦ ⟨_, hf, by rw [sdiff_empty], id⟩
  · intro _ _ hs hp f hf
    obtain ⟨_, hg, hu, hr⟩ := hp f hf
    exact ⟨_, hg, hu.trans (sdiff_subset_sdiff_right hs), hr⟩
  · intro _ _ hs ht f hf
    obtain ⟨g, hg, hu, hr⟩ := hs f hf
    obtain ⟨_, hj, hv, hr'⟩ := ht g hg
    exact ⟨_, hj, fun _ hz ↦ ⟨(hu (hv hz).1).1,
      fun hw ↦ hw.elim (hu (hv hz).1).2 (hv hz).2⟩, hr ∘ hr'⟩
  · intro t ht
    have hv := hm t ht.1 ht.2
    obtain ⟨I, hi, hl⟩ : ∃ I ∈ 𝓝 t, ∀ b, Test I b → s.Resolved k δ b := by
      rcases ht.1.2.eq_or_lt with he | he
      · subst t; exact h.tip_resolved hv hδ
      exact h.arc ⟨h.lt_lo.trans_le ht.1.1, he⟩ hv hδ
    obtain ⟨b, hb, he⟩ := bump hi
    refine ⟨{y | b =ᶠ[𝓝 y] 1}, mem_nhdsWithin_of_mem_nhds
      (eventually_eventually_nhds.mpr he), ?_⟩
    intro f hf
    have hu := hb.smul_left hf
    refine ⟨f - f • b, hf.sub hu.cd, ?_, ?_⟩
    · intro y hy
      refine ⟨(tsupport_sub f (f • b) hy).elim id
        (fun hz ↦ tsupport_smul_subset_left _ _ hz), ?_⟩
      intro hz
      have hy' : f - f • b =ᶠ[𝓝 y] 0 := by
        filter_upwards [show b =ᶠ[𝓝 y] 1 from hz] with z hz
        change f z - f z * b z = 0
        rw [hz, Pi.one_apply, mul_one, sub_self]
      exact notMem_tsupport_iff_eventuallyEq.mpr hy' hy
    · intro hq
      rw [← sub_add_cancel f (f • b)]
      exact hq.add (hl _ hu) h

lemma whole (hc : s.Clean) : s.Resolved k δ 1 :=
  h.partition hδ contDiff_const fun t ht _ ↦ hc t ht

omit hδ in
lemma bounded_at (hc : s.Clean) (z : Hy (Dial × V 3)) (hz : Near (𝓝 0) z) :
    ∃ n : ℕ, Ev ((s.f z.1).Bounded (s.W z.1) z.2 (n+1)) := by
  refine uniformize (fun n δ ↦ 0 < δ → ∃ v, (s.f z.1).Fit (s.W z.1) δ z.2 v ∧ |v| ≤ n + 1)
    ?_ ?_
  · exact .of_forall (fun _ _ _ hmn hh hd ↦
      let ⟨v, hv, hb⟩ := hh hd
      ⟨v, hv, hb.trans (by gcongr)⟩)
  · intro δ
    by_cases hd : Ev (0 < δ)
    · obtain ⟨v, hb, he⟩ := (h.whole hd hc).clip z hz
      obtain ⟨C, hv⟩ := bound_one_iff.mp hb
      obtain ⟨n, hn⟩ := exists_nat_gt C
      refine ⟨n, ?_⟩
      filter_upwards [he, hv] with i he hv _
      rw [Clipped, piece_one] at he
      exact ⟨v, he, hv.trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))⟩
    · exact ⟨0, (ev_not.mpr hd).mono fun hi hv ↦ (hi hv).elim⟩

end Sound

variable [Fan.API] [Shard.API]

/-- Regular kernel on a clean slab. -/
theorem Sound.heard (h : s.Sound k d) (hc : s.Clean) : s.Heard k := by
  obtain ⟨n, _, hs, hb⟩ := uniformize_near
    (fun n (z : Dial × V 3) ↦ (s.f z.1).Bounded (s.W z.1) z.2 (n+1))
    (.of_forall (fun _ _ _ hmn hh δ hd ↦
      let ⟨v, hv, he⟩ := hh δ hd
      ⟨v, hv, he.trans (by gcongr)⟩))
    (h.bounded_at hc)
  obtain ⟨K, hk, he⟩ := (h.whole (δ := 1) (.of_forall zero_lt_one) hc).regular
  refine ⟨K, hk, n+1, by positivity, ?_⟩
  intro z hz
  filter_upwards [he hz, hz.mem hs, hb] with i hi hz hb
  rw [Sounding, piece_one] at hi
  exact ⟨hi, hb _ hz⟩

/-- Detuned contact on the slab, with its amplified fourth angular derivative. -/
theorem Tuned.amplified (h : s.Tuned m k d) : s.Amplified m := by
  obtain ⟨I, hi, hr⟩ := h.contact
  obtain ⟨a, ha, he⟩ := bump hi
  have hx : m.t ∉ tsupport (1 - a) :=
    notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [he] with t ht
      rw [Pi.sub_apply, ht, sub_self, Pi.zero_apply])
  have hp : s.Resolved k 1 (1 - a) :=
    h.sound.partition (.of_forall zero_lt_one) (contDiff_const.sub ha.cd)
      fun t ht hs ↦ h.mark.only t ht (fun htm ↦ hx (htm ▸ hs))
  have hh := (hr a ha he.self_of_nhds).add hp h
  rw [add_sub_cancel] at hh
  obtain ⟨K, hb, hv⟩ := hh
  exact ⟨K, by simpa only [Sounding, piece_one] using hv, h.ring hb⟩

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
