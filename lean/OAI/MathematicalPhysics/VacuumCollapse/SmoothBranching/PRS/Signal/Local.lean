module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local calculus for kernel asymptotics

Throughout the kernel argument of PRS III.D, we work with hyper-real families at real base
points. Some local combinators:

* `Rich` objects are smooth and satisfy uniform bounds (through a specified finite order).
* `Strong` additionally requests smooth convergence to a reference function.

Both are properties of a germ at the specified base point. We include local inversion
and secant (divided difference, via integration) lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions

open _root_.Filter _root_.Set Topology MeasureTheory Metric Ultra
open scoped _root_.ContDiff FastInstances FastInstances.Normed

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

section

variable {X : Type} [TopologicalSpace X] {x : X} {p q : Hy (X → Prop)}

/-- A condition holds throughout a monad. -/
def Cloud (x : X) (p : Hy (X → Prop)) : Prop :=
  ∀ ⦃y : Hy X⦄, Near (𝓝 x) y → Ev (p y)

lemma Cloud.and (hp : Cloud x p) (hq : Cloud x q) : Cloud x (fun y ↦ p y ∧ q y) :=
  fun _ hy ↦ (hp hy).and (hq hy)

variable [FirstCountableTopology X]

lemma cloud_iff : Cloud x p ↔ ∀ᶠ z in uf ×ˢ 𝓝 x, @p z.1 z.2 :=
  (eventually_prod_near p).symm

lemma Cloud.patch (hp : Cloud x p) :
    ∃ s ∈ 𝓝 x, Ev (∀ y ∈ s, p y) := exists_set_of_near p hp

lemma Cloud.eventually (hp : Cloud x p) : ∀ᶠ z in 𝓝 x, Cloud z p := by
  obtain ⟨s, hs, h⟩ := hp.patch
  exact (eventually_eventually_nhds.mpr hs).mono fun z hz y hy ↦
    (hy.mem hz).mp (h.all y)

lemma Cloud.germ (hp : Cloud x p) :
    Cloud x (fun y ↦ ∀ᶠ z in 𝓝 y, p z) :=
  cloud_iff.mpr (cloud_iff.mp hp).eventually_snd

lemma cloud_const {q : X → Prop} : Cloud x q ↔ ∀ᶠ y in 𝓝 x, q y :=
  eventually_iff_near.symm

end

/-- Finite jets converge locally; actual members are locally smooth. -/
structure Strong (k : ℕ) (f : Hy (E → F)) (f₀ : E → F) (x : E) : Prop where
  tends : ∀ᶠ y in 𝓝 x, TendsCAt k uf @f f₀ y
  cd : Cloud x (fun y ↦ ContDiffAt ℝ ∞ f y)

variable {j k : ℕ} {f g : Hy (E → F)} {f₀ g₀ : E → F} {x : E} {y : Hy E}

lemma cast_inf (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)

namespace Strong

lemma eventually (h : Strong k f f₀ x) : ∀ᶠ z in 𝓝 x, Strong k f f₀ z := by
  filter_upwards [eventually_eventually_nhds.mpr h.tends, h.cd.eventually] with z h₁ h₂
  exact ⟨h₁, h₂⟩

lemma tc (h : Strong k f f₀ x) : TendsCAt k uf @f f₀ x :=
  h.tends.self_of_nhds

lemma cd₀ (h : Strong k f f₀ x) : ContDiffAt ℝ k f₀ x := h.tc.contDiffAt

lemma near (h : Strong k f f₀ x) (hy : Near (𝓝 x) y) : Near (𝓝 (f₀ x)) (f y) :=
  h.tc.near hy

lemma of_le (h : Strong k f f₀ x) (hj : j ≤ k) : Strong j f f₀ x :=
  ⟨h.tends.mono fun _ h' ↦ h'.of_le (by exact_mod_cast hj), h.cd⟩

lemma congr (h : Strong k f f₀ x) (he : Cloud x (fun y ↦ g y = f y)) (he₀ : g₀ =ᶠ[𝓝 x] f₀) :
    Strong k g g₀ x := by
  refine ⟨?_, fun _ hy ↦ ?_⟩
  · filter_upwards [h.tends, he.eventually, he₀.symm.eventuallyEq_nhds] with z ht h₁ h₂
    exact ht.congr ((cloud_iff.mp h₁).mono fun _ h' ↦ h'.symm) h₂
  · filter_upwards [h.cd hy, he.germ hy] with i hi h'
    exact hi.congr_of_eventuallyEq h'

lemma const {v : Hy F} {v₀ : F} (hv : Near (𝓝 v₀) v) :
    Strong k (fun _ ↦ v) (fun _ ↦ v₀) x :=
  ⟨Eventually.of_forall fun _ ↦ tendsCAt_const hv,
    fun _ _ ↦ .of_forall (fun [_] ↦ contDiffAt_const)⟩

lemma fixed (hv : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f₀ z) : Strong k f₀ f₀ x :=
  ⟨hv.mono fun _ h ↦ (h.of_le (cast_inf k)).tendsCAt, cloud_const.mpr hv⟩

lemma fixed' (hv : ContDiff ℝ ∞ f₀) : Strong k f₀ f₀ x :=
  fixed (.of_forall fun _ ↦ hv.contDiffAt)

protected lemma id : Strong k (fun y ↦ y) (fun y ↦ y) x :=
  fixed' contDiff_id

lemma pair {u : Hy (E → G)} {u₀ : E → G} (hf : Strong k f f₀ x) (hu : Strong k u u₀ x) :
    Strong k (fun y ↦ (f y, u y)) (fun y ↦ (f₀ y, u₀ y)) x :=
  ⟨(hf.tends.and hu.tends).mono fun _ h ↦ h.1.prodMk h.2, fun _ hy ↦ by
    filter_upwards [hf.cd hy, hu.cd hy] with i h₁ h₂
    exact h₁.prodMk h₂⟩

@[elab_without_expected_type]
lemma post {u : Hy (F → G)} {u₀ : F → G} (hf : Strong k f f₀ x) (hu : Strong k u u₀ (f₀ x)) :
    Strong k (fun y ↦ u (f y)) (fun y ↦ u₀ (f₀ y)) x :=
  ⟨(hf.tends.and (hf.cd₀.continuousAt.eventually hu.tends)).mono fun _ h ↦ h.1.andThen h.2,
    fun y hy ↦ by
      filter_upwards [hf.cd hy, hu.cd (hf.near hy)] with i h₁ h₂
      exact h₂.comp _ h₁⟩

@[elab_without_expected_type]
lemma post_fixed {u : F → G} (hf : Strong k f f₀ x) (hu : ContDiff ℝ ∞ u) :
    Strong k (fun y ↦ u (f y)) (fun y ↦ u (f₀ y)) x :=
  hf.post (fixed' hu)

lemma clm (hf : Strong k f f₀ x) (L : F →L[ℝ] G) :
    Strong k (fun y ↦ L (f y)) (fun y ↦ L (f₀ y)) x :=
  hf.post_fixed L.contDiff

lemma clm_apply {L : Hy (E → F →L[ℝ] G)} {L₀ : E → F →L[ℝ] G}
    (hL : Strong k L L₀ x) (hf : Strong k f f₀ x) :
    Strong k (fun y ↦ L y (f y)) (fun y ↦ L₀ y (f₀ y)) x :=
  (hL.pair hf).post_fixed (contDiff_fst.clm_apply contDiff_snd)

lemma smul {a : Hy (E → ℝ)} {a₀ : E → ℝ} (ha : Strong k a a₀ x) (hf : Strong k f f₀ x) :
    Strong k (fun y ↦ a y • f y) (fun y ↦ a₀ y • f₀ y) x :=
  (ha.pair hf).post_fixed (contDiff_fst.smul contDiff_snd)

lemma fst {u : Hy (E → F × G)} {u₀ : E → F × G} (h : Strong k u u₀ x) :
    Strong k (fun y ↦ (u y).1) (fun y ↦ (u₀ y).1) x := h.post_fixed contDiff_fst

lemma snd {u : Hy (E → F × G)} {u₀ : E → F × G} (h : Strong k u u₀ x) :
    Strong k (fun y ↦ (u y).2) (fun y ↦ (u₀ y).2) x := h.post_fixed contDiff_snd

lemma add (hf : Strong k f f₀ x) (hg : Strong k g g₀ x) :
    Strong k (fun y ↦ f y + g y) (fun y ↦ f₀ y + g₀ y) x :=
  (hf.pair hg).post_fixed (contDiff_fst.add contDiff_snd)

lemma sub (hf : Strong k f f₀ x) (hg : Strong k g g₀ x) :
    Strong k (fun y ↦ f y - g y) (fun y ↦ f₀ y - g₀ y) x :=
  (hf.pair hg).post_fixed (contDiff_fst.sub contDiff_snd)

lemma diff (h : Strong k f f₀ x) (hj : j+1 ≤ k) :
    Strong j (fderiv ℝ f) (fderiv ℝ f₀) x :=
  ⟨h.tends.mono fun _ h' ↦ h'.fderiv_right (by exact_mod_cast hj), fun _ hy ↦ by
    filter_upwards [h.cd hy] with i hi
    exact hi.fderiv_right (by simp)⟩

lemma diff₂ {u : Hy (E × F → G)} {u₀ : E × F → G} {v : E × F}
    (h : Strong k u u₀ v) (hj : j+1 ≤ k) :
    Strong j (fun p ↦ fderiv ℝ (fun z ↦ u (p.1, z)) p.2)
      (fun p ↦ fderiv ℝ (fun z ↦ u₀ (p.1, z)) p.2) v :=
  ⟨h.tends.mono fun _ h' ↦ h'.fderiv2 (by exact_mod_cast hj), fun _ hy ↦ by
    filter_upwards [h.cd hy] with i hi
    exact (hi.tendsCAt (l := uf) |>.fderiv2 (by simp)).contDiffAt⟩

end Strong

lemma finite_of_near {a : Hy ℝ} {b : ℝ} (h : Near (𝓝 b) a) : a ≲ 1 :=
  let ⟨C, _, h'⟩ := h.bounded
  bound_one_iff.mpr ⟨C, h'.mono fun hi ↦ hi.le⟩

structure Fresh (k : ℕ) (f : Hy (E → F)) (y : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ f y)
  bound : jnorm k f y ≲ 1

/-- Smooth with finite jets throughout a monad. -/
def Rich (k : ℕ) (f : Hy (E → F)) (x : E) : Prop :=
  ∀ ⦃y : Hy E⦄, Near (𝓝 x) y → Fresh k f y

lemma Strong.rich (h : Strong k f f₀ x) : Rich k f x :=
  fun _ hy ↦ ⟨h.cd hy, finite_of_near (h.tc.nearJet hy).jnorm⟩

namespace Fresh

lemma jet (h : Fresh k f y) : JetAt .base k 1 f y :=
  ⟨h.cd.mono (fun h' ↦ h'.of_le (cast_inf k)), Budget.bound_base.mpr h.bound⟩

lemma of_jet (hj : JetAt .base k 1 f y) (hc : Ev (ContDiffAt ℝ ∞ f y)) :
    Fresh k f y := ⟨hc, Budget.bound_base.mp hj.bound⟩

lemma val (h : Fresh k f y) : ‖f y‖ ≲ 1 := Budget.bound_base.mp h.jet.val

lemma of_le (h : Fresh k f y) (hj : j ≤ k) : Fresh j f y :=
  of_jet (h.jet.of_le (ev_const.mpr hj)) h.cd

lemma congr (h : Fresh k f y) (he : Ev (g =ᶠ[𝓝 y] f)) : Fresh k g y :=
  of_jet (h.jet.congr he) ((h.cd.and he).mono fun hi ↦ hi.1.congr_of_eventuallyEq hi.2)

lemma add (hf : Fresh k f y) (hg : Fresh k g y) :
    Fresh k (fun z ↦ f z + g z) y :=
  of_jet (hf.jet.add hg.jet) ((hf.cd.and hg.cd).mono fun hi ↦ hi.1.add hi.2)

lemma smul {a : Hy (E → ℝ)} (ha : Fresh k a y) (hf : Fresh k f y) :
    Fresh k (fun z ↦ a z • f z) y :=
  of_jet ((ha.jet.smul hf.jet (.const k)).mono (.const _))
    ((ha.cd.and hf.cd).mono fun hi ↦ hi.1.smul hi.2)

@[elab_without_expected_type]
lemma post {u : Hy (F → G)} (hf : Fresh k f y) (hu : Fresh k u (f y)) :
    Fresh k (fun z ↦ u (f z)) y :=
  of_jet (hf.jet.comp_left hu.jet (.const k)) ((hf.cd.and hu.cd).mono fun hi ↦ hi.2.comp _ hi.1)

lemma map (h : Fresh k f y) (L : F →L[ℝ] G) : Fresh k (fun z ↦ L (f z)) y :=
  of_jet (h.jet.map L) (h.cd.mono fun hi ↦ L.contDiff.comp_contDiffAt _ hi)

end Fresh

@[elab_without_expected_type]
lemma Strong.pull {u : Hy (F → G)} (hf : Strong k f f₀ x) (hu : Rich k u (f₀ x)) :
    Rich k (fun z ↦ u (f z)) x :=
  fun _ hy ↦ (hf.rich hy).post (hu (hf.near hy))

namespace Rich

lemma uniform (h : Rich k f x) :
    ∃ C : ℝ, Cloud x (fun z ↦ ContDiffAt ℝ ∞ f z ∧ jnorm k f z ≤ C) := by
  obtain ⟨n, s, hs, hb⟩ := uniformize_near (l := 𝓝 x)
    (fun n z ↦ jnorm k f z ≤ (n : ℝ))
    (.of_forall fun _ _ _ hmn hv ↦ hv.trans (by exact_mod_cast hmn))
    (fun y hy ↦ by
      obtain ⟨C, hc⟩ := bound_one_iff.mp (h hy).bound
      obtain ⟨n, hn⟩ := exists_nat_gt C
      exact ⟨n, hc.mono fun hi ↦ (le_abs_self _).trans (hi.trans hn.le)⟩)
  exact ⟨n, fun y hy ↦ (h hy).cd.and ((hy.mem hs).mp (hb.all y))⟩

lemma of_bound (C : ℝ) (h : Cloud x (fun z ↦ ContDiffAt ℝ ∞ f z ∧ jnorm k f z ≤ C)) :
    Rich k f x :=
  fun _ hy ↦ ⟨(h hy).left, (Bound.of_le (.of_forall (jnorm_nonneg ..)) (h hy).right).trans (.const C)⟩

lemma eventually (h : Rich k f x) : ∀ᶠ z in 𝓝 x, Rich k f z := by
  obtain ⟨C, hC⟩ := h.uniform
  exact hC.eventually.mono fun _ hz ↦ of_bound C hz

lemma of_le (h : Rich k f x) (hj : j ≤ k) : Rich j f x :=
  fun _ hy ↦ (h hy).of_le hj

lemma congr (h : Rich k f x) (he : Cloud x (fun z ↦ g z = f z)) : Rich k g x :=
  fun _ hy ↦ (h hy).congr (he.germ hy)

lemma map (h : Rich k f x) (L : F →L[ℝ] G) : Rich k (fun z ↦ L (f z)) x :=
  fun _ hy ↦ (h hy).map L

lemma add (hf : Rich k f x) (hg : Rich k g x) : Rich k (fun z ↦ f z + g z) x :=
  fun _ hy ↦ (hf hy).add (hg hy)

lemma smul {a : Hy (E → ℝ)} (ha : Rich k a x) (hf : Rich k f x) :
    Rich k (fun z ↦ a z • f z) x :=
  fun _ hy ↦ (ha hy).smul (hf hy)

end Rich

section Inverse

/-- Choose a preimage closest to the given center, when possible. -/
def back (f : E → F) (center : F → E) (y : F) : E :=
  Classical.epsilon (fun z ↦ f z = y ∧ ∀ w, f w = y → dist z (center y) ≤ dist w (center y))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup F] in
private lemma back_eq {f : E → F} {c : F → E}
    (h : ∀ z, f z = f x → dist z (c (f x)) ≤ dist x (c (f x)) → z = x) :
    back f c (f x) = x := by
  unfold back
  have hs : ∃ z, f z = f x ∧ ∀ w, f w = f x → dist z (c (f x)) ≤ dist w (c (f x)) :=
    ⟨x, rfl, fun w hw ↦ (le_total ..).elim id fun hw' ↦ (h w hw hw') ▸ le_rfl⟩
  exact h _ (Classical.epsilon_spec hs).1 ((Classical.epsilon_spec hs).2 x rfl)

private lemma cloud_back_left (h : TendsCAt k uf @f f₀ x) (hk : 1 ≤ (k : ℕ∞ω))
    (hd : (fderiv ℝ f₀ x).IsInvertible)
    {c : F → E} (hc : Tendsto c (𝓝 (f₀ x)) (𝓝 x)) :
    Cloud x (fun y ↦ back f c (f y) = y) := by
  obtain ⟨s, hs, hin⟩ := h.eventually_injOn hk hd
  intro y hy
  refine ev_imp.mp (.of_forall back_eq) (ev_forall.mpr fun z ↦ ?_)
  refine ev_imp.mpr fun he ↦ ev_imp.mpr fun hl ↦ ?_
  have hn := (h.near hy).map hc
  have huv : Near (𝓝 0) (dist (c (f y)) z) := by
    have hl' : Ev (dist (c (f y)) z ≤ dist y (c (f y))) :=
      hl.mono fun h' ↦ by rwa [dist_comm]
    have ht := hy.dist hn
    rw [dist_self] at ht
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hl' ht
  filter_upwards [hin, he, hy.mem hs, (hn.trans_dist huv).mem hs]
    using fun _ i e a b ↦ i b a e

/-- Local inverse pair. -/
structure Inverse (k : ℕ) (f : Hy (E → F)) (f₀ : E → F)
    (u : Hy (F → E)) (u₀ : F → E) (x : E) : Prop where
  strong : Strong k u u₀ (f₀ x)
  left : Cloud x (fun z ↦ u (f z) = z)
  right : Cloud (f₀ x) (fun z ↦ f (u z) = z)
  left₀ : ∀ᶠ z in 𝓝 x, u₀ (f₀ z) = z
  right₀ : ∀ᶠ z in 𝓝 (f₀ x), f₀ (u₀ z) = z

variable [CompleteSpace E]

lemma cloud_pull_iff (h : TendsCAt k uf @f f₀ x) (hk : 1 ≤ (k : ℕ∞ω))
    (hd : (fderiv ℝ f₀ x).IsInvertible) {p : Hy (F → Prop)} :
    Cloud (f₀ x) p ↔ Cloud x (fun y ↦ p (f y)) := by
  rw [cloud_iff, cloud_iff, ← h.map_eq hk hd, eventually_map]

lemma Strong.inverse (h : Strong k f f₀ x) (hk : 1 ≤ k)
    (hd : (fderiv ℝ f₀ x).IsInvertible) {u : Hy (F → E)} {u₀ : F → E}
    (hl : Cloud x (fun y ↦ u (f y) = y)) (hl₀ : ∀ᶠ z in 𝓝 x, u₀ (f₀ z) = z) :
    Inverse k f f₀ u u₀ x := by
  have hk : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have hc := h.cd₀.tendsCAt (l := uf)
  have hp {p : F → Prop} : (∀ᶠ z in 𝓝 (f₀ x), p z) ↔ (∀ᶠ z in 𝓝 x, p (f₀ z)) := by
    rw [← cloud_const, cloud_pull_iff hc hk hd, cloud_const]
  refine ⟨⟨hp.mpr ?_, (cloud_pull_iff h.tc hk hd).mpr ?_⟩, hl, ?_, hl₀, hp.mpr ?_⟩
  · have hdi : ∀ᶠ z in 𝓝 x, (fderiv ℝ f₀ z).IsInvertible :=
      cloud_const.mp (cloud_iff.mpr (hc.eventually_invertible hk hd))
    filter_upwards [h.tends, hl.eventually, eventually_eventually_nhds.mpr hl₀, hdi]
      with z ht hz hz₀ hi
    exact ht.inverse hk hi (cloud_iff.mp hz) hz₀
  · rw [cloud_iff]
    filter_upwards [cloud_iff.mp h.cd, cloud_iff.mp hl.germ, h.tc.eventually_invertible hk hd]
      with z hc hg hi
    exact (hc.tendsCAt (l := uf) |>.inverse (g := fun _ ↦ @u z.1)
      (by decide) hi (tendsto_snd.eventually hg) hg).contDiffAt
  · exact (cloud_pull_iff h.tc hk hd).mpr fun _ hy ↦ (hl hy).mono fun hi ↦ congrArg _ hi
  · exact hl₀.mono fun _ hi ↦ congrArg _ hi

lemma Strong.inverse_back (h : Strong k f f₀ x) (hk : 1 ≤ k)
    (hd : (fderiv ℝ f₀ x).IsInvertible) {c : F → E} (hc : Tendsto c (𝓝 (f₀ x)) (𝓝 x)) :
    Inverse k f f₀ (back f c) (back f₀ c) x := by
  have hk' : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  exact h.inverse hk hd (cloud_back_left h.tc hk' hd hc)
    (cloud_const.mp (cloud_back_left h.cd₀.tendsCAt hk' hd hc))

end Inverse

section Integral
open Ultra.NearJet.Extensions

variable [MeasurableSpace F] [OpensMeasurableSpace F] {μ : Measure F}
    [IsFiniteMeasureOnCompacts μ] {u : Hy (E × F → G)} {v w : E × F → G} {K : Set F}

private lemma eventually_integrable (hK : IsCompact K)
    (hv : ∀ t ∈ K, ContDiffAt ℝ k v (x, t)) :
    ∀ᶠ z in 𝓝 x, Integrable (fun t ↦ v (z, t)) (μ.restrict K) := by
  have h : ∀ᶠ z in 𝓝 x, ∀ t ∈ K, ContDiffAt ℝ k v (z, t) :=
    hK.eventually_forall_of_forall_eventually fun t ht ↦ (hv t ht).eventually (by simp)
  exact h.mono fun z hz ↦ ContinuousOn.integrableOn_compact hK (fun t ht ↦
    ((hz t ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)

private lemma sub_bound (hK : IsCompact K)
    (hv : ∀ t ∈ K, ContDiffAt ℝ k v (x, t)) (hw : ∀ t ∈ K, ContDiffAt ℝ k w (x, t))
    {C : ℝ} (hb : ∀ t ∈ K, jnorm k (v - w) (x, t) ≤ C) :
    jnorm k ((fun z ↦ ∫ t in K, v (z, t) ∂μ) - fun z ↦ ∫ t in K, w (z, t) ∂μ) x ≤ C * μ.real K := by
  have e : (fun z ↦ ∫ t in K, v (z, t) ∂μ) - (fun z ↦ ∫ t in K, w (z, t) ∂μ) =ᶠ[𝓝 x]
      fun z ↦ ∫ t in K, (v - w) (z, t) ∂μ := by
    filter_upwards [eventually_integrable (μ := μ) hK hv, eventually_integrable (μ := μ) hK hw]
      using fun _ h g ↦ (integral_sub h g).symm
  have hd : ∀ t ∈ K, ContDiffAt ℝ k (v - w) (x, t) := fun t ht ↦ (hv t ht).sub (hw t ht)
  rw [jnorm_congr e]
  exact jnorm_setIntegral_compact hK hd fun t ht ↦ (jnorm_partial_left (hd t ht)).trans (hb t ht)

private lemma integral_tends (hK : IsCompact K) (hu : ∀ t ∈ K, TendsCAt k uf @u v (x, t)) :
    TendsCAt k uf (fun i z ↦ ∫ t in K, @u i (z, t) ∂μ) (fun z ↦ ∫ t in K, v (z, t) ∂μ) x := by
  refine TendsCAt.of_nearJet fun y hy ↦ ?_
  have hd t ht := (hu t ht).contDiffAt
  have hdc : Ev (∀ t ∈ K, ContDiffAt ℝ k u (y, t) ∧ ContDiffAt ℝ k v (y, t)) := by
    refine ev_forall.mpr fun t ↦ ev_imp.mpr fun ht ↦ ?_
    obtain ⟨a, ha, hn⟩ := hK.exists_near ht
    exact ((hu a ha).nearJet (hy.prodMk hn)).cd.and ((hd a ha).nearJet (hy.prodMk hn)).cd
  refine NearJet.of_jnorm_sub hy (hdc.mono fun h' ↦ contDiffAt_setIntegral_compact hK
    (fun t ht ↦ (h' t ht).1) (by simp)) (contDiffAt_setIntegral_compact hK hd (by simp)) ?_
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le (jnorm_nonneg ..),
    fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hlt⟩ : ∃ C : ℝ, 0 < C ∧ C * μ.real K < ε := by
    have ht : Tendsto (fun c ↦ c * μ.real K) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        (a := (0:ℝ)) (continuousAt_id.mul_const (μ.real K)))
    exact (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds hε))).exists
  have hb : Ev (∀ t ∈ K, jnorm k (u - v) (y, t) ≤ C) := by
    refine ev_forall.mpr fun t ↦ ev_imp.mpr fun ht ↦ ?_
    obtain ⟨a, ha, hn⟩ := hK.exists_near ht
    exact ((hu a ha).nearJet (hy.prodMk hn)).jnorm_sub.mem (ge_mem_nhds hC)
  filter_upwards [hdc, hb] with i hi hb
  exact lt_of_le_of_lt (sub_bound hK (fun t ht ↦ (hi t ht).1) (fun t ht ↦ (hi t ht).2) hb) hlt

lemma Fresh.setIntegral (hK : IsCompact K) (hu : ∀ t : Hy F, Ev (t ∈ K) → Fresh k u (y, t)) :
    Fresh k (fun z ↦ ∫ t in K, u (z, t) ∂μ) y := by
  refine of_jet ((JetAt.setIntegral_compact (ev_const.mpr hK)
    (fun t ht ↦ (hu t ht).jet)).mono (.const _)) ?_
  have hd : Ev (∀ t ∈ K, ContDiffAt ℝ ∞ u (y, t)) :=
    ev_forall.mpr fun t ↦ ev_imp.mpr fun ht ↦ (hu t ht).cd
  exact hd.mono fun hi ↦ contDiffAt_setIntegral_compact hK hi (by simp)

lemma Rich.setIntegral (hK : IsCompact K) (hu : ∀ t ∈ K, Rich k u (x, t)) :
    Rich k (fun z ↦ ∫ t in K, u (z, t) ∂μ) x := by
  refine fun y hy ↦ Fresh.setIntegral hK fun t ht ↦ ?_
  obtain ⟨a, ha, hn⟩ := hK.exists_near ht
  exact hu a ha (hy.prodMk hn)

lemma Strong.setIntegral (hK : IsCompact K) (hu : ∀ t ∈ K, Strong k u v (x, t)) :
    Strong k (fun z ↦ ∫ t in K, u (z, t) ∂μ) (fun z ↦ ∫ t in K, v (z, t) ∂μ) x := by
  have h : ∀ᶠ z in 𝓝 x, ∀ t ∈ K, TendsCAt k uf @u v (z, t) :=
    hK.eventually_forall_of_forall_eventually fun t ht ↦ (hu t ht).tends
  exact ⟨h.mono fun _ hz ↦ integral_tends hK hz,
    fun _ hy ↦ (Rich.setIntegral hK (fun t ht ↦ (hu t ht).rich) hy).cd⟩

end Integral

section Secant

def slope (f : E → F) (x v : E) (s : ℝ) : F :=
  if s = 0 then fderiv ℝ f x v else s⁻¹ • (f (x + s • v) - f x)

variable [CompleteSpace F]

private lemma slope_eq {s : ℝ} {v : E}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f₀ (x + t • s • v)) :
    slope f₀ x v s = ∫ t in Icc (0:ℝ) 1, fderiv ℝ f₀ (x + t • s • v) v := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold slope
  split
  · subst s; simp
  have hv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • s • v) (s • v) t := by
    simpa using (((hasDerivAt_id' t).smul_const (s • v)).const_add x)
  rw [← uIcc_of_le zero_le_one] at h
  apply smul_right_injective F (show s ≠ 0 from ‹_›)
  dsimp only
  rw [smul_inv_smul₀ ‹_›, ← intervalIntegral.integral_smul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ f₀ (x + t • s • v))]
  · simp
  · intro t ht
    rw [← map_smul]
    exact ((h t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hv t)
  · refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.smul ((((h t ht).continuousAt_fderiv one_ne_zero).comp
      (f := fun t : ℝ ↦ x + t • s • v)
      (hv t).continuousAt).clm_apply continuousAt_const)

private lemma slope_eq_near (v : E) (h : Cloud x (fun z ↦ ContDiffAt ℝ 1 f z)) :
    Cloud (x, v, (0:ℝ)) (fun (z, w, s) ↦ slope f z w s =
      ∫ t in Icc (0:ℝ) 1, fderiv ℝ f (z + t • s • w) w) := by
  intro p hp
  refine ev_imp.mp (.of_forall slope_eq) (ev_forall.mpr fun t ↦ ev_imp.mpr fun ht ↦ h ?_)
  obtain ⟨_, _, hn⟩ := isCompact_Icc.exists_near ht
  simpa only [zero_smul, smul_zero, add_zero] using
    hp.fst.add (hn.smul (hp.snd.snd.smul hp.snd.fst))

lemma Strong.secant (h : Strong k f f₀ x) (hj : j+1 ≤ k) {v : E} :
    Strong j (fun p ↦ slope f p.1 p.2.1 p.2.2) (fun p ↦ slope f₀ p.1 p.2.1 p.2.2) (x, v, 0) := by
  have hk : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ k)
  refine Strong.congr ?_ (slope_eq_near v (fun _ hy ↦
    (h.tc.of_le hk).ev_contDiffAt hy (by decide)))
    (cloud_const.mp (slope_eq_near v (cloud_const.mpr ((h.cd₀.of_le hk).eventually (by decide)))))
  let G (a : E → F) (p : (E × E × ℝ) × ℝ) := fderiv ℝ a (p.1.1 + p.2 • p.1.2.2 • p.1.2.1) p.1.2.1
  refine Strong.setIntegral (u := G f) (v := G f₀) isCompact_Icc fun t _ ↦ ?_
  have ha := Strong.id (x := ((x, v, (0:ℝ)), t)) (k := j)
  exact ((ha.fst.fst.add (ha.snd.smul (ha.fst.snd.snd.smul ha.fst.snd.fst))).post
    (by simpa using h.diff hj)).clm_apply ha.fst.snd.fst

lemma Strong.difference (h : Strong k f f₀ x) (hk : 1 ≤ k)
    {s : Hy ℝ} (hs : Near (𝓝 0) s) (hs' : Ev (s ≠ 0))
    (hy : Near (𝓝 x) y) {z : Hy E} {v : E} (hv : Near (𝓝 v) (s⁻¹ • (z - y))) :
    Near (𝓝 (fderiv ℝ f₀ x v)) (s⁻¹ • (f z - f y)) := by
  have hn := (h.secant (j := 0) hk).near (hy.prodMk (hv.prodMk hs))
  simp only [slope, ↓reduceIte] at hn
  refine hn.congr (hs'.mono fun hi ↦ ?_)
  simp [hi, smul_inv_smul₀ hi]

end Secant

end

/-!
# Fourth-jet measurement

Double mixed sky derivatives (`DD` from PRS III.D), and the large resonant coefficient
computed by applying them to a transverse logarithmic singularity. See `Bell.law`.
-/

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Filter Set Topology Ultra Stab.Port Stab.Port.Control
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Combined sky variables. -/
abbrev Pair := V 2 × V 2

def quad (f : Pair → ℝ) : ℝ :=
  mixed (fun p ↦ mixed (fun q ↦ f (p, q)))

def basis (i : Fin 2) : V 2 := Pi.single i 1

def beams : Fin 4 → Pair := ![(basis 0, 0), (basis 1, 0), (0, basis 0), (0, basis 1)]

def angular (z : Pair) : Desk × Desk := ((0, z.1), (0, z.2))

section Quad

theorem DD_eq (K : Desk × Desk → ℝ) : DD K = quad (K ∘ angular) := rfl

lemma quad_congr {f g : Pair → ℝ} (h : f =ᶠ[𝓝 0] g) : quad f = quad g := by
  have hm : ∀ᶠ p in 𝓝 0, mixed (fun q ↦ f (p, q)) = mixed (fun q ↦ g (p, q)) := by
    have hc : ContinuousAt (fun p : V 2 ↦ (p, (0 : V 2))) 0 :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hc.eventually h.eventuallyEq_nhds] with p hp
    have hs : (fun q ↦ f (p, q)) =ᶠ[𝓝 0] fun q ↦ g (p, q) :=
      hp.comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)
    unfold mixed
    rw [(hs.iteratedFDeriv ℝ 2).eq_of_nhds]
  unfold quad
  rw [mixed]
  rw [(EventuallyEq.iteratedFDeriv ℝ hm 2).eq_of_nhds]
  rfl

private def dir (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v

variable {n : ℕ} {f : E → F} {x : E}

private lemma cd_dir (h : ContDiffAt ℝ (n+1) f x) (v : E) :
    ContDiffAt ℝ n (dir v f) x :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma iter_dir (m : Fin (n+1) → E) (h : ContDiffAt ℝ (n+1) f x) :
    iteratedFDeriv ℝ (n+1) f x m =
      iteratedFDeriv ℝ n (dir (m (Fin.last n)) f) x (Fin.init m) := by
  rw [iteratedFDeriv_succ_apply_right]
  change _ = iteratedFDeriv ℝ n
    ((ContinuousLinearMap.apply ℝ F (m (Fin.last n))) ∘ fderiv ℝ f) x _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ (h.fderiv_right le_rfl) le_rfl]
  rfl

private lemma iter_pair (m : Fin 2 → E) (h : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 f x m = dir (m 0) (dir (m 1) f) x := by
  have hs : ContDiffAt ℝ (↑(1:ℕ) + 1) f x := h
  rw [iter_dir m hs, iteratedFDeriv_one_apply]
  rfl

private lemma slice {g : Pair → ℝ} (p : V 2) (h : ContDiffAt ℝ 2 g (p, 0)) :
    mixed (fun q ↦ g (p, q)) = dir (beams 2) (dir (beams 3) g) (p, 0) := by
  let L : V 2 →L[ℝ] Pair := .inr ℝ _ _
  let r := fun x ↦ g ((p, 0) + x)
  have hr : ContDiffAt ℝ 2 r (L 0) :=
    ContDiffAt.comp _ (by simpa using h) (contDiffAt_const.add contDiffAt_id)
  have e : (fun q ↦ g (p, q)) = fun q ↦ r (L q) := by ext; simp [L, r]
  unfold mixed
  rw [e, iteratedFDeriv_comp_clm L hr, map_zero]
  unfold r
  rw [iteratedFDeriv_comp_add_left, add_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iter_pair _ h]
  rfl

lemma quad_eq {g : Pair → ℝ} (h : ContDiffAt ℝ 4 g 0) :
    quad g = iteratedFDeriv ℝ 4 g 0 beams := by
  let f := dir (beams 2) (dir (beams 3) g)
  let L : V 2 →L[ℝ] Pair := .inl ℝ _ _
  have hs : (fun p ↦ mixed (fun q ↦ g (p, q))) =ᶠ[𝓝 0] fun p ↦ f (L p) := by
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually
      (h.eventually (by decide))] with p hp
    exact slice p (hp.of_le (by decide))
  have h₃ := cd_dir (n := 3) h (beams 3)
  have h₂ := cd_dir (n := 2) h₃ (beams 2)
  rw [quad, mixed, (hs.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_comp_clm (y := 0) L h₂,
    map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  erw [iter_dir beams h, iter_dir _ h₃]
  congr 1
  funext i
  fin_cases i <;> rfl

end Quad

def logr (z : ℂ) : ℝ := Real.log ‖z‖

lemma cd_logr {n : ℕ∞ω} {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ n logr z :=
  (contDiffAt_id.norm ℝ hz).log (norm_ne_zero_iff.mpr hz)

private lemma slit_fourth {z : ℂ} (hz : z ∈ Complex.slitPlane) (m : Fin 4 → ℂ) :
    iteratedFDeriv ℝ 4 logr z m = (-6 * (∏ i, m i) / z ^ 4).re := by
  have h : ContDiffAt ℂ (↑(4:ℕ)) Complex.log z := Complex.contDiffAt_log hz
  rw [show logr = Complex.reCLM ∘ Complex.log from funext fun _ ↦ (Complex.log_re _).symm,
    Complex.reCLM.iteratedFDeriv_comp_left (h.restrict_scalars ℝ) le_rfl,
    ← h.restrictScalars_iteratedFDeriv]
  change (iteratedFDeriv ℂ 4 Complex.log z m).re = _
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ_log hz]
  congr 1
  change (∏ i, m i) * ((-1)^3 * ↑(3).factorial * z ^ (-(4:ℤ))) =
    -6 * (∏ i, m i) / z ^ (4:ℕ)
  rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  norm_num [Nat.factorial]
  ring

lemma logr_fourth {z : ℂ} (hz : z ≠ 0) (m : Fin 4 → ℂ) :
    iteratedFDeriv ℝ 4 logr z m = (-6 * (∏ i, m i) / z ^ 4).re := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h|h
  · exact slit_fourth h m
  let L := -ContinuousLinearMap.id ℝ ℂ
  have e : logr = fun w => logr (L w) := by ext; simp [logr, L]
  rw [e, iteratedFDeriv_comp_clm L (cd_logr (neg_ne_zero.mpr hz))]
  change iteratedFDeriv ℝ 4 logr (-z) (fun i ↦ -m i) = _
  rw [slit_fourth h, (show Even 4 from ⟨2, rfl⟩).neg_pow]
  simp [Fin.prod_univ_four]

lemma logr_affine {z : ℂ} (hz : z ≠ 0) (L : E →L[ℝ] ℂ) (m : Fin 4 → E)
    (ha : ∏ i, L (m i) = z ^ 4) :
    iteratedFDeriv ℝ 4 (fun x ↦ logr (z + L x)) 0 m = -6 := by
  have hc : ContDiffAt ℝ (↑(4:ℕ)) (fun w ↦ logr (z + w)) (L 0) :=
    (cd_logr (by simpa using hz)).comp _ (contDiffAt_const.add contDiffAt_id)
  rw [iteratedFDeriv_comp_clm L hc, map_zero, iteratedFDeriv_comp_add_left, add_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, logr_fourth hz, ha,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  simp

/-- Negligible after fourth-jet rescaling. -/
def Mild (ε : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∃ C : Hy ℝ, ε^4 * C ≺ 1 ∧ JetAt .base 4 C f x

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {ε : Hy ℝ}

namespace Mild

variable {f g : Hy (E → F)} {x : Hy E}

lemma intro (hc : Ev (ContDiffAt ℝ 4 f x)) (hb : ε^4 * jnorm 4 f x ≺ 1) : Mild ε f x :=
  ⟨_, hb, hc, .refl _⟩

lemma cd (h : Mild ε f x) : Ev (ContDiffAt ℝ 4 f x) :=
  let ⟨_, _, h⟩ := h
  h.cd

lemma of_fresh (hε : Near (𝓝 0) ε) (h : Fresh 4 f x) : Mild ε f x :=
  ⟨1, by ugrow [near_zero_iff.mp hε], h.jet⟩

lemma congr (h : Mild ε f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Mild ε g x :=
  let ⟨_, hc, hj⟩ := h
  ⟨_, hc, hj.congr he⟩

lemma add (hf : Mild ε f x) (hg : Mild ε g x) :
    Mild ε (fun z ↦ f z + g z) x := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  exact ⟨|C|+|D|, by ugrow [hC, hD], (hf.mono (by ugrow [])).add (hg.mono (by ugrow []))⟩

lemma pull {a : Hy (G → E)} {v : Hy G} (h : Mild ε f (a v)) (ha : Fresh 4 a v) :
    Mild ε (fun z ↦ f (a z)) v :=
  let ⟨_, hc, hj⟩ := h
  ⟨_, hc, ha.jet.comp_left hj (.const 4)⟩

lemma smul {a : Hy (E → ℝ)} (ha : Fresh 4 a x) (h : Mild ε f x) :
    Mild ε (fun z ↦ a z • f z) x := by
  obtain ⟨C, hC, hj⟩ := h
  exact ⟨1 * C, by simpa, ha.jet.smul hj (.const 4)⟩

lemma map (h : Mild ε f x) (L : F →L[ℝ] G) : Mild ε (fun z ↦ L (f z)) x :=
  let ⟨_, hc, hj⟩ := h
  ⟨_, hc, hj.map L⟩

lemma near (h : Mild ε f x) (m : Fin 4 → E) :
    Near (𝓝 0) (ε^4 • iteratedFDeriv ℝ 4 f x m) := by
  obtain ⟨C, hC, hj⟩ := h
  rw [near_nhds_iff]
  simp only [dist_zero_right, norm_smul, Real.norm_eq_abs]
  have hi : ‖iteratedFDeriv ℝ 4 f x m‖ ≲
      ‖iteratedFDeriv ℝ 4 f x‖ * ∏ i, ‖m i‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (ContinuousMultilinearMap.le_opNorm ..))
  ugrow [hC, hj.iter (j := 4) (ev_const.mpr le_rfl), hi]

end Mild

/-- A logarithmic leading term, at zero. -/
def Bell (ε : Hy ℝ) (p : Hy (E → ℂ)) (f : Hy (E → ℝ)) (c : ℝ) : Prop :=
  ∃ a : Hy (E → ℝ), Fresh 4 a 0 ∧ Near (𝓝 c) (a 0) ∧
    Mild ε (fun x ↦ f x - a x * logr (p x)) 0

section Bell

variable {p : Hy (E → ℂ)} {p₀ : E → ℂ} {f g : Hy (E → ℝ)} {c : ℝ}

lemma Bell.congr (h : Bell ε p f c) (he : Ev (g =ᶠ[𝓝 0] f)) : Bell ε p g c := by
  obtain ⟨a, hf, hn, hm⟩ := h
  exact ⟨a, hf, hn, hm.congr <| he.mono fun hi ↦ hi.mono fun _ e ↦ congrArg (· - _) e⟩

lemma Bell.add (h : Bell ε p f c) (hg : Mild ε g 0) :
    Bell ε p (fun x ↦ f x + g x) c := by
  obtain ⟨a, hf, hn, hm⟩ := h
  exact ⟨a, hf, hn, (hm.add hg).congr <| .of_forall <| Eventually.of_forall fun _ ↦
    add_sub_right_comm ..⟩

lemma iter_zoom {k : ℕ} {u : E → F} (h : ContDiffAt ℝ k u 0) (r : ℝ) :
    iteratedFDeriv ℝ k (fun x ↦ u (r • x)) 0 = r^k • iteratedFDeriv ℝ k u 0 := by
  let L := r • ContinuousLinearMap.id ℝ E
  change iteratedFDeriv ℝ k (fun x ↦ u (L x)) 0 = _
  rw [iteratedFDeriv_comp_clm L (by simpa), map_zero]
  ext m
  change iteratedFDeriv ℝ k u 0 (fun i ↦ r • m i) = r^k • iteratedFDeriv ℝ k u 0 m
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

lemma Fresh.zoom {k : ℕ} {u : Hy (E → F)} {v : F} (h : Fresh k u 0)
    (hv : Near (𝓝 v) (u 0)) (hε : Near (𝓝 0) ε) :
    NearJet k (fun x ↦ u (ε • x)) (fun _ ↦ v) 0 0 := by
  refine ⟨.const _, contDiffAt_const, ?_, fun j hj ↦ ?_⟩
  · filter_upwards [h.jet.cd] with i hi
    exact ContDiffAt.comp _ (by simpa using hi) (contDiffAt_const.smul contDiffAt_id)
  · by_cases hj0 : j = 0
    · subst j
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, smul_zero]
      exact hv.map_nhds (by fun_prop)
    rw [iteratedFDeriv_const_of_ne hj0, Pi.zero_apply]
    have hz : ε^j ≺ 1 := near_zero_iff.mp (by simpa [hj0] using hε.pow j)
    have hn : Near (𝓝 0) (ε^j • iteratedFDeriv ℝ j u 0) := by
      rw [near_nhds_iff]
      simp only [dist_zero_right, norm_smul, Real.norm_eq_abs]
      ugrow [hz, h.jet.iter (j := j) (ev_const.mpr hj)]
    refine hn.tendsto.congr' ?_
    filter_upwards [(h.of_le hj).jet.cd] using fun _ hi ↦ (iter_zoom hi _).symm

private lemma zoom_p {z : ℂ} (hp : Strong 5 p p₀ 0) (hε : Near (𝓝[>] 0) ε)
    (hz : Near (𝓝 z) (ε⁻¹ • p 0)) :
    NearJet 4 (fun x ↦ ε⁻¹ • p (ε • x)) (fun x ↦ z + fderiv ℝ p₀ 0 x) 0 0 := by
  have h : Strong 4 (fun x ↦ ε⁻¹ • p 0 + slope p 0 x ε)
      (fun x ↦ z + slope p₀ 0 x 0) 0 :=
    (Strong.const hz).add (((Strong.const (.const 0)).pair
      (Strong.id.pair (Strong.const hε.of_within))).post (hp.secant (by decide)))
  refine (h.tc.nearJet (.const _)).congr ?_ ?_
  · have he : Ev (ε ≠ 0) := hε.mem_of_within.mono fun hi ↦ (mem_Ioi.mp hi).ne'
    exact he.mono fun hi ↦ Eventually.of_forall fun _ ↦ by simp [slope, hi, smul_sub]
  · simp [slope]

private lemma log_mild (hε : Near (𝓝[>] 0) ε) :
    Mild ε (fun _ : E ↦ Real.log ε) 0 := by
  have h : Real.log ε * ε ^ 4 ≺ 1 := near_zero_iff.mp (hε.map (by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 4 by norm_num)))
  exact ⟨Real.log ε, by ugrow [h], .const (by simp only [Real.norm_eq_abs]; ugrow [])⟩

/-- Tune the fourth power of the impact, then the double measurement has a definite
asymptotic. The impact function varies with the data; we tune relative to the
*limiting* beam directions. -/
lemma Bell.law (m : Fin 4 → E) (h : Bell ε p f c) (hp : Strong 5 p p₀ 0)
    (hε : Near (𝓝[>] 0) ε)
    {z : ℂ} (hz : z ≠ 0) (hn : Near (𝓝 z) (ε⁻¹ • p 0))
    (ha : ∏ i, fderiv ℝ p₀ 0 (m i) = z ^ 4) :
    Ev (ContDiffAt ℝ 4 f 0) ∧
      Near (𝓝 (-6 * c)) (ε ^ 4 * iteratedFDeriv ℝ 4 f 0 m) := by
  obtain ⟨a, hf, hc, hm⟩ := h
  let g : Hy (E → ℝ) := fun x ↦ a x * logr (ε⁻¹ • p x)
  have hpz : Ev (ε⁻¹ • p 0 ≠ 0) := hn.ev_ne (.const _) hz
  have hgc : Ev (ContDiffAt ℝ 4 g 0) := by
    filter_upwards [hf.jet.cd, hp.cd (.const _), hpz] with i hi hj hk
    exact hi.mul ((cd_logr hk).comp (f := fun x ↦ ε⁻¹ • p x) 0
      ((contDiffAt_const (c := ε⁻¹)).smul (hj.of_le (cast_inf 4))))
  have hr : Mild ε (f - g) 0 := by
    refine (hm.add (Mild.smul hf (log_mild hε))).congr ?_
    filter_upwards [hp.cd (.const _), hpz, hε.mem_of_within] with i hi hn he
    have he' : 0 < ε := he
    have hn' : p 0 ≠ 0 := fun hh ↦ hn (by rw [hh, smul_zero])
    filter_upwards [hi.continuousAt.eventually_ne hn'] with x hx
    dsimp only [Pi.sub_apply, g, smul_eq_mul, logr]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he'),
      Real.log_mul (inv_ne_zero he'.ne') (norm_ne_zero_iff.mpr hx), Real.log_inv]
    ring
  have hfcd : Ev (ContDiffAt ℝ 4 f 0) := by
    filter_upwards [hr.cd, hgc] with i hi hj
    simpa using hi.add hj
  refine ⟨hfcd, ?_⟩
  have hq : NearJet 4 (fun x ↦ g (ε • x))
      (fun x ↦ c * logr (z + fderiv ℝ p₀ 0 x)) 0 0 :=
    (hf.zoom hc hε.of_within).mul ((zoom_p hp hε hn).post (cd_logr (by simpa using hz)))
  let l := fun x ↦ logr (z + fderiv ℝ p₀ 0 x)
  have lcd : ContDiffAt ℝ (↑(4:ℕ)) l 0 := ContDiffAt.comp (g := logr) _
    (cd_logr (by simpa using hz)) (contDiffAt_const.add (fderiv ℝ p₀ 0).contDiff.contDiffAt)
  have hi := (hq.iter 4 le_rfl).map_nhds (f := fun L ↦ L m) (continuousAt_id.eval continuousAt_const)
  change Near (𝓝 (iteratedFDeriv ℝ 4 (c • l) 0 m)) _ at hi
  rw [iteratedFDeriv_const_smul_apply lcd, smul_apply,
    logr_affine hz _ m ha, smul_eq_mul, mul_comm] at hi
  have hi' := (hr.near m).add hi
  rw [zero_add] at hi'
  refine hi'.congr ?_
  filter_upwards [hfcd, hgc] with i hi hj
  rw [iter_zoom (k := 4) hj, smul_apply,
    iteratedFDeriv_sub_apply hi hj, sub_apply, smul_sub,
    sub_add_cancel, smul_eq_mul]

end Bell

lemma quad_bound {f : Hy (Pair → ℝ)} (hf : Fresh 4 f 0) :
    quad f ≲ 1 := by
  have h : Ev (|quad f| ≤ ‖iteratedFDeriv ℝ 4 f 0‖ * ∏ i, ‖beams i‖) := by
    filter_upwards [hf.jet.cd] with i hi
    rw [quad_eq hi]
    exact (iteratedFDeriv ℝ 4 f 0).le_opNorm beams
  ugrow [h, hf.jet.iter (j := 4) (ev_const.mpr le_rfl)]

lemma quad_mul {f : Pair → ℝ} (hf : ContDiffAt ℝ 4 f 0) (a : ℝ) :
    quad (a • f) = a * quad f := by
  rw [quad_eq (g := a • f) ((contDiffAt_const (c := a)).smul hf), quad_eq hf,
    iteratedFDeriv_const_smul_apply hf, smul_apply, smul_eq_mul]

lemma quad_clm (L : Pair →L[ℝ] E) {f : E → ℝ} (hf : ContDiffAt ℝ 4 f 0) :
    quad (f ∘ L) = iteratedFDeriv ℝ 4 f 0 (L ∘ beams) := by
  have hc : ContDiffAt ℝ 4 f (L 0) := by simpa
  rw [quad_eq (hc.comp _ L.contDiff.contDiffAt), Function.comp_def,
    iteratedFDeriv_comp_clm L hc, map_zero]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
