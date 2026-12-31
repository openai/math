module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Tame
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Display
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Vantage
import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.Calculus.RightDerivative.Calculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse


open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CavityDisplay

open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField PhysicalCascade Metric CavityDisplay.Span
open scoped FastVorticity

section

variable [Scale] [p : Params]

/-- Parameter for thermal estimates. -/
abbrev R (i : ℕ) := vpow 4 i

abbrev Thermal (k : ℕ) := Chamber.TameTr (lieTwo (𝕜 := ℝ)) k

-- One sufficiently late index has all fixed costs affordable
-- and is beyond the tame thresholds at both required orders.
class Ready (i : ℕ) : Prop extends Lens.Purse i, Display.Ready i where
  peek : Vantage i
  bs : chamberBSC ≤ cash 1100 i
  jets : Thermal m (R i)
  gain : Thermal (m + 10) (R i)

lemma ready [KernelTheory] [Separated p] [Chamber.TameTheory] : Ev i, Ready i := by
  have h : Tendsto R ultra atTop :=
    scalePower_tendsto (mul_pos (p.B_pos _) (by norm_num))
  have thermal k (hk : 1 ≤ k) : Ev i, Thermal k (R i) :=
    h.eventually (Chamber.TameTheory.tr .lieTwo hk)
  have payLate := holds_le_scalePower (p.S_pos 1100)
  filter_upwards [Lens.purse, vantage, Display.ready, payLate chamberBSC,
    thermal m (by decide), thermal (m + 10) (by decide)]
    with i _h b _g v m n
  exact ⟨b, v, m, n⟩

variable {s : Span} {i : ℕ}
variable {a b D U t : ℝ}
local notation "L" => cash 218 i
local notation "I" => Icc a b

/-! ## Basic solution properties -/

namespace Span.Lit
public section

variable (h : s.Lit i (Icc a b))
include h

lemma visc_pos (ht : t ∈ I) : 0 < s.ν t :=
  (Real.rpow_pos_of_pos (scalePower_pos ..) _).trans_le (h.visc_mem t ht).1

lemma visc_bound (ht : t ∈ I) : ‖s.ν t‖ ≤ 1 :=
  (Real.norm_of_nonneg (h.visc_pos ht).le).trans_le (h.visc_mem t ht).2

lemma diffusion : Chamber.Visc s.ν I where
  cont := h.visc
  bdd := ⟨1, fun _ => h.visc_bound⟩
  pos := ⟨_, Real.rpow_pos_of_pos (scalePower_pos ..) _, fun _ ht => (h.visc_mem _ ht).1⟩
  sector t ht := by
    change |s.ν t| ≤ 4 * s.ν t
    pay [h.visc_pos ht]

lemma whirl_smooth (ht : t ∈ I) : ContDiff ℝ ∞ (s.w t) :=
  (h.whirl.slice _ ht).smooth

lemma dt : HasDtR s.w s.source I := by
  simpa using! h.pde.trEq.hasDtR

lemma source_le (ht : t ∈ I) {A B : ℝ} {x}
    (hw : JetBoundAt 2 1 1 (s.w t) x A) (hv : JetBoundAt 1 1 1 (s.v t) x B) :
    ‖s.source t x‖ ≤ 100 * (1 + B) * A := by
  refine ((((hw.coordLaplacian (k := 0) zero_lt_one).const_smul (s.ν t)).sub
    (hv.lieTwo (k := 0) (hw.order (by decide)) zero_lt_one)).norm_le.trans ?_)
  norm_num [lapCost, pdCost]
  pay [hw.nonneg, hv.nonneg, h.visc_bound ht]

lemma wR : CxRPer ∞ L s.w I :=
  h.whirl.cxRPer (reach_pos i) isCompact_Icc

variable [KernelTheory]

lemma vR : CxRPer ∞ L s.v I :=
  (h.drift.inducedSpeed h.wR (reach_pos i) ⟨h.rate, 2, h.rate_le⟩).congr (fun t => h.wind t)

lemma source_per : CxRPer ∞ L s.source I := by
  simpa using!
    IsTransport.lieTwo.rhs (reach_pos i) ⟨h.visc, 1, fun _ => h.visc_bound⟩ h.vR h.wR
      (.zero (j := ∞)) (by decide) (by decide)

lemma source_cont (ht : t ∈ I) : Continuous (s.source t) :=
  (h.source_per.slice _ ht).smooth.continuous

end
end Span.Lit

/-! ## Taking the display -/

lemma Span.Lit.display_dt [KernelTheory] (h : s.Lit i I) : HasDtR (s.q i) (s.qdot i) I := by
  intro x
  -- At each fixed point of observation, display is continuous
  -- linear on the bounded uniformly continuous input space.
  let T : BUC 0 R3 R3 →L[ℝ] R3 := LinearMap.mkContinuous
    { toFun := fun f => display i f x
      map_add' := fun f g => Display.full.add f.continuous.continuousOn
        g.continuous.continuousOn (mem_univ x)
      map_smul' := fun c f => Display.full.smul c f.continuous.continuousOn (mem_univ x) }
    Display.K
    (fun f => Display.bound f.continuous (fun _ _ => f.norm_apply_le _))
  exact HasDtR.functional h.dt (h.whirl.of_le (by decide)) (h.source_per.of_le (by decide))
    (reach_pos i) T (fun f => display i f x) (fun _ => rfl)

lemma germ {x} (hx : ‖x‖ ≤ cabin i) : s.q i t =ᶠ[𝓝 x] s.w t :=
  Display.germ (hx.trans_lt Display.cabin_lt)

lemma display_pde {x} (hx : ‖x‖ ≤ cabin i) :
    s.qdot i t x = s.ν t • coordLaplacian (s.q i t) x - lieTwo (s.v t) (s.q i t) x := by
  rw [eventuallyEq_coordLaplacian_eq (germ hx),
    (eventuallyEq_trAdv lieTwo_op (.refl ..) (germ hx)).self_of_nhds]
  exact (Display.germ (f := s.source t) (hx.trans_lt Display.cabin_lt)).self_of_nhds

/-! ## Numeric charges -/

abbrev price (i : ℕ) (D : ℝ) := R i ^ (10000 * (m + 1)) * D

lemma Margin.price_le [Separated p] [Funded i] (h : Margin i D U) : price i D ≤ U := by
  bank [h.base, h.growth]

lemma duration_ok [Separated p] [Funded i] : (R i ^ 2)⁻¹ ≤ vpow (-3) i := by bank

variable [Separated p] [Funded i] [Ready i]

lemma cargo {f J : VF} {ε} (hf : Continuous f)
    (hc : Function.support J ⊆ {x | ‖x‖ ≤ cabin i})
    (h : ∀ x, ‖x‖ ≤ cut i → ‖f x - J x‖ ≤ ε) (x) :
    ‖display i f x - J x‖ ≤ rc i * ε := by
  have hε := (norm_nonneg _).trans (h 0 (by rw [norm_zero]; exact Display.cut_pos.le))
  have off y (hy : cabin i < ‖y‖) : J y = 0 :=
    not_ne_iff.mp fun h => hy.not_ge (hc h)
  by_cases hx : ‖x‖ ≤ cabin i
  · have hx' := hx.trans_lt Display.cabin_lt
    rw [(Display.germ hx').self_of_nhds]
    exact (h x (hx'.trans Display.half_lt).le).trans
      (le_mul_of_one_le_left hε (by bank))
  · have hx' := lt_of_not_ge hx
    rw [off x hx', sub_zero]
    apply le_trans (Display.bound hf _) (mul_le_mul_of_nonneg_right display_K hε)
    intro y hy
    have hy' : cabin i < ‖y‖ := hy.2.elim (fun e => e ▸ hx') id
    simpa only [off y hy', sub_zero] using h y hy.1

/-! ## Tame upgrade -/

variable [KernelTheory]

/-- Feedback term for high velocity comes directly from BS
commuting with derivatives. This avoids a fixed-coefficient
assumption and doesn't change tame gain/loss factors. -/
lemma Span.Lit.tame (h : s.Lit i I) {k} (T : Thermal k (R i)) (hD : 1 ≤ D)
    (hh : ∀ t ∈ I, bcNorm k (s.H t) ≤ D) :
    Chamber.TameGain k (R i) D a b s.v s.w := by
  have hk : (k : ℕ∞ω) ≤ ∞ := by per_order
  have price := Ready.bs (i := i)
  have floor t (ht : t ∈ I) : (R i)⁻¹ ≤ RCLike.re (s.ν t) := by
    change _ ≤ s.ν t
    bank [(h.visc_mem t ht).1]
  refine T.gain hD (reach_pos i) h.diffusion floor (h.vR.of_le hk) .zero
    (h.whirl.of_le hk) (h.whirl.of_le (by decide)) h.pde.trEq ?_ ?_ ?_ ?_
  · intro t ht x
    have hb : ‖biotSavart L (s.w t) x‖ ≤ chamberBSC * L * _ :=
      norm_biotSavart_local (reach_pos i) (fun y _ => h.cheap _ ht y)
    rw [h.wind t ht, Pi.add_apply, Pi.smul_apply]
    apply (norm_add_le ..).trans
    rw [norm_smul]
    bank [hb, chamberBSC_pos, price, h.drift_le t ht x, h.rate_le t ht]
  · exact fun t ht x => (h.cheap t ht x).trans (by bank)
  · exact fun _ _ => JetBoundOn.sup_le
      (fun _ _ => JetBoundAt.zero.weaken (zero_le_one.trans hD)) univ_nonempty
  · intro t ht
    apply JetBoundOn.sup_le _ univ_nonempty
    rw [h.wind _ ht]
    have w := ((h.whirl.slice t ht).of_le hk).jetOn (reach_pos i)
    have v := (((h.drift.slice t ht).of_le hk).jetOn (reach_pos i)).weaken (hh t ht)
    refine (v.add ((JetBoundOn.biotSavart w (reach_pos i)).const_smul (s.σ t))).weaken ?_
    change D + _ * (chamberBSC * L * _) ≤ _
    bank [hD, w.nonneg univ_nonempty, chamberBSC_pos, price, h.rate_le t ht]

lemma Span.Loaded.jets (h : s.Loaded i a b D) (hD : 1 ≤ D) (ht : t ∈ I) :
    JetBoundOn m 1 1 (s.w t) univ (price i D) ∧ JetBoundOn m 1 1 (s.v t) univ (price i D) := by
  obtain ⟨hw, hv⟩ := (h.toLit.tame Ready.jets hD h.pace).through h.ic t ht
  exact ⟨(((h.whirl.slice t ht).of_le (by decide)).jetOn (reach_pos i)).weaken hw,
    (((h.toLit.vR.slice t ht).of_le (by decide)).jetOn (reach_pos i)).weaken hv⟩

abbrev sourceCost (i : ℕ) (D : ℝ) := 100 * (1 + price i D) * price i D

lemma Span.Loaded.source_all (h : s.Loaded i a b D) (hD : 1 ≤ D) (ht : t ∈ I) (x) :
    ‖s.source t x‖ ≤ sourceCost i D :=
  let j := h.jets hD ht
  h.toLit.source_le ht ((j.1.everywhere x).order (by decide))
    ((j.2.everywhere x).order (by decide))

/-! ## Warm and preload -/

namespace Span.Loaded

variable (h : s.Loaded i a b D) (hU : Margin i D U)
include h hU

/-- The room input is billed at finite order but supports
higher orders of spatial observations even after a time
difference quotient. Work on the whole segment. -/
lemma oscillation {r} (hr : Usable i r) (t) (ht : t ∈ I) (u) (hu : u ∈ I) :
    JetBoundOn 1000200 1 1 (s.proxy i r t - s.proxy i r u) univ (U * |t - u|) := by
  have cont z (hz : z ∈ I) := (h.toLit.whirl_smooth hz).continuous
  have hsub y : ‖(s.w t - s.w u) y‖ ≤ sourceCost i D * |t - u| :=
    (h.toLit.dt y).norm_sub (fun _ hz => h.source_all hU.base (Ico_subset_Icc_self hz) _) ht hu
  rw [proxy, proxy, ← BoxTheory.box_sub hr.pos (reach_pos i) (cont t ht) (cont u hu)]
  exact ((Ready.peek (i := i)).whole hr ((cont t ht).sub (cont u hu)) hsub).weaken
    (by bank [hU.base, hU.growth])

lemma holder (t) (ht : t ∈ I) (hafter : vpow (-3) i ≤ t - a) :
    HolderJetOn m 0.5 1 (s.q i t) (closedBall 0 (cabin i)) U := by
  have h9 := ((h.toLit.tame Ready.jets hU.base h.pace).after _ ht
    (duration_ok.trans hafter)).1
  have h5 : HolderJetOn m 0.5 1 (s.w t) univ U :=
    (h9.softer (by norm_num) (by norm_num)).weaken (by bank [hU.base, hU.growth])
  exact (h5.subset (subset_univ _)).congr fun _ hx => germ (mem_closedBall_zero_iff.mp hx)

lemma qjets (t) (ht : t ∈ I) : JetBoundOn m 1 1 (s.q i t) univ U :=
  fun _ _ =>
    (display_jet (by decide) ((h.jets hU.base ht).1.subset (subset_univ _))).weaken (by
      bank [hU.base, hU.growth, Display.one_le, display_K (i := i)])

lemma free (t) (ht : t ∈ I) (hs : ∀ x, ‖s.w t x‖ ≤ (big 302 i)⁻¹) :
    JetBoundOn 1 1 1 (biotSavart 0 (s.q i t)) univ ((big 301 i)⁻¹) := by
  have hc : Function.support (s.q i t) ⊆ closedBall 0 (rc i) :=
    Display.support.trans (closedBall_subset_closedBall (by bank))
  apply (Lens.small_bs hc (((h.qjets hU t ht).order (by decide)).weaken hU.cap) _
    (fun _ => Display.bound (h.toLit.whirl_smooth ht).continuous (fun _ _ => hs _))).weaken
  · bank [Display.one_le, display_K (i := i)]
  · bank [Display.one_le]

lemma warm : s.Warm i a b U where
  smooth _ ht := Display.smooth le_rfl (h.toLit.whirl_smooth ht)
  sol _ ht := Display.sol ((h.toLit.whirl_smooth ht).of_le (by decide)) (h.sol _ ht)
  support _ _ _ hx := mem_closedBall_zero_iff.mp (Display.support hx)
  jet := h.qjets hU
  cheap _ ht _ :=
    (Display.bound (h.toLit.whirl_smooth ht).continuous (fun _ _ => h.cheap _ ht _)).trans
      (by bank [Display.one_le, display_K (i := i)])
  dt := h.toLit.display_dt
  dot _ ht _ :=
    (Display.bound (h.toLit.source_cont ht) (fun _ _ => h.source_all hU.base ht _)).trans
      (by bank [hU.base, hU.growth, Display.one_le, display_K (i := i)])
  pde _ _ _ hx := display_pde hx
  holder := h.holder hU
  oscillation := h.oscillation hU
  free := h.free hU

end Span.Loaded

lemma preload (hU : Margin i D U) (h : s.Lit i I)
    (hh : ∀ t ∈ I, bcNorm (m + 10) (s.H t) ≤ D)
    (t) (ht : t ∈ I) (hafter : vpow (-3) i ≤ t - a) :
    JetBoundOn (m + 10) 1 1 (s.q i t) univ U := by
  have hw := ((h.tame Ready.gain hU.base hh).after t ht (duration_ok.trans hafter)).1.jetOn
  exact fun _ _ => (display_jet (by decide) (hw.subset (subset_univ _))).weaken
    (by bank [hU.base, hU.growth, Display.one_le, display_K (i := i)])

/-! ## Exterior -/

/-- Pay either positive-radius Biot–Savart (L or the deleted scale)
when every vorticity input it sees is tiny through one derivative. -/
lemma pay_bs {ℓ : ℝ} (hℓ : 0 < ℓ) (hh : ℓ ≤ L) {f : VF} {x}
    (hf : ContDiff ℝ ∞ f)
    (hj : JetBoundOn 1 1 1 f (closedBall x (3 * ℓ / 8)) (chilly 0.0102 i)) :
    JetBoundAt 1 1 1 (biotSavart ℓ f) x (tailPrice i / 2) := by
  apply (jetNorm_biotSavart_seen (hf.of_le (by decide))
    (by positivity) (.inl ⟨hℓ, le_rfl⟩) hj).weaken
  change chamberBSC * _ * _ ≤ _
  bank [hℓ, hh, chamberBSC_pos, Ready.bs (i := i)]

namespace Exterior

variable {r : ℝ} {seat : ℝ → R3 → Prop}
variable (hU : Margin i D U) (h : s.Loaded i a b D) (hc : s.Covered i a b r seat)

section
variable (ht : t ∈ Icc a b) {x : R3}
include hU h hc ht

/-- At exterior centers, interpolate on the deletion scale.
Square-root gain on the second jet suffices, as we start
exponentially small in a strictly higher power of V. -/
lemma jet_ball (hx : ‖x‖ ≤ 0.39 * L) (hs : ¬seat t x) :
    JetBoundOn 2 1 1 (s.w t) (closedBall x (r / 2)) (chilly 0.0104 i) := by
  intro y hy
  have h4 : JetBoundOn (2 * 2) 1 (r / 2) (s.w t) (closedBall y (r / 2)) (high 950 i) :=
    ((h.jets hU.base ht).1.weaken (hU.price_le.trans hU.cap) |>.order (by decide) |>.shrink
      (by pay [hc.usable.2])).subset (subset_univ _)
  have hr : 0 < r / 2 := half_pos hc.usable.pos
  have low z (hz : z ∈ closedBall y (r / 2)) :=
    hc.tail _ ht _ hx hs z (mem_closedBall.mpr
      ((dist_triangle z y x).trans
        ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)).trans (add_halves _).le)))
  have gain := h4.interp_half hr low
  apply ((gain.scale (a := big 351 i) (by bank)).shrink (by bank [hc.usable.1])).weaken
  bank [interpCost_pos 1, interpCost_one_le]

lemma jet_bad (hx : ‖x‖ ≤ 0.39 * L) (hs : ¬seat t x) :
    JetBoundAt 2 1 1 (s.w t) x (chilly 0.0104 i) :=
  jet_ball hU h hc ht hx hs _ (mem_closedBall_self (half_pos hc.usable.pos).le)

/-- All inputs used to create the exterior display are also exterior. -/
lemma footprint (hs : ¬seat t x) :
    JetBoundOn 2 1 1 (s.w t) (Display.footprint i x) (chilly 0.0104 i) := by
  intro y hy
  apply jet_bad hU h hc ht (hy.1.trans (by bank))
  rcases hy.2 with rfl | hout
  · exact hs
  · exact fun h => hout.not_ge (hc.small _ ht _ h)

lemma display_bad (hs : ¬seat t x) : JetBoundAt 2 1 1 (s.q i t) x (chilly 0.0103 i) :=
  (display_jet (by decide) (footprint hU h hc ht hs)).weaken (by
    bank [Display.one_le, display_K (i := i)])

lemma dot_bad (hs : ¬seat t x) : ‖s.qdot i t x‖ ≤ tailPrice i := by
  have hv := (h.jets hU.base ht).2.weaken (hU.price_le.trans hU.cap)
  have src y (hy : y ∈ Display.footprint i x) :=
    h.toLit.source_le ht (footprint hU h hc ht hs _ hy)
      ((hv.everywhere y).order (by decide))
  exact (Display.bound (h.toLit.source_cont ht) src).trans
    (by bank [Display.one_le, display_K (i := i)])

/-- Interior or exterior, the display difference is tiny. -/
lemma difference (hx : ‖x‖ ≤ 0.39 * L) :
    JetBoundAt 1 1 1 (s.q i t - s.w t) x (chilly 0.0102 i) := by
  by_cases hs : seat t x
  · apply (JetBoundAt.zero.weaken (by bank)).congr
    filter_upwards [germ (s := s) (t := t) (hc.small _ ht _ hs)] with y hy
    exact sub_eq_zero.mpr hy
  · exact (((display_bad hU h hc ht hs).sub
      (jet_bad hU h hc ht hx hs)).order (by decide)).weaken (by bank)

/-- Aperture comparison, no bad-set restriction. The deletion isn't
part of this estimate: the full chamber kernel can be used on both
sources, as the displayed source is compact in the small cabin's
surrounding cut; only their values through the observation horizon
can contribute. -/
lemma self_inside (hx : ‖x‖ ≤ 10 * rc i) :
    JetBoundAt 1 1 1 (biotSavart 0 (s.q i t) - biotSavart L (s.w t)) x (tailPrice i / 2) := by
  have hq := (h.warm hU).smooth _ ht
  have hw := h.toLit.whirl_smooth ht
  have hd : JetBoundOn 1 1 1 (s.q i t - s.w t) (closedBall x (3 * L / 8)) (chilly 0.0102 i) := by
    intro y hy
    exact difference hU h hc ht (Display.reach (by bank [hx]) hy)
  have hb := pay_bs (f := s.q i t - s.w t) (reach_pos i) le_rfl (hq.sub hw) hd
  rw [biotSavart_sub hq.continuous hw.continuous (.inl (reach_pos i))] at hb
  exact hb.congr ((Display.aperture (i := i) (by bank [hx])).sub (.refl ..))

lemma peek (hx : ‖x‖ ≤ 10 * rc i) (hs : ¬seat t x) :
    JetBoundAt 1 1 1 (biotSavart 0 (s.q i t) - s.proxy i r t) x (tailPrice i) := by
  have hj := jet_ball hU h hc ht (by bank [hx]) hs
  have hr := hc.usable.pos
  have hb := pay_bs (i := i) hr hc.usable.small (h.toLit.whirl_smooth ht)
    (((hj.subset (closedBall_subset_closedBall (by linarith only [hr]))).order
      (by decide)).weaken (by bank))
  rw [proxy, box, sub_sub_eq_add_sub, add_sub_right_comm]
  exact ((self_inside hU h hc ht hx).add hb).weaken (add_halves _).le

end

include hU h hc

lemma sealed_receipt : s.Sealed i a b r seat where
  q_tail _ ht _ hs := (display_bad hU h hc ht hs).weaken (by bank)
  dot_tail _ ht _ hs := dot_bad hU h hc ht hs
  self_fee _ ht _ hx := (self_inside hU h hc ht hx).weaken (by bank)
  peek _ ht _ hx hs := peek hU h hc ht hx hs

end Exterior

/-! ## Assemble the table -/

lemma table : Table i where
  warm h hs := hs.warm h
  sealedKit := Exterior.sealed_receipt
  preload := preload
  cargo := cargo
  display_sub := display_sub
  cheap_bs hc hj hs :=
    (Lens.small_bs (fun _ h => mem_closedBall_zero_iff.mpr (hc h)) hj (by bank) hs).weaken
      (by bank)

end

public theorem receipts [Chamber.TameTheory] [KernelTheory] :
    WStep () (: Deals) := by
  filter_upwards [eventually_isSeparated] with p hp
  intro _
  constructor
  filter_upwards [eventually_funded, ready] with i hi hr
  exact table

end StableCascade.CavityDisplay

end

end OAI.MathematicalPhysics.NavierStokes
