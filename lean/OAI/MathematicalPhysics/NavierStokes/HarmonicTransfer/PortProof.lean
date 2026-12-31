module

public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Agreement
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.Thicken
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Calculus.JointSpatial.DifferentiationUnderIntegral
import OAI.Analysis.Harmonic.SolidHarmonic.Algebra
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.ColOperators
import OAI.Analysis.Harmonic.SolidHarmonic.Recenter
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.GeoProof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.Port
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.TaylorMatching
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped ContDiff FastNormed FastVector FastCol FastRealJet FastVJet

/-! ## Choosing representatives of the solved port data -/

namespace PhysicalTransfer.Port

open Transfer Slot Filter
open scoped Topology

section Selection

variable [Scale] [Params] [Capacity]

/-- Enforce an early start on representatives wherever there is room. -/
theorem early {a : 𝓡} {a' : RepresentativeSequence ℝ} (ha : Represents a' a)
    {I : Set 𝓡} (hi : I ⊆ Iic last)
    {f : 𝓡 → Col (VJet degree)} (hf : RegularOn f collar)
    (e : ∀ s ∈ I, s ≤ a → f s = 0) (g : ∀ᶠ s in 𝓝 a, f s = 0) :
    ∃ f' : ℕ → Waveform, SMRepOn f' f I ∧
      (Ev i, ContDiff ℝ ∞ (f' i) ∧ ∀ s, s ≤ a' i → f' i s = 0) := by
  obtain ⟨q, hq, hcd⟩ := RegOn.exists_sMRepOn hf (Fringe.openRep_left collarWidth_pos _)
  have sub : I ⊆ collar := fun _ hs => le_mem_collar (hi hs)
  obtain ⟨l, u, hlu, zero⟩ := mem_nhds_iff_exists_Ioo_subset.mp g
  obtain ⟨m', m, hm, _, one, p⟩ := Preluding.cutoff ha (represents_reprSeq u) hlu.2
  refine ⟨fun i t => m' i t • q i t,
    ((hm.mono (subset_univ I)).smul (hq.mono sub)).congr (fun t ht => ?_), ?_⟩
  · dsimp only
    rcases le_or_gt u t with low | low
    · rw [one t low, one_smul]
    have ht : f t = 0 := by
      rcases le_total t a with h | h
      · exact e t ht h
      · exact zero ⟨hlu.1.trans_le h, low⟩
    rw [ht, smul_zero]
  · filter_upwards [p] with i hp
    exact ⟨hp.smooth.smul (hcd i), fun t ht => by rw [hp.left t ht, zero_smul]⟩

variable [Nominal] [Commission] [Event] [Stress] [Echo]

section
variable [HarmFrame] [Proper] [PreludeSeq] [PreludeRep]

theorem singularJ :
    ∃ f : ℕ → Waveform, SMRepOn f Event.J (Iic last) ∧
      (Ev i, ContDiff ℝ ∞ (f i) ∧ ∀ s, s ≤ (plans i).launch → f i s = 0) := by
  have zeroJ {s} (hs : s ≤ 1) (e : Nominal.fade s = 0) : Event.J s = 0 :=
    (Echo.warp.through s (hs.trans one_le_depth_zero)).trans (preWarp_eq_zero Echo.negative hs e)
  have low := launch_lt_one
  refine early PreludeRep.launch Subset.rfl (Echo.warp.reg.mono phi_collar)
    (fun _ _ hs => zeroJ (hs.trans low.le) (Proper.fade_early hs)) ?_
  have cap : Preluding.Cap Nominal.fade _ _ := ⟨Real.exp_pos _, Proper.fade_regular, Proper.fade⟩
  filter_upwards [gt_mem_nhds low, cap.before (fun _ => Proper.fade_early)] with t ht he
  exact zeroJ ht.le he

end

variable [Proper] [FarApart] [UserResponse] [Trims.TrimOperators]
  [Trims.Law] [UserLaw] [Paired] [Foundation]

-- Also clip around tBack (end of placement);
-- keep an exact zero there for switching.
theorem regularH :
    ∃ f : ℕ → Waveform, SMRepOn f Event.H slotSpan ∧
      (Ev i, ContDiff ℝ ∞ (f i) ∧ (∀ s, s ≤ 0.022 → f i s = 0) ∧
        ∀ᶠ t in 𝓝 (tempos i).tBack, f i t = 0) := by
  have cut : 0.022 ≤ TwoRegionControl.tBack :=
    (le_trans (by norm_num [TwoRegionControl.tReset]) TwoRegionControl.watch.reset_back.le)
  have pause {t} (l : 0.013 ≤ t) (h : t ≤ 0.022) :=
    Preluding.eventually_regularPort_eq_zero Echo.agree (lt_of_lt_of_le
      (by norm_num [TwoRegionControl.tUnpack]) l) (h.trans cut) (.inl h)
  have sep : (0.013 : 𝓡) ≤ 0.022 := by norm_num
  obtain ⟨f, hf, h⟩ := early (Represents.ofScientific ..)
    (show slotSpan ⊆ Iic last from fun _ hs => hs.2)
    Echo.reg (fun _ hs h => (pause hs.1 h).self_of_nhds) (pause sep le_rfl)
  have left : TwoRegionControl.tUnpack < TwoRegionControl.tBack :=
    lt_of_lt_of_le (by norm_num [TwoRegionControl.tUnpack]) cut
  obtain ⟨a, b, hab, zero⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Preluding.eventually_regularPort_eq_zero Echo.agree left le_rfl (.inr le_rfl))
  obtain ⟨l, al, lx⟩ := exists_between hab.1
  obtain ⟨r, xr, rb⟩ := exists_between hab.2
  have lr := lx.trans xr
  obtain ⟨L', L, hL, l0, l1, p⟩ := Preluding.cutoff (represents_reprSeq a) (represents_reprSeq l) al
  obtain ⟨R', R, hR, r0, r1, q⟩ := Preluding.cutoff (represents_reprSeq r) (represents_reprSeq b) rb
  refine ⟨fun i t => (1 - L' i t + R' i t) • f i t,
    ((((SMRepOn.one.sub hL).add hR).mono (subset_univ _)).smul hf).congr (fun t _ => ?_), ?_⟩
  · dsimp only
    rcases le_or_gt t a with lt | lt
    · rw [l0 t lt, r0 t (lt.trans (al.trans lr).le), sub_zero, add_zero, one_smul]
    rcases le_or_gt b t with gt | gt
    · rw [l1 t ((lr.trans rb).le.trans gt), r1 t gt, sub_self, zero_add, one_smul]
    rw [show Event.H t = 0 from zero ⟨lt, gt⟩, smul_zero]
  · filter_upwards [p, q, h, (represents_reprSeq l).lt represents_tBack lx,
      represents_tBack.lt (represents_reprSeq r) xr]
      with i p q h hl hr
    refine ⟨((contDiff_const.sub p.smooth).add q.smooth).smul h.1,
      fun t ht => by rw [h.2 t ht, smul_zero], ?_⟩
    filter_upwards [Icc_mem_nhds hl hr] with t ht
    rw [p.right t ht.1, q.left t ht.2, sub_self, zero_add, zero_smul]

theorem extract [PreludeSeq] [PreludeRep] [HarmFrame] : ∃ _ : PortsSeq, PortsRep := by
  obtain ⟨f, hf, h⟩ := regularH
  obtain ⟨g, hg, j⟩ := singularJ
  let this : PortsSeq := ⟨fun i => ⟨f i, g i⟩⟩
  exact ⟨this, hf, hg, h.mono (fun _ => And.left), j.mono (fun _ => And.left),
    h.mono (fun _ h => h.2.2), h.mono (fun _ h => h.2.1), j.mono (fun _ => And.right)⟩

end Selection

public theorem choose [HarmFrame] :
    WStep (FarApart Proper Echo PreludeRep Trims.Law UserLaw Paired Foundation)
      (PortsSeq : PortsRep) := by
  filter_upwards
  intros
  exact extract

end PhysicalTransfer.Port

/-! ## Port readings and transfer: their meanings and smooth representatives

The readings through time need to work smoothly to high derivatives.
Harmonic readers are smooth integration against a compactly supported
kernel; to prove tameness we can charge the derivative of an integral
to that of a worst integrand slice.
-/

/-! ### Harmonic readings on representatives -/

section Integral
open _root_.MeasureTheory
variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [OpensMeasurableSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure A} [IsFiniteMeasureOnCompacts μ] {K : Set A}

theorem smooth_setIntegral {f : A → E → F} (hK : IsCompact K)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => ∫ a in K, f a x ∂μ) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    ((cxOn_of_contDiff hf).smoothIntegrand le_rfl hK isOpen_univ).contDiffAt trivial

theorem charge {f : A → E → F} (hK : IsCompact K) (ne : K.Nonempty)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) (x : E) :
    ∃ a ∈ K,
      ‖iteratedFDeriv ℝ k (fun y => ∫ b in K, f b y ∂μ) x‖ ≤
        ‖iteratedFDeriv ℝ k (f a) x‖ * ‖μ.real K‖ := by
  have hc : SpatialContDiffOn ∞ f (K ×ˢ univ) := cxOn_of_contDiff hf
  have hd : ContinuousOn (fun a => iteratedFDeriv ℝ k (f a) x) K :=
    (hc.cont k (nat_le_infty k)).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ha => ⟨ha, trivial⟩)
  obtain ⟨a, ha, h⟩ := hK.exists_isMaxOn ne hd.norm
  refine ⟨a, ha, ?_⟩
  rw [(hc.smoothIntegrand le_rfl hK isOpen_univ).iter_integral trivial (nat_le_infty k),
    Real.norm_of_nonneg measureReal_nonneg]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (fun b hb => h hb)

theorem tame_setIntegral [Scale] {f : ℕ → A → E → F} {x : ℕ → E}
    (hK : IsCompact K) (ne : K.Nonempty)
    (hf : Ev i, ContDiff ℝ ∞ (Function.uncurry (f i)))
    (ht : ∀ a : ℕ → A, (Ev i, a i ∈ K) → TameAt (fun i => f i (a i)) x) :
    TameAt (fun i y => ∫ a in K, f i a y ∂μ) x where
  contDiffAt k := hf.mono fun _ h =>
    ((smooth_setIntegral hK h).of_le (nat_le_infty k)).contDiffAt
  poly k := by
    obtain ⟨a, h⟩ := holds_exists.mp
      (hf.mono fun i hi => charge (μ := μ) hK ne hi k (x i))
    obtain ⟨ha, h⟩ := holds_and.mp h
    exact ((ht a ha).poly k).mul_bound (PolyGrowth.const (μ.real K)) h

omit [NormedSpace ℝ A] [MeasurableSpace A] [OpensMeasurableSpace A] [NormedSpace ℝ E] in
theorem bounded_poly [Scale] (a : ℕ → A) (hK : IsCompact K)
    (ha : Ev i, a i ∈ K) {f : A → E} (hf : Continuous f) :
    PolyGrowth (fun i => f (a i)) := by
  obtain ⟨R, h⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (PolyGrowth.const R).mono (ha.mono fun _ hi => (h _ hi).trans (le_abs_self _))

end Integral

namespace VJet.Reader

open _root_.MeasureTheory Metric

variable (s : VJet.Reader) [HarmFrame] (d : ℕ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem joint {v : E → R3 → R3} (hv : ContDiff ℝ ∞ (Function.uncurry v)) :
    ContDiff ℝ ∞ (fun p : R3 × E => s.realKernel d p.1 (v p.2 p.1)) :=
  ((s.smooth d).comp contDiff_fst).clm_apply (hv.comp (contDiff_snd.prodMk contDiff_fst))

theorem realApply_eq (v : R3 → R3) :
    s.realApply d v = ∫ x in closedBall (0 : R3) 2, s.realKernel d x (v x) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · cases s <;> rfl
  intro x hx
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [VJet.Reader.realKernel_zero _ _ hx]; rfl

theorem smooth_realApply {v : E → R3 → R3} (hv : ContDiff ℝ ∞ (Function.uncurry v)) :
    ContDiff ℝ ∞ (fun t => s.realApply d (v t)) := by
  simp only [realApply_eq]
  exact smooth_setIntegral (isCompact_closedBall ..) (Reader.joint s d hv)

variable [Scale] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => E)] [ModelNorm X (fun _ => E)]

theorem sm_apply {S : Set X} {v : X → AsymptoticVector3 → AsymptoticVector3} {w : ℕ → E → R3 → R3}
    (h : SMRepOn (fun i => Function.uncurry (w i))
      (fun p : X × CEu 3 => CEu.ofVc (v p.1 p.2.toVc)) (S ×ˢ univ))
    (hw : Ev i, ContDiff ℝ ∞ (Function.uncurry (w i))) :
    SMRepOn (fun i t => s.realApply d (w i t)) (fun t => s.apply d (v t)) S where
  repOn t z hz ht := by
    refine s.represents_apply d (hw.mono fun _ h' =>
      (h'.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn) ?_
    intro a x _ ha
    exact Rep.ofEuclid (h.repOn (z := (z, CEu.ofVc x)) (x := fun i => (t i, a i))
      ⟨hz, trivial⟩ ⟨ht, Rep.toEuclid ha⟩)
  tameOn t z hz ht := by
    simp only [realApply_eq]
    have hK := isCompact_closedBall (0 : R3) 2
    apply tame_setIntegral hK (nonempty_closedBall.mpr (by norm_num))
      (hw.mono fun _ => Reader.joint s d)
    intro a ha
    have hp := bounded_poly a hK ha continuous_id
    obtain ⟨x, hx⟩ := (poly_iff_represents (X := CEu 3)).mp hp
    apply TameAt.map (bounded_poly a hK ha (s.smooth d).continuous)
    exact TameAt.comp (f := fun i y => (y, a i))
      (h.tameOn (z := (z, x)) ⟨hz, trivial⟩ ⟨ht, hx⟩)
      ((TameAt.id ht.poly).prodMk (TameAt.const hp))

end VJet.Reader

/-! ### Frame changes and jet transfer on representatives -/

namespace Asymptotic.SMRepOn

open HarmProof VJet

variable [Scale] {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Model X (fun _ => E)] {S : Set X} {d : ℕ}
  {j : X → Col (VJet d)} {j' : ℕ → E → VJet d}
  {p : X → AsymptoticVector3} {p' : ℕ → E → R3} {r n : 𝓡} {r' n' : ℕ → ℝ}

theorem jet_scale (hj : SMRepOn j' j S) (hr : Represents r' r) :
    SMRepOn (fun i x => VJet.scale (r' i) (j' i x)) (fun x => VJet.cscale r (j x)) S :=
  action_smooth (Y := Col (VJet d)) (poly_scale d).rep (.const hr) hj (mapsTo_univ ..)

theorem jet_scaleOut (hj : SMRepOn j' j S) (hr : Represents r' r) (ne : r ≠ 0) :
    SMRepOn (fun i x => VJet.scaleOut (r' i) (j' i x)) (fun x => VJet.cscaleOut r (j x)) S := by
  simp only [VJet.scaleOut_eq, VJet.cscaleOut, smul_apply]
  exact (SMRepOn.const ((hr.inv ne).pow 3)).smul (jet_scale hj (hr.inv ne))

theorem jet_down [VJet.Translation] (hj : SMRepOn j' j S) (hn : Represents n' n) (ne : n ≠ 0)
    (hp : SMRepOn p' (fun x => CEu.ofVc (p x)) S) :
    SMRepOn (fun i x => VJet.down (n' i) (p' i x) (j' i x))
      (fun x => VJet.cdown n (p x) (j x)) S := by
  simp only [VJet.cdown, VJet.down, smul_apply, ContinuousLinearMap.comp_apply, ctranslate_action]
  have h := action_smooth (Y := Col (VJet d)) (VJet.poly_translate d).rep hp hj (mapsTo_univ ..)
  exact (SMRepOn.const (hn.inv ne)).smul (jet_scale h (hn.inv ne))

theorem jet_up [HarmShift] (hj : SMRepOn j' j S) (hn : Represents n' n) (ne : n ≠ 0)
    (hp : SMRepOn p' (fun x => CEu.ofVc (p x)) S) :
    SMRepOn (fun i x => VJet.up (n' i) (p' i x) (j' i x)) (fun x => VJet.cup n (p x) (j x)) S := by
  simp only [VJet.cup, VJet.up, smul_apply, ContinuousLinearMap.comp_apply, ctranslateOut_action]
  exact (SMRepOn.const hn).smul (action_smooth (VJet.poly_translateOut d).rep hp.neg
    (jet_scaleOut hj hn ne) (mapsTo_univ ..))

end Asymptotic.SMRepOn

namespace PhysicalTransfer.Port

/-! ### Measurements

Here we prove `Readings`: the real jet outputs have the stated
physical meanings. This uses actual identities and spatial clearance
for the real layer. For instance the cavity field is genuinely harmonic
near the center, and delivery gives its Taylor coefficients.
-/

section Measurements

open Metric

variable [Params] [Capacity] {u : Regime} {m : Prelude} {τ : ℝ} {v : Vel}

theorem descends [HarmTheory] (p : Ports) (s x) :
    VJet.eval (u.descend p s) x =
      u.n⁻¹ • u.regular p (u.phi s) (u.center (u.phi s) + u.rStar • x) := by
  unfold Regime.descend Regime.regular Regime.eval
  rw [VJet.eval_down, smul_add, smul_smul, Regime.rStar, div_eq_mul_inv,
    ← mul_assoc, inv_mul_cancel₀ u.Rc_pos.ne', one_mul]

open Filter in
theorem reads_cavity [HarmTheory] [HarmFrame] (hv : Layer.BiotLaw u m v)
    (hm : m.launch ≤ u.issue) (s : ℝ) (hs : s ∈ u.slot) (j) (hj : j ≤ degree) :
    iteratedFDeriv ℝ j (VJet.eval (u.delivered τ v s)) 0 =
      iteratedFDeriv ℝ j (u.cavity τ v s) 0 := by
  let t := u.phi s
  have he := (u.phi_mem hs).1
  have ht : t ∈ Icc m.launch u.last := ⟨hm.trans he, (u.phi_mem hs).2⟩
  have pot : IsPotentialOn (u.cavity τ v s) (ball 0 (1 / 8)) := by
    intro x hx
    let y := u.center t + u.rStar • x
    have hy : ∀ᶠ z in nhds y, ¬Layer.region u t z := by
      have hm' : ‖y - u.center t‖ < 0.22 * u.rStar := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg u.rStar_pos.le, mul_comm]
        exact mul_lt_mul_of_pos_right ((mem_ball_zero_iff.mp hx).trans (by norm_num)) u.rStar_pos
      have hh := ((continuous_id.sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds hm'))
      exact hh.mono fun _ hz h => (h.2 he).not_gt hz
    exact (((hv.pot_combo ht τ hy).add (.const u.boost y)).smul u.n⁻¹).rescale
  rw [Regime.delivered, VJet.readInAt, VJet.inAt_taylor _ (by norm_num) pot,
    VJet.scale_scale, mul_div_cancel₀ _ (by norm_num), VJet.scale_one]
  exact VJet.deriv_taylor _ (pot _ (mem_ball_self (by norm_num))) hj

theorem ascends [HarmShift] (p : Ports) (s : ℝ) :
    ExteriorJet (u.ascend p s)
      (fun x => u.n • VJet.outer (p.J (u.psi s)) (u.n • (x - u.center s))) := by
  let j := u.n • VJet.scaleOut u.n (p.J (u.psi s))
  let o := -u.center s
  have e : u.ascend p s = VJet.translateOut o j := by
    rw [Regime.ascend, VJet.up, smul_apply, ContinuousLinearMap.comp_apply]
    exact (map_smul _ _ _).symm
  have e' (x) : u.n • VJet.outer (p.J (u.psi s)) (u.n • (x - u.center s)) =
      VJet.outer j (o + x) := by
    rw [sub_eq_neg_add, ← VJet.outer_scaleOut _ u.n_pos, VJet.outer, VJet.outer]
    exact (map_smul _ _ _).symm
  rw [e, funext e']
  exact VJet.expansion_translateOut j o

open Layer

theorem reads_source [Spec] [HarmTheory] [HarmShift] [KernelTheory]
    {p : Ports} (hv : LayerOK u m p v) (hm : Tuned u m) (s : ℝ) (hs : s ∈ u.slot) :
    ExteriorJet (u.broadcast m τ v s) (v.source m τ s) := by
  suffices h : VJet.Decays (v.source m τ s) u.readRad from
    VJet.expansion u.readRad_pos h degree
  rcases le_total s m.launch with he | he
  · have hz : v.source m τ s = fun _ => 0 := by
      funext x
      rw [Vel.source, hm.fade_zero s he, zero_smul]
    rw [hz]
    exact ⟨fun _ _ => .const .., Asymptotics.isBigO_zero _ _⟩
  obtain ⟨inc, -, L, hL⟩ := hv.data
  have tube := hL.laws s ⟨he, hs.2⟩
  have supp {f : ℝ → R3 → R3} {r} (hr : r ≤ 8) (hf : Core L s r f) :
      Function.support (f s) ⊆ closedBall 0 u.readRad := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hf x (subset_closure hx)
    refine mem_closedBall_zero_iff.mpr
      ((tube.inside q ?_).1.trans (half_le_self u.readRad_pos.le))
    exact hq.trans_le hr
  have d : VJet.Decays (v.b s) u.readRad := by
    rw [hL.induced]
    exact VJet.biotSavart_decays u.readRad_pos
      (hL.vorticity.comp (contDiff_const.prodMk contDiff_id))
      (supp (by norm_num) tube.small_core) (funext (hL.div s))
  have d1 : VJet.Decays (v.b1 s) u.readRad := by
    rw [hL.induced1]
    exact VJet.biotSavart_decays u.readRad_pos
      (hL.variation.comp (contDiff_const.prodMk contDiff_id))
      (supp (by norm_num) tube.variation_core) (funext (hL.div1 s))
  exact (d.add (d1.smul τ)).smul (m.fade s)

theorem readings [Spec] [HarmTheory] [HarmFrame] [HarmShift] [KernelTheory]
    {p : Ports} (hm : Tuned u m) (hv : LayerOK u m p v) : Readings u m τ p v where
  delivered := reads_cavity hv.toBiotLaw
    ((hm.launch.2.trans (show (0.30 : ℝ) < 1 by norm_num)).trans u.one_lt_issue).le
  descend := descends p
  broadcast := reads_source hv hm
  ascend := ascends p

end Measurements

/-! ### Representatives for the four operations -/

section Operations

open Slot Transfer

variable [Scale] [Capacity]

structure Realizes (f : ℕ → Waveform) (g : 𝓡 → Col (VJet degree)) : Prop where
  smooth : Ev i, ContDiff ℝ ∞ (f i)
  sm : SMRepOn f g slotSpan

theorem read [HarmFrame] {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {w : ℕ → ℝ → R3 → R3}
    (hw : SmoothField w)
    (hv : RepField w v slotSpan) {r' : ℕ → ℝ} {r : 𝓡} (hr : Represents r' r) (s : VJet.Reader) :
    Realizes (fun i t => s.realApply degree (fun x => w i t (r' i • x)))
      (fun t => s.apply degree (fun x => v t (r • x))) := by
  have hd : Ev i, ContDiff ℝ ∞ (fun p : ℝ × R3 => w i p.1 (r' i • p.2)) :=
    hw.mono fun i h => h.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (r' i)))
  refine ⟨hd.mono fun _ h => VJet.Reader.smooth_realApply s degree h, ?_⟩
  apply VJet.Reader.sm_apply s _ _ hd
  exact hv.comp (SMRepOn.id.fst.prodMk ((SMRepOn.const hr).smul SMRepOn.id.snd))
    (fun _ h => ⟨h.1, trivial⟩)

variable [Params] [Event] [PortsSeq]

theorem descend [HarmTheory] [Nominal] [Proper] [PreludeSeq] [PortsRep] :
    Realizes (fun i => (tempos i).descend (ports i)) (fun s =>
      down (phi s) (Event.H (phi s))) where
  smooth := by
    filter_upwards [PortsRep.smooth_H] with i h
    let u := tempos i
    unfold Regime.descend
    simp only [VJet.down, smul_apply, ContinuousLinearMap.comp_apply]
    have t := ((VJet.contDiff_translate degree).of_le (show ∞ ≤ _ from le_top)).comp
      ((u.center_cd.comp u.phi_cd).const_smul u.Rc⁻¹)
    exact (contDiff_const.clm_apply (t.clm_apply (h.comp u.phi_cd))).const_smul _
  sm := by
    have g := sm_phi.mono (subset_univ slotSpan)
    apply Asymptotic.SMRepOn.jet_down _ represents_n Nscl_pos.ne'
    · exact (SMRepOn.const (represents_Rc.inv Rc_pos.ne')).smul (sm_center.comp_univ g)
    · exact PortsRep.H.comp g fun _ hs => span_sub_slot (slot_child hs)

theorem ascend [HarmShift] [PreludeSeq] [PortsRep] :
    Realizes (fun i => (tempos i).ascend (ports i)) (fun s => up s (Event.J (psi s))) where
  smooth := by
    filter_upwards [PortsRep.smooth_J] with i h
    unfold Regime.ascend
    simp only [VJet.up, smul_apply, ContinuousLinearMap.comp_apply]
    have t := (VJet.contDiff_translateOut degree).comp (tempos i).center_cd.neg
    exact (t.clm_apply (contDiff_const.clm_apply (h.comp (tempos i).psi_cd))).const_smul _
  sm := by
    have h : MapsTo psi slotSpan (Iic last) := fun _ hs => (psi_mono hs.2).trans_eq psi_last
    exact Asymptotic.SMRepOn.jet_up
      (PortsRep.J.comp (sm_psi.mono (subset_univ _)) h) represents_n Nscl_pos.ne'
      (sm_center.mono (subset_univ _))

variable [Nominal] [Stress] [PreludeSeq] [TauSeq] [VelSeq]

theorem broadcast_rep [HarmFrame] [SceneRep] :
    Realizes (fun i => (tempos i).broadcast (plans i) (taus i) (vels i)) broadcast := by
  have hv : RepField _ source slotSpan :=
    SceneRep.source.mono fun _ h => ⟨h.1.2, trivial⟩
  have g := read SceneRep.smooth_source hv represents_readRad .shell
  refine ⟨g.smooth.mono fun i h => ?_, Asymptotic.SMRepOn.jet_scaleOut g.sm
    (Represents.one.div represents_readRad (cpowN_pos _).ne')
      (div_ne_zero one_ne_zero (cpowN_pos _).ne')⟩
  unfold Regime.broadcast VJet.readOutAt
  exact contDiff_const.clm_apply h

theorem delivered_rep [HarmFrame] [SceneRep] [Proper] :
    Realizes (fun i => (tempos i).delivered (taus i) (vels i)) delivered := by
  let w i := (tempos i).cavity (taus i) (vels i)
  obtain ⟨hv, hw⟩ : RepField w reading slotSpan ∧ SmoothField w :=
    represents_child represents_rStar SceneRep.combo SceneRep.smooth_combo
  unfold delivered
  simp only [inhale_reading]
  have r : Represents (fun _ => 1 / 8) (1 / 8 : 𝓡) :=
    Represents.one.div (Represents.ofNat 8) (by norm_num)
  have g := read hw hv r .ball
  refine ⟨g.smooth.mono fun i h => ?_, Asymptotic.SMRepOn.jet_scale g.sm
    (Represents.one.div r (by norm_num))⟩
  unfold Regime.delivered VJet.readInAt
  exact contDiff_const.clm_apply h

end Operations

/-! ## Matching estimates and conclusion -/

section Estimates

/-! ### Clocks and last truncation -/

def brake (y : ℝ) := Real.smoothTransition (3 - 2000 * y)

theorem brake_cd : ContDiff ℝ ∞ brake :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem freeze_der (x : ℝ) : HasDerivAt freeze (brake x) x :=
  intervalIntegral.integral_hasDerivAt_right (brake_cd.continuous.intervalIntegrable ..)
    brake_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    brake_cd.continuous.continuousAt

theorem freeze_deriv : deriv freeze = brake :=
  funext fun x => (freeze_der x).deriv

theorem freeze_cd : ContDiff ℝ ∞ freeze :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (freeze_der x).differentiableAt,
    freeze_deriv.symm ▸ brake_cd⟩

-- The fixed real freeze works; apply FTC for tameness, since its
-- derivative is the simpler fixed brake function.
theorem sm_freeze [Scale] : SMRep (fun _ => freeze) Slot.freeze := by
  have a : Represents (fun _ => 3) (3 : 𝓡) := Represents.ofNat 3
  have b : Represents (fun _ => 2000) (2000 : 𝓡) := Represents.ofNat 2000
  have g : SMRep (fun _ => brake) (fun y => cstep (3 - 2000 * y)) :=
    sm_cstep.comp_univ ((SMRepOn.const a).sub ((SMRepOn.const b).mul .id))
  have h : RepOn (fun _ => freeze) Slot.freeze univ :=
    fun _ _ _ hx => (g.mono (subset_univ _)).repOn.intervalIntegral Represents.zero hx
      (holds_of_all fun _ => brake_cd.continuous.continuousOn)
  refine ⟨fun x z hz hx =>
    ⟨fun k => holds_of_all fun _ => (contDiff_infty.mp freeze_cd k).contDiffAt,
      fun k => ?_⟩, h⟩
  cases k with
  | zero =>
    apply (h hz hx).poly.mono
    exact holds_of_all fun i => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero]
  | succ k =>
    apply ((g.tameOn hz hx).poly k).mono
    exact holds_of_all fun i => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_succ', freeze_deriv]

theorem freeze_low {x : ℝ} (hx : x ≤ 0.001) : freeze x = x := by
  have h : EqOn brake (fun _ => 1) (uIcc 0 x) := by
    intro y hy
    have : y ≤ 0.001 := hy.2.trans (max_le (by norm_num) hx)
    exact Real.smoothTransition.one_of_one_le (by linarith)
  unfold freeze
  change (∫ y in 0..x, brake y) = x
  rw [intervalIntegral.integral_congr h]
  simp

theorem freeze_positive {x : ℝ} (hx : 0 ≤ x) : freeze x ∈ Icc 0 x := by
  refine ⟨intervalIntegral.integral_nonneg hx (fun _ _ => Real.smoothTransition.nonneg _), ?_⟩
  calc
    _ ≤ ∫ _ in 0..x, (1 : ℝ) := intervalIntegral.integral_mono hx
      (brake_cd.continuous.intervalIntegrable ..) intervalIntegrable_const
      (fun _ => Real.smoothTransition.le_one _)
    _ = _ := by simp

theorem sm_warp [Scale] [Params] : SMRep (fun i => (tempos i).warp) Slot.warp := by
  have iter {g : ℕ → ℝ → ℝ} {f : 𝓡 → 𝓡} (hf : SMRep g f) (k : ℕ) :
      SMRep (fun i => (g i)^[k]) f^[k] := by
    induction k with
    | zero => exact .id
    | succ k ih => exact ih.comp_univ hf
  exact (iter sm_phi depth).comp_univ (sm_freeze.comp_univ (iter sm_psi depth))

open Filter Function

section
variable [p : Params] (u : Regime)

theorem warp_rest {s} (hs : s ≤ u.threshold) : u.warp =ᶠ[nhds s] id := by
  have h : s < u.phi^[depth] 0.001 :=
    hs.trans_lt (u.phi_strictMono.iterate _ (by norm_num))
  filter_upwards [gt_mem_nhds h] with t ht
  have low := ((u.psi_strictMono.monotone.iterate depth) ht.le).trans_eq
    (LeftInverse.iterate u.psi_phi depth _)
  rw [Regime.warp, freeze_low low]
  exact LeftInverse.iterate u.phi_psi depth t

theorem delay : u.DelayOK := by
  have mono := u.phi_strictMono.monotone
  have h : aStar ≤ u.phi 0 := by norm_num [Regime.phi, aStar]
  have rise := mono.monotone_iterate_of_le_map (x := 0) ((by norm_num [aStar] : 0 ≤ aStar).trans h)
  refine ⟨?_, ?_, fun hs => (warp_rest u hs).eq_of_nhds, ?_⟩
  · have iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ f^[k] := by
      induction k with
      | zero => exact contDiff_id
      | succ k ih => exact ih.comp hf
    exact (iter u.phi_cd _).comp (freeze_cd.comp (iter u.psi_cd _))
  · intro s hs
    rcases le_total s u.threshold with he | he
    · exact (warp_rest u he).eq_of_nhds.symm ▸ hs
    have pos : 0 ≤ u.psi^[depth] s :=
      (LeftInverse.iterate u.psi_phi depth 0).symm.trans_le
        (u.psi_strictMono.monotone.iterate _ he)
    obtain ⟨hp, hle⟩ := freeze_positive pos
    have t : aStar ≤ u.threshold := h.trans (rise (show 1 ≤ depth from p.K_pos _))
    exact ⟨t.trans (mono.iterate _ hp),
      (mono.iterate depth hle).trans ((LeftInverse.iterate u.phi_psi depth s).trans_le hs.2)⟩
  · intro j hj s hs
    have g : MapsTo u.phi u.slot u.slot := fun _ hx =>
      ⟨h.trans (mono ((show 0 ≤ aStar by norm_num [aStar]).trans hx.1)), (u.phi_mem hx).2⟩
    refine ⟨g.iterate j ⟨hs.1, hs.2.trans u.issue_lt_last.le⟩, ?_⟩
    have hm : s ≤ u.phi^[2] 0 := hs.2.trans (mono h)
    exact (mono.iterate _ hm).trans ((iterate_add_apply _ j 2 _).symm.trans_le (rise hj))

end

/-! ### Export estimates -/

open Slot Transfer
open Real (exp)

variable [Scale]

theorem unique : UniqueDiffOn 𝓡 slotSpan :=
  col_uniqueDiffOn_Icc ((by norm_num : (0.013 : 𝓡) < 1).trans one_lt_last)

theorem span_sub : slotSpan ⊆ Icc 0 last :=
  Icc_subset_Icc_left (by norm_num)

variable [p : Params] [Spec] [Capacity]

/-- A zero in Col means the derivatives meet any requested
power precision on the real slots. -/
theorem ripple {f : ℕ → Waveform}
    (hf : SMRepOn f (fun _ : 𝓡 => (0 : Col (VJet degree))) slotSpan) :
    Ev i, Ripple (tempos i) (f i) (tempos i).slot := by
  refine test_range fun j _ => test_Icc represents_aStar represents_last fun x z hx hz _ => ?_
  have hp := lt_min (inv_pos.mpr (cpowN_pos (p.B 1000))) (cpowN_pos (-Spec.a))
  refine ((SMRepOn.iteratedDeriv hf unique j).repOn hz hx).ev_bound
    (represents_acc.min represents_fine) hp.le ?_
  rw [cds_zero, norm_zero]
  exact norm_pos_iff.mpr hp.ne'

omit [Scale] in
theorem shorter (u : Regime) {j raw : Waveform}
    (h : Ripple u (j - raw ∘ u.warp) u.slot) :
    Ripple u (j - raw) (u.slot ∩ Iic u.threshold) := by
  intro k hk s hs
  have e : j - raw ∘ u.warp =ᶠ[nhds s] j - raw :=
    EventuallyEq.refl _ _ |>.sub ((warp_rest u hs.2).fun_comp raw)
  exact e.iteratedDeriv_eq k ▸ h k hk s hs.1

variable [FarApart]

-- Caps with depth-dependent radius + a uniform first derivative
-- bound export as such. Compare depth clock to the real lag gauge.
theorem budget {f : ℕ → Waveform} {g : 𝓡 → Col (VJet degree)}
    (hf : SMRepOn f g slotSpan) {a b : ℝ}
    (ha : a < exp (p.B 980)) (hb : b < exp (p.B 980))
    (hg : ∀ s ∈ slotSpan, JetBound (stepsAt s) g s a)
    (hd : ∀ s ∈ slotSpan, ‖deriv g s‖ ≤ b) :
    Ev i, PortBudget (tempos i) (f i) := by
  have lip : Ev i, ∀ s ∈ (tempos i).slot, ‖deriv (f i) s‖ ≤ (tempos i).P 980 := by
    refine test_Icc represents_aStar represents_last fun x z hx hz _ => ?_
    have r := SMRepOn.iteratedDeriv_represents hf unique hx hz (hg z hz).reg 1
    simp only [iteratedDeriv_one, List.replicate_one,
      cds_singleton, dirDerivWithin, fderivWithin_univ] at r
    exact r.ev_bound (represents_P _) (cpowN_pos _).le ((hd z hz).trans_lt (by rwa [norm_cpowN]))
  have ds : Ev i, ∀ j ≤ Spec.k, ∀ s ∈ (tempos i).slot,
      ‖iteratedDeriv j (f i) s‖ ≤ (tempos i).P 980 *
        ((tempos i).P 980 / (tempos i).lag s) ^ j := by
    refine test_range fun j _ => test_Icc represents_aStar represents_last fun x z hx hz _ => ?_
    let D := max (scalePowerNorm 4) (rapid z)
    have e : stepsAt z = Metric.closedBall 0 D⁻¹ :=
      Set.ext fun _ => mem_closedBall_zero_iff.symm
    have hp := cpowN_pos (p.B 980)
    have hl : 0 < lagC z :=
      lt_max_of_lt_right (inv_pos.mpr (pow_pos Nscl_pos _))
    have hD : 0 < D := lt_max_of_lt_left (Real.exp_pos _)
    apply SMRepOn.norm_iteratedDeriv hf unique hx hz (e ▸ hg z hz) hD
      ((represents_P _).mul (((represents_P _).div (lag_represents hx) hl.ne').pow _))
      (mul_pos hp (pow_pos (div_pos hp hl) _)).le
    rw [norm_mul, norm_pow, norm_div, norm_cpowN]
    refine (mul_lt_mul_of_pos_right ha (pow_pos hD _)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le ?_ _) (Real.exp_pos _).le)
    rw [le_div_iff₀ (norm_pos_iff.mpr hl.ne'), mul_comm]
    exact (lag_cost (span_sub hz) (A := scalePowerNorm 4) (by trop [])).trans (by trop [])
  filter_upwards [lip, ds] using fun _ => PortBudget.mk

-- The measurement laws now suffice; use the exact Col matches
-- (including exact match after last truncation), plus the Col
-- error bound before last truncation.
theorem complete [Nominal] [Commission] [Stress] [Event] [Echo]
    [PreludeSeq] [TauSeq] [PortsSeq] [VelSeq] [PortsRep]
    [Proper] [SceneRep] [Tuning] [Layer.Law]
    [HarmTheory] [HarmFrame] [HarmShift] [KernelTheory] : PortLaw where
  matches_ports := by
    have reads : Ev i, Readings (tempos i) (plans i) (taus i) (ports i) (vels i) := by
      filter_upwards [Tuning.tuned, Layer.Law.result] using fun _ => readings
    have sm : Ev i, ReadSmooth (tempos i) (plans i) (taus i) (ports i) (vels i) := by
      filter_upwards [delivered_rep.smooth, descend.smooth, broadcast_rep.smooth, ascend.smooth]
        using fun _ => ReadSmooth.mk
    have regular := delivered_rep.sm.add descend.sm
    have singular : SMRepOn
        (fun i => (tempos i).raw (plans i) (taus i) (ports i) (vels i))
        (Match.preWarp broadcast Event.J) slotSpan :=
      broadcast_rep.sm.add ascend.sm

    have hc : slotSpan ⊆ collar := fun _ hs => le_mem_collar hs.2
    have he := phi_collar.mono_left hc
    have hj := PortsRep.J.mono (show slotSpan ⊆ Iic last from fun _ hs => hs.2)

    have jH := budget PortsRep.H (by trop []) (by trop [])
      (fun s hs => Echo.jet s (hc hs)) (fun s hs => Echo.der s (hc hs))
    have a : Match.emitAmp < exp (p.B 980) := by trop []
    have b : scalePowerNorm 12 < exp (p.B 980) := by trop []
    have jJ := budget hj a b (fun s hs => Echo.sing s (hc hs))
      (fun s hs => Echo.warp.der s (he hs))
    have jRaw := budget singular a b (fun s hs => Echo.warp.jet_pre s (hc hs))
      (fun s hs => Echo.warp.der_pre s (hc hs))

    have late : Ev i, ∀ s ∈ Icc 0.75 (tempos i).last,
        ‖(ports i).H s‖ ≤ (tempos i).n ^ (-2.2 : ℝ) := by
      refine test_Icc (Represents.ofScientific ..) represents_last fun _ z hx hz _ => ?_
      have hz' : z ∈ slotSpan := ⟨le_trans (by norm_num) hz.1, hz.2⟩
      exact (PortsRep.H.repOn hz' hx).ev_bound (represents_n_rpow _) (cpowN_pos _).le
        ((Echo.late_return_bound z (hc hz') hz.1).trans_lt (by trop []))
    have ext : Ev i, ∀ s ∈ (tempos i).slot, ‖(ports i).J s‖ ≤ (tempos i).n ^ (-0.78 : ℝ) :=
      test_Icc represents_aStar represents_last fun _ z hx hz _ =>
        (hj.repOn hz hx).ev_bound (represents_n_rpow _) (cpowN_pos _).le
          ((Echo.sing z (hc hz)).norm.trans_lt (by trop []))

    have mH := ripple ((PortsRep.H.sub regular).congr fun s hs =>
      (sub_eq_zero.mpr (Echo.exact_eq s (span_sub hs))).symm)
    have hw : MapsTo warp slotSpan slotSpan := fun s hs =>
      ⟨(warp_through (show (0.013 : 𝓡) ≤ _ from
          (by norm_num : (0.013 : 𝓡) ≤ 1).trans one_le_depth_zero)).symm.trans_le
        (warp_mono hs.1), (warp_le s).trans hs.2⟩
    have mJ := ripple ((hj.sub (singular.comp (sm_warp.mono (subset_univ _)) hw)).congr
      fun s hs => (sub_eq_zero.mpr (Echo.warp.exact_warp s (he hs))).symm)

    have err : Ev i, ∀ s ∈ (tempos i).slot,
        ‖(ports i).J s - (tempos i).raw (plans i) (taus i) (ports i) (vels i) s‖ ≤
          (tempos i).acc := by
      refine test_Icc represents_aStar represents_last fun x z hx hz _ =>
        ((hj.sub singular).repOn hz hx).ev_bound represents_acc
          (inv_pos.mpr (cpowN_pos _)).le ((Echo.warp.error z hz.2).trans_lt ?_)
      trop []
    filter_upwards [PortsRep.smooth_H, PortsRep.smooth_J, PortsRep.early_H, PortsRep.early_J,
      jH, jJ, jRaw, late, ext, reads, sm, mH, mJ, err]
      with i sH sJ eH eJ jH jJ jR hL hE hR hS h m t
    exact ⟨sH, sJ, eH _, eJ _, jH, jJ, jR, hL, hE, hR, hS, delay _, h, m, shorter _ m, t⟩

end Estimates

open Transfer

public theorem finish [HarmTheory] [HarmFrame] [HarmShift] [KernelTheory] :
    WStep (FarApart Proper Echo PortsRep SceneRep Tuning Layer.Law) (: PortLaw) := by
  filter_upwards
  intros
  exact complete

end PhysicalTransfer.Port

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
