module

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AttachCoeff
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriStability
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Notice.NoticeBasic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Tensor
-- Reuse tools for transverse tensors.
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsMoments
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMPredict

/-!
# Transport of integrated news and energy

To evaluate the AP final charges, we integrate the shear equation and
the scalar mass-aspect balance law on past null infinity. In particular,
we can certify the Schwarzschild condition using zero final shear and
constant final accumulated AP flux (including old mass).

For general data we still need the relationship between the limiting
mass aspect and the limiting Weyl component. This requires interchanging
the late-time limit and angular derivatives; we do that separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open AP AP.Scri Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
sb_fix_matrix

open SmoothBranching
open SmoothBranching.NP (cyl)
open SmoothBranching.News.Power (transverse tx_sky)
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

section

/-!
## Flux in a new frame

If `N` denotes the news tensor in the marking and `λ` the conformal
factor, the AP shear derivative in advanced time equals
`pack(Jᵀ N J)/2`. Its squared norm is thus `λ^4 |N|^2/8`.
-/

open Matrix

/-- Membership in the transverse tensor space of News.Power. -/
public abbrev TT (N : V 3) (m : Mat 3 3) : Prop :=
  m.IsSymm ∧ m *ᵥ N = 0 ∧ m.trace = 0

variable {m m' : Mat 3 3} {q : Q} {B : Bridge} {N : V 3}

public lemma TT.pack_inj (hq : q ≠ 0) (h : TT (n q) m) (h' : TT (n q) m')
    (e : pack q m = pack q m') : m = m' := by
  obtain ⟨hs, ht, htr⟩ := (transverse _).sub_mem h h'
  obtain ⟨a, ha⟩ := (pack_eq_zero_iff hq hs ht).mp (by rw [pack_sub, e, sub_self])
  rw [ha, trace_smul, trace_screen (n_sky hq), smul_eq_mul] at htr
  rw [(mul_eq_zero.mp htr).resolve_right two_ne_zero, zero_smul] at ha
  exact sub_eq_zero.mp ha

lemma TT.unpack (hq : q ≠ 0) (h : TT (n q) m) : unpack q (pack q m) = m :=
  TT.pack_inj hq ⟨symm_unpack .., tangent_unpack hq _, trace_unpack hq _⟩ h
    (pack_unpack hq _)

lemma trace_unpack_pair (m : Mat 3 3) (q : Q) (z : ℂ) :
    (m * unpack q z).trace = 2 * (z * conj (pack q m)).re := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, unpack, of_apply, pack, map_sum,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma TT.norm_pack (hq : q ≠ 0) (h : TT (n q) m) :
    2 * Complex.normSq (pack q m) = (m * m).trace := by
  have hp := trace_unpack_pair m q (pack q m)
  rwa [h.unpack hq, Complex.mul_conj, Complex.ofReal_re, eq_comm] at hp

@[expose] public def imageM (B : Bridge) (N : V 3) (m : Mat 3 3) : Mat 3 3 :=
  (B.jac N)ᵀ * m * B.jac N

lemma trace_image (hB : B.Good) (hN : N ∈ News.sky) (ht : m *ᵥ B.turn N = 0) :
    (imageM B N m).trace = B.ratio N ^ 2 * m.trace := by
  rw [imageM, mul_assoc, trace_mul_comm, mul_assoc, hB.conformal' hN, mul_smul_comm,
    mul_screen ht, trace_smul, smul_eq_mul]

public lemma TT.image (hB : B.Good) (hN : N ∈ News.sky) (h : TT (B.turn N) m) :
    TT N (imageM B N m) :=
  ⟨by simp only [Matrix.IsSymm, imageM, transpose_mul, h.1.eq, transpose_transpose, mul_assoc],
   by rw [imageM, ← mulVec_mulVec, B.jac_null hN, mulVec_zero],
   by rw [trace_image hB hN h.2.1, h.2.2, mul_zero]⟩

lemma trace_square_image (hB : B.Good) (hN : N ∈ News.sky) (h : TT (B.turn N) m) :
    (imageM B N m * imageM B N m).trace = B.ratio N ^ 4 * (m * m).trace := by
  rw [imageM, mul_assoc _ m, mul_assoc, trace_mul_comm]
  have e := sandwich (hB.conformal' hN) h.2.1 (by rw [h.1.eq, h.2.1])
  simp only [mul_assoc] at e ⊢
  rw [e]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul]
  ring

/-- Half-transfer, applied to news to get the shear rate. -/
def rate (B : Bridge) (q : Q) : Mat 3 3 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun m := pack q (imageM B (n q) m) / 2
    map_add' x y := by simp only [imageM, mul_add, add_mul, pack_add, add_div]
    map_smul' c x := by
      simp only [imageM, mul_smul_comm, smul_mul_assoc, pack_smul, smul_div_assoc,
        RingHom.id_apply]
  }

lemma rate_eq (B : Bridge) (q : Q) (m : Mat 3 3) :
    rate B q m = pack q (imageM B (n q) m) / 2 := rfl

lemma norm_rate (hB : B.Good) (hq : q ≠ 0) (h : TT (B.turn (n q)) m) :
    Complex.normSq (rate B q m) =
      B.ratio (n q) ^ 4 * (1 / 8 * (m * m).trace) := by
  have e := (h.image hB (n_sky hq)).norm_pack hq
  rw [trace_square_image hB (n_sky hq) h] at e
  rw [rate_eq, map_div₀]
  norm_num
  linarith

variable {x : Notice} {T L : Tilt}

/-- Marked (reverse) time of the current cut. -/
def dial (B : Bridge) (T : Tilt) (q : Q) (v : ℝ) : ℝ :=
  B.cast T (v, q) 0

lemma dial_hasDerivAt (B : Bridge) (hT : Sweep T L) (q : Q) (v : ℝ) :
    HasDerivAt (dial B T q) (-(B.R * B.ratio (n q) * tilt L (v, q))) v :=
  ((hT.deriv_aim v (n q)).const_mul (B.R * B.ratio (n q))).const_sub (B.off (n q))

lemma dial_top (hB : B.Good) (hT : Sweep T L) (hq : q ≠ 0) :
    Tendsto (dial B T q) atTop atBot := by
  have hN := n_sky hq
  have h := (hT.mono hN).monotone.tendsto_atTop_atTop fun v =>
    (hT.surj (n q) v).imp fun _ e => e.ge
  refine tendsto_atBot.mpr fun r => ?_
  filter_upwards [(h.const_mul_atTop (hB.factor hN)).eventually
    (eventually_ge_atTop (B.off (n q) - r))] with v hv
  exact sub_le_comm.mp hv

lemma dial_bot (hB : B.Good) (hT : Sweep T L) (hq : q ≠ 0) :
    Tendsto (dial B T q) atBot atTop := by
  have hN := n_sky hq
  have h := (hT.mono hN).monotone.tendsto_atBot_atBot fun v =>
    (hT.surj (n q) v).imp fun _ e => e.le
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [(h.const_mul_atBot (hB.factor hN)).eventually
    (eventually_le_atBot (B.off (n q) - r))] with v hv
  exact le_sub_comm.mp hv

lemma shear_dt (hx : x.Good) (hN : N ∈ News.sky) (t : ℝ) :
    HasDerivAt (fun s => x.σ (tx s N)) ((-1 / 2 : ℝ) • x.f (tx t N)) t := by
  have hp : tx t N ∈ cyl := tx_sky t hN
  rw [hx.primitive.2 _ hp]
  rw [smul_smul, show (-1 : ℝ) / 2 * (-2) = 1 by norm_num, one_smul]
  exact hasDerivAt_tx_left ((hx.shear.angular _ hp).cd.differentiableAt (by simp))

lemma aimed_eq (hi : B.Inertial) (hq : q ≠ 0) (σ : News) (T : Tilt) (v : ℝ) :
    B.aimed σ T (v, q) = B.baseShear q +
      (2 / (B.R * B.ratio (n q))) •
        rate B q (σ (tx (dial B T q v) (B.turn (n q)))) := by
  rw [Bridge.aimed, hi _ q hq, sub_neg_eq_add, add_comm, Bridge.via, rate_eq]
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat, div_mul_div_comm,
    mul_comm 2, mul_div_mul_right _ _ two_ne_zero]
  rfl

lemma aimed_deriv (hB : B.Good) (hi : B.Inertial) (hq : q ≠ 0)
    (hT : Sweep T L) (hx : x.Good) (v : ℝ) :
    HasDerivAt (fun s => B.aimed x.σ T (s, q))
      (tilt L (v, q) • rate B q (x.f (B.cast T (v, q)))) v := by
  simp only [aimed_eq hi hq]
  have hN := n_sky hq
  have h := ((rate B q).hasFDerivAt.comp_hasDerivAt v
    ((shear_dt hx (hB.turn_sky hN) _).scomp v (dial_hasDerivAt B hT q v))).const_smul
      (2 / (B.R * B.ratio (n q)))
  rw [smul_smul, map_smul, smul_smul] at h
  have e (l d : ℝ) (hd : 0 < d) : 2 / d * (-(d * l) * (-1 / 2)) = l := by
    field_simp
  rw [e _ _ (hB.factor hN)] at h
  exact h.const_add (B.baseShear q)

lemma dot_aimed (hB : B.Good) (hi : B.Inertial) (hq : q ≠ 0)
    (hT : Sweep T L) (hx : x.Good) (v : ℝ) :
    dot L (B.aimed x.σ T) (v, q) = rate B q (x.f (B.cast T (v, q))) := by
  have hl : 0 < tilt L (v, q) := hT.pos v (n_sky hq)
  rw [dot, dvS, (aimed_deriv hB hi hq hT hx v).deriv, Complex.real_smul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hl.ne')]

lemma news_tt {f : News} (hf : f.Smooth) (hN : N ∈ News.sky) (t : ℝ) :
    TT N (f (tx t N)) :=
  (sp_tx t N) ▸ News.Power.smooth_mem hf (tx_sky t hN)

lemma dot_congr {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {S S' : Beam} (L : Tilt)
    (e : ∀ v ∈ s, S (v, q) = S' (v, q)) {v : ℝ} (hv : v ∈ s)
    (h : DifferentiableAt ℝ (fun t => S (t, q)) v)
    (h' : DifferentiableAt ℝ (fun t => S' (t, q)) v) :
    dot L S (v, q) = dot L S' (v, q) := by
  have he := (hs v hv).eq_deriv _ h.hasDerivAt.hasDerivWithinAt
    (h'.hasDerivAt.hasDerivWithinAt.congr e (e v hv))
  simp only [dot, dvS, he]

lemma ancient_late (hB : B.Good) (hi : B.Inertial) {a : ℝ} {bill : Q → Bill} (hx : x.Good)
    (h : B.Ancient x a bill) {y : Notice} (hy : (x + y).Good) (hl : y.Late B a) :
    B.Ancient (x + y) a bill := by
  intro q hq
  have e : ∀ v ∈ Iic a, B.aimed (Notice.σ (x + y)) straight (v, q) = B.aimed x.σ straight (v, q) := by
    intro v hv
    have he : Notice.σ (x + y) (B.cast straight (v, q)) = x.σ (B.cast straight (v, q)) := by
      rw [Bridge.cast, tilt_straight]
      change x.σ _ + y.σ _ = _
      rw [hl _ hv _ (n_sky hq), add_zero]
    simp only [Bridge.aimed, Bridge.via, he]
  obtain ⟨m, ht, hd, hb⟩ := h q hq
  refine ⟨m, ht, fun v hv => ?_, hb⟩
  rw [flux, dot_congr (uniqueDiffOn_Iic _) level e hv]
  · exact hd v hv
  · exact (aimed_deriv hB hi hq sweep_straight hy _).differentiableAt
  · exact (aimed_deriv hB hi hq sweep_straight hx _).differentiableAt

/-! ## Passage through the endpoints of the generator -/

open MeasureTheory

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integral to the early end in the marking. -/
def bank (f : ℝ → E) (a : ℝ) : E := ∫ t in Ioi a, f t

variable {f : ℝ → E}

lemma bank_top (f : ℝ → E) : Tendsto (bank f) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

lemma bank_bot (h : Integrable f) : Tendsto (bank f) atBot (𝓝 (∫ t, f t)) := by
  have h0 : Tendsto (fun a => ∫ t in Iic a, f t) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  rw [← sub_zero (∫ t, f t)]
  refine (h0.const_sub _).congr fun a => ?_
  have e := integral_add_compl (measurableSet_Ioi (a := a)) h
  rw [compl_Ioi] at e
  exact (eq_sub_iff_add_eq.mpr e).symm

variable [CompleteSpace E]

lemma bank_deriv (h : Integrable f) (hc : Continuous f) (a : ℝ) :
    HasDerivAt (bank f) (-f a) a := by
  have he : bank f = fun v => bank f a - ∫ t in a..v, f t := by
    funext v
    rw [eq_sub_iff_add_eq, add_comm]
    exact intervalIntegral.integral_interval_add_Ioi h.integrableOn h.integrableOn
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

lemma old_cut {g h : ℝ → E} {a : ℝ} {s : E}
    (hg : Tendsto g atBot (𝓝 s)) (hh : Tendsto h atBot (𝓝 s))
    (dg : ∀ v ≤ a, HasDerivAt g (f v) v)
    (dh : ∀ v ≤ a, HasDerivAt h (f v) v) :
    g a = h a := by
  rw [← sub_eq_zero, ← sub_self s]
  apply tendsto_nhds_unique _ (hg.sub hh)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot a] with x hx
  have d : ∀ v ∈ uIcc x a, HasDerivAt (g - h) 0 v := by
    rw [uIcc_of_le hx]
    exact fun v hv => sub_self (f v) ▸ (dg v hv.2).sub (dh v hv.2)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at e
  exact e

end

lemma shear_bot (hx : x.Good) (hN : N ∈ News.sky)
    (hi : Integrable (fun t => x.f (tx t N))) :
    Tendsto (fun t => x.σ (tx t N)) atBot (𝓝 ((1 / 2 : ℝ) • ∫ t, x.f (tx t N))) := by
  refine ((bank_bot hi).const_smul _).congr fun a => ?_
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a)
    (fun t _ => shear_dt hx hN t) (hi.smul (-1 / 2 : ℝ)).integrableOn (hx.primitive.1 N hN)
  rwa [integral_smul, neg_div, neg_smul, zero_sub, neg_inj] at e

end

/-! ## Cumulative flux account -/
open MeasureTheory

def density (f : News) (N : V 3) (t : ℝ) : ℝ :=
  News.fluxPair (f (tx t N)) (f (tx t N))

@[expose] public def factor (B : Bridge) (q : Q) : ℝ :=
  B.ratio (n q) ^ 3 / B.R

/-- Predicted mass up to a generator cut-fixing time in the marking. -/
def account (B : Bridge) (f : News) (q : Q) (t : ℝ) : ℝ :=
  B.baseMass q + factor B q * bank (density f (B.turn (n q))) t

variable {B : Bridge} {T L : Tilt} {q : Q} {x : Notice}

lemma pair_of_symm {m : Mat 3 3} (h : m.IsSymm) :
    News.fluxPair m m = 1 / 8 * (m * m).trace := by
  simp only [News.fluxPair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.apply i j]

lemma norm_rate_pair (hB : B.Good) (hq : q ≠ 0) {f : News} (hf : f.Smooth) (t : ℝ) :
    Complex.normSq (rate B q (f (tx t (B.turn (n q))))) =
      B.ratio (n q) ^ 4 * density f (B.turn (n q)) t :=
  let h := news_tt hf (hB.turn_sky (n_sky hq)) t
  by rw [density, pair_of_symm h.1, norm_rate hB hq h]

lemma density_integrable {f : News} (hf : f.Schwartz) (N : V 3) :
    Integrable (density f N) :=
  News.integrable_pair hf hf N

lemma pair_cont : Continuous (fun m : Mat 3 3 => News.fluxPair m m) := by
  simp only [News.pair_self]
  exact continuous_const.mul News.Power.sq_cd.continuous

lemma density_cont {f : News} (hf : f.Smooth) {N : V 3} (hN : N ∈ News.sky) :
    Continuous (density f N) :=
  pair_cont.comp (News.Power.smooth_line hf hN)

lemma account_top (B : Bridge) (f : News) (q : Q) :
    Tendsto (account B f q) atTop (𝓝 (B.baseMass q)) := by
  unfold account
  simpa only [mul_zero, add_zero] using
    ((bank_top (density f (B.turn (n q)))).const_mul (factor B q)).const_add (B.baseMass q)

lemma account_bot (B : Bridge) {f : News} (hf : f.Schwartz) (q : Q) :
    Tendsto (account B f q) atBot (𝓝 (B.balance f q)) :=
  ((bank_bot (density_integrable hf _)).const_mul _).const_add _

lemma account_flux (hB : B.Good) (hi : B.Inertial) (hT : Sweep T L) (hq : q ≠ 0)
    (hx : x.Good) (hs : x.f.Schwartz) (v : ℝ) :
    HasDerivAt (account B x.f q ∘ dial B T q)
      (flux L (B.aimed x.σ T) (v, q)) v := by
  have hN := hB.turn_sky (n_sky hq)
  let t := dial B T q v
  have hm := (((bank_deriv (density_integrable hs _) (density_cont hx.smooth hN)
    t).const_mul (factor B q)).const_add (B.baseMass q)).comp v (dial_hasDerivAt B hT q v)
  change HasDerivAt (account B x.f q ∘ dial B T q) _ _ at hm
  convert hm using 1
  rw [flux, dot_aimed hB hi hq hT hx]
  change tilt L (v, q) * Complex.normSq (rate B q (x.f (tx t _))) = _
  rw [norm_rate_pair hB hq hx.smooth t, factor]
  field_simp [hB.unit.ne']

lemma ancient_iff (hB : B.Good) (hi : B.Inertial) (hx : x.Good)
    (hs : x.f.Schwartz) {a : ℝ} {bill : Q → Bill} :
    B.Ancient x a bill ↔
      ∀ q : Q, q ≠ 0 → account B x.f q (dial B straight q a) = (bill q).mass := by
  have t q (hq : q ≠ 0) := (account_top B x.f q).comp (dial_bot hB sweep_straight hq)
  have d q (hq : q ≠ 0) v (_ : v ≤ a) := account_flux hB hi sweep_straight hq hx hs v
  constructor
  · intro h q hq
    obtain ⟨m, ht, hd, hb⟩ := h q hq
    exact (old_cut (t q hq) ht (d q hq) hd).trans hb
  · exact fun h q hq => ⟨_, t q hq, d q hq, h q hq⟩

public lemma predict_sch {f : News} {m : ℝ} :
    (B.predict f).Sch m ↔ (∀ q : Q, q ≠ 0 → B.finish f q = 0) ∧
      (∀ q : Q, q ≠ 0 → B.balance f q = m) := by
  have e (h : ∀ q : Q, q ≠ 0 → B.finish f q = 0) (q : Q) (hq : q ≠ 0) :
      B.predict f q = (0, (B.balance f q : ℂ)) := by
    have h0 : B.finish f =ᶠ[𝓝 q] fun _ => 0 :=
      (eventually_ne_nhds hq).mono fun r => h r
    have h1 : eth (B.finish f) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [h0.eventuallyEq_nhds] with r hr
      simpa [eth] using eth_congr hr
    rw [Bridge.predict, h q hq, eth_congr h1]
    simp [eth]
  constructor
  · intro h
    have h0 (q : Q) (hq : q ≠ 0) : B.finish f q = 0 := congrArg Prod.fst (h q hq)
    exact ⟨h0, fun q hq => Complex.ofReal_injective
      (congrArg Prod.snd ((e h0 q hq).symm.trans (h q hq)))⟩
  · rintro ⟨h0, hm⟩ q hq
    rw [e h0 q hq, hm q hq]

lemma finish_eq (B : Bridge) (f : News) (q : Q) :
    B.finish f q = B.baseShear q +
      (2 / (B.R * B.ratio (n q))) • rate B q ((1 / 2 : ℝ) • f.memory (B.turn (n q))) := by
  rw [Bridge.finish, map_smul, rate_eq, imageM]
  simp only [Complex.real_smul]
  push_cast
  ring

namespace Reading
variable {a : ℝ} {bill : Q → Bill} {y : Notice} {f : News} {S : Beam}
    (h : Reading B T L a bill x y f S)
include h

lemma total_good : (x + y).Good := h.early.add h.good

lemma total_schwartz : (Notice.f (x + y)).Schwartz := by
  rw [h.news]
  exact h.schwartz

lemma finish (hq : q ≠ 0) : Tendsto (fun v => S (v, q)) atTop (𝓝 (B.finish f q)) := by
  have hN := h.bridge.turn_sky (n_sky hq)
  rw [finish_eq, ← h.news]
  have hs := (shear_bot h.total_good hN (News.integrable_news h.total_schwartz _)).comp
    (dial_top h.bridge h.sweep hq)
  refine Tendsto.congr' ?_ (Tendsto.const_add _
    ((((rate B q).continuous.continuousAt).tendsto.comp hs).const_smul _))
  filter_upwards [eventually_ge_atTop a] with v hv
  rw [h.aim (v, q) hv hq, aimed_eq h.inertial hq]
  rfl

lemma initial (hq : q ≠ 0) : account B f q (dial B T q a) = (bill q).mass := by
  have ha := ancient_late h.bridge h.inertial h.early h.ancient h.total_good h.late
  have hd : dial B T q a = dial B straight q a := by
    simp only [dial, Bridge.cast, tilt, h.start]
  rw [hd, ← h.news]
  exact (ancient_iff h.bridge h.inertial h.total_good h.total_schwartz).mp ha q hq

variable (hl : Live L S (Ici a))
include hl

lemma rate_account (hq : q ≠ 0) {v : ℝ} (hv : a ≤ v) :
    HasDerivAt (account B f q ∘ dial B T q) (flux L S (v, q)) v := by
  have hd : DifferentiableAt ℝ (fun t => S (t, q)) v :=
    ((hl.cdS hv q hq).differentiableAt (by simp)).comp v
      (differentiableAt_id.prodMk (differentiableAt_const q))
  have hd' := (aimed_deriv h.bridge h.inertial hq h.sweep h.total_good v).differentiableAt
  rw [flux, dot_congr (uniqueDiffOn_Ici a) L
    (fun t ht => h.aim (t, q) ht hq) hv hd hd', ← h.news]
  exact account_flux h.bridge h.inertial h.sweep hq h.total_good h.total_schwartz v

lemma restart (hq : q ≠ 0) {u v : ℝ} (hu : a ≤ u) (hv : u ≤ v) :
    account B f q (dial B T q u) + (∫ t in u..v, flux L S (t, q)) =
      account B f q (dial B T q v) := by
  have hc : ContinuousOn (fun t => flux L S (t, q)) (Icc u v) := by
    intro t ht
    exact ((hl.cd_flux (p := (t, q)) (hu.trans ht.1) hq).continuousAt.comp
      (f := fun t => (t, q))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  rw [← eq_sub_iff_add_eq', show account B f q (dial B T q v) =
    (account B f q ∘ dial B T q) v by rfl]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hc.intervalIntegrable_of_Icc hv)
  rw [uIcc_of_le hv]
  exact fun _ ht => h.rate_account hl hq (hu.trans ht.1)

lemma advance (hq : q ≠ 0) {v : ℝ} (hv : a ≤ v) :
    (bill q).mass + (∫ t in a..v, flux L S (t, q)) =
      account B f q (dial B T q v) :=
  h.initial hq ▸ h.restart hl hq le_rfl hv

omit hl in
lemma balance (hq : q ≠ 0) :
    Tendsto (account B f q ∘ dial B T q) atTop (𝓝 (B.balance f q)) :=
  (account_bot B h.schwartz q).comp (dial_top h.bridge h.sweep hq)

public lemma of_flux {b : ℝ} (hab : a ≤ b) (hend : ∀ v ≥ b, ∀ q : Q, q ≠ 0 → S (v, q) = 0)
    (m : ℝ)
    (hm : ∀ q : Q, q ≠ 0 → (bill q).mass + (∫ v in a..b, flux L S (v, q)) = m) :
    (B.predict f).Sch m := by
  rw [predict_sch]
  constructor
  · exact fun q hq => tendsto_nhds_unique (h.finish hq)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop b).mono fun v hv => (hend v hv q hq).symm))
  · intro q hq
    rw [← hm q hq, h.advance hl hq hab]
    refine tendsto_nhds_unique (h.balance hq) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop b] with v hv
    rw [Function.comp_apply, ← h.restart hl hq hab hv]
    rw [intervalIntegral.integral_of_le hv, setIntegral_eq_zero_of_forall_eq_zero, add_zero]
    intro v' hv'
    have e : (fun t => S (t, q)) =ᶠ[𝓝 v'] 0 :=
      (eventually_gt_nhds hv'.1).mono fun t ht => hend t ht.le q hq
    rw [flux, dot, dvS, e.deriv_eq]
    simp

end Reading

/-! ## The balance law to a fixed cut is stable under changing news -/

lemma density_bound (C : ℝ) :
    ∃ d : ℝ → ℝ, Integrable d ∧
      ∀ {f : News}, News.Control 0 1 f C → ∀ N ∈ News.sky, ∀ t, ‖density f N t‖ ≤ d t := by
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Mat 3 3) C).exists_bound_of_continuousOn
    pair_cont.continuousOn
  refine ⟨_, (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)).const_mul D,
    fun {f} hf N hN t => ?_⟩
  have hx : (1 + |t|) • f (tx t N) ∈ Metric.closedBall 0 C := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_comm]
    simpa using hf [] le_rfl _ (tx_sky t hN)
  dsimp only [density]
  rw [Real.norm_eq_abs t, Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h' := hD _ hx
  rw [News.pair_smul_left, News.pair_smul_right, ← mul_assoc, ← pow_two, norm_mul,
    Real.norm_of_nonneg (by positivity), mul_comm] at h'
  exact h'

lemma account_limit (hB : B.Good) {f : News} {g : ℕ → News}
    (hf : f.Schwartz) (hg : Tendsto (fun i => g i - f) atTop newsSmall)
    (hq : q ≠ 0) (t : ℝ) :
    Tendsto (fun i => account B (g i) q t) atTop (𝓝 (account B f q t)) := by
  obtain ⟨C, hC⟩ := hf.rapid 0 1
  obtain ⟨d, hd, hbound⟩ := density_bound (1 + C)
  have hN := hB.turn_sky (n_sky hq)
  unfold account bank
  refine Tendsto.const_add _ (Tendsto.const_mul _ <|
    tendsto_integral_filter_of_dominated_convergence d ?_ ?_ hd.integrableOn ?_)
  · filter_upwards [hg.eventually eventually_newsSmall_schwartz] with i hi
    have hs := hi.toSmooth.add hf.toSmooth
    rw [sub_add_cancel] at hs
    exact (density_cont hs hN).aestronglyMeasurable
  · filter_upwards [hg.eventually eventually_newsSmall_schwartz,
      hg.eventually (eventually_newsSmall_control 0 1 one_pos)] with i hi hci
    have hi' := hci.add hC hi.toSmooth hf.toSmooth
    rw [sub_add_cancel] at hi'
    exact Eventually.of_forall (hbound hi' _ hN)
  · have h : Tendsto g atTop (𝓝 f) := by
      simpa using (hg.mono_right newsSmall_le_nhds).add_const f
    exact Eventually.of_forall fun v => pair_cont.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp h (tx v (B.turn (n q))))

public theorem offsetProof : OffsetAPI where
  limit {B} hB hi {a x b y c} hx hs hy hc hseq := by
    rw [ancient_iff hB hi hx hs]
    intro q hq
    refine tendsto_nhds_unique ((account_limit hB hs hy hq _).congr' ?_) (hc q hq)
    filter_upwards [hy.eventually eventually_newsSmall_schwartz, hseq] with i hi' ⟨hyi, ha⟩
    have hs' := hi'.add hs
    rw [sub_add_cancel] at hs'
    exact (ancient_iff hB hi hyi hs').mp ha q hq

/-! ## Matching the resumed charge

The tail hypothesis lets us use a smooth inverse-time gauge at late
times; thus we can interchange the angular derivatives and the limit.
-/

/-- On any positive-time cut where we resume, the limits match. -/
lemma Reading.tendsto {a b : ℝ} {bill : Q → Bill} {y : Notice} {f : News} {S : Beam}
    (h : Reading B T L a bill x y f S)
    (ha : a < 0) (hl : Live L S (Ici a)) (hu : EqOn L level (Ioi 0))
    (ht : ∀ v ∈ Icc 0 1, ∀ q : Q, q ≠ 0 → ContDiffAt ℝ ∞ (tail S) (v, q))
    (hb : 0 < b) (d : Q → Bill)
    (hq : q ≠ 0) (hd : d q = pay 1 L S a bill (b, q)) :
    Tendsto (fun v => (S (v, q), (broadcast 1 level S b d (v, q)).ψ 2))
      atTop (𝓝 (B.predict f q)) := by
  obtain ⟨hdot, hess⟩ := Spatial.Attach.pass_tail
    (fun _ hv => hl.cdS (ha.le.trans (zero_le_one.trans hv))) ht (fun _ => h.finish) hq
  have hab := ha.le.trans hb.le
  have hi : (d q).mass = account B f q (dial B T q b) := by
    rw [hd]; exact h.advance hl hq hab
  have hm : Tendsto (fun v => (pay 1 level S b d (v, q)).mass) atTop (𝓝 (B.balance f q)) := by
    refine (h.balance hq).congr' ?_
    filter_upwards [eventually_ge_atTop b] with v hv
    change account B f q _ = (d q).mass + ∫ t in b..v, flux level S (t, q)
    rw [hi, ← h.restart hl hq hab hv]
    refine congrArg (_ + ·) (intervalIntegral.integral_congr ?_)
    rw [uIcc_of_le hv]
    exact fun _ hv' => Trace.flux_congr (hu (hb.trans_le hv'.1)) .rfl
  have hw : Tendsto (fun v => weyl2 1 level S (v, q) (pay 1 level S b d (v, q)).mass)
      atTop (𝓝 (B.predict f q).2) := by
    have hw := (((hess.star).const_mul (((1 : ℝ) : ℂ) ^ 2)).sub ((h.finish hq).mul hdot.star)).add
      hm.ofReal
    simpa [weyl2, Bridge.predict] using hw
  exact (h.finish hq).prodMk_nhds hw

public theorem matches_tank {k : ℕ} {i : Inlet}
    {t : Tank} {c : Param → Chest} {A : ℝ}
    (hA : 1 ≤ A) (hr : t.Runs k (7 * A) i c)
    {z : Param} (hz : z ∈ params) {y : Notice} {f : News}
    (h : Reading B T t.L t.a i.bill x y f (c z).S) :
    ∀ q : Q, q ≠ 0 → (c z).finalCharge A q = B.predict f q := by
  intro q hq
  have hl := hr.at hz
  have hb : 0 < 5 * A := by positivity
  have base : ((5 * A, 0), q) ∈ (t.box (7 * A)).base :=
    ⟨hr.late_subset ⟨show 5 * A ∈ Icc 0.01 (7 * A) by constructor <;> linarith,
      show (0 : ℝ) ∈ Icc 0 0.65 by norm_num, hq⟩, rfl⟩
  have he : t.L =ᶠ[𝓝 (5 * A)] level := (eventually_gt_nhds hb).mono fun _ hv => hr.flat_end hv
  refine (h.tendsto hr.neg hl.slab.live hr.flat_end (fun v hv r => hl.slab.tail (p := (v, r)) hv)
    hb (fun q => unemit 1 level (c z).S (5 * A, q) ((c z).u ((5 * A, 0), q))) hq ?_).limUnder_eq
  rw [hl.bottom base]
  change unemit 1 level _ _ (emit 1 t.L _ (5 * A, q) _) = _
  rw [Trace.emit_congr _ he .rfl, unemit_emit]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM
