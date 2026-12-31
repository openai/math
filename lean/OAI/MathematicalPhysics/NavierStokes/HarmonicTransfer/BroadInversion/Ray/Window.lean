module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.RetardedMomentsForBroadWake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Definition
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Windowed rays

First we show regularity and the unit rate bound for the raw integrand,
before any changes of variables.

We isolate what needs to be estimated after partitioning lag, spin and
period. See `Window.Piece` for these hypotheses. We budget for derivative
costs and final oscillator gain in the window parameters (`Window.pay`).
Also some technicalities of partitioning:
a smooth gauge detecting the spin scale.
-/

open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BroadInversion.Ray

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale]

section Raw

/-! ## Raw integrand -/

/-! ### Coordinate bookkeeping -/

theorem shrink_offset {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {P Q : Set X} {f : X → 𝓡} {x : X} {A : ℝ}
    (hf : CJetOffset P f x A) {K : ℝ} (h : 1 ≤ K)
    (hP : ∀ c : 𝓡, ‖c‖ ≤ K → ∀ v ∈ Q, c • v ∈ P) : CJetOffset Q f x (A / K) := by
  have pos := zero_lt_one.trans_le h
  obtain ⟨c, rfl⟩ := exists_norm_col_eq pos
  refine hf.shrink (norm_pos_iff.mp pos) ?_ (hP c le_rfl)
  exact fun v hv => one_smul 𝓡 v ▸ hP 1 (norm_one.trans_le h) v hv

/-- Directions for the raw regularity estimate at fixed delay and phase. -/
def rawCap (z : 𝓡) : Set Pt := {v |
  ‖v.t‖ ≤ 1 ∧ ‖v.z‖ ≤ 1 ∧ v.y = 0 ∧ ‖v.q‖ ≤ ‖z‖⁻¹ ∧ v.φ = 0 ∧ v.d = 0}

private abbrev ball (r : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ r}

section Axes

variable {at' az ay aq af ad : ℝ}

/-- Offset bounds on the six coordinate projections. -/
structure Axes (P : Set Pt) (p : Pt) (at' az ay aq af ad : ℝ) : Prop where
  t : CJetOffset P Pt.t p at'
  z : CJetOffset P Pt.z p az
  y : CJetOffset P Pt.y p ay
  q : CJetOffset P Pt.q p aq
  φ : CJetOffset P Pt.φ p af
  d : CJetOffset P Pt.d p ad

theorem axes {P : Set Pt} (h0 : 0 ∈ P)
    (h : ∀ v ∈ P, ‖v.t‖ ≤ at' ∧ ‖v.z‖ ≤ az ∧ ‖v.y‖ ≤ ay ∧
      ‖v.q‖ ≤ aq ∧ ‖v.φ‖ ≤ af ∧ ‖v.d‖ ≤ ad) (p : Pt) :
    Axes P p at' az ay aq af ad := by
  have sub : P ⊆ ((((ball at' ×ˢ ball az) ×ˢ ball ay) ×ˢ ball aq)
      ×ˢ ball af) ×ˢ ball ad := by
    intro v hv
    obtain ⟨a, b, c, d, e, f⟩ := h v hv
    exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
  have i := PositiveOrderJetBound.id (x := p) (sub h0) sub
  have pos := h _ h0
  simp only [Pt.t, Pt.z, Pt.y, Pt.q, Pt.φ, Pt.d, Prod.fst_zero, Prod.snd_zero, norm_zero] at pos
  obtain ⟨a, b, c, d, e, f⟩ := pos
  exact ⟨i.fst.fst.fst.fst.fst.toOffset a, i.fst.fst.fst.fst.snd.toOffset b,
    i.fst.fst.fst.snd.toOffset c, i.fst.fst.snd.toOffset d, i.fst.snd.toOffset e, i.snd.toOffset f⟩

end Axes

theorem zero_cap (d) : 0 ∈ cap d := by
  have w : ‖(0 : 𝓡)‖ ≤ width d / slack := by trop [width_pos d]
  have s : ‖(0 : 𝓡)‖ ≤ slack⁻¹ := by tfast
  have q : ‖(0 : 𝓡)‖ ≤ ‖B‖⁻¹ := by tfast
  exact ⟨w, w, s, q, s, w⟩

theorem eqDir_cap (d) : B⁻¹ • eqDir ∈ cap d := by
  have he : B⁻¹ • eqDir = (((0, B⁻¹), 0), 0) := by simp [eqDir]
  rw [he]
  obtain ⟨a, b, c, -, e, f⟩ := zero_cap d
  exact ⟨a, b, c, (norm_inv _).le, e, f⟩

theorem axes_cap (d : 𝓡) (p : Pt) :
    Axes (cap d) p (width d / slack) (width d / slack) slack⁻¹ ‖B‖⁻¹ slack⁻¹ (width d / slack) :=
  axes (zero_cap d) (fun _ h => h) p

theorem zero_rawCap (z) : 0 ∈ rawCap z :=
  let h := (@norm_zero 𝓡 _).trans_le zero_le_one
  ⟨h, h, rfl, (@norm_zero 𝓡 _).trans_le (inv_nonneg.mpr (norm_nonneg _)), rfl, rfl⟩

theorem axes_rawCap (z) (p : Pt) :
    Axes (rawCap z) p 1 1 0 ‖z‖⁻¹ 0 0 :=
  axes (zero_rawCap z) (by
    rintro v ⟨ht, hz, hy, hq, hφ, hd⟩
    rw [hy, hφ, hd, norm_zero]
    exact ⟨ht, hz, le_rfl, hq, le_rfl, le_rfl⟩) p

variable {z d : 𝓡}

/-- The unit directions are cheaper by a factor `B/width`. -/
private theorem rawCap_smul (hz : width d ≤ ‖z‖) (c : 𝓡) (hc : ‖c‖ ≤ width d / ‖B‖)
    (v : Pt) (hv : v ∈ rawCap z) : c • v ∈ cap d := by
  have w := B_le_width d
  have b {x : 𝓡} (h : ‖x‖ ≤ 1) : ‖c * x‖ ≤ width d / slack := by trop [w, hc, h]
  have b' {x : 𝓡} (h : x = 0) : ‖c * x‖ ≤ slack⁻¹ := by
    rw [h, mul_zero, norm_zero]; tfast
  obtain ⟨ht, hz', hy, hq, hφ, hd⟩ := hv
  have hd' : ‖v.d‖ ≤ 1 := by rw [hd, norm_zero]; exact zero_le_one
  have hq' : ‖c * v.q‖ ≤ ‖B‖⁻¹ := by trop [w, hc, hq, hz]
  exact ⟨b ht, b hz', b' hy, hq', b' hφ, b hd'⟩

theorem rawCap_sub (hz : width d ≤ ‖z‖) : rawCap z ⊆ cap d :=
  fun v hv => one_smul 𝓡 v ▸ rawCap_smul hz 1 (by trop [B_le_width d]) v hv

/-- Multiplying by the delay costs at most B in unit directions. -/
private theorem raw_cost (p : Pt) (hz : width p.d ≤ ‖z‖) {u : Pt → 𝓡} {M : ℝ}
    (h : CJetOffset (cap p.d) u p M) (hM : M ≤ ‖B‖⁻¹) :
    CJetOffset (rawCap z) (fun v : Pt => v.d * u v) p 1 := by
  have w := B_le_width p.d
  have ho := shrink_offset h (by trop [w]) (rawCap_smul hz)
  refine ((axes_rawCap z p).d.mul ho).mono ?_
  trop [w, norm_le_width p.d, h.nonneg, hM]

theorem reciprocal_offset {P : Set Pt} {v : Pt → 𝓡} {p : Pt}
    (hp : p ∈ domain) {r : ℝ} (hq : CJetOffset P Pt.q p r)
    (err : JetBound P (fun p => v p - p.q⁻¹) p r) (hr : r ≤ 1) :
    CJetOffset P v p r := by
  have h := norm_of_mem_qBand hp.2.2.1
  have i := hq.inv (qBand.ne hp.2.2.1) (hr.trans h.ge)
  rw [h, inv_one, one_mul, mul_one] at i
  exact (err.toOffset.add_same i).congr (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

namespace Geometry

variable {k : Geometry} {p : Pt} {R : ℝ}

theorem Regular.osc_tau (h : k.Regular) (hp : p ∈ domain) :
    CJetOffset (cap p.d) k.tau p ‖B‖⁻¹ :=
  reciprocal_offset hp (axes_cap p.d p).q
    ((h.jetErr p hp).mono (by tfast)) (by tfast)

theorem Local.wave_raw (h : k.Local p R) (hz : width p.d ≤ ‖z‖) :
    JetBound (rawCap z) (fun v : Pt => wave (v.d * k.ang v)) p 1 :=
  (raw_cost p hz h.ang.toOffset (by trop [h.hi])).wave le_rfl

end Geometry

/-! ### Extending the input to all earlier times -/

variable {f : Surf → 𝓒}

/-- The slab extended on the left. -/
def past : Set Surf := {s |
  (s.1.1 ∈ timeTile.dom ∨ s.1.1 < Time.start) ∧ s.2 ∈ yBand.dom}

theorem isOpen_past : IsOpen past :=
  ((timeTile.isOpen.union isOpen_Iio).preimage continuous_fst.fst).inter
    (yBand.isOpen_dom.preimage continuous_snd)

theorem reg_past (hf : FieldOn f) (hv : Vanishes f) : RegularOn f past := by
  have h : Time.start - 1 ∈ timeTile.dom := by
    refine Time.shift Time.start_mem ?_
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    tfast
  refine regularOn_split isOpen_past.uniqueDiffOn NearlyInternalOn.id.fst.fst continuousOn_fst.fst
    (sub_lt_self Time.start zero_lt_one) ?_ ?_
  · exact (RegularOn.const 0).congr fun _ hs => hv _ hs.1.2 (.inl hs.2.le)
  · refine hf.reg.mono ?_
    rintro s ⟨⟨ht, hy⟩, ha⟩
    exact ⟨⟨ht.elim id (fun ht => Time.ordConnected.out h Time.start_mem ⟨ha.le, ht.le⟩),
      trivial⟩, hy⟩

theorem jet_past (hf : FieldOn f) (hv : Vanishes f) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ past, JetBound bandCap f s M := by
  obtain ⟨M, hm⟩ := hf.jet
  refine ⟨max M 0, le_max_right .., fun s hs => ?_⟩
  have hr := (reg_past hf hv).regAt (isOpen_past.mem_nhds hs)
  refine hr.cjet_of_nonzero (le_max_right ..) ?_
  filter_upwards [isOpen_past.mem_nhds hs] with s' hs'
  intro hne
  rcases hs' with ⟨ht | ht, hy⟩
  · exact (hm _ ⟨⟨ht, trivial⟩, hy⟩).mono (le_max_left ..)
  · exact (hne (hv _ hy (.inl ht.le))).elim

theorem Bs_gap : Bs / 2 + 1 < Bs := by
  rw [add_comm, ← lt_sub_iff_add_lt, sub_half]
  tfast

theorem domain_of_past_z {p : Pt} (hp : p ∈ rect) (hz : Bs / 2 + 1 < p.z - p.d) :
    p ∈ domain := by
  obtain ⟨ht, hy, hq, hd⟩ := hp
  refine ⟨ht, hy, hq, ?_, (lt_add_one _).trans hz, hd⟩
  have hz' := lt_sub_iff_add_lt.mp hz
  rw [add_assoc] at hz'
  exact (lt_add_of_pos_right _ (neg_lt_iff_pos_add'.mp hd.1)).trans hz'

namespace Data

variable {k : Data} {p : Pt}

theorem input_mem (hk : k.Regular) (hp : p ∈ domain) : k.input p ∈ past := by
  refine ⟨or_iff_not_imp_right.mpr fun h => ?_, hp.2.1⟩
  exact retarded_ok hp.1 hp.2.2.2.2.2 (hk.vel hp) (not_lt.mp h)

theorem reg_input (hk : k.Regular) : RegularOn k.input domain :=
  ((RegularOn.id.fst.fst.fst.fst.fst.sub (RegularOn.id.snd.mul hk.regTau)).prod
    (RegularOn.id.fst.fst.fst.fst.snd.sub RegularOn.id.snd)).prod RegularOn.id.fst.fst.fst.snd

theorem integrand_zero (hv : Vanishes f) (hp : p ∈ rect) (hz : p.z - p.d ≤ Bs) :
    k.integrand f p = 0 := by
  rw [integrand, hv (k.input p) hp.2.1 (.inr hz), mul_zero]

theorem reg_integrand (hg : k.Regular) (ha : RegularOn k.amp domain)
    (hf : FieldOn f) (hv : Vanishes f) : RegularOn (k.integrand f) rect := by
  have sep : NearlyInternalOn (fun p => p.z - p.d) rect :=
    NearlyInternalOn.id.fst.fst.fst.fst.snd.sub NearlyInternalOn.id.snd
  refine regularOn_split isOpen_rect.uniqueDiffOn sep sep.continuousOn Bs_gap ?_ ?_
  · exact (RegularOn.const 0).congr fun _ h => integrand_zero hv h.1 h.2.le
  · exact ((ha.mul (RegularOn.id.snd.mul hg.regAng).wave).mul
      ((reg_past hf hv).comp (reg_input hg) (fun _ hp => input_mem hg hp))).mono
        (fun _ h => domain_of_past_z h.1 h.2)

theorem map_input (h : k.Regular)
    (hz : width p.d ≤ ‖z‖) (hp : p ∈ domain) :
    PositiveOrderJetBound (rawCap z) k.input p bandCap := by
  have ax := axes_rawCap z p
  have ht := ax.t.sub_same (raw_cost p hz (h.osc_tau hp) le_rfl)
  have hz := ax.z.sub_same (ax.d.mono zero_le_one)
  exact ((ht.prod_same hz).toMap.prod ax.y.toMap).mono fun _ a =>
    ⟨a.1, norm_le_zero_iff.mp a.2⟩

end Data

variable {R : ℝ} {j : ℕ}

theorem rate_pos (d R) : 0 < rate d R :=
  mul_pos (by tfast) ((inv_pos.mpr (width_pos d)).trans_le (le_max_right ..))

theorem rate_le (d) (h : R ≤ Real.exp (-0.42)) : rate d R ≤ 1 := by
  unfold rate
  trop [B_le_width d, h]

theorem size_le (hd : d ∈ lag) (h : R ≤ Real.exp (-0.42)) :
    size j d R ≤ ‖emissionTimescale‖ := by
  rw [size]
  refine le_trans (mul_le_of_le_one_right (by trop [width_pos d])
    (pow_le_one₀ (rate_pos ..).le (rate_le _ h))) ?_
  trop [width_pos d, width_le hd]

namespace Data

variable {k : Data} {p : Pt}

theorem support_integrand (hv : Vanishes f) (hp : p ∈ rect)
    (hne : k.integrand f p ≠ 0) : p ∈ domain ∧ k.amp p ≠ 0 ∧ Bs < p.z - p.d := by
  have hz : Bs < p.z - p.d := lt_of_not_ge fun e => hne (integrand_zero hv hp e)
  refine ⟨domain_of_past_z hp (Bs_gap.trans hz), fun h => hne ?_, hz⟩
  rw [integrand, h, zero_mul, zero_mul]

private theorem integrand_rate (hk : k.Regular) (ha : RegularOn k.amp domain)
    (hf : FieldOn f) (hv : Vanishes f) {P : 𝓡 → Set Pt} (sub : ∀ z, P z ⊆ rawCap z)
    {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ p ∈ domain, k.amp p ≠ 0 → ∀ z, width p.d ≤ ‖z‖ →
      ∃ R, k.Local p R ∧ JetBound (P z) k.amp p M) :
    ∃ N, ∀ p ∈ rect, JetBound (P p.z) (k.integrand f) p N := by
  obtain ⟨N, hN, hf'⟩ := jet_past hf hv
  refine ⟨M * N, fun p₀ hp₀ => ?_⟩
  have hn := isOpen_rect.mem_nhds hp₀
  -- Test at nearby contributing points (`p₀.z` still pays for lag width).
  refine ((reg_integrand hk ha hf hv).regAt hn).cjet_of_nonzero (mul_nonneg hM hN) ?_
  filter_upwards [hn, (cont_z.tendsto p₀).eventually
    (Metric.ball_mem_nhds _ (show 0 < ‖B‖ by tfast))] with p hr hznear
  intro hne
  obtain ⟨hp, ha, -⟩ := support_integrand hv hr hne
  have hz : width p.d ≤ ‖p₀.z‖ := by
    obtain ⟨-, -, -, hz, hz', hd⟩ := hp
    rw [dist_eq_norm] at hznear
    trop [width_le_z hz hz' hd, hznear, B_le_width p.d]
  obtain ⟨R, h, ham⟩ := bound p hp ha p₀.z hz
  apply JetBound.mul
  · exact (ham.mul ((h.wave_raw hz).mono_set (sub _))).mono (mul_one _).le
  · exact ((hf' _ (input_mem hk hp)).comp (map_input hk hz hp)).mono_set (sub _)

/-- Raw integrand: a bound with unit spacetime rate,
also allowing speed variations of size `1/‖z‖`. -/
theorem Good.jet_raw (hk : k.Good j) (hf : FieldOn f) (hv : Vanishes f) :
    ∃ N, ∀ p ∈ rect, JetBound (rawCap p.z) (k.integrand f) p N := by
  refine integrand_rate hk.geom hk.reg hf hv (fun _ => Subset.rfl)
    (norm_nonneg emissionTimescale) (fun p hp ha _ hz => ?_)
  obtain ⟨_, h, hj⟩ := hk.bound p hp ha
  exact ⟨_, h, (hj.mono_set (rawCap_sub hz)).mono (size_le (domain_sub hp).2.2.2 h.hi)⟩

end Data

end Raw

/-! ## Window parameters -/

/-- Coordinates after partitioning the ray integral. Both lag and spin
vary around given positive scales. -/
structure Window where
  /-- Lower lag bound -/
  gap : 𝓡
  /-- Representative spin norm -/
  mass : ℝ
  gpos : 0 < gap
  short : gap < dMax
  mpos : 0 < mass
  light : mass ≤ slack ^ 4 * ‖hM‖

/-- Directions after windowing. Retain almost the full cap;
if very close to zero delay, the last width may be smaller. -/
def crop (d : 𝓡) : Set Pt := {v |
  ‖v.t‖ ≤ width d / slack ^ 32 ∧ ‖v.z‖ ≤ width d / slack ^ 32 ∧
  ‖v.y‖ ≤ (slack ^ 32)⁻¹ ∧ ‖v.q‖ ≤ (‖B‖ * slack ^ 32)⁻¹ ∧
  ‖v.φ‖ ≤ (slack ^ 32)⁻¹ ∧ ‖v.d‖ ≤ ‖d‖ / slack ^ 32}

/-- Length of a period. -/
abbrev period : 𝓡 := 2 * cpi

theorem period_pos : 0 < period := mul_pos zero_lt_two cpi_pos

theorem norm_period : ‖period‖ = 1 := by
  rw [period, norm_mul, norm_ofNat_col, norm_cpi, one_mul]

def speedI : CIvl := ⟨qBand.lo, qBand.hi, qBand.lo_le⟩
def lagI : CIvl := ⟨0, dMax, dMax_pos.le⟩

/-- Fixed phase window. -/
def phaseI : CIvl := ⟨0, 4 * period, mul_nonneg (by tfast) period_pos.le⟩

theorem phase_unit : phaseI.Unit := by
  change ‖4 * period - 0‖ = 1
  rw [sub_zero, norm_mul, norm_ofNat_col, one_mul, norm_period]

namespace Window
variable (w : Window)

/-- Typical lag size. -/
abbrev d := ‖w.gap‖
/-- Lag scale floored at `B`. -/
abbrev span := max ‖B‖ w.d
/-- Oscillation parameter. -/
abbrev freq := max 1 (w.d * w.mass)
/-- Natural rate of spacetime differentiation (cf. `rate`). -/
abbrev speed := ‖B‖ * max w.mass w.span⁻¹

/-- Amplitude budget. -/
abbrev budget (j : ℕ) := slack ^ 20 * ‖hM‖ * ‖B‖ * w.span * w.speed ^ (2 - j)

/-- Cost after the oscillator estimate on the straightened kernel. -/
abbrev price (j : ℕ) :=
  (((w.d / ‖B‖) * w.d * cond ^ 10000 * w.freq ^ (-11/6 : ℝ)) * (w.budget j / w.d))

structure Active (k : Geometry) (p : Pt) (R : ℝ) : Prop extends k.Local p R where
  lag : p.d ∈ Ioo w.gap dMax
  delay : ‖p.d‖ ≤ slack * w.d
  spin : R ≤ slack ^ 4 * w.mass
  spin' : w.mass ≤ slack ^ 4 * R
  phase : p.φ ∈ Icc period (3 * period)

/-- A single window summand is to satisfy these hypotheses. -/
structure Piece (k : Data) (j : ℕ) : Prop where
  le : j ≤ 2
  geom : k.Regular
  reg : RegularOn k.amp domain
  bound : ∀ p ∈ domain, k.amp p ≠ 0 →
    (∃ R, w.Active k.toGeometry p R) ∧ JetBound (crop p.d) k.amp p (w.budget j)

/-! ### Price of integration -/

theorem d_pos : 0 < w.d := norm_pos_iff.mpr w.gpos.ne'

theorem d_le : w.d ≤ ‖emissionTimescale‖ := (norm_mono w.gpos.le w.short.le).trans_eq norm_dMax

theorem freq_one : 1 ≤ w.freq := le_max_left ..

theorem span_pos : 0 < w.span := width_pos _

theorem speed_pos : 0 < w.speed := rate_pos ..

theorem budget_pos (j) : 0 < w.budget j :=
  mul_pos (mul_pos (by tfast) w.span_pos) (pow_pos w.speed_pos _)

theorem speed_eq : w.speed = ‖B‖ * w.freq / w.span := by trop [w.light, w.mpos]

theorem speed_ge : ‖B‖ / ‖emissionTimescale‖ ≤ w.speed := by trop [w.d_le]

theorem freq_le : w.freq ≤ Real.exp 0.581 := by trop [w.d_le, w.light]

/-- Paying also for derivative costs with slack. -/
theorem pay {j} (hj : j ≤ 2) :
    w.price j * (cond ^ 2 * w.speed) ^ j ≤ Real.exp (-0.02) := by
  have he : w.speed ^ (2 - j) * w.speed ^ j = w.speed ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [mul_pow (cond ^ 2)]
  have hc := pow_le_pow_right₀ (show 1 ≤ cond ^ 2 by tfast) hj
  trop [he, hc, w.freq_le, w.speed_eq, w.d_pos, w.mpos,
    pow_pos w.speed_pos j, pow_pos (show 0 < cond ^ 2 by tfast) j]

variable {w} {k : Geometry} {p : Pt} {R : ℝ}

theorem Active.d_le (h : w.Active k p R) : w.d ≤ ‖p.d‖ :=
  norm_mono w.gpos.le h.lag.1.le

/-- Converting the point-dependent amplitude budget to window costs. -/
theorem Active.size_le_budget (h : w.Active k p R) (j) :
    size j p.d R ≤ w.budget j := by
  have hr : rate p.d R ≤ slack ^ 4 * w.speed := by
    unfold rate width
    trop [h.d_le, h.spin]
  have hr' := pow_le_pow_left₀ (rate_pos ..).le hr (2 - j)
  rw [mul_pow] at hr'
  have hc := pow_le_pow_right₀ (show 1 ≤ slack ^ 4 by tfast) (Nat.sub_le 2 j)
  unfold size width
  trop [hr', hc, h.delay, pow_pos w.speed_pos (2 - j),
    pow_pos (show 0 < slack ^ 4 by tfast) (2 - j)]

theorem Active.phase_lo (h : w.Active k p R) : 1 ≤ ‖p.φ - phaseI.lo‖ := by
  change 1 ≤ ‖p.φ - 0‖
  rw [sub_zero, ← norm_period]
  exact norm_mono period_pos.le h.phase.1

theorem Active.phase_hi (h : w.Active k p R) : 1 ≤ ‖p.φ - phaseI.hi‖ := by
  rw [norm_sub_rev, ← norm_period]
  apply norm_mono period_pos.le
  apply le_sub_comm.mp
  change p.φ ≤ 4 * period - period
  rw [show (4 : 𝓡) = 3 + 1 by norm_num, add_one_mul, add_sub_cancel_right]
  exact h.phase.2

theorem Active.high (h : w.Active k p R) (hf : cond ^ 1000 < w.freq) :
    slack * ‖sig‖ < R := by
  trop [w.d_le, h.spin', hf]

theorem Active.scaled (h : w.Active k p R) : ‖p.d‖ * R ≤ slack ^ 5 * w.freq := by
  trop [h.delay, h.spin]

theorem Active.unscaled (h : w.Active k p R) (hf : cond ^ 1000 < w.freq) :
    w.freq ≤ slack ^ 4 * (‖p.d‖ * R) := by
  trop [h.d_le, h.spin', hf]

end Window

/-! ### Directions and Jacobian -/

variable {p : Pt} {d : 𝓡}

theorem zero_crop (d) : 0 ∈ crop d := by
  have s : ‖(0 : 𝓡)‖ ≤ (slack ^ 32)⁻¹ := by tfast
  have w : ‖(0 : 𝓡)‖ ≤ width d / slack ^ 32 := by trop [width_pos d]
  have q : ‖(0 : 𝓡)‖ ≤ (‖B‖ * slack ^ 32)⁻¹ := by tfast
  have e : ‖(0 : 𝓡)‖ ≤ ‖d‖ / slack ^ 32 := by trop
  exact ⟨w, w, s, q, s, e⟩

theorem axes_crop (d : 𝓡) (p : Pt) :
    Axes (crop d) p (width d / slack ^ 32) (width d / slack ^ 32)
      (slack ^ 32)⁻¹ (‖B‖ * slack ^ 32)⁻¹ (slack ^ 32)⁻¹ (‖d‖ / slack ^ 32) :=
  axes (zero_crop d) (fun _ h => h) p

theorem scale_crop (c : 𝓡) (hc : ‖c‖ ≤ slack ^ 30) (v) (hv : v ∈ crop d) : c • v ∈ cap d := by
  have lag {x : 𝓡} (h : ‖x‖ ≤ width d / slack ^ 32) : ‖c * x‖ ≤ width d / slack := by
    trop [hc, h, width_pos d]
  have unit {x : 𝓡} (h : ‖x‖ ≤ (slack ^ 32)⁻¹) : ‖c * x‖ ≤ slack⁻¹ := by trop [hc, h]
  obtain ⟨t, z, y, q, f, e⟩ := hv
  refine ⟨lag t, lag z, unit y, ?_, unit f, lag ?_⟩
  · show ‖c * v.q‖ ≤ _; trop [hc, q]
  · trop [norm_le_width d, e]

theorem crop_sub : crop d ⊆ cap d :=
  fun v h => one_smul 𝓡 v ▸ scale_crop 1 (by tfast) v h

/-- Perturbing only the output. -/
abbrev horizontal : Set Pt := ((bandCap ×ˢ {0}) ×ˢ {0}) ×ˢ {0}

private theorem unpack {v} (h : v ∈ horizontal) :
    ‖v.t‖ ≤ 1 ∧ ‖v.z‖ ≤ 1 ∧ v.y = 0 ∧ v.q = 0 ∧ v.φ = 0 ∧ v.d = 0 := by
  obtain ⟨⟨⟨⟨ht, hy⟩, hq⟩, hf⟩, hd⟩ := h
  exact ⟨(le_max_left ..).trans ht, (le_max_right ..).trans ht, hy, hq, hf, hd⟩

theorem horizontal_raw (z) : horizontal ⊆ rawCap z := by
  intro v hv
  obtain ⟨t, s, y, q, f, e⟩ := unpack hv
  refine ⟨t, s, y, ?_, f, e⟩
  rw [q]; trop

theorem horizontal_crop (d) : horizontal ⊆ crop d := by
  intro v hv
  obtain ⟨t, z, y, q, f, e⟩ := unpack hv
  have w : 1 ≤ width d / slack ^ 32 := by trop [B_le_width d]
  refine ⟨t.trans w, z.trans w, ?_⟩
  rw [y, q, f, e]
  exact (zero_crop d).2.2

theorem Window.Piece.raw {w : Window} {k : Data} {j : ℕ} (hk : w.Piece k j)
    {f : Surf → 𝓒} (hf : FieldOn f) (hv : Vanishes f) :
    ∃ N, ∀ p ∈ rect, JetBound horizontal (k.integrand f) p N := by
  refine Data.integrand_rate hk.geom hk.reg hf hv horizontal_raw
    (w.budget_pos j).le (fun p hp ha _ _ => ?_)
  obtain ⟨⟨_, h⟩, hj⟩ := hk.bound p hp ha
  exact ⟨_, h.toLocal, hj.mono_set (horizontal_crop _)⟩

theorem cd_q (p v : Pt) : HasRegularDerivAlongAt p v Pt.q v.q :=
  HasRegularDerivAlongAt.id.fst.fst.snd

namespace Geometry

variable {k : Geometry}

theorem Regular.dirDerivWithin_err (hk : k.Regular) (hp : p ∈ domain) (v : Pt) :
    dirDerivWithin univ v k.tau p - -(v.q / p.q ^ 2) = dirDerivWithin univ v k.err p := by
  have ht := (hk.regTau.regAt (isOpen_domain.mem_nhds hp)).cdat v
  exact (ht.sub ((cd_q p v).inv (qBand.ne hp.2.2.1))).eqn.symm

/-- Jacobian factor from speed to earlier time, divided by the lag. -/
def jac (k : Geometry) (p : Pt) := -(dirDerivWithin univ eqDir k.tau p)

theorem Regular.jac (hk : k.Regular) (hp : p ∈ domain) :
    0 < k.jac p ∧ ‖k.jac p‖ = 1 := by
  have hq := norm_of_mem_qBand hp.2.2.1
  have h : ‖dirDerivWithin univ eqDir k.err p‖ ≤ Real.exp (-0.1) :=
    ((hk.jetErr p hp).dirDerivWithin_of_smul_mem
      (inv_ne_zero (cpowN_pos _).ne') (eqDir_cap _)).norm.trans
      (by tfast)
  have e : 1 / p.q ^ 2 - k.jac p = dirDerivWithin univ eqDir k.err p := by
    rw [← hk.dirDerivWithin_err hp, sub_neg_eq_add, Geometry.jac, sub_neg_eq_add, add_comm]
    rfl
  rw [← e] at h
  have hlt : 1 / p.q ^ 2 - k.jac p < 1 / p.q ^ 2 :=
    col_lt (one_div_nonneg.mpr (sq_nonneg _)) (by trop [h, hq])
  rw [sub_lt_comm, sub_self] at hlt
  exact ⟨hlt, by trop [h, hq]⟩

theorem Local.pos {R} (hl : k.Local p R) : 0 < R := by trop [hl.lo]

theorem Regular.reg_jac (hk : k.Regular) : RegularOn k.jac domain :=
  (hk.regTau.cds_univ isOpen_domain [eqDir]).neg

theorem Regular.jet_jac (hk : k.Regular) (hp : p ∈ domain) :
    JetBound (cap p.d) k.jac p 1 :=
  ((hk.osc_tau hp).toMap.dirDerivWithin_of_smul_mem
    (inv_ne_zero (cpowN_pos _).ne') (eqDir_cap _)).neg.mono (by tfast)

end Geometry

/-! ### An intrinsic spin proxy

We don't assume a smoothly varying spin scale. To smoothly partition
nonetheless, measure the size by the angle and its angular derivative;
their simultaneous smallness is excluded at the larger spin scales.
-/

/-- Phase direction on a ray. -/
def phaseDir : Pt := ((0, 1), 0)

abbrev ratio : 𝓡 := cpowN 5e-9

private theorem phase_skew (u d) : ratio⁻¹ • phaseDir ∈ skew u d := by
  have eq : ratio⁻¹ • phaseDir = ((0, ratio⁻¹), 0) := by simp [phaseDir]
  rw [eq]
  obtain ⟨a, b, c, g, -, f⟩ := zero_cap d
  have s : ‖ratio⁻¹‖ ≤ slack⁻¹ := by tfast
  refine ⟨⟨a, b, c, g, s, f⟩, ?_⟩
  change ‖0 - u * 0‖ ≤ _
  trop [width_pos d]

namespace Geometry

abbrev tilt (k : Geometry) := dirDerivWithin univ phaseDir k.ang

def gauge (k : Geometry) (p : Pt) := sig ^ 2 + k.ang p ^ 2 + k.tilt p ^ 2

variable {k : Geometry} {R : ℝ}

theorem Regular.reg_gauge (hk : k.Regular) : RegularOn k.gauge domain :=
  ((RegularOn.const _).add (hk.regAng.pow _)).add
    ((hk.regAng.cds_univ isOpen_domain [phaseDir]).pow _)

theorem sig_le_gauge (k : Geometry) (p : Pt) : sig ^ 2 ≤ k.gauge p :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem gauge_lo (k : Geometry) (p : Pt) : ‖sig‖ ^ 2 ≤ ‖k.gauge p‖ := by
  rw [← norm_pow]
  exact norm_mono (sq_nonneg _) (sig_le_gauge k p)

theorem Local.jet_gauge (hl : k.Local p R) :
    JetBound (cap p.d) k.gauge p ((slack ^ 2 * R) ^ 2) := by
  have ht := hl.ang.dirDerivWithin_of_smul_mem (inv_ne_zero (cpowN_pos _).ne') (phase_skew k.u p.d).1
  exact (((JetBound.const _).add (hl.ang.pow _)).add (ht.pow _)).mono (by trop [hl.lo])

theorem chart_self (k : Geometry) (p step) : k.chart p step p = 0 := by
  simp only [chart, sub_self, zero_div]
  rfl

private theorem dirDerivWithin_model (hk : k.Regular) (hp : p ∈ domain)
    {b : V → 𝓡} (hb : RegularAt b 0) (step a : 𝓡) :
    dirDerivWithin univ phaseDir (fun p' => k.ang p' - a * b (k.chart p step p')) p =
      k.tilt p - a * (dirDerivWithin univ eφ b 0 +
        dirDerivWithin univ phaseDir k.err p / step * dirDerivWithin univ eη b 0) := by
  let D := dirDerivWithin univ phaseDir k.err p / step
  have ht := (hk.regTau.regAt (isOpen_domain.mem_nhds hp)).cdat phaseDir
  have he : dirDerivWithin univ phaseDir k.tau p = dirDerivWithin univ phaseDir k.err p := by
    rw [← hk.dirDerivWithin_err hp, show phaseDir.q = 0 from rfl, zero_div, neg_zero, sub_zero]
  have hi := HasRegularDerivAlongAt.id (x := p) (v := phaseDir)
  have hc : HasRegularDerivAlongAt p phaseDir (k.chart p step) (eφ + D • eη) := by
    refine (((ht.sub (.const _)).div_const _).prod
      ((hi.fst.fst.fst.snd.sub (.const _)).prod (hi.fst.snd.sub (.const _)))).of_eq ?_
    rw [he, sub_zero, sub_zero, sub_zero]
    simp only [eφ, eη, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero,
      zero_add, add_zero]
    rfl
  have hg := (hk.regAng.regAt (isOpen_domain.mem_nhds hp)).cdat phaseDir
  rw [(hg.sub ((hc.after b (by rwa [chart_self])).const_mul a)).eqn,
    chart_self, dirDerivWithin_add_dir, dirDerivWithin_smul_dir]
  rfl

/-- The gauge is not too small: otherwise the model applies, and would
simultaneously have small phase derivative and small value. -/
theorem Regular.gauge (hk : k.Regular) (hp : p ∈ domain) (hl : k.Local p R) :
    R ^ 2 ≤ slack ^ 6 * ‖k.gauge p‖ := by
  by_contra! h
  have hr := hl.pos
  obtain ⟨b, step, a, hb, ⟨hs, -⟩, ha, hj⟩ := hl.model (by trop [h, hr, k.gauge_lo p])
  have hm : ‖k.ang p ^ 2‖ ≤ ‖k.gauge p‖ := norm_mono (sq_nonneg _)
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))
  have ht : ‖k.tilt p ^ 2‖ ≤ ‖k.gauge p‖ := norm_mono (sq_nonneg _)
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h0 := hj.norm
  rw [chart_self] at h0
  have hsmall : ‖b 0‖ < 1 := by trop [hm, h, ha, h0, hr]
  refine hsmall.ne (hb.stationary ?_).1
  have hv := phase_skew k.u p.d
  have hc := inv_ne_zero (show ratio ≠ 0 from (cpowN_pos _).ne')
  have he := ((hk.jetErr p hp).dirDerivWithin_of_smul_mem hc hv.1).norm
  have hj' := (hj.dirDerivWithin_of_smul_mem hc hv).norm
  rw [dirDerivWithin_model hk hp hb.reg] at hj'
  have hb' : ‖dirDerivWithin univ eη b 0‖ ≤ 1 := hb.bound [eη] (by simp) (by simp [norm_eη])
  trop [hj', ht, he, hb', hr, h, ha, hs]

theorem Regular.jet_crop_gauge (hk : k.Regular) (hp : p ∈ domain) (hl : k.Local p R) :
    JetBound (crop p.d) k.gauge p ‖k.gauge p‖ :=
  ((shrink_offset hl.jet_gauge.toOffset (by tfast)
    scale_crop).mono (by trop [hk.gauge hp hl, hl.pos])).cjet le_rfl

end Geometry

end HarmonicTransfer.BroadInversion.Ray

end

end OAI.MathematicalPhysics.NavierStokes
