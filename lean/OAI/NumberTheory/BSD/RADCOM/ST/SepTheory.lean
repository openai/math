module
public import OAI.NumberTheory.BSD.RADCOM.ST.Separator
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

open Filter Set MeasureTheory
open scoped Topology

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST

open Profile

variable {G : QGroup}

/-- Hypotheses on tests, height in one tape, and width-zero slot charge.
As usual here values are normalized by the multiplier. -/
structure SepTheory (w : ℝ) (i : Intensity G) (reg : Profile G → Prop)
    (charge : Box → Profile G → EReal) (cost : Profile G → EReal) : Prop where
  w_pos : 0 < w
  separates : Separates charge
  reg_zero : reg 0
  reg_sup : ∀ ⦃P Q⦄, reg P → reg Q → reg (P ⊔ Q)
  reg_of_charge_lt : ∀ ⦃B : Box⦄ ⦃P⦄, P ≤ B.profile → charge B P < ⊤ → reg P
  cost_zero : cost 0 = 0
  cost_sup : ∀ P Q, cost (P ⊔ Q) ≤ cost P + cost Q
  cost_le : ∀ ⦃B : Box⦄ ⦃P⦄, P ≤ B.profile → B.mass ≤ w →
    cost P ≤ charge B P + ↑(w * i.M P : ℝ)

variable {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
  {charge : Box → Profile G → EReal} {cost : Profile G → EReal}

/-- A box-band with a sector and a smaller compact target inside it. -/
structure Patch (G : QGroup) where
  I : Band
  F : Set G
  U : Set G
  compact : IsCompact F
  isOpen : IsOpen U
  sub : F ⊆ U
  nonempty : (interior F).Nonempty

namespace Patch

variable (p : Patch G)

/-- Band × inner phase (interior). -/
def core : Set (Z G) := p.I.strip ∩ Z.g ⁻¹' interior p.F

lemma isOpen_core : IsOpen p.core :=
  p.I.isOpen_strip.inter (isOpen_interior.preimage Z.continuous_g)

/-- Band × phase. -/
def area : Set (Z G) := p.I.strip ∩ Z.g ⁻¹' p.U

/-- Can take separators on any band translate. -/
def Works (charge : Box → Profile G → EReal) (C : ℝ) : Prop :=
  ∀ B : Box, B.ell = p.I.ell →
    ∃ P : Profile G, P.Lsc ∧ B.sector p.F ≤ P ∧ P ≤ B.sector p.U ∧
      charge B P ≤ ↑(C * B.nuLo * B.h^2 : ℝ)

lemma sector_translate (B : Box) {F : Set G} (hF : MeasurableSet F) (n : ℝ) :
    (B.translate n).sector F = (B.sector F).rt (Z.tau n) := by
  classical
  ext z
  simp only [rt_apply, Box.sector_apply _ hF, indicator, mem_inter_iff, mem_preimage,
    Box.band_translate, Box.h_translate]
  have h : z ∈ (B.band.translate n).strip ↔ _ := B.mem_strip_translate (Z.tau n)
  rw [h]
  simp

end Patch

theorem small_patch (hs : Separates charge) {z : Z G} {O : Set (Z G)} (hz : O ∈ 𝓝 z)
    {ok : ℝ → Prop} (he : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ok ℓ) :
    ∃ (p : Patch G), z ∈ p.core ∧ p.area ⊆ O ∧ ok p.I.ell ∧
      ∃ C : ℝ, 0 < C ∧ p.Works charge C := by
  obtain ⟨ε, hε, hO⟩ := Metric.mem_nhds_iff.mp hz
  let U := Metric.ball z.g ε
  have hU : IsOpen U := Metric.isOpen_ball
  obtain ⟨F, hF, hzF, hFU⟩ := exists_compact_subset hU (Metric.mem_ball_self hε)
  have hs' : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ),
      0 < ℓ ∧ ℓ ≤ 0.54 ∧ ℓ < ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
      (show (0 : ℝ) < 0.54 by norm_num)), mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with _ h h' h''
    exact ⟨h, h', h''⟩
  obtain ⟨ℓ, ⟨hl, hl', hl''⟩, hok, C, hC, hc⟩ := (hs'.and (he.and (hs hF hU hFU))).exists
  let I := Band.ofEll (z.t - ℓ/2) ℓ hl hl'
  have hi : I.ell = ℓ := Band.ell_ofEll ..
  refine ⟨⟨I, F, U, hF, hU, hFU, ⟨_, hzF⟩⟩, ⟨?_, hzF⟩, ?_, hi.symm ▸ hok, C, hC,
    fun B h => hc B (h.trans hi)⟩
  · change z.t - ℓ/2 < z.t ∧ z.t < z.t - ℓ/2 + ℓ
    constructor <;> linarith
  · rintro x ⟨hx, hx'⟩
    apply hO
    rw [Metric.mem_ball, Z.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    change z.t - ℓ/2 < x.t ∧ x.t < z.t - ℓ/2 + ℓ at hx
    exact ⟨by constructor <;> linarith, hx'⟩

lemma freq_eq (I : Band) : I.nuHi = I.nuLo * Real.exp I.ell := by
  unfold Band.nuHi Band.nuLo Band.ell
  rw [← Real.exp_add]; ring_nf

lemma freq_translate (I : Band) (t : ℝ) :
    (I.translate t).nuLo = I.nuLo * Real.exp t :=
  Real.exp_add ..

lemma M_bound {B : Box} {P : Profile G} (i : Intensity G) (h : P ≤ B.profile) :
    i.M P ≤ B.nuHi * B.mass :=
  (i.M_le_nuHi_mul_m h).trans (mul_le_mul_of_nonneg_left (i.m_le_mass h) B.nuHi_pos.le)

namespace SepTheory

variable (T : SepTheory w i reg charge cost)
include T

theorem regular (B : Box) (hw : B.mass ≤ w) {P : Profile G} (hb : P ≤ B.profile)
    {C : ℝ} (hc : charge B P ≤ ↑C) :
    reg P ∧ cost P ≤ ↑(C + w * i.M P : ℝ) :=
  ⟨T.reg_of_charge_lt hb (hc.trans_lt (EReal.coe_lt_top _)),
    (T.cost_le hb hw).trans (by rw [EReal.coe_add]; gcongr)⟩

theorem cost_bound (B : Box) (hw : B.mass ≤ w) {P : Profile G} (hb : P ≤ B.profile)
    {C : ℝ} (hc : charge B P ≤ ↑(C * B.nuLo * B.h^2 : ℝ)) :
    cost P ≤ ↑((C * B.h^2 + Real.exp B.ell * w^2) * B.nuLo : ℝ) := by
  refine (T.regular B hw hb hc).2.trans (EReal.coe_le_coe_iff.mpr ?_)
  have h : i.M P ≤ B.nuHi * w :=
    (M_bound i hb).trans (mul_le_mul_of_nonneg_left hw B.nuHi_pos.le)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h T.w_pos.le)).trans ?_
  rw [freq_eq]
  exact le_of_eq (by ring)

/-- Regular bumps of given height on all time translates, with a uniform cost bound. -/
theorem bump {z : Z G} {O : Set (Z G)} (hz : O ∈ 𝓝 z) {h : ℝ} (hh : 0 < h) :
    ∃ V ∈ 𝓝 z, ∃ D : ℝ, ∀ t : ℝ,
      ∃ P : Profile G, P.Lsc ∧ (∀ x ∈ V, h ≤ P x) ∧ (∀ x, P x ≤ h) ∧ P.support ⊆ O ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
  obtain ⟨p, hp, ha, hw, C, _, hc⟩ := small_patch T.separates hz (ok := fun ℓ => ℓ ≤ w / h)
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos T.w_pos hh)))
  refine ⟨_, p.isOpen_core.mem_nhds hp,
    (C * h^2 + Real.exp p.I.ell * w^2) * p.I.nuLo, fun t => ?_⟩
  let B : Box := ⟨p.I, h, hh.le⟩
  let Bt := B.translate t
  have hi : Bt.ell = p.I.ell := p.I.ell_translate t
  obtain ⟨P, hl, hF, hU, hC⟩ := hc Bt hi
  have hb : P ≤ Bt.profile := hU.trans (Bt.sector_le_profile p.U)
  have hm : Bt.mass ≤ w := (B.mass_translate t).le.trans ((le_div_iff₀' hh).mp hw)

  unfold Bt at hF hU
  rw [Patch.sector_translate _ p.compact.measurableSet] at hF
  rw [Patch.sector_translate _ p.isOpen.measurableSet] at hU
  have hF' : B.sector p.F ≤ P.rt (Z.tau t)⁻¹ := by
    simpa using rt_mono hF (Z.tau t)⁻¹
  have hU' : P.rt (Z.tau t)⁻¹ ≤ B.sector p.U := by
    simpa using rt_mono hU (Z.tau t)⁻¹
  refine ⟨P.rt (Z.tau t)⁻¹, hl.rt _, ?_, fun x =>
    (hb _).trans (Bt.profile_le _), ?_, ?_⟩
  · intro x hx
    refine le_trans ?_ (hF' x)
    rw [B.sector_apply p.compact.measurableSet,
      indicator_of_mem (show x ∈ B.strip ∩ Z.g ⁻¹' p.F from ⟨hx.1, show x.g ∈ p.F from interior_subset hx.2⟩)]
  · refine (support_mono hU').trans ((show (B.sector p.U).support ⊆ p.area from ?_).trans ha)
    intro x hx
    by_contra hn
    change x ∉ B.strip ∩ Z.g ⁻¹' p.U at hn
    apply hx
    rw [B.sector_apply p.isOpen.measurableSet, indicator_of_notMem hn]
  · rw [rt_inv_cancel']
    refine ⟨(T.regular Bt hm hb hC).1, (T.cost_bound Bt hm hb hC).trans ?_⟩
    rw [hi, mul_assoc, show Bt.nuLo = _ from freq_translate p.I t]
    exact le_rfl

theorem cover {Q : Profile G} (hl : Q.Lsc) {K : Set (Z G × ℝ)}
    (hK : IsCompact K) (hsub : K ⊆ Q.hypo) :
    ∃ D : ℝ, ∀ t : ℝ,
      ∃ P : Profile G, P.Lsc ∧ K ⊆ P.hypo ∧ P ≤ Q ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · refine ⟨0, fun t => ⟨0, lsc_zero, empty_subset _, zero_le, T.reg_zero, ?_⟩⟩
    simp [T.cost_zero]
  · rintro S S' h ⟨D, hD⟩
    refine ⟨D, fun t => ?_⟩
    obtain ⟨P, h1, h2, h3⟩ := hD t
    exact ⟨P, h1, h.trans h2, h3⟩
  · rintro S S' ⟨D, hD⟩ ⟨D', hD'⟩
    refine ⟨D+D', fun t => ?_⟩
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := hD t
    obtain ⟨P', h1', h2', h3', h4', h5'⟩ := hD' t
    refine ⟨P ⊔ P', h1.sup h1', ?_, sup_le h3 h3', T.reg_sup h4 h4', ?_⟩
    · rw [hypo_sup]
      exact union_subset_union h2 h2'
    · rw [rt_sup, add_mul, EReal.coe_add]
      exact (T.cost_sup ..).trans (add_le_add h5 h5')
  · intro x hx
    obtain ⟨h, hh, hh'⟩ := exists_between (hsub hx).2
    obtain ⟨V, hV, D, hD⟩ := T.bump (hl x.1 h hh') ((hsub hx).1.trans_lt hh)
    refine ⟨K ∩ (V ×ˢ Iio h), inter_mem_nhdsWithin _ (prod_mem_nhds hV (Iio_mem_nhds hh)),
      D, fun t => ?_⟩
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := hD t
    refine ⟨P, h1, ?_, ?_, h5⟩
    · rintro y ⟨hyK, hyV, hy⟩
      exact ⟨(hsub hyK).1, lt_of_lt_of_le hy (h2 _ hyV)⟩
    · intro y
      by_cases hy : y ∈ P.support
      · exact (h3 y).trans (le_of_lt (h4 hy))
      · exact (P.eq_zero_of_notMem_support hy).le.trans (Q.nonneg y)

theorem interpolate {Q Q₀ : Profile G} (hl : Q.Lsc) (hc : Q₀ ≪ₚ Q) :
    ∃ D : ℝ, ∀ t : ℝ,
      ∃ P : Profile G, P.Lsc ∧ Q₀ ≤ P ∧ P ≤ Q ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
  obtain ⟨D, hD⟩ := T.cover hl Q₀.isCompact_closure_hypo hc
  refine ⟨D, fun t => ?_⟩
  obtain ⟨P, h1, h2, h3⟩ := hD t
  refine ⟨P, h1, fun z => ?_, h3⟩
  by_contra! hz
  exact lt_irrefl _ (h2 (subset_closure (show (z, P z) ∈ Q₀.hypo from ⟨P.nonneg _, hz⟩))).2

theorem focus (z : Z G) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Profile G, P.Lsc ∧ reg P ∧ P.ThinAt z ε ∧ 0 < P.mass ∧
      cost P ≤ ↑(w * i.M P + ε * P.mass : ℝ) := by
  obtain ⟨p, _, ha, _, C, hC, hc⟩ := small_patch T.separates (Metric.ball_mem_nhds z hε)
    (ok := fun _ => True) (Eventually.of_forall (fun _ => trivial))
  have hf : 0 < G.haar.real p.F := by
    apply ENNReal.toReal_pos _ (measure_ne_top G.haar p.F)
    exact (lt_of_lt_of_le (isOpen_interior.measure_pos _ p.nonempty)
      (measure_mono interior_subset)).ne'
  let a := ε * p.I.ell * G.haar.real p.F
  obtain ⟨h, hh, h'⟩ := exists_between (show 0 < min ε
    (min (w / p.I.ell) (a / (C * p.I.nuLo))) by
      unfold a; have := T.w_pos; positivity)
  obtain ⟨h1, h2, h3⟩ : h ≤ ε ∧ h ≤ w / p.I.ell ∧ h ≤ a / (C * p.I.nuLo) := by
    simpa only [le_min_iff] using h'.le

  let B : Box := ⟨p.I, h, hh.le⟩
  obtain ⟨P, hl, hF, hU, hc⟩ := hc B rfl
  have hb := hU.trans (B.sector_le_profile _)
  have hm : B.mass ≤ w := (le_div_iff₀ p.I.ell_pos).mp h2
  obtain ⟨hr, hc⟩ := T.regular B hm hb hc
  have hlower : B.mass * G.haar.real p.F ≤ P.mass := by
    rw [← B.mass_sector p.compact.measurableSet, ← Intensity.m_haar, ← Intensity.m_haar]
    exact (Intensity.haar G).m_mono hF
  refine ⟨P, hl, hr, ⟨fun x => (hb x).trans ((B.profile_le _).trans h1), ?_⟩,
    lt_of_lt_of_le (mul_pos (B.mass_pos.mpr hh) hf) hlower, ?_⟩
  · intro x hx
    apply le_of_lt
    apply ha
    by_contra hn
    change x ∉ B.strip ∩ Z.g ⁻¹' p.U at hn
    have : 0 < B.sector p.U x := hx.trans_le (hU x)
    rw [B.sector_apply p.isOpen.measurableSet, indicator_of_notMem hn] at this
    exact lt_irrefl _ this
  · refine hc.trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [add_comm]
    refine add_le_add le_rfl ?_
    calc
      C * B.nuLo * B.h^2 = (C * p.I.nuLo * h) * h := by rw [sq, ← mul_assoc]
      _ ≤ a * h := mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity)).mp h3) hh.le
      _ = ε * (B.mass * G.haar.real p.F) := by simp only [Box.mass, B, a]; ring
      _ ≤ ε * P.mass := by gcongr

end SepTheory

/-- Weak separator statement at negative bands for tape of fixed width, for coset argument. -/
def NegativeSep (w : ℝ) (cost : Profile G → EReal) : Prop :=
  ∀ ⦃F U : Set G⦄, IsCompact F → IsOpen U → F ⊆ U →
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atBot,
      ∀ B : Box, B.ell = ℓ → B.lo = t → B.mass = w →
        ∃ P, B.sector F ≤ P ∧ P ≤ B.sector U ∧ cost P ≤ ε

theorem SepTheory.negativeSep (T : SepTheory w i reg charge cost) : NegativeSep w cost := by
  intro F U hF hU hFU
  filter_upwards [T.separates hF hU hFU] with ℓ h
  obtain ⟨C, _, hc⟩ := h
  intro ε hε
  let D := C * (w / ℓ)^2 + Real.exp ℓ * w^2
  have hlim : Tendsto (fun t => D * Real.exp t) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul D
  filter_upwards [hlim.eventually (ge_mem_nhds hε)] with t ht
  rintro B rfl rfl hm
  obtain ⟨P, _, h₁, h₂, h₃⟩ := hc B rfl
  refine ⟨P, h₁, h₂, (T.cost_bound B hm.le (h₂.trans (B.sector_le_profile _)) h₃).trans ?_⟩
  rw [show B.h = w / B.ell from (eq_div_iff B.ell_pos.ne').mpr hm]
  exact EReal.coe_le_coe_iff.mpr ht

end OAI.NumberTheory.BSD.RADCOM.ST
