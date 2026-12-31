module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampReads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PufferOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Sampling estimates

We propagate bounds when sampling the station in spacetime, in particular for
its deviation from periodicity.

All estimates are proved through the closed spatial disk (the station
provides holomorphic germs, and we first estimate on the closed disk and
then continue). We work at a fixed common width smaller than that provided
by the station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Pump

open ZoomCalc Lab

variable [Request] [Design] [Block]

theorem mem_kTube {x : KV 4} :
    x ∈ kTube ↔ krad (ksp x) ≤ 1 := by
  change (ksp x) ⬝ᵥ (ksp x) ≤ 1 ↔ _
  rw [← krad_sq]
  simpa only [one_pow] using sq_le_sq₀ (krad_nonneg (ksp x)) (zero_le_one' K)

theorem tube_eq : kTube = shell 0 1 :=
  Set.ext fun x => mem_kTube.trans (and_iff_right (krad_nonneg (space x))).symm

theorem tube_subset_band : kTube ⊆ Stamp.band :=
  fun _ hx => Or.inl (mem_kTube.mp hx)

section Band

variable [KGeom]

theorem band_eq : Stamp.band = kThick (c 156) kTube := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro (h | h)
    · exact subset_kThick (mem_kTube.mpr h)
    let v := KSph.toSph (ksp x)
    refine ⟨ktx (x 0) v.1, mem_kTube.mpr ?_, mem_disc.mpr ?_⟩
    · rw [ksp_ktx, KSph.krad_val]
    change High _ (krad (ksp x) - 1) at h
    have h' := h.smul_price (exactPrice_ksph_val v).price
    rw [add_zero, sub_smul, one_smul, KSph.krad_smul_toSph] at h'
    simpa only [ktx_sub, ktx_ksp] using High.ktx
      (show High (c 156) (x 0 - x 0) by rw [sub_self]; exact .zero) h'
  · rintro ⟨y, hy, h⟩
    rcases le_or_gt (krad (ksp x)) 1 with hx | hx
    · exact Or.inl hx
    obtain ⟨p, hp, hxy⟩ := mem_disc.mp h
    have hprice : Price p (ksp x - ksp y) := hxy.ksp
    exact Or.inr ⟨p, hp, (price_krad_sub hprice).of_le
      (sub_nonneg.mpr hx.le) (sub_le_sub_left (mem_kTube.mp hy) _)⟩

theorem thick_band : kThick (c 156) Stamp.band = Stamp.band := by
  rw [band_eq, kThick_idem]

theorem disc_band {x : KV 4} (hx : x ∈ Stamp.band) :
    disc (c 156) x ⊆ Stamp.band :=
  (kBall_subset_kThick hx).trans thick_band.subset

end Band

local notation "w" => (c 156 : ℝ)
local notation "lamp" => (s 600 : ℝ)

/-- Propagate a price through the added band, using the through-set property. -/
theorem price_band [KGeom] [KSee] {f : KV 4 → KMat 4 4} {p : ℝ}
    (hr : RegularZ w f Stamp.band)
    (hf : ∀ x ∈ kTube, Price p (f x)) (x) (hx : x ∈ Stamp.band) :
    Price p (f x) := by
  rw [band_eq] at hx
  obtain ⟨y, hy, hx⟩ := hx
  have ht := throughSet_tube (show 0 ≤ w from Nat.cast_nonneg _)
  exact (ht.through y hy).price_of (hr.hol y (tube_subset_band hy)) (fun _ h => hf _ h.2) x hx

theorem reg_bg [KGeom] : RegularZ w kBg Stamp.band := by
  rw [band_eq]
  exact (tightZ_kBg.regularZ (Nat.cast_nonneg _)).thick

/-- Time translate minus original. -/
def diff (a : K) (f : KV 4 → KMat 4 4) (x : KV 4) :=
  f (x + ktx a 0) - f x

theorem band_add {x : KV 4} (hx : x ∈ Stamp.band) (a : K) : x + ktx a 0 ∈ Stamp.band := by
  change krad (ksp _) ≤ _ ∨ High _ (krad (ksp _) - _)
  rw [ksp_add, ksp_ktx, add_zero]
  exact hx

theorem reg_add {f : KV 4 → KMat 4 4} (hr : RegularZ w f Stamp.band) (a : K) :
    RegularZ w (fun x => f (x + ktx a 0)) Stamp.band := by
  refine hr.comp (RegularZ.id'.add (.const _)) (fun _ hx => band_add hx a) ?_
  intro x _ y hy
  exact mem_disc.mpr (by rw [add_sub_add_right_eq_sub]; exact hy)

theorem add_ktx (x : KV 4) (a : K) :
    x + ktx a 0 = ktx (x 0 + a) (ksp x) := by
  simpa only [add_zero, ktx_ksp] using (ktx_add (x 0) a (ksp x) 0).symm

section
variable [Loom]

/-- Properties shared by the fills of the regular and rounded stations. -/
structure Run (σ : Speed) (g : LabTen) : Prop where
  regular : RegularZ w (Function.uncurry g) (Set.univ ×ˢ kTube)
  small (θ x) (hx : x ∈ kTube) : Price (lamp/2 - c 150) (g θ x - kBg x)
  speed : Price (lamp - c 150) σ
  per : PerT g kTube
  deck : DeckT g kTube
  core (x : KV 4) (hx : High w (ksp x)) (θ θ') : g θ x = g θ' x

def sample (σ : Speed) (g : LabTen) : KV 4 → KMat 4 4 :=
  Lab.stamp σ.ν g 0

theorem sample_apply (σ g x) : sample σ g x = g (x 0 • σ.ν) x := by
  rw [sample, Lab.stamp_apply, zero_add]

omit [Loom] in
theorem near_mem_tube [KGeom] {x : KV 4} (hx : High w (ksp x)) : x ∈ kTube := by
  apply mem_kTube.mpr
  by_contra! hh
  obtain ⟨p, hp, hx⟩ := hx
  have h1 := (price_krad_iff.mpr hx).of_le zero_le_one hh.le
  exact ExactPrice.one.low (h1.high ((Nat.cast_nonneg _).trans_lt hp))

namespace Run

variable {σ : Speed} {g : LabTen}

theorem ν (h : Run σ g) : Price (lamp - c 150) σ.ν :=
  (Speed.price_iff.mp h.speed).2.2

variable [KGeom]

theorem regular_band (h : Run σ g) :
    RegularZ w (Function.uncurry g) (Set.univ ×ˢ Stamp.band) := by
  simpa only [band_eq, kThick_prod, kThick_univ] using h.regular.thick

theorem regular_each (h : Run σ g) (θ) : RegularZ w (g θ) Stamp.band :=
  h.regular_band.comp ((RegularZ.const θ).pair .id') (fun _ hx => ⟨trivial, hx⟩)
    (fun _ _ _ hy => mem_kBall_prod.mpr ⟨mem_kBall, hy⟩)

/-- Regularity of spacetime sample. -/
theorem reg_sample (h : Run σ g) : RegularZ w (sample σ g) Stamp.band := by
  have hp := h.ν.mono (show 0 ≤ _ by price [])
  have hθ : RegularZ w (fun x : KV 4 => x 0 • σ.ν) Stamp.band := by
    refine ⟨(RegularZ.id'.apply 0).lifts.smul (.const _), fun _ _ _ ha _ => ?_⟩
    exact Phase.arc_iff.mpr fun i => (ha.apply 0).smul (.const (σ.ν i))
  rw [show sample σ g = _ from funext (sample_apply σ g)]
  refine h.regular_band.comp (hθ.pair .id') (fun _ hx => ⟨trivial, hx⟩) ?_
  intro x _ y hy
  refine mem_kBall_prod.mpr ⟨mem_disc.mpr ?_, hy⟩
  simpa only [add_zero, Pi.sub_apply, sub_smul] using ((mem_disc.mp hy).apply 0).smul_price hp

theorem center (h : Run σ g) (x) (hx : High w (ksp x)) : diff K.pi (sample σ g) x = 0 := by
  rw [diff, add_ktx, sample_apply, sample_apply]
  have he := h.deck (x 0 • σ.ν) (x 0) (ksp x) (by rw [ktx_ksp]; exact near_mem_tube hx)
  rw [ktx_ksp] at he
  rw [sub_eq_zero, ← he]
  apply h.core
  rwa [ksp_ktx]

variable [KSee]

theorem small_band (h : Run σ g) (θ x) (hx : x ∈ Stamp.band) :
    Price (lamp/2 - c 150) (g θ x - kBg x) :=
  price_band ((h.regular_each θ).sub reg_bg) (h.small θ) x hx

theorem price_sample (h : Run σ g) (x) (hx : x ∈ Stamp.band) :
    Price (lamp/2 - c 150) (sample σ g x - kBg x) := by
  rw [sample_apply]
  exact h.small_band _ x hx

variable [ArcTheory]

/-- A phase change of high price. The line argument uses that regularity has
a common width even in phase. -/
theorem price_phase_sub (h : Run σ g) {p : ℝ} {θ θ' : Phase} (hd : Price p (θ' - θ))
    (x) (hx : x ∈ Stamp.band) :
    Price (lamp/2 - c 150 + (p - w)) (g θ' x - g θ x) := by
  rw [← sub_sub_sub_cancel_right (g θ' x) (g θ x) (kBg x)]
  rcases le_or_gt (p - w) 0 with hp | hp
  · exact ((h.small_band _ x hx).sub (h.small_band _ x hx)).mono (add_le_of_nonpos_right hp)
  let v := mon (-(p - w)) • (θ' - θ)
  have hv : Price w v := by
    have hv := (Price.mon (-(p - w))).smul hd
    simpa only [v, neg_sub, sub_add_cancel] using hv
  have hl : Arc (fun t => θ + t • v) :=
    Phase.arc_iff.mpr fun i => Arc.line (θ i) (v i)
  have ha : Arc (fun t => g (θ + t • v) x - kBg x) := by
    refine (h.regular_band.hol (θ, x) ⟨trivial, hx⟩ (hl.pair (.const x)) ?_).sub (.const _)
    exact fun _ ht => mem_kBall_prod.mpr ⟨mapsTo_line_disc θ hv ht, mem_kBall⟩
  have hsub := ha.price_sub (fun _ _ => h.small_band _ x hx) ((Price.mon _).high hp)
    zero_mem_delta (q := p - w) (by rw [sub_zero]; exact .mon _)
  unfold v at hsub
  rwa [zero_smul, add_zero, mon_neg, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel] at hsub

/-- Near periodicity with an error smaller than wave power. The gain over the phase
drift comes from applying the phase difference estimate to the small perturbation
of the empty background. -/
theorem period (h : Run σ g) : ∀ x ∈ Stamp.band,
    Price (lamp + lamp/2 - c 157) (diff (2 * K.pi) (sample σ g) x) := by
  refine price_band ?_ ?_
  · exact (reg_add h.reg_sample _).sub h.reg_sample
  intro x hx
  rw [diff, add_ktx, sample_apply, sample_apply, ktx_zero]
  have he (θ) := h.per.time θ (x 0) (ksp x) (by rwa [ktx_ksp]) 1 .one
  simp only [mul_one, ktx_ksp] at he
  rw [he]
  have hπ : Price 0 (2 * K.pi) := by
    simpa only [add_zero] using (Price.ofNat 2).mul Price.pi_const
  refine (h.price_phase_sub (p := lamp - c 150) ?_ x (tube_subset_band hx)).mono ?_
  · rw [add_smul, add_sub_cancel_left]
    simpa only [zero_add] using hπ.smul h.ν
  · price []

/-- Propagate agreement of regular samples and samples for a neighboring station,
at bounded time. -/
theorem span (h : Run σ g) {σ' g'} (h' : Run σ' g') {p : ℝ} (hd : Price p (σ - σ'))
    (hg : ∀ θ x, x ∈ kTube → Price p (g θ x - g' θ x))
    (x) (hx : x ∈ Stamp.band) (ht : Price 0 (x 0)) :
    Price p (sample σ g x - sample σ' g' x) := by
  rw [sample_apply, sample_apply]
  have hv : Price p (σ.ν - σ'.ν) := (Speed.price_iff.mp hd).2.2
  have hphase := ht.smul hv
  rw [smul_sub, zero_add] at hphase
  have h₁ := (h.price_phase_sub hphase x hx).mono (show p ≤ _ by price [])
  have h₂ := price_band ((h.regular_each _).sub (h'.regular_each _)) (hg (x 0 • σ'.ν)) x hx
  simpa only [sub_add_sub_cancel] using h₁.add h₂

end Run

end

/-!
## Raw estimates for the pump

We apply the transfer theorem to differentiated estimates. The band includes
the active region and a collar across the wall; we obtain actual uniform
estimates there.
-/

open Ultra
open scoped Real Matrix.Norms.Elementwise

local notation "tailCost" => (c 158 : ℝ)

private theorem d_pow [UIdx] (p : ℝ) : d ^ p = stepR p := by
  rw [stepR_eq, Block.zoom_eps]

private theorem M_eq [UIdx] : M = stepR lamp := by rw [M, S_eq_s, d_pow]
private theorem m_eq [UIdx] : m = stepR (s 800) := by rw [m, S_eq_s, d_pow]

/-! ## Active points -/

theorem time_reads {t : Hy ℝ} (h : Ev (|t| ≤ 20 / m)) : ∃ τ : K, Reads τ t := by
  apply Moderate.exists_value
  have hm := (Moderate.const 20).mul (moderate_stepR (-(s 800 : ℝ)))
  simp only [stepR_neg, ← m_eq, ← div_eq_mul_inv] at hm
  exact (Budget.Bound.of_abs_le (h.mono fun ht => ht.trans (le_abs_self _))).trans hm

omit [Request] [Design] [Block] in
private theorem radius_bound (x : V 4) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (h : -δ ≤ defZ x) : rad (sp x) ≤ 1 + 4 * δ := by
  rw [defZ, sph.factor, ← rad_sq, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h
  generalize rad (sp x) = r at h ⊢
  have hrsq : r ^ 2 ≤ 1 + 4 * δ := by
    apply le_of_mul_le_mul_left _ (show 0 < -δ + 1 by linarith only [hδ'])
    linarith only [h, mul_le_mul_of_nonneg_left hδ' hδ]
  linarith only [hrsq, sq_nonneg (r - 1), hδ]

theorem active_reads {x : Hy (V 4)} (h : Ev (Puffer.active x)) :
    ∃ a ∈ Stamp.band, Reads a x := by
  obtain ⟨τ, ht⟩ := time_reads (h.mono fun hx => hx.1)
  have hr : Ev (rad (sp x) ≤ 1 + 4 * stepR tailCost) := by
    have hd : Ev (d ^ tailCost ≤ (1 : ℝ)/2) := by price []
    simp only [d_pow] at hd
    exact (h.and hd).mono fun ⟨hx, hd⟩ => radius_bound x (stepR_pos _).le hd (by
      rw [← d_pow, Real.rpow_natCast] -- align natural power
      exact hx.2)
  have hm : Moderate ‖sp x‖ :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (hr.mono fun he => (norm_le_rad _).trans he)).trans
      ((Moderate.const 1).add ((Moderate.const 4).mul (moderate_stepR _)))
  obtain ⟨v, hv⟩ : ∃ v : KV 3, Reads v (sp x) := hm.exists_norm_value
  refine ⟨ktx τ v, ?_, (ht.ktx hv).congr (.of_forall (tx_sp x))⟩
  change krad (ksp (ktx τ v)) ≤ 1 ∨ High w (krad (ksp (ktx τ v)) - 1)
  rw [ksp_ktx]
  rcases le_or_gt (krad v) 1 with h' | h'
  · exact Or.inl h'
  have hu := hv.krad.le (.add .one (.mul (.ofNat 4) (.mon _))) hr
  have hp := (Price.ofNat 4).mul (Price.mon tailCost)
  exact Or.inr ((hp.of_le (sub_nonneg.mpr h'.le) (sub_le_iff_le_add'.mpr hu)).high (by price []))

/-- A compact coordinate field on the band, with a tame representative. -/
structure Snapshot (f : KV 4 → KMat 4 4) (F : Hy Rep) : Prop where
  regular : RegularZ w f Stamp.band
  models : ModelsOn f F Stamp.band
  tame : TameZ F Stamp.band

namespace Snapshot
open SmoothBranching.Extensions

variable {f g : KV 4 → KMat 4 4} {F G : Hy Rep}

theorem sub (hf : Snapshot f F) (hg : Snapshot g G) :
    Snapshot (fun a => f a - g a) (F - G) := by
  refine ⟨hf.regular.sub hg.regular, fun _ ha _ hx =>
    (hf.models ha hx).sub (hg.models ha hx), fun a ha x hx j => ?_⟩
  obtain ⟨hd, hm⟩ := hf.tame ha hx j
  obtain ⟨hd', hm'⟩ := hg.tame ha hx j
  refine ⟨(hd.and hd').mono fun hh => hh.1.sub hh.2,
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (hm.add hm')⟩
  exact (hd.and hd').mono fun hh => (iteratedFDeriv_sub_apply hh.1 hh.2).symm ▸ norm_sub_le _ _

omit [Request] [Design] [Block] in
private theorem bg_bound (j : ℕ) :
    ∃ C, ∀ x, rad (sp x) ≤ 2 → ‖iteratedFDeriv ℝ j bg x‖ ≤ C := by
  have hc : Continuous (fun v : V 3 => iteratedFDeriv ℝ j bg (tx 0 v)) :=
    ((contDiff_bg j).continuous_iteratedFDeriv le_rfl).comp (continuous_const.tx continuous_id')
  obtain ⟨C, h⟩ := (isCompact_rad_le 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x hx => ?_⟩
  have e := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := bg) j (tx (x 0) 0) (tx 0 (sp x))
  have e₀ : (fun z => bg (z + tx (x 0) 0)) = bg := by
    funext z
    simp only [bg, sp_add, sp_tx, add_zero]
  rw [e₀, ← tx_add, zero_add, add_zero, tx_sp] at e
  rw [← e]
  exact h _ hx

theorem background [KGeom] : Snapshot kBg bg := by
  refine ⟨reg_bg, fun a _ x hx => reads_matrix_iff.mpr (fun i j => ?_), fun a ha x hx j => ?_⟩
  · by_cases h : i = j
    · subst j
      simp only [kBg, bg, Matrix.diagonal_apply_eq]
      by_cases hi : i = 0
      · simp only [ite_eq_left hi]
        exact .neg .one
      · simp only [ite_eq_right hi]
        exact hx.ksp.factor.pow _
    · simp only [kBg, bg, Matrix.diagonal_apply_ne _ h]
      exact .zero
  · have h : krad (ksp a) < 2 := by
      rcases ha with ha | ⟨p, hp, ha⟩
      · exact ha.trans_lt one_lt_two
      · by_contra! hl
        have hu : 1 ≤ krad (ksp a) - 1 := le_sub_iff_add_le.mpr (one_add_one_eq_two.trans_le hl)
        exact ExactPrice.one.low ((ha.of_le zero_le_one hu).high ((Nat.cast_nonneg _).trans_lt hp))
    obtain ⟨C, hb⟩ := bg_bound j
    exact ⟨.of_forall (contDiff_bg j).contDiffAt, (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      ((hx.ksp.krad.ev_lt (.ofNat 2) h).mono fun hr => hb x hr.le)).trans (Moderate.const C)⟩

theorem diff_time (hf : Snapshot f F) {a : K} {s : Hy ℝ} (h : Reads a s) :
    Snapshot (diff a f) (Puffer.diff s F) := by
  show Snapshot (fun b => f (b + ktx a 0) - f b) ((fun x => F (x + tx s 0)) - F)
  refine sub ⟨reg_add hf.regular _, fun _ hb _ hx =>
    hf.models (band_add hb a) (hx.add (h.ktx .zero)), fun b hb x hx j => ?_⟩ hf
  obtain ⟨hd, hm⟩ := hf.tame (band_add hb a) (hx.add (h.ktx .zero)) j
  refine ⟨hd.mono fun hh => hh.comp x (contDiffAt_id.add contDiffAt_const), ?_⟩
  simpa only [iteratedFDeriv_comp_add_right] using hm

variable [KGeom] [TransferTheory]

/-- Values on the disc control the jets at its center. -/
theorem rate_at (hf : Snapshot f F) {a} (ha : a ∈ Stamp.band) {p q : ℝ}
    (hp : ∀ b ∈ disc w a, Price p (f b)) {x : Hy (V 4)} (hx : Reads a x)
    (j : ℕ) (hq : q < p - j * w) :
    Ev (jnorm j F x ≤ stepR q) := by
  have hd := disc_band ha
  have hr := (hf.models.mono hd).rate_of_hol (hf.tame.mono hd) (hf.regular.hol a ha) hp
  have hj (n : ℕ) (hn : q < p - n * w) : Ev (‖iteratedFDeriv ℝ n F x‖ ≤ stepR q) :=
    (thin_lt (hr mem_disc_self hx n).2 hn).mono fun h => (le_abs_self _).trans h.le
  induction j with
  | zero => simpa only [jnorm_zero, norm_iteratedFDeriv_zero] using hj _ hq
  | succ j ih =>
    have hq' := hq.trans_le (show _ ≤ p - j * w by gcongr; exact Nat.le_succ _)
    exact ((ih hq').and (hj _ hq)).mono fun h => jnorm_succ.le.trans (max_le h.1 h.2)

theorem active_rate (hf : Snapshot f F) {p : ℝ} (hp : ∀ a ∈ Stamp.band, Price (p - c 157) (f a))
    (j : ℕ) :
    Ev (∀ x, Puffer.active x → jnorm j F x ≤ stepR p * d ^ (-tailCost * (j + 1))) := by
  simp only [d_pow, ← stepR_add]
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨a, ha, hx⟩ := active_reads hx
  exact hf.rate_at ha (fun _ hb => hp _ (disc_band ha hb)) hx j (by price [])

/-- Infinite-order agreement at the spatial center. -/
theorem center_rate (hf : Snapshot f F) (he : ∀ a, High w (ksp a) → f a = 0) (j k : ℕ) :
    Ev (∀ t : ℝ, |t| ≤ 20 / m → jnorm j F (tx t 0) ≤ m ^ k) := by
  have h [UIdx] : m ^ k = stepR ((s 800 : ℝ) * k) := by
    rw [m_eq, ← d_pow, ← d_pow, Real.rpow_mul_natCast d_pos.le]
  simp only [h]
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨τ, ht⟩ := time_reads ht
  obtain ⟨p, hp⟩ := exists_gt ((s 800 : ℝ) * k + j * w)
  refine hf.rate_at (tube_subset_band (near_mem_tube ?_)) ?_ (ht.ktx .zero) j
    (lt_sub_iff_add_lt.mpr hp)
  · rw [ksp_ktx]; exact .zero
  · intro b hb
    have hv := (mem_disc.mp hb).ksp
    rw [ksp_sub, ksp_ktx, sub_zero] at hv
    rw [he _ hv]
    exact .zero

end Snapshot

private theorem sqrt_M [UIdx] : √M = stepR (lamp/2) := by
  rw [M_eq, Real.sqrt_eq_rpow, ← d_pow, ← d_pow, ← Real.rpow_mul d_pos.le, mul_one_div]

/-- Any tame realization with the wall and field equation properties also satisfies
the size and near-periodicity requirements. -/
theorem puffer_ok [KGeom] [KSee] [ArcTheory] [TransferTheory] [Loom] [Puffer]
    {σ g} (h : Run σ g)
    (hd : Reads σ.d0 Puffer.d0) (hv : Reads σ.Ω Puffer.ω)
    (hm : ModelsOn (sample σ g) Puffer.g Stamp.band) (ht : TameZ Puffer.g Stamp.band)
    (hg : Ev (Puffer.Gloss Puffer.d0 Puffer.ω Puffer.g)) (he : Puffer.Euler Puffer.g) :
    PufferOK := by
  have hF : Snapshot (sample σ g) Puffer.g := ⟨h.reg_sample, hm, ht⟩
  refine ⟨hg, he, ?_, fun j => ?_, fun j => ?_, fun j k => ?_⟩
  · simp only [M_eq, d_pow, ← stepR_add]
    obtain ⟨hd', hv', -⟩ := Speed.price_iff.mp h.speed
    exact (thin_lt ((hd.price_iff.mp hd').abs.add (hv.price_norm_iff.mp hv'))
      (show lamp + -tailCost < _ by price [])).mono fun ha => (le_abs_self _).trans ha.le
  · simp only [sqrt_M]
    exact (hF.sub .background).active_rate (fun x hx => (h.price_sample x hx).mono (by price [])) j
  · simp only [sqrt_M]
    simp only [M_eq, ← stepR_add]
    exact (hF.diff_time ((Reads.ofNat 2).mul .pi_const)).active_rate h.period j
  · exact (hF.diff_time .pi_const).center_rate h.center j k

end Pump
end

open scoped DiagGate

open Ultra

/-! ## Carry the pump across the diagonal -/

private theorem transferMany {ι : Type} [Countable ι] {F : ι → Across}
    (h : ∀ j, ∀ [Track], Ev (F j)) :
    DiagGate (∀ j, Ev (takeDiag (F j))) :=
  DiagGate.all fun j => DiagGate.transfer (h j)

variable [Request] [Design] [Blocks]

@[diag_gate] theorem PufferOK.gate [∀ [Track], Puffer] [∀ [Track], PufferOK] :
    DiagGate (fun [Diag] => @PufferOK _ _ _ Puffer.diag) := by
  let r [Track] : Hy Rep := PufferOK.euler.choose
  have gg := DiagGate.transfer PufferOK.gloss
  have ge := DiagGate.transfer (F := Puffer.WithError Puffer.g r)
    PufferOK.euler.choose_spec.1
  have ged := transferMany fun p : ℕ × ℕ => PufferOK.euler.choose_spec.2 p.1 p.2
  have gs := DiagGate.transfer PufferOK.speed
  have gb := transferMany fun j => PufferOK.small j
  have gp := transferMany fun j => PufferOK.periodic j
  have gc := transferMany fun p : ℕ × ℕ => PufferOK.center p.1 p.2
  apply (gg.and ((ge.and ged).and (gs.and (gb.and (gp.and gc))))).mono
  rintro _ ⟨g, ⟨e, ed⟩, s, b, p, c⟩
  let := Puffer.diag
  exact ⟨g, ⟨takeDiag r, e, fun _ _ => ed (_, _)⟩, s, b, p, fun _ _ => c (_, _)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
