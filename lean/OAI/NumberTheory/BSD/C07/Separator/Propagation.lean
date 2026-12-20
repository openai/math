module

public import OAI.NumberTheory.BSD.C07.Separator.Loss
public import OAI.NumberTheory.BSD.C07.Separator.Efficient
public import OAI.NumberTheory.BSD.C07.Separator.Spec
import OAI.NumberTheory.RankCircuits.Cash

public section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR Filter Metric Topology

namespace OAI.NumberTheory.BSD.Masks.Candidate

/-! ### Choosing small bands and phase neighborhoods -/

private theorem tiny_band {G : PhaseGroup} (z : Z G) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (w : ℝ) :
    ∃ I : Band, z ∈ I.zone G ∧ I.ell < r ∧ w * Real.exp I.ell < w + σ := by
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      2*u < 0.54 ∧ 2*u < r ∧ w * Real.exp (2*u) < w + σ := by
    have ht : Tendsto (fun u => 2*u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul 2
    exact (ht.eventually (gt_mem_nhds (by norm_num))).and <|
      (ht.eventually (gt_mem_nhds hr)).and <|
        (ht.rexp.const_mul w).eventually (gt_mem_nhds (by simpa))
  obtain ⟨u, hu, hu', haur, haw⟩ := (Eventually.and (eventually_mem_nhdsWithin) he).exists
  change 0 < u at hu
  let I : Band := ⟨z.t-u, z.t+u, by cash, by cash⟩
  have hI : I.ell = 2*u := by simp only [I, Band.ell]; ring
  refine ⟨I, ⟨sub_lt_self _ hu, lt_add_of_pos_right _ hu⟩, ?_⟩
  rw [hI]
  exact ⟨haur, haw⟩

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr} {V : PlaceEnv A pr}
variable {G : PhaseGroup} {M : Masks x G} {R : Rot V G} (h : M.Candidate R)
variable {P H : Profile G} {w : ℝ} {z : Z G}

private theorem localized
    {I : Band} {B : Box} {t r : ℝ} (hB : B.band = I.shift t) (hr : I.ell < r)
    (hz : z ∈ I.zone G)
    {S : Profile G} (hle : S ≤ (B.profile G).cut (Z.g ⁻¹' ball z.g r))
    (y : Z G) (hy : S y ≠ 0) :
    dist y (Z.e t * z) < r := by
  have hp := (lt_of_le_of_ne (S.nonneg y) (Ne.symm hy)).trans_le (hle y)
  rw [Profile.cut_apply _ _ ((isOpen_ball.preimage Z.continuous_g).measurableSet)] at hp
  have hyg : y ∈ Z.g ⁻¹' ball z.g r := by
    by_contra he
    exact hp.ne' (Set.indicator_of_notMem he _)
  rw [Set.indicator_of_mem hyg] at hp
  have hy' : y ∈ B.band.zone G := by
    by_contra hu
    exact hp.ne' (B.profile_of_notMem hu)
  rw [hB] at hy'
  rw [Z.dist_eq, Z.t_mul, Z.g_mul, Z.g_e, one_mul, Z.t_e, max_lt_iff]
  refine ⟨?_, hyg⟩
  rw [Real.dist_eq]
  change I.lo + t < y.t ∧ y.t < I.hi + t at hy'
  change I.lo < z.t ∧ z.t < I.hi at hz
  cash only [show I.hi - I.lo < r from hr, hy', hz]

private theorem dominates
    {I : Band} {B : Box} {t : ℝ} (hB : B.band = I.shift t)
    {F : Set G} (hF : MeasurableSet F)
    {Q : Profile G}
    (hQ : ∀ y, Q y ≠ 0 → (Z.e t)⁻¹ * y ∈ I.zone G ∩ Z.g ⁻¹' interior F)
    (hb : ∀ y, Q y ≤ B.h) :
    Q ≤ (B.profile G).cut (Z.g ⁻¹' F) := by
  intro y
  by_cases hy : Q y = 0
  · rw [hy]
    exact Profile.nonneg ..
  obtain ⟨hyI, hyF⟩ := hQ y hy
  have hyg : y ∈ Z.g ⁻¹' F := by
    simp only [Set.mem_preimage, Z.g_mul, Z.g_inv, Z.g_e, inv_one, one_mul] at hyF
    change y.g ∈ F
    exact interior_subset hyF
  have hyt : y ∈ B.band.zone G := by
    rw [hB]
    rw [Band.mem_zone, Z.t_mul, Z.t_inv, Z.t_e, neg_add_eq_sub] at hyI
    exact ⟨lt_sub_iff_add_lt.mp hyI.1, sub_lt_iff_lt_add.mp hyI.2⟩
  rw [Profile.cut_apply _ _ (hF.preimage Z.continuous_g.measurable), Set.indicator_of_mem hyg,
    B.profile_of_mem hyt]
  exact hb _

private theorem thin
    (I : Band) {σ ε : ℝ} (hw : 0 < w) (hσ : 0 < σ) (hε : 0 < ε)
    (he : w * Real.exp I.ell < w + σ)
    (ρ C k : ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      a * I.ell ≤ w ∧
      (w - a * I.ell + a * k) * Real.exp I.ell ≤ w + σ ∧
      ρ * C * a ≤ σ * ε := by
  apply eventually_nhdsWithin_of_eventually_nhds
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · exact (tendsto_id.mul_const I.ell).eventually (ge_mem_nhds (by simpa))
  · exact (((tendsto_const_nhds.sub (tendsto_id.mul_const I.ell)).add
      (tendsto_id.mul_const k)).mul_const (Real.exp I.ell)).eventually
        (ge_mem_nhds (by simpa))
  · exact (tendsto_id.const_mul _).eventually (ge_mem_nhds (by simpa using mul_pos hσ hε))

private theorem late (I : Band) {l : Filter ℝ} (hl : l ≤ atTop)
    {σ ε a : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (ha : 0 < a) (price : ℝ) :
    ∀ᶠ t in l, -price ≤ σ * ε * a * (I.shift t).lower :=
  have ht : Tendsto (fun t => (I.shift t).lower) l atTop :=
    Real.tendsto_exp_atTop.comp <| tendsto_atTop_add_const_left _ _ (tendsto_id.mono_left hl)
  (ht.const_mul_atTop (mul_pos (mul_pos hσ hε) ha)).eventually (eventually_ge_atTop _)

private theorem numerics {σ ε ρ C price D cost r : ℝ} (B : Box) (q : Nat.Primes)
    (hσ : 0 < σ)
    (he : (w - B.m + B.h * logp q) * Real.exp B.band.ell ≤ w + σ)
    (hc : ρ * C * B.h ≤ σ * ε)
    (hl : -price ≤ σ * ε * B.h * B.band.lower)
    (hd : w + 3 * σ ≤ D)
    (hu : cost ≤ ρ * (C * B.band.lower * B.h^2))
    (hx : (B.band.lower * D - B.depthHi q (w - B.m)) * r ≤ cost - price)
    (hr : 0 ≤ r) :
    r ≤ ε * B.h := by
  have nl := B.band.lower_pos
  have fee : cost ≤ σ * ε * B.h * B.band.lower := by
    calc
      _ ≤ _ := hu
      _ = (ρ * C * B.h) * B.h * B.band.lower := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc B.pos.le) nl.le
  rw [B.band.exp_ell, ← mul_div_assoc, div_le_iff₀ nl] at he
  change B.depthHi q (w - B.m) ≤ _ at he
  have gap : 2 * σ * B.band.lower ≤ B.band.lower * D - B.depthHi q (w - B.m) := by
    cash only [he, mul_le_mul_of_nonneg_left hd nl.le]
  have bound := (mul_le_mul_of_nonneg_right gap hr).trans hx
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hσ) nl)
  cash only [bound, fee, hl]

/-! ### Propagation -/

variable [A.Ambient] [ActualAPI] [RawCrossing] [SharpAPI] [SlotAPI] [GenericAPI]
variable {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ atTop) (hw : 0 < w)
include h hl hw

private theorem efficient_of_minorant
    (hg : (x.tape w).Good (M.tapeKer w P))
    (hz : z ∈ R.law.excess l w H) {r : ℝ} (hr : 0 < r)
    (hmin : ∀ u v, 0 < H u → dist v u < r → H u + r ≤ P v) :
    M.Efficient l (M.tapeKer w P) z := by
  obtain ⟨d, hd, hd'⟩ := hz
  have hσ : 0 < d/3 := by positivity
  obtain ⟨I,hzI,hell,he⟩ := tiny_band z hr hσ w
  obtain ⟨F,hF,hzi,hFr⟩ := exists_compact_between isCompact_singleton isOpen_ball
    (Set.singleton_subset_iff.mpr <| mem_ball_self (x := z.g) hr)
  obtain ⟨C,hC⟩ := h.sep _ _ hF isOpen_ball hFr I
  refine ⟨I.zone G ∩ Z.g ⁻¹' interior F,
    (I.isOpen_zone G).inter (isOpen_interior.preimage Z.continuous_g),
    Set.singleton_subset_iff.mpr ⟨hzI,hzi rfl⟩, fun ε hε => ?_⟩
  obtain ⟨q⟩ := V.exists_prime
  filter_upwards [thin I hw hσ hε he x.rho C (logp q), Ioc_mem_nhdsGT hr]
    with a ⟨hm,hae,hac⟩ ⟨ha,har⟩
  filter_upwards [hd', late I hl hσ hε ha ((x.tape w).price (M.tapeKer w P))] with t hD hprice
  let B : Box := ⟨I.shift t, a, ha⟩
  have heq : B.band.ell = I.ell := I.shift_ell t
  have hw' : B.m ≤ w := by rw [Box.m, heq]; exact hm
  obtain ⟨S,hlo,hhi,_,hS,hcost⟩ := hC B heq
  intro Q hQ hb
  have hQS : Q ≤ S := (dominates rfl hF.measurableSet hQ hb).trans hlo
  apply (gap_anti_right _ (h.tape.tapeKer_anti w hQS)).trans
  refine numerics B q hσ (w := w) ?_ hac hprice ?_ hcost
    (h.toRaw.excess_bound (H := H) (z := Z.e t * z) q hw' hg hS
      (hhi.trans (Profile.cut_le _ _)) ?_) (gap_nonneg ..)
  · rw [Box.m, heq]; exact hae
  · cash only [hD]
  · intro b hb y hy
    refine (add_le_add le_rfl har).trans (hmin _ _ hb ?_)
    rw [dist_mul_right]
    exact localized rfl hell hzI hhi y hy

variable [RawApprox] [C07.Haar]

private theorem efficient_excess (hc : Continuous P) (hz : z ∈ R.law.excess l w P) :
    M.Efficient l (M.tapeKer w P) z := by
  obtain ⟨H, _, he, δ, hδ, hlo⟩ := C07.Haar.shave R.law l w P hc z hz
  have hd : 0 < δ/3 := by positivity
  obtain ⟨Q,hQP,hPQ,hg⟩ := h.cheap_shave hc hw hd
  obtain ⟨r,hr,hr'⟩ :=
    Metric.uniformContinuous_iff.mp (P.compact.uniformContinuous_of_continuous hc) _ hd
  refine (efficient_of_minorant h hl hw hg he (lt_min hr hd) ?_).mono
    (h.tape.tapeKer_anti w hQP)
  intro u v hu huv
  have ht := hr' (huv.trans_le (min_le_left ..))
  cash only [hlo u hu, hPQ v, ht]

end OAI.NumberTheory.BSD.Masks.Candidate

namespace OAI.NumberTheory.BSD.Masks

theorem propagationAPI
    [SlotAPI] [SharpAPI] [GenericAPI] [ActualAPI] [RawCrossing] [RawApprox] [C07.Haar] :
    PropagationAPI where
  propagation h := {
    zero := fun _ hl _ hw _ hc he => len_eq_zero.mpr <|
      eq_bot_of_efficient h.toBase hl hw fun g => h.efficient_excess hl hw hc (he g)
    loss := fun _ hl _ hw _ hc _ hz =>
      (efficient_tapeKer_iff h.toBase _ _).mp (h.efficient_excess hl hw hc hz)
  }

end OAI.NumberTheory.BSD.Masks
