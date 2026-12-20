module

public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Core.GermAPI
import OAI.NumberTheory.BSD.C08.Crossing
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.HeckeWeil.AR.Rank

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {G : PhaseGroup} {T : Kernel A G} {R : Rot V G}

/-- Trim the output profile for positive slack. -/
private theorem trim (P : Profile G) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∃ S : Profile G, r * dist S P ≤ ε ∧
      ∀ y, 0 < S y → d ≤ y.freq * (P y - S y) := by
  let box := Profile.box (tsupport P) 1
  let F := box.mulCont (fun y => y⁻¹.freq)
    (Z.continuous_freq.comp continuous_inv) (fun _ => Z.freq_nonneg _)
  have hc : Continuous (fun d : ℝ => r * dist (P - d • F) P) := by fun_prop
  have h0 : P - (0:ℝ) • F = P := by
    ext z; simp
  have hc' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0, dist_self, mul_zero] at hc'
  obtain ⟨d, hd, hd'⟩ := (eventually_mem_nhdsWithin.and (hc'.eventually (gt_mem_nhds hε))).exists
  change 0 < d at hd
  refine ⟨d, hd, P - d • F, le_of_lt hd', ?_⟩
  intro y hy
  rw [Profile.sub_apply] at hy ⊢
  have hy' : 0 < P y := by cash only [hy, (d • F).nonneg y]
  have hb : box y = 1 := by
    dsimp only [box]
    rw [Profile.box_apply _ _ P.compact.measurableSet P.compact.isBounded,
        Set.indicator_of_mem (subset_tsupport P hy'.ne'), max_eq_left zero_le_one]
  have hf : F y = y.freq⁻¹ := by
    change y⁻¹.freq * box y = _
    rw [hb, mul_one, Z.freq_inv]
  rw [max_eq_left (show (0:ℝ) ≤ _ by cash only [hy]), sub_sub_cancel,
      Profile.smul_apply_of_nonneg _ _ hd.le, hf]
  cash only [y.freq_pos]

private theorem dist_le_twice {L : Type*} [RankLat L] (X Y S : L)
    (he : len X = len Y) (h : X ≤ S) : dist X Y ≤ 2 * dist S Y := by
  rw [dist_eq_d1, d1_eq, dist_eq_d1]
  cash only [he, gap_sub_rev X Y, gap_mono_left h Y, gap_le_d1 S Y]

namespace Kernel.Good

variable [GermAPI] [UPRelax] (h : T.Good R)
include h

private theorem both (g : R.Germ) (w : ℝ) {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b)
    (P Q S : Profile G)
    (hcros : ∀ z, 0 < S z →
      z.freq * (P z + Q z) ≤ b ∧
      c ≤ z.freq * (P z + Q z - S z)) :
    g.proj hcb (g.red b (T.high w P) ⊓ g.red b (T.low w (Q.tr g.θ⁻¹))) ≤
      g.red c (T.high w S) ⊓ g.red c (T.low w (S.tr g.θ⁻¹)) := by
  rcases le_or_gt (min w c) 0 with hz | hz
  · have : (⊤ : g.Red (T.tape w) c) = ⊥ := by
      rw [← len_eq_zero, g.len_top_Red, h.rank]
      rcases min_le_iff.mp hz with hw | hc
      · rw [max_eq_right hw, mul_zero, mul_zero]
      · rw [max_eq_right hc, zero_mul]
    exact le_top.trans (this.trans_le bot_le)
  obtain ⟨hw, hc'⟩ := lt_min_iff.mp hz
  let X := g.proj hcb (g.red b (T.high w P) ⊓ g.red b (T.low w (Q.tr g.θ⁻¹)))
  let H := fun F => X ≤ g.red c (T.high w F) ⊓ g.red c (T.low w (F.tr g.θ⁻¹))
  refine Profile.crossing H ?_ ?_ ?_ P Q S hc (show (0:ℝ) < 0.54 by norm_num) hw hcros ?_
  · simp [H, h.high_zero, h.low_zero]
  · intro F J hF hJ
    have eh : g.Exact c (T.high w F) (T.high w J) :=
      g.exact_visible c (h.visible_K w F) (h.visible_K w J)
    have el : g.Exact c (T.low w (F.tr g.θ⁻¹)) (T.low w (J.tr g.θ⁻¹)) :=
      g.exact_cheap c (h.neutral w) (h.cheap_low ..) (h.cheap_low ..)
    dsimp only [H]
    rw [h.high_sup, Profile.tr_sup, h.low_sup, eh.red_inf, el.red_inf, inf_inf_inf_comm]
    exact le_inf hF hJ
  · exact isClosed_le continuous_const <|
      ((g.continuous_red c).comp (h.continuous_high w)).inf <|
        (g.continuous_red c).comp ((h.continuous_low w).comp
          (Profile.continuous_tr continuous_id' continuous_const))
  · intro x y a t u ha ht hu hxy hl hfit hb hshort U hm hbd hband hP hQ _
    dsimp only [H, X]
    -- Weaken inputs to just the box profiles.
    refine le_trans (g.proj_mono hcb (inf_le_inf
      (g.red_mono b (h.high_anti w hP))
      (g.red_mono b (h.low_anti w (Profile.tr_mono _ hQ))))) ?_
    simp only [high, low, g.red_fix, g.red_up, Profile.tr_tr,
               ← g.pack_inf, g.proj_pack, g.pack_le_iff]
    exact h.seed g w hw b c hc' hcb x y a t u ha ht hu hxy hl hfit hb hshort U hm hbd hband

/-- Now intersect *before* reduction. Projecting is then just reducing,
so we can take the long duration as large as needed. -/
private theorem both_inf (g : R.Germ) (w : ℝ) {c : ℝ} (hc : 0 ≤ c) (P Q S : Profile G)
    (hcros : ∀ z, 0 < S z → c ≤ z.freq * (P z + Q z - S z)) :
    g.red c (T.high w P ⊓ T.low w (Q.tr g.θ⁻¹)) ≤
      g.red c (T.high w S) ⊓ g.red c (T.low w (S.tr g.θ⁻¹)) := by
  let b := max c (star (P + Q)).height
  have hcb : c ≤ b := le_max_left ..
  rw [← g.proj_red hcb]
  refine le_trans (g.proj_mono hcb (g.red_inf_le ..))
    (h.both g w hc hcb P Q S fun z hz => ⟨?_, hcros z hz⟩)
  have h' := (star (P + Q)).le_height z⁻¹
  rw [Profile.star_apply_inv, Profile.add_apply] at h'
  exact le_max_of_le_right h'

private theorem dist_small (w : ℝ) (P Q : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ (g : R.Germ) (z : Z G), ∀ c > 0, c ≤ d * z.freq →
      dist (g.red c (T.high w (P.tr z) ⊓ T.low w ((Q.tr z).tr g.θ⁻¹)))
        (g.red c (T.high w ((P + Q).tr z))) ≤ c * ε := by
  obtain ⟨d,hd,S,hS,hcross⟩ := trim (P+Q) T.rho (half_pos hε)
  refine ⟨d, hd, fun g z c hc hcz => ?_⟩
  -- To measure distance, lengths match, so enough to bound one direction of gap.
  refine (dist_le_twice _ _ (g.red c (T.high w (S.tr z))) ?_ ?_).trans ?_
  · simp only [g.len_red, h.len_high_inf_low, h.len_high, Profile.mass_tr, Profile.mass_add]
  · refine (h.both_inf g w hc.le _ _ _ ?_).trans inf_le_left
    intro y hy
    simp only [Profile.tr_apply] at hy ⊢
    have h' := hcross _ hy
    rw [Z.freq_mul, Z.freq_inv, Profile.add_apply] at h'
    cash only [hcz, h', z.freq_pos]
  · have hb := h.dist_high_le w (S.tr z) ((P + Q).tr z)
    rw [Profile.dist_tr] at hb
    have hr := g.dist_red_le c (T.high w (S.tr z)) (T.high w ((P + Q).tr z))
    rw [max_eq_left hc.le] at hr
    cash only [hc, hr, hb.trans hS]

private theorem family (w : ℝ) (P : Profile G) :
    R.CoreFamily (T.tape w) (fun z => T.K w (P.tr z)) where
  neutral := h.neutral w
  visible z := h.visible_K w _
  continuous := (h.continuous_K w).comp (Profile.continuous_tr continuous_const continuous_id')
  cheap u := by simpa only [Profile.tr_tr] using h.cheap w (P.tr u)
  aligns := by
    intro ε hε
    obtain ⟨d,hd,hd'⟩ := h.dist_small w 0 P (half_pos hε)
    refine ⟨d, hd, fun g z c hc hcz => (g.pack_d1 ..).eventually (ge_mem_nhds ?_)⟩
    have hr := hd' g z c hc hcz
    rw [Profile.tr_zero, h.high_zero, top_inf_eq, zero_add, low, high,
        g.red_fix, g.red_up, dist_comm] at hr
    simp only [Profile.tr_tr] at hr
    exact hr.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hε) hc)

end Kernel.Good

public theorem kernelCrossAPI [GermAPI] [UPRelax] [CoreAPI] : KernelCrossAPI where
  cross h g w b c hc hcb P Q S hcros := by
    simpa only [Profile.tr_tr, mul_inv_cancel, Profile.tr_one]
      using h.both g w hc hcb P (Q.tr g.θ) S hcros
  cross_high h g w c hc P S hcros := by
    have hf := h.both_inf g w hc P 0 (S.tr g.θ) (by
      simpa only [Profile.tr_apply, Profile.zero_apply, add_zero] using hcros)
    rw [Profile.tr_zero, h.low_zero, inf_top_eq, Profile.tr_tr, mul_inv_cancel,
        Profile.tr_one] at hf
    exact hf.trans inf_le_right
  cross_low h g w c hc Q S hcros := by
    have hf := h.both_inf g w hc 0 (Q.tr g.θ) S (by
      simpa only [Profile.tr_apply, Profile.zero_apply, zero_add] using hcros)
    rw [h.high_zero, top_inf_eq, Profile.tr_tr, mul_inv_cancel, Profile.tr_one] at hf
    exact hf.trans inf_le_left
  red_gap_small h g hg w P Q ε hε := by
    obtain ⟨d, hd, hd'⟩ := h.dist_small w P Q hε
    filter_upwards [Ioc_mem_nhdsGT hd] with b hb
    have hr := hd' g 1 b hb.1 (by simpa using hb.2)
    simp only [hg, inv_one, Profile.tr_one, dist_eq_d1] at hr
    exact (gap_le_d1 ..).trans hr
  core_K h w P := by
    simpa only [Profile.tr_one] using (h.family w P).core 1
  tr_K h w P z := by
    have := h.eqDist
    simpa only [Profile.tr_one] using (h.family w P).tr_eq z

end OAI.NumberTheory.BSD
