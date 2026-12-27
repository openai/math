module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Mike

/-!
# The combined good event
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

variable {I : Type} [Fintype I]

def discord (P : Profile) (J : ℝ) (q : Pitch) (B : ℝ) (X : I → Voice)
    (a : I → ℂ) (y : ℝ) :=
  nuclear (model P J q y (mix X a) - target P J q B y (mix X a))

variable {P : Profile} {J : ℝ} {q : Pitch} {B : ℝ}
variable (X : I → Voice) (a : I → ℂ)

/-- Reduce discarded nuclear norm to sum on a basis. -/
theorem discord_le (H : Range P J q) (hb : 1 ≤ B) (y : ℝ) :
    discord P J q B X a y ≤ h X a * ∑ k, discord P J q B X (pitchKey X k) y := by
  unfold discord
  rw [← mix_patch X a]
  let F := models X y H - targets y X H hb
  change nuclear (F (patch X a)) ≤ _
  rw [patch_eq,map_sum,Finset.mul_sum]
  refine (nuclear_sum ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_smul,nuclear_smul]
  exact mul_le_mul_of_nonneg_right (note_bound ..) (nuclear_nonneg _)

theorem discord_int (H : Range P J q) (hb : 1 ≤ B) (T r : ℝ) :
    Integrable (discord P J q B X a) (ordinates T r) := by
  apply int_ord
  apply continuous_nuclear.comp
  apply Continuous.sub
  · exact continuous_matrix fun i j =>
      continuous_const.mul (Z_continuous P q X a H.valid (H.test_pos i j))
  · exact continuous_matrix fun _ _ =>
      continuous_const.mul (read_continuous P (mix_cloud X a) H.valid
        (taper_tent H.valid hb) tent_continuous _)

def whisper (q : Pitch) (B : ℝ) :=
  Real.exp (-rate*q.D / 2) + Real.exp (-rate*B / 2)


lemma whisper_pos : 0 < whisper q B := by unfold whisper; positivity

lemma whisper_sq : Real.exp (-rate*q.D) + Real.exp (-rate*B) ≤ whisper q B ^ 2 := by
  rw [whisper,add_sq,← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

variable {θ : ℝ} {m : ℕ}

theorem discord_avg (P : Profile) (J : ℝ)
    (ht : θ ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ T in atTop,
      ∀ q : Pitch, q.L = lengthAt θ m T → Range P J q →
      ∀ B, 1 ≤ B →
      (∫ y, discord P J q B X a y ∂ordinates T (T ^ θ)) ≤ C * whisper q B ^ 2 := by
  obtain ⟨c,h⟩ := (localized P X a).estimate
  have := ht.1
  refine ⟨|c| * (20*m / θ) * Real.sqrt (8*J), by positivity, ?_⟩
  filter_upwards [h, span_height ht, eventually_gt_atTop 1] with T g hs hT q e H B hb
  obtain ⟨A, -, i, t, u⟩ := g _ hs q H.valid B hb
  rw [e, length_ratio ht.1 hm hT] at t
  refine (integral_mono_ae (discord_int X a H hb ..) (i.const_mul (scale J q)) ?_).trans ?_

  · filter_upwards [ae_ord] with y hy
    refine tail_nuclear y X a H hb fun S =>
      (u y hy).2 _ (taper_tent H.valid hb) S (fun _ => q.L) ?_
    exact fun _ => ⟨le_rfl, by linarith [H.valid.L]⟩
  · rw [integral_const_mul]
    have : 0 ≤ scale J q := scale_nonneg
    grw [t, le_abs_self c, whisper_sq, ← mul_assoc, mul_left_comm _ (|c| * _), H.scale_le]

def Quiet (P : Profile) (J : ℝ) (q : Pitch) (X : I → Voice) (B y : ℝ) :=
  ∀ a, discord P J q B X a y ≤ h X a * whisper q B

theorem quiet_event (P : Profile) (J : ℝ) (ht : θ ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ T in atTop,
      ∀ q : Pitch, q.L = lengthAt θ m T → Range P J q →
      ∀ B, 1 ≤ B →
      Outside (ordinates T (T ^ θ)) (C * whisper q B) (Quiet P J q X B) := by
  choose c hc g using fun k => discord_avg X (pitchKey X k) P J ht hm
  refine ⟨∑ k, c k, Finset.sum_nonneg fun k _ => hc k, ?_⟩
  filter_upwards [eventually_all.mpr g] with T t q e H B hb
  have i := fun k => discord_int X (pitchKey X k) H hb T (T ^ θ)
  refine (outside_markov ?_ (integrable_finsetSum Finset.univ fun k _ => i k)
    (whisper_pos (q := q) (B := B)) ?_).weaken le_rfl ?_
  · exact fun _ => Finset.sum_nonneg fun _ _ => nuclear_nonneg _
  · rw [integral_finsetSum _ (fun k _ => i k), mul_left_comm, ← sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => t k q e H B hb
  · intro y hy a
    exact (discord_le X a H hb y).trans (mul_le_mul_of_nonneg_left hy.le (h_nonneg X a))

-- Final exponential rate after decoding.
def speed := rate / 6

lemma speed_pos : 0 < speed := by norm_num [speed,rate]

lemma curve_late (m : ℕ) : ∀ᶠ d : ℝ in atTop,
    Real.exp (-rate*d/2) ≤ (d ^ (-1/4 : ℝ)) ^ m := by
  have g := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-(-1/4*(m:ℝ))) (rate/2)
    (by norm_num [rate])
  filter_upwards [g.eventually (ge_mem_nhds zero_lt_one), eventually_gt_atTop 0] with d hd hp
  rwa [Real.rpow_neg hp.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hp _), mul_one,
    Real.rpow_mul_natCast hp.le, show -(rate/2) * d = -rate*d/2 by ring] at hd

private lemma small_cut (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Pitch, q.Valid →
    1 ≤ C * loss q ^ m ∨ Real.exp (-rate*q.D/2) ≤ loss q ^ m := by
  obtain ⟨d,h⟩ := eventually_atTop.mp (curve_late m)
  have hp : 0 < max d 1 := by positivity
  refine ⟨(((max d 1) ^ (-1/4 : ℝ)) ^ m)⁻¹, by positivity, fun q hv => ?_⟩
  rcases le_total d q.D with hd|hd
  · exact .inr (h _ hd)
  · left
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_nonpos hv.D_pos (hd.trans (le_max_left ..)) (by norm_num)) m

structure Tuned (P : Profile) (J : ℝ) (q : Pitch) (X : I → Voice) (B y : ℝ) : Prop where
  range : Regime P J q
  taper : 1 ≤ B
  quiet : Quiet P J q X B y
  locks : Locks P J q X y

theorem tuned_event (hs : Spacing P J)
    (ht : θ ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (he : Even m) :
    ∃ C, ∀ᶠ T in atTop,
      ∀ q : Pitch, q.L = lengthAt θ m T → Regime P J q →
      ∀ B, 1 ≤ B →
      Outside (ordinates T (T ^ θ))
        (C * (loss q ^ m + Real.exp (-speed*B))) (Tuned P J q X B) := by
  obtain ⟨a,ha,s⟩ := quiet_event X P J ht hm
  obtain ⟨b,hb,t⟩ := locks_event hs X ht.1 hm he
  obtain ⟨c,hc,u⟩ := small_cut m
  refine ⟨max c (a+b), ?_⟩
  filter_upwards [s,t,eventually_gt_atTop 0] with T g h hT q e H B hl
  have := loss_pos H.valid
  rcases u q H.valid with k|k
  · let := prob_ord T (Real.rpow_pos_of_pos hT θ)
    refine ⟨univ, .univ, ?_, fun _ hn => (hn trivial).elim⟩
    rw [probReal_univ]
    exact k.trans (mul_le_mul (le_max_left ..) (le_add_of_nonneg_right (by positivity))
      (by positivity) (by positivity))
  · refine ((g q e H.toRange B hl).and (h q e H)).weaken ?_ fun y hy =>
      ⟨H,hl,hy.1,hy.2⟩
    grw [← le_max_right, add_mul]
    apply add_le_add _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hb)
    unfold whisper
    refine mul_le_mul_of_nonneg_left (add_le_add k (Real.exp_le_exp.mpr ?_)) ha
    unfold speed rate
    linarith

private lemma hs_norm {s H t : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ H)
    (hp : |s^2 - H^2| ≤ 2*H*H*t) : |s-H| ≤ 2*H*t := by
  rcases hh.eq_or_lt with e|p
  · subst H
    simp at hp
    simp [hp]
  rw [sq_sub_sq,abs_mul,abs_of_pos (by positivity : 0 < s+H)] at hp
  refine le_of_mul_le_mul_left ?_ p
  rw [show H * (2*H*t) = 2*H*H*t by ring]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs) (abs_nonneg _)).trans hp

lemma loss_small (hv : q.Valid) : loss q ≤ 1/8 := by
  refine le_of_not_gt fun h => ?_
  have t := pow_lt_pow_left₀ h (by norm_num) (by decide : (4:ℕ) ≠ 0)
  rw [loss_four hv,lt_inv_comm₀ (by positivity) hv.D_pos] at t
  linarith [hv.large]

variable {X} {y : ℝ}

lemma Tuned.high (g : Tuned P J q X B y) :
    let M := model P J q y (mix X a)
    |hs M - h X a| ≤ 2 * h X a * loss q ∧
      hs M ≤ 2 * h X a ∧ fourth M ≤ 10 * hs M := by
  intro M
  have bh := g.locks.high g.range.toRange fourth continuous_fourth fourth_smul
    fourth_add fourth_pow a
  have p := h_nonneg X a
  have d : |hs M - h X a| ≤ _ := hs_norm (hs_nonneg _) p (t := loss q) (by
    have h := g.locks.reference g.range.toRange a a
    rw [corr_self, pairing_self, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_real] at h
    rw [hs_sq]
    exact h)
  refine ⟨d, ?_⟩
  grw [loss_small g.range.valid] at d
  change fourth M ≤ _ at bh
  rw [abs_le] at d
  constructor <;> linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
