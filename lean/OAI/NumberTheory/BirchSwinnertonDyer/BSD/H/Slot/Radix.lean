module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth

/-!
# Width maps: identity and radix
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open _root_.CategoryTheory CategoryTheory Filter Real NumberField
open scoped Classical

variable {σ : Scale} (F : Level) (c : Coords σ) (p : Nat.Primes)
  {u v w : ℝ}

lemma allowed_one (h : u ≤ v) : Allowed σ F (v-u) (1 : Mat c c) :=
  Allowed.one (sub_nonneg.mpr h)

lemma widen_id : widen F c u u = 𝟙 _ := feed_one

lemma widen_mono (h : u ≤ v) : Mono (widen F c u v) :=
  mono_feed (allowed_one F c h) Inj.one

variable {F c} in
lemma widen_feed {d : Coords σ} (h : u ≤ v) {M : Mat c d} (hM : Allowed σ F (w-v) M) :
    widen F c u v ≫ feed F v w M = feed F u w M := by
  simp [widen, feed_comp (allowed_one F c h) hM]

variable {F c} in
lemma feed_widen {d : Coords σ} {M : Mat c d} (hM : Allowed σ F (v-u) M) (h : v ≤ w) :
    feed F u v M ≫ widen F d v w = feed F u w M := by
  simp [widen, feed_comp hM (allowed_one F d h)]

lemma widen_comp (h : u ≤ v) (h' : v ≤ w) :
    widen F c u v ≫ widen F c v w = widen F c u w :=
  widen_feed h (allowed_one F c h')

variable (σ) in
lemma eventually_rounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∀ᶠ n in σ.f, t ≤ σ.k n * ε := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp σ.k_top).eventually
    (eventually_ge_atTop (t/ε))] with n hn
  exact (div_le_iff₀ hε).mp hn

section
variable (σ) (n : ℕ)

lemma expo_lower (u : ℝ) : σ.k n * u ≤ expo σ p u n * logPeriod p := by
  rw [← div_le_iff₀ (logPeriod_pos p), mul_div_assoc]
  exact Nat.le_ceil _

lemma expo_upper (hu : 0 ≤ u) {ε : ℝ} (h : logPeriod p ≤ σ.k n * ε) :
    (expo σ p u n:ℝ) * logPeriod p ≤ σ.k n * (u + ε) := by
  have hp := logPeriod_pos p
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hp.le).trans ?_
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne',one_mul,mul_add]
  exact add_le_add le_rfl h

lemma inv_pow_exp (m : ℕ) : (p:ℝ)⁻¹ ^ m = exp (-(m * logPeriod p)) := by
  rw [logPeriod,exp_neg,exp_nat_mul,exp_log (by exact_mod_cast p.2.pos),inv_pow]

lemma inv_pow_bound (hu : 0 ≤ u) {ε : ℝ} (h : logPeriod p ≤ σ.k n * ε) :
    exp (-(σ.k n : ℝ) * (u + ε)) ≤ (p:ℝ)⁻¹ ^ expo σ p u n := by
  rw [inv_pow_exp,neg_mul,exp_le_exp,neg_le_neg_iff]
  exact expo_upper σ p n hu h

end

@[expose] def radInt (u : ℝ) : Mat c c (𝓞 F) :=
  fun n => ((p:𝓞 F) ^ expo σ p u n) • (1 : Matrix (c n) (c n) (𝓞 F))

lemma radMap_entry (n i j) : radMap c p u n i j =
    if i = j then (p:Qbar) ^ expo σ p u n else 0 := by
  simp [radMap,Matrix.smul_apply,Matrix.one_apply]

lemma radInt_spec (n i j) :
    (radInt F c p u n i j : Qbar) = radMap c p u n i j := by
  let f := (algebraMap F Qbar).comp (algebraMap (𝓞 F) F)
  change f ((p:𝓞 F)^expo σ p u n • (1 : Matrix (c n) (c n) (𝓞 F)) i j) = _
  rw [radMap_entry]
  simp [Matrix.one_apply, apply_ite f]

lemma radInt_vec {R : Type*} [CommRing R] (f : 𝓞 F →+* R) (n) (x : c n → R) (i) :
    ((radInt F c p u n).map f).mulVec x i = p ^ expo σ p u n * x i := by
  have e : ((radInt F c p u n).map f) = ((p:R) ^ expo σ p u n) •
      (1 : Matrix (c n) (c n) R) := by
    ext k j
    simp [radInt, Matrix.one_apply, apply_ite f]
  rw [e, Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

private lemma av (z : AbsPlace) (m : ℕ) : z.abs m ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,Nat.cast_succ]
    exact (z.abs.add_le ..).trans (add_le_add ih (map_one z.abs).le)

lemma allowed_radMap (hu : 0 ≤ u) : Allowed σ F u (radMap c p u) := by
  have hi (n i j) : IsIntegral ℤ (radMap c p u n i j) := by
    rw [radMap_entry]
    split
    · exact (isIntegral_natCast (R := ℤ) _).pow _
    · exact isIntegral_zero
  refine ⟨⟨Eventually.of_forall ?_, ?_, ?_⟩, Eventually.of_forall hi⟩
  · rintro n ⟨i,j⟩
    beta_reduce
    rw [← radInt_spec F]
    exact Subtype.property _
  · intro z ε he
    filter_upwards [eventually_rounds σ he (logPeriod p)] with n hn
    rintro ⟨i,j⟩
    rw [Scale.rad,Pole.smul_apply,Pole.H_inl]
    split
    · rw [mul_one,radMap_entry]
      split
      · rw [map_pow]
        refine (pow_le_pow_left₀ (z.abs.nonneg _) (av z p.val) _).trans ?_
        rw [← exp_log (by exact_mod_cast p.2.pos : (0:ℝ) < p), ← exp_nat_mul,exp_le_exp]
        exact expo_upper σ p n hu hn
      · rw [map_zero]
        positivity
    · refine (AbsPlace.abs_le_one ‹_› (hi ..)).trans ?_
      rw [one_le_exp_iff,mul_zero,zero_add]
      positivity
  · exact ⟨{.infinite ratInf}, Eventually.of_forall fun _ _ z h =>
      AbsPlace.abs_le_one (fun hz : z.IsArch => h (Finset.mem_singleton.mpr
        (show z.base = .infinite ratInf from hz))) (hi ..)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
