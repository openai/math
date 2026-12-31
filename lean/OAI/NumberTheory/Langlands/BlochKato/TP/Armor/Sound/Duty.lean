module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Sound.Field
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fee

/-!
# Mask-cost bound from field growth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor


variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {ρ : AbsGal ℚ → Matrix I I ℤ_[p]} {S : Finset (Place ℚ)}

namespace Sound
open Studio

variable (hr : Sound ρ S)

/-- Arithmetic certificate that the coefficient masks can be afforded at
the given tariff constant. -/
structure Duty (C : ℝ) : Prop where
  eight : 8 ≤ C
  away (m : ℕ) (v : FinPlace ℚ) : v.p.val ≠ p →
    4 * (logPrime v.p * (hr.banner m).toll v.p) ≤ C
  atP (m : ℕ) (v : FinPlace ℚ) : v.p.val = p →
    4 * (logPrime v.p * (hr.banner m).toll v.p) ≤ C * (m+1)
  off (m : ℕ) (v : FinPlace ℚ) : v.toPlace ∉ S → v.Unram (hr.banner m)


lemma Duty.mask {hr : Sound ρ S}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {m : ℕ}
    {e : Seam K} {C b : ℝ} (h : hr.Duty C) (hb : 0 ≤ b)
    {g : Pin} (hg : Fee p m S C e b g) : MaskCost e (hr.banner m) b g where
  nonneg := hg.nn
  finite {x v} hx := by
    by_cases hp : v.p.val = p
    · calc
        _ = 4 * (logPrime v.p * (hr.banner m).toll v.p) * b := by ring
        _ ≤ C * (m+1) * b := mul_le_mul_of_nonneg_right (h.atP _ _ hp) hb
        _ = C*b*(m+1) := by ring
        _ ≤ _ := hg.prime hx hp
    by_cases hv : v.toPlace ∈ S
    · calc
        _ = 4 * (logPrime v.p * (hr.banner m).toll v.p) * b := by ring
        _ ≤ C * b := mul_le_mul_of_nonneg_right (h.away _ _ hp) hb
        _ ≤ _ := hg.fin hx (hx ▸ hv)
    rw [GField.toll_unram _ _ (h.off _ _ hv), mul_zero, mul_zero]
    exact hg.nn x
  infinite := by
    by_cases hq : e.QiColor
    · exact Or.inr ⟨hr.qi_banner _, hq⟩
    exact Or.inl fun hx => (mul_le_mul_of_nonneg_right h.eight hb).trans (hg.arch hx hq)


lemma factor_bound (m : ℕ) (q : ℕ) :
    (hr.banner m).d.factorization q + 1 ≤
      ((hr.banner 0).d.factorization q + 1 + Fintype.card I ^ 2) *
      ((if p = q then m else 0) + 1) := by
  have hu := (hr.banner 0).d_pos.ne'
  have ha := (Nat.factorization_le_iff_dvd (hr.banner m).d_pos.ne'
    (mul_ne_zero hu (pow_ne_zero _ (NeZero.ne p)))).mpr (hr.banner_dvd m) q
  rw [Nat.factorization_mul hu (pow_ne_zero _ (NeZero.ne _)),
    (Fact.out : p.Prime).factorization_pow, Finsupp.add_apply,
    Finsupp.single_apply] at ha
  split_ifs at * <;> nlinarith

lemma exists_duty_of
    (hoff : ∀ m (v : FinPlace ℚ), v.toPlace ∉ S → v.Unram (hr.banner m))
    (ht : ∀ (L : GField) (q : Nat.Primes), L.toll q ≤ L.d.factorization q.val + (1:ℝ)) :
    ∃ C, hr.Duty C := by
  let a (v : FinPlace ℚ) := (hr.banner 0).d.factorization v.p.val + 1 + Fintype.card I ^ 2
  have hf := S.finite_toSet.preimage (f := FinPlace.toPlace)
    (fun _ _ _ _ e => Place.finite.inj e)
  obtain ⟨B, hB⟩ := (hf.image (fun v => 4 * logPrime v.p * a v)).bddAbove
  let C := max 8 B
  have hC : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 8).trans (le_max_left ..)

  have hb (m : ℕ) (v : FinPlace ℚ) :
      4 * (logPrime v.p * (hr.banner m).toll v.p) ≤
        C * (↑(if p = v.p.val then m else 0) + 1) := by
    by_cases hv : v.toPlace ∈ S
    · have hp : 0 < logPrime v.p := Real.log_pos (by exact_mod_cast v.p.prop.one_lt)
      let t : ℝ := ↑(if p = v.p.val then m else 0) + 1
      rw [← mul_assoc]
      calc
        _ ≤ 4 * logPrime v.p * (a v * t) := by
          refine mul_le_mul_of_nonneg_left ((ht _ _).trans ?_) (by positivity)
          dsimp [t]
          exact_mod_cast hr.factor_bound m v.p.val
        _ = (4 * logPrime v.p * a v) * t := by ring
        _ ≤ C * t := mul_le_mul_of_nonneg_right
          ((hB ⟨v,hv,rfl⟩).trans (le_max_right ..)) (by unfold t; positivity)
    rw [GField.toll_unram _ _ (hoff m v hv), mul_zero, mul_zero]
    positivity
  refine ⟨C, le_max_left .., fun m v h => ?_, fun m v h => ?_, hoff⟩
  · simpa only [ite_eq_right (Ne.symm h), Nat.cast_zero, zero_add, mul_one] using hb m v
  · simpa only [ite_eq_left h.symm] using hb m v


lemma Duty.mono {hr : Sound ρ S} {C D} (h : hr.Duty C) (hle : C ≤ D) : hr.Duty D where
  eight := h.eight.trans hle
  away m v hq := (h.away m v hq).trans hle
  atP m v hp := (h.atP m v hp).trans (mul_le_mul_of_nonneg_right hle (by positivity))
  off := h.off

