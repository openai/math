module

public import OAI.NumberTheory.Beal.Calibration.Move

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

/-- The last two rows transmit a multiple of y plus a linear combination of the ciphers.
The other rows allow completion to a unimodular matrix. -/
structure Trans (s : Input K) where
  N : ℕ
  pos : 0 < N
  A : Matrix (Fin 2) (XCoord s.m) (𝓞 K)
  mat : Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  unit : IsUnit mat
  row : ∀ (i : Fin 2),
    mat (.inr i) = (N : 𝓞 K) • (cipher s) (.inr i)
      + ∑ j : XCoord s.m, A i j • (cipher s) (.inl j)

def Act.neg (s : Input K) (U t : ℝ) (T : Trans s) : Act K s.m :=
  .xOnly T.mat (pureH s (-U) (-t))

open Filter Module

/-- Archimedean costs of the non-idle moves. -/
structure MovesAPI (s : Input K) : Prop where
  pure : ∀ U t, 0 ≤ t → t ≤ U →
    ∀ w, ∃ V : (Act.pure s U t).Vol w, V.pred = (U-t) * finrank ℚ K * s.j
  mix : ∀ U t v ε,
    0 ≤ t - (s.flag v).w/2 → t + (s.flag v).w/2 ≤ U → 0 < ε →
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U-t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε
  neg : ∀ U t ε,
    0 ≤ t → t ≤ U → 0 < ε →
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε

variable (s : Input K) (U t : ℝ) (v : FinPlace K) (T : Trans s)

lemma cipher_det : (cipher s).det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

lemma cipherFlag_det : (cipherFlag s v).det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  change ((Int.castRingHom (𝓞 K)).mapMatrix (s.flag v).mat).det = 1
  rw [← RingHom.map_det, (s.flag v).det, _root_.map_one]

lemma cipher_unit : IsUnit (cipher s) := by rw [isUnit_iff_isUnit_det, cipher_det]; exact isUnit_one

lemma cipherFlag_unit : IsUnit (cipherFlag s v) := by
  rw [isUnit_iff_isUnit_det, cipherFlag_det]
  exact isUnit_one

namespace Act

omit [NumberField K] in
lemma idle_unit : IsUnit (idle : Act K m).mat := isUnit_one

omit [NumberField K] in
lemma xOnly_unit {M : Matrix (Coord m) (Coord m) (𝓞 K)} (hM : IsUnit M) (h : Coord m → ℝ) :
    IsUnit (xOnly M h).mat := by
  rw [isUnit_iff_isUnit_det]
  rw [xOnly]
  dsimp
  rw [det_fromBlocks_zero₂₁,det_one,mul_one,← isUnit_iff_isUnit_det]
  exact hM

lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit (cipher_unit s) _

lemma neg_unit : IsUnit (Act.neg s U t T).mat := xOnly_unit T.unit _

lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  rw [isUnit_iff_isUnit_det, mix]
  dsimp
  rw [det_fromBlocks_zero₂₁, det_one, cipherFlag_det,mul_one]
  exact isUnit_one

lemma pure_h_sum :
    ∑ i, (Act.pure s U t).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Act.pure, xOnly, pureH]

lemma mix_h_sum :
    ∑ i, (Act.mix s U t v).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [Act.mix, flagH]
  ring

lemma neg_h (i : Letter s.m) :
    (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i)
  · rfl
  · rfl
  · exact (neg_zero).symm

lemma pure_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  rcases i with ((i|i)|i)
  · exact ⟨ht.trans htu, le_rfl⟩
  · exact ⟨ht, htu⟩
  · exact ⟨le_rfl, ht.trans htu⟩

lemma mix_h_mem {t U : ℝ} (ht : 0 ≤ t - (s.flag v).w/2) (htu : t + (s.flag v).w/2 ≤ U)
    (i : Letter s.m) :
    (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have hh : t - (s.flag v).w/2 ≤ t + (s.flag v).w/2 := by
    linarith only [(s.flag v).w_nonneg]
  have hu := ht.trans (hh.trans htu)
  rcases i with ((i|i)|i)
  · exact ⟨hu, le_rfl⟩
  · fin_cases i
    · exact ⟨ht.trans hh, htu⟩
    · exact ⟨ht, hh.trans htu⟩
  · exact ⟨le_rfl, hu⟩

lemma neg_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.neg s U t T).h i ∈ Set.Icc (-U) 0 := by
  rw [neg_h]
  have ⟨h,h'⟩ := pure_h_mem s ht htu i
  exact ⟨neg_le_neg h', neg_nonpos.mpr h⟩

def idleVol (w : ℝ) : (idle : Act K m).Vol w where
  len _ := logScale w
  rank _ := 0
  lo _ := 1
  diag _ _ := Matrix.one_apply_eq _
  tri _ i j h := Or.inl (by simpa [Matrix.one_apply] using h)
  norm_sq σ i := by
    rw [idle]
    dsimp
    rw [one_mul, Matrix.map_one _ (by simp) (by simp)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
  total _ := rfl

lemma idle_pred (w : ℝ) : (idleVol (K := K) (m := m) w).pred = 0 := by
  unfold Vol.pred
  change ∑ i : Letter m, 0 * _ = _
  simp

end Act

end OAI.NumberTheory.Beal.Calibration
