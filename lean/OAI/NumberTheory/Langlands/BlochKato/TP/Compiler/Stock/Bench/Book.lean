module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Harvest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Rush

/-!
# Selecting a table denominator for fixed requests

We may use a different denominator for every letter (or split tuple).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
open Filter

public theorem room {a : ℚ} (ha : 0 < a) (d : ℕ) :
    ∀ᶠ g in rush, g.Room a d := by
  have ha' : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have hd : 0 < (d:ℝ)+2 := by positivity
  let δ := (a:ℝ)/(d+2)
  have hδ : 0 < δ := div_pos ha' hd
  let c := 2*((a:ℝ)/(δ/2))
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [((Cheap.const hc).mul Cheap.H).N,large (1/δ)] with g h h'
  have he : (d+1)*δ = (a:ℝ)-δ := by
    rw [eq_sub_iff_add_eq,← add_one_mul,show (d:ℝ)+1+1=d+2 by ring]
    exact mul_div_cancel₀ _ hd.ne'
  have h₁ : (a:ℝ) - δ/2 ≤ a*g.gain := by
    rw [Speed.gain, ← mul_div_assoc,le_div_iff₀ g.n_pos',sub_mul,mul_sub]
    have hs : (g.s:ℝ) ≤ g.H := le_add_of_nonneg_right zero_le_one
    have hh := (mul_le_mul_of_nonneg_left hs hc).trans (h.trans g.N_le)
    have hh' : (a:ℝ) * g.s ≤ δ/2 * g.n := by
      unfold c at hh
      rw [mul_assoc,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),
        div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
      rwa [mul_comm (δ/2)]
    exact sub_le_sub le_rfl hh'
  have h₂ : g.spend/2*g.pulse ≤ δ/2 := by
    have eq : g.spend * g.pulse = 1 / g.H^2 := by
      rw [Speed.spend,g.pulse_eq,g.P_eq]
      field_simp [g.N_pos'.ne',g.H_pos.ne']
    rw [div_mul_eq_mul_div,eq]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos g.H_pos 2)).mpr
      ((div_le_iff₀' hδ).mp (h'.trans g.H_sq))) (by norm_num)
  change (d+1)*δ ≤ _
  rw [he]
  linarith only [h₁,h₂]

variable {ι R : Type} [CommRing R] {D : ℝ} {a : ℚ}

lemma match_ratio {g : Speed} (B : Bench g ι R)
    (ha : 0 ≤ a) {m : ℕ} (h : a.den * m ∣ B.M) :
    ∃ j, B.Match (a/m) j := by
  obtain ⟨k,hk⟩ := B.match_div h
  have he : (a.num.toNat:ℚ) = a.num := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)]
  have e : (a.num.toNat:ℚ) * (1/((a.den*m:ℕ):ℚ)) = a/m := by
    rw [he,mul_one_div, Nat.cast_mul, div_mul_eq_div_div, Rat.num_div_den]
  rw [← e]
  exact ⟨_,hk.mul _⟩

lemma reserve_M (hD : 0 ≤ D) {z : ℕ} (hz : 0 < z) :
    ∀ᶠ g in rush, ∃ M : ℕ, g.Frame D M ∧ (M:ℝ) ≤ (g.N:ℝ)^10 ∧ z*g.n ∣ M := by
  have hc := (Cheap.H.pow 5).mul (Cheap.const (c := (2:ℝ)*z) (by positivity))
  filter_upwards [hc.N,large D] with g h h'
  refine ⟨g.P*(2*g.N)*(z*g.n), ⟨hD,h',?_,dvd_mul_right _ _,
    (dvd_mul_left _ _).trans (dvd_mul_left _ _)⟩, ?_, dvd_mul_left _ _⟩
  · have pn : g.N ≤ g.P := Nat.le_mul_of_pos_right _ (by positivity)
    rw [sq]
    exact (Nat.mul_le_mul pn (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos hz g.n_pos))
  · push_cast
    rw [g.P_eq]
    calc
      _ = (g.N:ℝ)^2 * (g.H^5*(2*z)) * g.n := by ring
      _ ≤ (g.N:ℝ)^2 * g.N * g.N :=
        mul_le_mul (mul_le_mul_of_nonneg_left h (sq_nonneg _)) g.n_le'
          (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← pow_succ,← pow_succ]
        exact pow_le_pow_right₀ g.N_one (by decide)

public theorem reserve (hD : 0 ≤ D) (ha : 0 ≤ a) (d : ℕ) :
    ∀ᶠ g in rush, ∃ M : ℕ, g.Frame D M ∧ (M:ℝ) ≤ (g.N:ℝ)^10 ∧
      ∀ {ι R : Type} [CommRing R] (B : Bench g ι R), B.M = M →
        (∃ k, B.Match a k) ∧
        (∃ k, B.Match (a/g.n) k) ∧
        (∃ k, B.Match (a/(d+2)) k) := by
  filter_upwards [reserve_M hD (Nat.mul_pos a.den_pos (by omega : 0 < d+2))]
  rintro g ⟨M,h,hM,hz⟩
  refine ⟨M,h,hM,?_⟩
  rintro ι R _ B rfl
  have hd : a.den * (d+2) ∣ B.M := (dvd_mul_right _ _).trans hz
  have hn : a.den * g.n ∣ B.M := (mul_dvd_mul_right (dvd_mul_right _ _) _).trans hz
  have ho : a.den * 1 ∣ B.M := by
    rw [mul_one]
    exact (dvd_mul_right _ _).trans hd
  exact ⟨by simpa using B.match_ratio ha ho, B.match_ratio ha hn,
    by simpa using B.match_ratio ha hd⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
