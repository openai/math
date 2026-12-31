module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Product
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light

/-! Ratio bounds modulo the Kummer product. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open BKF

variable {p : ℕ} [Fact p.Prime]

local notation "t" => Tilt.pFlat p
local notation "T" => WittVector.teichmuller p

lemma pf_ne : t ≠ 0 := by
  intro h
  have he := tv_pFlat (p := p)
  rw [h] at he
  simp [tv] at he

lemma wind_ne (i : ℤ) : wind p i t ≠ 0 :=
  (map_ne_zero_iff _ (wind p i).injective).mpr pf_ne

lemma tv_wind_neg (m : ℕ) :
    tv (wind p (-m) t) = ((p : ℝ)^m)⁻¹ := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  apply mul_left_cancel₀ (show (p:ℝ)^m ≠ 0 by positivity)
  rw [mul_inv_cancel₀ (by positivity), ← Nat.cast_pow, ← tv_pow (wind_ne _), wind_back,tv_pFlat]

lemma teich_denom {a : TiltO p} (ha : a ≠ 0) : ∃ n : ℕ, T a ∣ z p ^ n := by
  obtain ⟨n,hn⟩ := exists_nat_ge (tv a)
  refine ⟨n, ?_⟩
  rw [z, ← map_pow]
  apply map_dvd _ (dvd_of_tv_le ha ?_)
  rw [tv_pow pf_ne, tv_pFlat,mul_one]
  exact hn

variable {A : Type*} [CommRing A] (x y : AinfC p →+* A)

lemma low_z (m k : ℕ) : low x m t ^ (p^m*k) = x (z p)^k := by
  rw [pow_mul,low, ← map_pow, ← map_pow T, wind_back]
  rfl

lemma low_dvd (m N : ℕ) {a : TiltO p} (h : N ≤ tv a * (p:ℝ)^m) :
    low x m t ^ N ∣ x (T a) := by
  rw [low, ← map_pow, ← map_pow]
  refine map_dvd _ (map_dvd _ (dvd_of_tv_le (pow_ne_zero _ (wind_ne _)) ?_))
  have hp : 0 < p := Nat.Prime.pos Fact.out
  rw [tv_pow (wind_ne _),tv_wind_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr h

lemma ratio (m N k : ℕ) {a : TiltO p} (h : N ≤ tv a * (p:ℝ)^m) :
    ∃ u v, x (T a) * y (z p)^k = x (z p)^k * u + mesh x y t t m 0 N * v := by
  rw [← low_z x m, ← low_z y m]
  obtain hN|hN := le_total (p^m*k) N
  · obtain ⟨r,hr⟩ := dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hN).trans (low_dvd x m N h)) (low y m t ^ (p^m*k))
    exact ⟨r,0,by simpa using hr⟩
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨c,hc⟩ := low_dvd x m N h
  obtain ⟨u,v,hv⟩ := vPow (low x m t) (low y m t) (low x m (Tilt.eps p)) 0 l N
  rw [hl,add_comm N,hv,pow_add,hc,mesh]
  exact ⟨c*u,low x m t ^ N * c * v,by ring⟩

lemma ratio_rev (m k d : ℕ) :
    ∃ u v, x (z p)^(k+d) = y (z p)^k * u + mesh x y t t m 0 (p^m*d) * v := by
  rw [← low_z x m, ← low_z y m, mul_add]
  exact uPow _ _ _ (lowUnit x m) ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
