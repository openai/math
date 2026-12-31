module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Schedule

/-!
# Modulus comparison on Gear schedules
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter

def Headroom (m : ℕ → ℕ) : Prop :=
  ∀ d : ℕ → ℕ, Den (uf.cls fun n => (d n : ℤ)) → ∀ᶠ n in uf.f, d n * m n ∣ mg n

lemma Headroom.dvd {m : ℕ → ℕ} (hm : Headroom m) : ∀ᶠ n in uf.f, m n ∣ mg n := by
  have e : uf.cls (fun _ => (↑(1:ℕ) : ℤ)) = 1 := by ultra with n; simp
  simpa using hm (fun _ => 1) (e.symm ▸ Den.one)

lemma roof_mono : Monotone roof := by
  intro i j h
  unfold roof
  have hi : 1 ≤ (i:ℝ)+2 := by growth
  have hij : (i:ℝ)+2 ≤ (j:ℝ)+2 := by exact_mod_cast Nat.add_le_add_right h 2
  exact Nat.add_le_add (Nat.add_le_add_right h _) <| Nat.ceil_mono <|
    Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg hi)
      (Real.log_le_log (by positivity) hij) (by positivity))

lemma dg_dvd {i j : ℕ} (h : i ≤ j) : dg i ∣ dg j :=
  (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (roof_mono h)) _).trans
    (pow_dvd_pow _ (roof_mono h))

lemma mg_dvd {i j : ℕ} (h : i ≤ j) : mg i ∣ mg j :=
  (pow_dvd_pow_of_dvd (dg_dvd h) _).trans (pow_dvd_pow _ (Nat.add_le_add_right h _))

variable {k : ℕ → ℕ}

lemma High.modulus (hk : High k) : ∀ᶠ n in uf.f, mg n ∣ mg (2^(k n)) := by
  filter_upwards [hk] with n hn
  exact mg_dvd (by omega)

lemma Probe.headroom (hk : Probe k) : Headroom (fun n => mg (2^(k n))) := by
  rintro d ⟨_,j,hd⟩
  have e : D^j = uf.cls (fun n => (↑((dg n)^j) : ℤ)) := by
    unfold D; ultra with n
    exact (Nat.cast_pow _ _).symm
  rw [e, cls_dvd] at hd
  filter_upwards [hk, hd, uf_le (eventually_ge_atTop (3*j))] with n hn hd hnj
  have h : mg (2^(k n)) ∣ (dg n)^(2^(k n)+1) :=
    pow_dvd_pow_of_dvd (dg_dvd (by omega)) _
  apply (mul_dvd_mul (Int.ofNat_dvd.mp hd) h).trans
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

lemma pol_roof {e : ℕ → ℕ} (he : POL' (fun n => e n)) :
    ∀ᶠ n in uf.f, e n ≤ roof n := by
  growth unfold [roof] [he, huge_N]

lemma dyadic {e : ℕ → ℕ} (he : POL' (fun n => e n)) :
    Den (uf.cls fun n => (2:ℤ)^(e n)) := by
  apply den_D.of_dvd
  · growth
  · apply (cls_dvd _ _).mpr
    filter_upwards [pol_roof he] with n hn
    simpa using Int.ofNat_dvd.mpr
      (pow_dvd_dg n (by decide : 0 < 2) ((Nat.le_add_left ..).trans (le_roof n)) hn)

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
