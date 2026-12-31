module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.LocalBasic
public import OAI.NumberTheory.Langlands.Xi
public import Mathlib.RingTheory.WittVector.Domain
import OAI.NumberTheory.Langlands.ValuationFraction
import OAI.NumberTheory.Langlands.Witt.Adic

/-!
## Leg divisors in A
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]

lemma phi_zero (x) : phi p 0 x = x := by
  rw [phi, zpow_zero]
  rfl

lemma phi_add (i j : ℤ) (x) : phi p (i + j) x = phi p i (phi p j x) := by
  rw [phi, zpow_add]
  rfl

lemma phi_nat_z (n : ℕ) : phi p n (z p) = z p ^ p ^ n := by
  rw [phi, z, Witt.frob_zpow_teichmuller, zpow_natCast, Witt.pfrobEquiv_pow_apply, map_pow]

lemma ξ_nat (n : ℕ) : ξ p n = z p ^ p ^ n - p := by
  rw [ξ, phi_nat_z]

lemma phi_ξ (f i : ℤ) : phi p i (ξ p f) = ξ p (f + i) := by
  rw [add_comm]
  simp [ξ, phi_add]

lemma phi_δ (j : Cut) (i : ℤ) : phi p i (δ p j) = δ p (j + ↑i) := by
  induction j using WithBot.recBotCoe with
  | bot => simp
  | coe j => rw [← WithBot.coe_add, δ_coe, δ_coe, add_comm, phi_add]

open _root_.WittVector

abbrev residue := constantCoeff (p := p) (R := ↥(unitBall (Tilt p (Cp p))))

lemma depth_phi {x} {d : ℝ} (h : Depth p (residue p x) d) (i : ℤ) :
    Depth p (residue p (phi p i x)) ((p : ℝ) ^ i * d) := by
  let f k := residue p (phi p k x)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have step (k : ℤ) :
      Depth p (f (k + 1)) ((p : ℝ) ^ (k + 1) * d) ↔ Depth p (f k) ((p : ℝ) ^ k * d) := by
    have e : f (k + 1) = f k ^ p := by
      dsimp only [f]; rw [add_comm, phi_add, phi, zpow_one]; rfl
    rw [e, Depth, Depth, norm_pow, pRad, pRad, zpow_add₀ hp.ne', zpow_one,
      show -((p : ℝ) ^ k * p * d) = -(p ^ k * d) * (p : ℝ) by ring, Real.rpow_mul_natCast hp.le]
    exact pow_left_inj₀ (norm_nonneg _) (by positivity) (Fact.out : p.Prime).ne_zero
  induction i using Int.inductionOn' (b := 0) with
  | zero => simpa [phi_zero] using h
  | succ k _ ih => exact (step k).2 ih
  | pred k _ ih =>
    apply (step _).1
    rwa [sub_add_cancel]

lemma depth_z : Depth p (residue p (z p)) 1 := by
  simp [Depth, pRad, z, Real.rpow_neg (Nat.cast_nonneg p)]
  exact Tilt.norm_pFlat p

lemma depth_ξ (i : ℤ) : Depth p (residue p (ξ p i)) (p ^ i : ℝ) := by
  rw [ξ, map_sub, map_natCast, CharP.cast_eq_zero, sub_zero]
  simpa using depth_phi p (depth_z p) i

lemma depth_δ (i : Cut) :
    Depth p (residue p (δ p i)) (hz p i / (p - 1)) := by
  induction i using WithBot.recBotCoe with
  | bot => simp [Depth]
  | coe i =>
    rw [δ_coe, hz_coe, ← mul_one_div (_ ^ i : ℝ)]
    apply depth_phi
    rw [map_sub, map_one]
    exact Tilt.depth_epsRoot_sub_one p

lemma z_ne_zero : z p ≠ 0 := fun h => (depth_z p).ne_zero (by rw [h, map_zero])
lemma ξ_ne_zero (i) : ξ p i ≠ 0 := fun h => (depth_ξ p i).ne_zero (by rw [h, map_zero])
lemma δ_ne_zero (i) : δ p i ≠ 0 := fun h => (depth_δ p i).ne_zero (by rw [h, map_zero])

lemma generator : Ainf.Generator (ξ p 0) := by
  apply Ainf.generator_of_norm
  · ext
    simp [ξ, phi_zero, z]
  · simpa [Depth, pRad, Real.rpow_neg (Nat.cast_nonneg p)] using depth_ξ p 0

lemma ξ_assoc_xi (i : ℤ) : Associated (ξ p i) (phi p i (Ainf.xi p)) := by
  have h : Associated (ξ p 0) (Ainf.xi p) :=
    associated_of_dvd_dvd (((generator p).theta_eq_zero _).1 (Ainf.generator_xi p).1)
      (((Ainf.generator_xi p).theta_eq_zero _).1 (generator p).1)
  simpa only [phi_ξ, zero_add] using h.map (phi p i)

lemma δ_succ (i : ℤ) :
    δ p ↑(i + 1) = δ p i * phi p i (Ainf.xi p) := by
  rw [δ_coe, δ_coe, phi_add, ← map_mul]
  rw [mul_comm _ (Ainf.xi p), Ainf.xi_mul]
  apply congrArg (phi p i)
  rw [map_sub, map_one, phi, zpow_one, Witt.frob_teichmuller, Tilt.epsRoot_pow]

lemma δ_dvd {i j} (h : i ≤ j) : δ p i ∣ δ p j := by
  induction i using WithBot.recBotCoe with
  | bot => simp
  | coe i =>
    induction j using WithBot.recBotCoe with
    | bot => simp at h
    | coe j =>
      have H := WithBot.coe_le_coe.mp h
      clear h
      induction j, H using Int.leInduction with
      | base => exact dvd_rfl
      | succ k _ ih => rw [δ_succ]; exact dvd_mul_of_dvd_left ih _

lemma δ_mul_jump {i j} (h : i ≤ j) :
    δ p i * jump p i j = δ p j := by
  rw [jump, dite_eq_left (δ_dvd p h)]
  exact (δ_dvd p h).choose_spec.symm

lemma jump_mul_jump {i j k} (h : i ≤ j) (h' : j ≤ k) :
    jump p i j * jump p j k = jump p i k :=
  mul_left_cancel₀ (δ_ne_zero p i) (by
    rw [← mul_assoc, δ_mul_jump p h, δ_mul_jump p h', δ_mul_jump p (h.trans h')])

@[simp] lemma jump_self (i) : jump p i i = 1 :=
  mul_left_cancel₀ (δ_ne_zero p i) (by rw [mul_one, δ_mul_jump p le_rfl])

@[simp] lemma jump_bot (j) : jump p ⊥ j = δ p j := by
  simpa using δ_mul_jump p (i := ⊥) (j := j) bot_le

lemma jump_succ (i : ℤ) :
    jump p i ↑(i + 1) = phi p i (Ainf.xi p) :=
  mul_left_cancel₀ (δ_ne_zero p i) (by rw [δ_mul_jump p (by rw [WithBot.coe_le_coe]; omega), δ_succ])

lemma jump_assoc_succ (i : ℤ) :
    Associated (jump p i ↑(i + 1)) (ξ p i) := by
  rw [jump_succ]
  exact (ξ_assoc_xi p _).symm

lemma phi_jump {i j} (h : i ≤ j) (k : ℤ) :
    phi p k (jump p i j) = jump p (i + ↑k) (j + ↑k) :=
  mul_left_cancel₀ (δ_ne_zero p (i + ↑k)) (by
    rw [δ_mul_jump p (by gcongr), ← phi_δ, ← map_mul, δ_mul_jump p h, phi_δ])

lemma jump_assoc {i j : ℤ} (h : i ≤ j) :
    Associated (jump p i j) (∏ k ∈ Finset.Ico i j, ξ p k) := by
  induction j, h using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    rw [← jump_mul_jump p (WithBot.coe_le_coe.mpr hk) (by rw [WithBot.coe_le_coe]; omega), jump_succ,
      ← Finset.prod_Ico_mul_eq_prod_Ico_add_one hk]
    exact ih.mul_mul (ξ_assoc_xi p k).symm

lemma depth_jump {i j} (h : i ≤ j) :
    Depth p (residue p (jump p i j)) ((hz p j - hz p i) / (p - 1)) := by
  have hj := depth_δ p j
  rw [← δ_mul_jump p h, map_mul, Depth, norm_mul, depth_δ p] at hj
  rw [Depth, sub_div]
  apply mul_left_cancel₀ (pRad_pos p (hz p i / (p - 1))).ne'
  rw [hj, ← pRad_add, add_sub_cancel]

lemma ξ_dvd_δ {f : ℤ} {j : Cut} (h : ↑f < j) : ξ p f ∣ δ p j := by
  have le : (↑(f + 1) : Cut) ≤ j := by
    induction j using WithBot.recBotCoe with
    | bot => simp at h
    | coe j => rw [WithBot.coe_lt_coe] at h; rw [WithBot.coe_le_coe]; omega
  apply dvd_trans _ (δ_dvd p le)
  rw [δ_succ]
  exact dvd_mul_of_dvd_right (ξ_assoc_xi p f).dvd _

section Coprime

variable {p} {R : Type*} [CommRing R] (g : AinfC p →+* R)
  (hp : IsUnit (p : R))

include hp

lemma δ_ξ_coprime {i : Cut} {j : ℤ} (h : i ≤ ↑j) :
    IsCoprime (g (δ p i)) (g (ξ p j)) := by
  refine IsCoprime.of_isCoprime_of_dvd_left ?_ (map_dvd g (δ_dvd p h))
  refine IsCoprime.of_isCoprime_of_dvd_right ?_ (map_dvd g (ξ_assoc_xi p j).dvd)
  have dvd : (teichmuller p (Tilt.epsRoot p) - 1) ∣ Ainf.xi p - p := by
    rw [Ainf.xi, show (p:AinfC p) = ∑ _k ∈ Finset.range p, 1 by simp, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun k _ => sub_one_dvd_pow_sub_one _ k
  obtain ⟨c, hc⟩ := map_dvd g (map_dvd (phi p j) dvd)
  rw [map_sub, map_sub, map_natCast, map_natCast] at hc
  obtain ⟨w, hw⟩ := (show (p : R) ∣ 1 from hp.dvd)
  rw [δ_coe]
  refine ⟨-w * c, w, ?_⟩
  linear_combination w * hc - hw

lemma ξ_ξ_coprime {i j : ℤ} (h : i ≠ j) :
    IsCoprime (g (ξ p i)) (g (ξ p j)) := by
  rcases lt_or_gt_of_ne h with lt | gt
  · exact (δ_ξ_coprime g hp le_rfl).of_isCoprime_of_dvd_left
      (map_dvd _ (ξ_dvd_δ p (WithBot.coe_lt_coe.mpr lt)))
  · exact ((δ_ξ_coprime g hp le_rfl).of_isCoprime_of_dvd_left
      (map_dvd _ (ξ_dvd_δ p (WithBot.coe_lt_coe.mpr gt)))).symm

omit hp in
lemma jump_coprime {i j : Cut} (h : i ≤ j) {f : ℤ} (hf : j ≤ ↑f ∨ ↑f < i)
    {x : R}
    (low : ∀ k ≤ (↑f : Cut), IsCoprime (g (δ p k)) x)
    (high : ∀ k > f, IsCoprime (g (ξ p k)) x) :
    IsCoprime (g (jump p i j)) x := by
  rcases hf with le|lt
  · apply (low _ le).of_isCoprime_of_dvd_left
    rw [← δ_mul_jump p h, map_mul]
    exact dvd_mul_left _ _
  induction j using WithBot.recBotCoe with
  | bot => simp at h; simp [h] at lt
  | coe j =>
    induction i using WithBot.recBotCoe with
    | bot => simp at lt
    | coe i =>
      rw [WithBot.coe_le_coe] at h
      rw [WithBot.coe_lt_coe] at lt
      refine IsCoprime.of_isCoprime_of_dvd_left ?_ (map_dvd g (jump_assoc p h).dvd)
      rw [map_prod]
      exact IsCoprime.prod_left fun k hk =>
        high _ (lt.trans_le (Finset.mem_Ico.mp hk).1)

lemma jump_ξ_coprime {i j : Cut} (h : i ≤ j) {f : ℤ} (hf : j ≤ ↑f ∨ ↑f < i) :
    IsCoprime (g (jump p i j)) (g (ξ p f)) :=
  jump_coprime g h hf (fun _ => δ_ξ_coprime g hp)
    (fun _ lt => ξ_ξ_coprime g hp lt.ne')

lemma z_ξ_coprime (i : ℤ) : IsCoprime (g (z p)) (g (ξ p i)) := by
  have cp : IsCoprime (g (phi p i (z p))) (g (ξ p i)) := by
    rw [ξ, map_sub, map_natCast]
    obtain ⟨w, hw⟩ : (p : R) ∣ 1 := hp.dvd
    exact ⟨w, -w, by linear_combination -hw⟩
  rcases i with n | n
  · apply cp.of_isCoprime_of_dvd_left
    rw [show Int.ofNat n = (n : ℤ) from rfl, phi_nat_z, map_pow]
    exact dvd_pow_self _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  · have e : z p = (phi p (Int.negSucc n) (z p)) ^ p ^ (n + 1) := by
      rw [← map_pow, ← phi_nat_z, ← phi_add]
      rw [show Int.negSucc n + ↑(n + 1 : ℕ)=0 by omega, phi_zero]
    rw [e, map_pow]
    exact cp.pow_left

end Coprime

lemma depth_phi_z (i : ℤ) : Depth p (residue p (phi p i (z p))) ((p : ℝ) ^ i) := by
  simpa using depth_phi p (depth_z p) i

lemma phi_z_pow {i j : ℤ} (h : i ≤ j) :
    (phi p i (z p)) ^ p ^ (j - i).toNat = phi p j (z p) := by
  rw [← map_pow, ← phi_nat_z, ← phi_add, Int.toNat_of_nonneg (by omega), add_sub_cancel]

variable {p}

/-- Divisibility mod p from depth. -/
lemma depth_div {x y : AinfC p} {a b : ℝ} (hx : Depth p (residue p x) a)
    (hy : Depth p (residue p y) b) (h : a ≤ b) :
    ∃ u v, y = x * u + p * v := by
  obtain ⟨c, hc⟩ : residue p x ∣ residue p y := by
    rw [unitBall.dvd_iff_norm_le, hx, hy, pRad_le_pRad]; exact h
  have : (p : AinfC p) ∣ y - x * teichmuller p c := by
    rw [Witt.p_dvd, map_sub, sub_eq_zero, map_mul]
    simpa using hc
  obtain ⟨v, hv⟩ := this
  exact ⟨_, _, sub_eq_iff_eq_add'.mp hv⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF

