module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank.Delta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField

/-!
# Height versus local size

Liouville estimate for a polynomial value over one batch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank

open Filter Topology
open Nat (Primes)

variable {ι : Type} [Fintype ι] {p : Primes}
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  {F : Type} [NontriviallyNormedField F]

open IsUltrametricDist

lemma big_int (p : Primes) {t : ℕ} {z : ℤ} (hz : z ≠ 0)
    (h : ‖(z : ℚ_[p])‖ ≤ q p ^ t) : ((p:ℕ):ℝ)^t ≤ |(z:ℝ)| := by
  induction t generalizing z with
  | zero =>
    rw [pow_zero]
    exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_iff.mpr (abs_pos.mpr hz))
  | succ t ih =>
    obtain ⟨w, rfl⟩ := Padic.norm_intCast_lt_one_iff.mp
      (h.trans_lt (pow_lt_one₀ (qp p).le (qs p) (by omega)))
    rw [Int.cast_mul, Int.cast_natCast, norm_mul, Padic.norm_p, pow_succ'] at h
    rw [pow_succ', Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (ih (right_ne_zero_of_mul hz)
      (le_of_mul_le_mul_left h (qp p))) (by positivity)

lemma Bounded.shadow {x : ℂ} {B : ℝ} (hb : Bounded x B) (b : 1 ≤ B)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (hx : x ∈ E) (h : x ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧ IsIntegral ℤ ((z:ℂ) / x) ∧
      |(z:ℝ)| ≤ B ^ Module.finrank ℚ E := by
  classical
  let vals : Finset ℂ := Finset.univ.image (fun σ : E →ₐ[ℚ] ℂ => σ ⟨x,hx⟩)
  let S := vals.filter (fun y => ∃ τ : ℂ ≃ₐ[ℚ] ℂ, τ x = y)
  have mem (y) : y ∈ S ↔ ∃ τ : ℂ ≃ₐ[ℚ] ℂ, τ x = y := by
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨τ,rfl⟩
    exact Finset.mem_image.mpr ⟨τ.toAlgHom.comp E.val, Finset.mem_univ _, rfl⟩
  have acts (τ : ℂ ≃ₐ[ℚ] ℂ) y (hy : y ∈ S) : τ y ∈ S := by
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨σ.trans τ,rfl⟩
  have int (y) (hy : y ∈ S) : IsIntegral ℤ y := by
    obtain ⟨τ,rfl⟩ := (mem y).mp hy
    exact hb.1.map τ
  obtain ⟨c,hc⟩ : ∃ c : ℚ, algebraMap ℚ ℂ c = ∏ y ∈ S, y := by
    refine Common.fixed_aut _ (fun τ hτ => ?_)
    let a : ℂ ≃ₐ[ℚ] ℂ := {τ with commutes' := hτ}
    rw [map_prod]
    exact Finset.prod_bij' (fun y _ => a y) (fun y _ => a.symm y)
      (acts a) (acts a.symm) (fun y _ => a.symm_apply_apply _)
      (fun y _ => a.apply_symm_apply _) (fun _ _ => rfl)
  have ci : IsIntegral ℤ c := by
    let j := (Algebra.ofId ℚ ℂ).restrictScalars ℤ
    apply (isIntegral_algHom_iff j j.injective).mp
    change IsIntegral ℤ (algebraMap ℚ ℂ c)
    rw [hc]
    exact IsIntegral.prod _ int
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp ci
  simp only [algebraMap_int_eq, Int.coe_castRingHom, map_intCast] at hc
  refine ⟨z, ?_, ?_, ?_⟩
  · suffices (z:ℂ) ≠ 0 by exact_mod_cast this
    rw [hc, Finset.prod_ne_zero_iff]
    intro y hy
    obtain ⟨τ,rfl⟩ := (mem y).mp hy
    exact (map_ne_zero τ).mpr h
  · have xin : x ∈ S := (mem x).mpr ⟨AlgEquiv.refl,rfl⟩
    rw [hc, ← Finset.prod_erase_mul _ _ xin, mul_div_cancel_right₀ _ h]
    exact IsIntegral.prod _ (fun y hy => int y (Finset.mem_of_mem_erase hy))
  · have small : S.card ≤ Module.finrank ℚ E := by
      rw [← AlgHom.card ℚ E ℂ, ← Finset.card_univ]
      exact (Finset.card_filter_le ..).trans Finset.card_image_le
    apply le_trans _ (pow_le_pow_right₀ b small)
    rw [← Complex.norm_intCast, hc, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun y hy => ?_)
    obtain ⟨τ,rfl⟩ := (mem y).mp hy
    exact hb.2 τ

lemma Bounded.compare [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
    {h : F →+* ℂ} {x : F} {B : ℝ} (hb : Bounded (h x) B) (b : 1 ≤ B)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (hx : h x ∈ E)
    {t : ℕ} (small : ‖x‖ ≤ q p ^ t)
    (room : B ^ Module.finrank ℚ E < (2:ℝ)^t) : x = 0 := by
  by_contra nz
  obtain ⟨z,hz,hi,le⟩ := hb.shadow b E hx ((map_ne_zero h).mpr nz)
  have hi' : IsIntegral ℤ ((z:F) / x) := by
    apply (isIntegral_algHom_iff h.toIntAlgHom h.injective).mp
    change IsIntegral ℤ (h _)
    rwa [map_div₀, map_intCast]
  have sz := norm_le_one_of_integral_int hi'
  rw [norm_div, div_le_one (norm_pos_iff.mpr nz)] at sz
  have zz : ‖(z:ℚ_[p])‖ ≤ q p ^ t := by
    rw [← norm_algebraMap' F, map_intCast]
    exact sz.trans small
  have two : (2:ℝ)^t ≤ ((p:ℕ):ℝ)^t :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast p.2.two_le) t
  exact room.not_ge (two.trans ((big_int p hz zz).trans le))

abbrev Index (ι : Type) (D : ℕ) := ι → Fin D

variable {D : ℕ}

-- Use classical for the Fintype instance of Index.
open scoped Classical

def value {A : Type} [CommRing A] (P : Index ι D → ℤ) (y : ι → A) : A :=
  ∑ b, (P b : A) * ∏ i, y i ^ (b i).val

def weight (c d : ℕ) := d + (1 + c*d)

lemma vanish [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
    {h : F →+* ℂ} {y : ι → F} {m T c : ℕ} (g : Batch (fun i => h (y i)) m T c)
    (hD : 1 ≤ D) (dT : D ≤ T) (hT : 2 ≤ T)
    {P : Index ι D → ℤ} (hp : ∀ b, |P b| ≤ 2^D)
    (small : ‖value P y‖ ≤ q p ^ T)
    (room : ∀ r : ℕ, r^m ≤ T → (T : ℝ) ^ (weight c (Fintype.card ι) * D * r) < 2^T) :
    value P y = 0 := by
  obtain ⟨E,fd,dim,vals⟩ := g
  have t₂ : (2:ℝ) ≤ T := by exact_mod_cast hT
  have t₁ : (1:ℝ) ≤ T := by linarith
  have eq : h (value P y) = value P (fun i => h (y i)) := by simp [value]
  let d := Fintype.card ι
  refine Bounded.compare (h:=h) (B:=(T:ℝ) ^ (weight c d * D)) ?_
    (one_le_pow₀ t₁) E ?_ small (by rw [← pow_mul]; exact room _ dim)
  · rw [eq, value]
    refine ⟨IsIntegral.sum _ (fun b _ => (isIntegral_intCast (R := ℤ) _).mul
      (IsIntegral.prod _ (fun i _ => (vals i).2.1.pow _))), fun σ => ?_⟩
    rw [map_sum]
    simp only [map_mul, map_intCast, map_prod, map_pow]
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul, Complex.norm_intCast, norm_prod, norm_pow]
    have coeff (b) : |(P b : ℝ)| ≤ (T:ℝ)^D :=
      le_trans (by exact_mod_cast hp b) (pow_le_pow_left₀ (by norm_num) t₂ D)
    have val (i : ι) (n : Fin D) : ‖σ (h (y i))‖ ^ n.val ≤ ((T:ℝ)^c)^D :=
      (pow_le_pow_left₀ (norm_nonneg _) ((vals i).2.2 σ) n.val).trans
        (pow_le_pow_right₀ (one_le_pow₀ t₁) n.isLt.le)
    refine (Finset.sum_le_sum (fun b _ => mul_le_mul (coeff b)
      (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
        (fun i _ => val i (b i))) (by positivity) (by positivity))).trans ?_
    rw [Finset.prod_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul]
    have cd : Fintype.card (Index ι D) = D ^ d := by simp [Index,d]
    rw [cd, Nat.cast_pow, show weight c d * D = d*D + (D + c*D*d) by unfold weight; ring,
      pow_add, pow_add, pow_mul (m:=c*D), pow_mul (m:=c)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast dT) d).trans
      (pow_le_pow_right₀ t₁ (Nat.le_mul_of_pos_right d hD))
  · rw [eq, value]
    exact sum_mem (fun _ _ => mul_mem (intCast_mem ..)
      (prod_mem (fun i _ => pow_mem (vals i).1 _)))

lemma room (s C : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ k : ℕ, k^(s+1) ≤ T →
      ∀ r : ℕ, r ^ (2*s+2) ≤ T → (T:ℝ) ^ (C * k^s * r) < (2:ℝ)^T := by
  let m := 2*s + 2
  have l := (Real.isLittleO_pow_log_id_atTop (n:=m)).const_mul_left
    (((C:ℝ) / Real.log 2)^m)
  have h := tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (l.bound (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop 1, h] with T hT hl k hk r hr
  have t₁ : (1:ℝ) ≤ T := by exact_mod_cast hT
  have t : (0:ℝ) < T := by linarith
  have logt := Real.log_nonneg t₁
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let z := ((C:ℝ) / Real.log 2) * Real.log T
  have zp : 0 ≤ z := by unfold z; positivity
  rw [id_eq, ← mul_pow, Real.norm_of_nonneg (pow_nonneg zp _), Real.norm_of_nonneg t.le] at hl
  have lt : z^m < (T:ℝ) := lt_of_le_of_lt hl (by linarith)
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  rw [← div_lt_iff₀ log2, show (C:ℝ) * k^s * r * Real.log T / Real.log 2 =
    z * ((k:ℝ)^s * r) by unfold z; ring]
  by_contra! ge
  apply (pow_le_pow_left₀ t.le ge m).not_gt
  rw [mul_pow, mul_pow _ (r:ℝ), ← pow_mul, show s*m = (s+1) * (2*s) by unfold m; ring, pow_mul]
  have g : ((k:ℝ)^(s+1))^(2*s) * (r:ℝ)^m ≤ (T:ℝ)^(2*s) * T := by
    gcongr
    · exact_mod_cast hk
    · exact_mod_cast hr
  refine (mul_le_mul_of_nonneg_left g (pow_nonneg zp _)).trans_lt ?_
  simpa only [← pow_succ, ← pow_succ'] using
    mul_lt_mul_of_pos_right lt (show 0 < (T:ℝ)^(2*s) * T by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank
