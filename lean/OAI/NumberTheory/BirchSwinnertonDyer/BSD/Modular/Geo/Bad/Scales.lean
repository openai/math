module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.DL.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameRoot

/-!
# Blowup scales for full level

For the resulting tame inertia relations on full-level Kummer classes,
see [`Bad.singer_geoF`](../Results.lean).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open DL
open scoped LocalIntAlgebra

variable (q : Nat.Primes)

section

private def pi : AlgebraicClosure ℚ_[q] :=
  (IsAlgClosed.exists_pow_nat_eq (q.val : AlgebraicClosure ℚ_[q]) (e_pos q)).choose

private lemma pi_pow : pi q ^ e q = q.val :=
  (IsAlgClosed.exists_pow_nat_eq (q.val : AlgebraicClosure ℚ_[q]) (e_pos q)).choose_spec

private def base : Cp q := algebraMap _ (Cp q) (pi q)

private lemma base_pow : base q ^ e q = q.val := by
  rw [base, ← map_pow,pi_pow,map_natCast]

private lemma base_lt : ‖base q‖ < 1 := by
  by_contra! h
  exact (norm_char_lt q).not_ge (by rw [← base_pow,norm_pow]; exact one_le_pow₀ h)

private def small : ballCp q := ⟨base q,(base_lt q).le⟩

variable (R : Type) [CommRing R] [Algebra (ballCp q) R]

def theta : R := algebraMap (ballCp q) R (small q)

@[expose] def delta : R := theta q R ^ d q

lemma theta_pow : theta q R ^ e q = q.val := by
  have : small q ^ e q = q.val := Subtype.ext (base_pow q)
  rw [theta, ← map_pow,this,map_natCast]

lemma delta_pow : delta q R ^ (q.val+1) = (q.val : R)^q.val := by
  rw [delta, ← pow_mul,d_mul,pow_mul,theta_pow]

lemma delta_mul : delta q R * theta q R ^ (q.val-1) = q.val := by
  rw [delta, ← pow_add,d_add,theta_pow]

lemma theta_local [IsLocalRing R] [IsLocalHom (algebraMap (ballCp q) R)] :
    theta q R ∈ IsLocalRing.maximalIdeal R := by
  have h : small q ∈ IsLocalRing.maximalIdeal (ballCp q) :=
    LocalInt.mem_maximalIdeal_iff.mpr (base_lt q)
  exact fun hu => h (isUnit_of_map_unit (algebraMap (ballCp q) R) _ hu)

lemma delta_local [IsLocalRing R] [IsLocalHom (algebraMap (ballCp q) R)] :
    delta q R ∈ IsLocalRing.maximalIdeal R :=
  Ideal.pow_mem_of_mem _ (theta_local q R) _ (d_pos q)

variable {q} in
/-- Teichmüller lift. -/
def tl (x : kq q) : R :=
  algebraMap (ballCp q) R ⟨teich x,(teich_red x).le⟩

lemma theta_alg :
    algebraMap (ballCp q) R (theta q (ballCp q)) = theta q R := by rfl

lemma delta_alg :
    algebraMap (ballCp q) R (delta q (ballCp q)) = delta q R := map_pow ..

lemma tl_alg (x : kq q) :
    algebraMap (ballCp q) R (tl (ballCp q) x) = tl R x := by rfl

variable {R} {S : Type} [CommRing S] [Algebra (ballCp q) S]
variable {H : Type} [FunLike H R S] [AlgHomClass H (ballCp q) R S]

lemma theta_map (f : H) : f (theta q R) = theta q S :=
  AlgHomClass.commutes f _

lemma delta_map (f : H) : f (delta q R) = delta q S := by rw [delta,map_pow,theta_map,delta]

variable {q} in
lemma tl_map (f : H) (x : kq q) : f (tl R x) = tl S x :=
  AlgHomClass.commutes f _

end

section

variable (K : Type) [NormedField K] [NormedAlgebra (Cp q) K]

lemma theta_base : algebraMap (Cp q) K (theta q (Cp q)) = theta q K := by rfl
lemma delta_base : algebraMap (Cp q) K (delta q (Cp q)) = delta q K := map_pow ..
variable {q} in
lemma tl_teich (x : kq q) : tl K x = algebraMap (Cp q) K (teich x) := by rfl

lemma q_ne : (q.val : K) ≠ 0 := by
  have := field_charZero q K
  exact_mod_cast q.2.ne_zero

lemma theta_ne : theta q K ≠ 0 := by
  intro h
  exact q_ne q K (by rw [←theta_pow,h,zero_pow (e_pos q).ne'])

lemma delta_ne : delta q K ≠ 0 := pow_ne_zero _ (theta_ne q K)

lemma norm_theta : ‖theta q K‖ = ‖theta q (Cp q)‖ := by
  rw [← theta_base,norm_algebraMap']

lemma theta_lt : ‖theta q K‖ < 1 := by rw [norm_theta]; exact base_lt q

lemma delta_lt : ‖delta q K‖ < 1 := by
  rw [delta,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (theta_lt q K) (d_pos q).ne'

variable [IsUltrametricDist K]

lemma theta_val : (theta q (LocalInt K)).val = theta q K := by rfl
lemma delta_val : (delta q (LocalInt K)).val = delta q K := by rfl

variable {q}

lemma tl_val (x : kq q) : (tl (LocalInt K) x).val = tl K x := by rfl

lemma tl_red (x : kq q) : Red (tl K x) (algebraMap (kq q) (Res K) x) :=
  (teich_red x).map_alg K

end

section Tame

lemma e_cast (K : Type) [Field K] [CharP K q] : (e q : K) = -1 := by
  rw [e,Nat.cast_sub (one_le_pow₀ q.2.one_lt.le), Nat.cast_pow, Nat.cast_one,
    CharP.cast_eq_zero, zero_pow (by decide),zero_sub]

lemma smul_theta_ne (σ : Gq q) : σ • theta q (Cp q) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_gq]; exact norm_ne_zero_iff.mpr (theta_ne q (Cp q)))

private lemma norm_ratio (σ : Gq q) :
    ‖theta q (Cp q) / (σ • theta q (Cp q))‖ = 1 := by
  rw [norm_div,norm_gq,div_self (norm_ne_zero_iff.mpr (theta_ne q (Cp q)))]

variable {q} {τ : Gq q}

private lemma primitive (h : IsTameGen τ) :
    IsPrimitiveRoot (red (theta q (Cp q) / (τ • theta q (Cp q)))) (e q) := by
  have hc : (e q : kq q) ≠ 0 := by rw [e_cast]; exact neg_ne_zero.mpr one_ne_zero
  apply (red_self (norm_ratio q τ).le).primitiveRoot hc
  have hp := h.root (mt (CharP.cast_eq_zero_iff ..).mpr hc) (pi_pow q)
  rw [← inv_div, show theta q (Cp q) = algebraMap _ (Cp q) (pi q) by rfl,
      Hodge.Cp.smul_algebraMap, ← map_div₀]
  exact (hp.map_of_injective (algebraMap _ (Cp q)).injective).inv

def tameRoot (h : IsTameGen τ) : Root q (kq q) := ⟨_,primitive h⟩

lemma red_theta (h : IsTameGen τ) (n : ℕ) :
    Red (theta q (Cp q) / (τ^n • theta q (Cp q))) ((tameRoot h).ζ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,one_smul, div_self (theta_ne _ _)]
    exact Red.one
  | succ n ih =>
    have hb : Red (theta q (Cp q) / (τ • theta q (Cp q))) (tameRoot h).ζ :=
      red_self (norm_ratio q τ).le
    have hh := hb.mul (ih.gq τ)
    rw [kq.smul_Iq h.mem, smul_div₀', div_mul_div_cancel₀ (smul_theta_ne _ _),
      ← mul_smul, ← pow_succ', ← pow_succ'] at hh
    exact hh

lemma red_delta (h : IsTameGen τ) (n : ℕ) :
    Red (delta q (Cp q) / (τ^n • delta q (Cp q))) (((tameRoot h).ζ ^ n)^d q) := by
  rw [delta,smul_pow', ← div_pow]
  exact (red_theta h n).pow _

end Tame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
