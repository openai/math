module

public import OAI.ArithmeticGeometry.Langlands.Sen.CycloTower
public import OAI.NumberTheory.Langlands.LocalFieldFinite
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.Ram.Pair
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.Ram.PairGenerator

/-! # Contacts between cyclotomic conjugates -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Break

open NumberTheory.Langlands

open IntermediateField Ram Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

abbrev E (n : ℕ) := level p (n+1)
abbrev Emb (n : ℕ) := E p n →ₐ[ℚ_[p]] QpBar p

def z (n : ℕ) : E p n := ⟨_,zeta_mem p _⟩

def size (n : ℕ) : ℕ := p ^ n * (p-1)
def cut (n j : ℕ) : ℝ := (p : ℝ)^j / size p n

scoped instance (n : ℕ) : FiniteDimensional ℚ_[p] (E p n) :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

lemma rank (n : ℕ) : Module.finrank ℚ_[p] (E p n) = size p n := by
  unfold E level size
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral _), minpoly_zeta,
    natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out]

lemma one_lt : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

lemma size_pos (n : ℕ) : 0 < (size p n : ℝ) := by
  rw [← rank]
  exact_mod_cast Module.finrank_pos

lemma cut_pos (n j : ℕ) : 0 < cut p n j := div_pos (pow_pos (zero_lt_one.trans (one_lt p)) _) (size_pos ..)

lemma mono (n) : StrictMono (cut p n) :=
  fun _ _ h => div_lt_div_of_pos_right (pow_lt_pow_right₀ (one_lt p) h) (size_pos ..)

lemma z_pow (n) : z p n ^ (p ^ (n+1)) = 1 :=
  Subtype.ext (zeta_primitive ..).pow_eq_one

lemma norm_z (n) : ‖z p n‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one (pow_ne_zero (n+1) hp.out.ne_zero) |>.mp
  rw [← norm_pow, z_pow, norm_one, one_pow]

variable {p} {n : ℕ} (g : Emb p n)

abbrev hit : WithTop ℝ := pair ℚ_[p] (E p n).val g

lemma ext_z {f : Emb p n} (h : f (z p n) = g (z p n)) : f = g :=
  adjoin_algHom_ext ℚ_[p] (by rintro _ rfl; exact h)

lemma norm_g : ‖g (z p n)‖ = 1 :=
  (emb_norm (K := ℚ_[p]) (L := E p n) (M := QpBar p) g (z p n)).trans (norm_z p n)

open IsUltrametricDist in
lemma hit_z :
    hit g = depth ℚ_[p] ((E p n).val (z p n) - g (z p n)) := by
  let f := (E p n).val
  refine le_antisymm (pair_le_emb ℚ_[p] f g ⟨z p n,mem_integers.mpr (norm_z p n).le⟩) ?_
  refine le_pair _ ?_
  rintro ⟨x,hx⟩
  rw [depth_le_depth]
  change ‖f x - g x‖ ≤ _
  obtain ⟨q,hd,e⟩ := level_expansion p x.prop
  have eq : aeval (z p n) q = x := by
    apply f.injective
    change f _ = f _
    rw [← aeval_algHom_apply]
    exact e
  rw [← eq, ← aeval_algHom_apply, ← aeval_algHom_apply, aeval_eq_sum_range,
    aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← smul_sub, norm_smul, ← geom_sum₂_mul, norm_mul, ← mul_assoc]
  refine mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_)
  · simpa only [zpow_zero] using coeff_bound_zeta p q hd 0 (by rw [e,zpow_zero]; exact hx) i
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  simp only [norm_mul,norm_pow,norm_g,one_pow,mul_one,le_refl]

def ratio : QpBar p := (E p n).val (z p n) / g (z p n)

lemma ne : g (z p n) ≠ 0 := norm_pos_iff.mp (by rw [norm_g]; norm_num)

lemma ratio_pow (m : ℕ) :
    ratio g ^ m = 1 ↔ (E p n).val (z p n ^ m) = g (z p n ^ m) := by
  rw [ratio, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (ne g)), map_pow, map_pow]

lemma hit_value (k : ℕ) (hk : k ≤ n) (e : orderOf (ratio g) = p ^ (k+1)) :
    hit g = (cut p n (n-k) : WithTop ℝ) := by
  have h : IsPrimitiveRoot (ratio g) (p ^ (k+1)) := e ▸ IsPrimitiveRoot.orderOf _
  have hn := primitive_norm_sub_one_pow p h
  have hne : ratio g - 1 ≠ 0 := sub_ne_zero.mpr (h.ne_one (one_lt_pow₀ hp.out.one_lt (by omega)))
  have log := congrArg Real.log hn
  change Real.log (_ ^ size p k) = _ at log
  rw [Real.log_pow] at log
  have hz : size p n = p ^ (n-k) * size p k := by
    rw [size,size,← mul_assoc,← pow_add,Nat.sub_add_cancel hk]
  rw [hit_z]
  trans depth ℚ_[p] (ratio g - 1)
  · rw [depth_eq_depth, ratio, div_sub_one (ne g), norm_div, norm_g, div_one]
  rw [depth_of_ne_zero _ hne, WithTop.coe_eq_coe, norm_uniformizer_padic, cut]
  have nz : Real.log (p : ℝ)⁻¹ ≠ 0 := by rw [Real.log_inv]; exact neg_ne_zero.mpr (Real.log_pos (one_lt p)).ne'
  rw [div_eq_div_iff nz (size_pos ..).ne', hz, Nat.cast_mul, Nat.cast_pow, ← log]
  ring

lemma split :
    (ratio g = 1 ∧ hit g = ⊤) ∨
    ∃ i ≤ n, orderOf (ratio g) = p ^ (n-i+1) ∧ hit g = cut p n i := by
  have d : orderOf (ratio g) ∣ p ^ (n+1) := by
    rw [orderOf_dvd_iff_pow_eq_one, ratio_pow, z_pow, map_one, map_one]
  obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow hp.out).mp d
  cases k with
  | zero =>
      rw [pow_zero, orderOf_eq_one_iff] at e
      refine .inl ⟨e,?_⟩
      rw [ratio, div_eq_one_iff_eq (ne g)] at e
      rw [hit_z,e,sub_self,depth_zero]
  | succ k =>
      have h : k ≤ n := by omega
      exact .inr ⟨n-k,by omega,by rwa [Nat.sub_sub_self h],hit_value g k h e⟩

def Takes (j : ℕ) : Prop := ratio g ^ (p ^ (n+1-j)) = 1

lemma pass {j} (t : Takes g j) : (cut p n j : WithTop ℝ) ≤ hit g := by
  rcases split g with ⟨-,e⟩|⟨i,hi,d,e⟩
  · rw [e]; exact le_top
  · rw [Takes, ← orderOf_dvd_iff_pow_eq_one,d,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at t
    rw [e,WithTop.coe_le_coe,(mono _ _).le_iff_le]
    omega

lemma fail {j} (t : ¬Takes g (j+1)) : hit g ≤ cut p n j := by
  rcases split g with ⟨e,-⟩|⟨i,hi,d,e⟩
  · exact (t (by rw [Takes,e,one_pow])).elim
  · rw [Takes, ← orderOf_dvd_iff_pow_eq_one,d,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at t
    rw [e,WithTop.coe_le_coe,(mono _ _).le_iff_le]
    omega

lemma takes_zero : Takes g 0 := by
  rw [Takes, Nat.sub_zero, ratio_pow, z_pow, map_one, map_one]

lemma hit_pos : 0 < hit g :=
  lt_of_lt_of_le (WithTop.coe_pos.mpr (cut_pos ..)) (pass g (takes_zero g))

lemma z_small (p : ℕ) [Fact p.Prime] {n j : ℕ} (h : j ≤ n+1) :
    (E p n).val (z p n ^ (p ^ (n+1-j))) = zeta p j := by
  rw [map_pow]
  simpa only [Nat.add_sub_of_le h] using! zeta_add_pow p j (n+1-j)

end OAI.ArithmeticGeometry.Langlands.Sen.Break
