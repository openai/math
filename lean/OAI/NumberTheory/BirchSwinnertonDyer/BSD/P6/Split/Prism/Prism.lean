module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Z
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Prism.Real

/-!
Fourier transform of finite Kummer cocycles, on real circular p-units in
particular. Summing the character components recovers `p - 1` times
the original Kummer cocycle. At precision `q = p^n`, `F_kernel` shows
that if all components vanish on `x`, then `x` is a q-th power in
`(K p)ˣ`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Prism

open Common Soule Finset Brand Glass
open scoped BSD.LocalNorm

variable {p : Nat.Primes} (hp : p.val ≠ 2) (n : ℕ)

local notation "q" => p.val ^ n
local notation "ν" => (PadicInt.toZModPow (p := p.val) n)

def ξ (i : Branch p) : G p →* ℤ_[p] :=
  ((Units.coeHom _).comp (turn i)).comp (deltaP hp).toMonoidHom

def valAt (x : (K p)ˣ) (a : G p) : Ω := incl p (spin p a (x : K p))

/-- Fourier transform of the Kummer cocycle in cyclotomic coordinates,
strict at infinity. -/
public def F (x : (K p)ˣ) (i : Branch p) (g : ΓQ) : ZMod q :=
  ∑ a : G p, ν (ξ hp i a) * k n hp (valAt x a) g

/-! ## Characters -/

variable (i : Branch p)

lemma ξ_eq (a) : ξ hp i a = (turn i (deltaP hp a)).val := rfl

lemma ξ_neg_one : ξ hp i (-1) = if tint i then -1 else 1 := by
  rw [ξ_eq, deltaP_neg, map_one, turn_neg_val, sign_tint]
  split <;> simp

lemma ξ_cut (g : ΓQ) : ξ hp i (cut p g) = θ i g := by
  rw [cut_apply, θ_apply]
  rcases Int.units_eq_one_or (gaussChar g) with h|h
  · rw [_root_.ite_eq_left h, ξ_eq, deltaP_cyc]
    cases tint i <;> simp [χ_false, χ_true, h]
  rw [_root_.ite_eq_right (h.symm ▸ show (-1 : ℤˣ) ≠ 1 by decide),
    ← neg_one_mul, map_mul, ξ_neg_one, ξ_eq, deltaP_cyc]
  cases tint i <;> simp [χ_false, χ_true, h]

lemma ξ_cap (t : (ZMod (N p (tint i)))ˣ) :
    ξ hp i (cap p (tint i) t) = θ i (label (N p (tint i)) (root t)) := by
  suffices ∀ g : ΓQ, ξ hp i (cap p (tint i) (cycMod ℚ (N p (tint i)) g)) = θ i g by
    simpa only [label_root] using this (label (N p (tint i)) (root t))
  intro g
  rw [cap_cyc]
  split
  · exact ξ_cut hp i g
  rename_i h
  rw [θ_apply, ξ_eq, deltaP_cyc, Bool.eq_false_of_not_eq_true h, χ_false, Int.cast_one, one_mul]

lemma ξ_orthog (a : G p) :
    ∑ i, ξ hp i a = if a = 1 then ↑(period p) else 0 := by
  rcases eq_or_ne a 1 with rfl | ha
  · simp [Branch, ZMod.card]
  rw [_root_.ite_eq_right ha]
  let j : Branch p := ↑(1 : ℕ)
  have hj : ξ hp j a ≠ 1 := by
    rw [ξ_eq, turn_nat, pow_one]
    intro h
    apply ha
    apply (deltaP hp).injective
    apply teich_inj
    rw [map_one, map_one]
    exact Units.ext h
  by_contra h
  apply hj
  refine mul_right_cancel₀ h ?_
  rw [one_mul, mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun i => ?_)
  rw [Equiv.coe_addLeft, ξ_eq, ξ_eq, ξ_eq, turn_add, Units.val_mul]

include hp in
lemma period_unit : IsUnit (↑(period p) : ZMod q) := by
  refine (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right n ?_)
  rw [period, _root_.ite_eq_right hp, Nat.coprime_comm]
  exact p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt p.prop.one_lt)
    (Nat.sub_lt p.prop.pos Nat.one_pos))

/-! ## Weights on conjugates -/

variable (x : (K p)ˣ) (a : G p)

lemma val_mul (x y : (K p)ˣ) (a : G p) :
    valAt (x * y) a = valAt x a * valAt y a := by
  simp only [valAt, Units.val_mul, map_mul]

lemma val_one : valAt x 1 = incl p (x : K p) := by
  rw [valAt, map_one]; rfl

lemma val_ne : valAt x a ≠ 0 := by
  simp [valAt]

lemma val_g (g : ΓQ) : g (valAt x a) = valAt x (cut p g * a) := by
  rw [valAt, valAt, map_mul]
  exact (spin_cut p g _).symm

lemma val_real : qbarConj (valAt x a) = valAt x a := by
  rw [val_g, cut_conj, one_mul]

lemma val_total (g : ΓQ) : qbarConj (g (valAt x a)) = g (valAt x a) := by
  rw [val_g, val_real]

public lemma F_mul (x y : (K p)ˣ) (i : Branch p) :
    F hp n (x * y) i = F hp n x i + F hp n y i := by
  funext g
  rw [Pi.add_apply, F, F, F, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [val_mul, k_mul n hp (val_ne x a) (val_ne y a) (val_total x a) (val_total y a), mul_add]

lemma sum_F (g : ΓQ) :
    ∑ i, F hp n x i g = period p * k n hp (valAt x 1) g := by
  unfold F
  rw [sum_comm]
  simp only [← sum_mul, ← map_sum, ξ_orthog]
  simp [apply_ite ν, ite_mul]

/-- Detection: vanishing of every branch implies `q`-th power already over `K`. -/
public lemma F_kernel (x : (K p)ˣ) :
    (∀ i, F hp n x i = 0) → ∃ y : (K p)ˣ, y ^ q = x := by
  intro h
  have he : e n hp (valAt x 1) ∈ K p := by
    refine mem_K.mpr fun g hg => ?_
    have hk : k n hp (valAt x 1) g = 0 := (period_unit hp n).mul_right_eq_zero.mp
      (by rw [← sum_F]; simp [h])
    simpa only [hk, val_g, map_inv, hg, inv_one, one_mul, AddChar.map_zero_eq_one, mul_one] using
      k_rule n hp (val_ne x 1) g
  let y : K p := ⟨_, he⟩
  have hy : y ≠ 0 := fun hy => e_ne n hp (val_ne x 1) (congrArg Subtype.val hy)
  refine ⟨Units.mk0 y hy, Units.ext ?_⟩
  apply (incl p).injective
  rw [Units.val_pow_eq_pow_val, map_pow]
  exact (e_pow n hp _).trans (val_one x)

/-! ## Global cocycles -/

lemma F_law (g h : ΓQ) :
    F hp n x i (g * h) = F hp n x i g +
      ν ((cyc ℚ p g).val * θ i g) * F hp n x i h := by
  simp only [F, k_cocycle n hp (val_ne x _), val_g, mul_add, sum_add_distrib]
  rw [add_right_inj, mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (cut p g)) _ _ fun a => ?_
  rw [Equiv.coe_mulLeft, map_inv, inv_mul_cancel_left,
    map_mul, map_mul, ξ_cut, map_mul]
  ring

/-- Strict cocycles on inputs with `q`-divisible valuations away from `p`. -/
public lemma F_rel (x : (K p)ˣ) (i : Branch p) :
    (∀ ℓ : Nat.Primes, ℓ ≠ p → ∀ j : K p →+* AlgebraicClosure ℚ_[ℓ],
      ∃ y : (K p)ˣ, ‖j (x : K p)‖ = ‖j (y : K p)‖ ^ q) →
    Beats i n (F hp n x i) := by
  intro h
  refine ⟨F_law hp n i x,
    continuous_finsetSum _ fun a _ => continuous_const.mul (k_continuous n hp (val_ne x a)),
    fun ℓ hℓ g hg => ?_, sum_eq_zero fun a _ => ?_⟩
  swap
  · rw [k_conj n hp (val_ne x a) (val_real x a), mul_zero]
  have hne : ℓ ≠ p := by rintro rfl; exact hℓ (mem_S ..)
  have hc := cyc_inertia (ratPlace ℓ) hne hg
  have hc' : cycMod ℚ p g = 1 := (deltaP hp).injective (by rw [deltaP_cyc, hc, map_one, map_one])
  have ht : θ i g = 1 := by
    simp [θ_apply, χ_quiet p _ ℓ hℓ g hg, hc]
  have hk : cut p (g * g) = 1 := by
    rw [map_mul, cut_apply, hc']
    split <;> simp
  suffices F hp n x i (g * g) = 0 by
    rw [F_law, hc, ht, Units.val_one, one_mul, map_one, one_mul, ← two_mul] at this
    exact (unit_two hp n).mul_right_eq_zero.mp this
  refine sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
  obtain ⟨y, hy⟩ := h ℓ hne ((ratPlace ℓ).prolong.toRingHom.comp
    ((incl p).toRingHom.comp (spin p a).toRingEquiv.toRingHom))
  exact k_quiet n hp (ratPlace ℓ) hne _ (mul_mem hg hg)
    (val_ne x a) (by rw [val_g, hk, one_mul]) (val_ne y a) (by rw [val_g, hk, one_mul]) hy

/-! ## On the circular orbit -/

def Y : Ω := ∏ d, ∏ t, path p (root t) n ^ M p d a t
def B (g : ΓQ) : ℤ_[p] := ∑ d, ∑ t, M p d a t * kum p g (root t)

lemma g_Y (g : ΓQ) :
    g (Y n (cut p g⁻¹ * a)) = Y n a * ε p n (ν (B a g)) := by
  simp only [Y, B, map_prod, map_sum, ε_sum, ← prod_mul_distrib]
  symm
  refine prod_congr rfl fun d _ => Fintype.prod_equiv
    (Equiv.mulLeft (cycMod ℚ (N p d) g⁻¹)) _ _ fun t => ?_
  rw [Equiv.coe_mulLeft, M_cov, ← g_root, map_zpow₀, kum_rule p (root_good p d t),
    map_mul, map_intCast, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow, ε_reduce, mul_zpow]

lemma e_val : e n hp (valAt (β p) a) = Y n a := by
  refine e_eq n hp (val_ne _ _) ?_ ?_
  · rw [valAt, spin_β]
    refine Eq.trans ?_ (val_βa p a).symm
    simp only [Y, ← prod_pow]
    refine prod_congr rfl fun d _ => prod_congr rfl fun t _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, path_pow p (root_good p d t)]
  · have h0 : B a qbarConj = 0 := sum_eq_zero fun d _ => sum_eq_zero fun t _ => by
      rw [kum_conj p (root_good p d t), mul_zero]
    simpa [map_inv, cut_conj, h0] using g_Y n a qbarConj

lemma k_val (g : ΓQ) : k n hp (valAt (β p) a) g = ν (B a g) := by
  apply k_eq n hp (val_ne _ _)
  rw [val_g, e_val, e_val, g_Y]

lemma B_transform (g : ΓQ) : ∑ a, ξ hp i a * B a g = 2 * z i g := by
  simp only [B, mul_sum]
  rw [sum_comm]
  have aux (d : Bool) :
      ∑ a, ∑ t, ξ hp i a * (M p d a t * kum p g (root t)) =
        (1 + (if d then -1 else 1) * ξ hp i (-1)) *
        ∑ t, ξ hp i (cap p d t) * kum p g (root t) := by
    rw [sum_comm, mul_sum]
    simp only [← mul_assoc, ← sum_mul, sum_M]
  rw [sum_eq_single_of_mem (tint i) (mem_univ _)]
  · rw [aux, ξ_neg_one, z, sum_level]
    simp only [ξ_cap]
    congr 1
    split <;> norm_num
  · intro d _ hd
    rw [aux, ξ_neg_one]
    revert hd
    cases d <;> cases tint i <;> simp

lemma F_beta (g : ΓQ) : F hp n (β p) i g = 2 * ν (z i g) := by
  simp only [F, k_val, ← map_mul, ← map_sum, B_transform]
  rw [map_mul, map_ofNat]

lemma F_βa (g : ΓQ) :
    F hp n (βa p a) i g = ν (ξ hp i a⁻¹) * F hp n (β p) i g := by
  rw [F, F, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun b => ?_
  simp only [Equiv.coe_mulRight]
  rw [← mul_assoc, ← map_mul, ← map_mul,
    mul_comm b a, inv_mul_cancel_left, valAt, valAt, spin_βa, spin_β, mul_comm b a]

/-- Image of circular elements lies on the prescribed cyclic subgroup. -/
public lemma F_mem_beta (a : G p) (i : Branch p) :
    F hp n (βa p a) i ∈ AddSubgroup.zmultiples (ν ∘ z i) := by
  refine ⟨↑(ν (ξ hp i a⁻¹) * 2).val, ?_⟩
  funext g
  beta_reduce
  rw [Pi.smul_apply, Function.comp_apply, zsmul_eq_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, F_βa, F_beta, mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Prism
