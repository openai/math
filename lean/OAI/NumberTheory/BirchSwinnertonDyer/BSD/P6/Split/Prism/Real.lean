module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
Finite Kummer cocycles. For odd prime powers we can lift real elements
to real roots; on totally real input this gives strict, multiplicative
Kummer coordinates (in the co-induced sense). Several proofs here
are adaptations of [the proofs in cyclotomic coordinates](../../Soule/Kummer.lean),
now for the finite level and without the special form `1−ζ`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Prism

open Common Soule Finset

/-! ## Coordinates of roots of unity -/

variable (p : Nat.Primes) (n : ℕ)

local notation "q" => p.val ^ n
local notation "ν" => (PadicInt.toZModPow (p := p.val) n)

private lemma prim : IsPrimitiveRoot (bettiRoot q) q :=
  bettiRoot_primitive (pow_ne_zero _ p.prop.ne_zero)

def ε : AddChar (ZMod q) Ω :=
  AddChar.zmodChar q (prim p n).pow_eq_one

lemma ε_reduce (x : ℤ_[p]) : ε p n (ν x) = eps p n x := by
  rw [ε, AddChar.zmodChar_apply, eps_def]

lemma ε_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    ε p n (∑ i ∈ s, f i) = ∏ i ∈ s, ε p n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h, AddChar.map_add_eq_mul, ih, prod_insert h]

private lemma ε_injective : Function.Injective (ε p n) := by
  intro x y h
  rw [ε, AddChar.zmodChar_apply, AddChar.zmodChar_apply] at h
  exact ZMod.val_injective _ ((prim p n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

private lemma exists_ε {x : Ω} (hx : x ^ q = 1) : ∃ y, ε p n y = x := by
  obtain ⟨m, _, hm⟩ := (prim p n).eq_pow_of_pow_eq_one hx
  exact ⟨m, (AddChar.zmodChar_apply' _ _).trans hm⟩

private lemma ε_map (x : ZMod q) (g : ΓQ) :
    g (ε p n x) = ε p n (ν (cyc ℚ p g).val * x) := by
  rw [ε, AddChar.zmodChar_apply, map_pow, cycMod_spec _ (prim p n).pow_eq_one,
    ← pow_mul, cyc_toZModPow]
  nth_rw 2 [← ZMod.natCast_zmod_val x]
  nth_rw 2 [← ZMod.natCast_zmod_val (cycMod ℚ q g).val]
  rw [← Nat.cast_mul, AddChar.zmodChar_apply']

variable {p} (hp : p.val ≠ 2)

lemma unit_two (hp : p.val ≠ 2) (n : ℕ) : IsUnit (2 : ZMod (p.val ^ n)) := by
  have h := (Nat.coprime_two_left.mpr ((p.prop.odd_of_ne_two hp).pow (n := n)))
  simpa using (ZMod.isUnit_iff_coprime _ _).mpr h

private lemma ε_real_one (hp : p.val ≠ 2) {x : Ω} (hx : x ^ q = 1) (hr : qbarConj x = x) :
    x = 1 := by
  obtain ⟨y, rfl⟩ := exists_ε p n hx
  rw [ε_map, cyc_qbarConj] at hr
  have hy : -y = y := by simpa using ε_injective p n hr
  have h0 := (unit_two hp n).mul_right_eq_zero.mp (show 2 * y = 0 by linear_combination -hy)
  simp [h0]

/-! ## Real radicals -/

/-- Preferred root: real if the input is. Only the totally real locus
will be used. -/
def e (_hp : p.val ≠ 2) (x : Ω) : Ω :=
  Classical.epsilon fun y => y ^ q = x ∧ (qbarConj x = x → qbarConj y = y)

private lemma e_spec (x : Ω) :
    (e n hp x) ^ q = x ∧ (qbarConj x = x → qbarConj (e n hp x) = e n hp x) := by
  let P (y : Ω) := y ^ q = x ∧ (qbarConj x = x → qbarConj y = y)
  apply Classical.epsilon_spec (p := P)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos p.prop.pos n)
  by_cases hx : qbarConj x = x
  · obtain ⟨k, hk⟩ := (p.prop.odd_of_ne_two hp).pow (n := n)
    rcases eq_or_ne x 0 with rfl | h
    · exact ⟨0, zero_pow (NeZero.ne _), fun _ => map_zero _⟩
    refine ⟨x / (r * qbarConj r) ^ k, ?_, fun _ => ?_⟩
    · rw [div_pow, pow_right_comm, mul_pow, ← map_pow, hr, hx,
        ← sq, ← pow_mul, hk, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ h)]
    · rw [map_div₀, hx, map_pow, map_mul, qbarConj_qbarConj, mul_comm]
  exact ⟨r, hr, fun h => (hx h).elim⟩

variable {x y : Ω}

lemma e_pow (x : Ω) : (e n hp x) ^ q = x := (e_spec n hp x).1

lemma e_ne (hx : x ≠ 0) : e n hp x ≠ 0 := by
  intro h
  exact hx (by rw [← e_pow n hp x, h, zero_pow (NeZero.ne _)])

lemma e_eq (hx : x ≠ 0) (hy : y ^ q = x) (hr : qbarConj y = y) :
    e n hp x = y := by
  have hr' : qbarConj x = x := by rw [← hy, map_pow, hr]
  symm
  rw [← div_eq_one_iff_eq (e_ne n hp hx)]
  apply ε_real_one n hp
  · rw [div_pow, hy, e_pow, div_self hx]
  · rw [map_div₀, hr, (e_spec n hp x).2 hr']

private lemma e_mul (hx : x ≠ 0) (hy : y ≠ 0)
    (rx : qbarConj x = x) (ry : qbarConj y = y) :
    e n hp (x * y) = e n hp x * e n hp y :=
  e_eq n hp (mul_ne_zero hx hy) (by rw [mul_pow, e_pow, e_pow])
    (by rw [map_mul, (e_spec n hp x).2 rx, (e_spec n hp y).2 ry])

/-! ## Kummer cocycles -/

def k (x : Ω) (g : ΓQ) : ZMod q :=
  Classical.epsilon fun z => g (e n hp (g⁻¹ x)) = e n hp x * ε p n z

lemma k_rule (hx : x ≠ 0) (g : ΓQ) :
    g (e n hp (g⁻¹ x)) = e n hp x * ε p n (k n hp x g) := by
  apply Classical.epsilon_spec (p := fun z => g (e n hp (g⁻¹ x)) = e n hp x * ε p n z)
  obtain ⟨z, hz⟩ := exists_ε p n (x := g (e n hp (g⁻¹ x)) / e n hp x)
    (by rw [div_pow, ← map_pow, e_pow, e_pow, div_eq_one_iff_eq hx]
        exact g.apply_symm_apply _)
  exact ⟨z, by rw [hz, mul_div_cancel₀ _ (e_ne n hp hx)]⟩

lemma k_eq (hx : x ≠ 0) (g : ΓQ) (z : ZMod q)
    (hz : g (e n hp (g⁻¹ x)) = e n hp x * ε p n z) : k n hp x g = z :=
  ε_injective p n (mul_left_cancel₀ (e_ne n hp hx) ((k_rule n hp hx g).symm.trans hz))

lemma k_cocycle (hx : x ≠ 0) (g h : ΓQ) :
    k n hp x (g * h) = k n hp x g + ν (cyc ℚ p g).val * k n hp (g⁻¹ x) h := by
  apply k_eq n hp hx
  change g (h (e n hp (h⁻¹ (g⁻¹ x)))) = _
  rw [k_rule n hp ((map_ne_zero g⁻¹).mpr hx), map_mul, k_rule n hp hx, ε_map,
    AddChar.map_add_eq_mul, mul_assoc]

lemma k_mul (hx : x ≠ 0) (hy : y ≠ 0)
    (tx : ∀ s : ΓQ, qbarConj (s x) = s x) (ty : ∀ s : ΓQ, qbarConj (s y) = s y) (g : ΓQ) :
    k n hp (x * y) g = k n hp x g + k n hp y g := by
  apply k_eq n hp (mul_ne_zero hx hy)
  rw [e_mul n hp hx hy (tx 1) (ty 1), map_mul, e_mul n hp ((map_ne_zero g⁻¹).mpr hx)
    ((map_ne_zero g⁻¹).mpr hy) (tx _) (ty _), map_mul, k_rule n hp hx, k_rule n hp hy,
    AddChar.map_add_eq_mul]
  exact mul_mul_mul_comm ..

lemma k_conj (hx : x ≠ 0) (tx : qbarConj x = x) :
    k n hp x qbarConj = 0 := by
  apply k_eq n hp hx
  rw [inv_qbarConj, tx, (e_spec n hp x).2 tx, AddChar.map_zero_eq_one, mul_one]

open Filter Topology

private lemma around (x : Ω) (g : ΓQ) : ∀ᶠ h in 𝓝 g, h x = g x := by
  have he : g⁻¹ * g ∈ MulAction.stabilizer ΓQ x := by simp
  filter_upwards [
    (tendsto_const_nhds.mul tendsto_id) ((stabilizer_isOpen_of_isIntegral x).mem_nhds he)]
    with h hh
  apply (g⁻¹).injective
  change (g⁻¹ * h) x = (g⁻¹ * g) x
  rw [inv_mul_cancel]
  exact hh

lemma k_continuous [TopologicalSpace (ZMod q)] (hx : x ≠ 0) :
    Continuous (k n hp x) := by
  refine continuous_iff_continuousAt.mpr fun g =>
    (tendsto_pure.mpr ?_).mono_right (pure_le_nhds _)
  filter_upwards [continuous_inv.continuousAt.eventually (around x g⁻¹),
    around (e n hp (g⁻¹ x)) g] with h hx' hy
  apply k_eq n hp hx
  rw [hx', hy, k_rule n hp hx]

/-! ## Unramifiedness -/

open scoped BSD.LocalNorm

/-- Away from `p`, for an inertia element `g` fixing `x ≠ 0`, the cocycle
on `x` vanishes provided that the valuation of `x` is `q`-divisible
already on elements fixed by `g`. -/
lemma k_quiet (v : FPlace ℚ) (hv : v.p ≠ p) (g : ΓQ) (hg : g ∈ v.inertia)
    (hx : x ≠ 0) (hgx : g x = x) (hy : y ≠ 0) (hgy : g y = y)
    (hvx : ‖v.prolong x‖ = ‖v.prolong y‖ ^ q) :
    k n hp x g = 0 := by
  apply k_eq n hp hx
  rw [AddChar.map_zero_eq_one, mul_one,
    show g⁻¹ x = x from g.injective ((g.apply_symm_apply _).trans hgx.symm)]
  let z := e n hp x / y
  have hz : z ≠ 0 := div_ne_zero (e_ne n hp hx) hy
  have hu : ‖v.prolong z‖ = 1 := by
    rw [map_div₀, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy))]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne q)).mp
      (by rw [← norm_pow, ← map_pow, e_pow, hvx])
  have hζ : (g z / z) ^ q = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hz), ← map_pow]
    unfold z
    rw [div_pow, e_pow, map_div₀, hgx, map_pow, hgy]
  have hn : ‖(p.val : AlgebraicClosure v.Completion)‖ = 1 := by
    simpa [norm_prime_one v hv] using norm_algebraMap (AlgebraicClosure v.Completion)
      (p.val : v.Completion)
  have he : g z = z := by
    rw [← div_eq_one_iff_eq hz]
    apply v.prolong.injective
    change v.prolong _ = v.prolong _
    rw [map_one]
    apply root_eq_one (n := q) (by rw [Nat.cast_pow, norm_pow, hn, one_pow])
    · rw [← map_pow, hζ, map_one]
    · rw [map_div₀, div_sub_one ((map_ne_zero _).mpr hz), norm_div, hu, div_one]
      obtain ⟨σ, hσ, rfl⟩ := hg
      change ‖v.prolong (v.loc σ z) - _‖ < 1
      rw [show v.prolong (v.loc σ z) = σ (v.prolong z) from GalAbs.restrict_apply v.prolong σ z]
      exact hσ _ hu.le
  rw [show e n hp x = z * y from (div_mul_cancel₀ _ hy).symm, map_mul, he, hgy]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Prism
