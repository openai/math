module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Kummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Kummer gauge

Choose a gauge using an anticyclotomic element `σ`. Put `D = 2−σ−σ⁻¹`.
For any integer `m` invertible in ℚ, `D/m` operates unambiguously on the multiplicative group
of Qbar. In our applications `D` acts centrally (`Dark` condition). We get a canonical
Kummer exponent for `D` times any input; it even vanishes on complex conjugation.
Calculations of coordinates and inertia parallel the [Kummer calculation](../Soule/Kummer.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Nat (Primes)
open Common Soule
local notation "c" => qbarConj

/-- A Kummer gauge. -/
structure Gauge where
  loop : ΓQ

namespace Gauge

variable (o : Gauge)

def σ : ΓQ := c * o.loop * c * o.loop⁻¹

theorem σ_conj : o.σ * c = c * o.σ⁻¹ := by
  rw [σ, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_qbarConj, inv_inv]
  simp only [mul_assoc]

theorem inv_conj : o.σ⁻¹ * c = c * o.σ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, σ_conj, inv_mul_cancel_right]

theorem kills {A : Type*} [CommGroup A] (f : ΓQ →* A) : f o.σ = 1 := by
  rw [σ, show c * o.loop * c = c * o.loop * c⁻¹ by rw [inv_qbarConj]]
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f c), mul_inv_cancel_right, mul_inv_cancel]

def D : Ω →*₀ Ω where
  toFun x := x^2 / (o.σ x * o.σ⁻¹ x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    rw [mul_pow, map_mul, map_mul, mul_mul_mul_comm, mul_div_mul_comm]

theorem D_apply (x : Ω) : o.D x = x^2 / (o.σ x * o.σ⁻¹ x) := rfl

theorem D_conj (x : Ω) : o.D (c x) = c (o.D x) := by
  rw [D_apply, D_apply, map_div₀, map_pow, map_mul]
  change _ / ((o.σ * c) x * (o.σ⁻¹ * c) x) = _
  rw [σ_conj, inv_conj, mul_comm ((c * o.σ⁻¹) x)]
  rfl

structure Dark (x : Ω) : Prop where
  ne : x ≠ 0
  comm (g : ΓQ) : o.D (g x) = g (o.D x)

namespace Dark
variable {o} {x y : Ω}

theorem map (hx : o.Dark x) (g : ΓQ) : o.Dark (g x) :=
  ⟨(map_ne_zero g).mpr hx.ne, fun h => by rw [hx.comm g]; exact hx.comm (h * g)⟩

theorem one : o.Dark 1 := ⟨one_ne_zero, by simp⟩

theorem mul (hx : o.Dark x) (hy : o.Dark y) : o.Dark (x * y) :=
  ⟨mul_ne_zero hx.ne hy.ne, fun g => by simp only [map_mul, hx.comm, hy.comm]⟩

theorem inv (hx : o.Dark x) : o.Dark x⁻¹ :=
  ⟨inv_ne_zero hx.ne, fun g => by simp only [map_inv₀, hx.comm]⟩

end Dark

variable {x y : Ω}

/-! ## Choosing p-divisions -/

theorem D_eq_one {n : ℕ} [NeZero n] (h : x ^ n = 1) : o.D x = 1 := by
  have hx : x ≠ 0 := by rintro rfl; rw [zero_pow (NeZero.ne n)] at h; exact zero_ne_one h
  have he : o.σ x = x := by
    change _ = (1 : ΓQ) x
    rw [cycMod_spec _ h, cycMod_spec _ h, o.kills, map_one]
  have he' : o.σ⁻¹ x = x := (congrArg _ he.symm).trans (o.σ.symm_apply_apply _)
  rw [D_apply, he, he', sq, div_self (mul_ne_zero hx hx)]

private theorem uniq {n : ℕ} [NeZero n] (he : x ^ n = y ^ n) : o.D x = o.D y := by
  by_cases hy : y = 0
  · rw [hy, zero_pow (NeZero.ne n)] at he
    rw [hy, show x = 0 from by_contra fun hx => pow_ne_zero _ hx he]
  rw [← div_eq_one_iff_eq ((map_ne_zero o.D).mpr hy), ← map_div₀]
  apply D_eq_one o (n := n)
  rw [div_pow, he, div_self (pow_ne_zero _ hy)]

variable (p : Primes)

theorem get (x : Ω) (n : ℕ) : ∃ y, y ^ (p.val ^ n) = x :=
  IsAlgClosed.exists_pow_nat_eq x (pow_pos p.prop.pos _)

def root (x : Ω) (n : ℕ) : Ω := o.D (get p x n).choose

theorem root_eq {n : ℕ} (h : y ^ (p.val ^ n) = x) : o.root p x n = o.D y :=
  uniq _ ((get ..).choose_spec.trans h.symm)

theorem root_pow (x : Ω) (n : ℕ) : o.root p x n ^ (p.val ^ n) = o.D x := by
  rw [root, ← map_pow, (get ..).choose_spec]

theorem root_mul (x y : Ω) (n : ℕ) :
    o.root p (x*y) n = o.root p x n * o.root p y n := by
  obtain ⟨a,ha⟩ := get p x n
  obtain ⟨b,hb⟩ := get p y n
  rw [root_eq o p ha, root_eq o p hb, ← map_mul]
  apply root_eq
  rw [mul_pow, ha, hb]

theorem root_conj (x : Ω) (n : ℕ) : o.root p (c x) n = c (o.root p x n) := by
  obtain ⟨a,ha⟩ := get p x n
  rw [root_eq o p ha, ← D_conj]
  apply root_eq
  rw [← map_pow, ha]

theorem root_next (x : Ω) (n : ℕ) : o.root p x (n + 1) ^ p.val = o.root p x n := by
  obtain ⟨a,ha⟩ := get p x (n + 1)
  rw [root_eq o p ha, ← map_pow]
  exact (root_eq o p (by rw [← pow_mul, ← pow_succ', ha])).symm

/-! ## Kummer exponents -/

def k (g : ΓQ) (x : Ω) : ℤ_[p] :=
  Classical.epsilon fun z => ∀ n, g (o.root p (g⁻¹ x) n) = o.root p x n * eps p n z

variable {o}

theorem root_ne (hx : o.Dark x) (n : ℕ) : o.root p x n ≠ 0 := by
  intro t
  exact (map_ne_zero o.D).mpr hx.ne (by rw [← root_pow o p x n, t, zero_pow (pow_ne_zero _ p.prop.ne_zero)])

lemma k_rule (h : o.Dark y) (g : ΓQ) :
    ∀ n, g (o.root p (g⁻¹ y) n) = o.root p y n * eps p n (o.k p g y) := by
  refine Classical.epsilon_spec (p := fun x => ∀ n,
    g (o.root p (g⁻¹ y) n) = o.root p y n * eps p n x) ?_
  obtain ⟨x, hx⟩ := exists_eps p (fun n => g (o.root p (g⁻¹ y) n) / o.root p y n)
    (fun n => by rw [div_pow, ← map_pow, root_next, root_next])
    (fun n => by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (root_ne p h _)), ← map_pow,
        root_pow, root_pow, h.comm]
      exact g.apply_symm_apply _)
  exact ⟨x, fun n => by rw [hx, mul_div_cancel₀ _ (root_ne p h _)]⟩

private lemma k_eq (h : o.Dark y) (g : ΓQ) (x : ℤ_[p])
    (he : ∀ n, g (o.root p (g⁻¹ y) n) = o.root p y n * eps p n x) :
    o.k p g y = x :=
  ext_eps p (fun n => mul_left_cancel₀ (root_ne p h n)
    ((k_rule p h g n).symm.trans (he n)))

lemma k_mul (h : o.Dark y) (g g' : ΓQ) :
    o.k p (g * g') y = o.k p g y + (cyc ℚ p g).val * o.k p g' (g⁻¹ y) := by
  refine k_eq p h _ _ fun n => ?_
  change g (g' (o.root p (g'⁻¹ (g⁻¹ y)) n)) = _
  rw [k_rule p (h.map _), map_mul, k_rule p h, eps_add, eps_map, mul_assoc]

lemma k_continuous (h : o.Dark y) : Continuous (fun g => o.k p g y) := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((small p).eventually_lt_const hε).exists
  filter_upwards [continuous_inv.continuousAt.eventually (gal_around y (g⁻¹)),
    gal_around (o.root p (g⁻¹ y) n) g] with g' h₁ h₂
  refine lt_of_le_of_lt ((eps_iff p n _ _).mp ?_) hn
  apply mul_left_cancel₀ (root_ne p h n)
  rw [← k_rule p h, ← k_rule p h, h₁, h₂]

lemma k_conj (hx : o.Dark x) : o.k p qbarConj x = 0 := by
  refine k_eq p hx _ _ fun n => ?_
  rw [eps_zero, mul_one, inv_qbarConj, root_conj, qbarConj_qbarConj]

lemma k_add (hx : o.Dark x) (hy : o.Dark y) (g : ΓQ) :
    o.k p g (x * y) = o.k p g x + o.k p g y := by
  refine k_eq p (hx.mul hy) _ _ fun n => ?_
  rw [map_mul, root_mul, root_mul, map_mul, k_rule p hx, k_rule p hy, eps_add]
  exact mul_mul_mul_comm ..

lemma k_zero (g : ΓQ) : o.k p g 1 = 0 := by simpa using k_add (o := o) p Dark.one Dark.one g

lemma k_neg (hx : o.Dark x) (g : ΓQ) : o.k p g x⁻¹ = -o.k p g x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← k_add p hx.inv hx, inv_mul_cancel₀ hx.ne, k_zero p]

lemma k_prod {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i, o.Dark (f i)) (g : ΓQ) :
    ∑ i ∈ s, o.k p g (f i) = o.k p g (∏ i ∈ s, f i) ∧ o.Dark (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact ⟨(k_zero (o := o) p g).symm, Dark.one⟩
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ih.1]
      exact ⟨(k_add p (hf a) ih.2 g).symm, (hf a).mul ih.2⟩

lemma k_vanish (hx : o.Dark x) (g : ΓQ) (hg : g x = x) (n : ℕ) :
    PadicInt.toZModPow n (o.k p g x) = 0 ↔ g (o.root p x n) = o.root p x n := by
  have h := k_rule p hx g n
  rw [show g⁻¹ x = x from (congrArg _ hg.symm).trans (g.symm_apply_apply _)] at h
  rw [h, mul_eq_left₀ (root_ne p hx n), ← eps_zero p n, eps_iff, dist_zero_right,
    PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
  exact Iff.rfl

variable {n : ℕ}

lemma k_nsmul (hx : o.Dark x) (g : ΓQ) (n : ℕ) :
    n • o.k p g x = o.k p g (x^n) ∧ o.Dark (x^n) := by
  simpa using k_prod p (Finset.range n) (fun _ => x) (fun _ => hx) g

open scoped BSD.LocalNorm

variable (v : FPlace ℚ) (hv : v.p ≠ p)
include hv

lemma k_quiet (hx : o.Dark x) {g : ΓQ} (hg : g ∈ v.inertia) (hgx : g x = x)
    (hgy : g y = y)
    (he : ‖v.prolong y‖ ^ (p.val ^ n) = ‖v.prolong (o.D x)‖) :
    PadicInt.toZModPow n (o.k p g x) = 0 := by
  obtain ⟨σ, hσ, rfl⟩ := hg
  change (v.loc σ) x = x at hgx
  change (v.loc σ) y = y at hgy
  let f : Ω →+* AlgebraicClosure v.Completion := v.prolong.toRingHom
  have comm (z) : σ (f z) = f (v.loc σ z) :=
    (GalAbs.restrict_apply v.prolong σ z).symm
  have p' : ‖(p.val : AlgebraicClosure v.Completion)‖ = 1 := by
    simpa [norm_prime_one v hv] using norm_algebraMap (AlgebraicClosure v.Completion)
      (p.val : v.Completion)
  change ‖f y‖ ^ _ = ‖f (o.D x)‖ at he
  have ne : ‖f (o.D x)‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero f).mpr ((map_ne_zero o.D).mpr hx.ne))
  have hgx' : v.loc σ (o.D x) = o.D x := by rw [← hx.comm, hgx]
  have e : σ (f (o.root p x n) / f y) = f (o.root p x n) / f y := by
    apply stays hσ (n := p.val ^ n) (y := f (o.D x) / f y ^ (p.val ^ n))
    · rw [norm_div, norm_pow, he, div_self ne]
    · rw [map_div₀, map_pow, comm, comm, hgx', hgy]
    · rw [div_pow, ← map_pow, root_pow]
    · rw [Nat.cast_pow, norm_pow, p', one_pow]
  have ny : f y ≠ 0 := by
    intro hy
    rw [hy, norm_zero, zero_pow (pow_ne_zero _ p.prop.ne_zero)] at he
    exact ne he.symm
  rw [map_div₀, comm, comm, hgy, div_left_inj' ny] at e
  exact (k_vanish p hx _ hgx _).mpr (f.injective e)

lemma k_unram (hx : o.Dark x) {g : ΓQ} (hg : g ∈ v.inertia) (hgx : g x = x)
    (he : ‖v.prolong (o.D x)‖ = 1) : o.k p g x = 0 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_zero]
  exact k_quiet p v hv hx hg hgx (map_one _) (by rw [map_one, norm_one, one_pow, he])

end Gauge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
