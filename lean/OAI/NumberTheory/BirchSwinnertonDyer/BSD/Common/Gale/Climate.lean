module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Condition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air.Det
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Functor

/-!
# The full-dimensional case

Frobenius equations and determinants force common traces on
positive Weil elements; extend across degree zero by Cayley-Hamilton.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale

open Hodge Module Filter Topology

/-- Dimensions and determinants. -/
structure Climate (p : Nat.Primes) (V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p))
    [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (V ℓ)] : Prop where
  dim (ℓ : Nat.Primes) : finrank ℚ_[ℓ] (V ℓ) = 2
  det (ℓ : Nat.Primes) (g) :
    LinearMap.det ((V ℓ).ρ g) = tateChar ℚ_[p] ℓ ℚ_[ℓ] 1 g
  cyclo (ℓ : Nat.Primes) (hne : ℓ ≠ p) (w : WeilP p) :
    tateChar ℚ_[p] ℓ ℚ_[ℓ] 1 w.gal = (p : ℚ_[ℓ])^w.deg

@[expose] def size (p : Nat.Primes) (w : WeilP p) : ℕ := p.val^w.deg.toNat

lemma size_eq (p : Nat.Primes) {w : WeilP p} (hw : 0 < w.deg)
    (k : Type*) [Field k] :
    (size p w : k) = (p : k)^w.deg := by
  rw [size, Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hw.le]

variable {p : Nat.Primes} {V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p)}
variable [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (V ℓ)]

lemma Climate.detAir (c : Climate p V) (hd : finrank (Snow p) (Air p (V p)) = 2)
    (w : WeilP p) :
    LinearMap.det (Air.weil p (V p) w) = (p : Snow p)^w.deg :=
  Air.det_weil (fun g => (c.det p g).trans (tateChar_one ..)) (hd.trans (c.dim p).symm) w

private lemma recur {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M]
    [CharZero k] (hd : finrank k M = 2) (ρ : WeilP p →* End k M)
    (w u : WeilP p) (a b c : ℚ)
    (hq : LinearMap.det (ρ u) = (p : k)^u.deg)
    (ha : LinearMap.trace k M (ρ u) = a)
    (hb : LinearMap.trace k M (ρ (u*w)) = b)
    (hc : LinearMap.trace k M (ρ (u*(u*w))) = c) :
    LinearMap.trace k M (ρ w) = (((a*b-c)/(p : ℚ)^u.deg : ℚ) : k) := by
  have h := congrArg (fun z => LinearMap.trace k M (z * ρ w)) (ch_two hd (ρ u))
  rw [ha, hq, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, sq, mul_assoc,
      ← map_mul, ← map_mul, zero_mul,
      map_add, map_sub, hc, map_smul, map_smul, hb, map_zero, smul_eq_mul, smul_eq_mul] at h
  push_cast
  rw [eq_div_iff (zpow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero))]
  linear_combination h

lemma PG (c : Climate p V)
    (hc : IsPCris p (V p))
    (hs : ∀ ℓ, ℓ ≠ p → ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, (V ℓ).ρ g = 1)
    (echo : ∀ w : WeilP p, 0 < w.deg →
      ∃ a : ℤ, a^2 ≤ 4 * (size p w : ℤ) ∧
        Echo (size p w) a (Air.weil p (V p) w) ∧
        ∀ ℓ, ℓ ≠ p → Echo (size p w) a ((V ℓ).ρ w.gal)) :
    PGCase p V := by
  have hv := hc.finrank_eq.trans (c.dim p)
  refine ⟨hc, hs, c.detAir hv, ?_⟩
  have off (ℓ) (hne : ℓ ≠ p) (w : WeilP p) :
      LinearMap.det ((V ℓ).ρ w.gal) = (p : ℚ_[ℓ])^w.deg := by rw [c.det, c.cyclo _ hne]
  have pos (w : WeilP p) (hw : 0 < w.deg) :
      ∃ a : ℚ, LinearMap.trace _ _ (Air.weil p (V p) w) = (a : Snow p) ∧
        (∀ ℓ, ℓ ≠ p → LinearMap.trace _ _ ((V ℓ).ρ w.gal) = (a : ℚ_[ℓ])) ∧
        (∃ b : ℤ, (b : ℚ) = a) ∧ a^2 ≤ 4 * (p : ℚ)^w.deg := by
    obtain ⟨a,h,he,ho⟩ := echo w hw
    refine ⟨a,?_,?_,⟨_,rfl⟩,?_⟩
    · push_cast
      exact he.trace hv (by rw [size_eq p hw, c.detAir hv])
        ((End.isUnit_iff _).mp ((Group.isUnit _).map _)).1
    · intro ℓ hne
      have he' := ho ℓ hne
      push_cast
      exact he'.trace (c.dim ℓ) (by rw [size_eq p hw, off ℓ hne])
        ((End.isUnit_iff _).mp ((Group.isUnit _).map _)).1
    · rw [← size_eq p hw]
      exact_mod_cast h
  intro w
  by_cases hw : 0 < w.deg
  · obtain ⟨a,h₁,h₂,h₃⟩ := pos w hw
    exact ⟨a,h₁,h₂,fun _ => h₃⟩
  let u := WeilP.frob p ^ (1-w.deg)
  obtain ⟨a,ha,ha',_⟩ := pos u (by simp only [u, WeilP.deg_zpow, WeilP.deg_frob, mul_one]; omega)
  obtain ⟨b,hb,hb',_⟩ := pos (u*w) (by simp [u])
  obtain ⟨s,hs,hs',_⟩ := pos (u*(u*w)) (by simp [u]; omega)
  exact ⟨_,recur hv _ w u a b s (c.detAir hv u) ha hb hs,
    fun ℓ hne => recur (c.dim ℓ) ((V ℓ).ρ.comp WeilP.proj) w u a b s (off ℓ hne u)
      (ha' ℓ hne) (hb' ℓ hne) (hs' ℓ hne),
    fun h => (hw h).elim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale
