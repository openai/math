module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Capstan: Tate curve parameters

For elliptic curves E over ℚ and a prime p, a Tate parametrization
(possibly up to quadratic twist). We also specify a theta formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false
open CategoryTheory
open scoped LocalNorm

variable (E : EC ℚ) (p : Nat.Primes)

local notation "Ω" => AlgebraicClosure ℚ_[p]

namespace EC

/-- Tate parameter data. -/
structure Capstan where
  q : Ω
  small : ‖q‖ < 1
  q_ne : q ≠ 0
  fixed (g : GalAbs ℚ_[p]) : g q = q
  χ : GalAbs ℚ_[p] →ₜ* ℤ
  t : Ω → E.pts Ω
  mul {u v} (hu : u ≠ 0) (hv : v ≠ 0) : t (u * v) = t u + t v
  ker {u} (hu : u ≠ 0) : t u = 0 ↔ ∃ n : ℤ, u = q^n
  gal (g : GalAbs ℚ_[p]) {u} (hu : u ≠ 0) :
    E.map g.toRingHom (Subsingleton.elim ..) (t u) = χ g • t (g u)

namespace Capstan

variable {E p}

/-- One-sided product. -/
def veil (q u : Ω) : Ω :=
  ∏' n : ℕ, (1 - q^n * u)

def fan (q u : Ω) : Ω :=
  veil q u * veil q (q * u⁻¹)

variable (C : E.Capstan p)

/-- In suitable Weierstrass coordinates, x differences expressed
via theta products. -/
def Theta : Prop :=
  ∃ (W : WeierstrassCurve Ω) (_ : W.IsElliptic)
      (i : (E.toGS.bc (algebraMap ℚ Ω)) ≅ Cubic.grp W),
    ∀ v : Ω, v ≠ 0 → C.t v ≠ 0 → ∃ c : Ω, c ≠ 0 ∧
      ∀ u : Ω, u ≠ 0 → C.t u ≠ 0 →
        ∀ xu yu hu xv yv hv,
          i.hom.app (RingHom.id _) (C.t u) = Cubic.aff W _ xu yu hu →
          i.hom.app (RingHom.id _) (C.t v) = Cubic.aff W _ xv yv hv →
            xu - xv = c * fan C.q (u*v) * fan C.q (u/v) / fan C.q u ^ 2

lemma one : C.t 1 = 0 := (C.ker one_ne_zero).mpr ⟨0, (zpow_zero _).symm⟩

lemma pow {u : Ω} (hu : u ≠ 0) (n : ℕ) : C.t (u^n) = n • C.t u := by
  induction n with
  | zero => rw [pow_zero, C.one, zero_smul]
  | succ n ih => rw [pow_succ, C.mul (pow_ne_zero _ hu) hu, ih, succ_nsmul]

lemma div {u v : Ω} (hu : u ≠ 0) (hv : v ≠ 0) : C.t (u/v) = C.t u - C.t v :=
  eq_sub_iff_add_eq.mpr (by rw [← C.mul (div_ne_zero hu hv) hv, div_mul_cancel₀ _ hv])

lemma div_iff {u v : Ω} (hu : u ≠ 0) (hv : v ≠ 0) :
    C.t u = C.t v ↔ ∃ n : ℤ, u/v = C.q^n := by
  rw [← C.ker (div_ne_zero hu hv), C.div hu hv, sub_eq_zero]

lemma inj {u v : Ω} (hu : u ≠ 0) (e : ‖v‖ = ‖u‖) (h : C.t u = C.t v) : u = v := by
  have hv := norm_ne_zero_iff.mp (e.trans_ne (norm_ne_zero_iff.mpr hu))
  obtain ⟨n,hn⟩ := (C.div_iff hu hv).mp h
  have hne : ‖C.q‖ ^ n = ‖C.q‖ ^ (0:ℤ) := by
    rw [← norm_zpow, ← hn, norm_div, e, div_self (norm_ne_zero_iff.mpr hu), zpow_zero]
  have : n = 0 := (zpow_right_strictAnti₀ (norm_pos_iff.mpr C.q_ne) C.small).injective hne
  exact (div_eq_one_iff_eq hv).mp (by rwa [this, zpow_zero] at hn)

variable {Q : AlgebraicClosure ℚ_[p]}

private lemma aux {K : Type} [NormedField K] [CompleteSpace K] {Q : K} (hq : ‖Q‖ < 1) (u : K) :
    ∃ z, HasProd (fun n : ℕ => 1 - Q^n * u) z ∧ ((∀ n : ℕ, Q^n * u ≠ 1) → z ≠ 0) := by
  have s : Summable (fun n : ℕ => ‖-(Q^n * u)‖) := by
    simpa using (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right ‖u‖
  simp only [sub_eq_add_neg]
  exact ⟨_, (multipliable_one_add_of_summable s).hasProd, fun h =>
    tprod_one_add_ne_zero_of_summable (fun n => by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (h n).symm) s⟩

private lemma auxΩ (hq : ‖Q‖ < 1) (u : Ω) :
    ∃ z, HasProd (fun n : ℕ => 1 - Q^n * u) z ∧ ((∀ n : ℕ, Q^n * u ≠ 1) → z ≠ 0) := by
  let L := IntermediateField.adjoin ℚ_[p] ({Q,u} : Set Ω)
  have : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin
    fun _ _ => Algebra.IsIntegral.isIntegral _
  let Q' : L := ⟨Q, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let u' : L := ⟨u, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have : CompleteSpace L := FiniteDimensional.complete ℚ_[p] _
  obtain ⟨z,hz,hn⟩ := aux (Q := Q') hq u'
  exact ⟨z, hz.map L.val continuous_subtype_val, fun h => (map_ne_zero L.val).mpr <|
    hn fun n e => h n (congrArg L.val e)⟩

lemma hasProd (hq : ‖Q‖ < 1) (u : Ω) :
    HasProd (fun n : ℕ => 1 - Q^n * u) (veil Q u) := by
  obtain ⟨_,hz,_⟩ := auxΩ hq u
  exact hz.multipliable.hasProd

lemma veil_eq_zero (hq : ‖Q‖ < 1) (u : Ω) :
    veil Q u = 0 ↔ ∃ n : ℕ, Q^n * u = 1 := by
  constructor
  · obtain ⟨z,hz,h⟩ := auxΩ hq u
    rw [veil,hz.tprod_eq]
    exact fun e => by_contra fun hh => h (fun n e => hh ⟨n,e⟩) e
  · rintro ⟨n,h⟩
    exact tprod_of_exists_eq_zero ⟨n, sub_eq_zero.mpr h.symm⟩

lemma fan_eq_zero (hq : ‖Q‖ < 1) (hq0 : Q ≠ 0) {u : Ω} (hu : u ≠ 0) :
    fan Q u = 0 ↔ ∃ n : ℤ, u = Q^n := by
  rw [fan,mul_eq_zero,veil_eq_zero hq,veil_eq_zero hq]
  constructor
  · rintro (⟨n,e⟩|⟨n,e⟩)
    · exact ⟨-n,by rw [zpow_neg,zpow_natCast]; exact (inv_eq_of_mul_eq_one_right e).symm⟩
    · rw [← mul_assoc, ← pow_succ, ← div_eq_mul_inv, div_eq_one_iff_eq hu] at e
      exact ⟨((n+1:ℕ) : ℤ), by rw [zpow_natCast,e]⟩
  · rintro ⟨n,rfl⟩
    cases n with
    | negSucc n => exact Or.inl ⟨n+1, by rw [zpow_negSucc,mul_inv_cancel₀]; exact pow_ne_zero _ hq0⟩
    | ofNat n =>
      cases n with
      | zero => exact Or.inl ⟨0, by simp⟩
      | succ n =>
        exact Or.inr ⟨n, by
          rw [← mul_assoc, ← pow_succ]
          rw [← zpow_natCast]
          exact mul_inv_cancel₀ hu⟩

end Capstan
end EC
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
