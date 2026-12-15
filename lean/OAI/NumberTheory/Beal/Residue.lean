/-
For the free module construction, compare Mathlib.LinearAlgebra.FreeModule.ModN.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Data.ZMod.Basic

public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField

/-- Ring of integers modulo a rational integer (also defined for `n = 0`). -/
def ModO (K : Type*) [Field K] (n : ℕ) := 𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}
deriving CommRing

variable {K : Type*} [Field K] {n : ℕ}

/-- Reduction modulo a rational integer. -/
def modO (n : ℕ) : 𝓞 K →+* ModO K n := Ideal.Quotient.mk _

theorem modO_surjective : Function.Surjective (modO (K := K) n) := Ideal.Quotient.mk_surjective

theorem modO_eq_zero {x : 𝓞 K} : modO n x = 0 ↔ (n : 𝓞 K) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

@[simp] theorem ModO.cast_self (n : ℕ) : (n : ModO K n) = 0 := by
  rw [← map_natCast (modO n), modO_eq_zero]

namespace ModO

@[simp] theorem smul_self (x : ModO K n) : n • x = 0 := by simp [nsmul_eq_mul]

/-- A homomorphism from the ring of integers into a group killed by `n` descends modulo `n`. -/
def liftAdd {G : Type*} [AddGroup G] (f : 𝓞 K →+ G) (h : ∀ x : G, n • x = 0) :
    ModO K n →+ G :=
  (modO n).toAddMonoidHom.liftOfSurjective modO_surjective ⟨f, by
    intro x hx
    obtain ⟨y, rfl⟩ := modO_eq_zero.mp hx
    rw [← nsmul_eq_mul, AddMonoidHom.mem_ker, map_nsmul, h]⟩

@[simp] theorem liftAdd_modO {G : Type*} [AddGroup G] (f : 𝓞 K →+ G)
    (h : ∀ x : G, n • x = 0) (x : 𝓞 K) :
    liftAdd f h (modO n x) = f x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- A ring homomorphism from the ring of integers to a ring where `n = 0` descends modulo `n`. -/
def lift {R : Type*} [Ring R] (f : 𝓞 K →+* R) (h : (n : R) = 0) :
    ModO K n →+* R :=
  Ideal.Quotient.lift _ f fun _ hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, h, zero_mul]

@[simp] theorem lift_modO {R : Type*} [Ring R] (f : 𝓞 K →+* R)
    (h : (n : R) = 0) (x : 𝓞 K) :
    lift f h (modO n x) = f x := Eq.refl _

variable {ι : Type*} [Finite ι]

private def coords (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) : ModO K n →+ (ι → ZMod n) :=
  liftAdd (AddMonoidHom.pi fun i => (Int.castAddHom _).comp (b.coord i).toAddMonoidHom)
    (fun _ => funext fun _ => by simp [nsmul_eq_mul])

private theorem coords_modO (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) (x : 𝓞 K) (i : ι) :
    coords b n (modO n x) i = b.equivFun x i := by
  rw [coords, liftAdd_modO]
  rfl

/-- Coordinate decomposition of `ModO`. -/
def equiv (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) : ModO K n ≃+ (ι → ZMod n) :=
  AddEquiv.ofBijective (coords b n) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x h
      obtain ⟨x, rfl⟩ := modO_surjective x
      have hd (i : ι) : (n : ℤ) ∣ b.equivFun x i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [← coords_modO, h]; rfl)
      choose y hy using hd
      rw [modO_eq_zero]
      refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
      rw [← nsmul_eq_mul, map_nsmul, b.equivFun.apply_symm_apply]
      exact funext fun i => by simp [hy]
    · intro z
      refine ⟨modO n (b.equivFun.symm fun i => ZMod.cast (z i)), ?_⟩
      funext i
      rw [coords_modO, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast])

@[simp] theorem equiv_modO (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) (x : 𝓞 K) (i : ι) :
    equiv b n (modO n x) i = b.equivFun x i :=
  coords_modO ..

instance [NumberField K] [NeZero n] : Finite (ModO K n) :=
  Finite.of_equiv _ (equiv (RingOfIntegers.basis K) n).symm.toEquiv

theorem card (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Nat.card (ModO K n) = n ^ Module.finrank ℚ K := by
  rw [Nat.card_congr (equiv (RingOfIntegers.basis K) n).toEquiv, Nat.card_fun,
    Nat.card_zmod, ← RingOfIntegers.rank, Module.finrank_eq_card_basis (RingOfIntegers.basis K),
    Nat.card_eq_fintype_card]

/-- Explicit representatives in an integral basis (mainly used for positive `n`). -/
def rep (b : Module.Basis ι ℤ (𝓞 K)) (x : ModO K n) : 𝓞 K :=
  b.equivFun.symm fun i => ZMod.cast (equiv b n x i)

@[simp] theorem modO_rep (b : Module.Basis ι ℤ (𝓞 K)) (x : ModO K n) :
    modO n (rep b x) = x :=
  (equiv b n).injective (funext fun i => by
    rw [equiv_modO, rep, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast])

theorem rep_bound (b : Module.Basis ι ℤ (𝓞 K)) [NeZero n] (x : ModO K n) (i : ι) :
    b.equivFun (rep b x) i ∈ Set.Ico 0 (n : ℤ) := by
  rw [rep, b.equivFun.apply_symm_apply, ZMod.cast_eq_val]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

end ModO
end OAI.NumberTheory.Beal
