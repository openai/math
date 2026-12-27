module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Cure.Display

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open CategoryTheory Limits
open BSDSpec Laurent Ports

variable {P : Plaza} {L : Alphabet P} {B : Board L ℝ}

open Preadditive

private lemma divided_cancel {A D : B.C} (p : Nat.Primes) (n : ℕ) (f : A ⟶ D) :
    (p : ℕ)^n • B.draw.map ((((p : ℕ) : ℝ)^n)⁻¹ • f) = B.draw.map f := by
  rw [← Functor.map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow,
    smul_smul, mul_inv_cancel₀, one_smul]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)

private lemma arch_cancel (X : Grain B) (p : Nat.Primes) (n : ℕ) {Z : P.Δ}
    (f g : Z ⟶ B.draw.obj X.arch)
    (h : (p : ℕ)^n • f = (p : ℕ)^n • g) : f = g := by
  have e := congrArg (· ≫ B.draw.map ((((p : ℕ) : ℝ)^n)⁻¹ • 𝟙 X.arch)) h
  simpa only [nsmul_comp, ← comp_nsmul, divided_cancel, B.draw.map_id, Category.comp_id] using e

private lemma disc_cancel (X : Grain B) (p : Nat.Primes) (n : ℕ) :
    Mono ((p : ℕ)^n • 𝟙 X.disc) where
  right_cancellation f g h := by
    rw [comp_nsmul, comp_nsmul, Category.comp_id, Category.comp_id] at h
    rw [← cancel_mono X.incl]
    apply arch_cancel X p n
    rw [← nsmul_comp, ← nsmul_comp, h]

private lemma reduce_zero (X : Grain B) (p : Nat.Primes) (n : ℕ) :
    (p : ℕ)^n • X.reduce p n = 0 :=
  (X.modulus ..).mpr ⟨𝟙 _, Category.comp_id _⟩

/-- Forward map mod p^m → mod p^n given by p^(n−m), injective. -/
lemma exists_cut_mono (X : Grain B) (p : Nat.Primes) {m n : ℕ} (h : m ≤ n) :
    ∃ f : X.red p m ⟶ X.red p n, Mono f ∧ X.cut p h ≫ f = ((p : ℕ)^(n-m)) • 𝟙 _ := by
  have split : (p : ℕ)^m * (p : ℕ)^(n-m) = (p : ℕ)^n := by
    rw [← pow_add, Nat.add_sub_of_le h]
  obtain ⟨f, hf⟩ := (X.modulus p m ((p : ℕ)^(n-m) • X.reduce p n)).mp (by
    rw [← mul_smul, split, reduce_zero])
  refine ⟨f, ?_, ?_⟩
  · -- Extend the m-th reduction along multiplication by p^(n−m).
    let t := (p : ℕ)^(n-m) • 𝟙 X.disc
    have : Mono t := disc_cancel ..
    have eq := pushout.condition (f := t) (g := X.reduce p m)
    dsimp [t] at eq
    rw [nsmul_comp, Category.id_comp] at eq
    obtain ⟨g, hg⟩ := (X.modulus p n (pushout.inl t (X.reduce p m))).mp (by
      rw [← split, mul_smul, eq, ← nsmul_comp, reduce_zero, zero_comp])
    apply mono_of_mono_fac (f := g) (h := pushout.inr t (X.reduce p m))
    rw [← cancel_epi (X.reduce p m), ← Category.assoc, hf, nsmul_comp, hg, eq]
  · rw [← cancel_epi (X.reduce p n), ← Category.assoc, X.reduce_cut, hf,
      comp_nsmul, Category.comp_id]

/-- Divide out content detected in a finite reduction. -/
lemma divisible {U W : Grain B} (f : U.Map W) (p : Nat.Primes) (n : ℕ) (h : f.red p n = 0) :
    ∃ g : U.Map W, g.arch = (((p : ℕ) : ℝ)^n)⁻¹ • f.arch ∧
      ∀ q m, (p : ℕ)^n • g.red q m = f.red q m := by
  let t := (p : ℕ)^n • 𝟙 W.disc
  have : Mono t := disc_cancel ..
  have ker : f.disc ≫ cokernel.π t = 0 := by
    obtain ⟨u, hu⟩ := (W.modulus p n (cokernel.π t)).mp (by
      simpa only [t, nsmul_comp, Category.id_comp] using cokernel.condition t)
    rw [← hu, ← Category.assoc, f.natural, h, comp_zero, zero_comp]
  let d := Abelian.monoLift t f.disc ker
  have e : (p : ℕ)^n • d = f.disc := by
    simpa only [t, comp_nsmul, Category.comp_id] using Abelian.monoLift_comp t f.disc ker
  obtain ⟨g, gd, ga⟩ := Spec.Cure.map_of_square d ((((p : ℕ) : ℝ)^n)⁻¹ • f.arch) (by
    apply arch_cancel W p n
    rw [← nsmul_comp, e, ← comp_nsmul U.incl, divided_cancel, f.square])
  refine ⟨g, ga, fun q m => ?_⟩
  rw [← cancel_epi (U.reduce q m), comp_nsmul, ← g.natural, ← f.natural, gd,
    ← nsmul_comp, e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
