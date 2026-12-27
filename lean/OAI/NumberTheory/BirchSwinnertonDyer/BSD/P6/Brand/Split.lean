module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Level
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Split a specialization into Dirichlet characters
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Common PowerSeries

@[expose] def discLevel (m : Finset Nat.Primes) := ∏ q ∈ m, q.val
instance (m) : NeZero (discLevel m) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => q.prop.ne_zero)⟩

variable {p : Nat.Primes} (τ : Branch p) (m : Finset Nat.Primes)
variable {R : Type*} [CommRing R] (f : A p m →+* R)

lemma dvd_discLevel : p.val ∣ discLevel m ↔ p ∈ m := by
  have h (q : Nat.Primes) : p.val ∣ q.val ↔ p = q :=
    (Nat.prime_dvd_prime_iff_eq p.prop q.prop).trans Subtype.ext_iff.symm
  simp [discLevel, p.prop.prime.dvd_finsetProd_iff, h]

lemma via_cycMod {n : ℕ} [NeZero n] (x : GalAbs ℚ →* Rˣ)
    (h : ∀ g, cycMod ℚ n g = 1 → x g = 1) :
    ∃ ψ : DirichletCharacter R n, ∀ g, (x g).val = ψ (cycMod ℚ n g).val := by
  let v := (cycMod ℚ n).liftOfSurjective (cycMod_surjective n) ⟨x, fun _ => h _⟩
  refine ⟨MulChar.ofUnitHom v, fun g => ?_⟩
  have e : v (cycMod ℚ n g) = x g := by
    unfold v MonoidHom.liftOfSurjective
    rw [MonoidHom.liftOfRightInverse_comp_apply]
  simp [e]

lemma ker_conductor {n : ℕ} [NeZero n] (χ : DirichletCharacter R n)
    {k : ℕ} [NeZero k] (d : χ.FactorsThrough k)
    {g} (hg : cycMod ℚ k g = 1) :
    χ (cycMod ℚ n g).val = 1 := by
  conv_lhs => rw [d.eq_changeLevel, DirichletCharacter.changeLevel_eq_cast_of_dvd]
  change d.χ₀ (ZMod.castHom d.dvd (ZMod k) (cycMod ℚ n g).val) = _
  rw [← cycMod_cast,hg,Units.val_one,map_one]

lemma gal_primitive (φ : Λ p →+* R) {j} (hj : 0 < j)
    (k : IsPrimitiveRoot (φ (1+X)) (p.val ^ j)) :
    ∃ χ : DirichletCharacter R (p.val ^ (rad p+j)), χ.IsPrimitive ∧
      ∀ g, φ (gal τ g).val = χ (cycMod ℚ _ g).val := by
  let F := φ.comp (trim p ∅)
  have k' : IsPrimitiveRoot (F (scalar p ∅ (1+X))) (p.val ^ j) := by
    simpa [F] using k
  let n := p.val ^ (rad p+j)
  have d : level p ∅ (rad p+j) ∣ n := by simp [level,n]
  obtain ⟨χ,e⟩ := via_cycMod (n:=n) ((Units.map F.toMonoidHom).comp (galAux τ ∅))
    (fun _ hg => Units.ext (level_ker τ ∅ F k'.pow_eq_one d hg))
  change ∀ g, F (galAux τ ∅ g).val = _ at e
  refine ⟨χ, ?_, fun g => ?_⟩
  · let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact Nat.dvd_antisymm χ.conductor_dvd_level (sharp τ ∅ F hj k' _ (fun g hg =>
      (e g).trans (ker_conductor χ χ.factorsThrough_conductor hg)))
  · simpa only [F,RingHom.comp_apply,trim_galAux] using e g

lemma tips_dir :
    ∃ ψ : DirichletCharacter R (discLevel m), ∀ g,
      f (blade p m (tips p m g)).val = ψ (cycMod ℚ _ g).val := by
  let x := (Units.map f.toMonoidHom).comp (blade p m)
  refine via_cycMod (x.comp (tips p m)) (fun g hg => ?_)
  have t : tips p m g = 1 := by
    funext q
    rw [tips_apply,tip_apply,
      cycMod_one_of_dvd ((dvd_discLevel m).mpr q.property) hg,map_one]
    rfl
  rw [MonoidHom.comp_apply,t,map_one]

lemma split {j} (hj : 0 < j)
    (k : IsPrimitiveRoot (f (scalar p m (1+X))) (p.val ^ j)) :
    ∃ χ : DirichletCharacter R (p.val ^ (rad p+j)), χ.IsPrimitive ∧
      ∃ ψ : DirichletCharacter R (discLevel m), ∀ g,
        f (galAux τ m g).val = ψ (cycMod ℚ _ g).val * χ (cycMod ℚ _ g).val := by
  obtain ⟨χ,pr,e⟩ := gal_primitive τ (f.comp (scalar p m)) hj k
  obtain ⟨ψ,t⟩ := tips_dir m f
  exact ⟨χ,pr,ψ, fun g => by rw [val_galAux,map_mul,mul_comm, t, ← e]; rfl⟩

lemma split_frob {j} (hj : 0 < j)
    (k : IsPrimitiveRoot (f (scalar p m (1+X))) (p.val ^ j)) :
    ∃ χ : DirichletCharacter R (p.val ^ (rad p+j)), χ.IsPrimitive ∧
      ∃ ψ : DirichletCharacter R (discLevel m),
        ∀ q : Nat.Primes, q ≠ p → q ∉ m →
          f (galAux τ m (ratPlace q).arithFrob).val = ψ q.val * χ q.val := by
  obtain ⟨χ,pr,ψ,e⟩ := split τ m f hj k
  refine ⟨χ,pr,ψ,fun q ne out => ?_⟩
  have d : ¬ q.val ∣ p.val ^ (rad p+j) := fun h =>
    ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp (q.prop.dvd_of_dvd_pow h)))
  rw [e,cycMod_arithFrob (ratPlace q) ((dvd_discLevel m).not.mpr out),
    cycMod_arithFrob (ratPlace q) d]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
