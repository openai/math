module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.CoeffMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTower

/-!
# Coefficient tower
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory Opposite SharedCat.Adic P3

/-- Standard precision tower used for evaluation. -/
@[expose] def powerTower (p : Nat.Primes) : ℕᵒᵖ ⥤ ModuleCat ℤ where
  obj n := CoeffMod.cyc (p.val ^ n.unop)
  map f := CoeffMod.cast (pow_dvd_pow _ (leOfHom f.unop))
  map_id _ := CoeffMod.cast_rfl _
  map_comp _ _ := (CoeffMod.cast_cast _ _).symm

instance (p : Nat.Primes) (i : ℕᵒᵖ) : Finite ((powerTower p).obj i) := by
  change Finite (ZMod (p.val ^ i.unop))
  let : NeZero p.val := ⟨p.prop.ne_zero⟩
  infer_instance

private lemma flatAux (k m n : ℕ) (h : n = k * m) (hk : k ≠ 0)
    (h₁ : m ∣ n) (h₂ : k ∣ n) :
    ∃ f, CoeffMod.cast h₁ ≫ f = k • 𝟙 _ ∧
      ∃ w, (ShortComplex.mk f (CoeffMod.cast h₂) w).ShortExact := by
  subst n
  refine ⟨_, CoeffMod.cast_times _ _, (CoeffMod.block k m).zero, ?_⟩
  exact ShortComplex.ShortExact.mk' (CoeffMod.block_exact k m) (CoeffMod.mono_times hk m)
    (inferInstanceAs (Epi (CoeffMod.cast h₂)))

lemma powerTower_flat (p : Nat.Primes) : FlatTower p.val (powerTower p) := by
  intro i j
  exact flatAux (p.val ^ j) (p.val ^ i) (p.val ^ (i+j))
    (by rw [pow_add, mul_comm]) (pow_ne_zero _ p.prop.ne_zero)
    (pow_dvd_pow _ (Nat.le_add_right ..)) (pow_dvd_pow _ (Nat.le_add_left ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
