module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatRed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.CoeffMod

/-!
# Coefficient reduction is flat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive SharedCat.Adic

lemma isReduction_cast {m n : ℕ} (h : m ∣ n) : IsReduction m (cast h) :=
  ⟨inferInstance, (seq_exact h).pair⟩

lemma flatRed_cast {m n : ℕ} (h : m ∣ n) (k : ℕ) (he : n = k * m) (hk : k ≠ 0)
    (hm : m ≠ 0) : FlatRed m k (cast h) := by
  subst n
  refine ⟨isReduction_cast _, times k m, cast_times k m, mono_times hk m, ?_⟩
  have e : ExactPair (times k m) (cast (dvd_mul_right k m)) := (block_exact k m).pair
  obtain ⟨f, hf, fac⟩ : ∃ f : cyc k ⟶ cyc (k*m), Mono f ∧ cast (dvd_mul_right k m) ≫ f = m • 𝟙 _ := by
    suffices aux : ∀ z : ℕ, z = m*k → ∀ d : k ∣ z,
        ∃ f : cyc k ⟶ cyc z, Mono f ∧ cast d ≫ f = m • 𝟙 _ from aux _ (mul_comm _ _) _
    rintro _ rfl _
    exact ⟨times m k, mono_times hm k, cast_times m k⟩
  rwa [← fac, exactPair_comp_mono_iff]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod
