module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Warm

/-!
# Inheriting good places on markings
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking

variable {Y : Primary} (m : Marking Y)

lemma warm : Coeff.Warm m.π.hom := by
  constructor
  · intro q; exact ⟨_, (m.input q).phi, (m.input q).period_proj⟩
  · intro q ℓ hne
    refine ⟨_, ?_, (m.input q).fixed ℓ hne⟩
    funext i
    obtain ⟨⟩ := i
    exact ((m.input q).proj ℓ hne).trans (by rw [Pi.single_eq_same])

lemma goodAt {p} (h : Y.obj.GoodAt p) : m.E.obj.GoodAt p :=
  m.warm.goodAt m.splitting h

lemma entry {S} (hy : Entry S Y) : Entry S m.E :=
  fun p hp => m.goodAt (hy p hp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking
