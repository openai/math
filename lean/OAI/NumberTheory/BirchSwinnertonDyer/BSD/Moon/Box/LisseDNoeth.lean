module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Noeth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LES.Mod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethDNoeth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.NoethPrimary

/-!
# Adic and derived noetherianity
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

variable {p : Nat.Primes} {X : Land} {A : Box X}

theorem dNoeth_iff :
    DNoeth A ↔ (∀ x, Module.Finite ℤ (A.stalk x).H) ∧ StratLisse A := by
  unfold DNoeth StratLisse
  simp only [lisse_iff, ← pull_H]
  exact noeth_iff

theorem DNoeth.strat (h : DNoeth A) : StratLisse A := (dNoeth_iff.mp h).2

theorem dNoeth_iff_finite (a : Primary p A) :
    DNoeth A ↔ (∀ x, Finite (A.stalk x).H) ∧ StratLisse A := by
  refine ⟨fun h => ⟨h.noeth.finite a, h.strat⟩, ?_⟩
  rintro ⟨f, s⟩
  exact dNoeth_iff.mpr ⟨fun x => have := f x; inferInstance, s⟩

theorem DNoeth.adic (h : DNoeth A) (a : Primary p A) : Adic p A :=
  ⟨fun x => have := h.noeth.finite a x; Cofin.of_finite (a x), h.strat⟩

/-- **Adicity by reduction mod p**. -/
theorem LES.mod_adic_iff {B : Box X} {i j : ℤ} {g : A ⟶ B} {h : B ⟶ A}
    (s : LES (p.val • 𝟙 A) g h) (dg : Deg i g) (dh : Deg j h) (a : Primary p A) :
    Adic p A ↔ DNoeth B := by
  have b : Primary p B := fun x => primary.of_exact (s.mod_add dg dh x).right (a x) (a x)
  rw [dNoeth_iff_finite b, s.mod_adic_iff' dg dh a]

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
