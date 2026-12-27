module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseDerived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.AddLES.Bockstein

/-!
# Reduction modulo p
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

namespace LES

variable {X : Land} {A B : Box X} {p : Nat.Primes} {i j : ℤ} {g : A ⟶ B} {h : B ⟶ A}
  (s : LES (p.val • 𝟙 A) g h) (dg : Deg i g) (dh : Deg j h)

include s dg dh

open AddMonoidHomClass

theorem mod_add (x) :
    AddLES (nsmulAddMonoidHom p.val)
      (toAddMonoidHom (Hmap g x)) (toAddMonoidHom (Hmap h x)) := by
  have e : nsmulAddMonoidHom p.val = toAddMonoidHom (Hmap (p.val • 𝟙 A) x) := by
    rw [map_nsmul, Hmap_id]
    rfl
  rw [e]
  exact ⟨s.left.hmap dh x, s.middle.hmap ((deg_id A).nsmul _) x, s.right.hmap dg x⟩

theorem mod_cofin_iff (a : Primary p A) (x) :
    Cofin p (A.stalk x).H ↔ Finite (B.stalk x).H :=
  (s.mod_add dg dh x).cofin_iff (a x)

private theorem mod_lisse_pull (a : Primary p A) {Y : Land} (f : Y ⟶ X)
    (b : (pull f B).Lisse) : (pull f A).Lisse := by
  refine lisse_iff.mpr fun x y t => ?_
  rw [← pull_H, ← fly_map]
  exact (s.mod_add dg dh _).bijective_bockstein (s.mod_add dg dh _)
    (A.H.fly (t.map f)).toAddMonoidHom (B.H.fly (t.map f)).toAddMonoidHom
    ((Hmap g).fly _) ((Hmap h).fly _) (a _) (a _)
    (by rw [fly_map]; exact b.lives_H t)

theorem mod_lisse_iff (a : Primary p A) : A.Lisse ↔ B.Lisse :=
  ⟨fun l => s.rotate.lisse dg dh ((deg_id A).nsmul _) l l, mod_lisse_pull s dg dh a (𝟙 _)⟩

theorem mod_strat_iff (a : Primary p A) : A.StratLisse ↔ B.StratLisse :=
  ⟨fun l => s.rotate.strat dg dh ((deg_id A).nsmul _) l l,
    fun l => l.imp fun _ => mod_lisse_pull s dg dh a⟩

theorem mod_adic_iff' (a : Primary p A) :
    Adic p A ↔ (∀ x, Finite (B.stalk x).H) ∧ B.StratLisse := by
  rw [← s.mod_strat_iff dg dh a]
  simp only [← s.mod_cofin_iff dg dh a]
  exact ⟨fun u => ⟨u.cofin, u.strat⟩, fun u => ⟨u.1, u.2⟩⟩

end LES

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
