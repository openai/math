module

public import OAI.NumberTheory.Langlands.Fock.Generate
public import OAI.NumberTheory.Langlands.AbelRat

/-!
# A generating family with enough arrows
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {C D E B : Ac.{0}} {S T R : Type}

structure Basis (g : S → C) (edge : ∀ {s t}, Mor (g s) (g t) → Prop) : Prop where
  gen : Generates g
  span : ∀ {s t} {B : Ac.{0}} [QLinear B] {X Y : B} {f g' : Mor (g s) (g t) → Mor X Y},
    (∀ a b, f (a + b) = f a + f b) → (∀ a b, g' (a + b) = g' a + g' b) →
    (∀ a, edge a → f a = g' a) → ∀ a, f a = g' a

namespace Basis

variable {g : S → C} {h : T → D} {k : R → E}
    {e : ∀ {s t}, Mor (g s) (g t) → Prop} {d : ∀ {s t}, Mor (h s) (h t) → Prop}
    {l : ∀ {s t}, Mor (k s) (k t) → Prop} (bg : Basis g e) (bh : Basis h d) (bk : Basis k l)

lemma of_scalar [QLinear C] (gen : Generates g)
    (many : ∀ {s t} (a : Mor (g s) (g t)), a ≠ 0 → ∃ q : ℚ, ∃ b, e b ∧ a = q • b) :
    Basis g e where
  gen := gen
  span := by
    intro s t B _ X Y f g' hf hg he a
    let F := AddMonoidHom.mk' f hf
    let G := AddMonoidHom.mk' g' hg
    change F a = G a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    obtain ⟨q, b, eb, rfl⟩ := many a ha
    rw [map_rat_smul, map_rat_smul]
    exact congrArg (q • ·) (he b eb)

variable [QLinear B]

include bg

lemma lift (F G : AF C B) (i : ∀ s, IsoA (F (g s)) (G (g s)))
    (nat : ∀ {s t} {a : Mor (g s) (g t)}, e a →
      F.map a ≫ₐ (i t).hom = (i s).hom ≫ₐ G.map a) :
    ∃ a : AI F G, ∀ s, a.app (g s) = i s := by
  apply bg.gen.lift
  intro s t
  refine bg.span ?_ ?_ (fun a => nat)
  · intro u v; rw [F.map_add, Mor.add_seq]
  · intro u v; rw [G.map_add, Mor.seq_add]

include bh

lemma lift2 (F G : BiAF C D B) (i : ∀ x y, IsoA (F (g x) (h y)) (G (g x) (h y)))
    (nat : ∀ {x x' y y' a b}, e a → d b →
      F.map a b ≫ₐ (i x' y').hom = (i x y).hom ≫ₐ G.map a b) :
    ∃ u : BiAI F G, ∀ x y, u.app (g x) (h y) = i x y := by
  refine bg.gen.lift2 F G i ?_ bh.gen
  intro x x' y y' a
  apply bh.span
  · intro u v; rw [F.map_add, Mor.add_seq]
  · intro u v; rw [G.map_add, Mor.seq_add]
  intro b eb
  revert a
  apply bg.span
  · intro u v; rw [F.add_map, Mor.add_seq]
  · intro u v; rw [G.add_map, Mor.seq_add]
  intro a ea
  exact nat ea eb

include bk

lemma lift3 (F G : AF.Triple C D E B)
    (i : ∀ x y z, IsoA (F.obj (g x) (h y) (k z)) (G.obj (g x) (h y) (k z)))
    (nat : ∀ {x x' y y' z z' a b c}, e a → d b → l c →
      F.map a b c ≫ₐ (i x' y' z').hom = (i x y z).hom ≫ₐ G.map a b c) :
    ∃ j : ∀ X Y Z, IsoA (F.obj X Y Z) (G.obj X Y Z),
      (∀ x y z, j (g x) (h y) (k z) = i x y z) ∧
      ∀ {X X' Y Y' Z Z'} (a : Mor X X') (b : Mor Y Y') (c : Mor Z Z'),
        F.map a b c ≫ₐ (j X' Y' Z').hom = (j X Y Z).hom ≫ₐ G.map a b c := by
  refine bg.gen.lift3 F G i ?_ bh.gen bk.gen
  intro x x' y y' z z' a b
  apply bk.span
  · intro u v; rw [F.add3, Mor.add_seq]
  · intro u v; rw [G.add3, Mor.seq_add]
  intro c ec
  revert b
  apply bh.span
  · intro u v; rw [F.add2, Mor.add_seq]
  · intro u v; rw [G.add2, Mor.seq_add]
  intro b eb
  revert a
  apply bg.span
  · intro u v; rw [F.add1, Mor.add_seq]
  · intro u v; rw [G.add1, Mor.seq_add]
  intro a ea
  exact nat ea eb ec

end Basis
end OAI.NumberTheory.Langlands.Fock
