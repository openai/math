module

public import OAI.NumberTheory.Langlands.Fock.Half
public import OAI.NumberTheory.Langlands.Fock.Generate

/-!
# Detecting coherence on generators
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {C D E : Ac.{0}}

/-- Family of probes. -/
structure Probes (X : C) where
  tag : Type
  obj : tag → C
  arrow : ∀ t, Mor (obj t) X
  epi : ∀ {B : Ac.{0}} (F : AF C B) {Y} {a b : Mor (F X) Y},
    (∀ t, F.map (arrow t) ≫ₐ a = F.map (arrow t) ≫ₐ b) → a = b

variable {X : C} {Y : D}

lemma Probes.test (p : Probes X) {Z} {a b : Mor X Z}
    (e : ∀ t, p.arrow t ≫ₐ a = p.arrow t ≫ₐ b) : a = b :=
  p.epi (.id C) e

def Probes.self (X : C) : Probes X :=
  ⟨Unit, fun _ => X, fun _ => aid _, fun _ _ _ _ h => by simpa using h ()⟩

def Generates.probes {S : Type} {g : S → C} (gen : Generates g) (X : C) : Probes X :=
  ⟨(s : S) × Mor (g s) X, fun s => g s.1, fun s => s.2,
    fun F _ _ _ h => gen.test F (fun f => h ⟨_, f⟩)⟩

def Probes.mul (m : BiAF C D E) (p : Probes X) (q : Probes Y) : Probes (m X Y) where
  tag := p.tag × q.tag
  obj t := m (p.obj t.1) (q.obj t.2)
  arrow t := m.map (p.arrow t.1) (q.arrow t.2)
  epi := by
    intro B F Z a b h
    refine p.epi ((m.right Y).seq F) (fun t => ?_)
    refine q.epi ((m.left (p.obj t)).seq F) (fun u => ?_)
    change F.map (m.map (aid _) (q.arrow u)) ≫ₐ F.map (m.map (p.arrow t) (aid _)) ≫ₐ a =
      F.map (m.map (aid _) (q.arrow u)) ≫ₐ F.map (m.map (p.arrow t) (aid _)) ≫ₐ b
    rw [← Mor.seq_assoc, ← Mor.seq_assoc _ _ b, ← F.map_seq, ← m.map_seq, Mor.aid_seq, Mor.seq_aid]
    exact h (t,u)

section

variable {X X' Y Y' Z Z' : C}

def Tiles (f : Mor X X') (g : Mor Y Y') (u : Mor X Y) (u' : Mor X' Y') : Prop :=
  f ≫ₐ u' = u ≫ₐ g

namespace Tiles

variable {f : Mor X X'} {g : Mor Y Y'} {k : Mor Z Z'} {u : Mor X Y} {u' : Mor X' Y'}

lemma id (f : Mor X X') : Tiles f f (aid _) (aid _) := by simp [Tiles]

lemma seq {v : Mor Y Z} {v' : Mor Y' Z'} (h : Tiles f g u u') (i : Tiles g k v v') :
    Tiles f k (u ≫ₐ v) (u' ≫ₐ v') := by
  unfold Tiles at *
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, i, Mor.seq_assoc]

lemma mul {V V' W W' : D} {a : Mor V V'} {b : Mor W W'} {c : Mor V W} {c' : Mor V' W'}
    (m : BiAF C D E) (h : Tiles f g u u') (i : Tiles a b c c') :
    Tiles (m.map f a) (m.map g b) (m.map u c) (m.map u' c') := by
  unfold Tiles at *
  rw [← m.map_seq, h, i, m.map_seq]

lemma test {v v'} (h : Tiles f g u u') (i : Tiles f g v v') (e : u = v) :
    f ≫ₐ u' = f ≫ₐ v' :=
  h.trans ((congrArg (· ≫ₐ g) e).trans i.symm)

end Tiles

end

namespace Half

open Tiles

variable {m : BiAF C C C} {o : C} (d : Half m o)

private lemma a {X X' Y Y' Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    Tiles (m.map (m.map f g) h) (m.map f (m.map g h)) (d.A _ _ _).hom (d.A _ _ _).hom :=
  d.an f g h

private lemma b {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    Tiles (m.map f g) (m.map g f) (d.B _ _).hom (d.B _ _).hom :=
  d.bn f g

lemma detect {S : Type} {g : S → C} (gen : Generates g)
    (p : ∀ w x y z, d.Pent (g w) (g x) (g y) (g z))
    (h : ∀ x y z, d.Hex (g x) (g y) (g z))
    (s : ∀ x y, d.Symm (g x) (g y)) : d.Full where
  pent W X Y Z := by
    apply Probes.test (.mul m (.mul m (.mul m (gen.probes W) (gen.probes X)) (gen.probes Y))
      (gen.probes Z))
    rintro ⟨⟨⟨⟨w,i⟩, ⟨x,j⟩⟩, ⟨y,k⟩⟩, ⟨z,l⟩⟩
    exact Tiles.test
      ((mul m (d.a i j k) (.id l)).seq ((d.a i _ l).seq (mul m (.id i) (d.a j k l))))
      ((d.a _ k l).seq (d.a i j _)) (p ..)
  hex X Y Z := by
    apply Probes.test (.mul m (.mul m (gen.probes X) (gen.probes Y)) (gen.probes Z))
    rintro ⟨⟨⟨x,i⟩, ⟨y,j⟩⟩, ⟨z,k⟩⟩
    exact Tiles.test
      ((d.a i j k).seq ((d.b i _).seq (d.a j k i)))
      ((mul m (d.b i j) (.id k)).seq ((d.a j i k).seq (mul m (.id j) (d.b i k)))) (h ..)
  symm X Y := by
    apply Probes.test (.mul m (gen.probes X) (gen.probes Y))
    rintro ⟨⟨x,i⟩, ⟨y,j⟩⟩
    exact Tiles.test ((d.b i j).seq (d.b j i)) (.id _) (s ..)

end Half
end OAI.NumberTheory.Langlands.Fock
