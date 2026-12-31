module

public import OAI.NumberTheory.Langlands.Ac

/-!
# Biadditive functors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u v w

/-- A bifunctor additive in each variable. -/
structure BiAF (C : Ac.{u}) (D : Ac.{v}) (E : Ac.{w}) where
  obj : C → D → E
  map : ∀ {X X' Y Y'}, Mor X X' → Mor Y Y' → Mor (obj X Y) (obj X' Y')
  map_aid : ∀ X Y, map (aid X) (aid Y) = aid (obj X Y)
  map_seq : ∀ {X X' X'' Y Y' Y''} (f : Mor X X') (f' : Mor X' X'')
      (g : Mor Y Y') (g' : Mor Y' Y''),
    map (f ≫ₐ f') (g ≫ₐ g') = map f g ≫ₐ map f' g'
  add_map : ∀ {X X' Y Y'} (f f' : Mor X X') (g : Mor Y Y'),
    map (f + f') g = map f g + map f' g
  map_add : ∀ {X X' Y Y'} (f : Mor X X') (g g' : Mor Y Y'),
    map f (g + g') = map f g + map f g'

variable {C D E C' D' E' : Ac}

namespace BiAF

attribute [simp] map_aid

instance : CoeFun (BiAF C D E) (fun _ => C → D → E) := ⟨obj⟩

variable (F : BiAF C D E) {X X' X'' : C} {Y Y' Y'' : D}

/-- Fix the left argument. -/
@[instance_reducible] def left (X : C) : AF D E where
  obj := F X
  map g := F.map (aid X) g
  map_aid := F.map_aid X
  map_seq g g' := by rw [← F.map_seq, Mor.aid_seq]
  map_add := F.map_add _

/-- Fix the right argument. -/
@[instance_reducible] def right (Y : D) : AF C E where
  obj X := F X Y
  map f := F.map f (aid Y)
  map_aid X := F.map_aid X Y
  map_seq f f' := by rw [← F.map_seq, Mor.aid_seq]
  map_add f f' := F.add_map _ _ _

@[instance_reducible] def flip : BiAF D C E where
  obj Y X := F X Y
  map g f := F.map f g
  map_aid Y X := F.map_aid X Y
  map_seq g g' f f' := F.map_seq f f' g g'
  add_map g g' f := F.map_add f g g'
  map_add g f f' := F.add_map f f' g

def iso (f : IsoA X X') (g : IsoA Y Y') : IsoA (F X Y) (F X' Y') :=
  ⟨F.map f.hom g.hom, F.map f.inv g.inv,
   by rw [← F.map_seq]; simp,
   by rw [← F.map_seq]; simp⟩

@[instance_reducible] def pre (G : AF C' C) (H : AF D' D) : BiAF C' D' E where
  obj X Y := F (G X) (H Y)
  map f g := F.map (G.map f) (H.map g)
  map_aid := by simp
  map_seq := by simp [map_seq]
  add_map := by simp [add_map]
  map_add := by simp [map_add]

@[instance_reducible] def post (G : AF E E') : BiAF C D E' where
  obj X Y := G (F X Y)
  map f g := G.map (F.map f g)
  map_aid := by simp
  map_seq := by simp [map_seq]
  add_map := by simp [add_map]
  map_add := by simp [map_add]


def leftAT (f : Mor X X') : AT (F.left X) (F.left X') where
  app Y := F.map f (aid Y)
  natural g := by
    change F.map (aid _) g ≫ₐ F.map _ _ = F.map _ _ ≫ₐ F.map (aid _) g
    rw [← F.map_seq, ← F.map_seq]; simp

def rightAT (g : Mor Y Y') : AT (F.right Y) (F.right Y') :=
  F.flip.leftAT g

/-- Assemble a bifunctor from an additive family of additive functors. -/
@[instance_reducible] def ofAT (A : C → AF D E) (T : ∀ {X X'}, Mor X X' → AT (A X) (A X'))
    (Tid : ∀ X Y, (T (aid X)).app Y = aid _)
    (Tseq : ∀ {X X' X''} (f : Mor X X') (f' : Mor X' X'') (Y),
      (T (f ≫ₐ f')).app Y = (T f).app Y ≫ₐ (T f').app Y)
    (Tadd : ∀ {X X'} (f f' : Mor X X') (Y),
      (T (f + f')).app Y = (T f).app Y + (T f').app Y) :
    BiAF C D E where
  obj X Y := A X Y
  map {X X' Y Y'} f g := (T f).app Y ≫ₐ (A X').map g
  map_aid := by simp [Tid]
  map_seq f f' g g' := by
    rw [Tseq, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc]
    congr 1
    rw [← Mor.seq_assoc _ ((T f').app _) _, (T f').natural, Mor.seq_assoc]
  add_map := by simp [Tadd, Mor.add_seq]
  map_add := by simp [Mor.seq_add]

end BiAF

/-- Natural transformation. -/
structure BiAT (F G : BiAF C D E) where
  app : ∀ X Y, Mor (F X Y) (G X Y)
  natural : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    F.map f g ≫ₐ app X' Y' = app X Y ≫ₐ G.map f g

/-- Natural isomorphism. -/
structure BiAI (F G : BiAF C D E) where
  app : ∀ X Y, IsoA (F X Y) (G X Y)
  natural : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    F.map f g ≫ₐ (app X' Y').hom = (app X Y).hom ≫ₐ G.map f g

end OAI.NumberTheory.Langlands
