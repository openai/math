module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Adjusting a functor on objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} (F : AF C D) (g : C → D)

@[instance_reducible]
def refit (e : ∀ X, IsoA (F X) (g X)) : AF C D where
  obj := g
  map {X Y} f := (e X).inv ≫ₐ F.map f ≫ₐ (e Y).hom
  map_aid X := by rw [map_aid, Mor.aid_seq, (e X).inv_hom]
  map_seq {X Y Z} f k := by
    rw [map_seq, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc,
      ← Mor.seq_assoc (e Y).hom, (e Y).hom_inv, Mor.aid_seq]
  map_add f k := by rw [map_add, Mor.add_seq, Mor.seq_add]

variable (e : ∀ X, IsoA (F X) (g X))

theorem refit_natural {X Y} (f : Mor X Y) :
    F.map f ≫ₐ (e Y).hom = (e X).hom ≫ₐ (F.refit g e).map f := by
  change _ = _ ≫ₐ (e X).inv ≫ₐ _
  rw [← Mor.seq_assoc, (e X).hom_inv, Mor.aid_seq]

@[instance_reducible]
def refitIso : AI F (F.refit g e) where
  app := e
  natural := F.refit_natural g e

end OAI.NumberTheory.Langlands.AF
