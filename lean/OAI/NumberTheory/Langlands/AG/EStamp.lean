module

public import OAI.NumberTheory.Langlands.AG.GD.Invariance
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
public import OAI.NumberTheory.Langlands.AG.ELine.Line

/-! # Equivariant stamps -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X}

open QIdeal

structure EStamp (G : GD X) where
  L : ELine G
  e : L.sheaf ⟶ EQC.unit G

namespace EStamp

variable (s : EStamp G)

def stamp : Stamp X := ⟨s.L.val,s.e.hom⟩

def pull {H : GD Y} {f : Y ⟶ X} (m : H.Map G f) : EStamp H where
  L := s.L.pull m
  e := (EQC.pull m).map s.e

lemma invariant : G.KeepsIdeal s.stamp.ideal := by
  apply GD.keepsIdeal_of_le
  rintro A a _ ⟨v,rfl⟩
  obtain ⟨w,rfl⟩ := (s.L.sheaf.act_bij (a := a) ⟨rfl,rfl⟩).surjective v
  exact ⟨w,(s.e.app_act (a := a) ⟨rfl,rfl⟩ _).symm⟩

end EStamp
end OAI.NumberTheory.Langlands.AG
