module

public import OAI.NumberTheory.EllipticRank.Housing.Ready

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Apex

namespace Canon

variable {ι : Type} [Fintype ι] (A : Problem ι)

def x (a : A.X) : Set (A.Y × A.Z) := {p | A.edge a p.1 p.2}

def y (b : A.Y) : Set (A.X × A.Z) := {p | A.edge p.1 b p.2}

def z (c : A.Z) : Set (A.X × A.Y) := {p | A.edge p.1 p.2 c}

/-- Group each leg by its incidence pattern. -/
def group : Grouping A where
  X := Set (A.Y × A.Z)
  Y := Set (A.X × A.Z)
  Z := Set (A.X × A.Y)
  gx := x A
  gy := y A
  gz := z A
  E X Y Z := ∃ a b c, x A a = X ∧ y A b = Y ∧ z A c = Z ∧ A.edge a b c

theorem valid : (group A).Valid := by
  intro a b c
  refine ⟨fun h => ⟨_,_,_,rfl,rfl,rfl,h⟩, ?_⟩
  rintro ⟨a',b',c',ha,hb,hc,h⟩
  change z A c' = z A c at hc
  change y A b' = y A b at hb
  change x A a' = x A a at ha
  change (a,b) ∈ z A c
  rw [←hc]
  change (a,c') ∈ y A b
  rw [←hb]
  change (b',c') ∈ x A a
  rw [←ha]
  exact h

end Canon
end OAI.NumberTheory.EllipticRank.Housing
