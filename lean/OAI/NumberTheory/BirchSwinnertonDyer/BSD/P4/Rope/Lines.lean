module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich

/-!
# Giving lanes of the recurrence by coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open P3.Paired CategoryTheory

variable {P : Config} {C : Type*} [Category* C]

/-- Endpoint lanes, in coordinates. -/
structure Lines (X : Sys P C) (R : ℤ → C) where
  give (n) (i : Center n) : X.cell 0 n i ⟶ R n
  take (n) (i : Center n) : R n ⟶ X.cell 0 n i

namespace Lines
variable {X : Sys P C} {R : ℤ → C}
variable (L : Lines X R)

@[instance_reducible] def map {D : Type*} [Category* D] (H : C ⥤ D) :
    Lines (X.map H) (fun n => H.obj (R n)) where
  give n i := H.map (L.give n i)
  take n i := H.map (L.take n i)

/-- A map of lanes respecting coordinates. -/
structure Inter {Y : Sys P C} {S : ℤ → C} (M : Lines Y S)
    (f : X ⟶ Y) (g : ∀ n, R n ⟶ S n) : Prop where
  give (n) (i) : L.give n i ≫ g n = f.app _ ≫ M.give n i
  take (n) (i) : L.take n i ≫ f.app _ = g n ≫ M.take n i


attribute [reassoc] Inter.give Inter.take

variable [Preadditive C]

/-- Coordinates adequate for the active summand.

We need only a row-column relation on that summand, and even here
only the one-sided relation: no spanning requirement.
Thus one may both enlarge lanes and vary choices of representatives
modulo the kernel of the active projector.
-/
structure Fits : Prop where
  diag (n) (i) : L.give n i ≫ L.take n i ≫ X.active 0 n i = X.active 0 n i
  off {n i j} (ne : i ≠ j) : L.give n i ≫ L.take n j ≫ X.active 0 n j = 0

attribute [reassoc] Fits.diag Fits.off

/-- Active projector in lane coordinates. -/
def active (n : ℤ) : R n ⟶ R n :=
  ∑ i, L.take n i ≫ X.active 0 n i ≫ L.give n i

end Lines

namespace Script
variable [Preadditive C] {X : Sys P C} {R : ℤ → C}
variable (s : Script P) (L : Lines X R)

/-- Perturbation blocks. -/
def perturbation : Blocks R := .of fun t n =>
  ∑ i, ∑ j, L.take n i ≫ X.run (s.delta t n) i j ≫ L.give _ j

lemma perturbation_get (t) (n) :
    (s.perturbation L).get t n =
    ∑ i, ∑ j, L.take n i ≫ X.run (s.delta t n) i j ≫ L.give _ j :=
  Blocks.of_apply ..

/-- Differential of the recurrence. -/
def blocks : Blocks R := Blocks.basic _ + s.perturbation L


/-- A supplied paired complex realizes this recurrence. -/
structure Realizes (Y : Pair C ℤ) (L' : Lines X Y.R) : Prop where
  fits : L'.Fits
  blocks : Y.blocks = s.blocks L'

/-- Reading at a center. -/
def read (S : Sums R) (n : ℤ) (i : Center n) : X.cell 1 n i ⟶ (S n).pt :=
  (S n).lift
    (∑ j, X.run (s.readOld n) i j ≫ L.give _ j)
    (∑ j, X.run (s.readNew n) i j ≫ L.give _ j)

/-- Delayed evaluation at a center. -/
def spot (S : Sums R) (k : ℕ) (n : ℤ) (j : Center n) : (S n).pt ⟶ X.cell k n j :=
  (S n).desc
    (∑ i, L.take _ i ≫ X.run (s.spotOld k n) i j)
    (∑ i, L.take _ i ≫ X.run (s.spotNew k n) i j)

end Script



namespace Lines
open Limits

variable [Preadditive C] [HasFiniteBiproducts C]

/-- Canonical lanes: whole smooth test objects. -/
@[instance_reducible]
def whole (X : Sys P C) : Lines X (fun n => ⨁ X.cell 0 n) where
  give _ i := biproduct.ι _ i
  take _ i := biproduct.π _ i

lemma whole_fits (X : Sys P C) : (whole X).Fits where
  diag n i := by simp [whole]
  off ne := by simp [whole, ne]

end Lines
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
