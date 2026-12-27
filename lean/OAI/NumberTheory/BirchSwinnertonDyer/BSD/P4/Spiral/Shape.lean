module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Node
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Core

/-!
# Spiral: prefix comparison for recurrence tests

Basic definitions for restricting a star system (e.g. a raw system) over
live axes, to a sequence of such axes and to recurrence tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral

open CategoryTheory Limits P3.Stars P3.Raw

/-- A plain star on the sequence, turned into an actual star.
Rename first so that we literally get the uniform windows. -/
abbrev shape (e : ℕ ↪o ℝ) (A : Aster ℕ Unit) : Spokes :=
  (A.rename e.toEmbedding).uniform

lemma shape_le_iff (e : ℕ ↪o ℝ) (A B : Aster ℕ Unit) :
    shape e A ≤ shape e B ↔ A ≤ B := by
  rw [shape, shape, Aster.uniform_le, Aster.rename_le_rename]

/-- Raw node has adequate horizon and contains the axis list. -/
structure Ready (P : Rope.Config) (e : ℕ ↪o ℝ) (D : Set ℝ) (n : Node) : Prop where
  live (i) : e i ∈ D
  le : (n.base D).Short (5 * P.T) ≤ n.Ok D

abbrev paleBase : Base ℕ G := ⟨Set.univ,.mono _⟩

/-- The intermediate palette (all monochromatic windows). -/
abbrev pale (P : Rope.Config) := paleBase.Short (5 * P.T)

lemma pale_uniform {P : Rope.Config} {A : Aster ℕ Unit} (h : Rope.short P A) :
    pale P A.uniform := by
  refine ⟨⟨Set.subset_univ _, fun i => ⟨A.wind i (),rfl⟩⟩, fun i hi => ?_⟩
  obtain ⟨x,y,l,t⟩ := h.2 i hi
  exact ⟨x,y,l,fun _ => t ()⟩

lemma rename_uniform (e : ℕ ↪o ℝ) (A : Aster ℕ Unit) :
    A.uniform.rename e.toEmbedding = shape e A := by
  refine Aster.ext rfl rfl ?_
  funext i
  rw [shape, Aster.uniform_wind]
  by_cases hi : i ∈ Set.range e.toEmbedding
  · obtain ⟨j,rfl⟩ := hi
    rw [Aster.rename_wind, Aster.rename_wind]
    rfl
  · rw [Aster.rename_wind_of_notMem _ _ hi, Aster.rename_wind_of_notMem _ _ hi]

variable {P : Rope.Config} {e : ℕ ↪o ℝ} {D : Set ℝ} {n : Node}

namespace Ready

lemma glob {S : Finset Nat.Primes} (h : ∀ i, e i ∈ D)
    (r : 5 * P.T ≤ Node.reach S) : Ready P e D (.glob S) :=
  ⟨h,fun _ t => ⟨t.1,fun i hi => (t.2 i hi).mono r⟩⟩

lemma disc {p : Nat.Primes} (h : ∀ i, e i ∈ D)
    (r : 5 * P.T ≤ Real.log (p:ℕ)) : Ready P e D (.disc p) :=
  ⟨h,fun _ t => ⟨t.1,fun i hi => (t.2 i hi).mono r⟩⟩

lemma laur (v) (h : ∀ i, e i ∈ D) : Ready P e D (.laur v) :=
  ⟨h,fun _ t => t.1⟩

variable (r : Ready P e D n)
include r

lemma rename {A : Aster ℕ G} (ha : pale P A) : n.Ok D (A.rename e.toEmbedding) := by
  apply r.le
  rw [Base.short_rename]
  refine ⟨⟨fun i _ => r.live i, ?_⟩, ha.2⟩
  intro i
  obtain ⟨w,h⟩ := ha.1.2 i
  rw [h]
  exact Node.Hue.const _

lemma ok {A : Aster ℕ Unit} (ha : Rope.short P A) : n.Ok D (shape e A) := by
  rw [← rename_uniform]
  exact r.rename (pale_uniform ha)

abbrev test (a : Rope.Test P) : Subtype (n.Ok D) :=
  ⟨shape e a.1, r.ok a.2⟩

lemma mono : Monotone r.test :=
  fun _ _ => (shape_le_iff ..).mpr

@[instance_reducible]
def tests : Rope.Test P ⥤ Subtype (n.Ok D) := r.mono.functor

end Ready

section Tap
open SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
  [HasFiniteBiproducts C] [HasLimitsOfShape ℕᵒᵖ C]

variable (e) (d : ℤ) {X : Subtype (n.Ok D) ⥤ C} (F : FaceLimit X) (i : ℤ)

/-- Tap the formal axis-limit complex on one star in a given degree.
Zero off the axis list / wrong degree. -/
def tap (a : Subtype (n.Ok D)) :
    ((whole e d).obj F.diagram).X i ⟶ X.obj a :=
  read e d F.diagram i a.val.face ≫ F.proj a Finset.Subset.rfl

lemma tap_eq (a : Subtype (n.Ok D)) (m : ℕ) (ha : a.val.face ⊆ block e m) :
    tap e d F i a =
    (project e d F.diagram m).f i ≫
      faceCochain.π d (block e m) F.diagram i ⟨a.val.face, ha, a.val.nonempty⟩ ≫
      F.proj a Finset.Subset.rfl := by
  rw [tap, read_eq _ _ _ _ _ m ha a.val.nonempty, Category.assoc]

@[reassoc]
lemma tap_arrow {a b : Subtype (n.Ok D)} (f : a ⟶ b) (h : a.val.face = b.val.face) :
    tap e d F i a ≫ X.map f = tap e d F i b := by
  rw [tap, Category.assoc, F.proj_map]
  suffices ∀ (s : Finset ℝ) (h : s = b.val.face),
      read e d F.diagram i s ≫ F.proj b h.le = tap e d F i b by
    exact this _ h
  rintro s rfl; rfl

variable {n' : Node} {Y : Subtype (n'.Ok D) ⥤ C} (H : FaceLimit Y)

@[reassoc]
lemma map_tap (u : F.diagram ⟶ H.diagram)
    (a : Spokes) (ha : n.Ok D a) (ha' : n'.Ok D a)
    (w : X.obj ⟨a,ha⟩ ⟶ Y.obj ⟨a,ha'⟩)
    (h : u.app a.face ≫ H.proj ⟨a,ha'⟩ Finset.Subset.rfl =
      F.proj ⟨a,ha⟩ Finset.Subset.rfl ≫ w) :
    ((whole e d).map u).f i ≫ tap e d H i ⟨a,ha'⟩ =
      tap e d F i ⟨a,ha⟩ ≫ w := by
  unfold tap
  rw [← Category.assoc, map_read, Category.assoc, h, Category.assoc]

end Tap

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
