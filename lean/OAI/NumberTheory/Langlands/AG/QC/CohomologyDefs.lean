module

public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.DeltaDef

/-!
# Higher direct image and cohomology

Totalized definitions. The intended domain is **quasi-compact separated schemes**,
where existence and properties are part of a subsequent proof block.

Degree zero is definitionally ordinary pushforward / sections. All higher degrees
are chosen together to give long exact sequences and affine vanishing; thus we are
taking right derived functors on quasi-coherent modules, via the δ-functor
characterization. We don't fix any particular resolution here.

Outside this domain do not infer mathematical meaning: if no such choice exists,
the fallback simply repeats degree zero.
-/

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open Space

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Prepend ordinary pushforward. -/
@[expose, instance_reducible]
def prependPush (f : X ⟶ Y) (R : ℕ → QC X ⥤ QC Y) : ℕ → QC X ⥤ QC Y
  | 0 => push f
  | i+1 => R i

/-- Desired properties in all degrees. The normalization in degree zero is
imposed separately. -/
structure IsHigher (f : X ⟶ Y) (R : ℕ → QC X ⥤ QC Y) : Prop where
  les : LES R
  linear (i : ℕ) : (R i).Linear k
  vanish {U : Space k} [QcSepScheme U] (u : U ⟶ X)
    (hu : Affine u) (huf : Affine (u ≫ f)) (M : QC U) (i : ℕ) :
    IsZero ((R (i+1)).obj ((push u).obj M))

/-- Existence of higher direct image. -/
@[expose]
def HasHigher (f : X ⟶ Y) : Prop :=
  ∃ R, IsHigher f (prependPush f R)

open Classical in
/-- The strictly positive degrees, used to define `rpush`. -/
def rpushTail (f : X ⟶ Y) : ℕ → QC X ⥤ QC Y :=
  if h : HasHigher f then Classical.choose h else fun _ => push f

/-- Higher direct image of quasi-coherent modules. -/
@[expose, instance_reducible]
def rpush (f : X ⟶ Y) : ℕ → QC X ⥤ QC Y :=
  prependPush f (rpushTail f)

lemma rpush_zero (f : X ⟶ Y) : rpush f 0 = push f := rfl

lemma HasHigher.isHigher {f : X ⟶ Y} (h : HasHigher f) : IsHigher f (rpush f) := by
  rw [rpush, rpushTail, dite_eq_left h]
  exact Classical.choose_spec h

private lemma fallback {f : X ⟶ Y} (h : ¬ HasHigher f) (i : ℕ) :
    rpush f i = push f := by
  rw [rpush, rpushTail, dite_eq_right h]
  cases i <;> rfl

instance (f : X ⟶ Y) (i : ℕ) : (rpush f i).Additive := by
  by_cases h : HasHigher f
  · exact h.isHigher.les.data.add i
  · rw [fallback h]
    infer_instance

instance (f : X ⟶ Y) (i : ℕ) : (rpush f i).Linear k := by
  by_cases h : HasHigher f
  · exact h.isHigher.linear i
  · rw [fallback h]
    infer_instance

/-- Cohomology functor. -/
@[expose, instance_reducible]
def coh (X : Space k) (i : ℕ) : QC X ⥤ ModuleCat.{0} k :=
  rpush (toPt X) i ⋙ evalPt k

lemma coh_zero (X : Space k) : coh X 0 = secs X := rfl

instance (X : Space k) (i : ℕ) : (coh X i).Additive := by unfold coh; infer_instance
instance (X : Space k) (i : ℕ) : (coh X i).Linear k := by unfold coh; infer_instance

/-- Cohomology. -/
abbrev H (M : QC X) (i : ℕ) : ModuleCat.{0} k := (coh X i).obj M

/-- Acyclic for higher pushforward along `f`. -/
@[expose]
def AcyclicOver (M : QC X) (f : X ⟶ Y) : Prop :=
  ∀ i, IsZero ((rpush f (i+1)).obj M)

/-- Acyclic for cohomology. -/
@[expose]
def Acyclic (M : QC X) : Prop :=
  ∀ i, IsZero (M.H (i+1))

end QC
end OAI.NumberTheory.Langlands.AG
