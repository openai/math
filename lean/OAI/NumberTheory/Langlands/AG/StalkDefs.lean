module

public import OAI.NumberTheory.Langlands.AG.Away
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Stalk and residue field

For schemes, `stalk x` is the usual local ring (as a k-algebra); `stalkPoint x`
is the canonical point on it. `residue x` is the residue field, `residuePoint x`
the canonical point on it. The definitions are total.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

open Space

/-- Localization at a prime, as a k-algebra. -/
abbrev atAlg (p : PrimeSpectrum A) : CommAlgCat.{0} k :=
  CommAlgCat.of k (Localization.AtPrime p.asIdeal)

/-- Map to the localization at a prime. -/
abbrev toAt (p : PrimeSpectrum A) : A ⟶ atAlg p :=
  toLoc p.asIdeal.primeCompl

lemma primeMap_toAt_closed (p : PrimeSpectrum A) :
    primeMap (toAt p) (IsLocalRing.closedPoint _) = p :=
  PrimeSpectrum.ext Localization.AtPrime.under_maximalIdeal

/-- An affine presentation of the locus of generizations of `x`. -/
structure IsStalk (x : X.Pt) (s : X A) : Prop where
  embedding : Topology.IsEmbedding (point s)
  le (p : PrimeSpectrum A) : point s p ≤ x
  lift {B} (y : X B) : (∀ p, point y p ≤ x) → ∃ φ, X.map φ s = y
  uniq {B} (φ ψ : A ⟶ B) : X.map φ s = X.map ψ s → φ = ψ

-- Choice around both algebra structures keeps them opaque to defeq.
structure StalkData (x : X.Pt) where
  ring : CommAlgCat.{0} k
  isLocal : IsLocalRing ring
  s : X ring
  closed : letI := isLocal; point s (IsLocalRing.closedPoint _) = x

lemma stalkData_exists (x : X.Pt) : Nonempty (StalkData x) := by
  cases x with
  | point A y p =>
    exact ⟨⟨atAlg p, by infer_instance, X.map (toAt p) y, by
      change point (X.map (toAt p) y) (IsLocalRing.closedPoint _) = _
      rw [point_map, primeMap_toAt_closed]⟩⟩

lemma exists_goodStalk (x : X.Pt) :
    ∃ d : StalkData x, ∀ e : StalkData x, IsStalk x e.s → IsStalk x d.s := by
  by_cases h : ∃ d : StalkData x, IsStalk x d.s
  · obtain ⟨d, hd⟩ := h
    exact ⟨d, fun _ _ => hd⟩
  · obtain ⟨d⟩ := stalkData_exists x
    exact ⟨d, fun e he => (h ⟨e, he⟩).elim⟩

def stalkData (x : X.Pt) : StalkData x := (exists_goodStalk x).choose

/-- Local ring at a point, for schemes. -/
def stalk (x : X.Pt) : CommAlgCat.{0} k := (stalkData x).ring

instance (x : X.Pt) : IsLocalRing (stalk x) := (stalkData x).isLocal

/-- Canonical point over the local ring. -/
def stalkPoint (x : X.Pt) : X (stalk x) := (stalkData x).s

@[simp]
lemma point_stalkPoint_closed (x : X.Pt) :
    point (stalkPoint x) (IsLocalRing.closedPoint _) = x :=
  (stalkData x).closed

lemma stalkData_spec {x : X.Pt} (e : StalkData x) (he : IsStalk x e.s) :
    IsStalk x (stalkPoint x) :=
  (exists_goodStalk x).choose_spec e he

structure ResidueData (x : X.Pt) where
  ring : CommAlgCat.{0} k
  isField : IsField ring
  map : stalk x ⟶ ring
  surj : Function.Surjective map
  ker (v) : map v = 0 ↔ v ∈ IsLocalRing.maximalIdeal _

lemma residueData_exists (x : X.Pt) : Nonempty (ResidueData x) :=
  ⟨⟨CommAlgCat.of k (IsLocalRing.ResidueField (stalk x)),
    Field.toIsField (IsLocalRing.ResidueField (stalk x)),
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (stalk x) (IsLocalRing.ResidueField (stalk x))),
    IsLocalRing.residue_surjective,
    fun v => IsLocalRing.residue_eq_zero_iff v⟩⟩

def residueData (x : X.Pt) : ResidueData x := Classical.choice (residueData_exists x)

/-- Residue field. -/
def residue (x : X.Pt) : CommAlgCat.{0} k := (residueData x).ring

instance (x : X.Pt) : Field (residue x) :=
  (show IsField (residue x) from (residueData x).isField).toField

/-- Map from stalk to residue field. -/
def special (x : X.Pt) : stalk x ⟶ residue x := (residueData x).map

lemma special_surjective (x : X.Pt) : Function.Surjective (special x) :=
  (residueData x).surj

lemma special_eq_zero (x : X.Pt) (v : stalk x) :
    special x v = 0 ↔ v ∈ IsLocalRing.maximalIdeal (stalk x) :=
  (residueData x).ker v

/-- Canonical point over the residue field. -/
def residuePoint (x : X.Pt) : X (residue x) :=
  X.map (special x) (stalkPoint x)

@[simp]
lemma point_residuePoint (x : X.Pt) (p : PrimeSpectrum (residue x)) :
    point (residuePoint x) p = x := by
  have e : primeMap (special x) p = IsLocalRing.closedPoint _ := by
    rw [Subsingleton.elim p ⊥]
    exact PrimeSpectrum.ext (Ideal.ext (special_eq_zero x))
  rw [residuePoint, point_map, e, point_stalkPoint_closed]

end OAI.NumberTheory.Langlands.AG
