module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Variable rank, VI

Elementary category of split injective matrices. A groupoid in each fixed rank;
we include the group functor with a contragredient, for use in computing a Chern
class via Thom spaces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

universe u

/-- A free module with coordinates, specified by its rank. -/
@[ext] structure VI (R : Type u) : Type where
  rank : ℕ

namespace VI

variable {R : Type*} [CommRing R]

/-- A split injective matrix. -/
@[ext] structure Hom (a b : VI R) where
  mat : Matrix (Fin b.rank) (Fin a.rank) R
  split : ∃ n : Matrix (Fin a.rank) (Fin b.rank) R, n * mat = 1

instance : Category (VI R) where
  Hom := Hom
  id _ := ⟨1, 1, Matrix.one_mul _⟩
  comp f g := ⟨g.mat * f.mat, by
    obtain ⟨s, hs⟩ := f.split
    obtain ⟨t, ht⟩ := g.split
    exact ⟨s * t, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc t, ht, Matrix.one_mul, hs]⟩⟩
  id_comp f := Hom.ext (Matrix.mul_one _)
  comp_id f := Hom.ext (Matrix.one_mul _)
  assoc f g h := Hom.ext (Matrix.mul_assoc h.mat g.mat f.mat).symm

variable {a b c : VI R}

@[simp] lemma id_mat : Hom.mat (𝟙 a) = 1 := rfl
@[simp] lemma comp_mat (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).mat = g.mat * f.mat := rfl

lemma Hom.rank_le [Nontrivial R] (f : a ⟶ b) : a.rank ≤ b.rank := by
  obtain ⟨s, hs⟩ := f.split
  exact rankCondition_iff_matrix.mp inferInstance _ _ _ _ hs

variable {S T : Type*} [CommRing S] [CommRing T]

/-- Base change of matrices. -/
@[instance_reducible] def bc (p : R →+* S) : VI R ⥤ VI S where
  obj a := ⟨a.rank⟩
  map f := ⟨f.mat.map p, by
    obtain ⟨s, hs⟩ := f.split
    refine ⟨s.map p, ?_⟩
    rw [← Matrix.map_mul, hs, Matrix.map_one _ (map_zero p) (map_one p)]⟩
  map_id _ := Hom.ext (Matrix.map_one _ (map_zero p) (map_one p))
  map_comp _ _ := Hom.ext Matrix.map_mul

lemma bc_map_mat (p : R →+* S) (f : a ⟶ b) :
    Hom.mat ((bc p).map f) = f.mat.map p := rfl

lemma bc_id : bc (.id R) = 𝟭 _ := rfl

lemma bc_comp (p : R →+* S) (q : S →+* T) :
    bc (q.comp p) = bc p ⋙ bc q := rfl

lemma bc_faithful {p : R →+* S} (hp : Function.Injective p) :
    (bc p).Faithful :=
  ⟨fun h => Hom.ext (Matrix.map_injective hp (congrArg Hom.mat h))⟩

open scoped Matrix

/-- Matrix units of a fixed rank. -/
abbrev GL (R : Type*) [CommRing R] (n : ℕ) := (Matrix (Fin n) (Fin n) R)ˣ

/-- Incorporate the contragredient in the functor. -/
@[instance_reducible] def gl (R : Type*) [CommRing R] (n : ℕ) :
    SingleObj (GL R n) ⥤ VI R where
  obj _ := ⟨n⟩
  map (g : GL R n) :=
    ⟨g.invᵀ, g.valᵀ, by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]⟩
  map_id _ := Hom.ext Matrix.transpose_one
  map_comp (g : GL R n) (h : GL R n) := Hom.ext (Matrix.transpose_mul g.inv h.inv)

variable {n : ℕ}

lemma gl_map_mat {i j : SingleObj (GL R n)} (g : i ⟶ j) :
    Hom.mat ((gl R n).map g) = (Units.inv g)ᵀ := rfl

instance : (gl R n).Faithful where
  map_injective {i j} g h heq := by
    change @Eq (GL R n) g h
    apply inv_injective
    apply Units.ext
    apply Matrix.transpose_injective
    exact congrArg Hom.mat heq

instance : (gl R n).Full where
  map_surjective f := by
    obtain ⟨s, hs⟩ := f.split
    have hg : f.matᵀ * sᵀ = 1 := by rw [← Matrix.transpose_mul, hs, Matrix.transpose_one]
    exact ⟨⟨sᵀ, f.matᵀ, mul_eq_one_comm.mpr hg, hg⟩, Hom.ext (Matrix.transpose_transpose _)⟩

end VI

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
