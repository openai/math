module

public import OAI.NumberTheory.Langlands.AG.StalkResidue

/-!
# Degree at a point

We define `ptDegree f x`, the residue field degree at `x`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {K L M : CommAlgCat.{0} k} {X Y Z : Space k}

/-- Degree along a k-algebra map, as a natural number (e.g. 0 on
infinite field extensions). -/
def degAlg (φ : K ⟶ L) : ℕ :=
  letI := φ.hom.toRingHom.toAlgebra
  Module.finrank K L

open Classical in
/-- Degree of residue field extension at a point (or 0 if infinite;
or if target isn't a scheme). -/
def ptDegree (f : X ⟶ Y) (x : X.Pt) : ℕ :=
  if _ : IsScheme Y then degAlg (residueMap f x _ rfl) else 0

lemma ptDegree_eq [IsScheme Y] (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt)
    (h : ptMap f x = y) :
    ptDegree f x = degAlg (residueMap f x y h) := by
  subst y
  exact dite_eq_left ‹IsScheme Y›

lemma degAlg_comp (hK : IsField K) (hL : IsField L)
    (φ : K ⟶ L) (ψ : L ⟶ M) :
    degAlg (φ ≫ ψ) = degAlg φ * degAlg ψ :=
  letI := hK.toField
  letI := hL.toField
  letI := φ.hom.toRingHom.toAlgebra
  letI := ψ.hom.toRingHom.toAlgebra
  letI := (φ ≫ ψ).hom.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algebraMap_eq (fun _ => rfl)
  (Module.finrank_mul_finrank K L M).symm

lemma degAlg_iso [Nontrivial K] (φ : K ⟶ L) [IsIso φ] : degAlg φ = 1 := by
  let := φ.hom.toRingHom.toAlgebra
  have h : Function.Bijective (Algebra.linearMap K L) := by
    exact Function.bijective_iff_has_inverse.mpr
      ⟨inv φ, ConcreteCategory.congr_hom (IsIso.hom_inv_id φ),
        ConcreteCategory.congr_hom (IsIso.inv_hom_id φ)⟩
  exact (LinearEquiv.ofBijective _ h).symm.finrank_eq.trans (Module.finrank_self K)

lemma degAlg_pos (hK : IsField K) [Nontrivial L] (φ : K ⟶ L) :
    0 < degAlg φ ↔ φ.hom.toRingHom.Finite := by
  let := hK.toField
  let := φ.hom.toRingHom.toAlgebra
  exact show 0 < Module.finrank K L ↔ Module.Finite K L from
    ⟨Module.finite_of_finrank_pos, fun _ => Module.finrank_pos⟩

variable [IsScheme Y]

lemma ptDegree_comp [IsScheme Z] (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.Pt) :
    ptDegree (f ≫ g) x = ptDegree f x * ptDegree g (ptMap f x) := by
  rw [ptDegree_eq f x _ rfl, ptDegree_eq g _ _ rfl, mul_comm,
    ← degAlg_comp (Field.toIsField _) (Field.toIsField _), residueMap_comp]
  exact ptDegree_eq ..

lemma ptDegree_mono [IsScheme X] (f : X ⟶ Y) [Mono f] (x : X.Pt) :
    ptDegree f x = 1 := by
  have := residueMap_iso f x _ rfl
  rw [ptDegree_eq f x _ rfl, degAlg_iso]

@[simp] lemma ptDegree_id (y : Y.Pt) : ptDegree (𝟙 Y) y = 1 :=
  ptDegree_mono _ _

end OAI.NumberTheory.Langlands.AG
