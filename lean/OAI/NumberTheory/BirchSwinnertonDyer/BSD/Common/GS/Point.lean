module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EndAlgebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Linear

/-!
# Coefficient extension on points

Here the realization is tensoring the value on points into the coefficient ring.
`GS.ptAction` is the algebra map used in particular to apply a complex projector.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common.GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {G H : GS R}

def ptRealization (k : Type*) [CommRing k] (i : R →+* S) :
    CoeffRealization k (fun G : GS R => k ⊗[ℤ] G.pt i) where
  map {G H} := {
    toFun f := (f.app i).toIntLinearMap.baseChange k
    map_zero' := by
      ext
      simp
    map_add' := by
      intros; ext
      simp [TensorProduct.tmul_add]
  }
  map_id := by
    intros; ext
    simp
  map_comp := by
    intros; ext
    simp

/-- Representation on points, tensored up to the coefficients. -/
def ptAction (G : GS R) (k : Type*) [CommRing k] (i : R →+* S) :
    k ⊗[ℤ] End G →ₐ[k] Module.End k (k ⊗[ℤ] G.pt i) :=
  (ptRealization k i).endAct

variable {k : Type*} [CommRing k] (i : R →+* S)

theorem ptRealization_tmul_tmul
    (f : G ⟶ H) (x y : k) (P : G.pt i) :
    (ptRealization k i).act (x ⊗ₜ f) (y ⊗ₜ P) = (x * y) ⊗ₜ f.app i P := by
  simp [ptRealization, TensorProduct.smul_tmul']

@[simp] theorem ptAction_tmul_tmul
    (f : End G) (x y : k) (P : G.pt i) :
    G.ptAction k i (x ⊗ₜ f) (y ⊗ₜ P) = (x * y) ⊗ₜ (forgetEnd f).app i P := by
  rw [ptAction, CoeffRealization.endAct_eq, endAsHom_tmul, ptRealization_tmul_tmul]

theorem ptAction_naturality (f : k ⊗[ℤ] End G) {j : R →+* T}
    (u : S →+* T) (h : u.comp i = j) (v : k ⊗[ℤ] G.pt i) :
    G.ptAction k j f ((G.map u h).toIntLinearMap.baseChange k v) =
      (G.map u h).toIntLinearMap.baseChange k (G.ptAction k i f v) := by
  induction f with
  | add _ _ hi hj => simp [hi, hj]
  | tmul =>
    induction v with
    | add _ _ hi hj => simp [hi, hj]
    | tmul => simp [NatHom.naturality]

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
