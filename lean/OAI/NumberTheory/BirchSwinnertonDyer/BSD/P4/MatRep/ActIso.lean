module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso

/-!
# The action as invertible matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

variable {R G ι : Type} [CommRing R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [Fintype ι] [DecidableEq ι] (X : MatRep R G ι)

/-- The action matrices as isomorphisms. -/
def actIso (g : G) : MIso ι ι R :=
  ⟨X.act g, X.act g⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩

lemma val_actIso (g : G) : (X.actIso g).val = X.act g := rfl

lemma inv_actIso (g : G) : (X.actIso g).inv = X.act g⁻¹ := rfl

lemma actIso_one : X.actIso 1 = 1 := MIso.ext (map_one X.act)

lemma actIso_mul (g h : G) : X.actIso (g*h) = X.actIso g * X.actIso h :=
  MIso.ext (map_mul X.act ..)

lemma actIso_inv (g : G) : X.actIso g⁻¹ = (X.actIso g).symm := MIso.ext rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
