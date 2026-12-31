module

public import OAI.MathematicalPhysics.NewtonianGravity.RegMoreDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs

/-!
# NC families of regularized systems
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.RegSys

open NC

variable {ι Z : Type} {d : ℕ} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Coord A]

/-- Analytic NC family of valid systems on an open set. -/
structure NCFamilyOn (F : A → RegSys ι d Z) (s : Set A) : Prop where
  isOpen : IsOpen s
  valid : ∀ a ∈ s, (F a).Valid
  proj : ∀ a ∈ s, ∀ i, NCAt (fun b => (F b).proj i) a
  inj : ∀ a ∈ s, ∀ i, NCAt (fun b => (F b).inj i) a
  k : ∀ a ∈ s, ∀ i, NCAt (fun b => (F b).k i) a
  pois : ∀ a ∈ s, NCAt (fun b => (F b).pois) a
  dom : IsOpen {x : A × Z | x.1 ∈ s ∧ x.2 ∈ (F x.1).dom}
  h0 : ∀ a ∈ s, ∀ z ∈ (F a).dom,
    NCAt (fun x : A × Z => (F x.1).h0 x.2) (a, z)

theorem NCFamilyOn.familyOn {F : A → RegSys ι d Z} {s : Set A} (h : NCFamilyOn F s) :
    FamilyOn F s where
  isOpen := h.isOpen
  valid := h.valid
  proj a ha i := (h.proj a ha i).analyticAt
  inj a ha i := (h.inj a ha i).analyticAt
  k a ha i := (h.k a ha i).analyticAt
  pois a ha := (h.pois a ha).analyticAt
  dom := h.dom
  h0 a ha z hz := (h.h0 a ha z hz).analyticAt

end OAI.MathematicalPhysics.NewtonianGravity.RegSys
