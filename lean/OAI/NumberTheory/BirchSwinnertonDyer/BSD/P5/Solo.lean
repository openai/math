module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti

/-!
# Unary ribbons

Specializing a dressed ribbon to the unary primary (at a log cutoff)
or to the scalar word; reading the former into an archimedean band
of the latter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Capstone
open P4 _root_.CategoryTheory CategoryTheory

abbrev Pole := Wide.Pole (Place ℚ)
abbrev v : Place ℚ := .infinite ratInf

variable (C : Context) (P : Primary) (c : ℝ)

abbrev active (X : Ribbon) := (X.prim P c).wide C
abbrev sys (X : Ribbon) := active C P 0 X

abbrev band (X : Ribbon) (a : Pole) (k : ℝ) := ((X.tag 1).arch C).B (-a v) k

structure Unary (X : Ribbon) : Prop where
  face : X.star.face = {X.star.root}
  base : ∀ i, X.base i = C.R.ref

variable {C P c}

/-- Betti read, component j. -/
def read {X : Ribbon} (hx : X.Valid C) {a : Pole} (ha : (active C P c X).High a)
    (k : ℝ) (j : P.obj.ι) :
    (active C P c X).E a ⟶ band C X a k :=
  let f := Ribbon.betaRow_fits hx P c j
  (active C P c X).read v k ha le_rfl ≫ (X.betaRow C P c j).app (f.refl _) (f.refl _)

end BSD.P5.Capstone

namespace BSD.P5.Capture

open P4

abbrev FieldPole := Capstone.Pole
abbrev far := Capstone.v

variable {C : Context}

structure Solo (C : Context) (X : Ribbon) : Prop extends Capstone.Unary C X where
  valid : X.Valid C

variable {X : Ribbon}

lemma Solo.axes (h : Solo C X) : X.axes C = {X.star.root} := by
  ext i; change i ∈ X.star.face ∨ _ ↔ _
  simp [h.base,h.face]

lemma Solo.root (h : Solo C X) : X.star.root ∈ C.model.axes :=
  h.valid.subset (by simp [h.axes])

end BSD.P5.Capture

end OAI.NumberTheory.BirchSwinnertonDyer
