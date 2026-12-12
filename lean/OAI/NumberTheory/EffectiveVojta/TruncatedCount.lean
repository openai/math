module

public import OAI.NumberTheory.EffectiveVojta.HomogeneousPresentation

/-!
# Contact data

Definition packages the two options in Theorem A; see imported files
for their respective input promises.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

/-- Contact specification. -/
def Contact (π : X ⟶ Sp k) (D : Set X) :=
  ModelContact π D ⊕ HomogContact π D

namespace Contact

def model (m : ModelContact π D) : Contact π D := Sum.inl m
def homog (m : HomogContact π D) : Contact π D := Sum.inr m

/-- Contact presentation, using the given primitive element α and patch p. -/
def Presented (t : Contact π D) (α : k) (p : Patch π) (C : ContactCode) : Prop :=
  Sum.elim (fun m => m.Presented α p C) (fun m => m.Presented α p C) t

variable {F : Type} [Field F] [NumberField F]

/-- Predicate including non-exclusion; the structure map for x
determines the embedding k → F used throughout. -/
def hit (t : Contact π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  Sum.elim (fun m => m.hit x w) (fun m => m.hit x w) t

open scoped Classical in
/-- Truncated counting function, absolutely normalized.
Each place contributes at most once, with weight
log #κ(w) / [F:ℚ]. -/
def count (t : Contact π D) (x : X.pt F) : ℝ :=
  (∑ᶠ w : FinPlace F, if t.hit x w then Real.log w.asIdeal.absNorm else 0) /
    Module.finrank ℚ F

end Contact

end OAI.NumberTheory.EffectiveVojta
