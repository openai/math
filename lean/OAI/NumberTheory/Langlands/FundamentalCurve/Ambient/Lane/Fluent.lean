module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Cargo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Catenation

/-!
Leg identifications across two lanes, commuting with motion,
supply calibration comparisons via Catenation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Context
variable {k l m : Type} [Field k] [Field l] [Field m]
variable {C : Type 2} [Category.{1} C]
variable {B : Display m}
variable {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
variable {e : Retag k m} {d : Retag l m}
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {S : Tower p} {T : Tower q}
variable {s t : Bool} {r : B.Test ⥤ C} {A : C}
variable (b : Lane e S s r A) (c : Lane d T t r A)

namespace Lane

def act (g : G.Z) : A ⟶ A :=
  b.way.inv ≫ action p s g ≫ b.way.hom

lemma act_way (g : G.Z) :
    action p s g ≫ b.way.hom = b.way.hom ≫ b.act g := by simp [act]

lemma square1 (g : G.Z) :
    Square (b.load 1) (b.load 1) (F.turnOne s g)
      (cargoDiag (fun _ => b.act g)) :=
  b.load_diag _ _ (fun _ => b.act_way _)

lemma square2 (g h : G.Z) :
    Square (b.load 1) (b.load 2) (F.restrictDiag s g h)
      (cargoDiag ![b.act g,b.act h]) :=
  b.load_diag _ _ (by intro i; fin_cases i <;> exact b.act_way _)

/-- The motion actions agree on the common leg A. -/
def Fluent (φ : G.Z ≃* H.Z) : Prop :=
  ∀ g, b.act g = c.act (φ g)

variable {b c} {φ : G.Z ≃* H.Z}

lemma Fluent.one (u : Fluent b c φ) (g : G.Z) :
    Square (c.load 1) (c.load 1) (F'.turnOne t (φ g))
      (cargoDiag (fun _ => b.act g)) := by
  rw [u g]
  exact c.square1 _

lemma Fluent.two (u : Fluent b c φ) (g h : G.Z) :
    Square (c.load 1) (c.load 2) (F'.restrictDiag t (φ g) (φ h))
      (cargoDiag ![b.act g,b.act h]) := by
  rw [u g,u h]
  exact c.square2 _ _

variable [IsSite F.site] [IsSite F'.site] [IsSite B]

/-- Calibration comparison realized by the cargo bridges. -/
abbrev Fluent.witness (u : Fluent b c φ) : CalibrationWitness F F' s t where
  toTraceIso := across (b.load 1) (c.load 1)
  motion := φ
  turn_eqn g := across_eqn_square (b.square1 g) (u.one g)
  turn_patch g := across_patch_square (b.square1 g) (u.one g)
  eqn₂ := (across (b.load 2) (c.load 2)).eqn
  diag g h := across_eqn_square (b.square2 g h) (u.two g h)

end Lane
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
