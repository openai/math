module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Ingredients
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneFlag

/-!
# Frame bridge: gradings and gap ingredient
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR Energy OAI.NumberTheory.ShaFiniteness Gauss MeasureTheory

universe u

namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

open Topology Filter

/-- Bundled usable grading. -/
structure Grade (A : Data) where
  c : FChain A.L
  valid : A.Valid
  usable : Usable A.d A.e c

namespace Grade

variable {A : Data} (G : Grade A)

abbrev L := G.c.Gr

def d : Deg G.L (Form A.v) := A.d.grade G.c

def p (u : A.lane.U) : F G.L := G.c.gradeF (A.p u)

theorem good : G.d.EIGood A.e := G.usable.good

theorem graded : A.Graded G.c := ⟨G.usable.strict, G.usable.reg, G.good⟩

def defect (u : A.lane.U) : ℝ :=
  ‖u‖ ^ 2 + pair (G.p u) (G.p (-u))

def gap : ℝ :=
  avg (gauss _) (fun z ↦ G.defect (A.lane.slope z))

end Grade

/-- Initial grading preserving a gap and with small K slope. -/
class Gap : Prop where
  initial {l : Ultrafilter ℕ} {κ} {A : ℕ → Data.{u}} (h : Input l κ A) :
    ∃ (G : ∀ n, Grade (A n)) (δ : ℝ),
      0 < δ ∧ (∀ᶠ n in (l : Filter ℕ), δ ≤ (G n).gap) ∧
      Tendsto (fun n ↦ size ((G n).d.test (A n).K).opt) l (𝓝 0)

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
