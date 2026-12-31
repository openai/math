module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Floorboards
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Scanner
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dais
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tracing

/-!
# Raw horizontal imprints
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Filter Y

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J] {I : Batch}
    {A : Aura K} {R : Rates K} (h : A.StageLights R) (q : QBatch I)

namespace Scanner

variable (s : Scanner K I J)

def pitch (j : Option J) (n) (t : s.b.teeth n) : ℤ :=
  j.elim (Trial.samples s.tag n t).root (Trial.samples s.tag n t).leaf

def tagAt (j : Option J) : Aqp s.b.teeth := j.elim 1 s.tag

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma round (j) : Round (Trial.baton J) (s.pitch j) (s.tagAt j) := by
  cases j with
  | none => exact Trial.round_root _
  | some j => exact Trial.round_leaf _ _

end Scanner

namespace Floorplan

variable (A) (p : Floorplan K I) (s : Scanner K I J)

/-- We read at the stand raised by the brush fee. -/
def test (v : Place ℚ) (n : ℕ) (i : I n) (t : s.tooth n i) :=
  grate (A.D.X (dark n)) ((s.b.c n i).F t) p.x p.y ((p.standRows v) n i).1

abbrev Ink (v : Place ℚ) := (A.ink.F I).W (p.stand v)

variable {A p} (a : p.Safe) (v : Place ℚ)

def seen (y : p.Ink A v) : A.Tracing I :=
  fun ω i => (A.T.rep (h.readEtch q (a.stand A v) y) ω i).val

/-- Finite pulses read low around the stand. -/
def Whisper (cap : ℕ → ℝ) (z : p.Ink A v) : Prop :=
  ∀ᶠ ω in A.T.env, ∀ i t, ∃ x ∈ A.dye.low (mg (A.T.idx ω)) (p.standRows v _ i).1 (cap (A.T.idx ω)),
    seen h q a v z ω i - x ∈ p.test A s v (A.T.idx ω) i t

/-- Strand ink reads as trial sample times signal. -/
def Follows (j : Option J) (ray : A.Tracing I) (y : p.Ink A v) : Prop :=
  ∀ᶠ ω in A.T.env, ∀ i t,
    seen h q a v y ω i - s.pitch j _ ⟨i,t⟩ • ray ω i ∈ p.test A s v (A.T.idx ω) i t

/-- Raw horizontal defect in trial form, for a family of rays.
Each strand shadows the product; the discrepancy shadows low;
the inscription g lives in the hall, over all places. -/
def Imprint (cap : ℕ → ℝ) (ray : Place ℚ → Option J → A.Tracing I) : Prop :=
  ∃ g : (A.ink.F I).W p.hall, ∀ v ∈ p.S,
  ∃ w : (A.ink.F I).W (p.wingtip v), ∃ y : Option J → p.Ink A v,
    (∀ j, Follows h q s a v j (ray v j) (y j)) ∧
    ∀ h₁ h₂, Whisper h q s a v cap
      (y none - (∑ j, y (some j)) - ((A.ink.F I).Wup h₁ g + (A.ink.F I).Wup h₂ w))

end Floorplan

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
