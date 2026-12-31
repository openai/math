module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Motor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
Movement of the clock coordinates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable (p : Spark g) (z : Fin g.n → ZF K g.ι)

lemma step_low (i : g.d.Low) : direction g z (.inl i) = 0 := rfl

lemma step_high (b : g.d.Block) (i : Fin g.n) :
    direction g z (.inr (g.d.pos (b,i))) =
      if b = g.block then (z i).1.toAdd else 0 := by
  change (g.start z _).1.toAdd = _
  rw [g.start_pos]
  split <;> rfl

lemma first_color (year) :
    (hubOnly p).col p.hub year = p.center ∧
    (fullSpark p).col p.hub year = p.center :=
  ⟨p.colors_hub,p.colors_hub⟩

lemma moved_colors (a year) :
    (shifted p z).col a year =
      g.clock.shift (direction g z) ((fullSpark p).col a year) :=
  p.atTurn_colors _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
