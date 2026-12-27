module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Vessel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Reads.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Spike

/-!
# Sharp-cutoff estimates with just early inputs
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open BSDSpec.Abelian

open Cut

variable {K : Type} [Field K] [NumberField K] {A : Points K}

namespace EarlyReady

variable {m : ℂ → ℝ} {δ : ℝ} {X : Points ℚ}

lemma tail_one (h : EarlyReady A m 1 X) : Tail (error A) :=
  h.lees.squall.tail

variable (h : EarlyReady A m δ X)
include h

lemma phases : Phases m := h.shoal.phases

lemma reads : Reads (error A) (Z m) := h.lees.reads

lemma tail : Tail (error A) := (h.lees.gust h.taut).tail

lemma support (d : ℝ) (hd : 0 < d) (hoff : Off m d) :
    Full (Z m) ∧ ∀ u : ℝ, 0 < u → Full (increment (Z m) u) := by
  obtain ⟨_,b,-⟩ := h.banker
  exact b.support (h.quiet _) hd hoff

end EarlyReady

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
