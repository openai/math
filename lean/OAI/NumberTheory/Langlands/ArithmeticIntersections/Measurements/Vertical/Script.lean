module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Model
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.StageState

/-!
# Scripted vertical system

The vertical system to be constructed will use the assembled model
at the bottom world of each state stage, and a sample-wise family
of upgrade states (here called a script).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

/-- Our choice for the "upgrade" field. -/
structure Script where
  upgrade {p : ℕ} [Fact p.Prime] {N M : Type} [Nontrivial N] [Finite M]
    (c : LocalScene p N) (P : UpgradeProgram p M) (a : Apt N) (t : ℝ)
    (r : P.R → QpBar p) (b : ℝ) : State c.D.data M

/-- Change the predicate by equality, leaving the data fields unchanged. -/
def rehold {f g : Book N → Set L → Prop} (h : f = g) (S : Spectrum p f) : Spectrum p g where
  A := S.A
  bit := S.bit
  bit_empty := S.bit_empty
  bit_univ := S.bit_univ
  bit_compl h1 := S.bit_compl (by rwa [h])
  bit_inter h1 h2 := S.bit_inter (by rwa [h]) (by rwa [h])
  cuts := S.cuts
  proj_smul := S.proj_smul
  norm_proj_le := S.norm_proj_le
  glue := S.glue
  half_iff := S.half_iff
  copy h1 h2 := by rw [← h]; exact S.copy (by rwa [h]) h2
  copied h1 h2 := S.copied (by rwa [h]) (by rwa [h])
  rel := S.rel
  rel_bit h1 h2 := S.rel_bit (by rwa [h]) (by rwa [h])
  rel_scalar := S.rel_scalar
  rel_add := S.rel_add
  rel_mul := S.rel_mul
  rel_proj := S.rel_proj
  rel_symm := S.rel_symm
  secant := S.secant

variable [RawLaw] [Assembly.Theorem] [Process] [Helpers]

def stateSpectrum [Nontrivial N] [Finite L] [Nonempty L]
    (U : Ultrafilter ℕ) (hU : U.toFilter ≤ atTop)
    (c : ℕ → LocalScene p N) (x : ∀ n, State (c n).D.data L) : Spectrum p (holds U c x) :=
  rehold (stateStage_holds hU c x)
    ((stateStage hU c x).model.spectrum (stateStage_proper hU c x))

@[instance_reducible]
def Script.system (s : Script) : VerticalSystem where
  spectrum := stateSpectrum
  upgrade := s.upgrade

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
