module

public import OAI.NumberTheory.BSD.C05.Grid.Select.ShiftLaw
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic
public import OAI.NumberTheory.BSD.C05.Env.Basic
public import OAI.NumberTheory.BSD.C05.Grid.Raise.LexVal

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05


/-- Insert a shift in tier axes (padding out by zeros in the first color). -/
def Tier.embed (t : Tier) (b : Type) {ι : Type} (g : Bool → Herm ι ℝ) :
    DWidth (t.axes b ι ι) :=
  DWidth.pad (.pair (g false) (g true)) (t.left b ι ι)

open Filter Topology
variable (M : MarkAlg) (A : Env) {b : Type} [Finite b] (Y : Pad b A.C)
  {ι : Type} [Finite ι]

structure StageDiagrams (s : ShiftStage.{0} ι) where
  lane : (s.P false).Ω → FFam M ι ι Y
  step : (s.P true).Ω → GFam M ι ι Y
  lane_reg w t : ((lane w).tier t).Reg A.scalars
  step_reg w t : ((step w).tier t).Reg A.scalars
  lane_vol w t f W : (((lane w).tier t).cell f W).vol =
    (s.P false).mass w * f.val.cap (W + t.embed b (s.g false w))
  compare (t : Tier) {v : GDiag M (t.axes b ι ι) A.C → ℝ} (h : LexVal v) :
    ∑ w, v (((lane w).tier t).tiny) ≤ ∑ w, v ((step w).tier t)

variable {M A Y}

/-- Steps too have an asymptotic volume formula, in ℓ¹. -/
def StepVolumes {s : ℕ → ShiftStage.{0} ι} (d : ∀ n, StageDiagrams M A Y (s n)) : Prop :=
  ∀ t f W, Tendsto (fun n => ∑ w, |((((d n).step w).tier t).cell f W).vol -
      ((s n).P true).mass w * f.val.cap (W + t.embed b ((s n).g true w))|) atTop (𝓝 0)

variable (M A Y)

/-- A shift law coupled to diagrams. -/
def HasDiagrams (β C : ℝ) (ι : Type) [Fintype ι] : Prop :=
  ∃ s : ℕ → ShiftStage.{0} ι, ShiftLaw s β C ∧
    ∃ d : ∀ n, StageDiagrams M A Y (s n), StepVolumes d

end OAI.NumberTheory.BSD.C05
