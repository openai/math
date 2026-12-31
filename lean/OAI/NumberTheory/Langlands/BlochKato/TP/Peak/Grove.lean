module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Page
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! Canopy geometry for tap placements: radial line × products of pairs of pages. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor.Branching

abbrev Grove (ι : Type) := Box ℝ (PiLp 2 (fun _ : ι => Page))

def radial {ι : Type} (t : ℝ) : Grove ι := WithLp.toLp 2 (t,WithLp.toLp 2 (fun _ => 0))

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
