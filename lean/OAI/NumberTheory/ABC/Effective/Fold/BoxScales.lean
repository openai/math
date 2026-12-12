module

public import OAI.NumberTheory.ABC.Effective.Params
public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.ABC.Assembly.Setup

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC.Transport

/-- Scales on the geometric grid. We work with *log* sizes as in
`ABC.Transport.Box`. -/
structure Plan (p : Params) where
  start : ℝ
  hub : ℝ
  far : ℝ
  pad : ℝ
  grid_hub : ∃ j, hub = Expansion.level p.s start j
  grid_far : ∃ j, far = Expansion.level p.s hub j
  grid_pad : ∃ j, pad = Expansion.level p.s hub j
  bounds :
    start = 512 * (p.s : ℝ) ^ 196 ∧
    (p.s : ℝ) ^ 214 ≤ hub ∧ hub ≤ 2 * (p.s : ℝ) ^ 214 ∧
    10 * p.H / p.k ≤ far ∧ far ≤ 2 * (10 * p.H / p.k) ∧
    p.X ^ 100 ≤ pad ∧ pad ≤ 2 * p.X ^ 100

/-- Put the scales on the grid. -/
theorem plan (p : Params) : Nonempty (Plan p) := by
  obtain ⟨B, gB, Blo, Bhi⟩ := ABC.Assembly.exists_grid_scale
    (u := 512 * (p.s : ℝ) ^ 196) (x := (p.s : ℝ) ^ 214)
    p.one_le_s (by have := p.s_pos; positivity) (by scl only [p.s_lo])
  have hB : 0 < B := (pow_pos p.s_pos _).trans_le Blo
  obtain ⟨F, gF, Flo, Fhi⟩ := ABC.Assembly.exists_grid_scale (x := 10 * p.H / p.k)
    p.one_le_s hB (by scl only [p.bounds, Bhi])
  obtain ⟨L, gL, Llo, Lhi⟩ := ABC.Assembly.exists_grid_scale (x := p.X ^ 100)
    p.one_le_s hB (by scl only [p.bounds, Bhi])
  exact ⟨⟨_, B, F, L, gB, gF, gL, rfl, Blo, Bhi, Flo, Fhi, Llo, Lhi⟩⟩

end OAI.NumberTheory.ABC.Effective.Fold
