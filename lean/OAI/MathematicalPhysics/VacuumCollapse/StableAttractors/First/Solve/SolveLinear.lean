module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Channel -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic

/-!
# Solver from energy estimates

For application at [V] D11: solve on sequences from coercivity
(with a symbol as test), regularizer and some Lipschitz estimates
(`Energy`). Here the constants can themselves vary within the
gauge. No linearity assumption on `F` is needed in these results.
Implemented via `Galerkin`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

public section
noncomputable section

variable {k : ℋ ℕ} {F : ℋ (Met → Met)} {m : ℝ} {C : ℋ ℝ} {r : DSS.Regime}
  {b : ℋ (PDO.Symb 4)}

/-- Solve at high level. -/
theorem solve
    (hk : Ev (0 < k)) (hm : 20 ≤ m)
    (hF : Ev (FLip k m F))
    (hb : r.S (2 * m) 1 b) (hbs : Ev (DSS.realSym b ∧ DSS.echoSym k b))
    (hl : r.g.Dom C 1) (hpos : Ev (0 < C))
    (h : Ev (Strong k m (DSS.op b) F (1 / C)))
    (hs : Ev (∃ R, Sep k m (DSS.op b) R (1 / C) ∧ Reg k m R C))
    (y : ℋ Met) (hy : Ev (Has k m y)) :
    ∃ f : ℋ Met, Ev (Has k m f ∧ F f = y) ∧
      r.g.Dom (Mn k m f) (Mn k m y) := /-impl-/ by
  obtain ⟨D, d, a⟩ := op_clear hb hbs
  have u : Ev (∃ f, Has k m f ∧ F f = y ∧ Mn k m f ≤ C * D * Mn k m y) := by
    evt [hk, hF, hpos, h, hs, hy, a]
    obtain ⟨_, hs, hr⟩ := hs
    rw [← loud_iff (fun _ => a.reg) (fun f u => (hF.1 f (u m)).2)] at h
    rw [a.sep_iff hr] at hs
    exact h.solve hk ((by norm_num : (10 : ℝ) ≤ 20).trans hm) hpos hF a hs hr hy
  obtain ⟨f, v⟩ := Ev.exists_iff.mp u
  exact ⟨f, v.mono (fun z => ⟨z.1, z.2.1⟩), dom_of_bound hl d (v.mono fun z => z.2.2)⟩

-- Keep signature symmetric with `solve`; hk and hm are unused here.

set_option linter.unusedVariables false in
/-- A priori estimate at any lower level with one derivative of slack. -/
theorem prior {s : ℝ}
    (hk : Ev (0 < k)) (hm : 20 ≤ m)
    (hF : Ev (FLip k m F))
    (hb : r.S (2 * s) 1 b) (hbs : Ev (DSS.realSym b ∧ DSS.echoSym k b))
    (hl : r.g.Dom C 1) (hpos : Ev (0 < C))
    (h : Ev (Strong k s (DSS.op b) F (1 / C)))
    (hs : s ≤ m - 1)
    (f : ℋ Met) (hf : Ev (Has k m f)) :
    r.g.Dom (Mn k s f) (Mn k s (F f)) := /-impl-/ by
  obtain ⟨_, d, a⟩ := op_clear hb hbs
  apply dom_of_bound hl d
  evt [hF, hpos, h, hf, a]
  rw [← loud_iff (fun _ => a.reg) (fun f u => (hF.1 f (u m)).2)] at h
  exact h.prior hs hpos hF a.toPairBd hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
