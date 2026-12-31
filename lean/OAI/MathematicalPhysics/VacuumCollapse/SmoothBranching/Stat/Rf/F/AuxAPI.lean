module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Reply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.WaveTest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel

/-!
# Auxiliary stress and model-making

The inputs are a macro effective slab (within a macro family), a good
longitudinal symbol, and ink painting the initial brightness.

* We want a valid canvas fitting the slab (germs at all slab points).
* We want any good system passing the wave tests for that canvas to
  have a model with the prescribed initial spectrum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open DeckStat Ultra

class AuxAPI : Prop where
  make [Freq] [Later] {f : Hy (ℝ → Slab)} {δ ℓ : Hy ℝ} {a : Hy Long} {μ : Hy Ink}
    (hf : Std 2 f) (hδ : Std 2 δ) (good : ∀ n : ℕ, Ev (Slab.Family f n δ))
    (hℓ : Ev (|ℓ| ≤ δ)) (ha : LongGood a)
    (ink : Ink.Good μ) (paint : Ink.Paint μ (fun x => (f ℓ).f (tx 0 x))) :
    ∃ (r : Reply) (c : Hy Canvas), r.Law ∧ Canvas.Valid r.resp c ∧ Ev (c.Fits (f ℓ) δ a) ∧
      ∀ s : Hy (Sys I layout), Good s → WaveTest c s →
        ∃ q : Hy (Spectrum I), Model s q ∧
          Ev (qsum q 0 = qInit Freq.N (fun x => (f ℓ).u (tx 0 x)) a μ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
