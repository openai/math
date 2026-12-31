module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBase

/-!
# Covariance transport hypothesis with atlas packing

Compare `Stat.Rf.TorusModel` for a single torus:
we still have torus symbols on both wave branches. But the actual
covariance is obtained by **compressing** to the packed space;
the generator's next-order description is also only required after
compression. This works because to principal order the symbols
already respect the splitting (synchronization on overlaps).

For the stress test we insert exactly one chart window: it comes
from evaluating with one weighted and one unweighted slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I] {X : Indices}

structure PairTransport (p : StageSetup Y I X) (q h : Hy (ℝ → MSym 3 I I)) : Prop where
  reg : HomGood 0 h
  expansion (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    FIO Y .wide sharp (-1) (p.cell.proj ∘ₗ
      (p.base.H t - qt 0 (homCut (p.base.G t 0 + h t))) ∘ₗ p.cell.proj)
  projected : Ev (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z,
    joined (pcut Y) z.1 ≠ 0 → z.2 ≠ 0 →
      p.base.wave i t 0 z * p.base.covDefect h q t z * (p.base.wave i t 0 z)ᴴ = 0)

section
variable [Freq]
local notation "N" => Freq.N

/-- Physical spectrum, before compression. -/
structure PairModel (p : StageSetup Y I X) (q : Hy (Spectrum I)) : Prop where
  rapid (i : Bool) : TRapidSym 0 (q i)
  band : ∃ a b : ℝ, 0 < a ∧
    Ev (∀ i t z, q i t z ≠ 0 → eucl z.2 ∈ Set.Icc (a * N) (b * N))
  amplitude (i : Bool) (t : Hy ℝ) (z : Hy (PS 3)) : ‖q i t z‖ ≲ 1
  wave : Ev (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z, z.2 ≠ 0 →
    p.base.wave i t 0 z * q i t z * (p.base.wave i t 0 z)ᴴ = q i t z)
  sync : Ev (∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
    Synced Rad.buffer p.cell p.cell (qsum q t))
  transport : ∃ h : Hy (ℝ → MSym 3 I I), PairTransport p (qsum q) h
  mean (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    OBall sharp (vsob 1) (p.base.d t + p.base.principalStress N t
      (fun z => joined (pcut Y) z.1 • qsum q t z)) N⁻¹

/-- Encoding the packed spectrum via a single (possibly rough)
symbol for use in the renderer. Only the quantized, capped
target is meaningful. -/
structure Played (p : StageSetup Y I X) (q q' : Hy (Spectrum I)) : Prop where
  eq : Ev (∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
    lpLow (N ^ 2) ∘ₗ qt 0 (qsum q' t) ∘ₗ lpLow (N ^ 2) =
    lpLow (N ^ 2) ∘ₗ p.cell.proj ∘ₗ qt 0 (qsum q t) ∘ₗ p.cell.proj ∘ₗ lpLow (N ^ 2))

end

/-- As `Ready`, but also with spectrum and transport assumptions. -/
inductive SpecReady [Freq] (Y : Mfd 3) [Pack Y] {I : Type} [Fintype I] :
    {X : Indices} → Hy (Sys I X) → Hy (Spectrum I) → Prop
  | intro {X : Indices} (p : StageSetup Y I X) (q q' : Hy (Spectrum I))
      (hp : Valid p) (hq : PairModel p q) (h : Played p q q') : SpecReady Y p.sys q'

abbrev backendSpec (Y : Mfd 3) [Pack Y] : Spectral where
  model := SpecReady Y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
