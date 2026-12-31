module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Tablet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp

/-! Matching scalar pulses in the rectangle and cohomological presentations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

structure Canvas (A : Stage K) (p : ℕ) [Fact p.Prime] (T : Tablet K A.E.R) where
  ink (n : ℕ) (d : Panel K) : ((A.spools.warp p).F n).W (rect d) ≃ₗ[A.E.R] T.X n d
  even (n) {d e} (le : d ≤ e) (v) (w) : v.val = w.val →
    (ink n d v).val = (ink n e w).val
  down {m n} (le : m ≤ n) (d) (v) :
    T.down le (ink n d v) = ink m d (((A.spools.warp p).W (rect d)).down le v)
  stroke (n) {x y} (hne : x ≠ y) {e : Seam K} (hp : 0 ≤ e) (hc : HasCompactSupport e) (d) (v) :
    (ink n d v).val ∈ T.j n x y e ↔ v.val ∈
      ((A.spools.warp p).F n).W (rect d - seam x y e)


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
