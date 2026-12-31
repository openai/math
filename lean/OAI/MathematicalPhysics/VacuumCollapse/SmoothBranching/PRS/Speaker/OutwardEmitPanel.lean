module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardSpeaker

/-!
# Machine facts for speakers

Interfaces with the machine wellposedness / stability theories.
For the metric band and the two auxiliary machines.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set EAlg Micro Ha WJ Ground Ultra
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- High control of actual bare coefficients on a time interval. -/
structure Cushion (r : ℝ) (T : Set ℝ) (L : Hy (Ground (LC I ℝ))) : Prop where
  span : Span T
  isOpen : IsOpen T
  per : Ev (L.Per T)
  iso : L ≲g[Iso 200020 T] 1
  ws : L ≲g[WS r 0 T] 1
  safe : ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ u ∈ K, Reduced.Good u) ∧
    Ev (∀ t ∈ T, ∀ x, ∃ u ∈ K, (L t x).a = Reduced.psym u)
  rim : Ev (∀ z : V 4, z 0 ∈ T → rad (sp z) = 0.12 →
    ∃ u, Reduced.Good u ∧ (L.uncurry z).a = Reduced.psym u ∧
      (Cone.ofSlice (Reduced.decode u)).temporal (-grad (fun y => rad (sp y)) z))

/-- Facts invariant under changing machine extension. -/
structure SameAir [DecidableEq I] (P : ℝ) (l m : Machine I) : Prop where
  gap (β : ℝ) :
    Green.Gap (hall.state 32 0) (l.monoMap hall P) (β * P) ↔
      Green.Gap (hall.state 32 0) (m.monoMap hall P) (β * P)
  fast (β : ℝ) :
    Green.Past (hall.state 32 0) (l.monoMap hall P) (β * P) =
      Green.Past (hall.state 32 0) (m.monoMap hall P) (β * P)
  cold (s α : ℝ) : l.Cold hall P s α ↔ m.Cold hall P s α

theorem SameAir.zero [DecidableEq I] {P : ℝ} {l m : Machine I} (h : SameAir P l m) (β : ℝ) :
    l.Zero hall P 32 β ↔ m.Zero hall P 32 β := by
  unfold Machine.Zero
  rw [h.fast]

/-- Control of stationary coefficients. -/
structure Tuned (P r : ℝ) (l : Machine I) : Prop where
  post : l.Post hall P r
  cd : l.lc.Class 300000 univ
  per : l.lc.Per univ

-- Use binders in each class field; Panel does not depend on I.

class Panel : Prop where
  accepts : hall.Accepts outerStencil

  fits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {T : Set ℝ} {v : Ground E} {s : ℝ} :
    Span T → 20 ≤ s → (Wave s T).mem v →
    (hall.FitsOn T v ↔ Supported T v)

  regular {I : Type} [Fintype I] {r : ℝ} {T : Set ℝ} {L : Hy (Ground (LC I ℝ))} :
    Machine.threshold ≤ r → Cushion r T L →
    ∃ C : ℝ, Ev ((mkActual L).Regular hall r T C)

  upper {I : Type} [Fintype I] {P r s : ℝ} {T : Set ℝ}
      {L₀ : Ground (LC I ℝ)} {L : Hy (Ground (LC I ℝ))} :
    (mkActual L₀).Post hall P r → s ≤ r + 1 →
    Cushion r T L → Icc 0 P ⊆ T →
    L - L₀ ≺₀g[Iso 200020 T] 1 → L - L₀ ≺₀g[WS r 0 T] 1 →
    (mkActual L₀).Upper hall P r s (mkActual L) (Icc 0 P)

  panel {k : ℕ} {S : Speaker} {P r : ℝ} :
    S.Valid k univ → S.Periodic P → 500000 ≤ k → 1 ≤ P →
    Machine.threshold ≤ r → r + 20 ≤ k →
    Tuned P r S.band ∧ Tuned P r S.cb ∧ Tuned P r S.xb

  congr {I : Type} [Fintype I] [DecidableEq I] {P r r' : ℝ} {L L' : Ground (LC I ℝ)} :
    Tuned P r (mkActual L) → Tuned P r' (mkActual L') →
    (∀ t x, rad x < 0.121 → L t x = L' t x) →
    SameAir P (mkActual L) (mkActual L')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker
