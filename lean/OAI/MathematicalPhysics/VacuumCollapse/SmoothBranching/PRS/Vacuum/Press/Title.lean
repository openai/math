module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Catalog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicGoal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.PressImprint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Links

/-!
# Local high-probability laws for station candidates

Single, pair, and cross-station assertions. The roots satisfy a criterion
with (essentially) only station data, not the other parameters and choices
going into these assertions. The links here are path joins with controlled
metrics along them. This is part of the component argument in place
of global alignment in PRS I.K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Render.ModuleShortcut
open Cyl Set Filter

open Studio Filter
open scoped unitInterval Topology

local notation "N" => Freq.N

variable [Tape]

/-- Any root condition as a predicate on metrics, keeping
the knobs and the dice explicit. -/
def Reads (n : ℝ) (t : Tune) (l : ℕ) (c : Chart) (d : Core)
    (P : ℕ) (ω : Roll n) (h : Tensor) : Prop :=
  let X := poster n t c d P ω
  ∃ y, Imprint n t l d P X y ∧ readPrint d X y = h

/-- Cross-links of roots in the two sets. -/
def Bridge (k : ℕ) (S R R' : Tensor → Prop) : Prop :=
  ∀ h, R h → ∀ h', R' h' → (cdGauge k).Links S h h'

/-- Background conditions for successful station laws.
Use along with membership of the macro datum and the
guard on the chart and the raw period. -/
structure Frame [Freq] (C : Hy Calendar) (t : Tune)
    (k : ℕ) (M : Hy ℝ) (P : Hy ℕ) : Prop where
  cal : Calendar.Classic C
  cap : Ev (C.α = 2)
  tune : t.Good
  ag : t.ag = Tape.ag
  delta : t.δ = Tape.δ
  level : k + 110 ≤ t.k
  high : Ev (2 ≤ M)
  low : M ≲ₛ 1
  dvd : Ev (C.p ∣ P)

/-- Local high-probability laws.
Each readout and each link statement is internal.
Tests and raw regularity hold along links; we need no
continuous dependence on the stations or the dice. -/
class Title : Prop where
  station [Freq] [Later] {C : Hy Calendar} {t : Tune} {k : ℕ} {M : Hy ℝ}
      {P : Hy ℕ} {d : Hy Core} {c : Hy Chart} :
    Frame C t k M P → Guard C.K c P → Ev (d ∈ C.K) →
    ∀ m i : ℕ, 2*i+1 ≤ t.k →
    ∀ᶠ (ω : Family Dice) in odds, Ev (
      (∃ h, Reads N t C.l c d P ω h) ∧
      (∀ h, Reads N t C.l c d P ω h → Goal k m P M d.g h ∧
          Anchorage N i d C.l t.δ (Tape.master N c P) ω h) ∧
      ∀ y, Imprint N t C.l d P (poster N t c d P ω) y →
        (cdGauge (t.k + 20)).mem (poster N t c d P ω y))
  pair [Freq] [Later] {C : Hy Calendar} {t : Tune} {k : ℕ} {M : Hy ℝ}
      {P : Hy ℕ} {d : Hy Core} {c : Hy Chart} :
    Frame C t k M P → Guard C.K c P → Ev (d ∈ C.K) → ∀ m : ℕ,
    ∀ᶠ ω in gauss (Bool × NoiseSlot) 1, Ev (Bridge k (Goal k m P M d.g)
      (Reads N t C.l c d P (fun i => ω (false,i)))
      (Reads N t C.l c d P (fun i => ω (true,i))))
  interval [Freq] [Later] {C : Hy Calendar} {t : Tune} {k : ℕ} {M : Hy ℝ}
      {P : Hy ℕ} {d : Hy (I → Core)} {c : Hy Chart} :
    Frame C t k M P → Guard C.K c P →
    Ev (∀ s, d s ∈ C.K) → Ev (∀ s, C.macroG.Tendsto d (𝓝 s) (d s)) →
    (∀ s : Hy I, Nearby C (d s) (d 0)) → ∀ m : ℕ,
    ∀ᶠ (ω : Family Dice) in odds, Ev (Bridge k (fun h => ∃ s, Goal k m P M (d s).g h)
      (Reads N t C.l c (d 0) P ω)
      (Reads N t C.l c (d 1) P ω))
  double [Freq] [Later] {C : Hy Calendar} {t : Tune} {k : ℕ} {M : Hy ℝ}
      {P : Hy ℕ} {d : Hy Core} {c : Hy Chart} :
    Frame C t k M P → Guard C.K c P → Guard C.K c (2*P) →
    Ev (d ∈ C.K) → ∀ m : ℕ,
    ∀ᶠ (ω : Family Dice) in odds, Ev (Bridge k (Goal k m (2*P) M d.g)
      (Reads N t C.l c d P ω)
      (Reads N t C.l c d (2*P) ω))
  cross (g : Freq) [Freq] [Later] {C : Hy Calendar} {t : Tune} {k : ℕ} {M : Hy ℝ}
      {P : Hy ℕ} {d : Hy Core} {c c' : Hy Chart} :
    Frame C t k M P → Guard C.K c P → (letI : Freq := g; Guard C.K c' P) →
    Ev (d ∈ C.K) → Ev (N ≤ g.«N») → Tiny (g.«N» - N) → Tiny (c'.B - c.B) →
    Ev (c'.m = c.m) → ∀ m : ℕ,
    ∃ ρ : Family (Slot N → Slot g.«N»), Ev (Function.Injective ρ) ∧
    ∀ᶠ (ω : Family (@Dice g)) in @odds g, Ev (Bridge k (Goal k m P M d.g)
      (Reads N t C.l c d P (ω ∘ ρ))
      (Reads g.«N» t C.l c' d P ω))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Press
