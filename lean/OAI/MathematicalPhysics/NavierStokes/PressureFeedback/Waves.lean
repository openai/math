module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SymbolAlgebra.Definition
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.StackedCells
public import OAI.Analysis.AsymptoticField.GaugeSpace.DualNumberCell
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities

/-!
# Wave computation in the frozen hierarchy

Shared interface at the two switches of Paper III RF.e2.
We separate the computation with the calibrated waves (input here) from
the stability comparison with the actual stack solution.

* The early (E) solution is the forward cascade without probes.
* The final fast solution (F) superposes the linearization of the seed with
  the actuator. A leading growing wave approximates it up to seed size.
* The late (L) solution receives a mixed second-order self-interaction of the
  seed and that growing wave, and returns the resulting stress.
  We only need the probe average of this cross term: the second harmonic
  itself does not contribute to leading order.

The L solution needn't vanish exactly in the early interval; we also don't
insist that the final stress used in the return equals the mixed stress:
there can be e.g. a small initial subtraction.

Using dual numbers for the mixed equations lets us reuse the linearly varied
expressions `lin`, `linStress`, instead of introducing a separate definition
of each second derivative.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback
open DifferentialLayer Analysis.AsymptoticField

namespace DifferentialLayer.Stack

/-- Seed in the final cell (state and launch covector). -/
structure Seed (A : Type) where
  state : State A
  cov : Vec A

/-- Use in just one cell. -/
def Seed.only {A : Type} [AddCommGroup A] {J : ℕ} (b : Seed A) (i : Fin (J + 1)) : Vec A × State A :=
  if i = Fin.last J then (b.cov, b.state) else 0

end DifferentialLayer.Stack

open SymbolAlgebra Expo

/-! ## Weights -/

namespace FirstVariation

/-- The log-amplitude offset `k-gain/2` for the seed. `k` is the positive
final wavenumber exponent. -/
def logSeed [Params] (k : ℝ) : ℝ := k - gain / 2

abbrev fee [p : Params] : ℝ := p.B 813
abbrev blank [p : Params] : ℝ := p.B 880

variable [Params] [Scale]

abbrev Rise := 𝓡 → AsymptoticVector3 → ℝ

/-- Late contribution is suppressed in the first half of the growth. -/
def after (rise : Rise) : Rise :=
  fun t x => if rise t x ≤ gain / 2 then -blank else 0

end FirstVariation

open FirstVariation

theorem FirstVariation.jump {l r m : ℝ} (h : l ≤ r) :
    Monotone (fun x => if x ≤ m then l else r) := by
  intro x y hxy
  dsimp
  split_ifs with a b b
  · exact le_rfl
  · exact h
  · exact (a (hxy.trans b)).elim
  · exact le_rfl

namespace SymbolAlgebra.A.GoodWeight

variable [Scale] {I : Type} {D : Dom I} {r : Rise}

theorem comp (h : GoodWeight D r) {f : ℝ → ℝ} (hf : Monotone f) :
    GoodWeight D (fun t x => f (r t x)) where
  bound := by
    obtain ⟨b, hb⟩ := h.bound
    refine ⟨max (-f (-b)) (f b), fun t ht x hx => ?_⟩
    obtain ⟨lo, hi⟩ := abs_le.mp (hb t ht x hx)
    rw [abs_eq_max_neg]
    exact max_le ((hf hi).trans (le_max_right ..))
      ((neg_le_neg (hf lo)).trans (le_max_left ..))
  causal t ht x hx s hs := hf (h.causal t ht x hx s hs)
  stable t ht x hx s hs y hy := congrArg _ (h.stable t ht x hx s hs y hy)

theorem after [p : Params] (h : GoodWeight D r) :
    GoodWeight D (after r) :=
  h.comp (jump (neg_nonpos.mpr (p.B_pos _).le))

end SymbolAlgebra.A.GoodWeight

/-! ## Cascades and crossing -/

namespace FirstVariation

variable [Params] [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {D : Dom I}

/-- No probe average. -/
def tone (probe : I) (a : A D) : Prop :=
  A.avg probe a = 0

variable {J : ℕ}

/-- The early cascade. -/
structure Early (D : Dom I) (J : ℕ) where
  F : Fin (J + 2) → Defo (A D)
  X : Fin (J + 1) → State (A D)

structure EarlyOK (probe : I) (s : Stack (A D) J) (center : Frame (A D) J)
    (budget : ℝ) (e : Early D J) : Prop where
  child : ∀ i, (s.cell i).linChild (center.F i.castSucc) (center.X i).1
      (e.F i.castSucc) (e.X i).1 = e.F i.succ
  eqn : ∀ i, (s.cell i).lin (center.F i.castSucc) (center.X i).1
      (e.F i.castSucc) 0 0 (e.X i) = 0
  F_le : ∀ i, (Gauge.norm _).defo.B (e.F i) budget
  X_le : ∀ i, (Gauge.norm _).state.B (e.X i) budget
  F_quiet : DPred (A.Indep probe) (e.F (Fin.last J).castSucc)
  X_quiet : SPred (A.Indep probe) (e.X (Fin.last J))

/-- The late cascade. In cell units, these contributions are to be multiplied
by (local wavelength)⁻². `S i` is the outgoing stress of cell `i`. -/
structure Late (D : Dom I) (J : ℕ) where
  X : Fin (J + 1) → State (A D)
  S : Fin (J + 1) → Mat3 (A D)

structure LateOK (probe : I) (s : Stack (A D) J) (center : Frame (A D) J)
    (rise : Rise) (budget : ℝ) (l : Late D J) : Prop where
  eqn : ∀ i : Fin J, (s.cell i.castSucc).lin (center.F i.castSucc.castSucc)
      (center.X i.castSucc).1 0 (l.S i.succ) 0 (l.X i.castSucc) = 0
  stress : ∀ i : Fin J, (s.cell i.castSucc).linStress (center.F i.castSucc.castSucc)
      (center.X i.castSucc).1 0 (l.S i.succ) (l.X i.castSucc).1 = l.S i.castSucc
  X_le : ∀ i, (A.amp (after rise)).state.B (l.X i) budget
  S_le : ∀ i, (A.amp (after rise)).mat3.B (l.S i) budget
  X_quiet : SPred (A.Indep probe) (l.X (Fin.last J))

structure SeedOK (k : ℝ) (b : DifferentialLayer.Stack.Seed (A D)) : Prop where
  X_le : (Gauge.norm _).state.B b.state (logSeed k + fee)
  m_le : (Gauge.norm _).vec.B b.cov (logSeed k + fee)

/-- Response with the seed. -/
structure Fast (D : Dom I) where
  X : State (A D)
  lead : State (A D)

/-- The two switches. `c` is the final cell; `F`,`v` center deformation and
cell velocity; `dF`,`dv` their early variations; `lX`,`lS` the late state and
stress output in physical units; `pulse` the actuator launch in cell units.
`freq` here denotes inverse wavelength. -/
structure Crossing (probe : I) (c : Cell (A D)) (k : ℝ) (rise : Rise) (freq : A D)
    (F : Defo (A D)) (v : Vec (A D))
    (b : DifferentialLayer.Stack.Seed (A D)) (pulse : Vec (A D))
    (dF : Defo (A D)) (dv : Vec (A D)) (f : Fast D)
    (lX : State (A D)) (lS : Mat3 (A D))
    (budget : ℝ) : Prop where
  pulse_le : (Gauge.norm _).vec.B pulse (logSeed k + budget)
  X_tone : SPred (tone probe) f.X
  X_le : (A.amp rise).state.B f.X (logSeed k + budget)
  err_le : (Gauge.norm _).state.B (f.X - f.lead) (logSeed k + budget)
  eqn : c.dual.lin (FirstVariation.both F dF)
    (FirstVariation.both v dv) 0 0 (FirstVariation.both b.cov pulse)
    (FirstVariation.both b.state f.X) = 0
  cross : SPred (tone probe) (FirstVariation.var (c.dual.lin
    (FirstVariation.both F 0) (FirstVariation.both v f.lead.1) 0 0
      (FirstVariation.both b.cov 0) (FirstVariation.both b.state (freq ^ 2 • lX))))
  stress : (Gauge.norm _).mat3.B
    (FirstVariation.var (c.dual.linStress (FirstVariation.both F 0)
      (FirstVariation.both v f.lead.1) 0 0
      (FirstVariation.both b.state.1 (freq ^ 2 • lX.1))) - freq ^ 2 • lS)
    (2 * k - blank + budget)

/-- Certificate for the leading response, without the true return calculation. -/
def Trial (probe : I) (s : Stack (A D) J) (center : Frame (A D) J)
    (k : ℝ) (rise : Rise) (b : DifferentialLayer.Stack.Seed (A D)) (pulse : Vec (A D))
    (e : Early D J) (f : Fast D) (l : Late D J) (σ : ℝ) : Prop :=
  let i := Fin.last J
  EarlyOK probe s center (σ + fee) e ∧ LateOK probe s center rise (σ + fee) l ∧
  Crossing probe (s.cell i) k rise (s.ei i.castSucc)
    (center.F i.castSucc) (center.X i).1
    b pulse (e.F i.castSucc) (e.X i).1 f (l.X i) (l.S i) (σ + fee)

end FirstVariation
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
