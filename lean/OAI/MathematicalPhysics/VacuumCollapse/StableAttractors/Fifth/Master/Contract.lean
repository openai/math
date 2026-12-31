module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Fit

/-!
# Supply contract for master pumps after tuning

The output matches, to a fixed positive power, an LF- and
epoch-independent positive-helicity goal near the target.
Cost bounds include shifted polarization purity at the finer
caps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- What we claim to supply from a master pump. -/
structure Supply where
  witness : Witness
  output : LF → Tape
  goal : X 3 → ℂ

instance : Inhabited Supply := ⟨⟨0, 0, 0⟩⟩

variable [Epoch]
open Ep (K)

/-- Allowed shift and width-label cap for the output. -/
def Allowed (δ d : ℝ) : Prop :=
  0 ≤ d ∧ d + Ep.a ≤ 0.051 ∧ (δ = 0 ∨ (δ = 0.95 ∧ d + Ep.a ≤ Ep.eps0))

/-- Supplies a deterministic output agreeing with every run where
the oscillator witness is plugged. Moreover:
* plots and sync;
* goal Schwartz and near target (infinitesimal distance);
* output has unit bound and matches the goal lift to fixed
  power accuracy, including polarization purity as prescribed
  by `FitTrace` (at any allowed shift and width-label cap
  with corresponding LF cap);
* higher harmonics pay at least 1/3 socket price. -/
structure Provides (l : ℋ Layout) (s : ℋ Socket) (target : ℋ (X 3 → ℂ))
    (p : ℋ Supply) : Prop where
  cert : Cert l p.witness
  delivers {r : ℋ Run} (hr : HasBank l p.witness r) : K.TSimilar (r.give s) (p.output r.lf)

  plots {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hg : ∀ z : ℋ ℝ, K.PlotDom m z → Zone.bank.Good (f z))
      (hf : Ep.lfView.Plot m f) :
    K.TPlots m (fun z => p.output (f z))
  sync {f f' : ℋ LF} (hf : Zone.bank.Good f) (hf' : Zone.bank.Good f')
      (τ : Ep.RefTime) (h : Zone.bank.Agrees τ f f') :
    τ.TSync (p.output f) (p.output f')

  rapid : ordinary.Rapid p.goal 1
  approx (y : ℋ (X 3)) : Cv (p.goal y - target y) 0

  fit {δ d : ℝ} {f : ℋ LF} (hd : Allowed δ d) (hf : Ep.LFGood (d + Ep.a) 1.005 f) :
    FitTape s δ d 0 (p.output f)
  error {δ d : ℝ} {f : ℋ LF} (hd : Allowed δ d) (hf : Ep.LFGood (d + Ep.a) 1.005 f) (i : ℋ ℤ) :
    FitTrace s δ d (0.00001 * Ep.a) (p.output f i - fundamental (s.liftPos p.goal))
  high {f : ℋ LF} (hf : Zone.bank.Good f)
      (c : ℝ) (hc : Ev (c ≤ s.price / 3))
      (i n : ℋ ℤ) (hn : Ev (n ≠ 1 ∧ n ≠ -1)) :
    K.Pays c (p.output f i n)

/-- A simultaneous prescription for all installed master banks. -/
def Solutions (P : ℋ (Addr → Socket → (X 3 → ℂ) → Supply)) : Prop :=
  ∀ (r : ℋ Addr) (s : ℋ Socket) (t : ℋ (X 3 → ℂ)), Valid s t →
    Installed (layout r s t) → Provides (layout r s t) s t (P r s t)

/-- Simultaneous choice. Validity in `Master.Solution`. -/
@[no_expose] def supply : ℋ (Addr → Socket → (X 3 → ℂ) → Supply) :=
  @Classical.epsilon _ _ Solutions

theorem solutions_of_exists
    (h : ∃ P : ℋ (Addr → Socket → (X 3 → ℂ) → Supply), Solutions P) :
    Solutions supply :=
  Classical.epsilon_spec h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
