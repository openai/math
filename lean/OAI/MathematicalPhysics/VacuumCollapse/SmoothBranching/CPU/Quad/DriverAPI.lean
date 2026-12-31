module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Driver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSignals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase

/-!
# Contract for the gate driver

See Cn, Cs. The driver is an operation on polynomials with tags, used
to program and analyze gate emissions. Same conventions as in the
quartic sources (e.g., last two leaf inputs already conjugated).

* `CanvasOK`: Taylor phase surrogates, limited coefficients and
  precise match on a patch, execution.
* `Run`: valid driver settings. Uses the actual ticket of the cycle.
  Coordinates are relative to its clean gate mark (`scene`).
* `DriverOK`: well-formed polynomial inputs give a well-formed
  output; valuation control on arbitrary unit variable and tag inputs;
  dominant term given by the clean kernel; reader polynomiality;
  execution.
* `DriverAgrees`: comparison to the physical quartic, given a reader
  representing the true field in a window, and given that on a patch
  of interest we have valid evaluation inputs and the leaves
  match to high accuracy.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section

noncomputable section

open Ultra Stab Code EAlg Param Feas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor coefficients limited in YY budget. -/
def Mild (f : Hy (V 4 → E)) : Prop :=
  ∀ s : Hy (Multiset (Fin 4)), ‖Taylor.coeff f s‖ ≲[Budget.level YY] 1

/-- Surrogate `f` in relative coordinates, original field `g` absolute.
Jet match at the mark, and very high accuracy on the patch. -/
structure Match [Scale] (a : Hy (V 4)) (f g : Hy (V 4 → E)) : Prop where
  exactAt : Ev (jnorm quadOrder (fun x => f x - g (a + x)) 0 = 0)
  gap (x : Hy (V 4)) : ‖x‖ ≲[sub] hh ^ q0 →
    JetAt sub 2 (hh ^ (200 * (A : ℝ))) (fun y => f y - g (a + y)) x

section

variable [Cal.Device] [Bench] [Stock] [Annual] [Colors]

/-- Canvas on the actual ticket. -/
def scene : Hy (Gate → ℤ → Canvas) := fun g c => canvas (ticket (cal.label c)) g c

end

structure Canvas.Limited (w : Hy Canvas) : Prop where
  U (i : Fin 4) : Mild (w.U i)
  V : Mild w.V
  B : Mild w.B
  Y : Mild w.Y
  T : Mild w.T

structure Canvas.MatchesRed [Scale] (w : Hy Canvas) (r : Hy RedFuse) : Prop where
  V : Match w.mark w.V r.V
  B : Match w.mark w.B r.B
  Y : Match w.mark w.Y r.Y
  T : Match w.mark w.T r.T

section

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Annual] [Colors]

structure SceneOK [Ribbons] [Scale] (g : Hy Gate) (c : Hy ℤ) : Prop where
  limited : Canvas.Limited (scene g c)
  clean (i : Fin 4) :
    Match (scene g c).mark ((scene g c).U i)
      (Colors.face (ticket (cal.label c)) (.arm (.into ⟨g, i⟩)) c).phase
  actual (i : Fin 4) :
    Match (scene g c).mark ((scene g c).U i)
      (Ribbons.cut (.arm (.into ⟨g, i⟩)) c).phase
  red : Ev (g.kind = .write) →
    Canvas.MatchesRed (scene g c) (Colors.red (ticket (cal.label c)) g c)

/-- Computability at a relative-coordinate argument. -/
structure Canvas.CompAt (p : Plan) (W : Work) (w : Var Canvas) (x : Var (SmoothBranching.V 4)) : Prop where
  U (i : Fin 4) : Comp p W (w.U i x)
  V : Comp p W (w.V x)
  B : Comp p W (w.B x)
  Y : Comp p W (w.Y x)
  T : Comp p W (w.T x)

class CanvasOK [Ribbons] : Prop where
  scene_ok [Scale] {g : Hy Gate} {c : Hy ℤ} :
    AliveCycle c → Ev (g ∈ circuit.gates) → SceneOK g c
  comp [Session] {p : Precision} {W : Work} {g : Hy Gate} {c : Var ℤ} {x : Var (V 4)} :
    Ev (g ∈ circuit.gates) → Trial.Feasible p W (actual (cal.label c)) →
    Comp (plan p) W x → Canvas.CompAt (plan p) W (scene g c) x

end

/-! ## Use of a driver -/

def Cell.eval (z : Cell) (x : Vars → ℝ) (t : Tagged.Tags) : Ten ℂ :=
  fun j => z j x t

def Cell.Fits (I : Finset (Fin 4)) (z : Hy Cell) : Prop :=
  ∀ j : SymIx, Tagged.Fits driverLvl I (z j)

def Cell.Quality [Scale] (I : Finset (Fin 4)) (d : Hy ℝ) (z : Hy Cell) : Prop :=
  ∀ j : SymIx, Tagged.Quality driverLvl I d (z j)

def Cell.Runs (p : Plan) (W : Work) (z : Var Cell) : Prop :=
  ∀ j : SymIx, Tagged.RunsP driverLvl p W (z j)

def UnitTags [Scale] (t : Hy Tagged.Tags) : Prop :=
  ∀ i : Hy (Fin 4), ∀ n : Hy ℕ, Std driverLvl n → ‖t i n‖ ≲[sub] 1

section

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Annual] [Colors]

structure Run [Scale] (g : Hy Gate) (c : Hy ℤ) (h : Hy ℝ) (s : Hy (V 2)) : Prop where
  gate : Ev (g ∈ circuit.gates)
  alive : AliveCycle c
  pos : Ev (0 < h)
  wave : h ≐[sub] hh
  tilt : ‖s‖ ≲[sub] hh ^ (0.012 : ℝ)

structure DriverResult [Driver] [Scope] [Scale]
    (g : Hy Gate) (c : Hy ℤ) (h : Hy ℝ) (s : Hy (V 2)) : Prop where
  fits {m : Hy Fld} {z : Hy (Fin 4 → Cell)} :
    ReadCost 0 m → (∀ i : Fin 4, Cell.Fits {i} (z i)) →
    Cell.Fits Finset.univ (drive g c h s m z)
  quality {m : Hy Fld} {d : Hy (Fin 4 → ℝ)} {z : Hy (Fin 4 → Cell)} :
    ReadCost 0 m → Std YY d → (∀ i : Fin 4, Cell.Quality {i} (d i) (z i)) →
    Cell.Quality Finset.univ (∑ i, d i) (drive g c h s m z)
  leading {m : Hy Fld} {d : Hy (Fin 4 → ℝ)} {z : Hy (Fin 4 → Cell)} :
    ReadCost 0 m → Std YY d → (∀ i : Fin 4, Cell.Quality {i} (d i) (z i)) →
    ∀ (x : Hy (Vars → ℝ)) (t : Hy Tagged.Tags), ‖x‖ ≲[sub] 1 → UnitTags t →
      ‖(drive g c h s m z).eval x t -
        kick (ticket (cal.label c)) g (fun i => (z i).eval x t)‖ ≲[sub]
          hh ^ ((∑ i, d i) + 100 * ι)
  arc {m : Hy (ℝ → Fld)} {z : Hy (ℝ → Fin 4 → Cell)} :
    ReadArc m → APoly z → (∀ t : Hy ℝ, Arc t → ∀ i : Fin 4, Cell.Fits {i} (z t i)) →
    APoly (fun t => drive g c h s (m t) (z t))

end

/-! ## Comparison with the true quartet -/

open Filter Topology
open scoped ContDiff

/-- Reader matches the true perturbation in a time window. Here `a` will
be a gate mark, `h` the wavelength, and `n` the true displacement field. -/
def ReaderHere (a : Hy (V 4)) (h : Hy ℝ) (m n : Hy Fld) : Prop :=
  ∀ X : Hy (V 4), Lim (X 0 - a 0) → Ev (rad (sp X) ≤ 0.131) → Ev (n =ᶠ[𝓝 X] h • m)

/-- Evaluation of a leaf at relative position x. -/
def Cell.leaf [UIdx] (z : Cell) (w : Canvas) (h : ℝ) (s ℓ : V 2) (x : V 4) (t : Tagged.Tags)
    (i : Fin 4) : Ten ℂ :=
  (if i = 0 then w.T x ^ 2 else 1) •
    Micro.cis (w.carrier h s ℓ i x) • z.eval (w.vars h ℓ x) t

/-- Evaluation with source normalization. -/
def Cell.source [UIdx] (z : Cell) (w : Canvas) (h : ℝ) (s ℓ : V 2) (x : V 4)
    (t : Tagged.Tags) : Ten ℂ :=
  (w.T x / h ^ 2) • Micro.cis (∑ i, w.carrier h s ℓ i x) • z.eval (w.vars h ℓ x) t

/-- Point hypotheses for evaluating the symbolic expressions. Includes
differentiation law for the tags (on a microscopic patch this makes
symbolic and physical derivatives agree). Relative coordinates.
The bounded-variables hypothesis in particular places x very near zero,
hence the evaluation is near the mark. -/
structure EvalAt [Scale] (w : Hy Canvas) (h : Hy ℝ) (s ℓ : Hy (V 2)) (x : Hy (V 4))
    (t : Hy (V 4 → Tagged.Tags)) (z : Hy (Fin 4 → Cell)) (f : Hy Terms) : Prop where
  vars : ‖w.vars h ℓ x‖ ≲[sub] 1
  safe : Ev (w.T x ≠ 0)
  typed (i : Fin 4) (j : Hy ℕ) : Std driverLvl j →
    Ev (ContDiffAt ℝ ∞ (fun y => t y i j) x) ∧
    Typed w.blur (-100) (fun y => t y i j) x
  chain (i : Fin 4) (j : Hy ℕ) : Std driverLvl j →
    Ev (∀ᶠ y in 𝓝 x, ∀ b, pd b (fun y => t y i j) y =
      (pd b (w.arg i) y / h ^ w.tagPower i) • t y i (j + 1))
  leaf (i : Fin 4) :
    ‖f i (w.mark + x) - (z i).leaf w h s ℓ x (t x) i‖ ≲[sub] hh ^ (1.995 * (A : ℝ))

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Annual] [Colors] [Driver]

class DriverOK [Scope] : Prop where
  result [Scale] {g : Hy Gate} {c : Hy ℤ} {h : Hy ℝ} {s : Hy (V 2)} :
    Run g c h s → DriverResult g c h s
  comp [Session] {p : Precision} {W : Work} {g : Hy Gate} {c : Var ℤ} {h : Var ℝ}
    {s : Var (V 2)} {m : Var Fld} {z : Var (Fin 4 → Cell)} :
    Ev (g ∈ circuit.gates) → Trial.Feasible p W (actual (cal.label c)) →
    Comp (plan p) W h → Comp (plan p) W s → ReadExec p W (cal.time c) m →
    (∀ i : Fin 4, Cell.Runs (plan p) W (z i)) →
    (∀ [Point], Active W → Run g c h s ∧ ∀ i : Fin 4, Cell.Fits {i} (z i)) →
    Cell.Runs (plan p) W (drive g c h s m z)

class DriverAgrees [Quartic] [Clock] : Prop where
  eval [Scale] {g : Hy Gate} {c : Hy ℤ} {h : Hy ℝ} {s ℓ : Hy (V 2)}
    {m n : Hy Fld} {z : Hy (Fin 4 → Cell)} {f : Hy Terms} {d : Hy ℝ}
    {x : Hy (V 4)} {t : Hy (V 4 → Tagged.Tags)} :
    Run g c h s → ReadCost 0 m → ValidN n → ReaderHere (scene g c).mark h m n →
    (∀ i : Fin 4, Cell.Quality {i} 0 (z i)) → Std YY d → SignalBall d f →
    (∀ y : Hy (V 4), Mic 0.1 x y → EvalAt (scene g c) h s ℓ y t z f) →
    ‖qRoot n f ((scene g c).mark + x) -
      (drive g c h s m z).source (scene g c) h s ℓ x (t x)‖ ≲[sub] hh ^ (1.99 * (A : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad
