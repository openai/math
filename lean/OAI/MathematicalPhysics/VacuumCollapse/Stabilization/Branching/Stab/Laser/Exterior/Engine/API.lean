module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Game
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Turns
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine

/-!
# Exterior step engine

Algebraic part of the exterior recursion (Hl, in particular [V] K7; also K2).

For this interface one doesn't need the details of the transport equations or
the careful analytic construction in the exterior tail. Instead:

* A raw presentation is equipped with **linear** tests (bounds and exact constraints:
  e.g. support and echo) and an oscillation structure.
* There is a defect function, packaging the full exterior calculations, accessible via
  smooth small finite-dimensional families. We can read all three parts of that defect
  (mean, phase, wave) at points.
* At one slice of one stage, a solver accepts any eligible defect coefficient; it
  plays a matching game and can cancel the coefficient through elementary order
  corrections (directional derivatives, and the special shifted cross term in a
  pinned session).

From these properties we build a `GlobalK.ECell` with rate predicates giving
small defect and specified leading behavior after saturation.

Trying the operations on genuine data before extracting coefficients is important
in the exterior: it allows exact-alignment arguments to behave just as in the smooth
construction. Also we can use actual histories, avoiding building formal power
series of decoded data.

`Engine.API`: conclusion (see end of file). To use:
* Produce a `Desk` (edge projection, rig per job and badge data).
* Show each rig `Runs` (families: `Smooth`; low order: `Badged`; step solver: `Slices`).
* Its `cell` then `Builds` and `Responds`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances

/-! ## Raw-data spaces -/

/-- In a nonlinear step use duplicate channels. -/
def Diag {X : Type} (x : Duo X) : Prop :=
  x true = x false

abbrev Output := Duo View

abbrev Projection (K : Key) (R : Type) [AddCommGroup R] [Module ℝ R] :=
  Fin K.count → R →ₗ[ℝ] View

abbrev Seed (K : Key) := Fin K.count → Hy WaveFn

/-- Tests, exact constraints, and oscillation structure.
* `screen`: general tests, including legality as needed.
* `slow`: tests of selected quantities where we require accurate second-order
  (or fourth-order) control; in particular, measuring the modulation.
* `mirror x y`: y from x by shifting all phases (angular arguments) by π.
* `tuned`: finite degree control on oscillation, used for the finite-step corrections.

Screens are tested at scales, and assumed valid, so that the tests work compatibly
with the linear structure and countable saturation. `mirror` and `tuned` are purely
internal linear predicates. -/
structure Space (X : Type) where
  screen : Screen X
  slow : Screen X
  mirror : Hy (X → X → Prop)
  tuned : ℕ → Hy (X → Prop)

variable {X R : Type}

structure Space.Ok [AddCommGroup X] [Module ℝ X] (S : Space X) : Prop where
  valid : S.screen.Valid
  slow : S.slow.Valid
  mirror : Ev (Screen.Stable (fun z : X × X => S.mirror z.1 z.2))
  tuned (d : ℕ) : Ev (Screen.Stable (S.tuned d))
  mono {d e : ℕ} : d ≤ e → Ev (∀ x, S.tuned d x → S.tuned e x)

structure Weight where
  mean : V 4 → ℝ
  phase : V 4 → ℝ
  wave : V 4 × ℝ → ℝ

/-- Space tests, the defect at frequency parameter `p`, given background and active
raw data, and weights. For nonlinear use ignore the background, for linear use around
a chosen nonlinear background the active data are the linear corrections. Background
data always tested with the nonlinear space. The `cost` accounts for e.g. the size of
target terms in linear jobs. -/
structure Rig (R : Type) where
  bg : Space (Duo R)
  act : Space (Duo R)
  F : Hy (ℝ → Duo R → Duo R → Output)
  wt : Hy Weight
  cost : Hy ℝ

/-- The kick is the first-order active coefficient (nonlinear: with edge projection
given by seed with gain; otherwise zero). For linear jobs the background has its
own kick. The column is for a second-order response. -/
structure Badge (R : Type) where
  kick : Hy (Duo R)
  bgKick : Hy (Duo R)
  col : Hy (Duo R)
  /-- Request fourth-order control in a pin test. With `flash = false`, just require the
  fourth-order bound; with `flash = true`, specify the coefficient to order five. -/
  award : Bool
  flash : Bool
  label : Hy (Duo R)

namespace Badge

variable (B : Badge R) (w : Scale)

def precision := if B.flash then 5 else (4 : ℕ)

variable [AddCommGroup R] [Module ℝ R]

/-- Expected fourth-order return, if specified. -/
def mark : Hy (Duo R) :=
  if B.flash then w.a ^ 4 • B.label else 0

end Badge

namespace Rig

variable (t : Rig R)

/-! ## Testing a rig with small families -/

def Tiny (p : Hy ℝ) (h d : Hy (Duo R)) : Prop :=
  ∃ ε : Hy ℝ, Ev (0 < ε) ∧ ε ≺ 1 ∧ p * t.cost ≲ ε ∧
    t.bg.screen.Ok .base ε h ∧ t.act.screen.Ok .base ε d

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A tiny smooth family in the raw presentation, with tiny (cost-weighted)
frequency parameter, on the unit ball. -/
def Path (p : Hy (P → ℝ)) (h d : Hy (P → Duo R)) : Prop :=
  ∃ ε : Hy ℝ, Ev (0 < ε) ∧ ε ≺ 1 ∧
    Twin (.unit (Metric.ball 0 1)) .base ε (fun x => p x * t.cost) ∧
    t.bg.screen.FamilyOk .base ε (Metric.ball 0 1) h ∧
    t.act.screen.FamilyOk .base ε (Metric.ball 0 1) d

/-- Special such path, 1D, based at zero and with bounded oscillation degree. -/
structure InTune [Zero R] (p : Hy (ℝ → ℝ)) (h d : Hy (ℝ → Duo R)) : Prop where
  path : t.Path p h d
  zero : Ev (p 0 = 0 ∧ h 0 = 0 ∧ d 0 = 0)
  tuned : ∃ k, Ev (∀ y ∈ Metric.ball (0 : ℝ) 1, t.bg.tuned k (h y) ∧ t.act.tuned k (d y))

/-- Finite-dimensional gate: the dependence on angle comes through trigonometric
variables, around a constant. This implies that finite derivatives in the path
parameter at zero are still trigonometric. -/
def Gated (k : ℕ) (w : ℝ → ℝ → Ten ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E)
    (g : ℝ → ℝ → E) (f : E → Ten ℝ) (m : ℝ → Ten ℝ) (z : E),
    ContDiffAt ℝ ∞ f z ∧
    (∀ θ, g 0 θ = z ∧ ContDiffAt ℝ ∞ (fun y => g y θ) 0) ∧
    ∀ᶠ y in 𝓝 0, Trig k (g y) ∧ ∀ θ, w y θ = f (g y θ) + m y

structure Shape (k : ℕ) (w : ℝ → ℝ → Ten ℝ) : Prop where
  smooth (θ : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry w) (0, θ)
  mean : ∀ᶠ y in 𝓝 0, circleMean (w y) = 0
  gated : Gated k w

/-- Defect smoothness in a path parameter at each fixed readout point; jet bounds
at hyperpoints with loss at most the weight. Spatial derivative estimates are not
needed here. -/
structure SmoothOutput (W : Hy Weight) (S : Hy (P → Output)) : Prop where
  smooth : Ev (∀ y ∈ Metric.ball 0 1, ∀ j,
    (∀ x, ContDiffAt ℝ ∞ (fun r => (S r j).1 x) y) ∧
    (∀ x, ContDiffAt ℝ ∞ (fun r => (S r j).2.1 x) y) ∧
    (∀ z, ContDiffAt ℝ ∞ (fun r => (S r j).2.2 z) y))
  mean (j : Bool) (x : Hy (V 4)) (y : Hy P) : Ev (y ∈ Metric.ball 0 1) →
    AllJetAt .base (W.mean x) (fun r => (S r j).1 x) y
  phase (j : Bool) (x : Hy (V 4)) (y : Hy P) : Ev (y ∈ Metric.ball 0 1) →
    AllJetAt .base (W.phase x) (fun r => (S r j).2.1 x) y
  wave (j : Bool) (z : Hy (V 4 × ℝ)) (y : Hy P) : Ev (y ∈ Metric.ball 0 1) →
    AllJetAt .base (W.wave z) (fun r => (S r j).2.2 z) y

structure MirrorOutput (x y : Output) : Prop where
  mean (j : Bool) : (y j).1 = (x j).1
  phase (j : Bool) : (y j).2.1 = (x j).2.1
  wave (j : Bool) (z : V 4) (θ : ℝ) : (y j).2.2 (z, θ) = (x j).2.2 (z, θ + Real.pi)

variable [AddCommGroup R] [Module ℝ R]

variable {K : Key}

/-- Smooth-family and edge compatibility tests. In particular the defect must
agree with the normalized defects of the key on overlaps. -/
structure Smooth (π : Projection K R) (C : Cast K.count) : Prop where
  output {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      {p : Hy (Q → ℝ)} {h d : Hy (Q → Duo R)} :
    t.Path p h d → SmoothOutput t.wt (fun y => t.F (p y) (h y) (d y))
  shape {p : Hy (ℝ → ℝ)} {h d : Hy (ℝ → Duo R)} :
    t.InTune p h d →
      ∃ k, Ev (∀ j x, Shape k (fun y θ => (t.F (p y) (h y) (d y) j).2.2 (x, θ)))
  edge (i : Fin K.count) (j : Bool) (T : ℝ) {b : Hy ℝ} {h d : Hy (Duo R)} :
    K.Range T → Ev (SmallB K.ω.a b) → t.Tiny (b^4) h d →
      Ev (let S := t.F (b^4) h d j
          (∀ x ∈ K.aperture i T,
            K.phaseDefect C.kind (π i (h j)) (π i (d j)) x = S.2.1 x) ∧
          ∀ x ∈ K.overlap i T, ∀ θ,
            K.waveDefect i T C.kind (C.force j) b (π i (h j)) (π i (d j)) (x, θ) =
              S.1 x + S.2.2 (x, θ))
  zero {p : Hy ℝ} {h : Hy (Duo R)} :
    (Ev (p = 0) ∨ C.kind = .nonlinear) → t.Tiny p h 0 →
      Ev (t.F p h 0 = 0)
  diag {p : Hy ℝ} {h d : Hy (Duo R)} :
    C.kind = .nonlinear → t.Tiny p h d → Ev (Diag (t.F p h d))
  mirror {p : Hy ℝ} {h d h' d' : Hy (Duo R)} :
    t.Tiny p h d → t.Tiny p h' d' →
      Ev (t.bg.mirror h h') → Ev (t.act.mirror d d') →
      Ev (MirrorOutput (t.F p h d) (t.F p h' d'))

/-! ## Step solver -/

/-- A controlled coefficient of order `n`: tame and respecting oscillation
structure, in particular parity (when phases are shifted by π). -/
structure Coeff [AddCommGroup X] [Module ℝ X]
    (S : Space X) (β : Budget) (n : ℕ) (x : Hy X) : Prop where
  ok : S.screen.Ok β 1 x
  parity : Ev (S.mirror x (((-1 : ℝ)^n) • x))
  tuned : ∃ k, Ev (S.tuned k x)

def WaveZero (S : Output) : Prop := ∀ j, (S j).2.2 = 0

def SlowZero (S : Output) : Prop := ∀ j, (S j).1 = 0 ∧ (S j).2.1 = 0

/-- Kick conditions for a nonlinear job. Along this kick, a pure quadratic defect
without oscillatory component. -/
structure Badged (π : Projection K R) (Γ : Seed K) (C : Cast K.count) (B : Badge R) : Prop where
  coeff : Coeff t.act K.ω.slim 1 B.kick
  edge (i : Fin K.count) (T : ℝ) : K.Range T →
    Ev (K.Face i T (π i (B.kick false)) (0, 0, C.gain i • Γ i))
  defect : Ev (∃ S : Output, WaveZero S ∧
    ∀ᶠ y : ℝ in 𝓝 0, t.F 0 0 (y • B.kick) = y^2 • S)

/-- Read derivatives of scalar-parameter outputs pointwise at zero. -/
def diff (S : ℝ → Output) : Output := fun j =>
  (fun x => deriv (fun y => (S y j).1 x) 0,
   fun x => deriv (fun y => (S y j).2.1 x) 0,
   fun z => deriv (fun y => (S y j).2.2 z) 0)

def ydiff (n : ℕ) (S : ℝ → Output) : Output := fun j =>
  (fun x => iteratedDeriv n (fun y => (S y j).1 x) 0,
   fun x => iteratedDeriv n (fun y => (S y j).2.1 x) 0,
   fun z => iteratedDeriv n (fun y => (S y j).2.2 z) 0)

/-- Requirements on an order-n defect to be solved against at a slice. `origin`
realizes it on a genuine small path, as one rescaled coefficient. -/
structure Eligible (K : Key) (C : Cast K.count) (n : ℕ) (s : Stage) (S : Hy Output) : Prop where
  origin : ∃ (p : Hy (ℝ → ℝ)) (h d : Hy (ℝ → Duo R)) (c : Hy ℝ),
    t.InTune p h d ∧ c ≲[K.ω.sub] 1 ∧ (n = 2 → c ≲[K.ω.slim] 1) ∧
    Ev (S = c • ydiff n (fun y => t.F (p y) (h y) (d y)))
  music : ∃ k, Ev (∀ j x, Musical k n (fun θ => (S j).2.2 (x, θ)))
  odd : Odd n → Ev (SlowZero S)
  diag : C.kind = .nonlinear → Ev (Diag S)
  low : n = 2 → Ev (WaveZero S)
  stageB : s = .b → Ev (SlowZero S)
  stageC : s = .c → Ev (S = 0)

def Shifted {dof : ℕ} (C : Cast dof) (s : Stage) : Prop := C.kind = .pin ∧ s = .a

/-- The solver's response resolving a defect `S`:
* An order-n coefficient D, with improved slow accuracy in the modulation row n=2.
* If awarded, also specify the slow return at n=4 in flash mode.
* For pinned stage A, also a shifted coefficient H at order n-1, invisible in the
  slow screen.
* Cancellation identity: defect + directional derivative + cross term. We may leave
  a wave error in stage A above the modulation row.

In particular `H` is to have no effect at its own order. `cancel` measures its effect
at the current order simply via the cross with the background kick. -/
structure Hit (K : Key) (C : Cast K.count) (B : Badge R) (n : ℕ) (s : Stage) (S : Hy Output)
    (D H : Hy (Duo R)) : Prop where
  coeff : Coeff t.act K.ω.sub n D
  low : n = 2 → t.act.slow.Ok K.ω.slim 1 (D - K.ω.L • B.col)
  high : n ≠ 2 → t.act.slow.Ok K.ω.sub 1 D
  plus : Shifted C s →
    Coeff t.act K.ω.sub (n - 1) H ∧ t.act.slow.Ok K.ω.sub 0 H
  no : ¬ Shifted C s → Ev (H = 0)
  label : B.award → B.flash → n = 4 →
    t.act.slow.Ok K.ω.sub 0 (if s = .a then D - B.label else D)
  cancel : Ev (∃ X : Output,
    (Shifted C s → ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      t.F 0 (z.1 • B.bgKick) (z.2 • H) = (z.1 * z.2) • X) ∧
    (¬ Shifted C s → X = 0) ∧
    let err := S + diff (fun y => t.F 0 0 (y • D)) + X
    SlowZero err ∧ (s ≠ .a ∨ n = 2 → WaveZero err))

def update (n : ℕ) (D H : Duo R) (b : ℝ) : Duo R :=
  b^n • D + b^(n-1) • H

/-- Winning a slice can itself involve interpolation (because the emitted pinned
shift can be polynomial in log). For constructors see `Won` lemmas below. -/
def Won (π : Projection K R) (C : Cast K.count) (B : Badge R) (n : ℕ) (s : Stage) (S : Hy Output)
    (T : ℝ) (u : Slot K → Hist View) : Prop :=
  ∃ (m : ℕ) (D H : Fin (m+1) → Hy (Duo R)),
    (∀ i, t.Hit K C B n s S (D i) (H i)) ∧
    ∀ q : Slot K, (C.kind = .nonlinear → q.2 = false) →
      K.Seen q.1 T
        (fun b => π q.1 (logmix (fun i => update n (D i) (H i)) b q.2)) (u q)

def Live (n : ℕ) : Stage → Prop
  | .a => Even n
  | .b => 3 ≤ n
  | .c => 3 ≤ n

/-- Play the exterior game for one slice. -/
def Slices (π : Projection K R) (Γ : Seed K) (C : Cast K.count) (B : Badge R)
    (χ : Exchange K) : Prop :=
  ∀ {n : ℕ} {s : Stage} {T : ℝ}, 2 ≤ n → C.kind.start ≤ n → Live n s → K.Range T →
  ∀ {S : Hy Output}, t.Eligible K C n s S →
  (B.award → n = 4 → s = .a → Ev (S = diff (fun y => t.F y 0 0))) →
  ∀ u : Slot K → Hy View, (∀ q, Ev (K.Face q.1 T (S q.2) (u q))) →
    K.EGame T n s C Γ χ u (t.Won π C B n s S T)

namespace Won

variable {t} {π : Projection K R} {C : Cast K.count} {B : Badge R} {n : ℕ} {s : Stage}
variable {S : Hy Output} {T : ℝ} {D : Hy (Duo R)}

lemma pure {f : Slot K → Hy View} {u : Slot K → Hist View}
    (h : t.Hit K C B n s S D 0)
    (hD : ∀ q : Slot K, (C.kind = .nonlinear → q.2 = false) →
      Ev (K.Face q.1 T (π q.1 (D q.2)) (f q)))
    (e : ∀ q, Ev (∀ b, u q b = b^n • f q)) :
    t.Won π C B n s S T u := by
  refine ⟨0, (fun _ => D), (fun _ => 0), (fun _ => h), fun q hq => ?_⟩
  filter_upwards [hD q hq, e q] with _ hf e b _
  rw [logmix, pmix_const, update, smul_zero, add_zero, Pi.smul_apply, map_smul, e b]
  exact hf.smul _

lemma mean {f : Slot K → Hy MeanFn} {g h : Slot K → Hy PhaseFn}
    (hit : t.Hit K C B n s S D 0)
    (hD : ∀ q : Slot K, (C.kind = .nonlinear → q.2 = false) →
      Ev (K.Face q.1 T (π q.1 (D q.2)) (f q, K.combine q.1 (g q) (h q), 0))) :
    t.Won π C B n s S T (fun q => K.meanMove q.1 n (f q) (g q) (h q)) := by
  refine pure hit hD fun q => .of_forall fun b => ?_
  simp [Key.meanMove]

lemma wave {w : Slot K → Hy WaveFn}
    (hit : t.Hit K C B n s S D 0)
    (hD : ∀ q : Slot K, (C.kind = .nonlinear → q.2 = false) →
      Ev (K.Face q.1 T (π q.1 (D q.2)) (0, 0, w q))) :
    t.Won π C B n s S T (fun q => waveMove n (w q)) := by
  refine pure hit hD fun q => .of_forall fun b => ?_
  simp [waveMove]

lemma pin {f : Slot K → Hy MeanFn} {g h : Slot K → Hy PhaseFn}
    {w : Slot K → Hy (ℝ → WaveFn)}
    (poly : ∀ q, ∃ k, Ev (P1 k (w q)))
    (hit : ∀ ℓ : ℝ, ∃ D H : Hy (Duo R), t.Hit K C B n s S D H ∧
      ∀ q : Slot K,
        Ev (K.Face q.1 T (π q.1 (D q.2)) (f q, K.combine q.1 (g q) (h q), 0) ∧
            K.Face q.1 T (π q.1 (H q.2)) (0, 0, w q ℓ))) :
    t.Won π C B n s S T (fun q => K.pinMove q.1 n (f q) (g q) (h q) (w q)) := by
  choose k hk using poly
  let m := Finset.univ.sup k
  choose D H hit faces using fun j : Fin (m+1) => hit j.val
  refine ⟨m,D,H,hit,fun q _ => ?_⟩
  let U : Hy View := (f q, K.combine q.1 (g q) (h q), 0)
  let Z : Hy (ℝ → View) := fun r => (0,0,w q r)
  have both : Ev (∀ j : Fin (m+1),
      K.Face q.1 T (π q.1 (D j q.2)) U ∧ K.Face q.1 T (π q.1 (H j q.2)) (Z j.val)) :=
    eventually_all.mpr fun j => faces j q
  filter_upwards [hk q, both] with _ hk both b _
  let v r := b^n • U + b^(n-1) • Z r
  have hv : P1 m v :=
    .add (.const _) ((P1.zero.prodMk (P1.zero.prodMk
      (hk.mono (Finset.le_sup (Finset.mem_univ q))))).const_smul _)
  have e : K.pinMove q.1 n (f q) (g q) (h q) (w q) b = v (Real.log b) := by
    simp [Key.pinMove, v, U, Z]
  rw [logmix, pmix_apply, map_pmix, e, ← pmix_eq hv]
  refine Key.Face.sum fun j _ => Key.Face.smul ?_ _
  dsimp only
  rw [update, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_smul, map_smul]
  exact ((both j).1.smul _).add ((both j).2.smul _)

end Won

/-! ## Assembly assumptions and rate data -/

structure Runs (π : Projection K R) (Γ : Seed K) (C : Cast K.count) (B : Badge R)
    (χ : Exchange K) : Prop where
  bg : t.bg.Ok
  act : t.act.Ok
  cost : t.cost ≲[K.ω.sub] 1
  diag {d : Hy (Duo R)} : C.kind = .nonlinear →
    t.act.screen.Ok K.ω.sub 1 d → Ev (Diag d)
  smooth : t.Smooth π C
  badged : C.kind = .nonlinear → t.Badged π Γ C B
  no_kick : C.kind ≠ .nonlinear → Ev (B.kick = 0)
  no_col : C.kind = .control ∨ C.kind = .pin → Ev (B.col = 0)
  slices : t.Slices π Γ C B χ
  award : B.award → C.kind = .pin

/-- Pointwise bound on outputs (amplitude times weight). -/
structure Bound (W : Hy Weight) (β : Budget) (a : Hy ℝ) (S : Hy Output) : Prop where
  mean (j : Bool) (x : Hy (V 4)) : ‖(S j).1 x‖ ≲[β] a * W.mean x
  phase (j : Bool) (x : Hy (V 4)) : ‖(S j).2.1 x‖ ≲[β] a * W.phase x
  wave (j : Bool) (z : Hy (V 4 × ℝ)) : ‖(S j).2.2 z‖ ≲[β] a * W.wave z

/-- Evaluated rates. Exterior use:
`d` the active data and `h` the background; in a nonlinear job `h = 0`. -/
structure Rate (w : Scale) (B : Badge R) (k : ℕ) (h d : Hy (Duo R)) : Prop where
  amp : t.act.screen.Ok w.sub (w.a ^ 2) (d - w.a • B.kick)
  slow : t.act.slow.Ok w.slim (w.a ^ 2) (d - w.a • B.kick - w.σ • B.col)
  defect : Bound t.wt w.sub (w.a ^ k) (t.F (w.a ^ 4) h d)
  premium : B.award → t.act.slow.Ok w.sub (w.a ^ B.precision) (d - B.mark w)

/-- Evaluated rates as above but for a nonlinear family. -/
structure FamilyRate (w : Scale) (kick col : Hy (P → Duo R)) (k : ℕ)
    (d : Hy (P → Duo R)) : Prop where
  amp (r : ℕ) : t.act.screen.FamilyOk w.sub (w.a ^ 2) (Metric.ball 0 r)
    (fun p => d p - w.a • kick p)
  slow (r : ℕ) : t.act.slow.FamilyOk w.slim (w.a ^ 2) (Metric.ball 0 r)
    (fun p => d p - w.a • kick p - w.σ • col p)
  defect (p : Hy P) : Limited p →
    Bound t.wt w.sub (w.a ^ k) (t.F (w.a ^ 4) 0 (d p))

/-! ## Internal protocols

These define the exterior cell in the engine result. Users need only its
rate predicates (definitionally, those above).
-/

/-- Controlled histories: sums of monomials with controlled coefficients. -/
inductive Hp [AddCommGroup X] [Module ℝ X] (S : Space X) (β : Budget) (n : ℕ) :
    Hist X → Prop
  | atom {j : ℕ} {x : Hy X} {q : ℝ → ℝ} {k : ℕ}
      (le : n ≤ j) (hx : Coeff S β j x) (poly : P1 k q) :
      Hp S β n (fun b => (b^j * q (Real.log b)) • x)
  | add {x y : Hist X} (hx : Hp S β n x) (hy : Hp S β n y) : Hp S β n (x + y)
  | congr {x y : Hist X} (hx : Hp S β n x) (eq : Ev (y = x)) : Hp S β n y

inductive Tag
  | mean
  | phase
  | wave
deriving DecidableEq

def Tag.Type : Tag → Type
  | .mean => Ten ℝ
  | .phase => ℝ
  | .wave => Ten ℝ

instance : (a : Tag) → NormedAddCommGroup a.Type
  | .mean => inferInstanceAs (NormedAddCommGroup (Ten ℝ))
  | .phase => inferInstanceAs (NormedAddCommGroup ℝ)
  | .wave => inferInstanceAs (NormedAddCommGroup (Ten ℝ))

instance : (a : Tag) → NormedSpace ℝ a.Type
  | .mean => inferInstanceAs (NormedSpace ℝ (Ten ℝ))
  | .phase => inferInstanceAs (NormedSpace ℝ ℝ)
  | .wave => inferInstanceAs (NormedSpace ℝ (Ten ℝ))

abbrev Spot := Bool × V 4 × ℝ

def Tag.get : (a : Tag) → Spot → Output →ₗ[ℝ] a.Type
  | .mean, z => ⟨⟨fun S => (S z.1).1 z.2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | .phase, z => ⟨⟨fun S => (S z.1).2.1 z.2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | .wave, z => ⟨⟨fun S => (S z.1).2.2 z.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def accuracy (n : ℕ) : Stage → Tag → ℕ
  | .a => fun _ => n
  | .b => fun a => if n ≠ 2 ∧ a = .wave then n else n+1
  | .c => fun _ => n+1

structure SetUp (w : Scale) (B : Badge R) (n : ℕ) (s : Stage)
    (h d : Hist (Duo R)) : Prop where
  tail : Hp t.act w.sub 2 (fun b => d b - b • B.kick)
  early : n = 2 ∧ s = .a → Ev (∀ b, d b = b • B.kick)
  slow : ¬ (n = 2 ∧ s = .a) →
    t.act.slow.Ok w.slim (w.a ^ 2) (d w.a - w.a • B.kick - w.σ • B.col)
  weak : Ev (∀ a z, Weak (accuracy n s a)
    (fun b => a.get z (t.F (b ^ 4) (h b) (d b))))
  start : B.award → n = 4 ∧ s = .a → Ev (d = 0)
  premium : B.award → 4 ≤ n → ¬ (n = 4 ∧ s = .a) →
    t.act.slow.Ok w.sub (w.a ^ B.precision) (d w.a - B.mark w)

def Close (w : Scale) (k : ℕ) (x y : Hy (P → Duo R)) : Prop :=
  ∀ p : Hy P, Limited p → t.act.screen.Ok w.sub (w.a ^ k) (x p - y p)

end Rig

/-! ## Exterior cell -/

/-- The nonlinear rig with family data for its kicks and columns; a collection of
jobs. -/
structure Desk (K : Key) (P R J : Type) [AddCommGroup R] [Module ℝ R] where
  view : Projection K R
  base : Rig R
  kick : Hy (P → Duo R)
  col : Hy (P → Duo R)
  rig : J → Rig R
  badge : J → Badge R

namespace Desk

variable {K : Key} {P J : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [AddCommGroup R] [Module ℝ R]
variable (s : Desk K P R J)

def cell : ECell K P R J where
  view := s.view
  Ready j n st _ h d :=
    2 ≤ n → (s.rig j).SetUp K.ω (s.badge j) n st (fun b _ => h b) d
  Shift n _ x := Rig.Hp s.base.act K.ω.sub n (fun b _ => x b)
  NRate k x := s.base.FamilyRate K.ω s.kick s.col k (fun p _ => x p)
  Close k x y := s.base.Close K.ω k (fun p _ => x p) (fun p _ => y p)
  LRate j k h d := (s.rig j).Rate K.ω (s.badge j) k (fun _ => h) d

/-- Requirements on the collection of nonlinear jobs. -/
structure Prepared (Γ : Seed K) (nl : Hy P → J) (role : Hy P → Chorus K.count) : Prop where
  kickLinear : Ev (IsLinearMap ℝ s.kick)
  colLinear : Ev (IsLinearMap ℝ s.col)
  kind (p : Hy P) : Limited p → (role p).kind = .nonlinear
  rig (p : Hy P) : Limited p → s.rig (nl p) = s.base
  kick (p : Hy P) : Limited p → Ev ((s.badge (nl p)).kick = s.kick p)
  col (p : Hy P) : Limited p → Ev ((s.badge (nl p)).col = s.col p)
  runs (p : Hy P) (χ : Exchange K) : Limited p →
    (s.rig (nl p)).Runs s.view Γ (role p).dup (s.badge (nl p)) χ

/-- Requirements for a linear job. -/
structure Task (Γ : Seed K) (p : Hy P) (j : J) (C : Cast K.count) (χ : Exchange K) : Prop where
  limited : Limited p
  kind : C.kind ≠ .nonlinear
  bg : (s.rig j).bg = s.base.act
  kick : Ev ((s.badge j).bgKick = s.kick p)
  runs : (s.rig j).Runs s.view Γ C (s.badge j) χ

end Desk

class API : Prop where
  builds {K : Key} {P R J : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup R] [Module ℝ R]
    {s : Desk K P R J} {Γ : Seed K} {nl : Hy P → J} {role : Hy P → Chorus K.count} :
    s.Prepared Γ nl role → s.cell.Builds Γ nl role
  responds {K : Key} {P R J : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup R] [Module ℝ R]
    {s : Desk K P R J} {Γ : Seed K} {nl : Hy P → J} {role : Hy P → Chorus K.count}
    {p : Hy P} {j : J} {C : Cast K.count} {χ : Exchange K} :
    s.Prepared Γ nl role → s.Task Γ p j C χ → s.cell.Responds Γ nl p j C χ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine
