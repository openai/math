module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polarization
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Plateau
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK

/-!
# Matching games

Each step n of the expansion past the first has three stages, aiming to
correct:

* A: outer means and phases
* B: outer oscillatory residual
* C: interior residual

Here "outer" refers to the expansion away from vertex axes. Stage C has to
do with the actual focus-scale interior regime.

To agree across cell overlaps after a stage, the stages are equipped with
games, or protocols, that come in dual forms for interior and exterior cells.
The two players exchange moves, each new move valid according to information
available to both and, possibly, earlier moves. In the pinned case, there's
also mediation by a macroscopic controller. At the end they agree to a
particular correction at the overlap.

"Outer" is not the same as "exterior": these games are played at fixed
overlaps away from the foci, but the interior cells go all the way into them.

The games here just capture message passing and win predicates at a single
logarithmic value. At a higher level we use interpolation in log to complete
the stage.

Correspondence: Hl; K7 in [V]. Non-pinned stages don't need the
feedback loop and can solve the mean first. In the pinned case our interior
message about the outgoing wave describes exactly the extra beam produced
when correcting the phases at the vertex, via the shifted test. So stage A
here handles all quartic feedback; the amplitude returns from C in the
remaining games are unconstrained as to their outgoing pressure.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section

open SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray Branching.EAlg SmoothBranching.EAlg

set_option genInjectivity false
set_option genSizeOf false

inductive Stage
  | a
  | b
  | c
deriving DecidableEq

def Stage.next : Stage → Stage
  | .a => .b
  | .b => .c
  | .c => .a

def Stage.nextRow (s : Stage) (n : ℕ) : ℕ :=
  match s with
  | .a => n
  | .b => n
  | .c => n+1

/-- Each interior cell handles one node and real channel. The exterior
cell handles everything jointly. A slot here is a node-channel pair. -/
abbrev Slot (K : Key) := Fin K.count × Bool

/-- Exterior collection of both roles (normally real/imaginary;
duplicated in the nonlinear case). In the pole construction, each
node sees its own gain derived from common parameters. -/
structure Cast (count : ℕ) where
  kind : Kind
  gain : Fin count → Hy ℝ
  force : Bool → Hy MeanFn
  column : Bool → Hy MeanFn

def Cast.role {count : ℕ} (C : Cast count) (i : Fin count) (j : Bool) : Role where
  kind := C.kind
  gain := C.gain i
  force := C.force j
  column := C.column j

/-- Single role on the exterior (as above, tracking node-dependent gains). -/
structure Chorus (count : ℕ) where
  kind : Kind
  gain : Fin count → Hy ℝ
  force : Hy MeanFn
  column : Hy MeanFn

def Chorus.role {count : ℕ} (r : Chorus count) (i : Fin count) : Role where
  kind := r.kind
  gain := r.gain i
  force := r.force
  column := r.column

/-- Duplicate a role. -/
def Chorus.dup {count : ℕ} (r : Chorus count) : Cast count where
  kind := r.kind
  gain := r.gain
  force _ := r.force
  column _ := r.column

abbrev Density := Label → ℝ

/-! ## Messages about pressure -/

def firstHarmonic (w : WaveFn) (x : V 4) : Ten ℂ :=
  harmon 1 fun θ => w (x,θ)

namespace Key

variable (K : Key) (i : Fin K.count) (T : ℝ)

/-- The outgoing amplitude and prescribed density agree, in that
crossing the outgoing change against the leading wave gives that
density (with flux weight) along each ray of the overlap aperture.
`W` here includes gain. -/
def Pressure (W : WaveFn) (Z : Density) (B : WaveFn) : Prop :=
  ∀ x ∈ K.overlap i T, ∀ l, K.fleet.On i .out l x → K.fleet.size l < 10 →
    lorOK (K.base x) (K.fleet.k x) (firstHarmonic B x) ∧
    intensity (K.base x) (firstHarmonic W x) (firstHarmonic B x) =
      K.fleet.flux i x * Z l

/-- Outgoing wave message for the pinned shift.
It's polynomial in log; the density doesn't depend on log.
This definition captures the result of the shifted test (internal
to the local expansion) which produces such a wave. -/
structure Emits (W : Hy WaveFn) (Z : Hy Density) (B : Hy (ℝ → WaveFn)) : Prop where
  poly : ∃ d : ℕ, Ev (P1 d B)
  wave (r : ℝ) : K.WaveFree i T 1 (B r)
  pressure (r : ℝ) : Ev (K.Pressure i T W Z (B r))

end Key

/-! ## Controller interaction in a pinned session

Parameterized by:

* `Receipt`: what can come into one interior cell, given its previous
  moves (a through-forcing f and a provisional incoming phase ψp).
  The cell receives the through-wave, density and intended incoming phase.
* `Exchange`: possible exchanges with the exterior cell.
  Given through-forcings and provisional phases at interior cells, the
  exterior player may invoke the controller and propose intended incoming
  phases (compatibly).

We use the continuation form of `Exchange`: it takes as last argument the
postcondition the exterior player will meet, which can depend on *all* the
through-waves, densities and final incoming phases. So we do not need to
mention types for the actual controller inputs or outputs here. Nevertheless,
to mediate an exchange we must guarantee compatibility of through-waves,
densities and phases across all slots, in particular that a through-wave
sent to an interior player is as expected by the exterior player.
See `Mediates`.
-/

structure Delivery where
  w : Hy MeanFn
  z : Hy Density
  ψ : Hy PhaseFn

/-- Interior receipt rule: T, f, ψp, delivery. -/
abbrev Receipt := ℝ → Hy MeanFn → Hy PhaseFn → Delivery → Prop

/-- Exterior exchange: T, f, ψp, postcondition. -/
abbrev Exchange (K : Key) :=
  ℝ → (Slot K → Hy MeanFn) → (Slot K → Hy PhaseFn) → ((Slot K → Delivery) → Prop) → Prop

/-- Compatibility of a controller exchange and interior receipt rules. -/
def Mediates (K : Key) (ρ : Slot K → Receipt) (χ : Exchange K) : Prop :=
  ∀ T, K.Range T → ∀ (f : Slot K → Hy MeanFn) (ψp : Slot K → Hy PhaseFn) post,
    (∀ s, BoundedOn K.ω.sub (K.fleet.diamond s.1 T) (f s)) →
    (∀ s, BoundedOn K.ω.sub (K.overlap s.1 T ∩ K.lane s.1 .back 12) (ψp s)) →
    χ T f ψp post →
    ∃ d, post d ∧ ∀ s, ρ s T (f s) (ψp s) (d s)

/-! ## Outcomes -/

/-- Wave-only edge increment (B, C, also initial deterministic kick).
All outcome functions are ordinary operations; game's win predicates
apply to outcomes lifted to the ultrapower. -/
def waveMove (n : ℕ) (w : WaveFn) (b : ℝ) : View := (0, 0, b^n • w)

namespace Key

variable (K : Key) (i : Fin K.count)

/-- Free A increment. -/
def meanMove (n : ℕ) (g : MeanFn) (ψb ψo : PhaseFn) (b : ℝ) : View :=
  (b^n • g, b^n • K.combine i ψb ψo, 0)

/-- Pinned A increment (with shifted outgoing wave). -/
def pinMove (n : ℕ) (w : MeanFn) (ψb ψo : PhaseFn) (B : ℝ → WaveFn) (b : ℝ) : View :=
  (b^n • w, b^n • K.combine i ψb ψo, b^(n-1) • B (Real.log b))

end Key

/-! ## Games

Each game is stated from interior and exterior perspectives as
predicates, ending with a postcondition on edge increments.
-/

namespace Key

section

variable (K : Key) (i : Fin K.count) (T : ℝ) (n : ℕ)

def IFree (r : Role) (S : Hy View) (win : Hist View → Prop) : Prop :=
  ∃ f : Hy MeanFn, K.SendF i T n S f ∧
    ∀ g : Hy MeanFn, K.SendG i T n r f g →
      ∃ ψb ψo : Hy PhaseFn,
        K.PhaseAt i T S .back g ψb ∧ K.PhaseAt i T S .out g ψo ∧
        win (K.meanMove i n g ψb ψo)

def EFree (C : Cast K.count) (S : Slot K → Hy View) (win : (Slot K → Hist View) → Prop) : Prop :=
  ∀ f : Slot K → Hy MeanFn, (∀ s, K.SendF s.1 T n (S s) (f s)) →
    ∃ g : Slot K → Hy MeanFn, (∀ s, K.SendG s.1 T n (C.role s.1 s.2) (f s) (g s)) ∧
      ∀ ψb ψo : Slot K → Hy PhaseFn,
        (∀ s, K.PhaseAt s.1 T (S s) .back (g s) (ψb s)) →
        (∀ s, K.PhaseAt s.1 T (S s) .out (g s) (ψo s)) →
        win fun s => K.meanMove s.1 n (g s) (ψb s) (ψo s)

/-- First pinned step with locally vanishing drive. Here the initial
messages can be identically zero. Useful so the exterior can prescribe
a particular leading broadcast. -/
def Clear (r : Role) : Prop :=
  n = 4 ∧ Ev (Set.EqOn r.force 0 (K.fleet.diamond i (15*K.fleet.L)))

def IPin (r : Role) (W : Hy WaveFn) (ρ : Receipt) (S : Hy View) (win : Hist View → Prop) : Prop :=
  ∃ (f : Hy MeanFn) (ψp : Hy PhaseFn),
    K.SendF i T n S f ∧ K.PhaseAt i T S .back 0 ψp ∧
    (K.Clear i n r → Ev (f = 0 ∧ ψp = 0)) ∧
    ∀ d, ρ T f ψp d → K.PhaseAt i T S .back d.w d.ψ →
      ∃ (ψo : Hy PhaseFn) (B : Hy (ℝ → WaveFn)),
        K.PhaseAt i T S .out d.w ψo ∧ K.Emits i T W d.z B ∧
        win (K.pinMove i n d.w d.ψ ψo B)

def EPin (C : Cast K.count) (W : Fin K.count → Hy WaveFn) (χ : Exchange K)
    (S : Slot K → Hy View) (win : (Slot K → Hist View) → Prop) : Prop :=
  ∀ (f : Slot K → Hy MeanFn) (ψp : Slot K → Hy PhaseFn),
    (∀ s, K.SendF s.1 T n (S s) (f s)) →
    (∀ s, BoundedOn K.ω.sub (K.overlap s.1 T ∩ K.lane s.1 .back 12) (ψp s)) →
    (∀ s, K.Clear s.1 n (C.role s.1 s.2) → Ev (f s = 0 ∧ ψp s = 0)) →
    χ T f ψp fun d =>
      (∀ s, K.PhaseAt s.1 T (S s) .back (d s).w (d s).ψ) ∧
      ∀ (ψo : Slot K → Hy PhaseFn) (B : Slot K → Hy (ℝ → WaveFn)),
        (∀ s, K.PhaseAt s.1 T (S s) .out (d s).w (ψo s)) →
        (∀ s, K.Emits s.1 T (W s.1) (d s).z (B s)) →
        win fun s => K.pinMove s.1 n (d s).w (d s).ψ (ψo s) (B s)

def IDrive (S : Hy View) (win : Hist View → Prop) : Prop :=
  ∀ B : Hy WaveFn, K.WaveDriven i T n S .back B →
    ∃ O : Hy WaveFn, K.WaveDriven i T n S .out O ∧ win (waveMove n (B+O))

def EDrive (S : Slot K → Hy View) (win : (Slot K → Hist View) → Prop) : Prop :=
  ∃ B : Slot K → Hy WaveFn, (∀ s, K.WaveDriven s.1 T n (S s) .back (B s)) ∧
    ∀ O : Slot K → Hy WaveFn, (∀ s, K.WaveDriven s.1 T n (S s) .out (O s)) →
      win fun s => waveMove n (B s + O s)

def ISend (win : Hist View → Prop) : Prop :=
  ∃ O : Hy WaveFn, K.WaveFree i T n O ∧ win (waveMove n O)

def EReceive (win : (Slot K → Hist View) → Prop) : Prop :=
  ∀ O : Slot K → Hy WaveFn, (∀ s, K.WaveFree s.1 T n (O s)) →
    win fun s => waveMove n (O s)

/-- Interior game; Γ is the edge seed (without gain factor). -/
def IGame (s : Stage) (r : Role) (Γ : Hy WaveFn) (ρ : Receipt)
    (S : Hy View) (win : Hist View → Prop) : Prop :=
  match s with
  | .a =>
    if Even n then
      if r.kind = .pin then K.IPin i T n r (r.gain • Γ) ρ S win
      else K.IFree i T n r S win
    else win 0
  | .b => if n = 2 then win 0 else K.IDrive i T n S win
  | .c => if n = 2 then win 0 else K.ISend i T n win

/-- Exterior game. -/
def EGame (s : Stage) (C : Cast K.count) (Γ : Fin K.count → Hy WaveFn) (χ : Exchange K)
    (S : Slot K → Hy View) (win : (Slot K → Hist View) → Prop) : Prop :=
  match s with
  | .a =>
    if Even n then
      if C.kind = .pin then K.EPin T n C (fun i => C.gain i • Γ i) χ S win
      else K.EFree T n C S win
    else win (fun _ => 0)
  | .b => if n = 2 then win (fun _ => 0) else K.EDrive T n S win
  | .c => if n = 2 then win (fun _ => 0) else K.EReceive T n win

end

end Key

/-!
# Interior and exterior cells: interface

Each cell commits to three things:

* playing matching games at history level and so obtaining an order
  improvement;
* in the nonlinear case, working in finite-dimensional parameter families,
  by mixing results from whole steps (see Mix);
* a saturation-compatible rate scheme to get actual data at the
  designated scale.

This supports **gluing**: all the cells play dual games (see Game), so
we can obtain the order improvements *with matching histories*, which
also mix well. After saturation we then have matching data.

## Saturation scheme

Families of nonlinear approximate solutions produced using successively
many steps should give a limit, still an approximate solution family but of
negligible error and with undiminished estimates. Moreover, *once that
family is chosen*, we want accurate linear responses about its members to
arbitrary allowed requests (Hl; [V] K7).

For this, we use predicates indexed by an accuracy level k; think of k
controlling the power in an error bound. Requiring the predicates for all k
is to be strong enough for the desired application. This encoding lets us
use saturation to take limits while:
* preserving exact invariants;
* arranging uniqueness up to negligible differences via multi-order
  approximation.

For a linear request we can even take a fresh nonlinear family by the same
procedure while simultaneously saturating for the linear response. We then
transfer: each cell's `stable` hypothesis means we can replace the fresh
family with the originally chosen one. E.g., the negligible errors in the
linearized equations can absorb the negligible change, and if we use exact
invariants linear on raw data themselves they are automatically preserved.

## Outline

* `Sheet`: nonlinear history and saturation data. `Thread`: linear.
* `ICell`, `ECell`: interior and exterior cells. These include both
  kinds, via some common predicates for nonlinear and linear problems
  to advance their histories.
* `Builds`: requirements to construct the nonlinear expansion.
* `Responds`: requirements for one linear request.

End products:
* `Sheet.Captured` families,
* linear responses with `Thread.AllRates` at such a family,

both in the format of each cell's own raw data.
-/

def Key.low (K : Key) : ℝ := 8*K.fleet.L
def Key.middle (K : Key) : ℝ := 12*K.fleet.L

/-- Smaller size of interior diamond. -/
structure Key.Tighten (K : Key) (T U : ℝ) : Prop where
  large : K.Range T
  small : K.Range U
  lt : U < T

def Limited {P : Type*} [Norm P] (p : Hy P) : Prop := ‖p‖ ≲ 1

/-- Family of histories, indexed by points in a parameter space P. -/
abbrev HistFam (P R : Type*) := Hy (P → ℝ → R)

/-- Evaluation at the designated scale. -/
def Key.evalFam (K : Key) {P R : Type*} (x : HistFam P R) : Hy (P → R) :=
  fun p => x p K.ω.a

/-! ## Nonlinear expansions -/

/-- Predicates for advancing nonlinear steps and capturing them by
saturation. R the raw data module, P the parameter space. -/
structure Sheet (P R : Type*) where
  /-- At row n, diamond size T and parameter p: quality required to
  enter the step. Row 1 used just for mixing into row 2; we may start
  there with zero history. -/
  Good : ℕ → ℝ → Hy P → Hist R → Prop
  /-- Quality of increments (think of order n). -/
  Shift : ℕ → ℝ → Hist R → Prop
  /-- Quality to level k of an evaluated family. -/
  Rate : ℕ → Hy (P → R) → Prop
  /-- Proximity to level k of two evaluated families. -/
  Close : ℕ → Hy (P → R) → Hy (P → R) → Prop

namespace Sheet

variable {P R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [AddCommGroup R] [Module ℝ R]
variable (S : Sheet P R) (K : Key)

/-- Good represented family based at zero. -/
structure Clean (n : ℕ) (T : ℝ) (g : Grid P) (x : HistFam P R) : Prop where
  reps : Ev (g.Reps x)
  origin : Ev (x 0 = 0)
  good (p : Hy P) : Limited p → S.Good n T p (x p)

/-- Final condition on an evaluated family. The approximation property
allows recovery of any sufficiently high order with actual histories on
a middle diamond (allowing further shrinking to the low size). -/
structure Captured (u : Hy (P → R)) : Prop where
  origin : Ev (u 0 = 0)
  rate (k : ℕ) : S.Rate k u
  approximate (n : ℕ) : 3 ≤ n → ∃ (g : Grid P) (x : HistFam P R),
    S.Clean n K.middle g x ∧ ∀ k ≤ n, S.Close k (K.evalFam x) u

/-- Laws for mixing and saturation. -/
structure Laws : Prop where
  origin {n T} : 1 ≤ n → K.Range T → S.Good n T 0 0
  initial {T} {p : Hy P} : K.Range T → Limited p → S.Good 1 T p 0
  restrict {n T U} {p : Hy P} {x : Hist R} : 1 ≤ n → Limited p →
    K.Tighten T U → S.Good n T p x → S.Good n U p x
  lower {m n T} {p : Hy P} {x : Hist R} :
    3 ≤ m → m ≤ n → Limited p → K.Range T → S.Good n T p x → S.Good m T p x
  zero {n T} : 1 ≤ n → K.Range T → S.Shift n T 0
  add {n T} {x y : Hist R} : 1 ≤ n → K.Range T →
    S.Shift n T x → S.Shift n T y → S.Shift n T (x+y)
  shrink {n T U} {x : Hist R} : 1 ≤ n → K.Tighten T U → S.Shift n T x → S.Shift n U x
  mix {n T} {g G : Grid P} {x y : HistFam P R} :
    1 ≤ n → K.Range T → g.Next n G →
    S.Clean n T g x → (n = 1 → Ev (x = 0)) →
    Ev (G.Reps y) →
    (∀ j, S.Good (n+1) T (G.node j) (y (G.node j))) →
    (∀ j, S.Shift n T (y (G.node j) - x (G.node j))) →
    ∀ p : Hy P, Limited p → S.Good (n+1) T p (y p) ∧ S.Shift n T (y p - x p)
  eval {k n} {g : Grid P} {x : HistFam P R} :
    5 ≤ n → k ≤ n → S.Clean n K.low g x → S.Rate k (K.evalFam x)
  close {k n} {g G : Grid P} {x y : HistFam P R} :
    5 ≤ n → k ≤ n → g.Next n G →
    S.Clean n K.low g x → S.Clean (n+1) K.low G y →
    (∀ p : Hy P, Limited p → S.Shift n K.low (y p - x p)) →
    S.Close k (K.evalFam x) (K.evalFam y)
  equivalence (k : ℕ) : Equivalence (S.Close k)
  plateau_rate (k : ℕ) : Plateau (S.Rate k)
  plateau_close (k : ℕ) (u : Hy (P → R)) : Plateau (S.Close k u)

end Sheet

/-! ## Linear responses -/

/-- Linear requirements. R the background raw module; A raw active
(possibly paired). -/
structure Thread (R A : Type*) where
  Good : ℕ → ℝ → Hist R → Hist A → Prop
  Rate : ℕ → Hy R → Hy A → Prop

namespace Thread

variable {P R A : Type*}
variable (L : Thread R A)

/-- Final condition on a response about evaluated data. -/
def AllRates (u : Hy R) (v : Hy A) : Prop :=
  ∀ k, L.Rate k u v

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [AddCommGroup R] [Module ℝ R] [Zero A]

structure Laws (S : Sheet P R) (K : Key) (start : ℕ) (p : Hy P) : Prop where
  initial {T} {bg : Hist R} : K.Range T → S.Good (start+1) T p bg → L.Good start T bg 0
  eval {k n} {g : Grid P} {x : HistFam P R} {y : Hist A} :
    start ≤ n → 5 ≤ n → k ≤ n →
    S.Clean (n+1) K.low g x →
    L.Good n K.low (x p) y →
    L.Rate k (x p K.ω.a) (y K.ω.a)
  plateau_rate (k : ℕ) : Plateau fun z : Hy (R × A) => L.Rate k z.1 z.2
  stable {u u' : Hy (P → R)} {v : Hy A} :
    S.Captured K u → S.Captured K u' → (∀ k, S.Close k u u') →
    L.AllRates (u p) v → L.AllRates (u' p) v

end Thread

/-! ## Cell format -/

/-- Play for every log value; can use wins for any sufficiently
long initial segment of nonnegative integer log values to finish.
This is how we interpolate at the end of each stage. -/
def Session {M : Type*}
    (play : ℝ → (M → Prop) → Prop) (finish : (d : ℕ) → (Fin (d+1) → M) → Prop) :
    Prop :=
  ∃ (d : ℕ) (win : ℝ → M → Prop),
    (∀ ℓ, play ℓ (win ℓ)) ∧
    ∀ D ≥ d, ∀ u : Fin (D+1) → M, (∀ j, win j.val (u j)) → finish D u

/-- Interior cell (one real channel). -/
structure ICell (P R : Type*) [AddCommGroup R] [Module ℝ R] where
  view : R →ₗ[ℝ] View
  /-- Given role and (row, stage, diamond size), readiness criterion
  on background and active histories. -/
  Ready : Role → ℕ → Stage → ℝ → Hist R → Hist R → Prop
  Shift : ℕ → ℝ → Hist R → Prop
  NRate : ℕ → Hy (P → R) → Prop
  Close : ℕ → Hy (P → R) → Hy (P → R) → Prop
  LRate : Role → ℕ → Hy R → Hy R → Prop

/-- Exterior cell. Sessions are further labeled by jobs in J (specifying
e.g. twists and targets). -/
structure ECell (K : Key) (P R J : Type*) [AddCommGroup R] [Module ℝ R] where
  view : Fin K.count → R →ₗ[ℝ] View
  Ready : J → ℕ → Stage → ℝ → Hist R → Hist (Bool → R) → Prop
  Shift : ℕ → ℝ → Hist R → Prop
  NRate : ℕ → Hy (P → R) → Prop
  Close : ℕ → Hy (P → R) → Hy (P → R) → Prop
  LRate : J → ℕ → Hy R → Hy (Bool → R) → Prop

variable {P R J : Type*} [AddCommGroup R] [Module ℝ R]

namespace ICell

variable (c : ICell P R)

def sheet (nonlinear : Hy P → Role) : Sheet P R where
  Good n T p x := c.Ready (nonlinear p) n .a T 0 x
  Shift := c.Shift
  Rate := c.NRate
  Close := c.Close

def thread (r : Role) : Thread R R where
  Good n T := c.Ready r n .a T
  Rate := c.LRate r

variable (K : Key) (i : Fin K.count) (Γ : Hy WaveFn)

/-- Session for one interior stage, with output size U. -/
def Plays (r : Role) (ρ : Receipt) (n : ℕ) (s : Stage) (U : ℝ)
    (bg x : Hist R) : Prop :=
  Session
    (fun ℓ => K.IGame i U n s r Γ ρ
      (K.radar i U r n (fun b => c.view (bg b)) (fun b => c.view (x b)) ℓ))
    (fun _ u =>
      ∃ y : Hist R,
        c.Ready r (s.nextRow n) s.next U bg y ∧
        (r.kind = .nonlinear → c.Shift n U (y-x)) ∧
        K.Seen i U (fun b => c.view (y b - x b)) (logmix fun j => u j))

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (nonlinear : Hy P → Role)

/-- Requirements for the nonlinear interior construction (where all
`nonlinear p` have kind nonlinear, so receipt rule is unused). -/
structure Builds : Prop where
  laws : (c.sheet nonlinear).Laws K
  kick {T} {p : Hy P} : K.Range T → Limited p →
    ∃ x : Hist R, (c.sheet nonlinear).Good 2 T p x ∧ c.Shift 1 T x ∧
      K.Seen i T (fun b => c.view (x b)) (waveMove 1 ((nonlinear p).gain • Γ))
  plays (ρ : Receipt) {n s T U} {p : Hy P} {x : Hist R} :
    2 ≤ n → Limited p → K.Tighten T U →
    c.Ready (nonlinear p) n s T 0 x →
    c.Plays K i Γ (nonlinear p) ρ n s U 0 x

/-- Requirements for one linear role about a given point of the family. -/
structure Responds (p : Hy P) (r : Role) (ρ : Receipt) : Prop where
  laws : (c.thread r).Laws (c.sheet nonlinear) K r.kind.start p
  plays {n s T U} {bg x : Hist R} :
    r.kind.start ≤ n → K.Tighten T U → (c.sheet nonlinear).Good (n+1) T p bg →
    c.Ready r n s T bg x →
    (n = r.kind.start → s = .a → Ev (x = 0)) →
    c.Plays K i Γ r ρ n s U bg x

end ICell

namespace ECell

variable {K : Key} (c : ECell K P R J)

def sheet (nl : Hy P → J) : Sheet P R where
  Good n T p x := c.Ready (nl p) n .a T 0 (fun b _ => x b)
  Shift := c.Shift
  Rate := c.NRate
  Close := c.Close

def thread (j : J) : Thread R (Bool → R) where
  Good n T := c.Ready j n .a T
  Rate := c.LRate j

variable (Γ : Fin K.count → Hy WaveFn)

/-- Literal equality of the two channels. -/
def Twin {X : Type*} (x : Hist (Bool → X)) : Prop :=
  ∀ [UIdx] (b : ℝ) (j : Bool), x b j = x b false

/-- Session for one exterior stage. In the nonlinear case we start
with duplicate channels. The game is played for *both* channels to
simplify lifting complex theorems to handle single real nonlinear
problems; at the end of that game we keep only the first channel and
duplicate again. Thus matching here is required only for the first
channel (`false`) in the nonlinear case. -/
def Plays (job : J) (C : Cast K.count) (χ : Exchange K) (n : ℕ) (s : Stage) (U : ℝ)
    (bg : Hist R) (x : Hist (Bool → R)) : Prop :=
  Session
    (fun ℓ => K.EGame U n s C Γ χ fun q =>
      K.radar q.1 U (C.role q.1 q.2) n
        (fun b => c.view q.1 (bg b)) (fun b => c.view q.1 (x b q.2)) ℓ)
    (fun _ u =>
      ∃ y : Hist (Bool → R),
        c.Ready job (s.nextRow n) s.next U bg y ∧
        (C.kind = .nonlinear → Twin y ∧ c.Shift n U (fun b => y b false - x b false)) ∧
        ∀ q : Slot K, (C.kind = .nonlinear → q.2 = false) →
          K.Seen q.1 U (fun b => c.view q.1 (y b q.2 - x b q.2))
            (logmix fun j => u j q))

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (nl : Hy P → J)

structure Builds (nonlinear : Hy P → Chorus K.count) : Prop where
  laws : (c.sheet nl).Laws K
  kick {T} {p : Hy P} : K.Range T → Limited p →
    ∃ x : Hist R, (c.sheet nl).Good 2 T p x ∧ c.Shift 1 T x ∧
      ∀ i, K.Seen i T (fun b => c.view i (x b)) (waveMove 1 ((nonlinear p).gain i • Γ i))
  plays (χ : Exchange K) {n s T U} {p : Hy P} {x : Hist R} :
    2 ≤ n → Limited p → K.Tighten T U →
    c.Ready (nl p) n s T 0 (fun b _ => x b) →
    c.Plays Γ (nl p) (nonlinear p).dup χ n s U 0 (fun b _ => x b)

structure Responds (p : Hy P) (job : J) (C : Cast K.count) (χ : Exchange K) : Prop where
  laws : (c.thread job).Laws (c.sheet nl) K C.kind.start p
  plays {n s T U} {bg : Hist R} {x : Hist (Bool → R)} :
    C.kind.start ≤ n → K.Tighten T U → (c.sheet nl).Good (n+1) T p bg →
    c.Ready job n s T bg x →
    c.Plays Γ job C χ n s U bg x

end ECell

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK
