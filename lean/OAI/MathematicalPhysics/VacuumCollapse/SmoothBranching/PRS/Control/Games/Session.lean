module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Lobby

/-!
# WKB matching games and deterministic strategies

Protocol after `Stab.Laser.GlobalK.Game` (see there for explanation),
with this difference: the strategy is an explicit piece of data, given by
ordinary functions. This will let us construct sequences *internally* for
the laser synchronization problem, as well as play hyper-many simultaneous
games. We make one exception: the pin correction in stage A needn't be
deterministic for the exterior.

Terminology:

* `Mode`: which game is played at a stage.
* `IScript`, `EScript`: strategies for the interior and exterior cells
  at a single log value. A single game produces a correction history
  (one for each cell; kept to that cell) and an agreed edge history
  (for each slot).
* `IActs`, `EActs`: strategies respect the protocol and produce
  wins — that is, correction histories and edge histories satisfying
  specified postconditions.
* `IPlan`, `EPlan`: scripts parametrized by log, plus a degree.
* `IPlays`, `EPlays`: plans achieve a goal by interpolation once a
  sufficient degree is chosen.
* `IBuilds`, `EBuilds`: local requirements to construct the nonlinear
  expansions.
* `IResponds`, `EResponds`: likewise for one linear problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ContDiff

open Ultra Stab Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Stab.Laser.Polar.Reef

inductive Mode
  | free | pin | drive | serve | idle
deriving DecidableEq

def mode (k : Kind) (n : ℕ) (s : Stage) : Mode :=
  match s with
  | .a => if Even n then (if k = .pin then .pin else .free) else .idle
  | .b => if n = 2 then .idle else .drive
  | .c => if n = 2 then .idle else .serve

/-! ## Scripts -/

structure IScript (R : Type) where
  /-- Offered in modes free, pin. -/
  f : MeanFn
  freeBack : MeanFn → PhaseFn
  freeOut : MeanFn → PhaseFn
  free : MeanFn → ℝ → R
  ψp : PhaseFn
  pinOut : Delivery → PhaseFn
  emits : Delivery → ℝ → WaveFn
  pin : Delivery → ℝ → R
  driveOut : WaveFn → WaveFn
  drive : WaveFn → ℝ → R
  serveOut : WaveFn
  serve : ℝ → R
  idle : ℝ → R

structure EScript (I X : Type) where
  freeG : Multi I MeanFn → Multi I MeanFn
  free : Multi I MeanFn → Multi I PhaseFn → Multi I PhaseFn → ℝ → Bool → X
  driveBack : Multi I WaveFn
  drive : Multi I WaveFn → ℝ → Bool → X
  serve : Multi I WaveFn → ℝ → Bool → X
  idle : ℝ → Bool → X

instance {R : Type} [Zero R] : Zero (IScript R) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance {I X : Type} [Zero X] : Zero (EScript I X) :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

abbrev IWin (R : Type) := Hist R → Hist View → Prop
abbrev EWin (I X : Type) := Hist (Bool → X) → (HSlot I → Hist View) → Prop

variable {R I X : Type}

def IActs (H : Harbor) (T : ℝ) (n : ℕ) (m : Mode)
    (W : Hy WaveFn) (special : Prop) (ρ : Receipt) (S : Hy View)
    (i : Hy (IScript R)) (win : IWin R) : Prop :=
  match m with
  | .free =>
    SendF H T S i.f ∧
    ∀ g : Hy MeanFn, SendG H T i.f g →
      PhaseAt H T S .back g (i.freeBack g) ∧
      PhaseAt H T S .out g (i.freeOut g) ∧
      win (i.free g) (meanMove H.q n g (i.freeBack g) (i.freeOut g))
  | .pin =>
    SendF H T S i.f ∧ PhaseAt H T S .back 0 i.ψp ∧
    (special → Ev (i.f = 0 ∧ i.ψp = 0)) ∧
    ∀ d : Hy Delivery, ρ T i.f i.ψp d → PhaseAt H T S .back d.w d.ψ →
      PhaseAt H T S .out d.w (i.pinOut d) ∧ Emits H T W d.z (i.emits d) ∧
      win (i.pin d) (pinMove H.q n d.w d.ψ (i.pinOut d) (i.emits d))
  | .drive =>
    ∀ B : Hy WaveFn, WaveDriven H T n S .back B →
      WaveDriven H T n S .out (i.driveOut B) ∧
      win (i.drive B) (waveMove n (B + i.driveOut B))
  | .serve => WaveFree H T n i.serveOut ∧ win i.serve (waveMove n i.serveOut)
  | .idle => win i.idle 0

def EActs (v : Venue I) (T : ℝ) (n : ℕ) (m : Mode)
    (W : Hy (I → WaveFn)) (special : Prop) (χ : Exchange I)
    (S : HSlot I → Hy View) (e : Hy (EScript I X)) (win : EWin I X) : Prop :=
  match m with
  | .free =>
    ∀ f : Hy (Multi I MeanFn),
      (∀ q : HSlot I, v.Live q → SendF (v.harbor q.idx) T (S q) (f q.val)) →
      (∀ q : HSlot I, v.Live q → SendG (v.harbor q.idx) T (f q.val) (e.freeG f q.val)) ∧
      ∀ ψb ψo : Hy (Multi I PhaseFn),
        (∀ q : HSlot I, v.Live q →
          PhaseAt (v.harbor q.idx) T (S q) .back (e.freeG f q.val) (ψb q.val)) →
        (∀ q : HSlot I, v.Live q →
          PhaseAt (v.harbor q.idx) T (S q) .out (e.freeG f q.val) (ψo q.val)) →
        win (e.free f ψb ψo)
          (fun q => meanMove (v.board.inlet q.idx) n (e.freeG f q.val) (ψb q.val) (ψo q.val))
  | .pin =>
    ∀ f : Hy (Multi I MeanFn),
      (∀ q : HSlot I, v.Live q → SendF (v.harbor q.idx) T (S q) (f q.val)) →
      (special → ∀ q : HSlot I, v.Live q → Ev (f q.val = 0)) →
      χ T f fun d =>
        (∀ q : HSlot I, v.Live q →
          PhaseAt (v.harbor q.idx) T (S q) .back (d q.val).w (d q.val).ψ) ∧
        ∀ (ψo : Hy (Multi I PhaseFn)) (B : Hy (Multi I (ℝ → WaveFn))),
          (∀ q : HSlot I, v.Live q →
            PhaseAt (v.harbor q.idx) T (S q) .out (d q.val).w (ψo q.val)) →
          (∀ q : HSlot I, v.Live q → Emits (v.harbor q.idx) T (W q.idx) (d q.val).z (B q.val)) →
          ∃ Δ : Hist (Bool → X), win Δ
            (fun q => pinMove (v.board.inlet q.idx) n (d q.val).w (d q.val).ψ (ψo q.val) (B q.val))
  | .drive =>
    (∀ q : HSlot I, v.Live q →
      WaveDriven (v.harbor q.idx) T n (S q) .back (e.driveBack q.val)) ∧
    ∀ O : Hy (Multi I WaveFn),
      (∀ q : HSlot I, v.Live q → WaveDriven (v.harbor q.idx) T n (S q) .out (O q.val)) →
      win (e.drive O) (fun q => waveMove n (e.driveBack q.val + O q.val))
  | .serve =>
    ∀ O : Hy (Multi I WaveFn),
      (∀ q : HSlot I, v.Live q → WaveFree (v.harbor q.idx) T n (O q.val)) →
      win (e.serve O) (fun q => waveMove n (O q.val))
  | .idle => win e.idle (fun _ => 0)

/-! ## Plans -/

structure Plan (A : Type) where
  deg : ℕ
  run : ℝ → A

abbrev IPlan (R : Type) := Plan (IScript R)
abbrev EPlan (I X : Type) := Plan (EScript I X)

variable [AddCommGroup R] [Module ℝ R] [AddCommGroup X] [Module ℝ X]

/-- Play each game with known win predicate. Given wins on an interpolation
grid of any standard degree large enough (using the degree stored in the
plan, itself standard finite), we achieve the goal `unlock` on the
log-interpolated correction. -/
def IPlays (H : Harbor)
    (view : Hy (R →ₗ[ℝ] View))
    (T : ℝ) (k : Kind) (n : ℕ) (s : Stage)
    (force : Hy MeanFn) (W : Hy WaveFn)
    (special : Prop) (ρ : Receipt)
    (bg x : Hist R) (plan : Hy (IPlan R)) (unlock : Hist R → Prop) : Prop :=
  (∃ d : ℕ, Ev (plan.deg = d)) ∧
  ∃ win : ℝ → IWin R,
    (∀ ℓ, IActs H T n (mode k n s) W special ρ
      (radar H T k force n (fun b => view (bg b)) (fun b => view (x b)) ℓ)
      (plan.run ℓ) (win ℓ)) ∧
    ∀ (D : ℕ), Ev (plan.deg ≤ D) →
      ∀ (δ : Fin (D+1) → Hist R) (u : Fin (D+1) → Hist View),
        (∀ j : Fin (D+1), win j.val (δ j) (u j)) →
        ∀ Δ : Hist R, Ev (Δ = logmix fun j => δ j) →
          unlock Δ ∧ Seen H T (fun b => view (Δ b)) (logmix fun j => u j)

/-- Exterior analogue. Channels are paired; the edge outcome is sent to all
live slots. -/
def EPlays (v : Venue I)
    (view : Hy (I → X →ₗ[ℝ] View))
    (T : ℝ) (k : Kind) (n : ℕ) (s : Stage)
    (force : Hy (Multi I MeanFn)) (W : Hy (I → WaveFn))
    (special : Prop) (χ : Exchange I)
    (bg : Hist X) (x : Hist (Bool → X))
    (plan : Hy (EPlan I X)) (unlock : Hist (Bool → X) → Prop) : Prop :=
  (∃ d : ℕ, Ev (plan.deg = d)) ∧
  ∃ win : ℝ → EWin I X,
    (∀ ℓ, EActs v T n (mode k n s) W special χ
      (fun q => radar (v.harbor q.idx) T k (force q.val) n
        (fun b => view q.idx (bg b)) (fun b => view q.idx (x b q.bit)) ℓ)
      (plan.run ℓ) (win ℓ)) ∧
    ∀ (D : ℕ), Ev (plan.deg ≤ D) →
      ∀ (δ : Fin (D+1) → Hist (Bool → X)) (u : Fin (D+1) → HSlot I → Hist View),
        (∀ j : Fin (D+1), win j.val (δ j) (u j)) →
        ∀ Δ : Hist (Bool → X), Ev (Δ = logmix fun j => δ j) →
          unlock Δ ∧ ∀ q : HSlot I, v.Live q →
            Seen (v.harbor q.idx) T (fun b => view q.idx (Δ b q.bit)) (logmix fun j => u j q)

/-! ## Requirements in the nonlinear construction -/

structure IBuilder (R : Type) where
  kick : ℝ → Gain → ℝ → R
  plan : ℝ → ℝ → ℕ → Stage → Gain → (ℝ → R) → IPlan R

structure EBuilder (I X : Type) where
  kick : ℝ → Gain → ℝ → X
  plan : ℝ → ℝ → ℕ → Stage → Gain → (ℝ → X) → EPlan I X

structure IBuilds (H : Harbor) (view : Hy (R →ₗ[ℝ] View)) (S : Slate R)
    (seed : Hy Gain → Hy WaveFn) (i : Hy (IBuilder R)) : Prop where
  law : S.Law H.L
  kick {T} {d : Hy Gain} : Range H.L T → Limited d →
    S.Good T 2 .a d (i.kick T d) ∧ S.Shift T 1 (i.kick T d) ∧
    Seen H T (fun b => view (i.kick T d b)) (waveMove 1 (seed d))
  plays {T U n s} {d : Hy Gain} {x : Hist R} :
    Tighten H.L T U → 2 ≤ n → Limited d → S.Good T n s d x →
    ∃ ρ, IPlays H view U .nonlinear n s 0 (seed d) False ρ 0 x
      (i.plan T U n s d x)
      (fun Δ => S.Good U (s.nextRow n) s.next d (x+Δ) ∧ S.Shift U n Δ)

structure EBuilds (v : Venue I) (view : Hy (I → X →ₗ[ℝ] View)) (S : Slate X)
    (seed : Hy Gain → Hy (I → WaveFn)) (e : Hy (EBuilder I X)) : Prop where
  law : S.Law v.L
  kick {T} {d : Hy Gain} : Range v.L T → Limited d →
    S.Good T 2 .a d (e.kick T d) ∧ S.Shift T 1 (e.kick T d) ∧
    ∀ i : Hy I, v.Used i →
      Seen (v.harbor i) T (fun b => view i (e.kick T d b)) (waveMove 1 (seed d i))
  plays {T U n s} {d : Hy Gain} {x : Hist X} :
    Tighten v.L T U → 2 ≤ n → Limited d → S.Good T n s d x →
    ∃ χ, EPlays v view U .nonlinear n s 0 (seed d) False χ 0 (fun b _ => x b)
      (e.plan T U n s d x)
      (fun Δ =>
        S.Good U (s.nextRow n) s.next d (fun b => x b + Δ b false) ∧
        S.Shift U n (fun b => Δ b false))

/-! ## Requirements for a linear response -/

abbrev IResponder (R : Type) :=
  ℝ → ℝ → ℕ → Stage → (ℝ → R) → (ℝ → R) → IPlan R

abbrev EResponder (I X : Type) :=
  ℝ → ℝ → ℕ → Stage → (ℝ → X) → (ℝ → Bool → X) → EPlan I X

structure IResponds (H : Harbor) (view : Hy (R →ₗ[ℝ] View))
    (S : Slate R) (d : Hy Gain) (L : Trial R R)
    (k : Kind) (force : Hy MeanFn) (W : Hy WaveFn)
    (special : Prop) (ρ : Receipt)
    (i : Hy (IResponder R)) : Prop where
  initial {T m} {bg : Hist R} :
    Range H.L T → 5 ≤ m → S.Good T m .a d bg → L.Good T 4 .a bg 0
  plays {T U m n s} {bg x : Hist R} :
    Tighten H.L T U → 4 ≤ n → n+1 ≤ m →
    S.Good T m .a d bg → L.Good T n s bg x →
    (n = 4 → s = .a → ∀ [UIdx], x = 0) →
    IPlays H view U k n s force W (special ∧ n = 4) ρ bg x
      (i T U n s bg x) (fun Δ => L.Good U (s.nextRow n) s.next bg (x+Δ))

structure EResponds (v : Venue I) (view : Hy (I → X →ₗ[ℝ] View))
    (S : Slate X) (d : Hy Gain) (L : Trial X (Bool → X))
    (k : Kind) (force : Hy (Multi I MeanFn)) (W : Hy (I → WaveFn))
    (special : Prop) (χ : ℕ → Exchange I)
    (e : Hy (EResponder I X)) : Prop where
  initial {T m} {bg : Hist X} :
    Range v.L T → 5 ≤ m → S.Good T m .a d bg → L.Good T 4 .a bg 0
  plays {T U m n s} {bg : Hist X} {x : Hist (Bool → X)} :
    Tighten v.L T U → 4 ≤ n → n+1 ≤ m →
    S.Good T m .a d bg → L.Good T n s bg x →
    (n = 4 → s = .a → ∀ [UIdx], x = 0) →
    EPlays v view U k n s force W (special ∧ n = 4) (χ n) bg x
      (e T U n s bg x) (fun Δ => L.Good U (s.nextRow n) s.next bg (x+Δ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games
