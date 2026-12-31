module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Query
public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Tip
public import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Cell
public import OAI.MathematicalPhysics.NewtonianGravity.Setting
public import OAI.MathematicalPhysics.NewtonianGravity.One.Echo
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Forecast
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

/-!
# Prediction of encounter data

Interface for local prediction (§ZC). A panel is a possible value of the local data
as the dither varies. Here we specify the queries of panels (and poses)
and their prediction. Other properties establishing that they are suitable
for use as references etc. are specified in `Backstage`.

Choices are from the forecast; details hidden for light dependencies.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Three (Dim Setting)

/-- The data of a given encounter that may depend on a dither. We require
that these be piecewise constant in the dither with only polynomially
many cut points. Other data, such as the assignment of a channel through
the isolated installation, do not depend on the dither and hence are
not here. Throughout, dither dependence is considered for fixed run
(including its entire schedule). -/
@[ext]
structure Panel (D : Dim) where
  setting : Setting D
  /-- Reference matched to the other end of the flight. -/
  tip : Side → Match.Tip D.d

instance (D : Dim) : Inhabited (Panel D) :=
  ⟨⟨default, fun _ => 0⟩⟩

namespace Problem

open Filter NC
open Predict (cell Clear)

variable {P : Problem}

/-- Seed used in predicting via discretization of the masses. Same on a whole run,
included in every settings word. -/
def Run.seed (x : P.Run) : ℕ := x.forecast.seed

/-- Polarity (`true` for inversion through the origin). -/
def Query.flip (q : P.Query) : Bool := (P.atlas q.k).flip q.i

def Query.panel (q : P.Query) (ζ : ℝ) : Panel P.D :=
  ⟨q.x.forecast.setting q.i ζ, q.x.tips ζ q.i⟩

/-- Cut points for dither dependence. -/
def Query.cuts (q : P.Query) : Finset ℝ := q.x.forecast.cuts q.i

/-- An identifier, in a finite set per design and side. -/
def Query.index (q : P.Query) (s : Side) : ℕ :=
  code (q.song.key (P.atlas q.k).J (edgeAt q.i s))

@[expose] section

variable {α : Type}

/-- Hint for site measurements, included in header. -/
def Query.order (q : P.Query) : P.D.Order :=
  P.hint q.k (P.poseRow q.k).1 q.flip q.song q.i

def Query.sign (q : P.Query) : ℝ := Match.parity q.flip

/-- Information sufficient to recover the layout. -/
structure Seen (S : Late P.Outer α) (q : α → P.Query) : Prop extends Heard S q where
  seed : Free S fun a => (q a).x.seed

/-- Also aware of a panel. -/
structure Aware (S : Late P.Outer α) (q : α → P.Query)
    (p : α → Panel P.D) : Prop extends Seen S q where
  setting : Free S fun a => (p a).setting
  tip (s : Side) : Cheap S fun a => (p a).tip s

/-- The pose can be predicted **before** knowing the dither. -/
def PoseCheap (P : Problem) : Prop :=
  ∀ ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄,
    Seen S q → Cheap S (fun a => (q a).x.poseVar)

structure CutOK (q : P.Query) : Prop where
  card : q.cuts.card ≤ q.n ^ 2
  empty : q.i = 0 → q.cuts = ∅
  panel : ∀ {ζ ζ'}, cell q.cuts ζ = cell q.cuts ζ' → q.panel ζ = q.panel ζ'

/-- Local prediction spec. Once `Seen`, we need only predict the
dither to become `Aware`, assuming a margin at cut points. -/
structure ScreenOK (P : Problem) : Prop where
  posed : P.Posed
  poseCheap : P.PoseCheap
  cuts : ∀ᶠ q in P.queries, CutOK q
  aware ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄ ⦃ζ : α → ℝ⦄ :
    Seen S q → Cheap S ζ →
    (∀ᶠ a in S.l, |ζ a| ≤ 10 ∧ Clear (q a).cuts (ζ a) (q a).L⁻¹) →
    Aware S q (fun a => (q a).panel (ζ a))

/-!
## Locality and starting up the prediction

An encounter does not have direct access to its references. From sensory
data it can form coarse readings (`Initial`). It would like to recover
references (`Seen`), but this may take information carried between
encounters in a continuous degree of freedom (dither). This information
can be nearly invisible until referred to the proper frame. We say the
program can listen if it can go from initial to seen, given the ability to
read the dither once it can predict the reference layout. This implication
requires the dither guard: nearby values decode to the same ghost prefix
and that prefix agrees with the one in this run. The dither itself is
not included among the initial readings.

The guard will be used in splicing different schedules by dither, for
which we also provide exact locality: if switching to another ghost with
sufficient agreement, there is no change to current references.
-/

structure Initial (S : Late P.Outer α) (q : α → P.Query) : Prop extends Preheard S q where
  seed : Free S fun a => (q a).x.seed
  msg : Free S fun a => (q a).song.msg (q a).i.natAbs

def Query.listens (q : P.Query) (ζ : ℝ) : Prop :=
  Echo.guard P.m q.x.z q.h q.x.ghost ((ζ - 1) / (2 * (1 / 1000)) + 1 / 2)

def Listens (P : Problem) : Prop :=
  ∀ ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄ ⦃ζ : α → ℝ⦄,
    Initial S q →
    (Cheap S (fun a => (q a).y) → Cheap S ζ) →
    (∀ᶠ a in S.l, (q a).listens (ζ a)) →
    Seen S q

/-- Agreement of current references. -/
structure Query.Replica (q q' : P.Query) : Prop where
  i : q.i = q'.i
  h : q.h = q'.h
  n : q.n = q'.n
  o : q.o = q'.o
  E : q.x.E = q'.x.E
  J : q.x.J = q'.x.J
  V : q.V = q'.V
  site : q.site = q'.site
  y : q.y = q'.y
  leg : q.leg = q'.leg
  gain : q.gain = q'.gain
  time : q.time = q'.time
  flip : q.flip = q'.flip
  index : q.index = q'.index
  cuts : q.cuts = q'.cuts
  panel : q.panel = q'.panel

def Replicates (P : Problem) : Prop :=
  ∃ B : Three.Knobs → ℕ, ∀ᶠ q in P.queries, ∀ τ : Ghost,
    τ.label q.x.c (B q.k * q.n) = q.x.ghost.label q.x.c (B q.k * q.n) →
    (q.withGhost τ).Replica q

/-! ## Shifting and extending contexts of local prediction -/

variable {β : Type} {S : Late P.Outer α} {T : Late P.Outer β}
  {q q' : α → P.Query} {p p' : α → Panel P.D} {f : β → α}

theorem Heard.lift (h : Heard S q) (e : S.Ext T f) : Heard T (fun b => q (f b)) :=
  ⟨⟨h.toHere.lift e, h.center.lift e, h.prog.lift e, h.idx.lift e, h.mass.lift e, h.z.lift e⟩,
    fun B => ((h.listen B).lift e).congr
      (Eventually.of_forall fun _ => by dsimp only [Function.comp_apply]; rw [e.n])⟩

theorem Seen.lift (h : Seen S q) (e : S.Ext T f) : Seen T (fun b => q (f b)) :=
  ⟨h.toHeard.lift e, h.seed.lift e⟩

theorem Aware.lift (h : Aware S q p) (e : S.Ext T f) :
    Aware T (fun b => q (f b)) (fun b => p (f b)) :=
  ⟨h.toSeen.lift e, h.setting.lift e, fun s => (h.tip s).lift e⟩

theorem Heard.congr (h : Heard S q) (e : q =ᶠ[S.l] q') : Heard S q' where
  toHere := h.toHere.congr e
  center := h.center.congr (e.fun_comp (·.x.c))
  prog := h.prog.congr (e.fun_comp (·.x.prog))
  idx := h.idx.congr (e.fun_comp Query.i)
  mass := h.mass
  z := h.z.congr (e.fun_comp (·.x.z))
  listen B := (h.listen B).congr (e.mono fun _ he => by dsimp only; rw [he])

theorem Seen.congr (h : Seen S q) (e : q =ᶠ[S.l] q') : Seen S q' :=
  ⟨h.toHeard.congr e, h.seed.congr (e.fun_comp (·.x.seed))⟩

theorem Aware.congr (h : Aware S q p) (e : q =ᶠ[S.l] q') (d : p =ᶠ[S.l] p') :
    Aware S q' p' :=
  ⟨h.toSeen.congr e, h.setting.congr (d.fun_comp Panel.setting),
    fun s => (h.tip s).congr (d.fun_comp (·.tip s))⟩

theorem Heard.shift (h : Heard S q) (j : ℤ) : Heard S (fun a => (q a).shift j) := by
  refine ⟨⟨h.toHere.shift j, h.center, h.prog, ?_, h.mass, h.z⟩, h.listen⟩
  exact fun r hr => (h.idx r hr).mono fun _ hi => hi.intAdd (.const j)

theorem Seen.shift (h : Seen S q) (j : ℤ) : Seen S (fun a => (q a).shift j) :=
  ⟨h.toHeard.shift j, h.seed⟩

theorem Heard.prev (h : Heard S q) : Heard S (fun a => (q a).prev) := h.shift (-1)

theorem Heard.next (h : Heard S q) : Heard S (fun a => (q a).next) := h.shift 1

theorem Seen.prev (h : Seen S q) : Seen S (fun a => (q a).prev) := h.shift (-1)

theorem Seen.next (h : Seen S q) : Seen S (fun a => (q a).next) := h.shift 1

end
end Problem
end OAI.MathematicalPhysics.NewtonianGravity.One
