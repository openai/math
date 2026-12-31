module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Defs
public import OAI.NumberTheory.Langlands.EngineSide
public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Energy engine: observed contributions

Contributions to the two objectives from each aspect of a plan.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Analysis.Langlands

open EN Lab _root_.MeasureTheory TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (E : Engine B) {A A' : Lab finiteKit}

/-- Relative readings for a script. -/
def Jrel (s : Script B.D A) (x : State E.X A) (z : TimeGroup G) : ℝ :=
  E.rel.J x (s.rel z) z

/-- Axis readings for a script. -/
def Jaxis (i : Bool) (s : Script B.D A) (x : State E.X A) (p) (z : Phase G p) : ℝ :=
  (E.axis i p).J x (s.axis i p z) z

/-- Contribution to one axis degree from a script.
The terms here are integrated readings. -/
def value (i : Bool) (s : Script B.D A) (x : State E.X A) : ℝ :=
  (∫ z, (if i then Age.u z else 1) * E.Jrel s x z ∂kappa G) +
    ∑ᶠ p, ∫ z, E.Jaxis i s x p z ∂phaseMeasure G p

/-- Ordinary contribution (thermal readings only) to a plan's degree. -/
def ordinary (P : Plan E.remote A) (i : Bool) (x : State E.X A) : ℝ :=
  E.value i P.rel x + (P.L i).avg fun k => E.value i (P.axis i k) x

/-- Total perturbation of an axis degree. -/
def extra (P : Plan E.remote A) (i : Bool) (x : State E.X A) : ℝ :=
  E.remote.value i P.rig x + E.ordinary P i x

/-- The objective pair of a plan. Use `m.plan` for a deterministic experiment. -/
def obj (P : Plan E.remote A) : DegreePair (State E.X A) where
  h := (E.free A).h.perturb (E.extra P false)
  v := (E.free A).v.perturb (E.extra P true)
  nonempty := (E.free A).nonempty

@[simp] theorem obj_dom (P : Plan E.remote A) :
    (E.obj P).dom = (E.free A).dom := rfl

@[simp] theorem obj_h_dom (P : Plan E.remote A) :
    (E.obj P).h.dom = (E.free A).h.dom := rfl

@[simp] theorem obj_v_dom (P : Plan E.remote A) :
    (E.obj P).v.dom = (E.free A).v.dom := rfl

end OAI.NumberTheory.Langlands.BlochKato.Engine

/-!
# Site laws

Hypotheses realizing ordinary thermal readings as admissible tests for
grade augmentations and replication.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A A' : Lab finiteKit}

/-- Disjoint slot family. -/
structure Surface.Slots (B : Surface G) {ι : Type} (d : ι → B.D) : Prop where
  slot (a) : B.Slot (d a)
  sep : Pairwise fun a b => d a ⊓ d b = 0

variable {ι : Type}

theorem Script.Good.slots {d : ι → B.D} {t : ι → Tone A} (h : Script.Good d t) :
    B.Slots d := ⟨h.slot, h.sep⟩

namespace Engine

open TimeGroup

variable (E : Engine B)

/-- Ordinary sites for the slots of a chart, with axis weights. -/
@[instance_reducible]
def test [Fintype ι] (i : Bool) (d : ι → B.D) : Test E.X where
  ι := ι
  H a := E.H i (d a)
  J a := E.J i (d a)
  w a := B.D.deg (d a) i

/-- Installing thermal references. -/
def refs [Fintype ι] (i : Bool) (d : ι → B.D) (t : ι → Tone A) :
    (E.test i d).Refs A :=
  fun a => (t a).state (E.H i (d a))

/-- Basic engine laws alongside energy hypotheses. -/
structure CoreLaw : Prop where
  cone : IsCone E.X
  free : E.free.Law
  zero (A : Lab finiteKit) : E.pay (0 : Act E.remote A) = 0
  remote (i p) : (E.remote.J i p).Law
  site (i) {d} : B.Slot d → (E.J i d).Law
  admits (i) {ι : Type} [Fintype ι] {d : ι → B.D} (h : B.Slots d) :
    (E.free.side i).Admits ((E.remote.test i).append (E.test i d))
  rel : E.rel.Basic (kappa G)
  axis (i p) : (E.axis i p).Basic (phaseMeasure G p)
  ray {p} (hp : p ∈ B.good) {r} (hr : 0 < r) : (E.ray p r).Basic (legMeasure G p)
  single (i) {d} (hd : B.Slot d) {A} {t : Tone A} (ht : t.Good) (x) :
    E.value i (Script.single d t) x = B.D.deg d i * E.J i d x (t.state _)

/-- Strengthened laws for optimization. -/
structure Works : Prop extends E.CoreLaw where
  works (i) {ι : Type} [Fintype ι] {d : ι → B.D} (h : B.Slots d) :
    (E.free.side i).Works ((E.remote.test i).append (E.test i d))

variable {E}

theorem CoreLaw.test [Fintype ι] (h : E.CoreLaw)
    (i) {d : ι → B.D} (hd : B.Slots d) : (E.test i d).Law :=
  ⟨fun a => h.site i (hd.slot a), fun a => B.D.deg_nonneg (hd.slot a).nonneg i⟩

theorem CoreLaw.remote_test (h : E.CoreLaw) (i) : (E.remote.test i).Law :=
  ⟨h.remote i, fun _ => (logPrime_pos _).le⟩

end Engine
end OAI.NumberTheory.Langlands.BlochKato
