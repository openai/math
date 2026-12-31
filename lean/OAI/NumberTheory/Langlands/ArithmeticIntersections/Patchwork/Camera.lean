module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film.Shine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye.Flash
public import OAI.NumberTheory.Langlands.Jensen.Curve

/-! # Atoms for the raw Jensen argument

Generators criterion in the unre-based raw price model:
* locally, there must be a shining kit family representing the motion.
  This involves every sequence through allowed lower apron choices but
  doesn't ask for any explicit formula for prices.
* No compact-domain bounds beyond those in lightness. Even classical
  continuity and tameness will follow from this criterion.

Our target here, `AtomAPI`: all the atoms jointly satisfy the Jensen
criterion. Use `Camera.IsAtom` (global condition, sufficient) or
`Camera.atoms` (the local condition) to use this result. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac
open Measurements CameraEye Reel BLine Charts.Price Filter Set

variable {p : ℕ} [Fact p.Prime]
variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
variable {L : LabelCat C S.sensors} [L.Law]

/-- Data for the raw model over prime `p`. -/
structure Camera (p : ℕ) [Fact p.Prime] (L : LabelCat C S.sensors) where
  s : I → ℝ
  proj : (i : I) → Projection L i
  eye : (i : I) → CameraEye p (proj i).D

namespace Camera

variable (c : Camera p L) {A : Row L.cat}

abbrev U (_c : Camera p L) := S.fog

@[instance_reducible] def film :=
  Film.ofScene c.s c.proj (fun i => (c.eye i).q) (fun i => (c.eye i).w)

structure Good : Prop where
  lawful : c.film.Lawful
  results : c.film.Results
  scale : Tendsto c.s c.U.f atTop
  eyes : ∀ᶠ i in c.U.f, (c.eye i).Good

/-- Families of finite-stage data. -/
abbrev Flashes := ∀ i, (c.eye i).Flash

abbrev Kits (g : c.Flashes) (A : Row L.cat) := ∀ i, Kit (g i) ((c.proj i).space A)

abbrev Marks (A : Row L.cat) := Fleck I (Ground p) c.film.charts A

def ink {g : c.Flashes} (k : c.Kits g A) : c.film.Ink (Ground p) A :=
  fun i => (k i).ink

variable (R : c.film.price.Recovery) (T : StudyOf p) (V : Region p)

/-- A shining kit. -/
structure Bright {g : c.Flashes} (k : c.Kits g A) (l : c.Marks A) : Prop where
  valid : ∀ᶠ i in c.U.f, (k i).Valid T V
  shines : Film.Shines R V (c.ink k) l

/-- Global criterion for a generator over the Study. -/
def IsAtom (u : Ground p → R.S A) : Prop :=
  ∃ (g : c.Flashes) (k : c.Kits g A) (l : c.Marks A),
    c.Bright R T V k l ∧
    (∀ᶠ i in c.U.f, (k i).Active) ∧
    ∀ z, pt z ∈ V → R.map (l.x z) = u z

/-- Local criterion. -/
def atoms : Rack.Gens R.S (Ground p) :=
  fun _ => {u | ∀ x ∈ V, ∃ W : Region p, IsOpen W ∧ x ∈ W ∧ c.IsAtom R T W u}

variable {c R T V}

lemma IsAtom.mem {u : Ground p → R.S A} (h : c.IsAtom R T V u)
    (hv : IsOpen V) : u ∈ c.atoms R T V A :=
  fun _ hx => ⟨V, hv, hx, h⟩

end Camera

/-- Joint Jensen theorem for camera atoms. -/
class AtomAPI : Prop where
  joint {p : ℕ} [Fact p.Prime]
    {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
    {L : LabelCat C S.sensors} [L.Law]
    {c : Camera p L} (hc : c.Good) (R : c.film.price.Recovery)
    {T : StudyOf p} (ht : T.Admissible) {V : Region p} (hv : IsOpen V) (hs : V ⊆ T.region) :
    Jensen.On R.S V (c.atoms R T V)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
