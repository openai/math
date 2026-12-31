module

public import OAI.NumberTheory.Langlands.BlochKato.Insertion
public import OAI.NumberTheory.Langlands.BlochKato.StageValueAPI
public import OAI.NumberTheory.Langlands.CellFrame.FramePoint

/-!
# Tandem insertion bound

A lower bound for insertion of a fresh masked catalyst on a common
relative tray. It has an upper-bound criterion `Ceiling`: the
application handles the upper bound for all trays by marker heat
erasure (this doesn't need the two-axis comparison). The lower
bound is from packet convolution/localization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
variable {A : Lab finiteKit}

namespace Kit

open Analysis.Langlands

open ArithmeticIntersections.Packet

variable (K : Kit F)
variable {Y : Lab finiteKit} {ι : Type}

structure Paved (p : Place A) (x : ι → Score2 K.Ext) : Prop where
  center (j) : (x j).mean = 0
  supp (j) : Supports p.wires (x j)
  frame (j) : ∃ (α : Type) (_ : Fintype α) (R : CellFrame K.Ext α),
    ∃ v, R.point v = x j

variable [Fintype B.Bad]

/-- External score price with remote states placed via the kit. -/
def reckoning [Fintype ι] (p : Place A) (f : ι → Age G)
    (x : ι → Score2 K.Ext) (z : K.remote.Refs A) :=
  K.price (fun j => B.rel (f j)) x (K.float p z)

/-- Generic upper bound for all trays, with weights. Right side `V`
is the squared norm of a template. All slots are relabelings
and positive rescales of the original inserted scores (or zero). -/
def Ceiling (p : Place A) (q : Place Y) (d : Disjoint p.wires q.wires)
    (y : ι → Score2 K.Ext) (c : ι → ℝ) (V : ℝ)
    (z : K.remote.Refs A) (w : K.remote.Refs Y) : Prop :=
  ∀ {κ : Type} [Fintype κ] {f : κ → Age G},
    Pitched B f → ∀ {x u : κ → Score2 K.Ext},
    K.Paved p x → ∀ {r : κ → ℝ},
    (∀ j, (u j = 0 ∧ r j = 0) ∨ ∃ i t, 0 ≤ t ∧ u j = (y i).scale t ∧ r j = t * c i) →
    K.reckoning (p.prod q d) f (x+u) (K.remote.tens z w) ≤
      K.reckoning p f x z + B.form (B.rel (∑ j, (r j) • f j)) * V

structure Tandem : Prop where
  passive {ι : Type} [Fintype ι] {A Y : Lab finiteKit}
    {p : Place A} (q : Place Y) (d : Disjoint p.wires q.wires)
    {f : ι → Age G} (hf : Pitched B f)
    {x} (hx : K.Paved p x)
    (z : K.remote.Refs A) {w i} (hw : K.remote.OneSide i w) :
    K.reckoning (p.prod q d) f x (K.remote.tens z w) =
      K.reckoning p f x z
  insert {ι : Type} [Fintype ι] {A Y : Lab finiteKit}
    {p : Place A} {q : Place Y} {d : Disjoint p.wires q.wires}
    {f : ι → Age G} (hf : Pitched B f)
    (stairs : ∀ j, (Set.range (f j).sig).Finite)
    {x y} (hx : K.Paved p x) (hy : K.Paved q y)
    {z : K.remote.Refs A} {w : K.remote.Refs Y}
    {i} (hw : K.remote.OneSide i w)
    {c : ι → ℝ} {V} (hc : ∀ j, 0 ≤ c j) (upper : K.Ceiling p q d y c V z w) :
    K.reckoning p f x z + K.reckoning q f y w ≤
      K.reckoning (p.prod q d) f (x+y) (K.remote.tens z w)

end Kit
end OAI.NumberTheory.Langlands.BlochKato
