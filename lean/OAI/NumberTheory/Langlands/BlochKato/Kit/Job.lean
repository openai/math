module

public import OAI.NumberTheory.Langlands.BlochKato.Site
public import OAI.NumberTheory.Langlands.BlochKato.Script.Chart
public import OAI.NumberTheory.Langlands.BlochKato.Section.Paste
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Paint
public import OAI.NumberTheory.Langlands.BlochKato.Trim
public import OAI.NumberTheory.Langlands.CellFrame.FramePoint

/-!
# Clipping jobs

A `Snap` prescribes a sharp score at each ordinary slot and a far
pole model for each remote reference. Along a job these approximate
the thermal inputs and rig references. They are localized and
independent by slot so one can compare edits of any part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Section Mark Lab EN _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

/-- Slot by slot prescription (one snapshot). -/
structure Snap (K : Kit F) (A : Lab finiteKit) where
  clip : B.D → Tone A → Score2 K.Ext
  out : ∀ i p, State (K.remote.H i p) A → F.Model

variable {K : Kit F} {A : Lab finiteKit}

namespace Snap

variable (S : K.Snap A)

structure Valid : Prop where
  frame {d} (hd : B.Slot d) {t : Tone A} (ht : t.Good) :
    ∃ (ι : Type) (_ : Fintype ι) (R : CellFrame K.Ext ι), ∃ g, R.point g = S.clip d t
  out (i p x) : (S.out i p x).Far i p

def Exact (w : Place A) : Prop :=
  ∀ ⦃d⦄ (_ : B.Slot d) ⦃t : Tone A⦄, t.Good → Trim (K.temp w t) (S.clip d t)

def fuel (d t) := K.hom.mapScore2 (S.clip d t)

def coat (d t) := F.free.paint d (S.fuel d t)

def close (C : Script.Chart B A) : F.Model :=
  paste F.free Finset.univ C.d fun j => S.coat (C.d j) (C.t j)

def deep (z : K.remote.Refs A) : F.Model :=
  paste F.free K.farSet (Function.uncurry B.far) fun ⟨i,p⟩ => S.out i p (z i p)

def cast (C : Script.Chart B A) (z : K.remote.Refs A) : F.Model :=
  glue C.total K.deepSlot (S.close C) (S.deep z)

end Snap

/-- Infinite job in a workshop on a fixed register. -/
abbrev Job (K : Kit F) (A : Lab finiteKit) := ℕ → K.Snap A

namespace Job

variable (J : K.Job A)

structure Valid (w : Place A) : Prop where
  valid (n) : (J n).Valid
  clip {d} (hd : B.Slot d) {t : Tone A} (ht : t.Good) :
    Tendsto (fun n => (J n).clip d t) atTop (𝓝 (K.temp w t))
  out (i p x) :
    Tendsto (fun n => (F.farScope i p).pt ((J n).out i p x)) atTop (𝓝 (K.far i p w x))

def Exact (w : Place A) : Prop := ∀ n, (J n).Exact w

end Job
end OAI.NumberTheory.Langlands.BlochKato.Kit

