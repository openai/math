module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Room in the expanding chamber

A localized test, complementary to the signal predicates of `World.Flash`.
Used to exclude traps, as follows. A narrow radial band of the chamber is
tested.

* Take a point `p` away from the outflow.
* We want there to be room to the chronological future of `p`, in the sense
  that the future survives (within the band) for long enough to see an
  expansion effect. Specifically on every ray through such a time interval,
  we can put a past cone whose screen area is strictly larger at one
  pre-vertex time than at some earlier one (`ConeRise`).
* In applications to an auxiliary future of a hypothetical trap, finding
  the expansion effect on a boundary generator leads to contradiction.

We ask for the expansion test on **two** successive intervals, and for
survival longer still; this facilitates working across a join of charts.
`g` here denotes normalized metric in chamber coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal

set_option autoImplicit false

open Set Bichar Geometry

abbrev narrow := shell 0.135 0.184

/-- Screen Gram determinant for two vertical variations at a cone vertex.
Uses physical scaling. -/
def coneDet (g : Met) (v : ℝ) (z : Phase) (w : Fin 2 → V 3) (u : ℝ) : ℝ :=
  let G := Real.exp (2*u) • g (tx u (ray g v z u).1)
  let J (i) := tx 0 (phaseD (ray g) v z u (0, w i)).1
  (Matrix.of fun i j => bil G (J i) (J j)).det

/-- Along this ray segment a cone area increases. -/
def ConeRise (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  ∃ u u' v w, s < u ∧ u < u' ∧ u' < v ∧ v < t ∧
    coneDet g v (ray g s e v) w u < coneDet g v (ray g s e v) w u'

def Spacious (g : Met) (s t : ℝ) : Prop :=
  ∀ e : Phase, Through g narrow s e t → ConeRise g s e t

/-- Local slow escape: through the rear band there are slow timelike directions.
With `b > 0` this gives room for paths to survive for duration `3*b`. -/
def SlowExit (g : Met) (s t b : ℝ) : Prop :=
  ∀ p ∈ tube 0.183 0.184 (Icc s t), ∃ v : V 3,
    (Cone.ofSlice (g p)).time (tx 1 v) ∧ rad v < 0.0002/b

structure RoomAt (g : Met) (t b : ℝ) : Prop where
  pos : 0 < b
  slow : SlowExit g t (t + 3*b) b
  first : Spacious g t (t + b)
  second : Spacious g (t + b) (t + 2*b)

def Room (g : Met) (D : ℝ) : Prop :=
  ∀ t, ∃ b ≤ D, RoomAt g t b

def HasRoom (g : Met) : Prop :=
  ∃ D > 0, Room g D

lemma Room.of_le {g : Met} {D D' : ℝ} (h : Room g D) (hd : D ≤ D') : Room g D' := by
  intro t
  obtain ⟨b, hb, h⟩ := h t
  exact ⟨b, hb.trans hd, h⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal
