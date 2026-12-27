module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.KitSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Horizon

/-!
# Scalar transport operator on seam slots

Specification (`WalkOffice`), backed by the profile-ring actions
and the disk comparison theorems; the implementation is provided
through `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Walk`. See that file for a description.

Here `x y : I` are the axis names with x paying. `E` a nonnegative
compact seam, x first. A `Job` specifies local representation, direction,
cutoffs. In addition to its validity, we need a payment covering
physical width as in `Walkable`.

On any scalar quotient window enforcing E and live for both variables,
we obtain a matrix `walk` for the job, at given fee. This is an
ordinary collection of shifts with that cost, not requiring the slot
itself to satisfy regularity or any other flatness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4
open P3 P2 Surf Disk SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable {x y : I} {E E' : Cut Seam}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ps qs : List (Cut (SBase p I))} {j : Job p ι} {P P' : Cut (SBase p I)}

namespace Surf

/-- Parameters for scalar transport. -/
structure Walkable (x y : I) (E : Cut Seam) (j : Job p ι) (P : Cut (SBase p I)) : Prop where
  ne : x ≠ y
  compact : E.val.Compact
  valid : j.Valid E
  budget : ∃ b : NNReal, j.Paid E b ∧ physPin p x b ≤ P

lemma Walkable.restrict (h : Walkable x y E j P) (le : E' ≤ E) :
    Walkable x y E' j P :=
  let ⟨b,u,v⟩ := h.budget
  let ⟨k,d⟩ := h.compact
  have pos z (hz : E'.val z ≠ 0) : 0 < E.val z :=
    (lt_of_le_of_ne (E'.2 z) hz.symm).trans_le (le z)
  ⟨h.ne,⟨k,fun z hz => d z (pos z hz).ne'⟩, h.valid.restrict le,
    b, u.restrict le,v⟩

lemma Walkable.raise (h : Walkable x y E j P) (le : P ≤ P') :
    Walkable x y E j P' :=
  let ⟨b,u,v⟩ := h.budget
  ⟨h.ne,h.compact,h.valid,b,u,v.trans le⟩

end Surf

namespace Sense

variable [Finite I] (S : Sense R p I)

/-- Bare scalar slot live at both endpoints and the seam. -/
structure Wade (x y : I) (E : Cut Seam) (ps : List (Cut (SBase p I))) : Prop where
  live : QSlot.Live S.mat [S.unet.c x, S.unet.c y] ps
  seam : QSlot.Killed (QSlot S.mat ps) (seamCut x y E)

/-- Transport operative on this bare scalar slot. -/
structure Walk (x y : I) (E : Cut Seam) (ps : List (Cut (SBase p I)))
    (j : Job p ι) (P : Cut (SBase p I)) : Prop
    extends Walkable x y E j P, S.Wade x y E ps

variable {S}

lemma Wade.res (w : S.Wade x y E ps) (r : QSlot.Restr S.mat ps qs) :
    S.Wade x y E qs :=
  ⟨w.live.res r,w.seam.res r⟩

lemma Wade.left (w : S.Wade x y E ps) : QSlot.Live S.mat [S.unet.c x] ps :=
  w.live.subset (by simp)

lemma Wade.right (w : S.Wade x y E ps) : QSlot.Live S.mat [S.unet.c y] ps :=
  w.live.subset (by simp)

lemma Walk.res (w : S.Walk x y E ps j P) (r : QSlot.Restr S.mat ps qs) :
    S.Walk x y E qs j P :=
  ⟨w.toWalkable,w.toWade.res r⟩

lemma Walk.raise (w : S.Walk x y E ps j P) (le : P ≤ P') :
    S.Walk x y E ps j P' :=
  ⟨w.toWalkable.raise le,w.toWade⟩

lemma Walk.restrict (w : S.Walk x y E ps j P) (le : E' ≤ E)
    (k : QSlot.Killed (QSlot S.mat ps) (seamCut x y E')) :
    S.Walk x y E' ps j P :=
  ⟨w.toWalkable.restrict le,w.live,k⟩

variable (S)

/-- Bare slot of the scalar. -/
abbrev pond (ps : List (Cut (SBase p I))) :=
  QSlot S.mat ps

variable [LinearOrder I]

/-- Unary scalar action. -/
abbrev pondAct (x : I) (h : QSlot.Live S.mat [S.unet.c x] ps) :
    Spume p S.n →+* End (S.pond ps) :=
  (TowerEnd.slot ps h).comp (S.scalar.op x)

/-- Pair event scalar action. -/
abbrev pondPair (ne : x ≠ y) (h : QSlot.Live S.mat [S.unet.c x, S.unet.c y] ps) :
    Events (PhasePair p) (End (S.pond ps)) :=
  (S.phaseActs.pair ne).map (TowerEnd.slot ps h)

variable {S}

/-- A signed transport column equation, postprojected to an event.
`ux` supplies phase functions acting at the x axis; similarly `uy`. -/
def Walk.Follows (w : S.Walk x y E ps j P) (s : Set (PhasePair p))
    (M : Matrix ι ι (Sat (S.pond ps) (S.pond ps) P.val))
    (ux uy : ι → Spume p S.n) : Prop :=
  ∀ i,
    (∑ k, (M i k).prepend
      (j.o.src (S.pondAct x w.left (ux k)) (S.pondAct y w.right (uy k)))).append
      (S.pondPair w.ne w.live s) =
    ((Sat.ofNat (j.o.dest (S.pondAct x w.left (ux i)) (S.pondAct y w.right (uy i)))).relax
      P.2).append (S.pondPair w.ne w.live s)

namespace Walk

structure Spec (w : S.Walk x y E ps j P)
    (M : Matrix ι ι (Sat (S.pond ps) (S.pond ps) P.val)) : Prop where
  x_comm (i k a) : (M i k).append (S.pondAct x w.left a) = (M i k).prepend (S.pondAct x w.left a)
  y_comm (i k a) : (M i k).append (S.pondAct y w.right a) = (M i k).prepend (S.pondAct y w.right a)
  proj_comm (i k s) : (M i k).append (S.pondPair w.ne w.live s) =
    (M i k).prepend (S.pondPair w.ne w.live s)
  glaze {s} : MeasurableSet s → ∀ {ux uy}, j.Glaze E s ux uy → w.Follows s M ux uy
  shines {D N} : QSlot.Killed (S.pond ps) (D • S.unet.c x) → E.val.Horizon p D N →
    ∀ {vx vy} {s}, MeasurableSet s → s ⊆ j.X.sync E vx vy →
      ∀ {a b}, j.X.Shines j.cx D vx a → j.X.Shines j.cy N vy b →
        w.Follows s M (Mist.red p S.n ∘ a) (Mist.red p S.n ∘ b)

end Walk

variable (S)

/-- Transport system as the admissible parameters vary. -/
structure WalkOffice (x y : I) (j : Job p ι) where
  op (E : Cut Seam) (ps : List (Cut (SBase p I))) (P : Cut (SBase p I)) :
    Matrix ι ι (Sat (S.pond ps) (S.pond ps) P.val)
  res {E : _} {ps : _} {P : _} {qs : _} (w : S.Walk x y E ps j P) (r : QSlot.Restr S.mat ps qs) (i k) :
    (op E ps P i k).append (QSlot.res _ _ _ r) =
      (op E qs P i k).prepend (QSlot.res _ _ _ r)
  raise {E : _} {ps : _} {P : _} {P' : _} (w : S.Walk x y E ps j P) (l : P ≤ P') (i k) :
    (op E ps P i k).relax (show P.val ≤ P'.val from l) = op E ps P' i k
  restrict {E : _} {ps : _} {P : _} {E' : _} (w : S.Walk x y E ps j P) (l : E' ≤ E)
      (k : QSlot.Killed (S.pond ps) (seamCut x y E')) :
    op E ps P = op E' ps P
  spec {E : _} {ps : _} {P : _} (w : S.Walk x y E ps j P) : w.Spec (op E ps P)

end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
