module

public import OAI.NumberTheory.BSD.C12.Recover.Primed
public import OAI.NumberTheory.BSD.C12.Recover.Aligned
public import OAI.NumberTheory.BSD.C12.Recover.Core
public import OAI.NumberTheory.BSD.C12.Action.XP

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C12.Recover
open C11 AG
open scoped Quaternion

namespace Core

variable {C : ShaFiniteness.Stage} [C.Full] [C.Tensor] {a : ℕ} (c : Core C a)

def snap : Label c.F.base.Cut (Snapshot a) :=
  c.Y.pair c.U

def snap₂ : Label c.H.base.Cut (Snapshot a × Snapshot a) :=
  c.xp.labelPair c.snap c.snap

structure Aligned : Prop where
  roster : c.snap.map Prod.fst = c.Y
  photo : c.snap₂.map Recover.photo = c.obs₂
  frame : FrameLaw c.snap.mass
  mass : c.snap₂.mass = c.snap.mass.prod c.snap.mass
  shared (U : c.S.Obj) (s) :
    ∃ j, (c.l.link U).cut j = (c.F.label c.snap U).ev s

def axis (i : Col a) : Line c.S.X :=
  (Curve.θ auxCurve).pull (c.marks i)

def axis₂ (i j : Col a) : Line c.T.X :=
  (Curve.θ auxCurve).pull ((c.marks i).comp c.p + (c.marks j).comp c.q)

end Core

variable {A : AC} [A.Tensor] {a : ℕ}

/-- Family of unary probes and pair realizations. -/
structure Series (c : Core A.G a) (P : Type*) where
  aligned : c.Aligned

  z : P → ℍ
  nz i : z i ≠ 0
  scale i (m : ℤ) : 0 < m → ∃ j, (m : ℝ) • z j = z i

  unary : P → BLex.Form A c.F
  binary : P → P → BLex.Form A c.H
  test i j : c.PairTest (z i) (z j) (unary i) (unary j) (binary i j)
  compare : ∃ i j, z i = 1 ∧ z j = 1 ∧ c.Compare (unary i) (unary j)

  primed i : (unary i).Primed c.snap
  primed₂ i j : (binary i j).Primed c.snap₂
  tensor i j (L M : Line c.S.X) {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Nonempty
      ((((primed₂ i j).act.event (s ×ˢ t)).sec (L.pull c.p + M.pull c.q)).bundle ≅ᵦ
       (((primed i).act.event s).sec L).bundle ⊗ᵦ (((primed j).act.event t).sec M).bundle)

namespace Series

variable {c : Core A.G a} {P : Type*} (u : Series c P)

/-- Specialization of a unary program. -/
abbrev event (i : P) (s : Set (Snapshot a)) :=
  (u.primed i).act.event s

/-- Specialization to a pair of events. -/
abbrev event₂ (i j : P) (s t : Set (Snapshot a)) :=
  (u.primed₂ i j).act.event (s ×ˢ t)

structure Precise (v : Roster a) (ε : ℝ) (s : Set (Snapshot a)) : Prop where
  measurable : MeasurableSet s
  pos : 0 < c.snap.mass.real s
  unary i ℓ (k : ℤ) :
    let b := ((u.event i s).sec (k • c.axis ℓ)).bundle
    b.SlopesLE (k * ‖v ℓ ⬝ᵣ u.z i‖^2 + ε * |(k : ℝ)| * ‖u.z i‖^2) ∧
    b.SlopesGE (k * ‖v ℓ ⬝ᵣ u.z i‖^2 - ε * |(k : ℝ)| * ‖u.z i‖^2)
  binary i j ℓ ℓ' :
    |((u.event₂ i j s s).sec (c.axis₂ ℓ ℓ')).mass / (c.snap.mass.real s * c.snap.mass.real s)
      - ‖v ℓ ⬝ᵣ u.z i + v ℓ' ⬝ᵣ u.z j‖^2| ≤ ε * (‖u.z i‖ + ‖u.z j‖)^2

end Series
end OAI.NumberTheory.BSD.C12.Recover
