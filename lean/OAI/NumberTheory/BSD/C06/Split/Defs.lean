module

public import OAI.NumberTheory.BSD.Prob.Label
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Stage action on labels and cocycle definitions

Core definitions file. Theorems are provided separately.

Convention: a cocycle is an edge label satisfying the triangle relation
for 12,23,13 on a triple tensor product, including commutation needed for
pairwise measurement. (The reverse-edge relation follows.) A coboundary
is in the orientation inverse-first: x₁⁻¹·x₂.

Transport actions here use `Label.push'`; as with `pair` and `map`, use
them with appropriate hypotheses. E.g. `F.label` is the intended action
for an exact scaling functor; the definition does not require scaling,
but then need not satisfy the pushforward spec. For tensor actions use
tensor-flatness and tensor-volume.

The `Label` definitions have no nonemptiness requirements, as zero objects
are preserved.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD OAI.NumberTheory.HeckeWeil.AR

variable {C D : Stage} [C.Full] [D.Full]
variable {α : Type*} [MeasurableSpace α] {X Y Z : C.Obj}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {F : AddFun C D} {x : D.Obj}

omit [D.Full] in
theorem Link.labelValuesNonempty (l : F.Link X x) (u : Label X.Cut α)
    (h : Nontrivial x.Cut) : Nonempty α := by
  rcases subsingleton_or_nontrivial X.Cut with _ | _
  · exfalso
    have hx : X.id = 0 := Obj.Hom.ext fun p => Obj.Cut.mem_bot.mp
      (show p ∈ (⊥ : X.Cut) from (Subsingleton.elim (⊤ : X.Cut) ⊥) ▸ Obj.Cut.mem_top)
    have hh : (F.obj X).id = 0 := by
      rw [← F.map_id, hx]
      have := (F.map_add (0 : X ⟶ₒ X) 0).symm
      rw [add_zero] at this
      exact add_left_cancel (this.trans (add_zero _).symm)
    have hz (q : x) : q = 0 := by
      obtain ⟨p,rfl⟩ := l.iso.bijective.surjective q
      have hp : p = 0 := DFunLike.congr_fun hh p
      rw [hp, map_zero]
    exact bot_ne_top (α := x.Cut) (le_antisymm bot_le (fun q _ => Obj.Cut.mem_bot.mpr (hz q)))
  · exact u.nonempty_value

/-- Transport through an additive functor link. -/
def Link.label (l : F.Link X x) (u : Label X.Cut α) : Label x.Cut α :=
  u.push' l.cut (l.labelValuesNonempty u)

/-- The corresponding label is the linked one. -/
def Link.relLabel (l : F.Link X x) (u : Label X.Cut α) (v : Label x.Cut α) : Prop :=
  l.label u = v

/-- Transport through an additive functor. -/
def label (F : AddFun C D) (u : Label X.Cut α) : Label (F.obj X).Cut α :=
  u.push' F.cut ((F.root X).labelValuesNonempty u)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.Label

/-- Transport through an isomorphism. -/
def iso (u : Label X.Cut α) (e : X ≅ₒ Y) : Label Y.Cut α :=
  u.push' e.hom.map ((show (AddFun.id C).Link X Y from ⟨e⟩).labelValuesNonempty u)

variable {G : Type*} [MeasurableSpace G] [Group G]

/-- Multiplication relation `xy = z` with simultaneous measurement.
Commutation with z follows from those fields in the cases of interest. -/
structure MulRel {L : Type*} [RankLat L] (x y z : Label L G) : Prop where
  comm : x.Comm y
  eq : z = (x.pair y).map (fun p => p.1 * p.2)

variable [C.Tensor]

/-- Cylinder on the left factor. -/
def left (u : Label X.Cut α) (Y : C.Obj) : Label (X ⊗ₒ Y).Cut α :=
  Y.tensRight.label u

/-- Cylinder on the right factor. -/
def right (u : Label Y.Cut α) (X : C.Obj) : Label (X ⊗ₒ Y).Cut α :=
  X.tensLeft.label u

/-- Cylinder on factors 1, 2 (`left`). -/
abbrev edge12 (u : Label (X ⊗ₒ Y).Cut α) (Z : C.Obj) :=
  u.left Z

/-- Cylinder on factors 2, 3. -/
def edge23 (u : Label (Y ⊗ₒ Z).Cut α) (X : C.Obj) :
    Label ((X ⊗ₒ Y) ⊗ₒ Z).Cut α :=
  (u.right X).iso (X.assoc Y Z).symm

/-- Cylinder on factors 1, 3. -/
def edge13 (u : Label (X ⊗ₒ Z).Cut α) (Y : C.Obj) :
    Label ((X ⊗ₒ Y) ⊗ₒ Z).Cut α :=
  (u.edge23 Y).iso ((Y.braid X).tens (.refl Z))

/-- Triangle relation with edge labels u, v, w on 12, 23, 13 respectively. -/
def Triangle (u : Label (X ⊗ₒ Y).Cut G) (v : Label (Y ⊗ₒ Z).Cut G)
    (w : Label (X ⊗ₒ Z).Cut G) : Prop :=
  MulRel (u.edge12 Z) (v.edge23 X) (w.edge13 Y)

/-- An edge-label cocycle for a single object. -/
def IsCocycle (u : Label (X ⊗ₒ X).Cut G) : Prop :=
  Triangle u u u

/-- Coboundary of a unary label, in inverse-first convention. -/
def coboundary (u : Label X.Cut G) : Label (X ⊗ₒ X).Cut G :=
  ((u.left X).pair (u.right X)).map (fun p => p.1⁻¹ * p.2)

end OAI.NumberTheory.BSD.Label

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {F : AddFun C D} {x : D.Obj}

def Link.cell (l : F.Link X x) (p : Cell X.Cut) : Cell x.Cut :=
  .split (l.cut p.yes) (l.cut p.no)

def Link.relCell (l : F.Link X x) (p : Cell X.Cut) (q : Cell x.Cut) : Prop :=
  l.cell p = q

def cell (F : AddFun C D) (p : Cell X.Cut) : Cell (F.obj X).Cut :=
  .split (F.cut p.yes) (F.cut p.no)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.Cell

def iso (p : Cell X.Cut) (e : X ≅ₒ Y) : Cell Y.Cut :=
  .split (e.hom.map p.yes) (e.hom.map p.no)

variable [C.Tensor]

def left (p : Cell X.Cut) (Y : C.Obj) : Cell (X ⊗ₒ Y).Cut :=
  Y.tensRight.cell p

def right (p : Cell Y.Cut) (X : C.Obj) : Cell (X ⊗ₒ Y).Cut :=
  X.tensLeft.cell p

end OAI.NumberTheory.BSD.Cell
