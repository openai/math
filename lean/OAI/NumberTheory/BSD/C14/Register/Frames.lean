module

public import OAI.NumberTheory.BSD.C14.Register.Word
public import OAI.NumberTheory.BSD.C14.Register.Bank
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.C14.Dual.Basic

/-!
# Frames

Interface between a register bank and finite arithmetic realizations.
Points are dual cuts; the lattice is normalized to length one. A frame is
an identification, *by bundle isomorphism*, of a finite register with the
tensor of cells at some addresses. It sends the register's cuts to the bank,
onto the elements supported on that finite set of addresses. This identifies
neutral elements there with zero-cost cuts.

The family of frames is important here, rather than just the existence of
some realization. Frames tensor; their map into the bank sends tensor
rectangles to intersections; the bank's actions have integral lifts,
including compatibility on mixed (not necessarily rectangular) cuts with
identity on spectators. Structural isomorphisms are pinned, so one can
compare composite frames via ordinary tensor coherence.

We also give a generic version (without integrality), sometimes useful to
carry flags on generic fibers through the same action.

The structure `Frames` is the spec; existence (in an ambient category) to be
proved separately.

Notation, for `F : Frames w`:
* `F.B` : the bank
* `f : F.Frame X S` : frame on bundle X at support S
* `f : F.Generic X S` : generic frame (`X : A.G.Obj`)
* `f.send` on dual cuts, `f.lift` on flags
* `f.tens g d`, `f.rename r`, `f.pre e`, `f.cast h` on both types
* `f.iso g` (same support) : isomorphism f-domain to g-domain
* `f.coord` : generic coordinate isomorphism (to the canonical tensor)
* `F.slot R n`, `F.page s`, `F.frame S` : distinguished frames
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

/-! To keep imports small independent of later bundle tensor coherence/API,
we include explicitly in the spec that the structural isomorphisms lift.
Some compatibility is recorded redundantly for convenient formulation.
-/

variable {A : AC}

/-- Lifts to a bundle isomorphism. -/
def Realized (X Y : A.Bundle) (e : X.fiber ≅ₒ Y.fiber) : Prop :=
  ∃ i : X ≅ᵦ Y, i.fiber = e

namespace Realized
variable {X Y Z : A.Bundle} {e : X.fiber ≅ₒ Y.fiber} {f : Y.fiber ≅ₒ Z.fiber}

def iso (h : Realized X Y e) : X ≅ᵦ Y where
  fiber := e
  obj := h.choose.obj
  comm := by
    have p := h.choose.comm
    rw [h.choose_spec] at p; exact p

@[simp] theorem iso_fiber (h : Realized X Y e) : h.iso.fiber = e := rfl

theorem of_iso (i : X ≅ᵦ Y) : Realized X Y i.fiber := ⟨i, rfl⟩

theorem refl (X : A.Bundle) : Realized X X (.refl _) := ⟨.refl _, rfl⟩

theorem symm (h : Realized X Y e) : Realized Y X e.symm := ⟨h.iso.symm, rfl⟩

theorem trans (h : Realized X Y e) (k : Realized Y Z f) :
    Realized X Z (e.trans f) := ⟨h.iso.trans k.iso, rfl⟩

end Realized

variable [A.Tensor]

namespace Word
variable (w : Word A)

/-- Assemble a frame coordinate at a union. -/
def pair {S T : Sites A} {X Y : A.G.Obj}
    (e : X ≅ₒ (w.base S).fiber) (f : Y ≅ₒ (w.base T).fiber)
    (d : Disjoint S T) :
    X ⊗ₒ Y ≅ₒ (w.base (S ∪ T)).fiber :=
  (e.tens f).trans (w.merge d rfl)

/-- Cast support. -/
def castIso {S T : Sites A} (h : S = T) : w.base S ≅ᵦ w.base T :=
  by cases h; exact .refl _

end Word

/-- Register realization of finite parts of the bank. -/
structure Frames (w : Word A) where
  B : Bank (Register A)
  dense_fin : Dense {U : B.L | ∃ S, B.Here S U}
  neutral_dense : (B.neutral : Set B.L) ⊆
    closure {U : B.L | U ∈ B.neutral ∧ ∃ S, B.Here S U}
  real_tensor {X Y X' Y' : A.Bundle}
      {e : X.fiber ≅ₒ X'.fiber} {f : Y.fiber ≅ₒ Y'.fiber} :
    Realized X X' e → Realized Y Y' f →
      Realized (X ⊗ᵦ Y) (X' ⊗ᵦ Y') (e.tens f)
  real_merge {S T : Sites A} (d : Disjoint S T) :
    Realized (w.base S ⊗ᵦ w.base T) (w.base (S ∪ T)) (w.merge d rfl)
  real_one (a) : Realized (w.cell a) (w.base {a}) (w.one a)
  real_empty : Realized A.unit (w.base ∅) w.empty
  real_reindex (S) (r : Rename (Register A)) :
    Realized (w.base S) (w.base (r.map S)) (w.reindex r rfl)
  real_page (s) : Realized (w.page s) (w.base (bits s)) (w.pageIso s)

  pos_base (S) : 0 < (w.base S).rank
  neutral_iso {X S} (e : X ≅ᵦ w.base S) : X.Neutral
  put (S : Sites A) : (w.base S).DCut → B.L
  put_embed (S) : Embed (w.base S).rank⁻¹ (put S)
  put_here (S) (U) : B.Here S (put S U)
  put_onto {S z} : B.Here S z → ∃ U, put S U = z
  put_neutral {X S} (e : X ≅ᵦ w.base S) (U) :
    put S (e.fiber.hom.dcomap U) ∈ B.neutral ↔ X.DClear U

  put_pair {X Y : A.G.Obj} {S T}
      (e : X ≅ₒ (w.base S).fiber) (f : Y ≅ₒ (w.base T).fiber)
      (d : Disjoint S T) (U V) :
    put (S ∪ T) ((w.pair e f d).hom.dcomap (U ⊗ᵈ V)) =
      put S (e.hom.dcomap U) ⊓ put T (f.hom.dcomap V)
  put_reindex (S) (r : Rename (Register A)) (U) :
    put (r.map S) ((w.reindex (S := S) r rfl).hom.dcomap U) =
      B.rename r (put S U)
  gate_page (s : Finset ℕ) {g : Gate} (hg : g.On s) (U) :
    put (bits s) ((w.pageIso s).hom.dcomap ((w.act s g hg).fiber.hom.dcomap U)) =
      B.gate g (put (bits s) ((w.pageIso s).hom.dcomap U))
  gate_left (s : Finset ℕ) {g : Gate} (hg : g.On s)
      {X S} (e : X ≅ₒ (w.base S).fiber) (d : Disjoint (bits s) S) (U) :
    put (bits s ∪ S) ((w.pair (w.pageIso s) e d).hom.dcomap
      (((w.act s g hg).fiber.tens (.refl X)).hom.dcomap U)) =
      B.gate g (put (bits s ∪ S) ((w.pair (w.pageIso s) e d).hom.dcomap U))
  gate_right (s : Finset ℕ) {g : Gate} (hg : g.On s)
      {X S} (e : X ≅ₒ (w.base S).fiber) (d : Disjoint S (bits s)) (U) :
    put (S ∪ bits s) ((w.pair e (w.pageIso s) d).hom.dcomap
      (((Iso.refl X).tens (w.act s g hg).fiber).hom.dcomap U)) =
      B.gate g (put (S ∪ bits s) ((w.pair e (w.pageIso s) d).hom.dcomap U))

namespace Frames

variable {w : Word A}

/-- Generic (non-integral) frame. -/
@[ext]
structure Generic (F : Frames w) (X : A.G.Obj) (S : Sites A) where
  coord : X ≅ₒ (w.base S).fiber

/-- Frame with integral bundle coordinates. -/
@[ext]
structure Frame (F : Frames w) (X : A.Bundle) (S : Sites A)
    extends Generic F X.fiber S where
  real : Realized X (w.base S) coord

variable {F : Frames w} {S T : Sites A}

namespace Generic
variable {X Y : A.G.Obj}

/-- Send a cut to the bank. -/
def send (f : F.Generic X S) (U : X.DCut) : F.B.L :=
  F.put S (f.coord.hom.dcomap U)

/-- Send a flag to the bank. -/
def lift (f : F.Generic X S) : ShaFiniteness.F X.DCut → F.B.X :=
  pushF f.send

/-- Inverse on cuts supported in `S`. -/
def back (f : F.Generic X S) : F.B.L → X.DCut :=
  Function.invFun f.send

/-- Inverse on flags supported in `S`. -/
def unlift (f : F.Generic X S) : F.B.X → ShaFiniteness.F X.DCut :=
  Function.invFun f.lift

def pre (f : F.Generic X S) (e : Y ≅ₒ X) : F.Generic Y S :=
  ⟨e.trans f.coord⟩

def cast (f : F.Generic X S) (h : S = T) : F.Generic X T :=
  ⟨f.coord.trans (w.castIso h).fiber⟩

def tens (f : F.Generic X S) (g : F.Generic Y T) (d : Disjoint S T) :
    F.Generic (X ⊗ₒ Y) (S ∪ T) :=
  ⟨w.pair f.coord g.coord d⟩

def rename (f : F.Generic X S) (r : Rename (Register A)) :
    F.Generic X (r.map S) :=
  ⟨f.coord.trans (w.reindex r rfl)⟩

/-- Coordinate change. -/
def iso (f : F.Generic X S) (g : F.Generic Y S) : X ≅ₒ Y :=
  f.coord.trans g.coord.symm

@[simp] theorem coord_pre (f : F.Generic X S) (e : Y ≅ₒ X) :
    (f.pre e).coord = e.trans f.coord := rfl
@[simp] theorem coord_cast (f : F.Generic X S) (h : S = T) :
    (f.cast h).coord = f.coord.trans (w.castIso h).fiber := rfl
@[simp] theorem coord_tens (f : F.Generic X S) (g : F.Generic Y T) (d) :
    (f.tens g d).coord = w.pair f.coord g.coord d := rfl
@[simp] theorem coord_rename (f : F.Generic X S) (r) :
    (f.rename r).coord = f.coord.trans (w.reindex r rfl) := rfl

theorem pos (f : F.Generic X S) : 0 < X.vol :=
  by rw [f.coord.vol_eq]; exact F.pos_base S

/-- `e` implements an action on this frame (on cuts of this register;
no assertion about tensor extensions). -/
def Handles (f : F.Generic X S) (g : Gate) (e : X ≅ₒ X) : Prop :=
  ∀ U, f.send (e.hom.dcomap U) = F.B.gate g (f.send U)

end Generic

namespace Frame
variable {X Y : A.Bundle}

/-- Identify with the canonical tensor integrally. -/
def coordIso (f : F.Frame X S) : X ≅ᵦ (w.base S) :=
  f.real.iso

@[simp] theorem coordIso_fiber (f : F.Frame X S) : f.coordIso.fiber = f.coord := rfl

@[implicit_reducible]
def pre (f : F.Frame X S) (e : Y ≅ᵦ X) : F.Frame Y S where
  toGeneric := f.toGeneric.pre e.fiber
  real := (Realized.of_iso e).trans f.real

@[implicit_reducible]
def cast (f : F.Frame X S) (h : S = T) : F.Frame X T where
  toGeneric := f.toGeneric.cast h
  real := f.real.trans (Realized.of_iso (w.castIso h))

@[implicit_reducible]
def tens (f : F.Frame X S) (g : F.Frame Y T) (d : Disjoint S T) :
    F.Frame (X ⊗ᵦ Y) (S ∪ T) where
  toGeneric := f.toGeneric.tens g.toGeneric d
  real := (F.real_tensor f.real g.real).trans (F.real_merge d)

@[implicit_reducible]
def rename (f : F.Frame X S) (r : Rename (Register A)) :
    F.Frame X (r.map S) where
  toGeneric := f.toGeneric.rename r
  real := f.real.trans (F.real_reindex S r)

/-- Integral coordinate change. -/
def iso (f : F.Frame X S) (g : F.Frame Y S) : X ≅ᵦ Y :=
  f.coordIso.trans g.coordIso.symm

@[simp] theorem toGeneric_pre (f : F.Frame X S) (e : Y ≅ᵦ X) :
    (f.pre e).toGeneric = f.toGeneric.pre e.fiber := rfl
@[simp] theorem toGeneric_cast (f : F.Frame X S) (h : S = T) :
    (f.cast h).toGeneric = f.toGeneric.cast h := rfl
@[simp] theorem toGeneric_tens (f : F.Frame X S) (g : F.Frame Y T) (d) :
    (f.tens g d).toGeneric = f.toGeneric.tens g.toGeneric d := rfl
@[simp] theorem toGeneric_rename (f : F.Frame X S) (r) :
    (f.rename r).toGeneric = f.toGeneric.rename r := rfl
@[simp] theorem iso_fiber (f : F.Frame X S) (g : F.Frame Y S) :
    (f.iso g).fiber = f.toGeneric.iso g.toGeneric := rfl

theorem pos (f : F.Frame X S) : 0 < X.rank := f.toGeneric.pos

theorem neutral (f : F.Frame X S) : X.Neutral := F.neutral_iso f.coordIso

theorem send_neutral (f : F.Frame X S) (U : X.DCut) :
    f.send U ∈ F.B.neutral ↔ X.DClear U :=
  F.put_neutral f.coordIso U

end Frame

variable (F)

/-- Canonical frame for a support. -/
def frame (S : Sites A) : F.Frame (w.base S) S :=
  ⟨⟨.refl _⟩, .refl _⟩

/-- Addressed register. -/
def cell (a : Addr (Register A)) : F.Frame (w.cell a) {a} :=
  ⟨⟨w.one a⟩, F.real_one a⟩

def empty : F.Frame A.unit ∅ :=
  ⟨⟨w.empty⟩, F.real_empty⟩

def bit (i : ℕ) : F.Frame w.bit {.bit i} :=
  F.cell (.bit i)

/-- Copy of any register. -/
def slot (R : Register A) (i : ℕ) : F.Frame R.b {.slot R i} :=
  F.cell (.slot R i)

/-- Bit-page frame. -/
def page (s : Finset ℕ) : F.Frame (w.page s) (bits s) :=
  ⟨⟨w.pageIso s⟩, F.real_page s⟩

@[simp] theorem coord_frame (S : Sites A) : (F.frame S).coord = .refl _ := rfl
@[simp] theorem coord_cell (a) : (F.cell a).coord = w.one a := rfl
@[simp] theorem coord_empty : F.empty.coord = w.empty := rfl
@[simp] theorem coord_bit (i) : (F.bit i).coord = w.one (.bit i) := rfl
@[simp] theorem coord_slot (R) (i) : (F.slot R i).coord = w.one (.slot R i) := rfl
@[simp] theorem coord_page (s) : (F.page s).coord = w.pageIso s := rfl

end Frames

end OAI.NumberTheory.BSD.C14
