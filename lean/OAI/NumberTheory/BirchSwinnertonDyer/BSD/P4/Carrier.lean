module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Resolutions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Segment

/-!
# Equipping families of interval stars with tree wires

A carrier supplies actual points (gauge choices) and splittings.
It is armed for a family of darts if it implements them validly,
has fine frame bounds, and if gauges are good in all posed windows
(light tests).

Canonical carriers on primal vertices. This file contains definitions
and elementary properties; see `Armed` for existence and theorems.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory BSD.Bound Log

namespace Ribbon.Forking

variable {X L R M : Ribbon} {i : ℝ}
variable (h : Forking X L R M i)
include h

theorem rel_dart : (segDart X R i).Rel (segDart L M i) := by
  refine ⟨h.xl.root,h.xl.coeff,h.xl.base,h.xl.subset,h.xl.spoke_le, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    rw [Dart.offset_mem _ (Set.mem_singleton i), Dart.offset_mem _ (Set.mem_singleton i)]
    exact h.rm.spoke_le i (h.xr.subset h.leaf)
  rw [Dart.offset_notMem _ hj,Dart.offset_notMem _ hj]


theorem leaves₁ : X.leaves = L.leaves :=
  Finset.Subset.antisymm h.xl.subset (h.xl.same_leaves h.leaf)

theorem leaves₂ : X.leaves = R.leaves := h.flip.leaves₁

theorem leaves₃ : X.leaves = M.leaves :=
  h.leaves₁.trans (Finset.Subset.antisymm h.lm.subset
    (h.lm.same_leaves (h.xl.subset h.leaf)))

end Ribbon.Forking


namespace Dart

variable {I J : Type} {C : Context}

/-- Tree wires realizing controlled dart geometry, with good gauges. -/
structure Tipped (u : I → ℝ) (s : I → Set ℝ) (D : I → Dart)
    (wire : I → TreeWire C) : Prop where
  ctrl : Ctrl C u D
  bounded : Ribbon.Basecamp s
  within (i) : (D i).Y.axes C ⊆ s i
  data (i) : (wire i).toTreeWireData = (D i).data C
  valid (i) : (wire i).Valid
  strict {W : WX C} [Nonempty W.α] {p q : W.Pose} (r : W.α → I)
    (light : W.b.Light) (lin : Lin W.b.u (u ∘ r))
    (h : W.Darts p q (D ∘ r))
    (e : h.wireBox.Records (wire ∘ r)) : e.Strict


variable {u : I → ℝ} {s : I → Set ℝ} {D E G : I → Dart}

namespace Tipped
variable {wire : I → TreeWire C} (h : Tipped u s D wire)
include h

theorem reindex (r : J → I) {u' : J → ℝ} (lin : Lin u' (u ∘ r)) :
    Tipped u' (s ∘ r) (D ∘ r) (wire ∘ r) where
  ctrl := h.ctrl.reindex r lin
  bounded := h.bounded.imp fun _ f j => f (r j)
  within _ := h.within _
  data _ := h.data _
  valid _ := h.valid _
  strict g l le t e := h.strict (r ∘ g) l (le.trans (lin.comp g)) t e


lemma ceil_eq (i) : (wire i).ceil = ((D i).data C).ceil := by
  rw [h.data]

lemma floor_eq (i) : (wire i).floor = ((D i).data C).floor := by
  rw [h.data]

lemma ceil_ctrl : ExpLin u (fun i => (wire i).ceil) :=
  h.ctrl.ceil.congr fun i => (h.ceil_eq i).symm

lemma floor_ctrl : ExpLin u (fun i => (wire i).floor) :=
  h.ctrl.floor.congr fun i => (h.floor_eq i).symm

lemma support (i) : (wire i).support ⊆ s i := by
  rw [h.data]
  exact h.within i

theorem refines {wire' : I → TreeWire C} (k : Tipped u s E wire')
    {i} (r : (D i).Rel (E i)) :
    (wire i).Refines (wire' i).toTreeWireData := by
  rw [h.data,k.data]
  exact r.refines (h.ctrl.valid i) (k.ctrl.valid i)

end Tipped


open Ribbon.Basecamp

/-- Family of framed tree wires. -/
structure Carrier (C : Context) (I : Type) where
  wire : I → TreeWire C
  frame (i : I) : (wire i).wide.Frame


namespace Carrier

variable (c d : Carrier C I)

/-- As caster. -/
@[instance_reducible]
def caster : Caster C I := ⟨fun i => (c.wire i).wide, c.frame⟩

/-- Wide system at i. -/
abbrev wide := c.caster.wide

/-- Restriction between carriers. -/
@[instance_reducible]
def arrow (i) : c.wide i ⟶ d.wide i :=
  (c.wire i).res (d.wire i)

/-- Reindex. -/
@[instance_reducible]
def reindex (r : J → I) : Carrier C J :=
  ⟨c.wire ∘ r,fun j => c.frame (r j)⟩

/-- Primal carrier. -/
@[instance_reducible]
def one (C : Context) (X : I → Ribbon) : Carrier C I :=
  ⟨fun i => (X i).wire C, fun i => (X i).frame C⟩

lemma caster_one (C : Context) (X : I → Ribbon) :
    (one C X).caster = Ribbon.Basecamp.caster C X := rfl

end Carrier


/-- Carrier implementing darts with good gauges and frames. -/
structure Armed (u : I → ℝ) (s : I → Set ℝ) (D : I → Dart)
    (c : Carrier C I) : Prop extends Tipped u s D c.wire where
  fine : Fine u s c.caster

namespace Armed
variable {c d k : Carrier C I}
variable (h : Armed u s D c) (h' : Armed u s E d) (h'' : Armed u s G k)
include h


lemma reindex (r : J → I) {u' : J → ℝ} (lin : Lin u' (u ∘ r)) :
    Armed u' (s ∘ r) (D ∘ r) (c.reindex r) :=
  ⟨h.toTipped.reindex r lin, (h.fine.tame.reindex r).mono lin.poly, fun j => h.fine.over (r j)⟩

lemma ceil (i) : (c.wide i).ceil = ((D i).data C).ceil := h.ceil_eq _

lemma floor (i) : (c.wide i).floor = ((D i).data C).floor := h.floor_eq _

lemma id (i) : c.arrow c i = 𝟙 _ := (h.valid i).res_id

include h'

lemma fits {i} (r : (D i).Rel (E i)) : (c.arrow d i).Fits 1 :=
  (h.valid i).res_fits (h'.valid i) (h.refines h'.toTipped r)

include h''

lemma comp {i} (r : (D i).Rel (E i)) (r' : (E i).Rel (G i)) :
    c.arrow d i ≫ d.arrow k i = c.arrow k i :=
  (h.valid i).res_comp (h'.valid i) (h.refines h'.toTipped r)
    (h''.valid i) (h'.refines h''.toTipped r')

end Armed
end Dart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
