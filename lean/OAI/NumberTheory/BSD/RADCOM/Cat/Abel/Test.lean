module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Class

/-!
# Tests

A test describes how to evaluate a morphism of D on a family
of inputs, in terms of C-data. We can compose, add, and precompose
tests. A covering test determines the morphism.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

/-- We test on inputs from another tile's numerator; its
denominator is ignored. -/
structure Test (A : Window j I) (B : Window j J) (f : D.Arr)
    (T : Tile C) (a b : C.Arr) : Prop where
  on : f :ₒ A.obj ⟶ B.obj
  dom : j.Dom T.X
  left : Leg T I a
  right : Leg T J b
  eval {x : D.El} : x ∈ j.cut T.hi →
    f (A.cls (j.arr a x)) = B.cls (j.arr b x)

omit [j.PP] in
lemma arr_comp_on {X Y Z} (ha : a :ₒ X ⟶ Y) (hb : b :ₒ Y ⟶ Z)
    (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    j.arr (b ⊚ a) = j.arr b ⊚ j.arr a :=
  j.arr_comp (ha.tgt.trans hb.src.symm) (ha.src ▸ dx) (ha.tgt ▸ dy) (hb.tgt ▸ dz)

lemma cut_map_on {X Y} {U : C.Cut} (ha : a :ₒ X ⟶ Y)
    (dx : j.Dom X) (dy : j.Dom Y) (hu : U ≤ X.full) :
    j.cut (a.map U) = (j.arr a).map (j.cut U) :=
  j.cut_map (ha.src ▸ dx) (ha.tgt ▸ dy) (ha.src ▸ hu)

lemma Leg.mem (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (hx : x ∈ j.cut T.hi) : j.arr a x ∈ j.cut I.hi :=
  j.cut_mono ha.hi (by
    rw [cut_map_on ha.on dt di T.bound]
    exact mem_map_of_mem _ hx)

lemma Leg.cover (ha : Leg T I a) (dt : j.Dom T.X) (di : j.Dom I.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ j.cut I.hi) :
    ∃ z ∈ j.cut T.hi, j.arr a z = x := by
  rw [← cov, cut_map_on ha.on dt di T.bound] at hx
  exact mem_map.mp hx

lemma Window.cover (A : Window j I) (ha : Leg T I a) (dt : j.Dom T.X)
    (cov : a.map T.hi = I.hi) (hx : x ∈ A.obj.full) :
    ∃ z ∈ j.cut T.hi, A.cls (j.arr a z) = x := by
  obtain ⟨y, hy, rfl⟩ := A.surj hx
  obtain ⟨z, hz, rfl⟩ := ha.cover dt A.dom cov hy
  exact ⟨z, hz, rfl⟩

lemma Tile.cover_id (I : Tile C) : I.X.id.map I.hi = I.hi :=
  (map_id _ _).trans (inf_eq_left.mpr I.bound)

namespace Test

lemma in_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr a z ∈ j.cut I.hi :=
  h.left.mem h.dom A.dom hz

lemma out_mem (h : Test A B f T a b) (hz : z ∈ j.cut T.hi) :
    j.arr b z ∈ j.cut J.hi :=
  h.right.mem h.dom B.dom hz

lemma unique (h : Test A B f T a b) (k : Test A B g T a b)
    (cov : a.map T.hi = I.hi) : f = g := by
  apply h.on.ext k.on
  intro x hx
  obtain ⟨z, hz, rfl⟩ := A.cover h.left h.dom cov hx
  rw [h.eval hz, k.eval hz]

lemma pre (h : Test A B f T a b) (ds : j.Dom S.X) (hs : Leg S T s) :
    Test A B f S (a ⊚ s) (b ⊚ s) where
  on := h.on
  dom := ds
  left := h.left.comp hs
  right := h.right.comp hs
  eval hz := by
    rw [arr_comp_on hs.on h.left.on ds h.dom A.dom,
        arr_comp_on hs.on h.right.on ds h.dom B.dom]
    exact h.eval (hs.mem ds h.dom hz)

lemma identity (A : Window j I) (dt : j.Dom T.X) (ha : Leg T I a) :
    Test A A A.obj.id T a a :=
  ⟨on_self _, dt, ha, ha, fun hz => id_apply (A.mem (ha.mem dt A.dom hz))⟩

lemma id (A : Window j I) : Test A A A.obj.id I I.X.id I.X.id :=
  identity A A.dom (.id _)

lemma comp (k : Test B L g T b c) (h : Test A B f T a b) :
    Test A L (g ⊚ f) T a c :=
  ⟨k.on.comp h.on, h.dom, h.left, k.right, fun hz => by
    rw [comp_apply, h.eval hz, k.eval hz]⟩

lemma add (h : Test A B f T a b) (k : Test A B g T a c) :
    Test A B (f + g) T a (b + c) :=
  ⟨⟨h.on.src, h.on.tgt⟩, h.dom, h.left, h.right.add k.right, fun hz => by
    have hb := h.right.on
    have par := hb.par k.right.on
    rw [add_apply (h.on.par k.on), h.eval hz, k.eval hz,
      j.arr_add par (hb.src ▸ h.dom) (hb.tgt ▸ B.dom),
      add_apply (j.arr_par par), B.add (h.out_mem hz) (k.out_mem hz)]⟩

lemma full {X Y} (dx : j.Dom X) (dy : j.Dom Y) (ha : a :ₒ X ⟶ Y) :
    Test (.full j X dx) (.full j Y dy) (j.arr a) (.all X) X.id a :=
  ⟨j.arr_on ha, dx, Leg.id _, (Carries.all ha).toLeg, fun {z} hz => by
    rw [Tile.all_hi, j.cut_full dx] at hz
    rw [j.arr_id dx, id_apply hz, Window.full_cls dx hz,
      Window.full_cls dy ((j.arr_on ha).apply_mem z)]⟩

end Test

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
