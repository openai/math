module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Same
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Input

/-!
# Restricting the incarnation to a full subcategory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open OC Literal

variable {C : Ac.{0}} [Tensor C] (P : FullSub C) [P.MulClosed] [P.UnitClosed]
variable {s : Scale} {F : Type} (I : Incarnation s C F)
  (h : ∀ X, P.mem (I.atom X))

abbrev atom (X : Space s) : P.cat := ⟨_, h X⟩

theorem project_slots (A : Slots s) (c) :
    project P (A.ports (atom P I h) c) = A.ports I.atom c := by
  simp only [project, Slots.ports, Wire.objects, Ports.send, Ports.vectors_eq, one_mul]
  rfl

theorem slot_obj (A : Wire s) :
    (A.obj (atom P I h)).val = A.obj I.atom :=
  obj_eq P (project_slots P I h ⟨A, fun _ => 0⟩ 0)

/-- Restriction of an incarnation to a full subcategory containing its atoms. -/
def narrowInc : Incarnation s P.cat F where
  atom := atom P I h
  map A B M := lift P (slot_obj P I h A) (slot_obj P I h B) (I.map A B M)

theorem narrowInc_map (A B : Wire s) (M) :
    Same (P.incl.map ((narrowInc P I h).map A B M)) (I.map A B M) :=
  lift_same P _ _ _

private theorem narrow_eq {A B : Wire s} {M} {f : Mor (I.obj A) (I.obj B)}
    (he : I.map A B M = f)
    {g : Mor ((narrowInc P I h).obj A) ((narrowInc P I h).obj B)}
    (hg : Same (P.incl.map g) f) :
    (narrowInc P I h).map A B M = g := by
  subst f
  exact ((narrowInc_map P I h _ _ _).trans hg.symm).eq

theorem narrowInc_law [Semiring F] {adm : ∀ {X Y : Space s}, Mat X Y F → Prop}
    (hi : I.Law adm) : (narrowInc P I h).Law adm := by
  have m := narrowInc_map P I h
  have o := slot_obj P I h
  exact {
    congr ha he := narrow_eq P I h (hi.congr ha he) (m _ _ _)
    id A := narrow_eq P I h (hi.id A) (Same.aid (o _))
    seq hf hg := narrow_eq P I h (hi.seq hf hg) ((m _ _ _).seq (m _ _ _))
    add hf hg := narrow_eq P I h (hi.add hf hg) ((m _ _ _).add (m _ _ _))
    tensor hf hg := narrow_eq P I h (hi.tensor hf hg) ((m _ _ _).tensor (m _ _ _))
    braid A B := narrow_eq P I h (hi.braid A B) (Same.braid (o A) (o B))
    assoc A B D := narrow_eq P I h (hi.assoc ..) (Same.assoc (o A) (o B) (o D))
    lUnit A := narrow_eq P I h (hi.lUnit A) (Same.lUnit (o A))
    rUnit A := narrow_eq P I h (hi.rUnit A) (Same.rUnit (o A))
  }

variable {H : Type}

theorem Same.size (q : Price C H) {X Y X' Y' : C} {f : Mor X Y} {g : Mor X' Y'}
    (h : Same f g) (c d) :
    q.size c d f = q.size c d g := by cases h; rfl

theorem narrowInc_compatible [CommRing F]
    {q : Price C H} {good : C → Prop} {p : Budget s F}
    (hi : Literal.Compatible q good p I) :
    Literal.Compatible (q.pull P.inclT 1) (fun _ => True) p (narrowInc P I h) where
  incarnation := narrowInc_law P I h hi.incarnation
  good _ := trivial
  size A B M hm c hc := by
    rw [Price.pull_size, one_mul]
    exact ((narrowInc_map P I h A B M).size q _ _).trans_le (hi.size A B M hm c hc)
  wire X t ht := by
    rw [Price.pull_wire, one_mul]
    exact hi.wire X t ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
