module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Venue
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Inc
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Zip

/-!
# Reindexing patches

* `ofSet V s h`: patch with support s when X = w.obj s.
* Nested support ⇒ orientation after appending complementary patch.
* Color-preserving reindexings (injections even) lift to patch maps preserving
  orientations and joining.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Venue

open Sheet Arr Ob
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {ι : Type}

section
variable (V : Venue C ι) {X : C.Ob}

/-- Canonical patch. -/
def ofSet (s : Finset ι) (h : X = V.w.obj s) : V.Patch X :=
  ⟨s, X.id, by wt, by wt⟩

@[simp] theorem set_ofSet (s : Finset ι) (h : X = V.w.obj s) :
    (V.ofSet s h).set = s := rfl

/-- Canonical singleton patch. -/
def atOne (i : ι) (h : X = V.w.obj {i}) : V.Patch X := V.ofSet {i} h

@[simp] theorem set_atOne (i : ι) (h : X = V.w.obj {i}) :
    (V.atOne i h).set = {i} := rfl

end

variable {V : Venue C ι} {X Y Z : C.Ob}

theorem Patch.ext {x y : V.Patch X} (h : x.set = y.set) (g : x.a = y.a) :
    x = y := by cases x; cases y; cases h; cases g; rfl

theorem apart_atOne {i j : ι} {h : X = V.w.obj {i}} {k : Y = V.w.obj {j}}
    (e : i ≠ j) : V.atOne i h ♢ V.atOne j k := by
  simpa [Patch.Apart]

theorem Patch.exists_oriented {x : V.Patch X} {y : V.Patch Y} (h : x.set = y.set) :
    ∃ a, x.Oriented y a := by
  refine ⟨y.a.inv ⊚ x.a, h, by wt, by wt, ?_⟩
  rwₒ [← comp_assoc, y.iso.comp_inv, id_comp]

/-- Add a complementary patch. -/
theorem Patch.complement {x : V.Patch X} {z : V.Patch Z} (h : x.set ⊆ z.set) :
    ∃ (Y : C.Ob) (y : V.Patch Y) (_ : x ♢ y), ∃ a, (x ⋈ y).Oriented z a :=
  ⟨_, V.ofSet (z.set \ x.set) rfl, Finset.disjoint_sdiff,
   exists_oriented (Finset.union_sdiff_of_subset h)⟩

theorem Patch.Oriented.incl_factor {x : V.Patch X} {y : V.Patch Y} {d : x ♢ y}
    {z : V.Patch Z} {a : C.Arr} (h : (x.join y d).Oriented z a) :
    z.incl.comp (Slot.byFactor Y a h.on h.iso) = x.incl := by
  rw [Slot.byFactor, ← Slot.comp_assoc, h.incl, right]

structure Shift (V : Venue C ι) where
  f : ι ↪ ι
  keep (i) : V.w.obj {i} = V.w.obj {f i}

namespace Shift
variable (r : Shift V)

def w : C.Weave ι := V.w.group (fun i => {r.f i})

theorem good : r.w.Good := by
  apply V.good.group
  exact fun _ _ e => Finset.disjoint_singleton.mpr (fun h => e (r.f.injective h))

private theorem eqn (s : Finset ι) : s.biUnion (fun i => {r.f i}) = s.map r.f := by
  ext i
  simp [eq_comm]

theorem w_obj (s : Finset ι) : r.w.obj s = V.w.obj (s.map r.f) := by
  rw [w, Weave.group_obj, eqn]

theorem w_mul (s t : Finset ι) : r.w.mul s t = V.w.mul (s.map r.f) (t.map r.f) := by
  rw [w, Weave.group_mul, eqn, eqn]

def zip (s : Finset ι) : C.Arr :=
  V.w.zip r.w (fun i => (V.w.obj {i}).id) s

theorem hom : V.w.Hom r.w r.zip := V.good.hom_zip r.good _

theorem zip_on (s) : r.zip s :ₒ V.w.obj s ⟶ V.w.obj (s.map r.f) := by
  rw [← r.w_obj]; exact r.hom.typed s

theorem zip_singleton (i) : r.zip {i} = (V.w.obj {i}).id := by
  apply V.good.zip_singleton r.good
  rw [w_obj, Finset.map_singleton, ← r.keep]
  wt

theorem zip_iso (s) : (r.zip s).Iso := by
  apply r.hom.iso V.good r.good
  intro i _
  rw [zip_singleton]; wt

/-- Move a patch by a shift. -/
def move (x : V.Patch X) : V.Patch X where
  set := x.set.map r.f
  a := r.zip x.set ⊚ x.a
  on := (r.zip_on _).comp x.on
  iso := (r.zip_iso _).comp x.iso (x.on.tgt.trans (r.zip_on _).src.symm)

@[simp] theorem set_move (x : V.Patch X) : (r.move x).set = x.set.map r.f := rfl

theorem move_atOne (i : ι) (e : X = V.w.obj {i}) :
    r.move (V.atOne i e) = V.atOne (r.f i) (e.trans (r.keep i)) := by
  apply Patch.ext
  · simp
  · change r.zip {i} ⊚ X.id = X.id
    rwₒ [zip_singleton, id_comp]

theorem apart {x : V.Patch X} {y : V.Patch Y} (d : x ♢ y) :
    r.move x ♢ r.move y :=
  (Finset.disjoint_map _).mpr d

theorem move_join {x : V.Patch X} {y : V.Patch Y} (d : x ♢ y) :
    r.move (x ⋈ y) = (r.move x).join (r.move y) (r.apart d) := by
  apply Patch.ext
  · exact Finset.map_union (f := r.f) x.set y.set
  · have := r.zip_on x.set
    have := r.zip_on y.set
    change r.zip (x.set ∪ y.set) ⊚ V.w.mul x.set y.set ⊚ x.a * y.a =
      V.w.mul (x.set.map r.f) (y.set.map r.f) ⊚ (r.zip x.set ⊚ x.a) * (r.zip y.set ⊚ y.a)
    rwₒ [← comp_assoc, r.hom.mul d, r.w_mul, comp_assoc, comp_mul_comp]

theorem oriented {x : V.Patch X} {y : V.Patch Y} {a : C.Arr}
    (h : x.Oriented y a) : (r.move x).Oriented (r.move y) a where
  set := by simp [h.set]
  on := h.on
  iso := h.iso
  comp := by
    change (r.zip y.set ⊚ y.a) ⊚ a = r.zip x.set ⊚ x.a
    rw [comp_assoc, h.comp, h.set]

theorem compatible {x : V.Patch X} {z : V.Patch Z} (h : x.set ⊆ z.set) :
    ∃ s : Slot X Z, z.incl.comp s = x.incl ∧
      (r.move z).incl.comp s = (r.move x).incl := by
  obtain ⟨Y, y, d, a, ha⟩ := Patch.complement h
  have k := r.oriented ha
  rw [move_join] at k
  exact ⟨_, ha.incl_factor, k.incl_factor⟩

end Shift
end OAI.NumberTheory.BSD.RADCOM.Split.Venue
