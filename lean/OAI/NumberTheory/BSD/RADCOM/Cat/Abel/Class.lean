module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Window
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Lattice

/-!
# Class functions of windows; existence of windows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I : Tile C}
variable {j : C.Map D} [j.PP] {x y : D.El}

namespace Window

open Classical in
/-- Quotient class on the numerator. -/
def cls (A : Window j I) (x : D.El) : D.El :=
  if h : x ∈ A.hi then (A.valid.mem_hi.mp h).choose else 0

variable (A : Window j I)

lemma rel_cls (hx : x ∈ j.cut I.hi) : A.Rel x (A.cls x) := by
  rw [← A.eq_hi] at hx
  unfold cls
  rw [dite_eq_left hx]
  exact Exists.choose_spec _

lemma of_rel (r : A.Rel x y) : x ∈ j.cut I.hi ∧ A.cls x = y := by
  have h := A.eq_hi ▸ r.hi
  exact ⟨h, A.valid.unique (A.rel_cls h) r⟩

lemma cls_i (x) : A.cls (A.i x) = A.p x :=
  (A.of_rel (A.valid.rel x)).2

lemma surj (hx : x ∈ A.obj.full) : ∃ y ∈ j.cut I.hi, A.cls y = x := by
  obtain ⟨y, r⟩ := A.valid.exists_rel hx
  exact ⟨y, A.of_rel r⟩

lemma mem (hx : x ∈ j.cut I.hi) : A.cls x ∈ A.obj.full :=
  A.valid.obj_mem (A.rel_cls hx)

lemma add (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    A.cls (x + y) = A.cls x + A.cls y :=
  (A.of_rel ((A.rel_cls hx).add (A.rel_cls hy))).2

lemma ker (hx : x ∈ j.cut I.hi) : A.cls x = 0 ↔ x ∈ j.cut I.lo := by
  rw [← A.eq_lo]
  exact (A.valid.mem_lo_iff (A.rel_cls hx)).symm

lemma sub_lo (hx : x ∈ j.cut I.hi) (hy : y ∈ j.cut I.hi) :
    x - y ∈ j.cut I.lo ↔ A.cls x = A.cls y := by
  rw [← A.eq_lo]
  exact A.valid.sub_mem_lo_iff (A.rel_cls hx) (A.rel_cls hy)

lemma mem_pull {U : D.Cut} (hx : x ∈ j.cut I.hi) :
    x ∈ A.pull U ↔ A.cls x ∈ U :=
  A.valid.mem_pull_iff (A.rel_cls hx)

lemma pull_hi (U : D.Cut) : A.pull U ≤ j.cut I.hi :=
  A.eq_hi ▸ A.pull_le_hi U

lemma pull_lo (U : D.Cut) : j.cut I.lo ≤ A.pull U :=
  A.eq_lo ▸ A.lo_le_pull U

lemma full_cls {X : C.Ob} (d : j.Dom X) (hx : x ∈ (j.ob X).full) :
    (full j X d).cls x = x :=
  ((full j X d).of_rel (rel_whole_iff.mpr ⟨rfl, hx⟩)).2

lemma full_pull {X : C.Ob} (d : j.Dom X) {U : D.Cut} (hu : U ≤ (j.ob X).full) :
    (full j X d).pull U = U :=
  (pull_whole (j.ob X) U).trans (inf_eq_left.mpr hu)

/-- Canonical window for a given tile. -/
def canon [D.Ab] (d : j.Dom I.X) : Window j I where
  toSlice := (j.ob I.X).slice (j.cut I.lo) (j.cut I.hi)
  dom := d
  valid := valid_slice ..
  eq_host := rfl
  eq_hi := hi_slice (j.cut_le_full d I.bound)
  eq_lo := lo_slice (j.cut_mono I.led) (j.cut_le_full d I.bound)

end Window

lemma reflect_eq [j.Reflects] {X : C.Ob} (d : j.Dom X)
    {U V} (hu : U ≤ X.full) (hv : V ≤ X.full) (e : j.cut U = j.cut V) : U = V :=
  le_antisymm (Map.Reflects.le_of d hu hv (le_of_eq e))
    (Map.Reflects.le_of d hv hu (le_of_eq e.symm))

lemma has_window (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (X : D.Ob) :
    ∃ I, ∃ A : Window j I, A.obj = X := by
  obtain ⟨Y, d, P, i, p, hi, mi, hp, ep⟩ := j.presents X
  let s : Slice D := {host := j.ob Y, obj := X, mid := P, i := i, p := p}
  have h : s.Valid := ⟨hi, hp, mi, ep⟩
  obtain ⟨U, hu, eu⟩ := Map.CutSurj.cut_surj Y d _ h.hi_le
  obtain ⟨L, hl, el⟩ := Map.CutSurj.cut_surj Y d _ h.lo_le
  have le : L ≤ U :=
    Map.Reflects.le_of d hl hu (by rw [el,eu]; exact s.lo_le_hi)
  exact ⟨⟨Y, U, L, le, hu⟩, ⟨s, d, h, rfl, eu.symm, el.symm⟩, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
