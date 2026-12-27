module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps

/-!
# Cartesian and cocartesian arrows (raw)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y Z : Land} {f : Y ⟶ X} {g : Z ⟶ Y} {A A' C : Box X} {B B' : Box Y} {D : Box Z}

/-- Property characterizing the raw pushforward counit: composition induces
bijections on full raw Hom complexes. -/
structure RawCart (f : Y ⟶ X) {A : Box X} {B : Box Y} (e : (pull f A).raw B) : Prop where
  closed : e.Closed 0
  bij (C : Box X) : Function.Bijective (fun u : C.raw A ↦ e.comp (rp f u))

/-- Dual. -/
structure RawCocart (f : Y ⟶ X) {A : Box X} {B : Box Y} (e : B.raw (pull f A)) : Prop where
  closed : e.Closed 0
  bij (C : Box X) : Function.Bijective (fun u : A.raw C ↦ (rp f u).comp e)

namespace RawCart

variable {e : (pull f A).raw B} {p : (pull g B).raw D} {i : ℤ}

section
variable (h : RawCart f e)

include h

theorem cancel {u v : C.raw A} (m : e.comp (rp f u) = e.comp (rp f v)) :
    u = v := (h.bij C).1 m

def forward : (C.raw A).Hom ((pull f C).raw B) :=
  h.closed.post.comp (rp f)

/-- Adjunct. -/
def lift : ((pull f C).raw B).Hom (C.raw A) :=
  h.forward.inverse₀ (h.bij C)

@[simp] theorem fac (u : (pull f C).raw B) :
    e.comp (rp f (h.lift u)) = u := h.forward.apply_inverse₀ _ _

@[simp] theorem lift_rp (u : C.raw A) :
    h.lift (e.comp (rp f u)) = u := h.forward.inverse₀_apply _ _

theorem lift_eq (u : (pull f C).raw B) (v : C.raw A) :
    h.lift u = v ↔ u = e.comp (rp f v) := by
  constructor
  · rintro rfl; exact (h.fac _).symm
  · rintro rfl; exact h.lift_rp _

@[simp] theorem lift_self : h.lift e = rid A := h.lift_rp (rid A)

theorem lift_comp (u : (pull f C).raw B) (v : A'.raw C) :
    h.lift (u.comp (rp f v)) = (h.lift u).comp v := by
  rw [lift_eq, raw.rp_comp, ← raw.comp_assoc, fac]

theorem closed_lift {u : (pull f C).raw B} (d : u.Closed i) :
    (h.lift u).Closed i :=
  ⟨h.lift.deg₀ d.deg, h.lift.cycle d.cyc⟩

theorem reflect_closed {u : C.raw A} (d : (e.comp (rp f u)).Closed i) :
    u.Closed i := by simpa only [lift_rp] using h.closed_lift d

end

theorem id (A : Box X) : RawCart (𝟙 X) (rid A) :=
  ⟨closed_rid A, fun _ ↦ Function.bijective_id⟩

theorem comp (k : RawCart g p) (h : RawCart f e) :
    RawCart (g ≫ f) (p.comp (rp g e)) :=
  ⟨k.closed.comp_left (h.closed.rp _), fun C ↦ (k.bij (pull f C)).comp (h.bij C)⟩

theorem of_comp (k : RawCart g p)
    (h : RawCart (g ≫ f) (p.comp (rp g e))) :
    RawCart f e :=
  ⟨k.reflect_closed h.closed,
    fun C ↦ ((k.bij (pull f C)).of_comp_iff' _).mp (h.bij C)⟩

theorem of_bij {v : A.raw C} (d : v.Closed 0) (hv : v.Bij) :
    RawCart (𝟙 X) v := by
  obtain ⟨w, a, _⟩ := hv.exists_inv d.deg
  refine ⟨d, fun _ ↦ ⟨fun _ _ ↦ hv.monic.cancel, fun u ↦ ⟨w.comp u, ?_⟩⟩⟩
  change (v.comp w).comp u = u
  rw [a]
  rfl

theorem bij_id {v : A.raw C} (h : RawCart (𝟙 X) v) :
    v.Bij := by
  obtain ⟨w, eq⟩ := (h.bij C).2 (rid C)
  change v.comp w = _ at eq
  refine RawMap.bij_of_inv w eq (h.cancel ?_)
  change (v.comp w).comp v = v
  rw [eq]
  rfl

theorem pre {v : C.raw A} (h : RawCart f e) (d : v.Closed 0) (hv : v.Bij) :
    RawCart f (e.comp (rp f v)) :=
  h.comp (of_bij d hv)

theorem post {v : B.raw B'} (h : RawCart f e) (d : v.Closed 0) (hv : v.Bij) :
    RawCart f (v.comp e) :=
  (of_bij d hv).comp h

theorem bij_of_pre {v : C.raw A} (h : RawCart f e)
    (k : RawCart f (e.comp (rp f v))) :
    v.Bij :=
  (h.of_comp (f := 𝟙 X) k).bij_id

theorem lift_bij {u : (pull f C).raw B} (h : RawCart f e) (k : RawCart f u) :
    (h.lift u).Bij :=
  h.bij_of_pre (by rw [fac]; exact k)

end RawCart

namespace RawCocart

variable {e : B.raw (pull f A)} {p : D.raw (pull g B)} {i : ℤ}

section
variable (h : RawCocart f e)

include h

theorem cancel {u v : A.raw C} (m : (rp f u).comp e = (rp f v).comp e) :
    u = v := (h.bij C).1 m

def forward : (A.raw C).Hom (B.raw (pull f C)) :=
  h.closed.pre.comp (rp f)

/-- Adjunct. -/
def desc : (B.raw (pull f C)).Hom (A.raw C) :=
  h.forward.inverse₀ (h.bij C)

@[simp] theorem fac (u : B.raw (pull f C)) :
    (rp f (h.desc u)).comp e = u := h.forward.apply_inverse₀ _ _

@[simp] theorem desc_rp (u : A.raw C) :
    h.desc ((rp f u).comp e) = u := h.forward.inverse₀_apply _ _

theorem desc_eq (u : B.raw (pull f C)) (v : A.raw C) :
    h.desc u = v ↔ u = (rp f v).comp e := by
  constructor
  · rintro rfl; exact (h.fac _).symm
  · rintro rfl; exact h.desc_rp _

@[simp] theorem desc_self : h.desc e = rid A := h.desc_rp (rid A)

theorem desc_comp (u : B.raw (pull f C)) (v : C.raw A') :
    h.desc ((rp f v).comp u) = v.comp (h.desc u) := by
  rw [desc_eq, raw.rp_comp, raw.comp_assoc, fac]

theorem closed_desc {u : B.raw (pull f C)} (d : u.Closed i) :
    (h.desc u).Closed i :=
  ⟨h.desc.deg₀ d.deg, h.desc.cycle d.cyc⟩

theorem reflect_closed {u : A.raw C} (d : ((rp f u).comp e).Closed i) :
    u.Closed i := by simpa only [desc_rp] using h.closed_desc d

end

theorem id (A : Box X) : RawCocart (𝟙 X) (rid A) :=
  ⟨closed_rid A, fun _ ↦ Function.bijective_id⟩

theorem comp (k : RawCocart g p) (h : RawCocart f e) :
    RawCocart (g ≫ f) ((rp g e).comp p) :=
  ⟨(h.closed.rp _).comp_right k.closed, fun C ↦ (k.bij (pull f C)).comp (h.bij C)⟩

theorem of_comp (k : RawCocart g p)
    (h : RawCocart (g ≫ f) ((rp g e).comp p)) :
    RawCocart f e :=
  ⟨k.reflect_closed h.closed,
    fun C ↦ ((k.bij (pull f C)).of_comp_iff' _).mp (h.bij C)⟩

theorem of_bij {v : C.raw A} (d : v.Closed 0) (hv : v.Bij) :
    RawCocart (𝟙 X) v := by
  obtain ⟨w, _, a⟩ := hv.exists_inv d.deg
  refine ⟨d, fun _ ↦ ⟨fun _ _ ↦ hv.epic.cancel, fun u ↦ ⟨u.comp w, ?_⟩⟩⟩
  change u.comp (w.comp v) = u
  rw [a]
  rfl

theorem bij_id {v : C.raw A} (h : RawCocart (𝟙 X) v) :
    v.Bij := by
  obtain ⟨w, eq⟩ := (h.bij C).2 (rid C)
  change w.comp v = _ at eq
  refine RawMap.bij_of_inv w (h.cancel ?_) eq
  change v.comp (w.comp v) = v
  rw [eq]
  rfl

theorem post {v : A.raw C} (h : RawCocart f e) (d : v.Closed 0) (hv : v.Bij) :
    RawCocart f ((rp f v).comp e) :=
  h.comp (of_bij d hv)

theorem pre {v : B'.raw B} (h : RawCocart f e) (d : v.Closed 0) (hv : v.Bij) :
    RawCocart f (e.comp v) :=
  (of_bij d hv).comp h

theorem bij_of_post {v : A.raw C} (h : RawCocart f e)
    (k : RawCocart f ((rp f v).comp e)) :
    v.Bij :=
  (h.of_comp (f := 𝟙 X) k).bij_id

theorem desc_bij {u : B.raw (pull f C)} (h : RawCocart f e) (k : RawCocart f u) :
    (h.desc u).Bij :=
  h.bij_of_post (by rw [fac]; exact k)

end RawCocart

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
