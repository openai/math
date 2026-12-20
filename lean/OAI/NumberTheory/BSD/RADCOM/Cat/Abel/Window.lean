module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Tile
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs

/-!
# Windows and books

Definitions used in test calculus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D : Sheet}

/-- A window exhibits an object as an interval on a generator. -/
structure Window (j : C.Map D) [j.PP] (I : Tile C) extends Slice D where
  dom : j.Dom I.X
  valid : toSlice.Valid
  eq_host : host = j.ob I.X
  eq_hi : toSlice.hi = j.cut I.hi
  eq_lo : toSlice.lo = j.cut I.lo

namespace Window

variable {j : C.Map D} [j.PP] {I : Tile C} (A : Window j I)

lemma i_on : A.i :ₒ A.mid ⟶ j.ob I.X :=
  A.eq_host ▸ A.valid.i

lemma i_im : A.i.im = j.cut I.hi := A.eq_hi

def full (j : C.Map D) [j.PP] (X : C.Ob) (h : j.Dom X) : Window j (.all X) where
  toSlice := (j.ob X).whole
  dom := h
  valid := ⟨on_self _, on_self _, mono_id _, epi_id _⟩
  eq_host := rfl
  eq_hi := (im_id (j.ob X)).trans (Map.PP.full X h).symm
  eq_lo := by
    change (j.ob X).id.map ((j.ob X).id.ker) = j.cut ⊥
    rw [ker_id, map_bot]
    exact (Map.PP.bot (F := j)).symm

end Window

/-- Choice of window for every tile in an interval model.
No compatibility among different windows, except normalization
on full tiles. -/
structure Book (j : C.Map D) [j.PP] [j.Total] where
  page (I : Tile C) : Window j I
  bij : Function.Bijective (fun I => (page I).obj)
  page_all (X : C.Ob) : page (.all X) = Window.full j X (Map.Total.all _)

variable {j : C.Map D} [j.PP] [j.Total]

/-- Object labels are indexed by tiles. -/
def Book.idx (b : Book j) : Tile C ≃ D.Ob :=
  Equiv.ofBijective _ b.bij

lemma Book.idx_apply (b : Book j) (I) : b.idx I = (b.page I).obj := rfl

lemma Book.idx_all (b : Book j) (X : C.Ob) : b.idx (.all X) = j.ob X := by
  rw [idx_apply, b.page_all]
  rfl

lemma Book.injective (b : Book j) : Function.Injective j.ob := by
  intro X Y h
  rw [← b.idx_all, ← b.idx_all] at h
  exact Tile.all_injective (b.idx.injective h)

lemma Book.spans (b : Book j) : j.Spans where
  presents X := by
    obtain ⟨I, rfl⟩ := b.bij.2 X
    let A := b.page I
    exact ⟨I.X, A.dom, A.mid, A.i, A.p, A.i_on, A.valid.mono, A.valid.p, A.valid.epi⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

/-- Choose data respecting a prescription on an injected family of indices. -/
lemma choose_fixed {α β : Type*} {Data : β → Type*} (P : ∀ b, Data b → Prop)
    {i : α → β} (hinj : Function.Injective i)
    (d : ∀ a, Data (i a)) (hd : ∀ a, P _ (d a)) (hex : ∀ b, ∃ v, P b v) :
    ∃ f : ∀ b, Data b, (∀ b, P b (f b)) ∧ ∀ a, f (i a) = d a := by
  have h (b) : ∃ v : Data b, P b v ∧ ∀ a, i a = b → HEq v (d a) := by
    by_cases e : ∃ a, i a = b
    · obtain ⟨a, rfl⟩ := e
      exact ⟨d a, hd a, fun _ e => by cases hinj e; rfl⟩
    · obtain ⟨v, hv⟩ := hex b
      exact ⟨v, hv, fun a h => (e ⟨a,h⟩).elim⟩
  choose f hf e using h
  exact ⟨f, hf, fun a => eq_of_heq (e _ a rfl)⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
