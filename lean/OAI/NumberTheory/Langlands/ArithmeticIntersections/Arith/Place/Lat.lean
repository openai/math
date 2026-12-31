module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift

/-!
# Lattices at a place

The bounded lattices at bundle A are forms at the same generic object,
bounded above and below by real shifts at v.
Later files give the BT structure with shift `x.move a`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {P Q : R.G}

variable (v : R.Place)

/-- Finite shift distance. -/
def Near (L M : Form P) : Prop :=
  ∃ a b, L.shift v a ≤ M ∧ M ≤ L.shift v b

namespace Near

theorem shiftRight (L : Form P) (t : ℝ) : v.Near L (L.shift v t) :=
  ⟨t, t, le_rfl, le_rfl⟩

theorem refl (L : Form P) : v.Near L L := by
  simpa using shiftRight v L 0

variable {v} {L M N : Form P}

theorem symm (h : v.Near L M) : v.Near M L := by
  obtain ⟨a, b, ha, hb⟩ := h
  refine ⟨-b, -a, ?_, ?_⟩
  · simpa using Form.shift_mono v hb (le_refl (-b))
  · simpa using Form.shift_mono v ha (le_refl (-a))

theorem trans (h : v.Near L M) (k : v.Near M N) : v.Near L N := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨c, d, hc, hd⟩ := k
  refine ⟨a + c, b + d, ?_, ?_⟩
  · simpa using (Form.shift_mono v ha le_rfl).trans hc
  · simpa using hd.trans (Form.shift_mono v hb le_rfl)

theorem reframe (h : v.Near L M) (e : IsoA P Q) : v.Near (L.reframe e) (M.reframe e) := by
  obtain ⟨a, b, ha, hb⟩ := h
  exact ⟨a, b, by rw [← Form.shift_reframe]; exact Form.reframe_mono ha _,
    by rw [← Form.shift_reframe]; exact Form.reframe_mono hb _⟩

variable {L' M' : Form Q}

theorem tensor (h : v.Near L M) (k : v.Near L' M') : v.Near (L.tensor L') (M.tensor M') := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨c, d, hc, hd⟩ := k
  refine ⟨a + c, b + d, ?_, ?_⟩
  · rw [← Form.shift_tensor_shift]; exact Form.tensor_mono ha hc
  · rw [← Form.shift_tensor_shift]; exact Form.tensor_mono hb hd

theorem bip (h : v.Near L M) (k : v.Near L' M') : v.Near (L.bip L') (M.bip M') := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨c, d, hc, hd⟩ := k
  refine ⟨min a c, max b d, ?_, ?_⟩
  · rw [Form.shift_bip]
    exact Form.bip_mono ((Form.shift_mono v le_rfl (min_le_left ..)).trans ha)
      ((Form.shift_mono v le_rfl (min_le_right ..)).trans hc)
  · rw [Form.shift_bip]
    exact Form.bip_mono (hb.trans (Form.shift_mono v le_rfl (le_max_left ..)))
      (hd.trans (Form.shift_mono v le_rfl (le_max_right ..)))

end Near

/-- Lattices bounded relative to A. -/
@[ext]
structure Lat (A : R.Bundle) where
  form : Form A.gen
  near : v.Near A.form form

namespace Lat

variable {v} {A B : R.Bundle}

theorem form_injective : Function.Injective (form (v := v) (A := A)) :=
  fun _ _ => Lat.ext

instance : PartialOrder (v.Lat A) :=
  .lift form form_injective

@[simp] theorem form_inj {x y : v.Lat A} : x.form = y.form ↔ x = y :=
  form_injective.eq_iff

@[simp] theorem form_le_form {x y : v.Lat A} : x.form ≤ y.form ↔ x ≤ y := Iff.rfl

instance : Zero (v.Lat A) := ⟨⟨A.form, Near.refl ..⟩⟩
instance : Inhabited (v.Lat A) := ⟨0⟩

@[simp] theorem form_zero : (0 : v.Lat A).form = A.form := rfl

def move (x : v.Lat A) (t : ℝ) : v.Lat A :=
  ⟨x.form.shift v t, x.near.trans (Near.shiftRight ..)⟩

def tensor (x : v.Lat A) (y : v.Lat B) : v.Lat (A.tensor B) where
  form := x.form.tensor y.form
  near := by rw [← Bundle.tensor_form]; exact x.near.tensor y.near

def bip (x : v.Lat A) (y : v.Lat B) : v.Lat (A.bip B) where
  form := x.form.bip y.form
  near := by rw [← Bundle.bip_form]; exact x.near.bip y.near

@[simp] theorem form_move (x : v.Lat A) (t : ℝ) : (x.move t).form = x.form.shift v t := rfl

@[simp] theorem form_tensor (x : v.Lat A) (y : v.Lat B) :
    (x.tensor y).form = x.form.tensor y.form := rfl

@[simp] theorem form_bip (x : v.Lat A) (y : v.Lat B) :
    (x.bip y).form = x.form.bip y.form := rfl

/-- Transport to a new base by a generic isomorphism, bounded locally both ways. -/
def changeBase (e : IsoA A.gen B.gen) (h : v.Near B.form (A.form.reframe e))
    (x : v.Lat A) : v.Lat B :=
  ⟨x.form.reframe e, h.trans (x.near.reframe e)⟩

@[simp] theorem form_changeBase (x : v.Lat A) (e : IsoA A.gen B.gen)
    (h : v.Near B.form (A.form.reframe e)) :
    (changeBase e h x).form = x.form.reframe e := rfl

end Lat

/-- Scalar lattice, shift of the base by t. -/
def scalarLat (A : R.Bundle) (t : ℝ) : v.Lat A := Lat.move 0 t

@[simp] theorem form_scalarLat (A : R.Bundle) (t : ℝ) :
    (v.scalarLat A t).form = A.form.shift v t := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
