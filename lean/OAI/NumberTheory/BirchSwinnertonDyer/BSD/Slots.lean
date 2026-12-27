module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Mat.Blocks
public import Mathlib.Basic.Complex.Basic

/-!
# Growing register slots and linear maps

For Ad B use family matrix calculus in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row`, `ℕ` index.
For relabelings and tensor products, see
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Row/Matrices.lean`.
For direct sums, see
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Row/Mat/Blocks.lean`.
`Slot` = `Shape ℕ`; `Op A B` goes **from** B **to** A (column convention,
matrix indices target first). `BasisChange A B` bundled invertible `Op A B`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.H.Row
open scoped Classical

namespace BSD.Ad

/-- A family of finite registers, one for each power index. -/
abbrev Slot := Shape ℕ

variable {A B C D : Slot}

/-- Family of linear maps B → A (columns). -/
abbrev Op (A B : Slot) := Mat A B ℂ

/-- Nonempty at every index. -/
class Live (A : Slot) : Prop where
  nonempty (i : ℕ) : Nonempty (A i)

instance (i) [Live A] : Nonempty (A i) := Live.nonempty i

theorem Live.pos [Live A] (i) : 0 < A.card i := Fintype.card_pos

theorem live_iff : Live A ↔ ∀ i, 0 < A.card i :=
  ⟨fun _ => Live.pos, fun h => ⟨fun i => Fintype.card_pos_iff.mp (h i)⟩⟩

instance (A B : Slot) [Live A] [Live B] : Live (A + B) := live_iff.mpr fun i => by
  simp [Live.pos]

instance (A B : Slot) [Live A] [Live B] : Live (A * B) := live_iff.mpr fun i => by
  simp [Live.pos]

instance : Live 1 := ⟨fun _ => inferInstance⟩

end BSD.Ad

open BSD.Ad
variable {A B C D : Slot}

namespace BSD.H.Row.Mat

/-- Split surjection. -/
def Surj (f : Op A B) : Prop := ∃ g : Op B A, f ◆ g = 1

/-- Split injection. -/
def Inj (f : Op A B) : Prop := ∃ g : Op B A, g ◆ f = 1

theorem Surj.cancel {f : Op A B} (h : f.Surj) {g g' : Op C A}
    (e : g ◆ f = g' ◆ f) : g = g' := by
  obtain ⟨r, hr⟩ := h
  simpa [hr] using congrArg (· ◆ r) e

theorem Inj.cancel {f : Op A B} (h : f.Inj) {g g' : Op B C}
    (e : f ◆ g = f ◆ g') : g = g' := by
  obtain ⟨r, hr⟩ := h
  simpa only [← mm_assoc, hr, one_mm] using congrArg (r ◆ ·) e

theorem surj_fst : (fst A B ℂ).Surj := ⟨_, fst_inl⟩
theorem surj_snd : (snd A B ℂ).Surj := ⟨_, snd_inr⟩
theorem inj_inl : (inl A B ℂ).Inj := ⟨_, fst_inl⟩
theorem inj_inr : (inr A B ℂ).Inj := ⟨_, snd_inr⟩

namespace Surj
variable {f : Op A B}

theorem one : (1 : Op A A).Surj := ⟨1, one_mm _⟩

theorem mm {g : Op B C} (h : f.Surj) (k : g.Surj) : (f ◆ g).Surj := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨s ◆ r, ?_⟩
  rw [mm_assoc, ← mm_assoc g, hs, one_mm, hr]

theorem kron {g : Op C D} (h : f.Surj) (k : g.Surj) : (f ⍟ g).Surj := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  exact ⟨r ⍟ s, by rw [kron_mm, hr, hs, kron_one]⟩

theorem bidi {g : Op C D} (h : f.Surj) (k : g.Surj) : (f.bidi g).Surj := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  exact ⟨r.bidi s, by rw [bidi_mm, hr, hs, bidi_one]⟩
end Surj

namespace Inj
variable {f : Op A B}

theorem one : (1 : Op A A).Inj := ⟨1, one_mm _⟩

theorem mm {g : Op B C} (h : f.Inj) (k : g.Inj) : (f ◆ g).Inj := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨s ◆ r, ?_⟩
  rw [mm_assoc, ← mm_assoc r, hr, one_mm, hs]

theorem kron {g : Op C D} (h : f.Inj) (k : g.Inj) : (f ⍟ g).Inj := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  exact ⟨r ⍟ s, by rw [kron_mm, hr, hs, kron_one]⟩

theorem bidi {g : Op C D} (h : f.Inj) (k : g.Inj) : (f.bidi g).Inj := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  exact ⟨r.bidi s, by rw [bidi_mm, hr, hs, bidi_one]⟩
end Inj

def adj (f : Op A B) : Op B A := map (starRingEnd ℂ) f.tr

@[simp] theorem adj_apply (f : Op A B) (i) :
    f.adj i = (f i).conjTranspose := rfl

@[simp] theorem adj_adj (f : Op A B) : f.adj.adj = f := by ext; simp

@[simp] theorem adj_zero : (0 : Op A B).adj = 0 := by simp [adj]
@[simp] theorem adj_one : (1 : Op A A).adj = 1 := by simp [adj]

@[simp] theorem adj_add (f g : Op A B) : (f + g).adj = f.adj + g.adj := by simp [adj]
@[simp] theorem adj_neg (f : Op A B) : (-f).adj = -f.adj := by simp [adj]
@[simp] theorem adj_sub (f g : Op A B) : (f-g).adj = f.adj-g.adj := by simp [adj]

@[simp] theorem adj_mm (f : Op A B) (g : Op B C) :
    (f ◆ g).adj = g.adj ◆ f.adj := by simp [adj]

@[simp] theorem adj_kron (f : Op A B) (g : Op C D) :
    (f ⍟ g).adj = f.adj ⍟ g.adj := by simp [adj]

@[simp] theorem adj_mat (e : Reindex A B) :
    (e.mat ℂ).adj = e.symm.mat ℂ := by simp [adj]

@[simp] theorem adj_bidi (f : Op A B) (g : Op C D) :
    (f.bidi g).adj = f.adj.bidi g.adj := by simp [adj]

@[simp] theorem adj_rows (f : Op A C) (g : Op B C) :
    (f.rows g).adj = f.adj.cols g.adj := by simp [adj]

@[simp] theorem adj_cols (f : Op C A) (g : Op C B) :
    (f.cols g).adj = f.adj.rows g.adj := by simp [adj]

@[simp] theorem adj_inl : (inl A B ℂ).adj = fst A B ℂ := by simp [adj]
@[simp] theorem adj_inr : (inr A B ℂ).adj = snd A B ℂ := by simp [adj]
@[simp] theorem adj_fst : (fst A B ℂ).adj = inl A B ℂ := by simp [adj]
@[simp] theorem adj_snd : (snd A B ℂ).adj = inr A B ℂ := by simp [adj]

theorem Surj.adj {f : Op A B} (h : f.Surj) : f.adj.Inj := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.adj, by rw [← adj_mm, hr, adj_one]⟩

theorem Inj.adj {f : Op A B} (h : f.Inj) : f.adj.Surj := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.adj, by rw [← adj_mm, hr, adj_one]⟩

end BSD.H.Row.Mat

namespace BSD.Ad
open Mat

/-- Invertible change of basis B → A. -/
structure BasisChange (A B : Slot) where
  mat : Op A B
  inv : Op B A
  mi : mat ◆ inv = 1
  im : inv ◆ mat = 1

namespace BasisChange

attribute [simp] mi im

variable (u : BasisChange A B)

@[simp] theorem mi_assoc (x : Op A C) : u.mat ◆ u.inv ◆ x = x := by
  rw [← mm_assoc, mi, one_mm]

@[simp] theorem im_assoc (x : Op B C) : u.inv ◆ u.mat ◆ x = x := by
  rw [← mm_assoc, im, one_mm]

theorem surj : u.mat.Surj := ⟨_, u.mi⟩
theorem inj : u.mat.Inj := ⟨_, u.im⟩

@[ext] theorem ext {u v : BasisChange A B} (h : u.mat = v.mat) : u = v := by
  have e : u.inv = v.inv := u.inj.cancel (by rw [mi, h, mi])
  cases u; cases v; congr

@[simps] def refl (A : Slot) : BasisChange A A := ⟨1, 1, one_mm _, one_mm _⟩

@[simps] def symm : BasisChange B A := ⟨u.inv, u.mat, u.im, u.mi⟩

@[simp] theorem symm_symm : u.symm.symm = u := rfl

@[simps] def perm (e : Reindex B A) : BasisChange A B :=
  ⟨e.mat ℂ, e.symm.mat ℂ, e.xs, e.sx⟩

@[simps] def mul (v : BasisChange B C) : BasisChange A C :=
  ⟨u.mat ◆ v.mat, v.inv ◆ u.inv, by simp, by simp⟩

@[simps] def kron (v : BasisChange C D) : BasisChange (A * C) (B * D) :=
  ⟨u.mat ⍟ v.mat, u.inv ⍟ v.inv, by simp [kron_mm], by simp [kron_mm]⟩

@[simps] def bidi (v : BasisChange C D) : BasisChange (A + C) (B + D) :=
  ⟨u.mat.bidi v.mat, u.inv.bidi v.inv, by simp [bidi_mm], by simp [bidi_mm]⟩

@[simps] def adj : BasisChange B A :=
  ⟨u.mat.adj, u.inv.adj, by rw [← adj_mm, im, adj_one], by rw [← adj_mm, mi, adj_one]⟩

/-- Upper-triangular shear. -/
@[simps] def shear (x : Op A B) : BasisChange (A + B) (A + B) :=
  ⟨block 1 x 0 1, block 1 (-x) 0 1,
    by simp [block_mm]; exact bidi_one,
    by simp [block_mm]; exact bidi_one⟩

def Unitary : Prop := u.mat.adj = u.inv

variable {u}

theorem Unitary.adj_mat (h : u.Unitary) : u.mat.adj = u.inv := h

theorem Unitary.adj_inv (h : u.Unitary) : u.inv.adj = u.mat := by
  rw [← h.adj_mat, adj_adj]

theorem Unitary.refl : (refl A).Unitary := adj_one
theorem Unitary.perm (e : Reindex B A) : (perm e).Unitary := Mat.adj_mat _
theorem Unitary.symm (h : u.Unitary) : u.symm.Unitary := h.adj_inv

theorem Unitary.mul (h : u.Unitary) {v : BasisChange B C} (k : v.Unitary) : (u.mul v).Unitary := by
  simp [Unitary, h.adj_mat, k.adj_mat]

theorem Unitary.kron (h : u.Unitary) {v : BasisChange C D} (k : v.Unitary) :
    (u.kron v).Unitary := by simp [Unitary, h.adj_mat, k.adj_mat]

theorem Unitary.bidi (h : u.Unitary) {v : BasisChange C D} (k : v.Unitary) :
    (u.bidi v).Unitary := by simp [Unitary, h.adj_mat, k.adj_mat]

end BasisChange
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
