module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corner
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Basic corner lemmas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {C : Ac}

open Mor

variable {X Y Z : C} {f g : Mor X X}

namespace Corner

variable (c : Corner X Y)

@[simp] theorem ip_seq (g : Mor Y Z) : c.i ≫ₐ c.p ≫ₐ g = g := by
  rw [← seq_assoc, ip, aid_seq]

@[simp] theorem i_e : c.i ≫ₐ c.e = c.i :=
  ip_seq _ _

@[simp] theorem e_p : c.e ≫ₐ c.p = c.p := by simp [e]

@[simp] theorem i_e_seq (g : Mor X Z) : c.i ≫ₐ c.e ≫ₐ g = c.i ≫ₐ g := by
  rw [← seq_assoc, i_e]

@[simp] theorem e_p_seq (g : Mor Y Z) : c.e ≫ₐ c.p ≫ₐ g = c.p ≫ₐ g := by
  rw [← seq_assoc, e_p]

@[simp] theorem e_e : c.e ≫ₐ c.e = c.e := by simp [e]

@[simp] theorem e_e_seq (g : Mor X Z) : c.e ≫ₐ c.e ≫ₐ g = c.e ≫ₐ g := by
  rw [← seq_assoc, e_e]

@[simp] theorem read_aid : c.read (aid X) = aid Y := by simp [read]

@[simp] theorem read_zero : c.read 0 = 0 := by simp [read]

theorem read_add (f g : Mor X X) : c.read (f + g) = c.read f + c.read g := by
  rw [read, add_seq, seq_add]; rfl

@[simp] theorem read_e : c.read c.e = aid Y := by simp [read]

variable {c}

theorem IsSub.eq (h : c.IsSub f) : c.i ≫ₐ f = c.read f ≫ₐ c.i := by
  unfold IsSub at h
  rw [read, seq_assoc, seq_assoc, ← i_e_seq c f, h, i_e_seq]; rfl

theorem IsQuot.eq (h : c.IsQuot f) : f ≫ₐ c.p = c.p ≫ₐ c.read f := by
  unfold IsQuot at h
  rw [read, ← seq_assoc, ← e_p c, ← seq_assoc, h]
  simp
  rw [e, seq_assoc]

theorem isSub_iff : c.IsSub f ↔ c.i ≫ₐ f = c.read f ≫ₐ c.i := by
  refine ⟨IsSub.eq, fun h => ?_⟩
  unfold IsSub e
  rw [seq_assoc, h, read]
  simp

theorem isQuot_iff : c.IsQuot f ↔ f ≫ₐ c.p = c.p ≫ₐ c.read f := by
  refine ⟨IsQuot.eq, fun h => ?_⟩
  unfold IsQuot e
  rw [← seq_assoc, h, read]
  simp

theorem IsSub.read_seq (h : c.IsSub f) (g : Mor X X) :
    c.read (f ≫ₐ g) = c.read f ≫ₐ c.read g := by
  rw [read, seq_assoc, ← seq_assoc, h.eq, seq_assoc]; rfl

theorem IsQuot.read_seq (h : c.IsQuot g) (f : Mor X X) :
    c.read (f ≫ₐ g) = c.read f ≫ₐ c.read g := by
  rw [read, seq_assoc, h.eq]
  simp [read]

variable [SemTensor C] (c : Corner X Y)

@[simp] theorem pad_i (T) : (c.pad T).i = c.i ▷ₐ T := rfl

@[simp] theorem pad_p (T) : (c.pad T).p = c.p ▷ₐ T := rfl

@[simp] theorem pad_e (T) : (c.pad T).e = c.e ▷ₐ T := by rw [e, pad_i, pad_p, e, wr_seq]

theorem pad_read_tMap (f : Mor X X) (g : Mor Z Z) :
    (c.pad Z).read (f ⊗ₐ g) = c.read f ⊗ₐ g := by simp [read, tMap_seq_tMap]

theorem pad_read_left (f : Mor X X) (T) : (c.pad T).read (f ▷ₐ T) = c.read f ▷ₐ T :=
  pad_read_tMap ..

theorem pad_read_right (g : Mor Z Z) : (c.pad Z).read (X ◁ₐ g) = Y ◁ₐ g := by
  rw [pad_read_tMap, read_aid]

end Corner

namespace Fork

open CategoryTheory.Langlands

variable (b : Fork X)

@[simp] theorem ker_quot : b.ker.e ≫ₐ b.quot.e = 0 := by
  apply add_left_cancel (a := b.ker.e ≫ₐ b.ker.e)
  rw [← seq_add, total, seq_aid, add_zero, Corner.e_e]

@[simp] theorem quot_ker : b.quot.e ≫ₐ b.ker.e = 0 := by
  apply add_left_cancel (a := b.ker.e ≫ₐ b.ker.e)
  rw [← add_seq, total, aid_seq, add_zero, Corner.e_e]

theorem ker_isSub_iff :
    b.ker.IsSub f ↔ b.ker.e ≫ₐ f ≫ₐ b.quot.e = 0 := by
  have h : b.ker.e ≫ₐ f ≫ₐ b.ker.e + b.ker.e ≫ₐ f ≫ₐ b.quot.e = b.ker.e ≫ₐ f := by
    rw [← seq_add, ← seq_add, total, seq_aid]
  rw [Corner.IsSub, ← h, add_eq_left]

theorem quot_isQuot_iff :
    b.quot.IsQuot f ↔ b.ker.e ≫ₐ f ≫ₐ b.quot.e = 0 := by
  have h : b.ker.e ≫ₐ f ≫ₐ b.quot.e + b.quot.e ≫ₐ f ≫ₐ b.quot.e = f ≫ₐ b.quot.e := by
    rw [← add_seq, total, aid_seq]
  unfold Corner.IsQuot
  conv => lhs; lhs; rw [← h]
  rw [add_eq_right]

theorem ker_isSub_iff_quot_isQuot :
    b.ker.IsSub f ↔ b.quot.IsQuot f :=
  (b.ker_isSub_iff).trans b.quot_isQuot_iff.symm

theorem IsKernel.isSub {b : Fork X} (h : b.IsKernel f) (hg : g ≫ₐ f = f ≫ₐ g) :
    b.ker.IsSub g := by
  obtain ⟨u, hu⟩ := h.split
  rw [ker_isSub_iff, ← hu, raₐ% hg, raₐ% h.zero, zero_seq]

variable [SemTensor C]

abbrev pad (T : C) : Fork (X ⊗ₒ T) where
  K := b.K ⊗ₒ T
  Q := b.Q ⊗ₒ T
  ker := b.ker.pad T
  quot := b.quot.pad T
  total := by rw [Corner.pad_e, Corner.pad_e, ← add_tMap, total, tMap_aid]

@[simp] theorem pad_ker (T) : (b.pad T).ker = b.ker.pad T := rfl
@[simp] theorem pad_quot (T) : (b.pad T).quot = b.quot.pad T := rfl

theorem IsKernel.pad {b : Fork X} (h : b.IsKernel f) (T) :
    (b.pad T).IsKernel (f ▷ₐ T) where
  zero := by rw [pad_ker, Corner.pad_e, ← wr_seq, h.zero, zero_tMap]
  split := by
    obtain ⟨u, hu⟩ := h.split
    exact ⟨u ▷ₐ T, by rw [← wr_seq, hu, pad_quot, Corner.pad_e]⟩
