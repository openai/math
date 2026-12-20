module

public import OAI.NumberTheory.BSD.AG.Widths.Basic

@[expose] public section

noncomputable section
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

@[ext]
structure Split (J : Scope) where
  m : Scope
  m_sub : m ⊆ J
  uniform : Uniform J .E

/-- A step by a positive multiple of a square (possibly zero). -/
def EStep (J : Scope) (W : Width) : Prop :=
  ∃ (x : MarkRow) (q : ℚ), GoodRowIn J .E x ∧ 0 < q ∧ W = q • FMat.outer x

namespace Split

variable {I J : Scope}

section

variable (S : Split J)

def u : Scope := J \ S.m

theorem mem_u {i} : i ∈ S.u ↔ i ∈ J ∧ i ∉ S.m :=
  Finset.mem_sdiff

theorem u_sub : S.u ⊆ J :=
  Finset.sdiff_subset

theorem disjoint : Disjoint S.m S.u :=
  Finset.disjoint_sdiff

@[simp] theorem union : S.m ∪ S.u = J :=
  Finset.union_sdiff_of_subset S.m_sub

theorem m_or_u {i} (hi : i ∈ J) : i ∈ S.m ∨ i ∈ S.u :=
  Finset.mem_union.mp (S.union.symm ▸ hi)

theorem uniform_m : Uniform S.m .E := S.uniform.mono S.m_sub
theorem uniform_u : Uniform S.u .E := S.uniform.mono S.u_sub

include S in
theorem allDiv : AllDiv J := S.uniform.2
theorem allDiv_m : AllDiv S.m := S.uniform_m.2
theorem allDiv_u : AllDiv S.u := S.uniform_u.2

def block (I : Scope) : Width →ₗ[ℚ] Width where
  toFun W := W.restrict I I
  map_add' := by
    intro A B
    ext i j : 2
    simp [FMat.restrict_apply]
    split <;> simp
  map_smul' := by
    intro q W
    ext i j : 2
    simp [FMat.restrict_apply]

def mm : Width →ₗ[ℚ] Width := block S.m
def uu : Width →ₗ[ℚ] Width := block S.u
def mu : Width →ₗ[ℚ] Width := LinearMap.id - S.mm - S.uu

def scale (q : ℚ) : Width →ₗ[ℚ] Width :=
  S.mm + q • S.mu + q^2 • S.uu

lemma mm_def (W) : S.mm W = W.restrict S.m S.m := rfl
lemma uu_def (W) : S.uu W = W.restrict S.u S.u := rfl
lemma mu_def (W) : S.mu W = W - S.mm W - S.uu W := rfl
lemma scale_def (q W) : S.scale q W = S.mm W + q • S.mu W + q^2 • S.uu W := rfl

structure inTail (T W : Width) : Prop where
  good : GoodWidthIn J W
  pd : (S.mm W - S.mm T).PD S.m

abbrev pos (W : Width) : Prop := S.inTail 0 W

def rowBlock (I : Scope) : MarkRow →ₗ[ℚ] MarkRow where
  toFun x := x.filter (· ∈ I)
  map_add' := by intros; ext; simp [Finsupp.filter_apply]
  map_smul' := by intros; ext; simp [Finsupp.filter_apply]

def mRow : MarkRow →ₗ[ℚ] MarkRow := rowBlock S.m
def uRow : MarkRow →ₗ[ℚ] MarkRow := rowBlock S.u

lemma mRow_apply (x i) : S.mRow x i = if i ∈ S.m then x i else 0 := rfl
lemma uRow_apply (x i) : S.uRow x i = if i ∈ S.u then x i else 0 := rfl

def Positive (a : Axis → ℚ) : Prop := ∀ i ∈ S.m, 0 < a i

def vol (a : Axis → ℚ) : ℝ := ∏ i ∈ S.m, (a i : ℝ)

def diag (a : Axis → ℚ) : Width :=
  ∑ i ∈ S.m, a i • FMat.outer i.row

def Centers (p : Axis → MarkRow) : Prop :=
  ∀ i ∈ S.m, GoodRowIn S.u .E (p i)

def center (a : Axis → ℚ) (p : Axis → MarkRow) : Width :=
  ∑ i ∈ S.m, a i • FMat.outer (i.row - p i)

@[simp] lemma center_zero (a) : S.center a 0 = S.diag a := by
  simp [center, diag]

end

/-- Inclusion of split scopes. -/
structure Sub (R : Split I) (S : Split J) : Prop where
  m : R.m ⊆ S.m
  u : R.u ⊆ S.u

end Split

namespace C13

structure Pairs {J : Scope} (S : Split J) (ι : Type*) where
  y : ι → Axis
  z : ι → Axis
  lam : Axis
  mu : ι → Axis
  y_inj : Function.Injective y
  z_inj : Function.Injective z
  apart : ∀ i j, y i ≠ z j
  y_mem : ∀ i, y i ∈ S.m
  z_mem : ∀ i, z i ∈ S.m
  cover : ∀ j ∈ S.m, (∃ i, y i = j) ∨ (∃ i, z i = j)
  lam_mem : lam ∈ S.u
  mu_mem : ∀ i, mu i ∈ S.u

namespace Pairs

variable {J : Scope} {S : Split J} {ι : Type*} (P : Pairs S ι)

section

variable {β : Type*} [Zero β]

open Classical in
def paste (a c : ι → β) (j : Axis) : β :=
  if h : ∃ i, P.y i = j then a h.choose
  else if h : ∃ i, P.z i = j then c h.choose else 0

@[simp] lemma paste_y (a c : ι → β) (i) : P.paste a c (P.y i) = a i := by
  unfold paste
  split
  · rename_i h
    rw [P.y_inj h.choose_spec]
  · rename_i h
    exact (h ⟨i,rfl⟩).elim

@[simp] lemma paste_z (a c : ι → β) (i) : P.paste a c (P.z i) = c i := by
  unfold paste
  split
  · rename_i h
    exact (P.apart _ _ h.choose_spec).elim
  split
  · rename_i h
    rw [P.z_inj h.choose_spec]
  · rename_i h
    exact (h ⟨i,rfl⟩).elim

end

abbrev coef (a c : ι → ℚ) : Axis → ℚ :=
  P.paste a c

@[simp] lemma coef_y (a c i) : P.coef a c (P.y i) = a i := P.paste_y ..
@[simp] lemma coef_z (a c i) : P.coef a c (P.z i) = c i := P.paste_z ..

def shift (t : ι → ℚ) : Axis → MarkRow :=
  P.paste (fun i => t i • P.lam.row) (fun i => t i • (P.mu i).row)

@[simp] lemma shift_y (t i) : P.shift t (P.y i) = t i • P.lam.row := by simp [shift]
@[simp] lemma shift_z (t i) : P.shift t (P.z i) = t i • (P.mu i).row := by simp [shift]

@[simp] lemma shift_zero : P.shift 0 = 0 := by
  funext i
  simp [shift,paste]

def center (a c t : ι → ℚ) : Width :=
  S.center (P.coef a c) (P.shift t)

@[simp] lemma center_zero (a c) : P.center a c 0 = S.diag (P.coef a c) := by
  simp [center]

/-- Center-invariance of d at coupled widths. -/
def Conserved (a c : ι → ℚ) (d : Width → ℝ) : Prop :=
  ∀ t, d (P.center a c t) = d (P.center a c 0)

end Pairs
end C13
end OAI.NumberTheory.BSD
