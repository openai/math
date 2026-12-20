module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Index
public import Mathlib.Basic.Real.Basic

/-!
# Pairings on two-color tangent spaces

An arbitrary real bilinear pairing between row-vector spaces for the two colors,
transported covariantly on changes of frames (on covectors). Used to express
orthogonality of faces. `std` the standard pairing, deliberately unbundled to permit
various indexing conventions for the two copies of an axis set.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C05

open Matrix

abbrev DPairing (ι : Bool → Type) := Matrix (ι false) (ι true) ℝ

variable {ι κ σ : Bool → Type}

namespace DPairing

open Classical in
def std (α : Type) : Matrix α α ℝ := 1

lemma std_eq (α : Type) [DecidableEq α] : std α = 1 := by
  ext i j
  by_cases h : i = j <;> simp [std, Matrix.one_apply, h]

lemma std_apply {α : Type} [DecidableEq α] (i j : α) :
    std α i j = if i = j then 1 else 0 := by
  rw [std_eq, Matrix.one_apply]

def lift [∀ b, Finite (ι b)] (p : DPairing ι) (e : DEmb ι κ) : DPairing κ :=
  letI := fun b => Fintype.ofFinite (ι b)
  (e false).M ℝ * p * ((e true).M ℝ)ᵀ

lemma lift_eq [inst : ∀ b, Fintype (ι b)] (p : DPairing ι) (e : DEmb ι κ) :
    p.lift e = (e false).M ℝ * p * ((e true).M ℝ)ᵀ := by
  dsimp only [lift]
  congr <;> exact Subsingleton.elim ..

variable [∀ b, Finite (ι b)]

lemma lift_lift [∀ b, Finite (κ b)] (p : DPairing ι) (d : DEmb ι κ) (e : DEmb κ σ) :
    (p.lift d).lift e = p.lift (e.comp d) := by
  let := fun b => Fintype.ofFinite (ι b)
  let := fun b => Fintype.ofFinite (κ b)
  simp [lift_eq, QEmb.M_comp, Matrix.mul_assoc]

lemma lift_add (p q : DPairing ι) (e : DEmb ι κ) :
    (p+q).lift e = p.lift e + q.lift e := by
  let := fun b => Fintype.ofFinite (ι b)
  simp [lift_eq, Matrix.mul_add, Matrix.add_mul]

@[simp] lemma lift_zero (e : DEmb ι κ) : (0 : DPairing ι).lift e = 0 := by
  let := fun b => Fintype.ofFinite (ι b)
  simp [lift_eq]

@[simp] lemma lift_id (p : DPairing ι) : p.lift (.id ι) = p := by
  classical
  let := fun b => Fintype.ofFinite (ι b)
  simp [lift_eq, QEmb.M_id]

def pad (p : DPairing ι) (f : DInc ι κ) : DPairing κ := p.lift f.toEmb

lemma pad_eq_lift (p : DPairing ι) (f : DInc ι κ) : p.pad f = p.lift f.toEmb := rfl

@[simp] lemma pad_zero (f : DInc ι κ) : (0 : DPairing ι).pad f = 0 := lift_zero _

@[simp] lemma pad_refl (p : DPairing ι) : p.pad (.refl ι) = p := lift_id _

lemma pad_add (p q : DPairing ι) (f : DInc ι κ) :
    (p+q).pad f = p.pad f + q.pad f := lift_add ..

lemma pad_pad [∀ b, Finite (κ b)] (p : DPairing ι) (f : DInc ι κ) (g : DInc κ σ) :
    (p.pad f).pad g = p.pad (f.trans g) := by
  rw [pad, pad, lift_lift, pad, DInc.trans_toEmb]

@[simp] lemma pad_in (p : DPairing ι) (f : DInc ι κ) (i j) :
    p.pad f (f false i) (f true j) = p i j := by
  classical
  let := fun b => Fintype.ofFinite (ι b)
  simp [pad, lift_eq, Matrix.mul_apply, QEmb.M_pad_apply]

lemma pad_out_left (p : DPairing ι) (f : DInc ι κ)
    {i} (hi : i ∉ Set.range (f false)) (j) :
    p.pad f i j = 0 := by
  classical
  let := fun b => Fintype.ofFinite (ι b)
  have h (i') : i ≠ f false i' := fun he => hi ⟨i',he.symm⟩
  simp [pad, lift_eq, Matrix.mul_apply, QEmb.M_pad_apply, h]

lemma pad_out_right (p : DPairing ι) (f : DInc ι κ)
    (i) {j} (hj : j ∉ Set.range (f true)) :
    p.pad f i j = 0 := by
  classical
  let := fun b => Fintype.ofFinite (ι b)
  have h (j') : j ≠ f true j' := fun he => hj ⟨j',he.symm⟩
  simp [pad, lift_eq, Matrix.mul_apply, QEmb.M_pad_apply, h]

/-- Orthogonal sum. -/
def block (p : DPairing ι) (q : DPairing κ) : DPairing (DSum ι κ) :=
  fromBlocks p 0 0 q

lemma block_eq [∀ b, Finite (κ b)] (p : DPairing ι) (q : DPairing κ) :
    p.block q = p.pad .inl + q.pad .inr := by
  have hl (b) (i : ι b) : Sum.inl i ∉ Set.range ((DInc.inr : DInc κ (DSum ι κ)) b) := by
    simp [Set.mem_range]
  have hr (b) (i : κ b) : Sum.inr i ∉ Set.range ((DInc.inl : DInc ι (DSum ι κ)) b) := by
    simp [Set.mem_range]
  ext i j
  rw [Matrix.add_apply]
  cases i <;> cases j
  · rw [pad_out_left _ _ (hl _ _), add_zero]
    exact (pad_in ..).symm
  · rw [pad_out_left _ _ (hl _ _), add_zero, pad_out_right _ _ _ (hr _ _)]
    rfl
  · rw [pad_out_left _ _ (hr _ _), zero_add, pad_out_right _ _ _ (hl _ _)]
    rfl
  · rw [pad_out_left _ _ (hr _ _), zero_add]
    exact (pad_in ..).symm

end DPairing

namespace DIso

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]

def joinPair (s : DIso (DSum ι κ) σ) (p : DPairing ι) (q : DPairing κ) : DPairing σ :=
  p.lift s.left + q.lift s.right

lemma joinPair_eq (s : DIso (DSum ι κ) σ) (p : DPairing ι) (q : DPairing κ) :
    s.joinPair p q = (p.block q).lift s.toEmb := by
  rw [DPairing.block_eq, DPairing.lift_add, DPairing.pad, DPairing.pad,
    DPairing.lift_lift, DPairing.lift_lift]
  rfl

lemma id_joinPair (p : DPairing ι) (q : DPairing κ) :
    (id (DSum ι κ)).joinPair p q = p.block q := by
  rw [joinPair_eq, id_toEmb, DPairing.lift_id]

lemma comp_joinPair [∀ b, Finite (σ b)] {τ : Bool → Type}
    (e : DIso σ τ) (s : DIso (DSum ι κ) σ) (p : DPairing ι) (q : DPairing κ) :
    (e.comp s).joinPair p q = (s.joinPair p q).lift e.toEmb := by
  rw [joinPair_eq, joinPair_eq, DPairing.lift_lift, comp_toEmb]

end DIso

namespace DPairing

/-!
The following standard-pairing formulas are written with `DPure` for the
axes. They also apply when the individual axis sets are definitionally the
same (e.g. `DPair α α`, possibly distinct syntax for each pair). E.g. if
`s : DSplit ..`, use
`DPairing.joinPair_std (s false) (s true) hduality`.
This exploits that `lift`, `block`, `joinPair` ultimately only depend on
components throughout. -/

lemma block_std (α β : Type) :
    block (ι := DPure α) (κ := DPure β) (std α) (std β) = std (α ⊕ β) := by
  classical
  change fromBlocks (std α) 0 0 (std β) = std (α ⊕ β)
  ext i j
  cases i <;> cases j <;> simp [std_apply]

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

lemma lift_std (e d : QIso α β) (h : d = e.dual) :
    lift (std α) (DIso.toEmb (ι := DPure α) (κ := DPure β) (dpair e d)) = std β := by
  classical
  cases nonempty_fintype α
  subst d
  rw [lift_eq]
  change e.M ℝ * std α * (e.symm.M ℝ) = std β
  rw [std_eq, Matrix.mul_one, ← QEmb.M_comp, ← QIso.comp_toQEmb, QIso.comp_symm,
    QIso.id_toQEmb, QEmb.M_id, std_eq]

lemma joinPair_std (e d : QIso (α ⊕ β) γ) (h : d = e.dual) :
    DIso.joinPair (ι := DPure α) (κ := DPure β) (σ := DPure γ)
      (dpair e d) (std α) (std β) = std γ := by
  rw [DIso.joinPair_eq, block_std]
  exact lift_std e d h

end DPairing

end OAI.NumberTheory.BSD.C05
