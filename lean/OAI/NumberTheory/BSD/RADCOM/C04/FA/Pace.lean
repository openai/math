module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Context
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Filter
open scoped Topology

/-- A padded width (identity baseline). -/
abbrev Width := HMat ℕ × ℝ

/-- An allowed padded width. -/
def Allowed (X : Width) : Prop := X.1.EntriesIn qRat

/-- Allowed step. -/
def AllowedStep (P : GoodSet) (e : TI) : Prop :=
  ∃ s, TI.Legal (· ∈ P) s e

/-- Arrow between padded widths. -/
structure Edge (P : GoodSet) (X Y : Width) (e : TI) : Prop where
  src : Allowed X
  tgt : Allowed Y
  step : AllowedStep P e
  add_wt : X + TI.wt e = Y

/-- A key (index and copy number). -/
abbrev Key := TI × ℕ

structure Plan where
  t : Triple
  keys : Width → Finset Key
  nonempty (X) : (keys X).Nonempty

namespace Plan

/-- Finite type of summands. -/
abbrev Slots (b : Plan) (X : Width) := {k // k ∈ b.keys X}

/-- Index of each summand. -/
def idx (b : Plan) (X : Width) (j : b.Slots X) : TI := j.val.1

/-- Plan works at this padded width. -/
def Fits (b : Plan) (P : GoodSet) (X : Width) : Prop :=
  ∀ k ∈ b.keys X, TI.Legal (· ∈ P) b.t.axes k.1 ∧
    b.t.A k.1 = HMat.diagId b.t.axes + X.1 ∧ b.t.w k.1 = X.2

/-- Plan matches across this arrow. -/
def Covers (b : Plan) (X Y : Width) (e : TI) : Prop :=
  ∀ k ∈ b.keys X, (k.1 - e, k.2) ∈ b.keys Y

open Classical in
/-- Shift summands along arrow. -/
def shift (b : Plan) (X Y : Width) (e : TI) (k : b.Slots X) : b.Slots Y :=
  if h : _ then ⟨(k.val.1 - e, k.val.2), h⟩
  else ⟨_, (b.nonempty Y).choose_spec⟩

variable {b : Plan} {X Y Z : Width} {e f : TI}

lemma Covers.shift_val (h : b.Covers X Y e) (k) :
    (b.shift X Y e k).val = (k.val.1 - e, k.val.2) := by
  rw [shift, dite_eq_left (h _ k.2)]

lemma Covers.idx_shift (h : b.Covers X Y e) (k) :
    b.idx Y (b.shift X Y e k) + e = b.idx X k := by
  simp only [idx, h.shift_val, sub_add_cancel]

lemma Covers.shift_injective (h : b.Covers X Y e) :
    Function.Injective (b.shift X Y e) := by
  intro k l hkl
  apply Subtype.ext
  have := congrArg Subtype.val hkl
  rwa [h.shift_val, h.shift_val, Prod.mk.injEq, sub_left_inj, ← Prod.ext_iff] at this

lemma Covers.add (h : b.Covers X Y e) (h' : b.Covers Y Z f) :
    b.Covers X Z (e + f) := by
  intro k hk
  rw [sub_add_eq_sub_sub]
  exact h' _ (h _ hk)

lemma Covers.shift_add (h : b.Covers X Y e) (h' : b.Covers Y Z f) :
    b.shift X Z (e + f) = b.shift Y Z f ∘ b.shift X Y e := by
  funext k
  apply Subtype.ext
  rw [Function.comp_apply, (h.add h').shift_val, h'.shift_val, h.shift_val, sub_add_eq_sub_sub]

lemma shift_zero (b : Plan) (X) : b.shift X X 0 = id := by
  have h : b.Covers X X 0 := by intro k hk; simpa
  funext k
  apply Subtype.ext
  rw [h.shift_val, sub_zero]
  rfl

variable {P : GoodSet}

lemma Fits.legal (h : b.Fits P X) (j) :
    TI.Legal (· ∈ P) b.t.axes (b.idx X j) := (h _ j.2).1

lemma Fits.A (h : b.Fits P X) (j) :
    b.t.A (b.idx X j) = HMat.diagId b.t.axes + X.1 := (h _ j.2).2.1

lemma Fits.w (h : b.Fits P X) (j) :
    b.t.w (b.idx X j) = X.2 := (h _ j.2).2.2

end Plan

/-- Exhaustion properties. -/
structure Pace (P : GoodSet) (U : Ultrafilter Plan) : Prop where
  axes (s : Finset ℕ) : ∀ᶠ b : Plan in U, s ⊆ b.t.axes
  fits {X} : Allowed X → ∀ᶠ b : Plan in U, b.Fits P X
  covers {X Y e} : Edge P X Y e → ∀ᶠ b : Plan in U, b.Covers X Y e
  volume {X} : Allowed X →
    Tendsto (fun b : Plan => ((b.keys X).card : ℝ) * b.t.scale) U (𝓝 1)

class Pacer : Prop where
  pace (P : GoodSet) : ∃ U : Ultrafilter Plan, FreeUl U ∧ Pace P U

end OAI.NumberTheory.BSD.RADCOM.C04.FA
