module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd

/-!
# Global section-cell geometries

These are the addresses at which we evaluate integral projective matrices:
a word on the physical axes, a set of cuts (remembering multiplicity), and
an evaluation twist. No validity or support conditions yet.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

/-- Global geometry of a section cell. -/
@[ext] structure TCell where
  w : Wrd ℝ
  ps : Multiset (Cut (TT ℝ))
  d : TT ℝ

namespace TCell

instance : Inhabited TCell := ⟨⟨1, 0, 0⟩⟩

variable (x : TCell)

/-- Change the evaluation twist. -/
@[instance_reducible] def shift (e : TT ℝ) : TCell :=
  { x with d := x.d + e }

/-- Impose one more cut. -/
@[instance_reducible] def cut (p : Cut (TT ℝ)) : TCell :=
  { x with ps := p ::ₘ x.ps }

variable (e : TT ℝ) (p : Cut (TT ℝ))

@[simp] lemma shift_w : (x.shift e).w = x.w := rfl
@[simp] lemma shift_ps : (x.shift e).ps = x.ps := rfl
@[simp] lemma shift_d : (x.shift e).d = x.d + e := rfl

@[simp] lemma cut_w : (x.cut p).w = x.w := rfl
@[simp] lemma cut_ps : (x.cut p).ps = p ::ₘ x.ps := rfl
@[simp] lemma cut_d : (x.cut p).d = x.d := rfl

@[simp] lemma shift_zero : x.shift 0 = x :=
  TCell.ext rfl rfl (add_zero _)

@[simp] lemma shift_shift (f : TT ℝ) :
    (x.shift e).shift f = x.shift (e + f) :=
  TCell.ext rfl rfl (add_assoc ..)

lemma cut_shift : (x.cut p).shift e = (x.shift e).cut p := rfl


lemma cut_cut (q : Cut (TT ℝ)) :
    (x.cut p).cut q = (x.cut q).cut p :=
  TCell.ext rfl (Multiset.cons_swap ..) rfl

/-- Fits in `s`, relative to a passive reference pole `r`. -/
structure Fits (r : Pole) (s : Set ℝ) : Prop where
  w : x.w.axes ⊆ s
  ps : ∀ p ∈ x.ps, p.val.live 0 ⊆ s
  d : x.d.live r ⊆ s

namespace Fits
variable {x e p} {r : Pole} {s t : Set ℝ}

lemma mono (h : x.Fits r s) (hst : s ⊆ t) : x.Fits r t :=
  ⟨h.w.trans hst, fun p hp => (h.ps p hp).trans hst, h.d.trans hst⟩

@[simp] lemma cut_iff :
    (x.cut p).Fits r s ↔ x.Fits r s ∧ p.val.live 0 ⊆ s := by
  constructor
  · intro h
    exact ⟨⟨h.w, fun q hq => h.ps q (by simp [hq]), h.d⟩, h.ps p (by simp)⟩
  · rintro ⟨h, hp⟩
    refine ⟨h.w, ?_, h.d⟩
    simpa using And.intro hp h.ps

end Fits
end TCell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
