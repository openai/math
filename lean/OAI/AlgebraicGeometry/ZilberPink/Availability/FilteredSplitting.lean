module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagSplit
public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixCost

/-!
# Costed filtered splitting

Monos and epis with bounded-cost *retraction*.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds
open FlagInterpolation

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
  [DecidableEq i] [DecidableEq j] [DecidableEq k]

def SplitMono (p : V → Prop) (F : Tape K i) (G : Tape K j) (f : Matrix j i K) : Prop :=
  ∃ r, Split F G f r ∧ MaxEntry p r

def SplitEpi (p : V → Prop) (F : Tape K i) (G : Tape K j) (f : Matrix j i K) : Prop :=
  ∃ r, Split G F r f ∧ MaxEntry p r

variable {p q : V → Prop} {F : Tape K i} {G : Tape K j} {H : Tape K k}
variable {f : Matrix j i K} {g : Matrix k j K}

namespace SplitMono

section
omit [DecidableEq j]

lemma maps (h : SplitMono p F G f) : Maps F G f := by
  obtain ⟨_,h,_⟩ := h
  exact h.maps

lemma pull_eq (h : SplitMono p F G f) : pull f G = F := by
  obtain ⟨_,h,_⟩ := h
  exact h.pull_eq

lemma relax (h : SplitMono p F G f) (m : BoundLE p q) : SplitMono q F G f := by
  obtain ⟨_,h,a⟩ := h
  exact ⟨_,h,a.relax m⟩

end

variable [Alcove p]

omit [DecidableEq k] in
lemma mul (hg : SplitMono p G H g) (hf : SplitMono p F G f) : SplitMono p F H (g*f) := by
  obtain ⟨_,hf,a⟩ := hf
  obtain ⟨_,hg,b⟩ := hg
  exact ⟨_,hg.comp hf,a.mul b⟩

lemma act (h : SplitMono p F G f)
    {X : GL i K} {Y : GL j K} (hx : Both p X) (hy : Both p Y)
    {w : Matrix j i K} (hw : w * X.val = Y.val * f) :
    SplitMono p (push X.val F) (push Y.val G) w := by
  obtain ⟨_,h,a⟩ := h
  exact ⟨_,h.act_left hw,(hx.val.mul a).mul hy.back⟩

end SplitMono

namespace SplitEpi

section
omit [DecidableEq i]

lemma maps (h : SplitEpi p F G f) : Maps F G f := by
  obtain ⟨_,h,_⟩ := h
  exact h.retract

lemma push_eq (h : SplitEpi p F G f) : push f F = G := by
  obtain ⟨_,h,_⟩ := h
  exact h.push_eq

lemma relax (h : SplitEpi p F G f) (m : BoundLE p q) : SplitEpi q F G f := by
  obtain ⟨_,h,a⟩ := h
  exact ⟨_,h,a.relax m⟩

end

variable [Alcove p]

omit [DecidableEq i] in
lemma mul (hg : SplitEpi p G H g) (hf : SplitEpi p F G f) : SplitEpi p F H (g*f) := by
  obtain ⟨_,hf,a⟩ := hf
  obtain ⟨_,hg,b⟩ := hg
  exact ⟨_,hf.comp hg,a.mul b⟩

lemma act (h : SplitEpi p F G f)
    {X : GL i K} {Y : GL j K} (hx : Both p X) (hy : Both p Y)
    {w : Matrix j i K} (hw : w * X.val = Y.val * f) :
    SplitEpi p (push X.val F) (push Y.val G) w := by
  obtain ⟨_,h,a⟩ := h
  exact ⟨_,h.act_right hw,(hx.val.mul a).mul hy.back⟩

end SplitEpi

end OAI.AlgebraicGeometry.ZilberPink.Availability
