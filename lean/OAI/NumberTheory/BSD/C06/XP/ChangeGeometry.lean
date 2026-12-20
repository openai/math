module

public import OAI.NumberTheory.BSD.C06.XP.Split
public import OAI.NumberTheory.BSD.C06.XP.Affine
public import OAI.NumberTheory.BSD.C06.Lex.WidthChange
import OAI.NumberTheory.BSD.AG.Stage.SubCoord

/-!
# Compatibility with projections for blockwise substitutions
-/

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.WidthAffine
open LexMod
open AG
open RankCircuits.EC (Geo)

variable (E : Geo)

private theorem boxProj_sub {s s' t t' : Scope} {c : WidthAffine s s'} {d : WidthAffine t t'}
    (hs : s ⊆ t) (h : ∀ i ∈ s, ∀ j, d.A i j = c.A i j) :
    (boxProj E t s).comp (d.sub E) = (c.sub E).comp (boxProj E t' s') := by
  unfold boxProj sub
  rw [stage.resize_comp_sub_of_subset hs, stage.sub_comp_resize c.subst.toAGSubst c.shape.2]
  exact stage.sub_congr fun i hi j _ => h i hi j

namespace IsSum
variable {ι : Type} [Fintype ι] {s s' : ι → Scope} {t t' : Scope}
variable {c : ∀ i, WidthAffine (s i) (s' i)} {d : WidthAffine t t'}
variable (a : WidthAffine.IsSum c d)
include a

theorem boxProj_sub (i : ι) :
    (boxProj E t (s i)).comp (d.sub E) = ((c i).sub E).comp (boxProj E t' (s' i)) :=
  WidthAffine.boxProj_sub E (a.src.sub i) fun _ hx y => by
    rw [a.A]
    exact a.src.sumRows_apply (fun i => (c i).shape.1) hx y

theorem wt_of_eq {W : ι → Width} {V : Width}
    (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i) :
    d.wt V = ∑ i, (c i).wt (W i) :=
  hv.symm ▸ a.wt hW

variable [stage.GradeAPI]

theorem line_eq :
    d.line E = ∑ i, ((c i).line E).pull (boxProj E t' (s' i)) := by
  simpa only [GoodWidthIn.tagLine_eq d.valid, fun i => GoodWidthIn.tagLine_eq (E := E) (c i).valid] using
    XP.tagLine_eq (E := E) a.tgt (fun i => (c i).T) d.T (fun i => (c i).valid) a.T

theorem bareLine_eq {W : ι → Width} {V : Width}
    (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i) :
    d.bareLine E V = ∑ i, ((c i).bareLine E (W i)).pull (boxProj E t' (s' i)) := by
  unfold bareLine
  rw [a.line_eq, XP.tagLine_eq a.src W V hW hv, Line.sum_pull, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Line.add_pull, ← Line.pull_comp, a.boxProj_sub, Line.pull_comp]

end IsSum

namespace IsAdd
variable {s₁ s₁' : Scope} {s₂ s₂' : Scope} {t t' : Scope}
variable {c₁ : WidthAffine s₁ s₁'} {c₂ : WidthAffine s₂ s₂'} {d : WidthAffine t t'}
variable (a : WidthAffine.IsAdd c₁ c₂ d)
include a

theorem boxProj_sub_left :
    (boxProj E t s₁).comp (d.sub E) = (c₁.sub E).comp (boxProj E t' s₁') :=
  WidthAffine.boxProj_sub E a.src.left fun _ hx y => by
    rw [a.A, FMat.add_apply, c₂.shape.1 (Finset.disjoint_left.mp a.src.disj hx), add_zero]

theorem boxProj_sub_right :
    (boxProj E t s₂).comp (d.sub E) = (c₂.sub E).comp (boxProj E t' s₂') :=
  WidthAffine.boxProj_sub E a.src.right fun _ hx y => by
    rw [a.A, FMat.add_apply, c₁.shape.1 (Finset.disjoint_right.mp a.src.disj hx), zero_add]

theorem wt_of_eq {W₁ : Width} {W₂ : Width} {V : Width}
    (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂) :
    d.wt V = c₁.wt W₁ + c₂.wt W₂ :=
  hv.symm ▸ a.wt hW₁ hW₂

variable [stage.GradeAPI]

theorem line_eq :
    d.line E = (c₁.line E).pull (boxProj E t' s₁') + (c₂.line E).pull (boxProj E t' s₂') := by
  simpa only [GoodWidthIn.tagLine_eq d.valid, c₁.valid.tagLine_eq, c₂.valid.tagLine_eq] using
    XP₂.tagLine_eq (E := E) a.tgt c₁.T c₂.T d.T c₁.valid c₂.valid a.T

theorem bareLine_eq {W₁ : Width} {W₂ : Width} {V : Width}
    (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂) :
    d.bareLine E V = (c₁.bareLine E W₁).pull (boxProj E t' s₁') + (c₂.bareLine E W₂).pull (boxProj E t' s₂') := by
  unfold bareLine
  rw [a.line_eq, XP₂.tagLine_eq a.src W₁ W₂ V hW₁ hW₂ hv, Line.add_pull, add_add_add_comm]
  simp only [Line.add_pull, ← Line.pull_comp, a.boxProj_sub_left, a.boxProj_sub_right]

end IsAdd

end OAI.NumberTheory.BSD.WidthAffine
