module

public import OAI.NumberTheory.BSD.C12.Gram.Pool
public import OAI.NumberTheory.BSD.C12.Gram.Split
import OAI.NumberTheory.BSD.C12.BLex.BoxJoin

/-!
# The pool theorem

The score Gram formula follows from the box agreement lemma, by peeling
off one or two factors. For semistability, extend any box in the pool
by fresh axes realizing the same vectors, so the larger Gram matrix
witnesses the partner condition.
-/

namespace OAI.NumberTheory.BSD.BLex

section

open RankCircuits.EC (Geo)
open scoped InnerProductSpace

variable {E : Geo} {A : AC} [A.Tensor]
variable {V : Type} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {k : A.KLin Kalg} {P : Axis → Prop} {v : Axis → V}
variable {F : ∀ i, BLex (widthChart E {i}) A}
variable {s : Scope} {i j : Axis}

namespace Lines

omit [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem partners (hs : ∀ i ∈ s, P i)
    (fresh : ∀ i, P i → ∀ t : Scope, ∃ j ∉ t, P j ∧ v j = v i) :
    ∃ t : Scope, Disjoint s t ∧ (∀ i ∈ t, P i) ∧ (∀ i ∈ s, ∃ j ∈ t, v j = v i) := by
  choose f hd ht hv using fun i : s => fresh i (hs i i.property) s
  refine ⟨s.attach.image f, Finset.disjoint_right.mpr ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    exact hd i
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    exact ht i
  · exact fun i hi => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach ..), hv ⟨i,hi⟩⟩

end Lines

open AG

variable [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI]

namespace Lines

variable (h : Lines k P F v) (hs : ∀ i ∈ s, P i)
include h hs

theorem pool_can : CanBox k s (fun i : s => F i.val) :=
  (FParts.singletons s).canBBox k fun i => (h.line i (hs i i.property)).linear

variable [A.Ntensor]

theorem pool_line : (pool k F s).IsLine k :=
  IsLine.boxes (fun i => h.line i (hs i i.property)) (.singletons s)

variable [stage.GradeAPI] [ScoreAPI]

/-- On a sub-block, the pool agrees with any such box. -/
theorem agree_block {t : Scope} (sub : t ⊆ s)
    {H : BLex (widthChart E t) A} (l : H.IsLine k)
    (y : IsBox (fun i : t => F i.val) H) :
    (pool k F s).Agree H t := by
  have p := FParts₂.sdiff sub
  have hr := fun i hi => hs i (p.right hi)
  have lr := h.pool_line hr
  let x := (h.pool_can hs).isBox.joinUnary p y (h.pool_can hr).isBox
    l.linear lr.linear (h.pool_line hs).linear
  exact x.agree_line_left p l lr

theorem pool_row (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
    (pool k F s).pair i.row j.row = ⟪v i, v j⟫_ℝ := by
  have hi' := Finset.mem_singleton_self i
  have si := Finset.singleton_subset_iff.mpr hi
  have li := h.line i (hs i hi)
  by_cases e : i = j
  · subst j
    rw [(h.agree_block hs si li (.boxOneUnary F i)).row hi' hi']
    exact h.self i (hs i hi)
  · let t : Scope := {i} ∪ {j}
    have p : FParts₂ {i} {j} t := .of_disjoint (by simpa using e)
    have sub : t ⊆ s := Finset.union_subset si (Finset.singleton_subset_iff.mpr hj)
    have lj := h.line j (hs j hj)
    let x := (li.canBox lj p).isBox
    let y := x.fuse p.sumEquiv (fun i : t => F i.val)
      (.boxOneUnary F i) (.boxOneUnary F j) (.singletons _) (.singletons _)
    have a := h.agree_block hs sub (li.box lj p) y
    rw [a.row (p.left hi') (p.right (Finset.mem_singleton_self j))]
    exact h.pair i j (hs i hi) (hs j hj) e

theorem pool_diff (hi : i ∈ s) (hj : j ∈ s) (e : v j = v i) :
    (pool k F s).score (FMat.outer (i.row - j.row)) = 0 := by
  rw [← pair_self, _root_.map_sub (pool k F s).pair, LinearMap.sub_apply,
    _root_.map_sub, _root_.map_sub,
    h.pool_row hs i hi i hi, h.pool_row hs i hi j hj,
    h.pool_row hs j hj i hi, h.pool_row hs j hj j hj, e, sub_self]

theorem pool_product [stage.SetupAPI] [Curve.CubeAPI] : Product k P F v s where
  line := h.pool_line hs
  row := h.pool_row hs
  semi fresh W hw := by
    rw [← score_eq_gram v (fun i hi => (h.domain i (hs i hi)).2) (h.pool_row hs) hw.2]
    obtain ⟨t, hd, ht, partner⟩ := partners hs fresh
    have p := FParts₂.of_disjoint hd
    have hu (i) (hi : i ∈ s ∪ t) := ((p.mem i).mp hi).elim (hs i) (ht i)
    let x := (h.pool_can hu).isBox.joinUnary p (h.pool_can hs).isBox (h.pool_can ht).isBox
      (h.pool_line hs).linear (h.pool_line ht).linear (h.pool_line hu).linear
    refine x.semi_of_partner p (h.pool_line hs) (h.pool_line ht)
      (fun i hi => (h.domain i (hs i hi)).1) ?_ hw
    intro i hi
    obtain ⟨j, hj, e⟩ := partner i hi
    have ci := (h.domain i (hs i hi)).2
    have hj' := h.domain j (ht j hj)
    exact ⟨j.row, .axis hj (hj'.2.trans ci.symm) hj'.1,
      h.pool_diff hu (p.left hi) (p.right hj) e⟩

end Lines

end

open AG
variable [_root_.OAI.NumberTheory.BSD.LexMod.XPAPI]
  [_root_.OAI.NumberTheory.BSD.LexMod.XPStageAPI] [_root_.OAI.NumberTheory.BSD.LexCogenAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.BLex.ScoreAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.SetupAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.CubeAPI]

public theorem poolAPI : PoolAPI :=
  ⟨fun h _ hs => Lines.pool_product h hs⟩

end OAI.NumberTheory.BSD.BLex
