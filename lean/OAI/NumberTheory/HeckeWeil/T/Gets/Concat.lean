module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Mono

/-!
# Branch tests
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R X : Type} [Field K] [Finite R] [Finite X]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R} {c : ℝ}
variable {V : View Site X} {u : X → ℝ}

namespace Ctx

/-- Optional residual column, with none marking active slot. -/
def hole (s : Finset Plane) (g : Gen K R) (hg : g.In s) : Gen K R where
  X := Option g.X
  view := opt s g.view
  sep := opt_sep hg
  s x := x.elim 0 g.s
  hs := opt_score hg g.hs
  T := Matrix.of fun j x => x.elim 0 (g.T j)

omit [Finite R] in
lemma holeIn (hg : g.In s) : (hole s g hg).In s := by
  rintro a ⟨x, y, k⟩
  by_contra h; exact k (opt_rel.mpr fun ha => (h ha).elim)

/-- Operator in active slot. -/
def slot {Y : Type} (A : Matrix X R K) : Matrix (X × Option (Option Y)) R K :=
  Matrix.of fun i j => if i.2 = some none then A i.1 j else 0

/-- Split test of binary concatenation at one summand. -/
def splitTest (P : Price Site C) (r : ℝ) (s t : Finset Plane)
    (V : View Site X) u A B (a : ℝ) (g h : Gen K R) (hh : h.In s) :=
  test P r s (vw r t V (hole s h hh)) (wgt u (hole s h hh) a)
    (slot A) (arr A B (hole s h hh)) g 0

lemma split (P : Price Site C) (r : ℝ) (ht : s ⊆ t)
    (hv : V.Separates) (u : X → ℝ) (A : Matrix X R K) B (a : ℝ) {k : Gen K R}
    (hk : k.In s) (hg : g.In s) (hh : h.In s)
    (e : g.X ⊕ h.X → k.X) (cover : Function.Surjective e)
    (relL : ∀ b x y, k.view.rel b (e (.inl x)) (e (.inl y)) ↔ g.view.rel b x y)
    (relR : ∀ b x y, k.view.rel b (e (.inr x)) (e (.inr y)) ↔ h.view.rel b x y)
    (cross : ∀ b ∈ live s, ∀ x y, ¬ k.view.rel b (e (.inl x)) (e (.inr y)))
    (eqw : ∀ x, k.s (e x) = Sum.elim g.s h.s x)
    (get : ∀ j x, k.T j (e x) = Sum.elim (g.T j) (h.T j) x) :
    test P r t V u A B k a = splitTest P r s t V u A B a g h hh := by
  let L := hole s h hh
  have hL : L.In t := (holeIn hh).mono ht
  let D := Option (g.X ⊕ h.X)
  let f : g.X ⊕ h.X → L.X := Sum.elim (fun _ => none) some
  let l (x : D) := x.elim none (Sum.elim some (fun _ => none))
  have cross' (b x y) : k.view.rel b (e (.inl x)) (e (.inr y)) ↔ b ∉ live s :=
    ⟨fun r hb => cross b hb x y r, fun hb => by_contra fun n => hb (hk ⟨_, _, n⟩)⟩
  have cross'' (b x y) : k.view.rel b (e (.inr y)) (e (.inl x)) ↔ b ∉ live s :=
    (Iff.intro k.view.symm k.view.symm).trans (cross' ..)
  have rel (b) (x y : D) :
      (opt t k.view).rel b (x.map e) (y.map e) ↔
        (opt t L.view).rel b (x.map f) (y.map f) ∧ (opt s g.view).rel b (l x) (l y) := by
    cases x <;> cases y
    · simp [l]
    · rw [opt_rel, opt_rel, opt_rel]
      change (b ∉ live t) ↔ (b ∉ live t) ∧ _
      exact (and_iff_left_of_imp fun n hb => (n (live_mono ht hb)).elim).symm
    · rw [opt_rel, opt_rel, opt_rel]
      change (b ∉ live t) ↔ (b ∉ live t) ∧ _
      exact (and_iff_left_of_imp fun n hb => (n (live_mono ht hb)).elim).symm
    · rw [Option.map_some, Option.map_some, Option.map_some, Option.map_some,
        some_rel (hk.mono ht), some_rel hL]
      rename_i x y
      cases x <;> cases y
      · simp [relL, l, f, some_rel hg]
      · simp [cross', l, f, L, hole, opt_rel, opRel]
      · simp [cross'', l, f, L, hole, opt_rel, opRel]
      · simp [relR, l, f, L, hole, some_rel hh]
  rw [splitTest, test_eq, test_eq]
  refine P.sc_match_sep (sep hv (hk.mono ht) _) (sep (sep hv hL _) hg _)
    (fun i : X × D => (i.1, i.2.map e)) (fun i => ((i.1, i.2.map f), l i.2))
    (by simp [vw, rel, forall_and, and_assoc, L]) ?_ ?_ ?_ ?_
  · rintro ⟨_, _ | z⟩ _
    · exact ⟨(_, none), rfl⟩
    obtain ⟨z, rfl⟩ := cover z
    exact ⟨(_, some z), rfl⟩
  · rintro ⟨⟨_, _ | (_ | x)⟩, _ | y⟩ hz
    · exact ⟨(_, none), rfl⟩
    · simp [hole, arr, slot] at hz
    · simp [hole, arr] at hz
    · exact ⟨(_, some (.inl y)), rfl⟩
    · exact ⟨(_, some (.inr x)), rfl⟩
    · simp [hole, arr, slot] at hz
  · rintro ⟨_, _ | (_ | _)⟩ <;> simp [wgt, D, f, l, L, hole, eqw]
    ring
  · rintro ⟨_, _ | (_ | _)⟩ <;> simp [arr, D, f, l, L, hole, get, slot]

lemma split_le (p : Gets C r s 0 g h) (P : Price Site C) (ht : s ⊆ t)
    (hv : V.Separates) (hu : V.Score u) A B a
    {k l : Gen K R} (hk : k.In s) (hl : l.In s) (e : k = l) :
    splitTest P r s t V u A B a g k hk ≤ splitTest P r s t V u A B a h l hl := by
  subst l
  have j := (holeIn hk).mono ht
  have z := p.bound P (sep hv j r) (hwgt hu j r a)
  rw [splitTest, splitTest]
  simpa only [sub_zero] using z (slot A) (arr A B (hole s k hk)) le_rfl 0

variable {I : Type} [Finite I]

omit [Finite R] in
lemma hasConcat {g : I → Gen K R} (hg : ∀ i, (g i).In s) {a} (ha : a ∈ live s) :
    (concat s g).view.Has a Sigma.fst :=
  sumView_has g (by rw [tags_eq hg]; exact ha)

lemma split_concat {g : I → Gen K R} (hg : ∀ i, (g i).In s) (i : I)
    (P : Price Site C) (r : ℝ) (ht : s ⊆ t)
    (hv : V.Separates) u A B a :
    test P r t V u A B (concat s g) a =
    splitTest P r s t V u A B a (g i)
      (concat s (fun j : {j // j ≠ i} => g j)) (in_concat (fun j => hg j) le_rfl) := by
  let h := fun j : {j // j ≠ i} => g j
  have hh (j) : (h j).In s := hg _
  refine split P r ht hv u A B a (k := concat s g) (in_concat hg le_rfl)
    (hg i) (in_concat hh le_rfl)
    (Sum.elim (fun x => ⟨i, x⟩) (fun y => ⟨y.1.1, y.2⟩))
    ?_ (fun _ _ _ => rel_sumView ..) ?_ ?_ (by rintro (_ | _) <;> rfl)
    (by rintro _ (_ | _) <;> rfl)
  · rintro ⟨j, x⟩
    by_cases e : j = i
    · subst j; exact ⟨.inl x, rfl⟩
    · exact ⟨.inr ⟨⟨j, e⟩, x⟩, rfl⟩
  · rintro a ⟨j, x⟩ ⟨k, y⟩
    by_cases e : j = k
    · subst k; exact (rel_sumView ..).trans (rel_sumView s h a j x y).symm
    by_cases ha : a ∈ live s
    · exact iff_of_false (fun r => e (Subtype.ext (hasConcat hg ha r)))
        (fun r => e (hasConcat hh ha r))
    · exact iff_of_true (by_contra fun z => ha (in_concat hg le_rfl ⟨_, _, z⟩))
        (by_contra fun z => ha (in_concat hh le_rfl ⟨_, _, z⟩))
  · rintro a ha x ⟨j, y⟩ r
    exact j.property (hasConcat hg ha r).symm

end Ctx

open Ctx

namespace Gets

variable {I : Type} [Finite I]

lemma k_change {g h : I → Gen K R} (hg : ∀ i, (g i).In s) (hh : ∀ i, (h i).In s) (i : I)
    (p : Gets C r s 0 (g i) (h i)) (e : ∀ j, j ≠ i → g j = h j) :
    Gets C r s 0 (concat s g) (concat s h) := by
  refine ⟨in_concat hg le_rfl, in_concat hh le_rfl, ?_⟩
  intro P X _ V u hv hu A B t ht a
  rw [sub_zero, split_concat hg i P r ht hv, split_concat hh i P r ht hv]
  exact split_le p P ht hv hu _ _ _ _ _ (congrArg _ (funext fun j => e j j.property))

lemma k_concat0 {g h : I → Gen K R} (p : ∀ i, Gets C r s 0 (g i) (h i)) :
    Gets C r s 0 (concat s g) (concat s h) := by
  let f (u : Finset I) i := if i ∈ u then g i else h i
  have hf (u i) : (f u i).In s := by
    unfold f; split
    · exact (p i).outIn
    · exact (p i).inIn
  have z (u) : Gets C r s 0 (concat s (f u)) (concat s (f ∅)) := by
    induction u using Finset.induction_on with
    | empty => exact k_refl (in_concat (hf _) le_rfl)
    | insert i u hi ih =>
        refine (k_change (hf _) (hf _) i ?_ ?_).k_then ih
        · simpa [f, hi] using p i
        · intro j hj; simp [f, hj]
  let := Fintype.ofFinite I
  simpa [f] using z Finset.univ

lemma k_pay (p : Gets C r s c g h) : Gets C r s 0 g (h.shift c) := by
  refine ⟨p.outIn, p.inIn.shift c, ?_⟩
  intro P X _ V u hv hu A B t ht a
  rw [test_shift]
  simpa [add_comm c a] using p.bound P hv hu A B ht (c + a)

lemma k_paid (hh : h.In s) (c : ℝ) : Gets C r s c (h.shift c) h := by
  refine ⟨hh.shift c, hh, ?_⟩
  intro P X _ V u hv hu A B t ht a
  rw [test_shift, add_comm c, sub_add_cancel]

lemma k_concat {g h : I → Gen K R} (p : ∀ i, Gets C r s c (g i) (h i)) :
    Gets C r s c (concat s g) (concat s h) :=
  (k_concat0 fun i => (p i).k_pay).k_then
    (k_paid (in_concat (fun i => (p i).inIn) le_rfl) c)

lemma k_of_branch {g : I → Gen K R} (p : ∀ i, (g i).In s) (i : I) (ht : t ⊆ s) :
    Gets C r s 0 (g i) (concat t g) := by
  refine k_piece1 (p i) (in_concat p ht) id (fun x => ⟨i, x⟩)
    (fun _ _ _ => (rel_sumView ..).symm) (fun _ _ _ => le_of_eq (add_zero _).symm)
    (fun _ _ => rfl) (fun _ x _ => ⟨x, rfl⟩) ?_
  rintro _ ⟨j, x⟩ _ k
  obtain ⟨_, e⟩ := k 0
  have : j = i := sumView_has g (.inl rfl) e
  subst j; exact ⟨x, rfl⟩

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T
