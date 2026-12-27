module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Cert
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Axis splits and basic shelf lemma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat

namespace Seg

/-- X partitioned into A (first) and B (second). -/
structure Chop (X A B : Seg) : Prop where
  pre : A.Pre X
  suf : B.Suf X
  mid : A.hi = B.lo

variable {X A B : Seg}

lemma Chop.width (h : X.Chop A B) : X.w = A.w + B.w := by
  unfold w
  rw [h.pre.1, h.suf.2, h.mid]
  ring

lemma chop_at {z : ℝ} (lo : X.lo ≤ z) (hi : z ≤ X.hi) :
    ∃ A B, X.Chop A B ∧ A.hi = z :=
  ⟨⟨X.lo, z, lo⟩, ⟨z, X.hi, hi⟩, ⟨⟨rfl, hi⟩, ⟨lo, rfl⟩, rfl⟩, rfl⟩

lemma Pre.chop (h : A.Pre X) : ∃ B, X.Chop A B :=
  ⟨⟨A.hi, X.hi, h.2⟩, h, ⟨h.1.ge.trans A.le, rfl⟩, rfl⟩

lemma Suf.chop (h : B.Suf X) : ∃ A, X.Chop A B :=
  ⟨⟨X.lo, B.lo, h.1⟩, ⟨rfl, B.le.trans h.2.le⟩, h, rfl⟩

lemma chop_half (X : Seg) : ∃ A B, X.Chop A B ∧ A.w = X.w / 2 ∧ B.w = X.w / 2 := by
  have := X.le
  obtain ⟨A, B, h, k⟩ := chop_at (X := X) (z := (X.lo + X.hi) / 2)
    (by linarith) (by linarith)
  refine ⟨A, B, h, ?_, ?_⟩
  · rw [w, w, h.pre.1, k]
    ring
  · rw [w, w, h.suf.2, ← h.mid, k]
    ring

lemma nonpos_of_sq (f : Seg → ℝ) (C : ℝ)
    (add : ∀ {Y A B : Seg}, Y.In X → Y.Chop A B → f Y ≤ f A + f B)
    (small : ∀ {Y : Seg}, Y.In X → f Y ≤ C * Y.w ^ 2) : f X ≤ 0 := by
  have bounds (n : ℕ) : ∀ Y : Seg, Y.In X → f Y ≤ (C * Y.w ^ 2) * (1 / 2) ^ n := by
    induction n with
    | zero => intro Y h; simpa using small h
    | succ n ih =>
      intro Y h
      obtain ⟨A, B, c, a, b⟩ := chop_half Y
      refine (add h c).trans ((add_le_add (ih A (c.pre.inside.trans h))
        (ih B (c.suf.inside.trans h))).trans ?_)
      rw [a, b, pow_succ (1 / 2 : ℝ)]
      exact le_of_eq (by ring)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).const_mul (C * X.w ^ 2)
  rw [mul_zero] at h
  exact ge_of_tendsto' h (fun n => bounds n X (.refl _))

end Seg

namespace Quad

lemma inX {X Y : Seg} (Z : Seg) (h : X.In Y) : (mk X Z).In ⟨Y, Z⟩ := ⟨h, .refl _⟩
lemma inY {X Y : Seg} (Z : Seg) (h : X.In Y) : (mk Z X).In ⟨Z, Y⟩ := ⟨.refl _, h⟩

end Quad

variable {C : Type*} [Category* C] [Abelian C] [Length C]

namespace WSys

/-- Local version of exactness. -/
structure Normal (W : WSys C) (d : ℝ) (R : Quad) : Prop where
  nonneg : 0 ≤ d
  length' {S : Quad} : S.In R → len (W.obj S) = d * S.x.w * S.y.w
  pre' {S T : Quad} : S.In R → ∀ h : T.Pre S, Epi (W.arr h.le)
  suf' {S T : Quad} : S.In R → ∀ h : T.Suf S, Mono (W.arr h.le)

variable {W : WSys C} {d r : ℝ} {R S T : Quad}

lemma Exact.normal (e : W.Exact d) (R : Quad) : W.Normal d R :=
  ⟨e.nonneg, fun _ => e.length _, fun _ => e.pre, fun _ => e.suf⟩

namespace Normal

lemma mono (e : W.Normal d R) (h : S.In R) : W.Normal d S :=
  ⟨e.nonneg, fun k => e.length' (k.trans h),
    fun k => e.pre' (k.trans h), fun k => e.suf' (k.trans h)⟩

lemma length (e : W.Normal d R) : len (W.obj R) = d * R.x.w * R.y.w :=
  e.length' (.refl _)

lemma pre (e : W.Normal d R) (h : S.Pre R) : Epi (W.arr h.le) := e.pre' (.refl _) h
lemma suf (e : W.Normal d R) (h : S.Suf R) : Mono (W.arr h.le) := e.suf' (.refl _) h

lemma swap (e : W.Normal d R) : W.swap.Normal d R.swap where
  nonneg := e.nonneg
  length' h := by rw [swap_obj, e.length' h.swap, Quad.swap_x, Quad.swap_y, mul_right_comm]
  pre' h k := e.pre' h.swap k.swap
  suf' h k := e.suf' h.swap k.swap

lemma zero (e : W.Normal d R) (i : S.In R) (h : T ≤ S)
    (gap : T.x.hi ≤ S.x.lo) : W.arr h = 0 := by
  let P : Quad := ⟨⟨S.x.lo, S.x.lo, le_rfl⟩, S.y⟩
  have k : P ≤ S := ⟨⟨le_rfl, S.x.le⟩, le_rfl⟩
  have l : T ≤ P := ⟨⟨h.1.1, gap⟩, h.2⟩
  have w : P.x.w = 0 := sub_self _
  have z : IsZero (W.obj P) :=
    len_eq_zero.mp (by
      have : P.In R := ⟨⟨i.1.1, S.x.le.trans i.1.2⟩, i.2⟩
      rw [e.length' this, w, mul_zero, zero_mul])
  rw [← W.arr_comp k l, z.eq_of_tgt (W.arr k) 0, zero_comp]

variable {X Y A B : Seg}

lemma chopX (e : W.Normal d ⟨X, Y⟩) (c : X.Chop A B) :
    imageSubobject (W.arr (Quad.sufX Y c.suf).le) =
    kernelSubobject (W.arr (Quad.preX Y c.pre).le) := by
  have h := Quad.sufX Y c.suf
  have k := Quad.preX Y c.pre
  have := e.pre k
  have := e.suf h
  apply eq_of_cost_le
  · rw [Subobject.image_le_kernel_iff, W.arr_comp]
    exact e.zero h.inside _ c.mid.le
  · rw [cost_kernel, cost, dirDist_top_left, size_top, ← Subobject.push_top, size_push_of_mono,
      size_top, e.length, e.length' h.inside, e.length' k.inside]
    change d * X.w * Y.w - d * B.w * Y.w ≤ d * A.w * Y.w
    rw [c.width]
    exact le_of_eq (by ring)

lemma chopY (e : W.Normal d ⟨X, Y⟩) (c : Y.Chop A B) :
    imageSubobject (W.arr (Quad.sufY X c.suf).le) =
    kernelSubobject (W.arr (Quad.preY X c.pre).le) :=
  e.swap.chopX c

lemma costX (e : W.Normal d ⟨X, Y⟩) (c : X.Chop A B)
    (U : Subobject (W.obj ⟨X, Y⟩)) :
    cost U = cost (U.push (W.arr (Quad.preX Y c.pre).le)) +
      cost (U.pull (W.arr (Quad.sufX Y c.suf).le)) := by
  have := e.pre (Quad.preX Y c.pre)
  exact cost_split _ _ (e.chopX c) _

end Normal

/-! ### Shelf spanning -/

open Subobject

variable {X Y Z : Seg} {B : ∀ X, Subobject (W.obj ⟨X, Y⟩)} {I : W.Ink}

omit [Length C] in
lemma Shelf.push_full (s : W.Shelf Y Z B) (X : Seg) [Epi (W.arr (Quad.preY X s.pre).le)] :
    (B X).push (W.arr (Quad.preY X s.pre).le) = ⊤ := by
  apply pull_injective (W.arr (Quad.preY X s.pre).le)
  rw [pull_push, pull_top, sup_comm, (s.compl X).sup_eq_top]

lemma Shelf.push_pre (s : W.Shelf Y Z B) (e : W.Exact d) {A : Seg} (h : A.Pre X) :
    (B X).push (W.arr (Quad.preX Y h).le) = B A := by
  have le := s.push_le h.le
  have := e.pre (Quad.preY X s.pre)
  let M := (B X).push (W.arr (Quad.preX Y h).le)
  let g := W.arr (Quad.preY A s.pre).le
  have top : M.push g = ⊤ := by
    unfold M g
    rw [← push_comp, W.arr_comp, ← W.arr_comp (Quad.preY X s.pre).le (Quad.preX Z h).le,
      push_comp, s.push_full, push_top]
    exact image_eq_top_iff.mpr (e.pre (Quad.preX Z h))
  have whole : kernelSubobject g ⊔ M = ⊤ := by rw [← pull_push, top, pull_top]
  calc M
    _ = ((B A) ⊓ kernelSubobject g) ⊔ M := by rw [(s.compl A).inf_eq_bot, bot_sup_eq]
    _ = B A := by rw [inf_sup_assoc_of_le _ le, whole, inf_top_eq]

private lemma shelf_subadd (h : W.Billed d I r) (e : W.Exact d) (s : W.Shelf Y Z B)
    {A D : Seg} (c : X.Chop A D) :
    cost (B X ⊔ I ⟨X, Y⟩) ≤ cost (B A ⊔ I ⟨A, Y⟩) + cost (B D ⊔ I ⟨D, Y⟩) := by
  rw [(e.normal _).costX c, push_sup, s.push_pre e c.pre, h.pre (Quad.preX Y c.pre)]
  refine add_le_add le_rfl (cost_anti ?_)
  rw [← push_le_iff_le_pull, push_sup]
  exact sup_le_sup (s.push_le c.suf.le) (h.push_le (Quad.sufX Y c.suf).le)

/-- Stable costs on a vertical prefix force the tail to be contained. -/
lemma Billed.stable (h : W.Billed d I r) (e : W.Exact d)
    {A : Seg} (p : A.Pre Y) (t : (Quad.mk X A).Tall r) :
    kernelSubobject (W.arr (Quad.preY X p).le) ≤ I ⟨X, Y⟩ := by
  have := e.pre (Quad.preY X p)
  have t' : (Quad.mk X Y).Tall r := t.trans_le p.inside.w_le
  rw [← cost_push_eq_iff, h.pre (Quad.preY X p), h.tall t, h.tall t']

/-- The failure to span costs at most the missing thickness above Z needed to reach
the stabilization height. -/
private lemma shelf_gap (h : W.Billed d I r) (e : W.Exact d) (s : W.Shelf Y Z B)
    {A : Seg} (p : A.Pre Y) (q : Z.Pre A) (t : (Quad.mk X A).Tall r) :
    cost (B X ⊔ I ⟨X, Y⟩) ≤ d * X.w * (A.w - Z.w) := by
  let K := kernelSubobject (W.arr (Quad.preY X p).le)
  let L := kernelSubobject (W.arr (Quad.preY X s.pre).le)
  have le : K ≤ L := by
    unfold L
    rw [← W.arr_comp (Quad.preY X p).le (Quad.preY X q).le, kernel_comp]
    exact kernel_le_pull _ _
  refine (cost_anti (sup_le_sup le_rfl (h.stable e p t))).trans ?_
  change cost (B X ⊔ K) ≤ _
  change dirDist ⊤ (B X ⊔ K) ≤ _
  have eq : B X ⊔ L = ⊤ := (s.compl X).sup_eq_top
  rw [← eq]
  refine (dirDist_sup_left_le ..).trans ?_
  have := e.pre (Quad.preY X s.pre)
  have := e.pre (Quad.preY X p)
  have a : cost K = d * X.w * A.w := (cost_kernel _).trans (e.length _)
  have b : cost L = d * X.w * Z.w := (cost_kernel _).trans (e.length _)
  have k := cost_sup_add_dirDist L K
  rw [sup_eq_left.mpr le, a, b] at k
  linarith

private lemma shelf_small (h : W.Billed d I r) (e : W.Exact d) (s : W.Shelf Y Z B)
    (w : Z.w = r) (t : (Quad.mk X Y).Tall r) :
    cost (B X ⊔ I ⟨X, Y⟩) ≤ (2 * d) * X.w ^ 2 := by
  rcases X.w_nonneg.eq_or_lt with a | a
  · refine (cost_anti le_sup_right).trans ?_
    rw [h.tall t]
    change d * X.w * r ≤ _
    rw [← a]
    simp
  let z := min Y.hi (Z.hi + 2 * X.w)
  have hz : Z.hi ≤ z := le_min s.pre.2 (by linarith)
  obtain ⟨A, _, c, u⟩ := Seg.chop_at (X := Y)
    ((s.pre.1.ge.trans Z.le).trans hz) (min_le_left _ _)
  have off : Z.hi - Y.lo = r := by rw [← s.pre.1]; exact w
  have q : Z.Pre A := ⟨s.pre.1.trans c.pre.1.symm, hz.trans u.ge⟩
  have tall : X.w + r < A.w := by
    change X.w + r < Y.hi - Y.lo at t
    rw [show A.w = z - Y.lo by rw [Seg.w, u, c.pre.1], lt_sub_iff_add_lt]
    exact lt_min (by linarith) (by linarith)
  refine (shelf_gap h e s c.pre q tall).trans ?_
  have le : A.w - Z.w ≤ 2 * X.w := by
    have : A.hi ≤ Z.hi + 2 * X.w := u.le.trans (min_le_right _ _)
    rw [w, show A.w = A.hi - Y.lo by rw [Seg.w, c.pre.1]]
    linarith
  refine (mul_le_mul_of_nonneg_left le (mul_nonneg e.nonneg a.le)).trans ?_
  exact le_of_eq (by ring)

/-- Spanning follows by subdividing horizontally. -/
lemma Billed.shelf_aux (h : W.Billed d I r) (e : W.Exact d)
    (s : W.Shelf Y Z B) (w : Z.w = r) (tall : (Quad.mk X Y).Tall r) :
    IsCompl (B X) (I ⟨X, Y⟩) := by
  have low : cost (B X ⊔ I ⟨X, Y⟩) ≤ 0 := by
    apply Seg.nonpos_of_sq (fun A => cost (B A ⊔ I ⟨A, Y⟩)) (2 * d)
    · exact fun _ c => shelf_subadd h e s c
    · exact fun i => shelf_small h e s w ((add_le_add i.w_le le_rfl).trans_lt tall)
  have whole := low.antisymm (cost_nonneg _)
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr (cost_eq_zero.mp whole)⟩
  apply Eq.symm
  apply eq_of_cost_le bot_le
  have := e.pre (Quad.preY X s.pre)
  have a := cost_inf_add_cost_sup (B X) (I ⟨X, Y⟩)
  have b := cost_inf_add_cost_sup (B X) (kernelSubobject (W.arr (Quad.preY X s.pre).le))
  rw [whole, add_zero, h.tall tall] at a
  rw [(s.compl X).inf_eq_bot, (s.compl X).sup_eq_top, cost_top, add_zero, cost_kernel,
      e.length] at b
  rw [a, b, ← w]

end WSys

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
