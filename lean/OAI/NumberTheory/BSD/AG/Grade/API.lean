module

public import OAI.NumberTheory.BSD.AG.Grade.Defs
public import OAI.NumberTheory.BSD.AG.Widths.PullOK
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Matrix line API

Results for `line E u t J W`, the line on a stage attached to a width.
See also `Grade.Ratio` for general ratio (rigidified isomorphism) calculus.

* Strict compatibility with resizing, base change, integral shifts,
  ordinary projections at level one, and summing with disjoint supports.
* `rel_line_add`, `rel_line_outer`, `rel_pull_line_sub`: compatibility
  with general addition, theta of a linear form, and substitution up to
  rigidified isomorphism. Note the parity hypotheses needed for the
  latter two (vacuous in the all-real case, or for sources supported on
  divided axes).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

class GradeAPI : Prop where
  line_zero (E : Geo) {A : Type} [CommRing A] (u : A) (t J) :
    line E u t J 0 = 0
  line_add_right (E : Geo) {A : Type} [CommRing A] (u : A) (t J) (W : Width)
      {V : Width} (hv : RawWidth false V) :
    line E u t J (W + V) = line E u t J W + line E u t J V
  line_add_disjoint (E : Geo) {A : Type} [CommRing A] (u : A) (t J) {W V : Width}
      (h : ∀ i j, W i j = 0 ∨ V i j = 0) :
    line E u t J (W + V) = line E u t J W + line E u t J V
  line_congr (E : Geo) {A : Type} [CommRing A] (u : A) (t) {J : Scope} {W V : Width}
      (h : ∀ i ∈ J, ∀ j ∈ J, W i j = V i j) :
    line E u t J W = line E u t J V
  line_induction (E : Geo) {A : Type} [CommRing A] (u : A) (t J W)
      (P : Line (stage E A t J) → Prop)
      (zero : P 0) (add : ∀ L M, P L → P M → P (L + M)) (neg : ∀ L, P L → P (-L))
      (theta : ∀ c x, AGRow t c x →
        P ((Curve.θ (c.geo E)).pull (row E u t J c x))) :
    P (line E u t J W)

  line_real (E : Geo) {A : Type} [CommRing A] (u v : A) (t J)
      {W : Width} (hw : RealMatrix W) :
    line E u t J W = line E v t J W
  pull_line_origin (E : Geo) {A : Type} [CommRing A] (u : A) (t J W) :
    (line E u t J W).pull (origin E A t J) = 0
  line_single (E : Geo) {A : Type} [CommRing A] (u : A) (t J)
      (i : Axis) (n : ℤ) :
    line E u t J (FMat.single i i n) =
      n • (Curve.θ (i.color.geo E)).pull (coord E A t J i)
  pull_line_resize (E : Geo) {A : Type} [CommRing A] (u : A) (t I)
      {J : Scope} {W : Width} (hw : W.In J) :
    (line E u t J W).pull (resize E A t I J) = line E u t I W
  pull_line_change (E : Geo) {A B : Type} [CommRing A] [CommRing B]
      (u : A) (φ : A →+* B) (t J)
      {W : Width} (hu : u^2 = -1 ∨ RealMatrix W) :
    (line E u t J W).pull («change» E φ t J) = line E (φ u) t J W
  pull_line_proj_one (E : Geo) {A : Type} [CommRing A] (u : A) (J)
      {W : Width} (hw : RawWidth false W) :
    (line E u false J W).pull (proj E A J 1) = line E u true J W

  rel_line_add (E : Geo) {A : Type} [CommRing A] (u : A)
      {t : Bool} (J : Scope) {W V : Width} (hw : RawWidth t W) (hv : RawWidth t V) :
    Rel (line E u t J (W + V)) (line E u t J W + line E u t J V)
  rel_line_outer (E : Geo) {A : Type} [CommRing A] (u : A)
      {t : Bool} (J : Scope) {c : Color} {x : MarkRow} (hx : AGRow t c x)
      (hu : u^2 = -1 ∨ ∀ i, (x i).im = 0)
      (hp : PureRow t x) :
    Rel (line E u t J (FMat.outer x))
      ((Curve.θ (c.geo E)).pull (row E u t J c x))
  rel_line_two_outer (E : Geo) {A : Type} [CommRing A] (u : A)
      {t : Bool} (J : Scope) {c : Color} {x : MarkRow} (hx : AGRow t c x)
      (hu : u^2 = -1 ∨ ∀ i, (x i).im = 0) :
    Rel (line E u t J (2 • FMat.outer x))
      (2 • (Curve.θ (c.geo E)).pull (row E u t J c x))
  rel_pull_line_sub (E : Geo) {A : Type} [CommRing A] (u : A)
      {s t : Bool} (I : Scope) {J : Scope} {M W : Width}
      (hm : AGSubst s t M) (hw : RawWidth t W) (hs : W.In J)
      (hu : u^2 = -1 ∨ RealMatrix W ∧ RealMatrix M)
      (hp : PullOK s t M W) :
    Rel ((line E u t J W).pull (sub E u s I t J M))
      (line E u s I (pullW M W))

export GradeAPI
  (line_zero line_add_right line_add_disjoint line_congr line_induction line_real
   pull_line_origin line_single pull_line_resize pull_line_change pull_line_proj_one
   rel_line_add rel_line_outer rel_line_two_outer rel_pull_line_sub)

variable [GradeAPI] (E : Geo) {A : Type} [CommRing A] (u : A) {ι : Type*}

section
variable (t : Bool) (J : Scope) {W V : Width}

/-! ## Strict results -/

lemma line_add_left (hw : RawWidth false W) (V : Width) :
    line E u t J (W + V) = line E u t J W + line E u t J V := by
  rw [add_comm W V, line_add_right E u t J V hw, add_comm]

lemma line_neg (hw : RawWidth false W) :
    line E u t J (-W) = -line E u t J W := by
  rw [eq_neg_iff_add_eq_zero, ← line_add_right E u t J _ hw, neg_add_cancel, line_zero]

lemma line_sub (W : Width) (hv : RawWidth false V) :
    line E u t J (W - V) = line E u t J W - line E u t J V := by
  rw [sub_eq_add_neg, line_add_right E u t J _ hv.neg, line_neg E u t J hv, sub_eq_add_neg]

lemma line_nsmul (hw : RawWidth false W) (n : ℕ) :
    line E u t J (n • W) = n • line E u t J W := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, line_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, line_add_right E u t J _ hw, ih]

lemma line_zsmul (hw : RawWidth false W) (n : ℤ) :
    line E u t J (n • W) = n • line E u t J W := by
  cases n with
  | ofNat n => simpa using line_nsmul E u t J hw n
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, line_neg E u t J (hw.nsmul _), line_nsmul E u t J hw]

lemma line_sum {S : Finset ι} {w : ι → Width}
    (hw : ∀ a ∈ S, RawWidth false (w a)) :
    line E u t J (∑ a ∈ S, w a) = ∑ a ∈ S, line E u t J (w a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [line_zero]
  | @insert a S ha ih =>
    simp only [Finset.forall_mem_insert] at hw
    rw [Finset.sum_insert ha, Finset.sum_insert ha, line_add_left E u t J hw.1, ih hw.2]

lemma line_sum_apart {S : Finset ι} {w : ι → Width}
    (h : (S : Set ι).Pairwise fun a b => ∀ i j, w a i j = 0 ∨ w b i j = 0) :
    line E u t J (∑ a ∈ S, w a) = ∑ a ∈ S, line E u t J (w a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [line_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [line_add_disjoint, ih]
    · exact fun _ hb _ hc => h (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem hc)
    · intro i j
      by_cases hz : w a i j = 0
      · exact .inl hz
      right
      rw [FMat.sum_apply]
      exact Finset.sum_eq_zero fun b hb =>
        (h (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hb)
          (fun e : a = b => ha (e.symm ▸ hb)) i j).resolve_left hz

lemma pull_line_field (W : Width) {K : Type} [Field K]
    (p : Hom (Spec K) (stage E A t J)) : (line E u t J W).pull p = 0 := by
  refine line_induction E u t J W (fun L => L.pull p = 0) (Line.zero_pull p)
    (fun _ _ h h' => by rw [Line.add_pull, h, h', add_zero])
    (fun _ h => by rw [Line.neg_pull, h, neg_zero])
    (fun c x _ => ?_)
  rw [← Line.pull_comp]
  exact Curve.θ_pull_field _

lemma pull_line_change_real {B : Type} [CommRing B] (v : B)
    (φ : A →+* B) (hw : RealMatrix W) :
    (line E u t J W).pull («change» E φ t J) = line E v t J W :=
  (pull_line_change E u φ t J (.inr hw)).trans (line_real E _ _ t J hw)

lemma line_sum_disjoint {S : Finset ι} {w : ι → Width} {I : ι → Scope}
    (h : (S : Set ι).PairwiseDisjoint I) (hw : ∀ a ∈ S, (w a).In (I a)) :
    line E u t J (∑ a ∈ S, w a) =
      ∑ a ∈ S, (line E u t (I a) (w a)).pull (resize E A t J (I a)) := by
  rw [line_sum_apart]
  · exact Finset.sum_congr rfl fun a ha => (pull_line_resize E u t J (hw a ha)).symm
  · intro a ha b hb hab i j
    by_cases hi : i ∈ I a
    · exact .inr ((hw b hb).1 (Finset.disjoint_left.mp (h ha hb hab) hi))
    · exact .inl ((hw a ha).1 hi)

lemma line_axis (i : Axis) :
    line E u t J i.sq = (Curve.θ (i.color.geo E)).pull (coord E A t J i) := by
  simpa [Axis.sq_eq] using line_single E u t J i 1

lemma line_axis_nsmul (i : Axis) (n : ℕ) :
    line E u t J (n • i.sq) = n • (Curve.θ (i.color.geo E)).pull (coord E A t J i) := by
  rw [line_nsmul E u t J i.rawWidth, line_axis]

lemma line_axis_zsmul (i : Axis) (n : ℤ) :
    line E u t J (n • i.sq) = n • (Curve.θ (i.color.geo E)).pull (coord E A t J i) := by
  rw [line_zsmul E u t J i.rawWidth, line_axis]

end

/-! ## Results up to rigidified isomorphism -/

variable {t : Bool} (J : Scope) {W V : Width}

lemma rel_line_neg (hw : RawWidth t W) :
    Rel (line E u t J (-W)) (-line E u t J W) := by
  have h := rel_line_add E u J hw.neg hw
  rw [neg_add_cancel, line_zero] at h
  exact h.symm.congr_diff (by abel)

lemma rel_line_sub (hw : RawWidth t W) (hv : RawWidth t V) :
    Rel (line E u t J (W - V)) (line E u t J W - line E u t J V) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (rel_line_add E u J hw hv.neg).trans ((Rel.refl _).add (rel_line_neg E u J hv))

lemma rel_line_nsmul (hw : RawWidth t W) (n : ℕ) :
    Rel (line E u t J (n • W)) (n • line E u t J W) := by
  induction n with
  | zero => exact .of_eq (by rw [zero_nsmul, zero_nsmul, line_zero])
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (rel_line_add E u J (hw.nsmul _) hw).trans (ih.add (.refl _))

lemma rel_line_zsmul (hw : RawWidth t W) (n : ℤ) :
    Rel (line E u t J (n • W)) (n • line E u t J W) := by
  cases n with
  | ofNat n => simpa using rel_line_nsmul E u J hw n
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul]
    exact (rel_line_neg E u J (hw.nsmul _)).trans (rel_line_nsmul E u J hw _).neg

lemma rel_line_sum {S : Finset ι} {w : ι → Width}
    (hw : ∀ a ∈ S, RawWidth t (w a)) :
    Rel (line E u t J (∑ a ∈ S, w a)) (∑ a ∈ S, line E u t J (w a)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact .of_eq (by simp [line_zero])
  | @insert a S ha ih =>
    simp only [Finset.forall_mem_insert] at hw
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rel_line_add E u J hw.1 (.sum hw.2)).trans ((Rel.refl _).add (ih hw.2))

end OAI.NumberTheory.BSD.AG.stage
