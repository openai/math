module

public import OAI.NumberTheory.BSD.C03.Lit.Budget
public import OAI.NumberTheory.BSD.C03.Lit.Matrix

/-!
# Estimates for literal matrix bounds

The polynomial growth condition on literal coordinate spaces means their
dimensions are negligible at our exponential scale.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit

theorem K_cast_pos (D) : (0:ℝ) < K D :=
  Nat.cast_pos.mpr (K_pos D)

theorem K_cast_tendsto : Tendsto (fun D => (K D : ℝ)) dlarge atTop :=
  tendsto_natCast_atTop_atTop.comp K_tendsto

def radius (D : ℕ+) (r : ℝ) : ℝ :=
  Real.exp ((K D : ℝ) * r)

variable {D : ℕ+} {r s ε : ℝ}

theorem radius_pos (D r) : 0 < radius D r := Real.exp_pos _

theorem radius_nonneg (D r) : 0 ≤ radius D r := (radius_pos ..).le

theorem radius_strictMono : StrictMono (radius D) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (K_cast_pos D))

theorem radius_mono (h : r ≤ s) : radius D r ≤ radius D s :=
  radius_strictMono.monotone h

@[simp] theorem radius_le_radius : radius D r ≤ radius D s ↔ r ≤ s :=
  radius_strictMono.le_iff_le

@[simp] theorem radius_zero (D) : radius D 0 = 1 := by simp [radius]

theorem radius_add (D r s) : radius D (r+s) = radius D r * radius D s := by
  simp [radius, mul_add, Real.exp_add]

theorem radius_neg (D r) : radius D (-r) = (radius D r)⁻¹ := by
  simp [radius, Real.exp_neg]

theorem radius_sub (D r s) : radius D (r-s) = radius D r / radius D s := by
  rw [sub_eq_add_neg,radius_add,radius_neg,div_eq_mul_inv]

theorem le_radius_iff {x : ℝ} (hx : 0 < x) :
    x ≤ radius D r ↔ Real.log x / K D ≤ r := by
  rw [div_le_iff₀ (K_cast_pos D), mul_comm, radius, ← Real.log_le_iff_le_exp hx]

theorem tendsto_radius (hr : 0 < r) : Tendsto (fun D => radius D r) dlarge atTop :=
  Real.tendsto_exp_atTop.comp (K_cast_tendsto.atTop_mul_const' hr)

theorem eventually_le_radius (hr : 0 < r) (C : ℝ) :
    ∀ᶠ D in dlarge, C ≤ radius D r :=
  (tendsto_radius hr).eventually (eventually_ge_atTop C)

theorem eventually_mul_pow_le_radius (hr : 0 < r) (C : ℝ) (n : ℕ) :
    ∀ᶠ D in dlarge, C * (K D : ℝ)^n ≤ radius D r := by
  filter_upwards [((Real.tendsto_exp_div_pow_atTop n).comp
    (K_cast_tendsto.atTop_mul_const' hr)).eventually
      (eventually_ge_atTop (C / r^n))] with D h
  have := K_cast_pos D
  change C / r^n ≤ radius D r / (K D * r)^n at h
  rw [mul_pow, ← div_div, div_le_div_iff_of_pos_right (pow_pos hr _),
    le_div_iff₀ (pow_pos this _)] at h
  exact h

theorem Space.card_le_radius (X : Space) (hr : 0 < r) :
    ∀ᶠ D in dlarge, (Fintype.card (X.idx D) : ℝ) ≤ radius D r := by
  obtain ⟨c,hc⟩ := X.bound
  filter_upwards [hc,eventually_mul_pow_le_radius hr c X.grade] with D h h'
  exact le_trans (by exact_mod_cast h) h'

section

variable {v : AbsoluteValue ℂ ℝ} {x y : ℂ}

theorem mul_le_radius_add (hx : v x ≤ radius D r) (hy : v y ≤ radius D s) :
    v (x*y) ≤ radius D (r+s) := by
  rw [map_mul,radius_add]
  exact mul_le_mul hx hy (v.nonneg _) (radius_nonneg ..)

theorem add_le_radius_add (hx : v x ≤ radius D r) (hy : v y ≤ radius D r)
    (h : 2 ≤ radius D ε ∨ (IsNonarchimedean v ∧ 0 ≤ ε)) :
    v (x+y) ≤ radius D (r+ε) := by
  rcases h with h | ⟨h,h'⟩
  · refine (v.add_le _ _).trans ((add_le_add hx hy).trans ?_)
    rw [← mul_two,radius_add]
    exact mul_le_mul_of_nonneg_left h (radius_nonneg ..)
  · exact (h _ _).trans ((max_le hx hy).trans (radius_mono (le_add_of_nonneg_right h')))

theorem sum_le_radius_add {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (hf : ∀ i ∈ s, v (f i) ≤ radius D r)
    (h : (s.card : ℝ) ≤ radius D ε ∨ (IsNonarchimedean v ∧ 0 ≤ ε)) :
    v (∑ i ∈ s, f i) ≤ radius D (r+ε) := by
  rcases h with h | ⟨h,h'⟩
  · refine (v.sum_le _ _).trans ((Finset.sum_le_sum hf).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,radius_add,mul_comm]
    exact mul_le_mul_of_nonneg_left h (radius_nonneg ..)
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty, map_zero]; exact radius_nonneg ..
    · exact (h.apply_sum_le_sup hs).trans ((Finset.sup'_le _ _ hf).trans
        (radius_mono (le_add_of_nonneg_right h')))

theorem matrix_mul_le_radius {l m n : Type*} [Fintype m]
    {A : Matrix l m ℂ} {B : Matrix m n ℂ}
    (hA : ∀ i j, v (A i j) ≤ radius D r) (hB : ∀ i j, v (B i j) ≤ radius D s)
    (h : (Fintype.card m : ℝ) ≤ radius D ε ∨ (IsNonarchimedean v ∧ 0 ≤ ε)) (i j) :
    v ((A*B) i j) ≤ radius D (r+s+ε) := by
  rw [Matrix.mul_apply]
  refine sum_le_radius_add (fun k _ => mul_le_radius_add (hA i k) (hB k j)) ?_
  rwa [Finset.card_univ]

end

theorem winf_nonneg (h : 0 ≤ r) (w : World) : 0 ≤ winf r w := by
  cases w
  · exact h
  · exact le_rfl

theorem radius_winf_or_nonarch {C : ℝ} (h : C ≤ radius D ε) (w : World) :
    C ≤ radius D (winf ε w) ∨ (IsNonarchimedean w.v ∧ 0 ≤ winf ε w) := by
  cases w with
  | inf => exact .inl h
  | fin σ =>
    refine .inr ⟨fun x y => ?_,le_rfl⟩
    change ‖σ (x+y)‖ ≤ _
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..

namespace Space.Mat

variable {X Y Z W U V : Space}

variable {A B : X.Mat Y}

/-- Every nonzero entry of B appears in A, for sufficiently divisible index. -/
def Uses (B : Z.Mat W) (A : X.Mat Y) : Prop :=
  ∀ᶠ D in dlarge, ∀ i j, B D i j = 0 ∨ ∃ i' j', B D i j = A D i' j'

namespace Uses

theorem of_eventuallyEq (h : ∀ᶠ D in dlarge, A D = B D) : B.Uses A :=
  h.mono fun _ e i j => .inr ⟨i,j,by rw [e]⟩

theorem transpose : A.transpose.Uses A :=
  Eventually.of_forall fun _ i j => .inr ⟨j,i,rfl⟩

theorem submatrix (a : ∀ D, W.idx D → Y.idx D) (b : ∀ D, Z.idx D → X.idx D) :
    (A.submatrix a b).Uses A :=
  Eventually.of_forall fun D i j => .inr ⟨a D i,b D j,rfl⟩

theorem scalar (x : ℕ+ → ℂ) : (Mat.scalar X x).Uses (Mat.scalar unit x) := by
  refine Eventually.of_forall fun D i j => ?_
  by_cases h : i = j
  · exact .inr ⟨(),(),by simp [h]⟩
  · exact .inl (by simp [h])

theorem ofFn (f : ∀ D, X.idx D → Y.idx D) :
    (Mat.ofFn f).Uses (1 : unit.Mat unit) := by
  refine Eventually.of_forall fun D i j => ?_
  rw [ofFn_apply_apply]
  split
  · exact .inr ⟨(),(),by simp⟩
  · exact .inl rfl

end Uses

namespace Over

variable {F E : Amb}

theorem mono (h : A.Over F) (h' : F ≤ E) : A.Over E :=
  Eventually.mono h fun _ hD i j => h' (hD i j)

theorem of_entries (h : A.Over F) {B : Z.Mat W} (h' : B.Uses A) :
    B.Over F := by
  filter_upwards [h,h'] with D hD e i j
  rcases e i j with he | ⟨k,l,he⟩
  · rw [he]; exact zero_mem _
  · rw [he]; exact hD k l

theorem zero : (0 : X.Mat Y).Over F :=
  Eventually.of_forall fun _ _ _ => zero_mem _

theorem one : (1 : X.Mat X).Over F := by
  refine Eventually.of_forall fun _ _ _ => ?_
  rw [one_apply, Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

theorem neg (h : A.Over F) : (-A).Over F :=
  Eventually.mono h fun _ hD i j => neg_mem (hD i j)

theorem add (h : A.Over F) (h' : B.Over F) : (A+B).Over F := by
  filter_upwards [h,h'] with D hD hD' i j
  exact add_mem (hD i j) (hD' i j)

theorem mul {A : Y.Mat Z} (h : A.Over F) (h' : B.Over F) : (A*B).Over F := by
  filter_upwards [h,h'] with D hD hD' i j
  rw [mul_apply, Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hD i k) (hD' k j)

theorem tens {B : Z.Mat W} (h : A.Over F) (h' : B.Over F) :
    (A.tens B).Over F := by
  filter_upwards [h,h'] with D hD hD' i j
  exact mul_mem (hD i.1 j.1) (hD' i.2 j.2)

theorem scalar_unit_iff (x : ℕ+ → ℂ) :
    (Mat.scalar unit x).Over F ↔ ∀ᶠ D in dlarge, x D ∈ F := by
  refine eventually_congr (Eventually.of_forall fun D => ?_)
  constructor
  · intro h
    simpa using h () ()
  · rintro h ⟨⟩ ⟨⟩; simpa using h

end Over

namespace localBound
variable {v : AbsoluteValue ℂ ℝ}

theorem of_radius (h : ∀ᶠ D in dlarge, ∀ i j, v (A D i j) ≤ radius D r) :
    A.localBound v r :=
  fun _ hε => h.mono fun _ hD i j =>
    (hD i j).trans (radius_mono (le_add_of_nonneg_right hε.le))

theorem eventually (h : A.localBound v r) (hε : 0 < ε) :
    ∀ᶠ D in dlarge, ∀ i j, v (A D i j) ≤ radius D (r+ε) :=
  h ε hε

theorem eventually_of_lt (h : A.localBound v r) (hs : r < s) :
    ∀ᶠ D in dlarge, ∀ i j, v (A D i j) ≤ radius D s := by
  simpa only [add_sub_cancel ..] using h.eventually (sub_pos.mpr hs)

theorem mono (h : A.localBound v r) (hs : r ≤ s) : A.localBound v s :=
  fun _ hε => h.eventually_of_lt (hs.trans_lt (lt_add_of_pos_right _ hε))

theorem of_entries (h : A.localBound v r) {B : Z.Mat W} (h' : B.Uses A) :
    B.localBound v r := by
  intro ε hε
  filter_upwards [h.eventually hε,h'] with D hD e i j
  rcases e i j with he | ⟨k,l,he⟩
  · rw [he,map_zero]; exact Real.exp_nonneg _
  · rw [he]; exact hD k l

theorem zero : (0 : X.Mat Y).localBound v r :=
  of_radius (Eventually.of_forall fun _ _ _ => by simp [radius_nonneg])

theorem one : (1 : X.Mat X).localBound v 0 := by
  apply of_radius
  refine Eventually.of_forall fun _ _ _ => ?_
  rw [one_apply, Matrix.one_apply]
  split <;> simp

theorem neg (h : A.localBound v r) : (-A).localBound v r := by
  intro ε hε
  filter_upwards [h.eventually hε] with D hD i j
  rw [neg_apply, Matrix.neg_apply, AbsoluteValue.map_neg]
  exact hD i j

theorem add (h : A.localBound v r) (h' : B.localBound v r) :
    (A+B).localBound v r := by
  intro ε hε
  have h2 := half_pos hε
  filter_upwards [h.eventually h2,h'.eventually h2,eventually_le_radius h2 2] with D hD hD' h2D i j
  have H := add_le_radius_add (hD i j) (hD' i j) (.inl h2D)
  rw [add_assoc,add_halves] at H
  exact H

theorem mul {A : Y.Mat Z} (h : A.localBound v r) (h' : B.localBound v s) :
    (A*B).localBound v (r+s) := by
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  filter_upwards [h.eventually h3,h'.eventually h3,Y.card_le_radius h3] with D hD hD' h3D i j
  have H := matrix_mul_le_radius hD hD' (.inl h3D) i j
  rw [show r+ε/3+(s+ε/3)+ε/3 = r+s+ε by ring] at H
  exact H

theorem tens {B : Z.Mat W} (h : A.localBound v r) (h' : B.localBound v s) :
    (A.tens B).localBound v (r+s) := by
  intro ε hε
  have h2 := half_pos hε
  filter_upwards [h.eventually h2,h'.eventually h2] with D hD hD' i j
  have H := mul_le_radius_add (hD i.1 j.1) (hD' i.2 j.2)
  rw [add_add_add_comm,add_halves] at H
  exact H

theorem scalar_unit_iff (x : ℕ+ → ℂ) :
    (Mat.scalar unit x).localBound v r ↔
      ∀ ε > 0, ∀ᶠ D in dlarge, v (x D) ≤ radius D (r+ε) := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually hε] with D hD
    simpa using hD () ()
  · intro h ε hε
    filter_upwards [h ε hε] with D hD i j
    cases i; cases j; simpa [radius] using hD

end localBound

namespace Bound
variable {b c d : World → ℝ}

theorem of_radius (h : ∀ᶠ D in dlarge, ∀ w i j, w.v (A D i j) ≤ radius D (b w)) :
    A.Bound b := by
  intro ε hε
  filter_upwards [h] with D hD
  refine ⟨_,WFinite.zero,fun _ => le_rfl,by rw [asum_zero]; exact hε.le,fun w i j => ?_⟩
  rw [add_zero]
  exact hD w i j

theorem eventually (h : A.Bound b) (hε : 0 < ε) :
    ∀ᶠ D in dlarge,
      ∃ g : World → ℝ, WFinite g ∧ (∀ w, 0 ≤ g w) ∧ asum g ≤ ε ∧
        ∀ w i j, w.v (A D i j) ≤ radius D (b w + g w) :=
  h ε hε

theorem mono (h : A.Bound b) (h' : b ≤ c) : A.Bound c := by
  intro ε hε
  filter_upwards [h.eventually hε] with D hD
  obtain ⟨g,fg,ng,sg,hg⟩ := hD
  exact ⟨g,fg,ng,sg,fun w i j => (hg w i j).trans
    (radius_mono (add_le_add_left (h' w) _))⟩

theorem of_entries (h : A.Bound b) {B : Z.Mat W} (h' : B.Uses A) :
    B.Bound b := by
  intro ε hε
  filter_upwards [h.eventually hε,h'] with D hD e
  obtain ⟨g,fg,ng,sg,hg⟩ := hD
  refine ⟨g,fg,ng,sg,fun w i j => ?_⟩
  rcases e i j with he | ⟨k,l,he⟩
  · rw [he,map_zero]; exact Real.exp_nonneg _
  · rw [he]; exact hg w k l

theorem zero : (0 : X.Mat Y).Bound b :=
  of_radius (Eventually.of_forall fun _ _ _ _ => by simp [radius_nonneg])

theorem one : (1 : X.Mat X).Bound 0 := by
  apply of_radius
  refine Eventually.of_forall fun _ _ _ _ => ?_
  rw [one_apply, Matrix.one_apply]
  split <;> simp

theorem neg (h : A.Bound b) : (-A).Bound b := by
  intro ε hε
  filter_upwards [h.eventually hε] with D hD
  obtain ⟨g,fg,ng,sg,hg⟩ := hD
  refine ⟨g,fg,ng,sg,fun w i j => ?_⟩
  rw [neg_apply, Matrix.neg_apply, AbsoluteValue.map_neg]
  exact hg w i j

/-- Combine two estimates, allowing the usual extra archimedean error. -/
theorem combine {B : Z.Mat W} {C : U.Mat V}
    (h : A.Bound b) (h' : B.Bound c)
    (h'' : ∀ ε > 0, ∀ᶠ D in dlarge,
      ∀ (w : World), ∀ x ≥ 0, ∀ y ≥ 0,
        (∀ i j, w.v (A D i j) ≤ radius D (b w + x)) →
        (∀ i j, w.v (B D i j) ≤ radius D (c w + y)) →
        ∀ i j, w.v (C D i j) ≤ radius D (d w + (x+y) + winf ε w)) :
    C.Bound d := by
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  filter_upwards [h.eventually h3,h'.eventually h3,h'' _ h3] with D hD hD' H
  obtain ⟨g,fg,ng,sg,hg⟩ := hD
  obtain ⟨k,fk,nk,sk,hk⟩ := hD'
  refine ⟨_,(fg.add fk).add (WFinite.winf (ε/3)),
    fun w => add_nonneg (add_nonneg (ng w) (nk w)) (winf_nonneg h3.le w),?_,?_⟩
  · rw [asum_add,asum_add,asum_winf]
    linarith
  · intro w i j
    rw [← add_assoc]
    exact H w _ (ng w) _ (nk w) (hg w) (hk w) i j

theorem inf (h : A.Bound b) (h' : A.Bound c) :
    A.Bound (b ⊓ c) := by
  apply h.combine h'
  intro ε hε
  refine Eventually.of_forall fun D w x hx y hy hD hD' i j => ?_
  rw [Pi.inf_apply]
  rcases le_total (b w) (c w) with e|e
  · rw [inf_eq_left.mpr e]
    exact (hD i j).trans (radius_mono (by linarith [winf_nonneg hε.le w]))
  · rw [inf_eq_right.mpr e]
    exact (hD' i j).trans (radius_mono (by linarith [winf_nonneg hε.le w]))

theorem add (h : A.Bound b) (h' : B.Bound b) :
    (A+B).Bound b := by
  apply h.combine h'
  intro ε hε
  filter_upwards [eventually_le_radius hε 2] with D hD w x hx y hy hA hB i j
  exact add_le_radius_add ((hA i j).trans (radius_mono (by linarith)))
    ((hB i j).trans (radius_mono (by linarith))) (radius_winf_or_nonarch hD w)

theorem mul {A : Y.Mat Z} (h : A.Bound b) (h' : B.Bound c) :
    (A*B).Bound (b+c) := by
  apply h.combine h'
  intro ε hε
  filter_upwards [Y.card_le_radius hε] with D hD w x hx y hy hA hB i j
  rw [Pi.add_apply, add_add_add_comm (b w)]
  exact matrix_mul_le_radius hA hB (radius_winf_or_nonarch hD w) i j

theorem tens {B : Z.Mat W} (h : A.Bound b) (h' : B.Bound c) :
    (A.tens B).Bound (b+c) := by
  apply h.combine h'
  intro ε hε
  refine Eventually.of_forall fun D w x _ y _ hA hB i j => ?_
  rw [Pi.add_apply, add_add_add_comm (b w)]
  exact (mul_le_radius_add (hA i.1 j.1) (hB i.2 j.2)).trans
    (radius_mono (le_add_of_nonneg_right (winf_nonneg hε.le w)))

theorem scalar_unit_iff (x : ℕ+ → ℂ) :
    (Mat.scalar unit x).Bound b ↔
      ∀ ε > 0, ∀ᶠ D in dlarge,
        ∃ g : World → ℝ, WFinite g ∧ (∀ w, 0 ≤ g w) ∧ asum g ≤ ε ∧
          ∀ w, w.v (x D) ≤ radius D (b w + g w) := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually hε] with D hD
    obtain ⟨g,fg,ng,sg,hg⟩ := hD
    exact ⟨g,fg,ng,sg,fun w => by simpa using hg w () ()⟩
  · intro h ε hε
    filter_upwards [h ε hε] with D hD
    obtain ⟨g,fg,ng,sg,hg⟩ := hD
    refine ⟨g,fg,ng,sg,fun w i j => ?_⟩
    cases i; cases j; simpa [radius] using hg w

end Bound

/-! ## Structural operations -/

namespace Over
variable {F : Amb}

theorem congr (h : A.Over F) (h' : ∀ᶠ D in dlarge, A D = B D) :
    B.Over F :=
  h.of_entries (Uses.of_eventuallyEq h')

theorem sub (h : A.Over F) (h' : B.Over F) :
    (A-B).Over F := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem transpose (h : A.Over F) : A.transpose.Over F :=
  h.of_entries Uses.transpose

theorem ofFn (f : ∀ D, X.idx D → Y.idx D) :
    (Mat.ofFn f).Over F :=
  one.of_entries (Uses.ofFn f)

theorem reindex (f : ∀ D, X.idx D ≃ Y.idx D) :
    (Mat.reindex f).Over F :=
  ofFn fun D => f D

theorem inl : (Mat.inl X Y).Over F := by
  rw [inl_eq_ofFn]; exact ofFn _

theorem inr : (Mat.inr X Y).Over F := by
  rw [inr_eq_ofFn]; exact ofFn _

theorem fst : (Mat.fst X Y).Over F := by
  rw [← transpose_inl]; exact inl.transpose

theorem snd : (Mat.snd X Y).Over F := by
  rw [← transpose_inr]; exact inr.transpose

theorem scalar {x : ℕ+ → ℂ} (h : (Mat.scalar unit x).Over F) :
    (Mat.scalar X x).Over F :=
  h.of_entries (Uses.scalar x)

theorem smul (h : A.Over F) {x : ℕ+ → ℂ}
    (hx : (Mat.scalar unit x).Over F) :
    (x • A).Over F := by
  rw [← scalar_mul]
  exact hx.scalar.mul h

theorem submatrix (h : A.Over F)
    (a : ∀ D, W.idx D → Y.idx D) (b' : ∀ D, Z.idx D → X.idx D) :
    (A.submatrix a b').Over F :=
  h.of_entries (Uses.submatrix ..)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → X.Mat Y}
    (h : ∀ i ∈ t, (f i).Over F) :
    (∑ i ∈ t, f i).Over F :=
  Finset.sum_induction f (fun C => C.Over F) (fun _ _ => add) zero h

theorem nsmul (h : A.Over F) (n : ℕ) : (n • A).Over F := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem zsmul (h : A.Over F) (n : ℤ) : (n • A).Over F := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (h.nsmul _).neg

theorem fromCols {B : Z.Mat Y} (h : A.Over F) (h' : B.Over F) :
    (A.fromCols B).Over F := by
  rw [fromCols_eq]
  exact (h.mul fst).add (h'.mul snd)

theorem fromRows {B : X.Mat Z} (h : A.Over F) (h' : B.Over F) :
    (A.fromRows B).Over F := by
  rw [fromRows_eq]
  exact (inl.mul h).add (inr.mul h')

end Over

namespace localBound
variable {v : AbsoluteValue ℂ ℝ}

theorem congr (h : A.localBound v r) (h' : ∀ᶠ D in dlarge, A D = B D) :
    B.localBound v r :=
  h.of_entries (Uses.of_eventuallyEq h')

theorem sub (h : A.localBound v r) (h' : B.localBound v r) :
    (A-B).localBound v r := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem transpose (h : A.localBound v r) : A.transpose.localBound v r :=
  h.of_entries Uses.transpose

theorem ofFn (f : ∀ D, X.idx D → Y.idx D) :
    (Mat.ofFn f).localBound v 0 :=
  one.of_entries (Uses.ofFn f)

theorem reindex (f : ∀ D, X.idx D ≃ Y.idx D) :
    (Mat.reindex f).localBound v 0 :=
  ofFn fun D => f D

theorem inl : (Mat.inl X Y).localBound v 0 := by
  rw [inl_eq_ofFn]; exact ofFn _

theorem inr : (Mat.inr X Y).localBound v 0 := by
  rw [inr_eq_ofFn]; exact ofFn _

theorem fst : (Mat.fst X Y).localBound v 0 := by
  rw [← transpose_inl]; exact inl.transpose

theorem snd : (Mat.snd X Y).localBound v 0 := by
  rw [← transpose_inr]; exact inr.transpose

theorem scalar {x : ℕ+ → ℂ} (h : (Mat.scalar unit x).localBound v r) :
    (Mat.scalar X x).localBound v r :=
  h.of_entries (Uses.scalar x)

theorem smul (h : A.localBound v r) {x : ℕ+ → ℂ}
    (hx : (Mat.scalar unit x).localBound v s) :
    (x • A).localBound v (s+r) := by
  rw [← scalar_mul]
  exact hx.scalar.mul h

theorem submatrix (h : A.localBound v r)
    (a : ∀ D, W.idx D → Y.idx D) (b' : ∀ D, Z.idx D → X.idx D) :
    (A.submatrix a b').localBound v r :=
  h.of_entries (Uses.submatrix ..)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → X.Mat Y}
    (h : ∀ i ∈ t, (f i).localBound v r) :
    (∑ i ∈ t, f i).localBound v r :=
  Finset.sum_induction f (fun C => C.localBound v r) (fun _ _ => add) zero h

theorem nsmul (h : A.localBound v r) (n : ℕ) : (n • A).localBound v r := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem zsmul (h : A.localBound v r) (n : ℤ) : (n • A).localBound v r := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (h.nsmul _).neg

theorem mul_zero_left {A : Y.Mat Z} (h : A.localBound v 0) (h' : B.localBound v r) :
    (A*B).localBound v r := by
  simpa only [zero_add] using h.mul h'

theorem mul_zero_right {A : Y.Mat Z} (h : A.localBound v r) (h' : B.localBound v 0) :
    (A*B).localBound v r := by
  simpa only [add_zero] using h.mul h'

theorem tens_zero_left {B : Z.Mat W} (h : A.localBound v 0) (h' : B.localBound v r) :
    (A.tens B).localBound v r := by
  simpa only [zero_add] using h.tens h'

theorem tens_zero_right {B : Z.Mat W} (h : A.localBound v r) (h' : B.localBound v 0) :
    (A.tens B).localBound v r := by
  simpa only [add_zero] using h.tens h'

theorem add_sup (h : A.localBound v r) (h' : B.localBound v s) :
    (A+B).localBound v (r ⊔ s) :=
  (h.mono le_sup_left).add (h'.mono le_sup_right)

theorem fromCols {B : Z.Mat Y} (h : A.localBound v r) (h' : B.localBound v r) :
    (A.fromCols B).localBound v r := by
  rw [fromCols_eq]
  exact (h.mul_zero_right fst).add (h'.mul_zero_right snd)

theorem fromRows {B : X.Mat Z} (h : A.localBound v r) (h' : B.localBound v r) :
    (A.fromRows B).localBound v r := by
  rw [fromRows_eq]
  exact (inl.mul_zero_left h).add (inr.mul_zero_left h')

end localBound

namespace Bound
variable {b c : World → ℝ}

theorem congr (h : A.Bound b) (h' : ∀ᶠ D in dlarge, A D = B D) :
    B.Bound b :=
  h.of_entries (Uses.of_eventuallyEq h')

theorem sub (h : A.Bound b) (h' : B.Bound b) :
    (A-B).Bound b := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem transpose (h : A.Bound b) : A.transpose.Bound b :=
  h.of_entries Uses.transpose

theorem ofFn (f : ∀ D, X.idx D → Y.idx D) :
    (Mat.ofFn f).Bound 0 :=
  one.of_entries (Uses.ofFn f)

theorem reindex (f : ∀ D, X.idx D ≃ Y.idx D) :
    (Mat.reindex f).Bound 0 :=
  ofFn fun D => f D

theorem inl : (Mat.inl X Y).Bound 0 := by
  rw [inl_eq_ofFn]; exact ofFn _

theorem inr : (Mat.inr X Y).Bound 0 := by
  rw [inr_eq_ofFn]; exact ofFn _

theorem fst : (Mat.fst X Y).Bound 0 := by
  rw [← transpose_inl]; exact inl.transpose

theorem snd : (Mat.snd X Y).Bound 0 := by
  rw [← transpose_inr]; exact inr.transpose

theorem scalar {x : ℕ+ → ℂ} (h : (Mat.scalar unit x).Bound b) :
    (Mat.scalar X x).Bound b :=
  h.of_entries (Uses.scalar x)

theorem smul (h : A.Bound b) {x : ℕ+ → ℂ}
    (hx : (Mat.scalar unit x).Bound c) :
    (x • A).Bound (c+b) := by
  rw [← scalar_mul]
  exact hx.scalar.mul h

theorem submatrix (h : A.Bound b)
    (a : ∀ D, W.idx D → Y.idx D) (b' : ∀ D, Z.idx D → X.idx D) :
    (A.submatrix a b').Bound b :=
  h.of_entries (Uses.submatrix ..)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → X.Mat Y}
    (h : ∀ i ∈ t, (f i).Bound b) :
    (∑ i ∈ t, f i).Bound b :=
  Finset.sum_induction f (fun C => C.Bound b) (fun _ _ => add) zero h

theorem nsmul (h : A.Bound b) (n : ℕ) : (n • A).Bound b := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem zsmul (h : A.Bound b) (n : ℤ) : (n • A).Bound b := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul]; exact (h.nsmul _).neg

theorem mul_zero_left {A : Y.Mat Z} (h : A.Bound 0) (h' : B.Bound b) :
    (A*B).Bound b := by
  simpa only [zero_add] using h.mul h'

theorem mul_zero_right {A : Y.Mat Z} (h : A.Bound b) (h' : B.Bound 0) :
    (A*B).Bound b := by
  simpa only [add_zero] using h.mul h'

theorem tens_zero_left {B : Z.Mat W} (h : A.Bound 0) (h' : B.Bound b) :
    (A.tens B).Bound b := by
  simpa only [zero_add] using h.tens h'

theorem tens_zero_right {B : Z.Mat W} (h : A.Bound b) (h' : B.Bound 0) :
    (A.tens B).Bound b := by
  simpa only [add_zero] using h.tens h'

theorem add_sup (h : A.Bound b) (h' : B.Bound c) :
    (A+B).Bound (b ⊔ c) :=
  (h.mono le_sup_left).add (h'.mono le_sup_right)

theorem fromCols {B : Z.Mat Y} (h : A.Bound b) (h' : B.Bound b) :
    (A.fromCols B).Bound b := by
  rw [fromCols_eq]
  exact (h.mul_zero_right fst).add (h'.mul_zero_right snd)

theorem fromRows {B : X.Mat Z} (h : A.Bound b) (h' : B.Bound b) :
    (A.fromRows B).Bound b := by
  rw [fromRows_eq]
  exact (inl.mul_zero_left h).add (inr.mul_zero_left h')

end Bound

end Space.Mat
end OAI.NumberTheory.BSD.Lit

end
end
