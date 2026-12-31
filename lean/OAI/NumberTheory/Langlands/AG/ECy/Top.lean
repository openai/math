module

public import OAI.NumberTheory.Langlands.AG.TopAPI

/-! # Top étale cycles: descent, evaluation and pullback -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.ECy

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
variable [ChartDimAPI k] [ECyAPI k]
variable {X Y U V : Space k} {n : ℤ}

section
variable (hx : Charted X) (hd : DimLE X n) {z z' : ECy X n}
include hx hd

omit [ChartDimAPI k] in
/-- Read a coefficient on a chart; in particular no normalization
ambiguity for testing vanishing, equality or sign. -/
lemma coeff_eq_on_chart {u : U ⟶ X} (hu : PQPChart u) (p : U.Pt) (hp : HasDim p n) :
    coeff (ptMap u p) z = coeff (ptMap u p) z' ↔
      topCoeff U p (eval u z) = topCoeff U p (eval u z') := by
  obtain ⟨r, hr, h⟩ := coeff_eval hx hd hu p hp
  rw [h, h, mul_right_inj' hr.ne']

lemma eval_eq_iff {u : U ⟶ X} (hu : PQPChart u) :
    eval u z = eval u z' ↔
      ∀ x ∈ Set.range (ptMap u), HasDim x n → coeff x z = coeff x z' := by
  constructor
  · rintro e _ ⟨p, rfl⟩ hp
    rw [coeff_eq_on_chart hx hd hu p ((hu.hasDim hx _).mp hp), e]
  · intro h
    refine topCoeff_ext hu.domain (hu.dimLE hx hd) (eval_grade ..) (eval_grade ..)
      fun p hp => (coeff_eq_on_chart hx hd hu p hp).mp ?_
    exact h _ ⟨p, rfl⟩ ((hu.hasDim hx _).mpr hp)

lemma ext_coeff (h : ∀ x, HasDim x n → coeff x z = coeff x z') : z = z' :=
  ext fun _ _ hu => (eval_eq_iff hx hd hu).mpr (fun x _ => h x)

/-- Evaluation injective on any chart meeting all top points. -/
lemma eval_injective {u : U ⟶ X} (hu : PQPChart u) (hs : Hits u n) :
    Function.Injective (eval u (n := n)) :=
  fun _ _ e => ext_coeff hx hd fun _ h => (eval_eq_iff hx hd hu).mp e _ (hs h) h

/-- Coordinate linear isomorphism with profiles indexed on the top points. -/
noncomputable def equivProfile : ECy X n ≃ₗ[ℚ] ({x : X.Pt // HasDim x n} → ℚ) :=
  LinearEquiv.ofBijective (LinearMap.pi (fun x => coeff x.val)) (by
    classical
    constructor
    · intro z z' e
      exact ext_coeff hx hd fun x h => congrFun e ⟨x, h⟩
    · intro a
      obtain ⟨z, hz⟩ := exists_coeff hx hd fun x => if h : HasDim x n then a ⟨x, h⟩ else 0
      exact ⟨z, funext fun x => (hz _ x.prop).trans (dite_eq_left x.prop)⟩)

omit [ChartDimAPI k] in
lemma le_coeff_on_chart {u : U ⟶ X} (hu : PQPChart u) (p : U.Pt) (hp : HasDim p n) :
    0 ≤ coeff (ptMap u p) z ↔ 0 ≤ topCoeff U p (eval u z) := by
  obtain ⟨r, hr, h⟩ := coeff_eval hx hd hu p hp
  rw [h, mul_nonneg_iff_of_pos_left hr]

omit [ChartDimAPI k] in
lemma pos_coeff_on_chart {u : U ⟶ X} (hu : PQPChart u) (p : U.Pt) (hp : HasDim p n) :
    0 < coeff (ptMap u p) z ↔ 0 < topCoeff U p (eval u z) := by
  obtain ⟨r, hr, h⟩ := coeff_eval hx hd hu p hp
  rw [h, mul_pos_iff_of_pos_left hr]

lemma Effective.eval {u : U ⟶ X} (hu : PQPChart u) (h : Effective z) (p) (hp : HasDim p n) :
    0 ≤ topCoeff U p (eval u z) :=
  (le_coeff_on_chart hx hd hu p hp).mp (h _ ((hu.hasDim hx _).mpr hp))

lemma Effective.of_eval {u : U ⟶ X} (hu : PQPChart u) (hs : Hits u n)
    (h : ∀ p, HasDim p n → 0 ≤ topCoeff U p (ECy.eval u z)) : Effective z := by
  intro x hx'
  obtain ⟨p, rfl⟩ := hs hx'
  have hp := (hu.hasDim hx _).mp hx'
  exact (le_coeff_on_chart hx hd hu p hp).mpr (h p hp)

lemma Positive.eval {u : U ⟶ X} (hu : PQPChart u) (h : Positive z) (p) (hp : HasDim p n) :
    0 < topCoeff U p (eval u z) :=
  (pos_coeff_on_chart hx hd hu p hp).mp (h _ ((hu.hasDim hx _).mpr hp))

lemma Positive.of_eval {u : U ⟶ X} (hu : PQPChart u) (hs : Hits u n)
    (h : ∀ p, HasDim p n → 0 < topCoeff U p (ECy.eval u z)) : Positive z := by
  intro x hx'
  obtain ⟨p, rfl⟩ := hs hx'
  have hp := (hu.hasDim hx _).mp hx'
  exact (pos_coeff_on_chart hx hd hu p hp).mpr (h p hp)

end

section Descent

variable (hx : Charted X) (hd : DimLE X n)
include hx hd

/-- Interpolate the value at one point of a chart. -/
lemma interpolate {u : U ⟶ X} (hu : PQPChart u) (p : U.Pt) (hp : HasDim p n) (c : ℚ) :
    ∃ z : ECy X n, topCoeff U p (eval u z) = c := by
  obtain ⟨r, hr, h⟩ := coeff_eval hx hd hu p hp
  obtain ⟨z, hz⟩ := exists_coeff hx hd fun _ => c / r
  exact ⟨z, by rw [h, hz _ ((hu.hasDim hx _).mpr hp), mul_div_cancel₀ c hr.ne']⟩

/-- Glue chart classes with the same pullbacks on each pairwise product.
The charts need not cover, though of course uniqueness needs them to meet
all top points. -/
lemma glue {ι : Type*} {U : ι → Space k} {u : ∀ i, U i ⟶ X}
    (hu : ∀ i, PQPChart (u i))
    (c : ∀ i, CH (U i)) (hc : ∀ i, c i ∈ grade (U i) n)
    (h : ∀ i j, etPull (pb.fst (u i) (u j)) (c i) = etPull (pb.snd (u i) (u j)) (c j)) :
    ∃ z : ECy X n, ∀ i, eval (u i) z = c i := by
  have step (x : X.Pt) : ∃ z : ECy X n, HasDim x n →
      ∀ i p, ptMap (u i) p = x → topCoeff _ p (eval (u i) z) = topCoeff _ p (c i) := by
    by_cases H : HasDim x n ∧ ∃ i q, ptMap (u i) q = x
    swap
    · exact ⟨0, fun hx i p e => (H ⟨hx, i, p, e⟩).elim⟩
    obtain ⟨hx', j, q, rfl⟩ := H
    obtain ⟨z, hz⟩ := interpolate hx hd (hu j) q
      (((hu j).hasDim hx _).mp hx') (topCoeff _ q (c j))
    refine ⟨z, fun _ i p e => ?_⟩
    have s := pb.isPullback (u i) (u j)
    obtain ⟨r, rfl, rfl⟩ := s.exists_pt _ _ e
    have hf := (hu j).base ((hu i).domain.rep hx _) s
    have hg := (hu i).base ((hu j).domain.rep hx _) s.flip
    have hw := hg.comp (hu j).etale
    have hr : HasDim r n := (hw.hasDim hx _).mp (by rwa [ptMap_comp])
    obtain ⟨a, ha, h₁⟩ := topCoeff_etPull hf.domain (hu i).domain hf.etale
      ((hu i).dimLE hx hd) r hr
    obtain ⟨b, -, h₂⟩ := topCoeff_etPull hg.domain (hu j).domain hg.etale
      ((hu j).dimLE hx hd) r hr
    apply mul_left_cancel₀ ha.ne'
    rw [← h₁ _ (eval_grade ..), ← h₁ _ (hc i), h, compat hw (hu i) _ s.w,
      ← compat hw (hu j) _ rfl, h₂ _ (eval_grade ..), h₂ _ (hc j), hz]
  choose w hw using step
  obtain ⟨z, hz⟩ := exists_coeff hx hd fun x => coeff x (w x)
  refine ⟨z, fun i => topCoeff_ext (hu i).domain ((hu i).dimLE hx hd)
    (eval_grade ..) (hc i) (fun p hp => ?_)⟩
  have hx' := ((hu i).hasDim hx _).mpr hp
  rw [← hw _ hx' i p rfl]
  exact (coeff_eq_on_chart hx hd (hu i) p hp).mp (hz _ hx')

lemma glue_single {u : U ⟶ X} (hu : PQPChart u)
    {c : CH U} (hc : c ∈ grade U n)
    (h : etPull (pb.fst u u) c = etPull (pb.snd u u) c) :
    ∃ z : ECy X n, eval u z = c := by
  obtain ⟨z, hz⟩ := glue hx hd (fun _ : Unit => hu) (fun _ => c) (fun _ => hc) (fun _ _ => h)
  exact ⟨z, hz ()⟩

end Descent

section Pull

variable (hx : Charted X) (hy : Charted Y) {f : Y ⟶ X} (hf : Etale f) (hd : DimLE X n)
include hx hy hf hd

lemma coeff_pull (y : Y.Pt) (hy' : HasDim y n) :
    ∃ r : ℚ, 0 < r ∧ ∀ z : ECy X n,
      coeff y (pull f z) = r * coeff (ptMap f y) z := by
  obtain ⟨V, v, hv, hs⟩ := hy.atlas
  obtain ⟨p, rfl⟩ := hs y
  have hp := (hv.hasDim hy _).mp hy'
  obtain ⟨a, ha, h₁⟩ := coeff_eval hy (hy.dimLE_etale hx hf hd) hv p hp
  obtain ⟨b, hb, h₂⟩ := coeff_eval hx hd (hv.comp hf) p hp
  refine ⟨_, mul_pos (inv_pos.mpr ha) hb, fun z => ?_⟩
  rw [mul_assoc, ← ptMap_comp, ← h₂, ← eval_pull hf hv, h₁, inv_mul_cancel_left₀ ha.ne']

lemma Effective.pull {z : ECy X n} (hz : Effective z) : Effective (pull f z) := by
  intro y hy'
  obtain ⟨r, hr, h⟩ := coeff_pull hx hy hf hd y hy'
  rw [h]
  exact mul_nonneg hr.le (hz _ ((hy.hasDim_etale hx hf _).mpr hy'))

lemma Positive.pull {z : ECy X n} (hz : Positive z) : Positive (pull f z) := by
  intro y hy'
  obtain ⟨r, hr, h⟩ := coeff_pull hx hy hf hd y hy'
  rw [h]
  exact mul_pos hr (hz _ ((hy.hasDim_etale hx hf _).mpr hy'))

lemma pull_injective (hs : Hits f n) : Function.Injective (pull f (n := n)) := by
  intro z z' e
  refine ext_coeff hx hd fun x hx' => ?_
  obtain ⟨y, rfl⟩ := hs hx'
  obtain ⟨r, hr, h⟩ := coeff_pull hx hy hf hd y ((hy.hasDim_etale hx hf _).mp hx')
  apply mul_left_cancel₀ hr.ne'
  rw [← h, ← h, e]

lemma pull_surjective (hi : Function.Injective (ptMap f)) :
    Function.Surjective (pull f (n := n)) := by
  choose! r hr h using coeff_pull hx hy hf hd
  intro w
  obtain ⟨z, hz⟩ := exists_coeff hx hd
    (Function.extend (ptMap f) (fun y => coeff y w / r y) 0)
  refine ⟨z, ext_coeff hy (hy.dimLE_etale hx hf hd) (fun y hy' => ?_)⟩
  rw [h y hy', hz _ ((hy.hasDim_etale hx hf _).mpr hy'), hi.extend_apply,
    mul_div_cancel₀ _ (hr y hy').ne']

end Pull

end OAI.NumberTheory.Langlands.AG.ECy
