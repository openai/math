module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Vertical

/-!
# Universally tested tape bounds

We permit *any* seminorm on tape waveforms when testing through a given cost.
This stronger notion is available because at detuned stations our tapes
come from the span of finitely many fixed profiles (before applying the
transport operators). The span and its dimension are standard before
taking a late year; they needn't be standard even at level YY.

This simplifies all-order estimates: standard linear operations preserve
the bounds even when defined with choices — e.g. arbitrary extensions of
inverse vertical derivatives from moment subspaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Weyl SchwartzMap
open scoped Matrix.Norms.Elementwise

variable [Scale] {E F : Type}

/-- Test by *every* standard seminorm, not only continuous ones. -/
def Fine [AddCommGroup E] [Module ℝ E] (a : Hy ℝ) (x : Hy E) : Prop :=
  ∀ p : Hy (Seminorm ℝ E), Std YY p → p x ≲[sub] hh ^ a

namespace Fine

variable {a b : Hy ℝ} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {x y : Hy E}

lemma mono (ok : Scale.Ok) (h : Fine a x) (e : Ev (b ≤ a)) : Fine b x :=
  fun p hp => (h p hp).trans (ok.rpow_le e)

lemma congr (h : Fine a x) (e : Ev (x = y)) : Fine a y := fun p hp =>
  .trans (.of_ev_eq (e.mono fun e => congrArg p e.symm)) (h p hp)

/-- Preservation under any standard linear map. -/
lemma map (h : Fine a x) (f : Hy (E →ₗ[ℝ] F)) (hf : Std YY f) : Fine a (f x) :=
  fun p hp => h (p.comp f) (by ustd [hp, hf])

lemma zero : Fine a (E := E) 0 := fun p _ => by simp only [map_zero]; exact .zero

lemma add (h : Fine a x) (g : Fine a y) : Fine a (x + y) := fun p hp =>
  .trans (.of_le (.of_forall (apply_nonneg ..)) (.of_forall (map_add_le_add ..)))
    ((h p hp).add (g p hp))

lemma neg (h : Fine a x) : Fine a (-x) := fun p hp =>
  .trans (.of_ev_eq (.of_forall (map_neg_eq_map ..))) (h p hp)

lemma sub (h : Fine a x) (g : Fine a y) : Fine a (x - y) :=
  (h.add g.neg).congr (.of_forall (sub_eq_add_neg ..).symm)

lemma smul (h : Fine a x) (ok : Scale.Ok) {c : Hy ℝ} (e : c ≲[CPU.sub] hh ^ b) :
    Fine (b + a) (c • x) := by
  intro p hp
  simp only [map_smul_eq_mul, Real.norm_eq_abs]
  exact (e.abs.mul (h p hp)).trans (.of_ev_eq (ok.pos.mono fun h => (Real.rpow_add h ..).symm))

omit [Scale] in
private lemma seminorm_sum_le {ι : Type} (p : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add ..).trans (add_le_add le_rfl ih)

lemma sum {ι : Type} (s : Hy (Finset ι)) (f : Hy (ι → E)) (hs : ↑s.card ≲[CPU.sub] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ s) → Fine a (f i)) : Fine a (∑ i ∈ s, f i) := by
  intro p hp
  by_cases he : Ev (s = ∅)
  · exact .trans (.of_ev_eq (he.mono fun h => by dsimp only; rw [h, Finset.sum_empty, map_zero])) .zero
  have hm : Ev (∃ i ∈ s, ∀ j ∈ s, p (f j) ≤ p (f i)) :=
    (ev_not.mpr he).mono fun hs => s.exists_max_image (fun j => p (f j)) (Finset.nonempty_iff_ne_empty.mpr hs)
  obtain ⟨i, hi⟩ := ev_exists.mp hm
  obtain ⟨hi, hm⟩ := ev_and.mp hi
  refine .trans (.of_le (.of_forall (apply_nonneg ..)) ?_) (hs.mul_left (h i hi p hp))
  exact hm.mono fun hm => (seminorm_sum_le ..).trans (by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hm)

lemma of_late (hlate : Budget.level TicketLvl ≤ CPU.sub) (hx : Std TicketLvl x) : Fine 0 x := by
  intro p hp
  have hs : Std TicketLvl (p x) := by ustd [hp.mono YY_le_TicketLvl, hx]
  simpa only [Real.rpow_zero] using hs.level_bound.mono hlate

end Fine

/-! Every standard Schwartz seminorm. -/

variable {a b : Hy ℝ}

theorem Fine.schwartz [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (𝓢(E, F))} (h : Fine a f)
    {k n : Hy ℕ} (hk : Std YY k) (hn : Std YY n) :
    SchwartzMap.seminorm ℝ k n f ≲[CPU.sub] hh ^ a :=
  h (SchwartzMap.seminorm ℝ k n) (by ustd [hk, hn])

theorem Fine.value [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (𝓢(E, F))} (h : Fine a f)
    (x : Hy E) : ‖f x‖ ≲[CPU.sub] hh ^ a :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_seminorm ℝ ..)))
    (h.schwartz (.const _) (.const _))

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (𝓢(E, F))}

theorem Fine.typed (h : Fine a f) (x : Hy E) :
    Typed 0 a (fun z => f z) x := by
  intro k hk
  refine ⟨.of_forall ((f.smooth k).contDiffAt), fun n hn => ?_⟩
  simp only [mul_zero, sub_zero]
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_iteratedFDeriv_le_seminorm ℝ ..)))
    (h.schwartz (.const _) (hk.of_le hn))

/-- Decay becomes a cost improvement off packet centers. -/
theorem Fine.typed_far (h : Fine a f) (ok : Scale.Ok)
    {x : Hy E} {r : Hy ℝ} (hx : hh ^ (-r) ≲[CPU.sub] ‖x‖)
    {N : Hy ℕ} (hN : Std YY N) :
    Typed 0 (a + N * r) (fun z => f z) x := by
  intro k hk
  refine ⟨.of_forall ((f.smooth k).contDiffAt), fun n hn => ?_⟩
  simp only [mul_zero, sub_zero]
  let d : Hy ℝ := ‖iteratedFDeriv ℝ n (⇑f) x‖
  have hx' : hh ^ (-(N * r)) ≲[CPU.sub] ‖x‖ ^ N := by
    refine .trans (.of_ev_eq ?_) (hx.pow_of_closed (sub_powers hN))
    exact ok.pos.mono fun hp => by
      rw [←Real.rpow_mul_natCast hp.le]
      simp only [neg_mul, mul_comm r]
  have hb : hh ^ (-(N * r)) * d ≲[CPU.sub] hh ^ a :=
    (hx'.mul .rfl).trans <| .trans (.of_le (.of_forall
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)))
      (.of_forall (le_seminorm ℝ ..))) (h.schwartz hN (hk.of_le hn))
  refine .trans (.of_ev_eq ?_) ((hb.mul (.refl (hh ^ (N * r)))).trans (.of_ev_eq ?_))
  · exact ok.pos.mono fun hp => by
      rw [mul_right_comm, ←Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, one_mul]
  · exact ok.pos.mono fun hp => (Real.rpow_add hp ..).symm

end

/-! ### Coordinates for actions of operator-valued coefficients

For packet estimates we separate `W` into its entries, not for purposes of
explicit combinatorics, but to use product estimates with one factor a pure
waveform. The index `ι` is a monomial and matrix entry.
-/

namespace Atomize

abbrev Idx (m n : Type) := Mono × m × n

variable {m n : Type} [Fintype m] [Fintype n]

def box (m n : Type) [Fintype m] [Fintype n] (d : ℕ) : Finset (Idx m n) :=
  Mono.box d ×ˢ Finset.univ

def cell (ι : Idx m n) : WOp m n := by
  classical
  exact WOp.single ι.1 (Matrix.single ι.2.1 ι.2.2 1)

def project (ι : Idx m n) (W : WOp m n) : ℝ :=
  W.coeff ι.1 ι.2.1 ι.2.2

section
omit [Scale]
lemma project_le (ι : Idx m n) (W : WOp m n) :
    |project ι W| ≤ ‖W‖ := by
  refine le_trans ?_ (W.norm_coeff_le ι.1)
  exact Matrix.norm_entry_le_entrywise_sup_norm (W.coeff ι.1) (i := ι.2.1) (j := ι.2.2)

lemma expand (W : WOp m n) {d : ℕ} (h : W.depth ≤ d) :
    ∑ ι ∈ box m n d, project ι W • cell ι = W := by
  classical
  rw [box, Finset.sum_product]
  refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (WOp.sum_box h)
  simp only [project, cell, ← WOp.singleₗ_apply, ← map_smul, Matrix.smul_single, smul_eq_mul,
    mul_one, ← map_sum, Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single]

lemma expand_act (W : WOp m n) {d : ℕ} (h : W.depth ≤ d) (f : Profile n) :
    ∑ ι ∈ box m n d, project ι W • (cell ι).act f = W.act f := by
  conv => rhs; rw [← expand W h]
  rw [WOp.act_sum, LinearMap.sum_apply]
  simp only [WOp.act_smul, LinearMap.smul_apply]

def projectCL (ι : Idx m n) : WOp m n →L[ℝ] ℝ :=
  ({ toFun := project ι, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    : WOp m n →ₗ[ℝ] ℝ).mkContinuous 1 fun W => by rw [one_mul]; exact project_le ι W

end

omit [Scale] in
lemma std {d : Hy ℕ} (hd : Std YY d) {ι : Hy (Idx m n)}
    (hι : Ev (ι ∈ box m n d)) : Std YY ι := by
  have hb : Std YY (id (↑(box m n d) : Set (Idx m n))) := by ustd [hd]
  exact hb.of_mem_finite (.of_forall (Finset.finite_toSet _)) hι

lemma card {d : Hy ℕ} (hd : Std YY d) :
    ↑(box m n d).card ≲[sub] 1 :=
  (Std.level_bound (by ustd [hd])).mono level_le_sub

end Atomize

open Atomize in
theorem Fine.act {m n : Type} [Fintype m] [Fintype n]
    {f : Hy (Profile n)} (hf : Fine a f) (ok : Scale.Ok)
    {W : Hy (WOp m n)} (hd : Std YY W.depth) (h : ‖W‖ ≲[CPU.sub] hh ^ b) :
    Fine (b + a) (W.act f) := by
  let d : Hy ℕ := W.depth
  refine (Fine.sum (box m n d) (fun ι => project ι W • (cell ι).act f)
    (card hd) ?_).congr (.of_forall (expand_act _ le_rfl _))
  intro ι hι
  refine (hf.map ((cell ι).act) (by ustd [std hd hι])).smul ok ?_
  exact .trans (.of_abs_le (.of_forall ((project_le ..).trans (le_abs_self _)))) h

/-! ## Band support -/

/-- Angular component in a longitudinal-angular splitting of the page. -/
def angt (x : V 3) : V 2 := fun i => x i.succ

def bandBox (R : ℝ) : Set (V 3) :=
  {x | |x 0| ∈ Set.Icc R⁻¹ R ∧ ‖angt x‖ ∈ Set.Icc R⁻¹ R}

omit [Scale] in
lemma bandBox_compact (R : ℝ) : IsCompact (bandBox R) := by
  let r := max 0 R
  refine (isCompact_closedBall (0 : V 3) r).of_isClosed_subset ?_ ?_
  · change IsClosed (((fun x : V 3 => |x 0|) ⁻¹' Set.Icc R⁻¹ R) ∩ ((fun x : V 3 => ‖angt x‖) ⁻¹' Set.Icc R⁻¹ R))
    refine (isClosed_Icc.preimage ?_).inter (isClosed_Icc.preimage ?_)
    · exact (continuous_apply 0).abs
    · exact (continuous_pi fun i => continuous_apply i.succ).norm
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_left ..)).mpr ?_
    refine Fin.cases (motive := fun i => ‖x i‖ ≤ r) (hx.1.2.trans (le_max_right ..)) fun i =>
      (norm_le_pi_norm (angt x) i).trans (hx.2.2.trans (le_max_right ..))

lemma bandBox_same {R X : Hy ℝ} (hR : R ≐[sub] 1) (hp : Ev (0 < R))
    (hx : Ev (X ∈ Set.Icc R⁻¹ R)) : X ≐[sub] 1 := by
  have hx0 : Ev (0 ≤ X) :=
    (hp.and hx).mono fun ⟨p,h⟩ => (inv_nonneg.mpr p.le).trans h.1
  refine ⟨.trans (.of_le hx0 (hx.mono fun h => h.2)) hR.1, ?_⟩
  have hi : R⁻¹ ≐[sub] 1 := by
    simpa only [Real.rpow_neg_one, inv_one] using
      hR.rpow sub_powers (.const (-1)) hp (.of_forall one_pos)
  exact hi.2.trans (.of_le (hp.mono fun p => inv_nonneg.mpr p.le) (hx.mono fun h => h.1))

variable {m n : Type} [Fintype m] [Fintype n]

/-- Printable tape bound; includes a band condition with both inner and outer
radii of subpower size in vertical frequency and in angular position. -/
structure GoodPage (a : Hy ℝ) (f : Hy (Profile n)) : Prop where
  fine : Fine a f
  box : ∃ R : Hy ℝ, R ≐[sub] 1 ∧
    Ev (0 < R ∧ tsupport (vertHat f) ⊆ bandBox R)

namespace GoodPage

variable {f g : Hy (Profile n)}

lemma vert (h : GoodPage a f) : Fine a (vertHat f) :=
  h.fine.map vertHat.toLinearMap (.const _)

lemma congr (h : GoodPage a f) (e : Ev (f = g)) : GoodPage a g := by
  obtain ⟨R,hR,H⟩ := h.box
  refine ⟨h.fine.congr e, R, hR, ?_⟩
  filter_upwards [H, e] with i u e
  rw [← e]
  exact u

lemma mono (h : GoodPage a f) (ok : Scale.Ok) (e : Ev (b ≤ a)) : GoodPage b f :=
  ⟨h.fine.mono ok e, h.box⟩

lemma band' (h : GoodPage a f) (x : Hy (V 3)) (hx : Ev (x ∈ tsupport (vertHat f))) :
    |x 0| ≐[sub] 1 ∧ ‖angt x‖ ≐[sub] 1 := by
  obtain ⟨R,hR,H⟩ := h.box
  obtain ⟨p,H⟩ := ev_and.mp H
  exact ⟨bandBox_same hR p ((H.and hx).mono fun ⟨h,hx⟩ => (h hx).1),
         bandBox_same hR p ((H.and hx).mono fun ⟨h,hx⟩ => (h hx).2)⟩

lemma band (h : GoodPage a f) (x : Hy (V 3)) (hx : Ev (vertHat f x ≠ 0)) :
    |x 0| ≐[sub] 1 ∧ ‖angt x‖ ≐[sub] 1 :=
  h.band' x (hx.mono fun hx => subset_tsupport _ hx)

lemma compact (h : GoodPage a f) : Ev (HasCompactSupport (vertHat f)) := by
  obtain ⟨R,_,H⟩ := h.box
  exact H.mono fun h => (bandBox_compact R).of_isClosed_subset (isClosed_tsupport _) h.2

lemma off_zero (h : GoodPage a f) : Ev (∀ x ∈ tsupport (vertHat f), x 0 ≠ 0) := by
  obtain ⟨_,_,H⟩ := h.box
  exact H.mono fun h _ hx => abs_pos.mp ((inv_pos.mpr h.1).trans_le (h.2 hx).1.1)

lemma localize (h : GoodPage a f) {w : Hy (Profile m)} (hw : Fine b w)
    (sub : Ev (tsupport (vertHat w) ⊆ tsupport (vertHat f))) :
    GoodPage b w := by
  obtain ⟨R,hR,H⟩ := h.box
  exact ⟨hw, R, hR, (H.and sub).mono fun ⟨h,s⟩ => ⟨h.1,s.trans h.2⟩⟩

lemma mom (h : GoodPage a f) : Ev (∀ N, Mom N f) :=
  (h.compact.and h.off_zero).mono fun ⟨hc,ho⟩ => mom_of_band hc ho

/-- Angular annulus in physical space. -/
lemma ann (h : GoodPage a f) (x : Hy (V 3)) (hx : Ev (f x ≠ 0)) :
    ‖angt x‖ ≐[sub] 1 := by
  obtain ⟨R,hR,H⟩ := h.box
  obtain ⟨p,H⟩ := ev_and.mp H
  refine bandBox_same hR p ?_
  filter_upwards [H, hx] with i h hx
  by_contra he
  have hv (t : ℝ) : vertHat f (putV x t) = 0 := by
    by_contra hv
    have := (h (subset_tsupport _ hv)).2
    apply he
    rwa [show angt (putV x t) = angt x from funext (fun i => putV_ne _ _ i.succ_ne_zero)] at this
  apply hx
  funext j
  simp only [Pi.zero_apply]
  apply Complex.ofReal_injective
  rw [vertInversion]
  simp [hv]

lemma act (h : GoodPage a f) (ok : Scale.Ok)
    {W : Hy (WOp m n)} (hd : Std YY W.depth) (hb : ‖W‖ ≲[sub] hh ^ b) :
    GoodPage (b + a) (W.act f) :=
  h.localize (h.fine.act ok hd hb) (h.mom.mono fun hm => W.tsupport_vertHat_act (hm _))

end GoodPage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
