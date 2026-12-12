module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Thin walls

For the split in r:cutmask, use masks whose clauses achieve walls around the sign
cells of the arrangement. At each point outside the cuts, as we steepen the walls
the minimum wall is eventually low. This gives low cost; instead of estimating
the rate as in the paper we simply apply dominated convergence for a measure
majorizing the Bose measures of all scales.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Filter Set Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

/-- A wall for each sign cell; a mask achieving those walls. Multiple clauses are
allowed on the same cell; we'll combine them after applying the mask. -/
structure WallMask (C : Finset Cut) (H : ℝ) where
  M : Mask
  assign : Option M.Y → Set C
  wall : Set C → PL
  convex (s) : (wall s).Cvx
  high (s) (P) : (wall s).eval P ≤ H → Fits s P
  nonneg {s} (hs : s ≠ ∅) : 0 ≤ wall s
  le_clause (c) : wall (assign c) ≤ M.clause c
  neg : M.profile 0 < 0

namespace WallMask

variable {C : Finset Cut}

open scoped Classical in
/-- Positive on the wrong side. -/
private def residual (s : Set C) (c : C) : PL :=
  let q := (Pair.mk c.val.u (-c.val.b)).pl
  if c ∈ s then -q else q

variable [Nonempty C] {s : Set C}

/-- Max violation; negative in the desired strict cell. -/
private def violation (s : Set C) : PL := finSup (residual s)

private lemma violation_convex (s : Set C) : (violation s).Cvx := by
  refine finSup_induction (fun _ _ => PL.Cvx.sup) (fun c => ?_)
  dsimp only [residual]
  split
  · rw [← Pair.pl_neg]
    exact Pair.cvx _
  · exact Pair.cvx _

private lemma violation_zero : violation (∅ : Set C) 0 < 0 := by
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simpa [residual] using c.val.pos

private lemma fits_of_neg {P : Momentum} (h : (violation s).eval P < 0) :
    Fits s P := by
  intro c
  have hr := lt_of_le_of_lt (PL.eval_mono (le_finSup (residual s) c) P) h
  dsimp only [residual] at hr
  have ha : (c.val.b : EReal) + (-c.val.b : ℝ) = 0 := by rw [← EReal.coe_add]; simp
  split_ifs at hr ⊢
  · rw [PL.eval_neg, PL.eval_pair] at hr
    by_contra! hle
    apply hr.not_ge
    simpa using EReal.neg_le_neg_iff.mpr ((add_le_add_left hle _).trans_eq ha)
  · rw [PL.eval_pair] at hr
    by_contra! hle
    exact hr.not_ge (ha.ge.trans (add_le_add_left hle _))

omit [Nonempty C] in
private def sign (C : Finset Cut) (x : Plane) : Set C :=
  {c | c.val.b < ⟪c.val.u, x⟫}

private lemma violation_sign (x : Plane) :
    violation (sign C x) x ≤ 0 := by
  rw [violation, PL.finSup_apply]
  apply finSup_le
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;> simp [h, Pair.apply_def] <;> linarith

private lemma violation_sign_ae :
    ∀ᵐ x ∂radial, violation (sign C x) x < 0 := by
  have h : ∀ᵐ x ∂radial, ∀ c : C, ⟪c.val.u, x⟫ ≠ c.val.b :=
    eventually_all.mpr fun c => ae_inner_ne_radial _ c.val.pos.ne'
  filter_upwards [h] with x hx
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;>
    simp only [h, ite_true, ite_false, PL.neg_apply, Pair.pl_apply, Pair.mk_apply] <;>
    rcases (hx c).lt_or_gt with h | h <;> linarith

private def steep (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  (n : ℝ) • violation s + PL.const (H + 1)

open scoped Classical in
private def target (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  if s = ∅ then steep H n s else steep H n s ⊔ 0

variable {H : ℝ} {n : ℕ}

private lemma target_convex : (target H n s).Cvx := by
  have h : (steep H n s).Cvx :=
    ((violation_convex s).smul (by positivity)).add (PL.cvx_const _)
  unfold target
  split
  · exact h
  · exact h.sup PL.cvx_zero

private lemma target_high {P : Momentum} (h : (target H n s).eval P ≤ H) :
    Fits s P := by
  have le : steep H n s ≤ target H n s := by
    unfold target
    split
    · exact le_rfl
    · exact le_sup_left
  have hb := (PL.eval_mono le P).trans h
  rw [steep, PL.eval_add_const, PL.eval_smul] at hb
  apply fits_of_neg
  by_contra! hn
  exact hb.not_gt ((EReal.coe_lt_coe_iff.mpr (lt_add_one H)).trans_le
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hn)))

private lemma target_le {x : Plane} {a : ℝ} (ha : 0 ≤ a)
    (h : n * violation s x + (H + 1) ≤ a) :
    target H n s x ≤ a := by
  unfold target
  split
  · exact h
  · exact max_le h ha

private lemma steep_eventually (H : ℝ) {a : ℝ} (ha : a < 0) :
    ∀ᶠ n : ℕ in atTop, n * a + (H + 1) ≤ -1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((-1 - (H + 1)) / a))] with n hn
  exact le_sub_iff_add_le.mp ((div_le_iff_of_neg ha).mp hn)

private lemma err_mem (n : ℕ) :
    0 < 1 / (n + 1 : ℝ) ∧ 1 / (n + 1 : ℝ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩

private lemma cheap_index {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (f : ℕ → PL)
    (hi : ∀ n (s : Set C) x, f n x < target H n s x + 1 / (n + 1 : ℝ)) :
    ∃ n, f n 0 < 0 ∧ ∀ t, (∫ x, max (f n x) 0 ∂(bose t)) ≤ ε := by
  let F n x := max (f n x) 0
  have nn (n x) : 0 ≤ F n x := le_max_right ..
  have mf n : AEStronglyMeasurable (F n) radial :=
    ((f n).continuous.max continuous_const).aestronglyMeasurable
  -- Away from the cuts, use the sign cell; its maximum violation is negative.
  have lim : ∀ᵐ x ∂radial, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [violation_sign_ae (C := C)] with x hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => nn n x) ?_
    filter_upwards [steep_eventually H hx] with n hn
    exact max_le ((hi n _ x).le.trans
      (add_le_of_nonpos_left (target_le le_rfl (hn.trans (by norm_num))))) (err_mem n).1.le
  -- Domination: the sign cell always gives a constant upper bound, and near zero
  -- the central wall gives strict negativity uniformly.
  let v := violation (∅ : Set C)
  obtain ⟨a, ha, ha'⟩ := exists_between (show v 0 < 0 from violation_zero)
  let A := {x | a ≤ v x}
  have cl : IsClosed A := isClosed_le continuous_const v.continuous
  have fin := radial_lt_top (cl.isOpen_compl.mem_nhds ha.not_ge)
  let b := A.indicator (fun _ => H + 1 + 1)
  have ib : Integrable b radial :=
    (integrable_indicator_iff cl.measurableSet).mpr (integrableOn_const fin.ne)
  have neg : ∀ᶠ n in atTop, ∀ x ∉ A, f n x < 0 := by
    filter_upwards [steep_eventually H ha'] with n hn x hx
    apply (hi n ∅ x).trans_le
    have hb : target H n (∅ : Set C) x ≤ -1 := by
      rw [target, ite_eq_left rfl]
      refine le_trans ?_ hn
      exact add_le_add (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity)) le_rfl
    simpa using add_le_add hb (err_mem n).2
  have bd : ∀ᶠ n in atTop, ∀ᵐ x ∂radial, ‖F n x‖ ≤ b x := by
    filter_upwards [neg] with n hn
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (nn n x)]
    by_cases hx : x ∈ A
    · unfold b
      rw [indicator_of_mem hx]
      refine max_le ((hi n (sign C x) x).le.trans (add_le_add ?_ (err_mem n).2))
        (by positivity)
      exact target_le (by positivity) (add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (violation_sign x)))
    · unfold b
      rw [indicator_of_notMem hx]
      exact max_le (hn x hx).le le_rfl
  -- Pass to integrals.
  have conv := tendsto_integral_filter_of_dominated_convergence b (f := fun _ => 0)
    (.of_forall mf) bd ib lim
  rw [integral_zero] at conv
  obtain ⟨n, hn, hb, he⟩ := (neg.and (bd.and (conv.eventually (ge_mem_nhds hε)))).exists
  refine ⟨n, hn 0 ha.not_ge, fun t => ?_⟩
  exact (integral_mono_measure (bose_le_radial t) (.of_forall (nn n))
    (ib.mono' (mf n) hb)).trans he

/-- Make a wall mask of arbitrarily low cost against zero. -/
lemma exists_cheap {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ W : WallMask C H, ∀ t, (∫ x, max (W.M.profile x) 0 ∂(bose t)) ≤ ε := by
  choose M assign lo hi using fun n => Mask.exists_approx (fun s : Set C =>
    target H n s + PL.const (1 / (n + 1 : ℝ))) (err_mem n).1
  obtain ⟨n, hn, hc⟩ := cheap_index hH hε (fun i => (M i).profile) hi
  refine ⟨{ M := M n
            assign := assign n
            wall := target H n
            convex := fun _ => target_convex
            high := fun _ _ => target_high
            nonneg := fun {s} hs => by rw [target, ite_eq_right hs]; exact le_sup_right
            le_clause := fun c x => by simpa using lo n c x
            neg := hn }, hc⟩

/-! ### Applying the mask -/

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  (W : WallMask C H) {x : Signal R L X} {j : W.M.Y → X}

omit [Nonempty C]

lemma assign_head : W.assign none = ∅ := by
  by_contra h
  have hz := ((W.nonneg h).trans (W.le_clause none)) 0
  apply W.neg.not_ge
  simpa using hz

open Bose in
lemma resolve (ha : W.M.Applied T j x) (hx : T.Taps x 0) :
    ∃ u : Set C → Signal R L X, Resolution T H x u := by
  classical
  let u (s : Set C) := ∑ c with W.assign c = s, W.M.share j x c
  have wall (s) : T.Tapped (u s) (W.wall s) := by
    refine .sum (W.convex s) ?_
    intro c hc
    rw [← (Finset.mem_filter.mp hc).2]
    exact (ha.tappedShare c).mono (W.convex _) (W.le_clause c)
  have sum : ∑ s, u s = x := (Finset.sum_fiberwise ..).trans (W.M.sum_share j x)
  have side (s) (hs : s ≠ ∅) : T.Taps (u s) 0 :=
    (wall s).2 _ (by rw [Pair.pl_zero]; exact W.nonneg hs)
  have taps (s) : T.Taps (u s) 0 := by
    rcases ne_or_eq s ∅ with hs | rfl
    · exact side s hs
    · rw [← sum, ← Finset.add_sum_erase _ u (Finset.mem_univ ∅)] at hx
      simpa only [add_sub_cancel_right] using
        hx.sub (.sum (s := Finset.univ.erase ∅) (z := u)
          (fun s hs => side s (Finset.mem_erase.mp hs).1))
  refine ⟨u, sum, fun s => ⟨?_, ?_⟩⟩
  · have ht := (taps s).tapped
    rw [Pair.pl_zero] at ht
    exact ⟨_, (wall s).sup ht, le_sup_right,
      fun P hp => W.high s P ((PL.eval_mono le_sup_left P).trans hp)⟩
  · intro hs l
    unfold u
    rw [Finset.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    rintro (_ | y) hc
    · exact (hs (((Finset.mem_filter.mp hc).2).symm.trans W.assign_head)).elim
    · simp [Signal.var]

end WallMask

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
