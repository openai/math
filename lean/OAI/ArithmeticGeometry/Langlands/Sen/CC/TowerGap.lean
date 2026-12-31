module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Mode

/-!
# Uniform gap across the tower

Finite sums in powers 0 through p−1 of the next Y are dense at the
next stage. On these sums apply the mode result and the recovery bound
to get upper and lower gap across the two stages. Costs for one step
are bounded by a negative power of q, so total costs are bounded.

-/

public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF

variable [Theory] [Estimates] {p : ℕ} [hp : Fact p.Prime] {I : Region} [Good I]
  {g : Gp p} {n b : ℕ}

private def expand (m : ℕ) : (Fin p → A p I) →+ A p I where
  toFun c := ∑ i : Fin p, Y p I (m+1) ^ (i : ℕ) * c i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]

omit [Estimates] in
private lemma single (x : A p I) :
    expand n (Pi.single (0 : Fin p) x) = x := by
  change (∑ i : Fin p, Y p I (n+1) ^ (i : ℕ) * (Pi.single (0 : Fin p) x : Fin p → A p I) i) = x
  simp [Pi.single_apply]

omit [Estimates] in
private lemma expand_bound {c : Fin p → A p I} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i, ‖c i‖ ≤ r) :
    ‖expand n c‖ ≤ r := by
  change ‖∑ i : Fin p, Y p I (n+1) ^ (i : ℕ) * c i‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i _ ↦ ?_
  refine (norm_mul_le ..).trans ?_
  rw [norm_pow_eq, norm_Y, one_pow, one_mul]
  exact hc i

omit [Theory] [Estimates] in
private lemma power_expand {K R₀ : Type} [CommRing K] [CommRing R₀] [Algebra K R₀]
    (R : Subalgebra K R₀) (y : R₀) (yp : y^p ∈ R) :
    ∃ S : Subalgebra K R₀, R ≤ S ∧ y ∈ S ∧
      ∀ ⦃w⦄, w ∈ S → ∃ c : Fin p → R₀, (∀ i, c i ∈ R) ∧ ∑ i : Fin p, y ^ (i : ℕ) * c i = w := by
  refine ⟨(Algebra.adjoin R {y}).restrictScalars K,
    fun z hz ↦ (Algebra.adjoin R {y}).algebraMap_mem (⟨z, hz⟩ : R),
    show y ∈ Algebra.adjoin R {y} from Algebra.subset_adjoin rfl, ?_⟩
  intro w hw
  change w ∈ (Algebra.adjoin R {y}).toSubmodule at hw
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure] at hw
  let L := Submodule.span R (Set.range fun i : Fin p ↦ y ^ (i : ℕ))
  have hw' : w ∈ L := by
    refine Submodule.span_le.mpr ?_ hw
    rintro _ ⟨k, rfl⟩
    change y^k ∈ L
    rw [← Nat.mod_add_div k p, pow_add, pow_mul, mul_comm]
    exact L.smul_mem ⟨_, R.pow_mem yp (k / p)⟩
      (Submodule.subset_span ⟨⟨_, Nat.mod_lt k hp.out.pos⟩, rfl⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hw'
  refine ⟨fun i ↦ (c i).val, fun i ↦ (c i).property, ?_⟩
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

private lemma dense_expand (h : High p I n) {x} (hx : x ∈ stage p I (n+1)) :
    x ∈ closure {y | ∃ c : Fin p → A p I, (∀ i, c i ∈ stage p I n) ∧ expand n c = y} := by
  let R := stage p I n
  let y := Y p I (n+1)
  have yp : y^p ∈ R := by unfold y; rw [Y_succ]; exact Y_mem _ _ _
  obtain ⟨S, le, hs, all⟩ := power_expand R y yp
  have ht : T p I (n+1) ∈ S := S.sub_mem hs S.one_mem
  let z := Ring.inverse (T p I n)
  have hz : z ∈ S := le (Ti_mem _ _ _)
  have hi : Ring.inverse (T p I (n+1)) ∈ S := by
    have e : ((∑ i ∈ Finset.range p, y^i) * T p I (n+1)) * z = 1 := by
      change ((∑ i ∈ Finset.range p, y^i) * (y - 1)) * z = 1
      rw [geom_sum_mul]
      unfold y
      rw [Y_succ]
      exact Ring.mul_inverse_cancel _ h.unit
    rw [mul_comm _ (T p I (n+1)), mul_assoc] at e
    rw [inverse_eq _ e]
    exact S.mul_mem (S.sum_mem fun _ _ ↦ S.pow_mem hs _) hz
  have hx' : x ∈ S.topologicalClosure :=
    stage_le S.topologicalClosure isClosed_closure (subset_closure ht) (subset_closure hi) hx
  refine closure_mono ?_ hx'
  exact all

namespace Step

variable (hg : Step g b) (h : High p I n)

include hg in
omit [Estimates] in
private lemma diff_expand (c : Fin p → A p I) :
    diff g (expand (n+b) c) = expand (n+b) (fun i ↦ mode g I n i (c i)) := by
  simp only [expand, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, hg.diff_mode]

omit [Theory] [Estimates] in
private lemma sq_ge_one (p : ℕ) [Fact p.Prime] {u : ℝ} (hu : 0 < u) (n : ℕ) :
    1 ≤ (q p n u)⁻¹ ^ 2 :=
  one_le_pow₀ ((one_le_inv₀ (q_pos ..)).mpr (q_lt p n hu).le)

include hg h

private lemma gap_step {u : ℝ} (hu : 0 < u) (hu' : ∀ s ∈ I, s ≤ u) :
    Gap (E := A p I) (diff g) (stage p I (n+b)) (stage p I (n+b+1)) ((q p (n+1) u)⁻¹ ^ 2) := by
  have hm := h.mono (Nat.le_add_right n b)
  let R := stage p I (n+b)
  let B := (q p (n+1) u)⁻¹
  have hB : 1 ≤ B := (one_le_inv₀ (q_pos ..)).mpr (q_lt p _ hu).le
  have recov (c) (hc : ∀ i, c i ∈ R) {r} (hr : ‖expand (n+b) c‖ ≤ r) (i) :
      ‖c i‖ ≤ B * r :=
    (hm.Y_recovery hu' c hc i).trans (mul_le_mul
      (inv_anti₀ (q_pos ..) (q_mono p hu (by have := hg.large; omega)))
      hr (norm_nonneg _) (by linarith))
  have mode' (i : Fin p) (hi : i ≠ 0) :=
    hg.mode_result h hu'
      (show 0 < i.val from Nat.pos_of_ne_zero (fun e ↦ hi (Fin.ext (by rw [Fin.val_zero, e])))) i.isLt
  intro x hx
  refine GapAt.closure (diff_norm g) (sq_ge_one p hu _) ?_ (dense_expand hm hx)
  rintro _ ⟨c, hc, rfl⟩
  constructor
  · intro r ε hr hn hε
    let z := c 0
    have ex (i : Fin p) : ∃ y ∈ R,
        mode g I n i y + (Pi.single (0 : Fin p) z : Fin p → A p I) i = c i ∧
          ‖y‖ ≤ B ^ 2 * r := by
      by_cases hi : i = 0
      · subst i
        exact ⟨0, R.zero_mem, by simp [z], by rw [norm_zero]; positivity⟩
      obtain ⟨y, hy, ey⟩ := (mode' i hi).2 _ (hc i)
      refine ⟨y, hy, by simp [ey, hi], ((mode' i hi).1 y hy).trans ?_⟩
      rw [ey, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (recov c hc hn i) (show 0 ≤ B by linarith)
    choose y hy ey ny using ex
    refine ⟨expand (n+b) y, ?_, z, hc 0, ?_, expand_bound (by positivity) ny,
      (recov c hc hn 0).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide)) hr.le)⟩
    · change (∑ i : Fin p, Y p I (n+b+1) ^ (i : ℕ) * y i) ∈ stage p I (n+b+1)
      exact (stage ..).sum_mem fun i _ ↦
        (stage ..).mul_mem ((stage ..).pow_mem (Y_mem _ _ _) _) (hm.le_succ (hy i))
    · have e : (fun i : Fin p ↦ mode g I n i (y i)) + Pi.single 0 z = c := funext ey
      rw [hg.diff_expand, ← single (n := n+b) z, ← map_add, e, sub_self, norm_zero]
      exact hε.le
  · intro r z hr hz hn
    refine ⟨c 0, hc 0, ?_⟩
    rw [← single (n := n+b) (c 0), ← map_sub]
    refine expand_bound (by positivity) fun i ↦ ?_
    rw [Pi.sub_apply]
    by_cases hi : i = 0
    · rw [hi, Pi.single_eq_same, sub_self, norm_zero]
      positivity
    rw [Pi.single_eq_of_ne hi, sub_zero, sq, mul_assoc]
    refine ((mode' i hi).1 _ (hc i)).trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ B by linarith))
    rw [hg.diff_expand, ← single (n := n+b) z, ← map_sub] at hn
    change z ∈ R at hz
    simpa [hi] using recov _ (fun j ↦ R.sub_mem (hg.mode_mem h _ (hc j))
      (by by_cases hj : j = 0 <;> simp [hj, hz])) hn i

private lemma gap_iter {u : ℝ} (hu : 0 < u) (hu' : ∀ s ∈ I, s ≤ u) (k : ℕ) :
    Gap (E := A p I) (diff g) (stage p I (n+b)) (stage p I (n+b+k)) ((q p n u)⁻¹ ^ 2) := by
  induction k generalizing n with
  | zero =>
    exact (gap_refl (stage ..).zero_mem).weaken (sq_ge_one p hu _)
  | succ k ih =>
    have hm := h.mono (Nat.le_add_right n b)
    specialize ih h.succ
    rw [add_right_comm n 1] at ih
    rw [show n+b+k.succ = n+b+1+k by omega]
    have ge := sq_ge_one p hu (n+1)
    refine ((hg.gap_step h hu hu').trans ih (diff_norm g) ge ge hm.le_succ
      (hm.succ.stage_mono (by omega)) (fun _ _ ↦ (stage ..).add_mem)).weaken ?_
    rw [← q_succ p n u, ← inv_pow, pow_right_comm _ p, ← sq]
    exact pow_le_pow_right₀ ge hp.out.two_le

variable [AxAPI] [TiltDense]

theorem gap :
    Gap (E := A p I) (diff g) (stage p I (n+b)) (fixed p I) ((p : ℝ) ^ 2) := by
  obtain ⟨a, -, u, hu, bd⟩ := bounds I
  have le : (q p n u)⁻¹ ^ 2 ≤ (p : ℝ) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (q_pos ..).le)
      (by simpa using inv_anti₀ (inv_pos.mpr (ppos p)) (h u hu).le) _
  have hm := h.mono (Nat.le_add_right n b)
  intro x hx
  refine GapAt.closure (diff_norm g) (one_le_pow₀ (pone p).le) ?_ (hm.dense_stage hx)
  intro y hy
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
  exact (hg.gap_iter h (I.pos hu) (fun s hs ↦ (bd s hs).2) k y hk).mono
    (hm.mono (Nat.le_add_right _ k)).le_fixed le

end Step

end OAI.ArithmeticGeometry.Langlands.Sen.CC
