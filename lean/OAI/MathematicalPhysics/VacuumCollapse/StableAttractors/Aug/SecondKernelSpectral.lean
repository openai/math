module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelUnstable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SpectralMemo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral -- internal
import Mathlib.Analysis.Normed.Algebra.GelfandFormula -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BranchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Mixed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompactAt -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Real non-decaying modes

The dimension can only drop in local continuation of periodic solutions.
If it doesn't drop, the subspace can be continued smoothly as well,
with a controlled loss of regularity for projection onto it.

* Basic API in `Play.Host`: `unstable_finite`, `take_unstable`, `part_mon`,
  `backward`, `stable_power`, `nodecay`, `stable_iff_dim`
* `Near.finrank_le`: semicontinuity of dimension
* `Branch.frame`: the smooth trivialization
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

-- Also short-circuit the instance search frequently run over real operators.

@[reducible] local instance (priority := 3000) clmRealSpace (E F : Type)
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

-- Extend `SpectralMemo` with the unstable space.

namespace SpectralMemo

variable (c : Source.Config) (p : Play c)

memo_spectral_space p.Unstable

end SpectralMemo

open Set Filter Topology
open Source (Config)
open scoped SpectralMemo
open Aug renaming work_working → wk -- internal

variable {c : Config} {p : Play c}

local notation "w" => (work c)
local notation "R" => (HScale.reality (level c) (work c))
local notation "A" => (p.mono (work c))
local notation "P" => (outerProj (p.mono (work c)) 1)

-- begin internal

private theorem cle_coe_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (n : ℕ) : ⇑(T^n) = T^[n] :=
  hom_coe_pow _ rfl (fun _ _ => rfl) _ _

-- end internal

/-! ## Basic real spectrum -/

namespace Play.Host
variable [c.Ready] (hp : p.Host)
include hp

-- begin internal

private theorem gap : LeftGap A 1 := (hp.mono_quasi wk).left

private theorem fixed (b : p.Unstable) : P b.val = b.val := by
  obtain ⟨x, hx⟩ := b.property.2
  change P x = _ at hx
  rw [← hx, ← mul_apply_eq_comp, hp.gap.idempotent]

-- end internal

theorem unstable_finite : FiniteDimensional ℝ p.Unstable := /-impl-/ by
  have := (hp.mono_quasi wk).finite
  have : FiniteDimensional ℝ ((P).range.restrictScalars ℝ) :=
    FiniteDimensional.trans ℝ ℂ (P).range
  exact Submodule.finiteDimensional_of_le inf_le_right

theorem act_val (b : p.Unstable) : (p.act b).val = p.mono (work c) b.val := /-impl-/ by
  suffices ∃ L : p.Unstable ≃L[ℝ] p.Unstable, ∀ b, (L b).val = A b.val from
    Classical.epsilon_spec this b
  have := hp.unstable_finite
  have h (x : p.Unstable) : A x.val ∈ p.Unstable := by
    refine ⟨(R).mem_real.mpr ?_, A x.val, ?_⟩
    · rw [← hp.mono_conj wk, (R).mem_real.mp x.property.1]
    · change P (A x.val) = _
      rw [← mul_apply_eq_comp, ← hp.gap.commute.eq, mul_apply_eq_comp, hp.fixed]
  let L := ((((A).restrictScalars ℝ).comp p.Unstable.subtypeL).codRestrict _ h).toLinearMap
  have hi : Function.Injective L := by
    intro x y he
    have he : A x.val = A y.val := congrArg Subtype.val he
    apply Subtype.ext
    rw [← hp.fixed x, ← hp.fixed y, ← hp.gap.outerInv_mul, mul_apply_eq_comp, he]
    rfl
  have hL : Function.Bijective L := ⟨hi, LinearMap.surjective_of_injective hi⟩
  exact ⟨(LinearEquiv.ofBijective L hL).toContinuousLinearEquiv, fun _ => rfl⟩

theorem take_val (x : Space c (work c)) :
    (p.take x).val = (R).reEnd (P x) := /-impl-/ by
  have hm (x : Space c w) : (R).reEnd (P x) ∈ p.Unstable :=
    ⟨((R).re (P x)).property, ((R).re x).val, (R).map_re R _ (hp.gap.conj _ (hp.mono_conj wk)) x⟩
  let L := ((R).reEnd.comp ((P).restrictScalars ℝ)).codRestrict _ hm
  have he : ∃ T : Space c w →L[ℝ] p.Unstable, ∀ x, (T x).val = (R).reEnd (P x) :=
    ⟨L, fun _ => rfl⟩
  exact Classical.epsilon_spec he x

theorem take_real (x : RealSpace c (work c)) :
    (p.take x.val).val = outerProj (p.mono (work c)) 1 x.val := /-impl-/ by
  rw [hp.take_val]
  let y := (R).restrict R P (hp.gap.conj _ (hp.mono_conj wk)) x
  exact congrArg Subtype.val ((R).re_coe y)

theorem take_unstable (b : p.Unstable) : p.take b.val = b := /-impl-/
  Subtype.ext ((hp.take_real ⟨_, b.property.1⟩).trans (hp.fixed b))

theorem take_mono (x : Space c (work c)) :
    p.take (p.mono (work c) x) = p.act (p.take x) := /-impl-/ by
  apply Subtype.ext
  rw [hp.act_val, hp.take_val, hp.take_val, ← mul_apply_eq_comp (f := P),
    ← hp.gap.commute.eq, mul_apply_eq_comp]
  exact ((R).map_re R _ (hp.mono_conj wk) (P x)).symm

/-- Powers on the real unstable subspace. -/
theorem act_pow_val (n : ℕ) (b : p.Unstable) :
    ((p.act ^ n) b).val = (p.mono (work c) ^ n) b.val := /-impl-/ by
  rw [cle_coe_pow, FunLike.coe_pow_eq_iterate]
  exact Function.Semiconj.iterate_right hp.act_val n b

/-- No decay in any observable. -/
theorem nodecay (b : p.Unstable) (L : p.Unstable →ₗ[ℝ] ℝ)
    (h : Tendsto (fun n : ℕ => L ((p.act ^ n) b)) atTop (𝓝 0)) :
    L b = 0 := /-impl-/ by
  let T := L.comp p.take.toLinearMap
  have ht (y : p.Unstable) : T y.val = L y := congrArg L (hp.take_unstable y)
  rw [← ht]
  refine (hp.mono_quasi wk).no_decay_obs T (map_sub T) (fun c x => map_smul T c x) _ (hp.fixed b) ?_
  simpa only [← hp.act_pow_val, ht] using h

/-- Sub-exponential growth of negative powers. -/
theorem backward : ∀ ε > 0, ∃ M : ℝ, ∀ n : ℕ, ∀ b,
    ‖(p.act.symm ^ n) b‖ ≤ M * Real.exp (ε*n) * ‖b‖ := /-impl-/ by
  intro ε hε
  obtain ⟨C, -, hc⟩ := hp.gap.pow_outerInv_bound (q := Real.exp ε)
    (by rw [inv_one]; exact Real.one_lt_exp_iff.mpr hε)
  have ha (b) : (p.act.symm b).val = outerInv A 1 b.val := by
    have he : A (p.act.symm b).val = b.val := by rw [← hp.act_val, p.act.apply_symm_apply]
    have h := congrArg (outerInv A 1) he
    rwa [← mul_apply_eq_comp, hp.gap.outerInv_mul, hp.fixed] at h
  refine ⟨C, fun n b => ?_⟩
  have he : ((p.act.symm ^ n) b).val = (outerInv A 1 ^ n) b.val := by
    rw [cle_coe_pow, FunLike.coe_pow_eq_iterate]
    exact Function.Semiconj.iterate_right ha n b
  rw [mul_comm ε, Real.exp_nat_mul]
  change ‖((p.act.symm ^ n) b).val‖ ≤ _
  rw [he]
  exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _))

theorem eigen (T : p.Unstable →ₗ[ℝ] ℂ) (z) :
    T ≠ 0 → (∀ b, T (p.act b) = z * T b) → 1 ≤ ‖z‖ := /-impl-/ by
  intro hT hz
  by_contra! h
  refine hT (LinearMap.ext fun b => ?_)
  have he (n : ℕ) : T ((p.act ^ n) b) = z^n * T b := by
    have hz' : Function.Semiconj T p.act (z * ·) := hz
    simpa only [cle_coe_pow, mul_left_iterate] using hz'.iterate_right n b
  have ht : Tendsto (fun n : ℕ => T ((p.act ^ n) b)) atTop (𝓝 0) := by
    simpa only [he, zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const (T b)
  exact Complex.ext
    (hp.nodecay b (Complex.reLm.comp T) (Complex.continuous_re.continuousAt.tendsto.comp ht))
    (hp.nodecay b (Complex.imLm.comp T) (Complex.continuous_im.continuousAt.tendsto.comp ht))

theorem part_val (x : Space c (work c)) : p.part x.val = p.take x := /-impl-/ by
  have _ := hp.unstable_finite
  unfold Play.part
  rw [show x.val.bundle w = x from HScale.Space.ext (State.val_bundle x.property)]

theorem part_mon {x : State c} (hx : x.Has (work c)) :
    p.part (p.mon x) = p.act (p.part x) := /-impl-/ by
  let y : Space c w := ⟨x, hx⟩
  change p.part (p.mon y.val) = p.act (p.part y.val)
  rw [← hp.mono_val wk, hp.part_val, hp.part_val, hp.take_mono]

theorem unstable_has (b : p.Unstable) : b.val.val.Has (workHi c) := /-impl-/
  hp.outer_has wk b.property.2

theorem unstable_project (b : p.Unstable) : p.project 0 b.val.val = b.val.val := /-impl-/
  hp.outer_project wk b.property.2

theorem part_high {k : ℕ} (hk : Working c k) (h : work c ≤ k)
    (x : RealSpace c k) :
    (p.part x.val.val).val.val = (outerProj (p.mono k) 1 x.val).val := /-impl-/ by
  have ht := hp.take_real (lowerR c h x)
  change (p.take (lower c h x.val)).val = P (lower c h x.val) at ht
  rw [← hp.part_val, ← ContinuousLinearMap.comp_apply, ← hp.lower_outerProj hk wk h] at ht
  exact congrArg HScale.Space.val ht

/-- Exponential decay on the complementary stable subspace. -/
theorem stable_power {k : ℕ} (hk : Working c k) (h : work c ≤ k) :
    ∃ η, 0 < η ∧ ∃ M : ℝ, ∀ x : RealSpace c k, p.part x.val.val = 0 → ∀ n : ℕ,
      ‖(p.mono k ^ n) x.val‖ ≤ M * Real.exp (-η*n) * ‖x‖ := /-impl-/ by
  obtain ⟨q, C, hq, hq', -, hc⟩ := (hp.mono_quasi hk).left.pow_inner_bound
  refine ⟨-Real.log q, neg_pos.mpr (Real.log_neg hq hq'), C, fun x hx n => ?_⟩
  rw [neg_neg, mul_comm _ (n : ℝ), Real.exp_nat_mul, Real.exp_log hq]
  let S := outerProj (p.mono k) 1
  have he : S x.val = 0 := HScale.Space.ext (by
    dsimp only [S]; rw [← hp.part_high hk h, hx]; rfl)
  have hi : (1 - S) x.val = x.val := by simp [he]
  rw [← hi, ← mul_apply_eq_comp]
  exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _))

theorem stable_iff_dim : p.Stable ↔ Module.finrank ℝ p.Unstable = 0 := /-impl-/ by
  have := hp.unstable_finite
  rw [hp.stable_iff wk, (hp.mono_quasi wk).isStable_iff, Module.finrank_zero_iff]
  constructor
  · intro hz
    refine ⟨fun x y => Subtype.ext ?_⟩
    rw [← hp.fixed x, ← hp.fixed y, hz]; rfl
  · intro h
    refine (R).clm_ext (fun x => ?_)
    rw [← hp.take_real x, Subsingleton.elim (p.take _) 0]; rfl

end Play.Host

-- begin internal

/-! ## Semicontinuity of dimension -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem inner_tends {T : E →L[ℂ] E} {r} (hr : r ≤ 1) (ht : LeftGap T r) :
    Tendsto (fun n : ℕ => T^n * (1 - outerProj T r)) atTop (𝓝 0) := by
  obtain ⟨q, C, hq, hq', -, hc⟩ := ht.pow_inner_bound
  refine squeeze_zero_norm hc ?_
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le (hq'.trans_le hr)).const_mul C

private theorem nested {T : E →L[ℂ] E} (ht : QuasiCompact T 1)
    {r} (hr : r ≤ 1) (hg : LeftGap T r) (x : E) :
    outerProj T 1 (outerProj T r x) = outerProj T 1 x ∧
    outerProj T r (outerProj T 1 x) = outerProj T 1 x := by
  have he := ht.left.intertwine ht.left (outerProj T r) hg.commute.symm.eq
  have hx : outerProj T 1 (x - outerProj T r x) = 0 := by
    rw [ht.outerProj_eq_zero_iff]
    have h := ((ContinuousLinearMap.apply ℂ E x).continuous.tendsto _).comp (inner_tends hr hg)
    exact h
  rw [map_sub, sub_eq_zero] at hx
  exact ⟨hx.symm, by rw [← ContinuousLinearMap.comp_apply, he]; exact hx.symm⟩

end

-- Inject q's unstable space into p's using the base projection. At
-- equal rank, even cutting at the slightly smaller radius `r` (easier
-- to follow under perturbations) captures exactly q's unstable space.

private theorem compare_dim [c.Ready] (hp : p.Host) {q : Play c} (hq : q.Host)
    {r : ℝ} (hr : r ≤ 1) (hg : LeftGap (q.mono w) r)
    (hc : dist (outerProj (q.mono w) r) P < 1) :
    Module.finrank ℝ q.Unstable ≤ Module.finrank ℝ p.Unstable ∧
    (Module.finrank ℝ p.Unstable ≤ Module.finrank ℝ q.Unstable →
      ∃ e : p.Unstable ≃L[ℝ] q.Unstable,
        (∀ x, e.symm x = p.take x.val) ∧
        outerProj (q.mono w) r = outerProj (q.mono w) 1) := by
  let Q := outerProj (q.mono w) r
  let L := (p.take.comp q.Unstable.subtypeL).toLinearMap
  have uniq {x y} (hx : x ∈ (R).real) (hy : y ∈ (R).real) (h₁ : Q x = x) (h₂ : Q y = y)
      (he : p.take x = p.take y) : x = y := by
    have he' : P x = P y :=
      ((hp.take_real ⟨x, hx⟩).symm.trans (congrArg Subtype.val he)).trans (hp.take_real ⟨y, hy⟩)
    by_contra hn
    have hl : ‖(Q - P) (x-y)‖ < ‖x-y‖ :=
      lt_of_le_of_lt (ContinuousLinearMap.le_opNorm ..)
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
          (by rwa [← dist_eq_norm_sub]))
    rw [sub_apply, map_sub, h₁, h₂, map_sub P, he', sub_self, sub_zero] at hl
    exact hl.false
  have fix (x : q.Unstable) : Q x.val = x.val := by
    rw [← hq.fixed x]
    exact (nested (hq.mono_quasi wk) hr hg _).2
  have hi : Function.Injective L := fun x y he =>
    Subtype.ext (uniq x.property.1 y.property.1 (fix x) (fix y) he)
  have := hp.unstable_finite
  have := hq.unstable_finite
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  refine ⟨hd, fun hd' => ?_⟩
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.antisymm hd')).mp hi
  refine ⟨(LinearEquiv.ofBijective L ⟨hi, hs⟩).toContinuousLinearEquiv.symm, fun _ => rfl, ?_⟩
  refine (R).clm_ext fun x => ?_
  obtain ⟨y, hy⟩ := hs (p.take (Q x))
  have he : y.val = Q x := by
    have hx : Q x ∈ (R).real := ((R).restrict R Q (hg.conj _ (hq.mono_conj wk)) x).property
    refine uniq y.property.1 hx (fix y) ?_ hy
    rw [← mul_apply_eq_comp, show Q * Q = Q from hg.idempotent]
  rw [← (nested (hq.mono_quasi wk) hr hg x).1, ← he, hq.fixed]

private theorem close_gap {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ι → E →L[ℂ] E} {l : Filter ι} {S}
    (h : QuasiCompactAt T l S 1) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ),
      ∃ M : ℝ, ∀ᶠ i in l, dist (outerProj (T i) r) (outerProj S 1) < 1 ∧ CircleGap (T i) r ∧
        ∀ z : ℂ, ‖z‖ = r → ‖resolvent (T i) z‖ ≤ M := by
  obtain ⟨s, hs, hq⟩ := h.exists_lt
  filter_upwards [h.base.left.gap, h.base.left.eventually_outerProj,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)] with r hg he hr
  obtain ⟨M, hM⟩ := hq.resolvent_bound (isCompact_sphere (0 : ℂ) r)
    (fun z hz => hg.2 z (by simpa using hz))
    (fun z hz => hr.le.trans (ge_of_eq (by simpa using hz)))
  refine ⟨M, ?_⟩
  rw [← he]
  filter_upwards [hM, hq.eventually_gap hr.le hg,
    (hq.tendsto_outerProj hr.le hg).eventually (Metric.ball_mem_nhds _ zero_lt_one)]
    with i hm hg hi
  exact ⟨hi, hg, fun z hz => hm.2 z (by simpa using hz)⟩

-- end internal

/-- Upper semicontinuity of dimension of real unstable space. -/
theorem Near.finrank_le [c.Ready] {q : ℋ (Play c)} (h : Near p q) (hp : p.Host) :
    Ev (Module.finrank ℝ q.Unstable ≤ Module.finrank ℝ p.Unstable) := /-impl-/ by
  obtain ⟨r, ⟨M, hm⟩, hr⟩ :=
    ((close_gap (h.mono_quasi hp wk)).and self_mem_nhdsWithin).exists
  change r < 1 at hr
  filter_upwards [h.host hp, hm] with i hq h'
  exact (compare_dim hp hq hr.le h'.2.1.left h'.1).1

-- begin internal

/-! ## Transfer of quasi-compactness from continuation sequences -/

section
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [MetricSpace D] {d : D} {T : D → E →L[ℂ] E} {S : E →L[ℂ] E}

private theorem transfer_stable (hs : IsStable S)
    (h : ∀ x : ℋ D, Cv x d → QuasiCompactAt (fun i => T (@x i)) curU S 1) :
    QuasiCompactAt T (𝓝 d) S 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ᶠ x in 𝓝 d, ∀ n ≥ N, ‖T x ^ n‖ ≤ 1/2 := by
    refine uniform_of_follows (fun _ _ le _ hx _ hn => hx _ (le.trans hn)) (fun x hx => ?_)
    obtain ⟨q, C, hq, hq', -, hb⟩ := (h x hx).uniform_exp_bound hs
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
    rw [mul_zero] at ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))
    exact ⟨N, hb.mono fun _ hi n hn => (hi n).trans (hN n hn)⟩
  refine QuasiCompactAt.of_high ?_ zero_lt_one (Nat.succ_pos N)
    (S := 0) isCompactOperator_zero (c := 1/2) (by norm_num) ?_
  · exact ⟨uniform_of_follows (fun _ _ le _ hx => hx.trans le)
        (fun _ hx => (h _ hx).strongStar.bound),
      fun v => tendsto_of_follows fun _ hx => (h _ hx).strongStar.strong v,
      fun f => tendsto_of_follows fun _ hx => (h _ hx).strongStar.dual f⟩
  · simpa only [sub_zero, mul_one] using hN.mono (fun _ h' => h' _ (Nat.le_succ N))

-- Transfer exponential decay after subtracting one fixed finite
-- rank operator, then add it back in.

private theorem transfer
    (h : ∀ x : ℋ D, Cv x d → QuasiCompactAt (fun i => T (@x i)) curU S 1) :
    QuasiCompactAt T (𝓝 d) S 1 := by
  have hs := (h d cv_const).base
  let Q := outerProj S 1
  let K := S * Q
  have hk : IsCompactOperator K := by
    have : FiniteDimensional ℂ Q.range := hs.finite
    have : ProperSpace Q.range := FiniteDimensional.proper ℂ _
    exact ((isCompactOperator_id.comp_clm Q.rangeRestrict).clm_comp Q.range.subtypeL).clm_comp S
  have ht : IsStable (S + -K) := by
    obtain ⟨n, hn, hpos⟩ := (((inner_tends le_rfl hs.left).eventually
      (Metric.ball_mem_nhds _ zero_lt_one)).and (eventually_gt_atTop 0)).exists
    have he : IsIdempotentElem Q := hs.left.idempotent
    have hc : Commute S (1-Q) := (Commute.one_right _).sub_right hs.left.commute
    obtain _|n := n
    · omega
    refine ⟨n+1, ?_⟩
    rw [show S + -K = S*(1-Q) by rw [mul_sub, mul_one, sub_eq_add_neg], hc.mul_pow,
      he.one_sub.pow_succ_eq]
    simpa [Metric.mem_ball] using hn
  have hv : QuasiCompactAt (fun x => T x + -K) (𝓝 d) (S + -K) 1 :=
    transfer_stable ht (fun x hx => (h x hx).add_compact tendsto_const_nhds hk.neg)
  simpa using hv.add_compact tendsto_const_nhds hk

end

/-! ## Resolvent calculus on the scale

Smoothness of the resolvent on the scale, then of the cut projection by
contour integration. No need for a smooth monodromy at any *single* level.
-/

namespace Branch

open ContinuousLinearMap

variable {i j : ℕ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

-- Read a complex operator at lower output regularity (as real).

private def down (D : E →L[ℂ] F) :
    (E →L[ℂ] E) →L[ℂ] (E →L[ℝ] F) :=
  (restrictScalarsL ℂ _ _ ℝ ℂ).comp (compL ℂ _ _ _ D)

private theorem down_apply (D : E →L[ℂ] F) (L : E →L[ℂ] E) :
    down D L = (D.restrictScalars ℝ).comp (L.restrictScalars ℝ) :=
  ContinuousLinearMap.ext fun _ => rfl

end

private theorem smooth_cut {E F X : Type} {n : ℕ∞}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → E →L[ℂ] E} {r : ℝ} {x : X} {D : (E →L[ℂ] E) →L[ℂ] F}
    (hg : ∀ᶠ y in 𝓝 x, CircleGap (T y) r)
    (hs : ∀ t : ℝ, CAt n (fun v : ℝ × X =>
      D (resolvent (T v.2) (circleMap 0 r v.1))) (t, x)) :
    CAt n (fun y => D (outerProj (T y) r)) x := by
  let f t y := (circleMap 0 r t * Complex.I) • D (resolvent (T y) (circleMap 0 r t))
  have hf : CAt n (fun y => ∫ t in 0..2*Real.pi, f t y) x := by
    refine contDiffAt_intervalIntegral (f := f) (fun t _ => joint_of_contDiffAt ?_)
    exact ((((contDiff_circleMap 0 r).comp contDiff_fst).mul contDiff_const).contDiffAt).smul (hs t)
  refine (contDiffAt_const (c := D 1) |>.sub
    (contDiffAt_const (c := (2*Real.pi*Complex.I)⁻¹) |>.smul hf)).congr_of_eventuallyEq ?_
  filter_upwards [hg] with y hy
  rw [hy.outerProj_eq, map_sub, map_smul]
  unfold circleIntegral
  have hc : CircleIntegrable (resolvent (T y)) 0 r :=
    ContinuousOn.circleIntegrable hy.pos.le (fun z hz =>
      (spectrum.hasDerivAt_resolvent_const_left (hy.mem z (by simpa using hz))).continuousAt
        |>.continuousWithinAt)
  rw [← D.intervalIntegral_comp_comm hc.out]
  simp only [deriv_circleMap, map_smul, f]
  rfl

-- Scale version: the cut spectral projection is smooth with loss,
-- given circle resolvent bounds and smooth operators with loss.

private theorem smooth_proj {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)]
    [∀ k, NormedSpace ℂ (E k)] [∀ k, CompleteSpace (E k)]
    (D : ∀ {k l}, k ≤ l → E l →L[ℂ] E k)
    (coh : ∀ {k l m} (a : k ≤ l) (b : l ≤ m) x, D a (D b x) = D (a.trans b) x)
    (T : ∀ k, X → E k →L[ℂ] E k)
    {r : ℝ} {n loss : ℕ} {y : X} (room : i + (n+2)*loss ≤ j)
    (hr : ∀ k ∈ Icc i j, ∃ M : ℝ, ∀ᶠ d in 𝓝 y,
      CircleGap (T k d) r ∧ ∀ z : ℂ, ‖z‖ = r → ‖resolvent (T k d) z‖ ≤ M)
    (compat : ∀ k ∈ Icc i j, ∀ l ∈ Icc i j, ∀ h : k ≤ l,
      ∀ᶠ d in 𝓝 y, (D h).comp (T l d) = (T k d).comp (D h))
    (hs : ∀ k ∈ Icc i j, ∀ l ∈ Icc i j, ∀ h : k + loss ≤ l,
      ContDiffAt ℝ (n+1) (fun d => down (D (by omega : k ≤ l)) (T l d)) y) :
    ContDiffAt ℝ n (fun d => down (D (by omega : i ≤ j)) (outerProj (T j d) r)) y := by
  obtain ⟨_, hgap⟩ := hr j (right_mem_Icc.mpr (by omega))
  refine smooth_cut (hgap.mono fun _ h => h.1) (fun t => ?_)
  have hf := continuous_snd.tendsto (t, y)
  let z (x : ℝ × X) := circleMap 0 r x.1
  let diag k (x : ℝ × X) := algebraMap ℂ _ (z x) - T k x.2
  simp only [down_apply]
  refine contDiffAt_inverse_loss (x := (t, y))
    E (fun h => (D h).restrictScalars ℝ) coh room
    (fun k _ x => (diag k x).restrictScalars ℝ)
    (fun k _ x => (resolvent (T k x.2) (z x)).restrictScalars ℝ)
    ?_ ?_ ?_
  · intro k hk
    obtain ⟨M, hm⟩ := hr k hk
    refine ⟨M, ?_⟩
    filter_upwards [hf.eventually hm] with x hx
    have he : ‖z x‖ = r := by unfold z; rw [norm_circleMap_zero, abs_of_pos hx.1.pos]
    have hu : IsUnit (diag k x) := hx.1.mem _ he
    rw [norm_restrictScalars]
    exact ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu),
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu), hx.2 _ he⟩
  · intro k l hk hl h
    filter_upwards [hf.eventually (compat k hk l hl h)] with x hx
    intro v
    change D h (diag l x v) = diag k x (D h v)
    simp only [diag, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, map_smul]
    rw [← comp_apply (D h) (T l x.2), hx]; rfl
  · intro k hk l hl h
    have h₁ := (hs k hk l hl h).comp (f := Prod.snd) (t, y) contDiffAt_snd
    have hz : ContDiffAt ℝ (n+1) z (t, y) := ((contDiff_circleMap 0 r).comp contDiff_fst).contDiffAt
    simp only [← down_apply, diag, Algebra.algebraMap_eq_smul_one, map_sub, map_smul]
    exact (hz.smul contDiffAt_const).sub h₁

/-! ## Data along a branch -/

variable {n : ℕ} {g : Grid c n} {move : Bool} {B : Set (X 3)}

section
variable [c.Ready] (b : Branch p g move B) (hp : p.Host) (hg : g.Works p)
    (ho : move = true → p.CanTune) (hB : Box B)
include b hp hg ho hB

private theorem hosts : ∀ᶠ d in 𝓝 0, (b.play d).Host :=
  eventually_of_follows (fun _ hx => (b.near hp hg ho hB hx).host hp)

private theorem smooth_mono (hi : Working c i) (hj : Working c j) (h : i + 20 ≤ j) :
    CAt 4 (fun d => down (lower c (by omega : i ≤ j)) ((b.play d).mono j)) 0 := by
  have hij : i ≤ j := by omega
  let T d := down (lower c hij) ((b.play d).mono j)
  let f d (x : Space c j) := ((b.play d).mon x.val).bundle i
  have hf : ContDiffAt ℝ 10 (Function.uncurry f) (0, 0) :=
    (b.smooth_step hp hg ho hB hj hi h 0 0).fst.comp
      (f := fun z : Param p n B × Space c j => (z.1, (0 : Force (forceReg c)), z.2)) (0, 0)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  refine (hf.fderiv (g := fun _ => 0) contDiffAt_const (by decide)).congr_of_eventuallyEq ?_
  filter_upwards [b.hosts hp hg ho hB] with d hd
  have he : f d = T d := by
    funext x
    have hv : ((b.play d).mon x.val) = (T d x).val := (hd.mono_val hj x).symm
    dsimp only [f]
    rw [hv]
    exact HScale.Space.ext (State.val_bundle (T d x).property)
  rw [he, ContinuousLinearMap.fderiv]

/-- The spectral projection varies smoothly (on the no-rank-drop locus)
as an operator from a high level to a lower one. -/
private theorem smooth_cut_family (hj : Working c j) (hi : w ≤ i) (h : i + 100 ≤ j) :
    ∃ Q : Param p n B → Space c j →L[ℝ] Space c i, CAt 3 Q 0 ∧
      ∀ᶠ d in 𝓝 0,
        let q := b.play d
        Module.finrank ℝ p.Unstable ≤ Module.finrank ℝ q.Unstable →
        (∃ e : p.Unstable ≃L[ℝ] q.Unstable, ∀ x, e.symm x = p.take x.val) ∧
        ∀ x, lower c hi (Q d x) = outerProj (q.mono w) 1 (lower c (by omega) x) := by
  have qa (i : Icc (c.r+1) (workHi c)) :
      QuasiCompactAt (fun d => (b.play d).mono i.val) (𝓝 0) (p.mono i.val) 1 :=
    transfer (fun _ hx => (b.near hp hg ho hB hx).mono_quasi hp i.property)
  obtain ⟨r, hr, hr'⟩ := ((eventually_all.mpr (fun i => close_gap (qa i))).and
    self_mem_nhdsWithin).exists
  change r < 1 at hr'
  have hw {k} (hk : k ∈ Icc i j) : Working c k :=
    ⟨wk.1.trans (hi.trans hk.1), hk.2.trans hj.2⟩
  refine ⟨_, smooth_proj (Space c) (lower c) (fun _ _ _ => rfl)
    (fun k d => (b.play d).mono k) (r := r) (n := 3) (loss := 20) h ?_ ?_
    (fun _ hk _ hl => b.smooth_mono hp hg ho hB (hw hk) (hw hl)), ?_⟩
  · intro k hk
    obtain ⟨M, hM⟩ := hr ⟨k, hw hk⟩
    exact ⟨M, hM.mono fun _ h => h.2⟩
  · intro k hk l hl h
    filter_upwards [b.hosts hp hg ho hB] with d hq
    exact hq.lower_mono (hw hl) (hw hk) h
  obtain ⟨_, hw⟩ := hr ⟨_, wk⟩
  obtain ⟨_, hj'⟩ := hr ⟨_, hj⟩
  filter_upwards [b.hosts hp hg ho hB, hw, hj'] with d hq hw hj'
  intro q hdim
  obtain ⟨e, he, hr⟩ := (compare_dim hp hq hr'.le hw.2.1.left hw.1).2 hdim
  refine ⟨⟨e, he⟩, fun x => ?_⟩
  rw [← hr]
  have hcut := hj'.2.1.left.intertwine hw.2.1.left _ (hq.lower_mono hj wk (by omega))
  rw [← comp_apply _ (lower c (show w ≤ j by omega)), ← hcut]
  rfl

end

/-! ## Negative powers -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def powZ (B : E →L[ℝ] E) : ℤ → (E →L[ℝ] E)
  | .ofNat n => B^n
  | .negSucc n => Ring.inverse B ^ (n+1)

private theorem smooth_powZ [CompleteSpace E] {B : F → (E →L[ℝ] E)}
    (hb : CAt 3 B 0) (hu : IsUnit (B 0)) (m : ℤ) :
    CAt 3 (fun x => powZ (B x) m) 0 := by
  cases m with
  | ofNat n => exact hb.pow n
  | negSucc n => exact ((contDiffAt_ringInverse ℝ hu.unit).comp (f := B) 0 hb).pow _

private theorem conjugate_unit {B : E →L[ℝ] E} {T : F ≃L[ℝ] F} {e : E ≃L[ℝ] F}
    (he : ∀ x, e (B x) = T (e x)) : IsUnit B :=
  ⟨((e.trans T).trans e.symm).toUnit, ContinuousLinearMap.ext (fun x => by
    change e.symm (T (e x)) = _
    rw [← he, e.symm_apply_apply])⟩

private theorem conjugate_nat {B : E →L[ℝ] E} {T : F ≃L[ℝ] F} {e : E ≃L[ℝ] F}
    (he : ∀ x, e (B x) = T (e x)) (n : ℕ) (x : E) :
    e ((B^n) x) = (T^n) (e x) := by
  rw [FunLike.coe_pow_eq_iterate, cle_coe_pow]
  exact Function.Semiconj.iterate_right he n x

private theorem conjugate_Z {B : E →L[ℝ] E} {T : F ≃L[ℝ] F} {e : E ≃L[ℝ] F}
    (he : ∀ x, e (B x) = T (e x)) (m : ℤ) (x : E) :
    e (powZ B m x) = (T^m) (e x) := by
  cases m with
  | ofNat n => exact conjugate_nat he n x
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact conjugate_nat (T := T.symm) (B := Ring.inverse B) (fun y => by
      apply T.injective
      rw [← he, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (conjugate_unit he),
        one_apply_eq_self, T.apply_symm_apply]) (n+1) x

end

/-! ## Trivialization -/

-- A smooth moving basis can be normalized by fixed coordinate functionals.

private theorem normalize {X E F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : X → E →L[ℝ] F} (π : F →L[ℝ] E)
    (hU : CAt 3 U 0) (h₀ : ∀ x, π (U 0 x) = x) :
    ∃ basis : X → E →L[ℝ] F, CAt 3 basis 0 ∧
      ∀ᶠ d in 𝓝 0, ∀ x, π (basis d x) = x ∧ ∃ y, U d y = basis d x := by
  let S d := π.comp (U d)
  have hS : CAt 3 S 0 := contDiffAt_const.clm_comp hU
  have hu : IsUnit (S 0) := by
    rw [show S 0 = 1 from ContinuousLinearMap.ext h₀]; exact isUnit_one
  refine ⟨fun d => (U d).comp (Ring.inverse (S d)),
    hU.clm_comp ((contDiffAt_ringInverse ℝ hu.unit).comp (f := S) 0 hS), ?_⟩
  filter_upwards [hS.continuousAt.eventually (Units.isOpen.mem_nhds hu)] with d hd
  intro x
  refine ⟨?_, _, rfl⟩
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hd) x

private theorem liftHigh [c.Ready] (hp : p.Host) :
    ∃ U : p.Unstable →L[ℝ] Space c (workHi c), ∀ x, lower c wk.2 (U x) = x.val := by
  let L : p.Unstable →ₗ[ℝ] Space c (workHi c) :=
    { toFun := fun x => ⟨x.val.val, hp.unstable_has x⟩
      map_add' := fun _ _ => HScale.Space.ext rfl
      map_smul' := fun _ _ => HScale.Space.ext rfl }
  have := hp.unstable_finite
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

private theorem lower_mid : w ≤ w+500 := Nat.le_add_right ..
private theorem wk_mid : Working c (w+500) :=
  ⟨wk.1.trans lower_mid, by unfold work workHi; omega⟩

private theorem basis_family [c.Ready] (b : Branch p g move B) (hp : p.Host) (hg : g.Works p)
    (ho : move = true → p.CanTune) (hB : Box B) :
    ∃ basis : Param p n B → p.Unstable →L[ℝ] Space c (w+500), CAt 3 basis 0 ∧
      ∀ᶠ d in 𝓝 0,
        let q := b.play d
        Module.finrank ℝ p.Unstable ≤ Module.finrank ℝ q.Unstable →
        ∀ e : p.Unstable ≃L[ℝ] q.Unstable, (∀ x, e.symm x = p.take x.val) →
          ∀ x, lower c lower_mid (basis d x) = (e x).val := by
  obtain ⟨Q, hQ, hspec⟩ := b.smooth_cut_family hp hg ho hB workHi_working lower_mid
    (by unfold work workHi; omega)
  obtain ⟨lift, hl⟩ := liftHigh hp
  let π := p.take.comp ((lower c lower_mid).restrictScalars ℝ)
  have := hp.unstable_finite
  obtain ⟨basis, hb, hm⟩ := normalize π (U := fun d => (Q d).comp lift)
    (hQ.clm_comp contDiffAt_const) (fun x => by
      have h := (hspec.self_of_nhds (by rw [b.origin.2])).2
      rw [b.origin.2] at h
      change p.take (lower c lower_mid (Q 0 (lift x))) = x
      rw [h, hl, hp.fixed, hp.take_unstable])
  refine ⟨basis, hb, ?_⟩
  filter_upwards [hspec, hm, b.hosts hp hg ho hB] with d hs hm hq
  intro q hdim e he x
  obtain ⟨hs', y, hy⟩ := hm x
  have h : lower c lower_mid (basis d x) = (q.take y.val).val := by
    rw [← hy, comp_apply, (hs hdim).2, hl]
    exact (hq.take_real ⟨_, y.property.1⟩).symm
  rw [h]
  apply congrArg Subtype.val
  apply e.symm.injective
  rw [e.symm_apply_apply, he, ← h]
  exact hs'

end Branch

-- end internal

namespace Branch

variable {n : ℕ} {g : Grid c n} {move : Bool} {B : Set (X 3)}

/-- A local `C³` trivialization of the persisting modes.
Near the center, where rank doesn't drop:

* `basis` identifies `p.Unstable` with the current unstable space, with
  inverse the projection `p.take` at base;
* `read` gives the current projection (real part) from a higher level,
  in these coordinates;
* `power` gives integer powers of the monodromy action, also in coordinates.

`C³` refers to actual extensions (across rank drops too). -/
structure Frame (b : Branch p g move B) where
  basis : Param p n B → p.Unstable →L[ℝ] Space c (work c + 500)
  read : Param p n B → Space c (work c + 500) →L[ℝ] p.Unstable
  power : ℤ → Param p n B → p.Unstable →L[ℝ] p.Unstable
  basis_reg : CAt 3 basis 0
  read_reg : CAt 3 read 0
  power_reg (m) : CAt 3 (power m) 0
  spec : ∀ᶠ d in 𝓝 0,
    let q := b.play d
    Module.finrank ℝ p.Unstable ≤ Module.finrank ℝ q.Unstable →
    ∃ e : p.Unstable ≃L[ℝ] q.Unstable,
      (∀ x, (basis d x).val = (e x).val.val) ∧
      (∀ x, e.symm x = p.take x.val) ∧
      (∀ x : Space c (work c + 500), e (read d x) = q.part x.val) ∧
      (∀ (m : ℤ) x, e (power m d x) = (q.act ^ m) (e x))

theorem frame [c.Ready] (b : Branch p g move B) (hp : p.Host) (hg : g.Works p)
    (ho : move = true → p.CanTune) (hB : Box B) :
    Nonempty b.Frame := /-impl-/ by
  -- Project the base modes into the current ones and normalize.
  obtain ⟨basis, hb, hspec⟩ := b.basis_family hp hg ho hB
  obtain ⟨Q, hQ, cut⟩ := b.smooth_cut_family hp hg ho hB wk_mid le_rfl (by omega)
  let read d := (p.take.comp (R).reEnd).comp (Q d)
  have hread : CAt 3 read 0 := contDiffAt_const.clm_comp hQ
  have := hp.unstable_finite
  -- Transport the monodromy into this basis.
  let T d := p.take.comp ((down (lower c lower_mid) ((b.play d).mono (w+500))).comp (basis d))
  have hT : CAt 3 T 0 :=
    contDiffAt_const.clm_comp
      (((b.smooth_mono hp hg ho hB wk wk_mid (by omega)).of_le (by decide)).clm_comp hb)
  have hs : ∀ᶠ d in 𝓝 0,
      let q := b.play d
      Module.finrank ℝ p.Unstable ≤ Module.finrank ℝ q.Unstable →
      ∃ e : p.Unstable ≃L[ℝ] q.Unstable,
        (∀ x, (basis d x).val = (e x).val.val) ∧ (∀ x, e.symm x = p.take x.val) ∧
        (∀ x, e (read d x) = q.part x.val) ∧
        (∀ x, e (T d x) = q.act (e x)) := by
    filter_upwards [b.hosts hp hg ho hB, hspec, cut] with d hq hb h
    intro q hdim
    obtain ⟨⟨e, he⟩, hcut⟩ := h hdim
    have hv := hb hdim e he
    refine ⟨e, fun x => congrArg HScale.Space.val (hv x), he, ?_, ?_⟩
    · intro x
      apply e.symm.injective
      change _ = e.symm ((b.play d).part (lower c lower_mid x).val)
      rw [e.symm_apply_apply, he, hq.part_val, hq.take_val, ← hcut]
      rfl
    · intro x
      apply e.symm.injective
      rw [e.symm_apply_apply, he, hq.act_val, ← hv, ← ContinuousLinearMap.comp_apply,
        ← hq.lower_mono wk_mid wk]
      rfl
  -- Hence coordinate action by powers; for smoothness need
  -- invertibility only at base.
  have huT : IsUnit (T 0) := by
    obtain ⟨_, _, _, _, he⟩ := hs.self_of_nhds (by rw [b.origin.2])
    exact conjugate_unit he
  refine ⟨basis, read, fun m d => powZ (T d) m, hb, hread, smooth_powZ hT huT, ?_⟩
  filter_upwards [hs] with d hs
  intro q hdim
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := hs hdim
  exact ⟨e, h₁, h₂, h₃, conjugate_Z h₄⟩

end Branch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
