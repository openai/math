module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.IntegerEstimate
public import OAI.NumberTheory.EffectiveVojta.Jacobian.GluingSeed
import OAI.NumberTheory.EffectiveVojta.Jacobian.ChartCertificate
import OAI.NumberTheory.EffectiveVojta.Jacobian.JetRepresentatives
import OAI.NumberTheory.EffectiveVojta.Jacobian.LabelLifts
import OAI.NumberTheory.EffectiveVojta.Jacobian.ArchimedeanGain
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}
local notation "threshold" => exp^[100] (n + c)

private lemma long (hn : 10 ≤ n) : n ^ 10 ≤ exp^[6] n := by
  change _ ≤ exp (exp (exp (exp (exp (exp n)))))
  scl only [hn]

private lemma tower_mono : Monotone fun m => exp^[m] :=
  Function.monotone_iterate_of_id_le fun x =>
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

private lemma threshold_one (hn : 10 ≤ n) (hc : 1 ≤ c) : 1 ≤ threshold :=
  le_trans (show 1 ≤ n + c by linarith) (tower_mono (Nat.zero_le _) _)

private lemma room (hn : 10 ≤ n) (hc : 0 ≤ c) {t : ℕ} (ht : t ≤ 60) :
    exp^[t] ((⌈exp^[6] n⌉₊ : ℝ) ^ 20 + c) ≤ threshold := by
  refine le_trans ?_ (tower_mono (show t + 8 ≤ 100 by omega) _)
  beta_reduce
  rw [Function.iterate_add_apply]
  apply Real.exp_monotone.iterate
  let r := exp^[6] n
  let s := exp^[6] (n + c)
  change (⌈r⌉₊ : ℝ) ^ 20 + c ≤ exp (exp s)
  have rs : r ≤ s := Real.exp_monotone.iterate _ (le_add_of_nonneg_right hc)
  have hr : n ≤ r := tower_mono (Nat.zero_le _) _
  have hs : n + c ≤ s := tower_mono (Nat.zero_le _) _
  have b : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one (by linarith only [hn, hr])).le
  scl only [hn, hc, rs, hr, hs, b]

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

local notation "K" => ((C.m : ℝ) ^ 20)
local notation "κ" => (1 / threshold)

private theorem estimate (no : NoSeed) (hc : 1 ≤ c) (hH : threshold ≤ H)
    (h : C.Bounds n (H / threshold)) (hm : C.m = ⌈exp^[6] n⌉₊)
    {u : LabelData I A} (t : C.Target H u)
    (avoid : ∀ p : MvPolynomial I ℤ, p ≠ 0 → p.totalDegree ≤ exp^[100] n →
      (∀ i, |((p.coeff i : ℤ) : ℝ)| ≤ exp (H / c)) → eval u.x p ≠ 0)
    {chart : Place ℚ → A} (hs : ∀ v, chart (.inf v) = C.star) :
    C.score u.x u.y chart ≤ H / n := by
  by_contra! fail
  have th : exp^[60] (K + c) ≤ threshold := by
    rw [hm]
    exact room h.n0 (zero_le_one.trans hc) le_rfl
  have deg : exp^[3] K ≤ exp^[100] n := by
    rw [hm]
    simpa only [add_zero] using room h.n0 (c := 0) le_rfl (by decide : 3 ≤ 60)
  have pos : 0 < exp^[60] (K + c) := Real.exp_pos _
  have b := threshold_one h.n0 hc
  refine no K c κ H (by scl only [h.n0, h.long]) hc
    (one_div_nonneg.mpr (zero_le_one.trans b))
    (one_div_le_one_div_of_le pos th) (th.trans hH) ?_
  have full : C.Bounds n H :=
    h.mono (div_le_self (zero_le_one.trans (b.trans hH)) b)
  have thin : C.Bounds n (κ * H) := by
    rw [mul_comm, ← div_eq_mul_one_div]
    exact h
  have hz : C.Z ≠ 0 := fun eq => t.valid.1 (by rw [Frame.z, eq, map_zero])
  have hj a : clearedJacobian C.Z (C.N a) ≠ 0 :=
    fun eq => t.jac_ne a (by rw [Frame.jac, eq, map_zero])
  refine ⟨{
    s := C.m + 1
    hs := by scl only [h.n0, h.long]
    hs' := by scl only [h.n0, h.long]
    σ := Index I A
    τ := I
    cardσ := by rw [Index.card]; scl only [h.n0, h.long, h.ci, h.ca]
    cardτ := by scl only [h.n0, h.long, h.ci]
    label := C.Labeled
    z₀ := C.label u
    good := ⟨u, t.valid, rfl⟩
    small := fun i => (t.size i).abs_le
    b := .b
    hb := t.b_ne
    d := .d
    hd := t.d_ne
    project := Index.x
    avoid := fun p hp dp => avoid p hp (dp.trans deg)
    e := C.z u.x
    e_ne := t.valid.1
    e_le := t.sz.abs_le
    lift := Frame.lift thin t.valid
    jets := Frame.seed_jets (by scl only [h.n0]) h.den.deg (fun a i => (h.num a i).deg)
      (Frame.degreeBounds_of_gain full t _ hs fail) ?_
  }⟩
  rw [h.scale]
  exact exists_chart_polynomial h.n0 h.ci h.ca h.den.deg (fun a i => (h.num a i).deg)
    hz hj (by rw [hm]; exact Nat.le_ceil _)

end

/-- The integer Jacobian estimate assuming there are no seeds. -/
public theorem bound_of_noSeed (no : NoSeed) : IntegerJacobianBound := by
  intro I A _ _ _ _ _ n c H hn hc hH hi ha Z N dz dn sz sn x y sx sy _ hz hj hv av chart
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace ℚ))
  let m := ⌈exp^[6] n⌉₊
  let C : Frame I A := ⟨Z, N, chart (.inf v₀), m, m ^ 3⟩
  have b := threshold_one hn hc
  have h : C.Bounds n (H / exp^[100] (n + c)) :=
    ⟨hn, hi, ha, (long hn).trans (Nat.le_ceil _), rfl,
      (one_le_div (zero_lt_one.trans_le b)).mpr hH,
      ⟨dz, fun i => Short.iff_abs.mpr (sz i)⟩,
      fun a i => ⟨dn a i, fun j => Short.iff_abs.mpr (sn a i j)⟩⟩
  have full : C.Bounds n H := h.mono (div_le_self (zero_le_one.trans (b.trans hH)) b)
  obtain ⟨u, hu, hx, hy⟩ := Frame.exists_target full x y (fun i => Short.iff_abs.mpr (sx i))
    (fun a i => Short.iff_abs.mpr (sy a i)) hz hj hv
  change C.score x y chart ≤ H / n
  rw [← hx, ← hy]
  apply estimate no hc hH h rfl hu
  · rw [hx]; exact av
  · intro v
    rw [Subsingleton.elim v v₀]

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
