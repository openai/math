module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorCondition
public import OAI.AlgebraicGeometry.ZilberPink.Period.System
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ComplexPatch
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Complexity
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sector
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed

/-!
# Finding a shelter radius

Represent semialgebraic predicates by integer sign tests.
In particular, represent the set of pairs of points with their
working radii. Sampling at fixed point and applying Liouville
gives the safety margin.

 Uses repository QE `assemblyStepQE`
(as packaged e.g. in OAI.NumberTheory.Transcendence.IteratedPeriods.Two.KZRiemann).
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith Geo Period Set Filter _root_.Topology

variable {ι : Type}

private lemma test_qf {p : (ι → ℝ) → Prop} (hp : SA.QF (Int.castRingHom ℝ) p) :
    ∀ᶠ d in atTop, ∀ x y, SignEq d x y → (p x ↔ p y) := by
  induction hp with
  | pos f =>
    filter_upwards [eventually_intSize f] with d hd x y he
    change 0 < MvPolynomial.aeval x f ↔ 0 < MvPolynomial.aeval y f
    rw [← sign_eq_one_iff, he f hd, sign_eq_one_iff]
  | and _ _ h g =>
    filter_upwards [h,g] with d h g x y he using and_congr (h x y he) (g x y he)
  | not _ h =>
    filter_upwards [h] with d h x y he using not_congr (h x y he)

private lemma test_sa {p : (ι → ℂ) → Prop} (hp : SA ∅ p) :
    ∃ c : ℕ, ∀ x y, SignEq c (flatten x) (flatten y) → p x → p y := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have hb : SA ∅ (fun x => p (blend x)) := hp.comp (by unfold blend; sadef)
  obtain ⟨d, hd⟩ := (test_qf (SA.empty_iff_qf_int.mp hb)).exists
  refine ⟨⌈d⌉₊, fun x y he => ?_⟩
  simpa only [blend_flatten] using (hd _ _ (he.mono (Nat.le_ceil d))).mp

variable [Fintype ι]

private def works (A U : Set (ι → ℂ)) (x : Option ι → ℂ) : Prop :=
  0 < ‖x none‖ ∧ ∀ y, y ∈ A → dist y (fun i => x (some i)) < ‖x none‖ → y ∈ U

private lemma works_sa {A U : Set (ι → ℂ)}
    (hA : SA ∅ (fun y => y ∈ A)) (hU : SA ∅ (fun y => y ∈ U)) :
    SA ∅ (works A U) := by
  unfold works
  sadef

open MvPolynomial in
theorem exists_safe_sa {A U : Set (ι → ℂ)}
    (hA : SA ∅ (fun y => y ∈ A)) (hU : SA ∅ (fun y => y ∈ U))
    (ho : ∀ x ∈ A, x ∈ U → U ∈ 𝓝[A] x) :
    ∃ c, Safe c A U := by
  obtain ⟨m, hm⟩ := test_sa hU
  obtain ⟨n, hn⟩ := test_sa (works_sa hA hU)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt
    (3 * (Nat.card (Option ι) : ℝ) + 4 + n) (show (1:ℝ) < 2 from one_lt_two)
  let E := patchExponent (Nat.card (Option ι))
  refine ⟨max m ((t+2)*(E*2)), fun hx => ho _ hx,
    fun _ _ he => hm _ _ (he.mono (Nat.cast_le.mpr (le_max_left ..))), ?_⟩
  intro x y d hx hy hd cheap distlt hu
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhdsWithin_iff.mp (ho x hx hu)
  let w : Option ι → ℂ := fun i => i.elim r x
  have hw : works A U w := by
    have e : ‖w none‖ = r := by simp [w, abs_of_pos hr]
    unfold works
    rw [e]
    exact ⟨hr, fun _ hz h => hrU ⟨h,hz⟩⟩
  let q := d^(t+2)
  have one : 1 ≤ d := by linarith
  have le : (2:ℝ)^t ≤ q := (pow_le_pow_left₀ (by norm_num) hd t).trans
    (pow_le_pow_right₀ one (by omega))
  obtain ⟨S,-,-,signs,tests,z,hz,hc⟩ := complexPatch (q := q) (by linarith) w
  obtain ⟨pos,good⟩ := hn w z ((signs z hz).mono (by linarith)) hw
  have fix : (fun i => z (some i)) = x := by
    funext i
    let a : qbar := ⟨_, (cheap i).alg⟩
    have big : 1+d ≤ q := le_trans (show 1+d ≤ d^2 by nlinarith)
      (pow_le_pow_right₀ one (by omega))
    have test := tests z hz _ <|
      ((MvSize.var (some i)).sub (size_C (z := a) (cheap i))).mono
        (by linarith) (by linarith) (by linarith [Dioph.log2_le])
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at test
    exact test.mp rfl
  apply good y hy
  rw [fix]
  refine distlt.trans_le (le_trans ?_ ((hc none).le_norm (norm_pos_iff.mp pos)))
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine le_trans ?_ (pow_le_pow_right₀ one (le_max_right _ _))
  rw [pow_mul,pow_mul,sq]

theorem exists_safe {i : Groups.FI} (X : AffineSystem i) (good : X.Good) :
    ∃ c, ∀ j, Safe c X.base (X.U j) := by
  have := good.finite
  have hbase : SA ∅ (fun x => x ∈ X.base) := by
    have he : (fun x => x ∈ X.base) = (fun x => ∃ j, x ∈ X.U j) :=
      funext fun x => propext ⟨good.cover x, fun ⟨j,h⟩ => good.subset_base j h⟩
    rw [he]
    exact SA.exists_finite good.sa
  refine (eventually_all.mpr ?_).exists (f := atTop)
  intro j
  obtain ⟨c,h⟩ := exists_safe_sa hbase (good.sa j) (fun _ _ => sector_nhds good)
  exact (eventually_ge_atTop c).mono fun _ hle => h.mono hle

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
