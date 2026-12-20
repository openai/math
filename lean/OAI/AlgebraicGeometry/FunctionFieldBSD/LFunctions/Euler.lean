module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.L
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Closed
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Analytic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Extension
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Count
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Estimates
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Correction
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Euler product for the incomplete L-function

For small z, exp of the series of moments gives both the incomplete
L-function and the Euler product. Indeed the series, expressed as a sum
over (finite field, rational point), converges absolutely. Regrouping by
closed points yields log series for local factors.
-/

public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Complex Filter Topology

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Euler

section Series

private theorem exponential (S : Multiset ℂ) (h : ∀ a ∈ S, ‖a‖ ≤ 1)
    (t : ℂ) (ht : ‖t‖ < 1) :
    ∃ x, HasSum (fun n : ℕ => (S.map (· ^ n)).sum / n * t ^ n) x ∧
      (S.map (fun a => 1 - a*t)).prod * exp x = 1 := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a S ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    obtain ⟨x, hx, e⟩ := ih h.2
    have ha : ‖a * t‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.1).trans_lt ht
    have ha' : 1 - a*t ≠ 0 := sub_ne_zero.mpr fun g => (by rw [← g, norm_one] at ha; exact lt_irrefl _ ha)
    refine ⟨_, ((hasSum_taylorSeries_neg_log ha).add hx).congr_fun ?_, ?_⟩
    · intro n
      rw [Multiset.map_cons, Multiset.sum_cons, mul_pow]
      ring
    · rw [Multiset.map_cons, Multiset.prod_cons, exp_add, exp_neg, exp_log ha',
        mul_mul_mul_comm, mul_inv_cancel₀ ha', e, one_mul]

end Series

variable {B : Base} {w : Window B} (A : AGp w.U)
variable [FFPoly.Available]

private lemma roots {k : Type} [Field k] [Finite k] {G : AGp (Sp k)} (h : G.AbVar) :
    ∀ a ∈ (FFPoly.poly G).aroots ℂ, ‖a‖ ≤ 1 := by
  intro a ha
  have := ((FFPoly.result h.toGood).byCounts.bound a ha).trans (inv_le_one_of_one_le₀
    (by exact_mod_cast (Nat.card_pos (α := k))))
  nlinarith

private lemma estimate (h : A.AbVar) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : Type) [Field k] [Finite k] (x : w.U.pt k),
      ‖(FFPoly.tr (A.baseChange x.hom) : ℂ)‖ ≤ D := by
  obtain ⟨d, hd⟩ := Correction.rdim h.toGood
  refine ⟨2 * d, by positivity, ?_⟩
  intro k _ _ x
  have := h.smooth
  have hv := h.baseChange x.hom
  have res := FFPoly.result hv.toGood
  rw [res.tr_eq]
  apply (norm_sum_card _ 1 (roots hv)).trans
  rw [FFPoly.card_roots, res.natDegree hv (fun y =>
    (Scheme.Hom.rdim_baseChange (A.cart x.hom).alg.pb y).trans (hd _))]
  simp

omit [FFPoly.Available] in
private lemma point_count (w : Window B) :
    ∃ C : ℕ, ∀ (k : Type) [Field k] [Finite k], Nat.card (w.U.pt k) ≤ C * Nat.card k := by
  let := ZMod.algebra B.k B.p
  let i := algebraMap (ZMod B.p) B.k
  have : IsFinite (Sp.map i) := (IsFinite.SpecMap_iff _).mpr Module.Finite.of_finite
  obtain ⟨C, hC⟩ := PointCount.bound (B.π ≫ Sp.map i) (d:=1) (by rw [B.dim, Nat.cast_one])
  refine ⟨C, fun k _ _ => ?_⟩
  have := B.finite_pt k
  exact (Nat.card_le_card_of_injective _ w.j.pt_injective).trans (by simpa using hC k)

private abbrev Index (w : Window B) := Σ n, w.U.pt (GaloisField B.p n)

private def term (z : ℂ) (x : Index w) : ℂ :=
  FFPoly.tr (A.baseChange x.2.hom) / (x.1 : ℂ) * z ^ x.1

private theorem summable (h : A.AbVar) (z : ℂ) (hz : B.p * ‖z‖ < 1) :
    Summable (term A z) := by
  obtain ⟨C, hC⟩ := point_count w
  obtain ⟨D, hD, htrace⟩ := estimate A h
  have := fun n => w.finite_pt (GaloisField B.p n)
  let ft (n) := Fintype.ofFinite (w.U.pt (GaloisField B.p n))
  refine Summable.of_norm ((summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩)
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) hz).mul_left (C * D))
  by_cases hn : n = 0
  · subst n
    simpa [term] using (by positivity : 0 ≤ C * D)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (g:=fun _ => D * ‖z‖ ^ n) ?_).trans ?_
  · intro x _
    simp only [term, norm_mul, norm_pow, norm_div, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right ((div_le_self (norm_nonneg _)
      (by exact_mod_cast (Nat.pos_of_ne_zero hn))).trans (htrace _ x)) (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← Nat.card_eq_fintype_card]
    have e := hC (GaloisField B.p n)
    rw [GaloisField.card _ _ hn] at e
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast e :
      (_ : ℝ) ≤ C * (B.p : ℝ)^n) (by positivity)).trans
    exact (by ring : (_ : ℝ) = _).le

private abbrev Fiber (v : w.Inner) := Σ n, v.1.k →+* GaloisField B.p n

private def group (w : Window B) : (Σ v : w.Inner, Fiber v) ≃ Index w :=
  let e : (Σ v : w.Inner, Fiber v) ≃ (Σ n, Σ v : w.Inner, v.1.k →+* GaloisField B.p n) :=
    ⟨fun x => ⟨x.2.1, x.1, x.2.2⟩, fun x => ⟨x.2.1, x.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  e.trans (Equiv.sigmaCongrRight fun _ => w.closedEquiv _)

private def localTerm (z : ℂ) (v : w.Inner) (a : Fiber v) : ℂ :=
  term A z (group w ⟨v, a⟩)

private def row (z : ℂ) (v : w.Inner) (n : ℕ) : ℂ :=
  ∑' i, localTerm A z v ⟨n, i⟩

private theorem row_mul (h : A.AbVar) (z : ℂ) (v : w.Inner) (m : ℕ) :
    row A z v (v.1.deg * m) =
      (((FFPoly.poly (A.baseChange (w.innerPt v).hom)).aroots ℂ).map (· ^ m)).sum /
        m * (z ^ v.1.deg)^m := by
  have hd := v.1.deg_pos
  by_cases hm : m = 0
  · subst m; simp [row, localTerm, term, group]
  let n := v.1.deg * m
  have hn : n ≠ 0 := mul_ne_zero hd.ne' hm
  have eq (i : v.1.k →+* GaloisField B.p n) :
      localTerm A z v ⟨n, i⟩ =
        (((FFPoly.poly (A.baseChange (w.innerPt v).hom)).aroots ℂ).map (· ^ m)).sum /
          n * z ^ n := by
    let y := w.innerPt v
    let x := y.map i
    obtain ⟨c, -⟩ := (A.cart x.hom).exists_factor (A.cart y.hom)
      (show Sp.map i ≫ _ = _ from rfl)
    have e : Nat.card (GaloisField B.p n) = v.1.q ^ m := by
      rw [GaloisField.card _ _ hn, v.1.q_eq, ← pow_mul]
    rw [← FFPoly.tr_extension (h.baseChange y.hom).toGood (h.baseChange x.hom).toGood c m e]
    rfl
  rw [row, tsum_congr eq, tsum_const, v.1.card_emb hn, ite_eq_left (dvd_mul_right ..),
    nsmul_eq_mul]
  dsimp [n]
  rw [Nat.cast_mul, pow_mul]
  rw [← mul_assoc, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by exact_mod_cast hd.ne')]

omit [FFPoly.Available] in
private theorem row_support (z : ℂ) (v : w.Inner) :
    Function.support (row A z v) ⊆ Set.range (v.1.deg * ·) := by
  intro n hn
  suffices v.1.deg ∣ n by obtain ⟨m, rfl⟩ := this; exact ⟨_, rfl⟩
  by_contra h
  have ne : n ≠ 0 := fun e => h (e ▸ dvd_zero _)
  have : Finite (v.1.k →+* GaloisField B.p n) :=
    Finite.of_injective _ DFunLike.coe_injective
  have : IsEmpty (v.1.k →+* GaloisField B.p n) := by
    apply not_nonempty_iff.mp
    intro hex
    exact Nat.card_pos.ne' ((v.1.card_emb ne).trans (ite_eq_right h))
  exact hn (by simp [row])

private def value (z : ℂ) (v : w.Inner) : ℂ :=
  ((FFPoly.poly (A.baseChange (w.innerPt v).hom)).reverse.map
    (algebraMap ℚ ℂ)).eval (z ^ v.1.deg)

private theorem value_eq (h : A.AbVar) (z : ℂ) (hz : ‖z‖ < 1)
    (v : w.Inner) (hs : Summable (localTerm A z v)) :
    value A z v * exp (∑' i, localTerm A z v i) = 1 := by
  have hv := h.baseChange (w.innerPt v).hom
  have inj : Function.Injective (v.1.deg * ·) :=
    mul_right_injective₀ v.1.deg_pos.ne'
  obtain ⟨x, hx, e⟩ := exponential _ (roots hv) (z ^ v.1.deg) (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz v.1.deg_pos.ne')
  rw [hs.tsum_sigma]
  change _ * exp (∑' n, row A z v n) = _
  rw [← inj.tsum_eq (row_support A z v), tsum_congr (row_mul A h z v), hx.tsum_eq,
    value, (FFPoly.result hv.toGood).factor, Polynomial.eval_multiset_prod]
  simpa using e

private theorem sum_log (h : A.AbVar) (L : PolyFrac ℚ) (hL : IsL B.p A L) :
    let F := L.map (algebraMap ℚ ℂ)
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (term A z) (log (F.eval z)) := by
  intro F
  have hz : ContinuousAt (fun z : ℂ => B.p * ‖z‖) 0 :=
    continuousAt_const.mul continuousAt_id.norm
  filter_upwards [F.eventually_hasSum_log,
    hz.eventually (gt_mem_nhds (a:=1) (by simp))] with z hs hz
  refine hs.sigma_of_hasSum ?_ (summable A h z hz)
  intro n
  have := w.finite_pt (GaloisField B.p n)
  let := Fintype.ofFinite (w.U.pt (GaloisField B.p n))
  convert hasSum_fintype (fun b => term A z ⟨n, b⟩) (SummationFilter.unconditional _) using 1
  rcases n with (_ | n)
  · simp [term]
  unfold F
  rw [PolyFrac.ghost_map, hL _ (Nat.succ_pos _), traceSum, finsum_eq_sum_of_fintype,
    map_sum, Finset.sum_div, Finset.sum_mul]
  rfl

theorem incomplete (h : A.AbVar) (P : B.V → Polynomial ℚ)
    (hP : ∀ v : w.Inner,
      P v.1 = (FFPoly.poly (A.baseChange (w.innerPt v).hom)).reverse)
    (L : PolyFrac ℚ) (hL : IsL B.p A L) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      HasProd (fun v : w.Inner =>
        (((P v.1).map (algebraMap ℚ ℂ)).eval (z ^ v.1.deg))⁻¹)
        ((L.map (algebraMap ℚ ℂ)).eval z) := by
  let F := L.map (algebraMap ℚ ℂ)
  filter_upwards [sum_log A h L hL, Metric.ball_mem_nhds (0:ℂ) zero_lt_one,
    F.analyticAt_eval.continuousAt.eventually_ne (F.eval_zero ▸ one_ne_zero)]
    with z hs hz ne
  have ht : HasSum (fun x : (Σ v : w.Inner, Fiber v) => localTerm A z x.1 x.2)
      (log (F.eval z)) := (group w).hasSum_iff.mpr hs
  have hv (v) : Summable (localTerm A z v) := ht.summable.sigma_factor v
  have he := (ht.sigma (fun v => (hv v).hasSum)).cexp
  rw [exp_log ne] at he
  refine he.congr_fun (fun v => ?_)
  rw [hP v]
  exact inv_eq_of_mul_eq_one_right (value_eq A h z (by simpa using hz) v (hv v))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Euler
