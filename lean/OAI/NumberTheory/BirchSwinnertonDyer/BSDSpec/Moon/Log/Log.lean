module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Definitions
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Log.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Geo.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Geo.Height
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Euler products over closed points

Using the growth estimate from `Count`. We work via absolutely convergent
sums over pairs (closed point, positive integer).

Convergence arguments as in `Common/Euler/Analytic` (which fixes a
different dimension bound).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter
open scoped Topology

namespace BSDSpec.Moon.Log

variable {X B : Scheme.{0}} {Λ : Factors X} {s : ℂ}

private def term (Λ : Factors X) (x : CP X) (n : ℕ) (s : ℂ) : ℂ :=
  moment Λ x (n+1) * ((x.q : ℂ) ^ (-s)) ^ (n+1) / (n+1)

private def L (Λ : Factors X) (s : ℂ) : ℂ :=
  ∑' i : CP X × ℕ, term Λ i.1 i.2 s

variable [FiniteTypeZ X] [FiniteTypeZ B]

/-! ## Absolute convergence -/

private lemma analytic (x : CP X) (n : ℕ) : AnalyticAt ℂ (term Λ x n) s := by
  unfold term
  have h : (x.q : ℂ) ≠ 0 := by exact_mod_cast x.pos.ne'
  simp_rw [Complex.cpow_def_of_ne_zero h, div_eq_mul_inv]
  exact (analyticAt_const.mul
    ((analyticAt_const.mul analyticAt_id.neg).cexp.pow _)).mul analyticAt_const

variable {a : ℝ}

private lemma small (h : Tame Λ a) (x : CP X) (z : ℂ) (hz : z ∈ Λ x)
    {b : ℝ} (hs : b+a ≤ s.re) :
    ‖z * (x.q : ℂ) ^ (-s)‖ ≤ (x.q : ℝ) ^ (-b) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos x.pos, Complex.neg_re]
  refine (mul_le_mul_of_nonneg_right (h.norm_le _ _ hz) (by positivity)).trans ?_
  rw [← Real.rpow_add (by exact_mod_cast x.pos)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast x.one_lt.le) (by linarith)

private lemma bound (h : Tame Λ a) (x : CP X) (n : ℕ) {b : ℝ} (hs : b+a ≤ s.re) :
    ‖term Λ x n s‖ ≤ (Λ x).card * ((x.q : ℝ) ^ (-b)) ^ (n+1) := by
  rw [term, norm_div]
  refine (div_le_self (norm_nonneg _) (by
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos n)).trans ?_
  rw [moment, ← Multiset.sum_map_mul_right]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  apply (Multiset.sum_map_le_sum_map _ (fun _ => ((x.q : ℝ) ^ (-b)) ^ (n+1)) ?_).trans (by simp)
  intro z hz
  simp only [Function.comp_apply, ← mul_pow, _root_.norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (small h x z hz hs) _

private lemma convergence (h : Tame Λ a)
    {I : Type} {x : I → CP X} {d : ℝ} (hg : Geo.Growth x d) (hs : d+a < s.re) :
    Summable (fun t : I × ℕ => term Λ (x t.1) t.2 s) ∧
    AnalyticAt ℂ (fun z => ∑' t : I × ℕ, term Λ (x t.1) t.2 z) s := by
  obtain ⟨b, hd, hb⟩ := exists_between (show d < s.re - a by linarith)
  obtain ⟨N, hN⟩ := h.bound
  -- Index may be empty e.g. on complement in dimension zero.
  let r := (2:ℝ)^(-b)
  let w (t : I × ℕ) := (N : ℝ) * (((x t.1).q : ℝ) ^ (-b) * r^t.2)
  have hw : Summable w := by
    cases isEmpty_or_nonempty I
    · exact summable_zero.congr (fun t => isEmptyElim t.1)
    have hb' : 0 < b := (hg.nonneg Classical.ofNonempty).trans_lt hd
    have hgeo := summable_geometric_of_lt_one (show 0 ≤ r by unfold r; positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb'))
    exact ((hg.sum b hd).mul_of_nonneg hgeo
      (fun _ => by positivity) (fun _ => by unfold r; positivity)).mul_left _
  let U := {z : ℂ | b+a < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hmem : s ∈ U := show b+a < s.re by linarith
  have est (t : I × ℕ) (z : ℂ) (hz : z ∈ U) : ‖term Λ (x t.1) t.2 z‖ ≤ w t := by
    apply (bound h _ _ (le_of_lt (show b + a < z.re from hz))).trans
    rw [pow_succ']
    unfold w
    gcongr
    · exact hN _
    · exact Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by exact_mod_cast (x t.1).one_lt) (neg_nonpos.mpr ((hg.nonneg t.1).trans hd.le))
  refine ⟨hw.of_norm_bounded (fun t => est t s hmem), ?_⟩
  exact (Complex.differentiableOn_tsum_of_summable_norm hw
    (fun _ _ _ => (analytic _ _).differentiableAt.differentiableWithinAt)
    ho est).analyticAt (ho.mem_nhds hmem)

private lemma hasSum (h : Tame Λ a) (hs : dim X + a < s.re) :
    HasSum (fun t : CP X × ℕ => term Λ t.1 t.2 s) (L Λ s) :=
  (convergence h Geo.all hs).1.hasSum

private lemma roots (q : ℂ) (R : Multiset ℂ) (h : ∀ z ∈ R, ‖z * q‖ < 1) :
    ∃ u : ℂ,
      HasSum (fun n : ℕ => (R.map (· ^ (n+1))).sum * q ^ (n+1) / (n+1)) u ∧
      Complex.exp u = (R.map (fun z => 1 - z * q)).prod⁻¹ := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @cons z R ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    obtain ⟨u, hu, he⟩ := ih h.2
    have hz : 1 - z * q ≠ 0 := sub_ne_zero.mpr (by
      intro e; simpa [← e] using h.1)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, add_mul, add_div]
    refine ⟨-Complex.log (1 - z * q) + u, HasSum.add ?_ hu, ?_⟩
    · simpa [mul_pow] using (hasSum_nat_add_iff' 1).mpr
        (Complex.hasSum_taylorSeries_neg_log h.1)
    · rw [Complex.exp_add, Complex.exp_neg, Complex.exp_log hz, he, mul_inv]

private lemma exp_local (h : Tame Λ a) (hs : a < s.re) (x : CP X) :
    Complex.exp (∑' n, term Λ x n s) = (invLocal Λ x s)⁻¹ := by
  obtain ⟨u, hu, he⟩ := roots ((x.q : ℂ) ^ (-s)) (Λ x) fun z hz =>
    (small h x z hz (sub_add_cancel s.re a).le).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast x.one_lt) (by linarith))
  unfold term moment
  rwa [hu.tsum_eq]

private lemma product (h : Tame Λ a) (hs : dim X + a < s.re) :
    Summable (fun x => ‖(invLocal Λ x s)⁻¹ - 1‖) ∧
    HasProd (fun x => (invLocal Λ x s)⁻¹) (Complex.exp (L Λ s)) := by
  have H : HasSum (fun x => ∑' n, term Λ x n s) (L Λ s) :=
    (hasSum h hs).prod_fiberwise (fun x => ((hasSum h hs).summable.prod_factor x).hasSum)
  simp_rw [← exp_local h (by linarith : a < s.re)]
  constructor
  · apply Summable.norm
    refine (H.summable.norm.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [H.summable.tendsto_cofinite_zero.eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx
    exact Complex.norm_exp_sub_one_le (mem_ball_zero_iff.mp hx).le
  · change Tendsto _ atTop (𝓝 _) at H
    simpa only [HasProd, Complex.exp_sum] using! H.cexp

public lemma absolute (h : Tame Λ a) (hs : dim X + a < s.re) :
    Summable (fun x => ‖(invLocal Λ x s)⁻¹ - 1‖) :=
  (product h hs).1

/-! ## Unit factors -/

private def Continues (l : ℂ → ℂ) (e : ℝ) (m : ℂ → ℕ) : Prop :=
  (∀ s : ℂ, s.re ≠ e → m s = 0) ∧
  ∃ F : ℂ → ℂ,
    (∀ s : ℂ, e - 1/2 < s.re →
      AnalyticAt ℂ F s ∧ analyticOrderAt F s = m s) ∧
    (∀ s : ℂ, e < s.re → F s = Complex.exp (-l s))

variable {w : ℕ} {m : ℂ → ℕ}

private lemma criterion (h : Tame Λ ((w : ℝ)/2)) :
    HasOrders Λ w m ↔ Continues (L Λ) (edge X w) m := by
  constructor
  · rintro ⟨hm, F, ha, hp⟩
    refine ⟨hm, F, ha, fun s hs => ?_⟩
    rw [Complex.exp_neg, ← (hp s hs).2.unique (product h hs).2, inv_inv]
  · rintro ⟨hm, F, ha, hp⟩
    refine ⟨hm, F, ha, fun s hs => ?_⟩
    rw [hp s hs, Complex.exp_neg, inv_inv]
    exact product h hs

private lemma step {l l' : ℂ → ℂ} {e : ℝ} (f : ℂ → ℂ)
    (ha : ∀ s : ℂ, e - 1/2 < s.re → AnalyticAt ℂ f s)
    (he : ∀ s : ℂ, e < s.re → l' s = f s + l s) :
    Continues l e m → Continues l' e m := by
  rintro ⟨hm, F, hF, hp⟩
  refine ⟨hm, fun s => Complex.exp (-f s) * F s, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨ah, oh⟩ := hF s hs
    have af := (ha s hs).neg.cexp
    refine ⟨af.mul ah, ?_⟩
    refine (analyticOrderAt_mul af ah).trans ?_
    have h0 : analyticOrderAt (Complex.exp ∘ (-f)) s = 0 :=
      analyticOrderAt_eq_zero.mpr (.inr (Complex.exp_ne_zero _))
    rw [oh, h0, zero_add]
  · beta_reduce
    rw [hp s hs, he s hs, neg_add, Complex.exp_add]

private lemma unique {l : ℂ → ℂ} {e : ℝ} {m' : ℂ → ℕ} :
    Continues l e m → Continues l e m' → m = m' := by
  rintro ⟨hm, F, hF, hp⟩ ⟨hm', G, hG, hp'⟩
  let U := {s : ℂ | e - 1/2 < s.re}
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear _
  have ho (a : ℝ) : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : (↑(e+1 : ℝ) : ℂ) ∈ U := show _ < e+1 by linarith
  have eq : Set.EqOn F G U := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun s hs => (hF s hs).1) (fun s hs => (hG s hs).1) hc.isPreconnected hz
    filter_upwards [(ho e).mem_nhds (show e < e+1 by linarith)] with s hs
    rw [hp s hs, hp' s hs]
  funext s
  by_cases hs : s.re = e
  · have hs' : s ∈ U := show e - 1/2 < s.re by linarith
    have h := analyticOrderAt_congr (eq.eventuallyEq_of_mem ((ho _).mem_nhds hs'))
    rw [(hF s hs').2, (hG s hs').2] at h
    exact_mod_cast h
  · rw [hm s hs, hm' s hs]

/-! ## Shrinking -/

public lemma dim_open [IrreducibleSpace X] [Nonempty B]
    (j : B ⟶ X) [IsOpenImmersion j] :
    dim B = dim X :=
  Geo.dim_flat_qf j

public lemma shrink_orders [IrreducibleSpace X] [Nonempty B]
    (j : B ⟶ X) [IsOpenImmersion j]
    (h : Tame Λ ((w : ℝ)/2)) (m : ℂ → ℕ) :
    HasOrders (Λ ∘ CP.map j) w m ↔ HasOrders Λ w m := by
  have e : edge B w = edge X w := by simp [edge, dim_open j]
  rw [criterion h, criterion (h.shrink j), e]
  let S := Set.range (CP.map j)
  let f (s : ℂ) := ∑' i : ↑Sᶜ × ℕ, term Λ i.1 i.2 s
  have hc (s : ℂ) (hs : edge X w - 1/2 < s.re) :=
    convergence h (Geo.complement j) (s := s) (by unfold edge at hs; linarith)
  have eq (s : ℂ) (hs : edge X w < s.re) :
      L Λ s = f s + L (Λ ∘ CP.map j) s := by
    rw [← e] at hs
    have hB := (hasSum (h.shrink j) hs).summable
    rw [e] at hs
    have hX := (hasSum h hs).summable
    have hS := (hc s (by linarith)).1
    rw [L, hX.tsum_prod, L, hB.tsum_prod, add_comm]
    dsimp only [f]
    rw [hS.tsum_prod]
    rw [← (hX.prod.subtype (· ∈ S)).tsum_add_tsum_compl (hX.prod.subtype _)]
    congr 1
    rw [← (Equiv.ofInjective _ (CP.injective_open j)).tsum_eq]
    refine tsum_congr fun y => tsum_congr fun n => ?_
    simp [term, CP.q_open, moment]
  refine ⟨step f (fun s hs => (hc s hs).2) eq,
    step (-f) (fun s hs => (hc s hs).2.neg) (fun s hs => ?_)⟩
  rw [eq s hs, Pi.neg_apply, neg_add_cancel_left]

public theorem independence : Independence := by
  rintro X Y _ _ _ _ Λ Λ' w m m' h h' ⟨W, i, j, _, _, hd, -, hΛ⟩ hm hm'
  have := FiniteTypeZ.of_open i
  have : Nonempty W := hd.nonempty
  refine ⟨(dim_open i).symm.trans (dim_open j), ?_⟩
  have e : Λ ∘ CP.map i = Λ' ∘ CP.map j := funext fun x => hΛ x _ _ rfl rfl
  rw [← shrink_orders i h, criterion (h.shrink i), e] at hm
  rw [← shrink_orders j h', criterion (h'.shrink j)] at hm'
  exact unique hm hm'

/-! ## Pushing -/

variable {d : ℕ} {g : X ⟶ B} {M : ℕ → Factors B}

private lemma cp (q n : ℕ) (z : ℂ) :
    ((q : ℂ) ^ z) ^ n = ((q^n : ℕ) : ℂ) ^ z := by
  rw [← Complex.cpow_mul_nat, mul_comm]
  simpa using Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg q) n z

private lemma transfer_term (y : CP B) (n : ℕ) (t : Fiber g y n) :
    term Λ t.val.1 t.val.2 s =
      (g.residueDegree t.val.1 : ℂ) * moment Λ t.val.1 (t.val.2+1) *
        ((y.q : ℂ) ^ (-s)) ^ (n+1) / (n+1) := by
  have e : (g.residueDegree t.val.1 : ℂ) * (t.val.2 + 1) = n+1 := by exact_mod_cast deg t
  have h : (g.residueDegree t.val.1 : ℂ) ≠ 0 := by exact_mod_cast (t.val.1.degree_pos g).ne'
  rw [term, cp, norm_pow, ← cp, ← e]
  field_simp

private lemma transfer (h : Pushes d g Λ M) (y : CP B) (n : ℕ) :
    HasSum (fun t : Fiber g y n => term Λ t.val.1 t.val.2 s)
      (∑ i ∈ Finset.range (2*d+1), (-1)^i * term (M i) y n s) := by
  let := Fintype.ofFinite (Fiber g y n)
  convert hasSum_fintype _ using 1
  simp_rw [transfer_term]
  rw [← Finset.sum_div, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, pushed_moment h]
  rw [Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by unfold term; ring

public theorem orders (h : Pushes d g Λ M)
    (hd : dim X = d + dim B)
    (hΛ : Tame Λ ((w : ℝ)/2))
    (hlo : Lower w d M)
    (htop : Tame (M (2*d)) (↑(w+2*d : ℕ) / 2))
    (hm : HasOrders (M (2*d)) (w+2*d) m) :
    HasOrders Λ w m := by
  rw [criterion htop] at hm
  rw [criterion hΛ, edge_shift w hd]
  refine step (fun s => ∑ i ∈ Finset.range (2*d), (-1)^i * L (M i) s) ?_ ?_ hm
  · intro s hs
    refine Finset.analyticAt_fun_sum _ fun i hi => analyticAt_const.mul ?_
    exact (convergence (hlo i (Finset.mem_range.mp hi)) Geo.all
      (by unfold edge at hs; linarith)).2
  · intro s hs
    have ess : L Λ s = ∑ i ∈ Finset.range (2*d+1), (-1)^i * L (M i) s := by
      have hX := hasSum hΛ (show edge X w < s.re by rwa [edge_shift w hd])
      have regroup : HasSum (fun t : CP B × ℕ =>
          ∑ i ∈ Finset.range (2*d+1), (-1)^i * term (M i) t.1 t.2 s) (L Λ s) := by
        refine ((Equiv.sigmaFiberEquiv (map g)).hasSum_iff.mpr hX).sigma ?_
        rintro ⟨y, n⟩
        exact transfer h y n
      refine regroup.unique (hasSum_sum fun i hi => HasSum.mul_left _ ?_)
      rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).eq_or_lt with rfl | hi
      · exact hasSum htop hs
      · exact hasSum (hlo i hi) (by unfold edge at hs; linarith)
    simpa [Finset.sum_range_succ, pow_mul] using ess

end BSDSpec.Moon.Log

end OAI.NumberTheory.BirchSwinnertonDyer
