module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies

/-!
# Littlewood–Paley type assembly estimates

We give an operator series criterion going from estimates in weighted
spaces on every term to an estimate on the whole series. It uses ℓ² in
the series variable, on both the input and output weights. In particular
for dyadically-indexed series it suffices to have estimates with shifted
Sobolev exponents on both sides at costs scaled by powers of the dyadic
parameter.

The summation is in the matrix topology (unconditional convergence of
each entry separately). The estimate is uniform in the partial sum, i.e.,
`MSeriesBd` at the final weights. In particular we can left- or right-multiply
through such a sum by a matrix bounded at compatible weights.

* `MSeriesBd`: operator bound uniform on finite partial sums.
* `RMSeries`: large-scale version.
* `MSeriesBd.lp`, `RMSeries.lp`: assembly estimate.
* `RMSeries.dyad`: dyadic special case.

Used e.g. to join up dyadic spatial cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section

open Micro Filter

variable {I J K α : Type}

/-- Bound uniform in the finite partial sum. -/
@[expose] def MSeriesBd (w : Wt I) (z : Wt J) (T : α → MatOp I J) (c : ℝ) : Prop :=
  ∀ s : Finset α, MBd w z (∑ a ∈ s, T a) c

namespace MSeriesBd

variable {w w' : Wt I} {z z' : Wt J} {v : Wt K} {T : α → MatOp I J} {c : ℝ}

private theorem summable_real {f : α → ℝ} (h : ∀ s : Finset α, |∑ a ∈ s, f a| ≤ c) :
    Summable f := by
  refine Summable.of_abs (summable_of_sum_le (c := c + c) (fun a => abs_nonneg _) fun s => ?_)
  let p a := 0 ≤ f a
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  apply add_le_add
  · refine le_trans ?_ (abs_le.mp (h (s.filter p))).2
    exact Finset.sum_le_sum fun a ha => (abs_of_nonneg (Finset.mem_filter.mp ha).2).le
  · refine le_trans ?_ (neg_le.mp (abs_le.mp (h (s.filter fun a => ¬ p a))).1)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun a ha => (abs_of_neg (not_le.mp (Finset.mem_filter.mp ha).2)).le

private theorem summable_complex {f : α → ℂ} (h : ∀ s : Finset α, ‖∑ a ∈ s, f a‖ ≤ c) :
    Summable f := by
  have hre : Summable (fun a => (f a).re) :=
    summable_real fun s => by rw [← Complex.re_sum]; exact (Complex.abs_re_le_norm _).trans (h s)
  have him : Summable (fun a => (f a).im) :=
    summable_real fun s => by rw [← Complex.im_sum]; exact (Complex.abs_im_le_norm _).trans (h s)
  exact ((Complex.summable_ofReal.mpr hre).add
    ((Complex.summable_ofReal.mpr him).mul_right Complex.I)).congr fun a => Complex.re_add_im _

theorem summable (h : MSeriesBd w z T c) : Summable T :=
  MatOp.summable_iff.mpr fun j i =>
    summable_complex fun s => by rw [← MatOp.sum_get]; exact (h s).get_le' j i

theorem tsum (h : MSeriesBd w z T c) : MBd w z (∑' a, T a) c :=
  MBd.of_tendsto h.summable.hasSum (.of_forall h)

theorem hasSum_mul (h : MSeriesBd w z T c) {S : MatOp K I} (hs : MMaps v w S) :
    HasSum (fun a => T a ⊚ S) ((∑' a, T a) ⊚ S) := by
  unfold HasSum
  simp only [← MatOp.sum_mul]
  exact MatOp.tendsto_mul_const h.summable.hasSum (.of_forall h) hs

theorem hasSum_const_mul (h : MSeriesBd w z T c) {S : MatOp J K} (hs : MMaps z v S) :
    HasSum (fun a => S ⊚ T a) (S ⊚ ∑' a, T a) := by
  unfold HasSum
  simp only [← MatOp.mul_sum]
  exact MatOp.tendsto_const_mul hs h.summable.hasSum (.of_forall h)

theorem wmono (h : MSeriesBd w z T c) (hw : w ≤ w') (hz : z' ≤ z) :
    MSeriesBd w' z' T c :=
  fun s => (h s).wmono hw hz

end MSeriesBd

/-! ## The assembly estimate -/

/-- The weights `u`, squared-summed in the series variable, are controlled
by the weight `w`. -/
@[expose] def SparseWeights (w : Wt I) (u : α → Wt I) (D : ℝ) : Prop :=
  ∀ (s : Finset α) (i), ∑ a ∈ s, u a i ^ 2 ≤ D * w i ^ 2

section

variable {w : Wt I} {z : Wt J} {u : α → Wt I} {v : α → Wt J} {D c : ℝ} {T : α → MatOp I J}

theorem SparseWeights.bound (h : SparseWeights w u D) (hD : 0 ≤ D)
    (s : Finset α) {x : Arr I} (hx : FinSupp x) (hb : Ball w x 1) :
    ∑ a ∈ s, wnorm (u a) x ^ 2 ≤ D := by
  calc
    _ ≤ D * wnorm w x ^ 2 := by
      refine hasSum_le (fun i => ?_)
        (hasSum_sum (fun a _ => (hx.fits (u a)).energy)) ((hx.fits w).energy.mul_left D)
      simp only [mul_pow, ← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h s i) (sq_nonneg _)
    _ ≤ D := mul_le_of_le_one_right hD
      (pow_le_one₀ (wnorm_nonneg ..) hb.wnorm_le)

/-- Assembly by a square function estimate: if `T a` is bounded from
`u a` to `v a` uniformly in `a`, then the sum is bounded from `w` to `z`
as long as `u a` and `(v a)⁻¹` satisfy the sparseness condition relative
to `w` and `z⁻¹`. -/
theorem MSeriesBd.lp (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hu : SparseWeights w u D) (hv : SparseWeights (z⁻¹) (fun a => (v a)⁻¹) D)
    (h : ∀ a, MBd (u a) (v a) (T a) c) :
    MSeriesBd w z T (c * D) := by
  refine fun s => MBd.of_pair fun x y hx hy bx by' => ?_
  rw [MatOp.sum_ap, pair_sum_right]
  let L a := wnorm (u a) x
  let M a := wnorm (v a)⁻¹ y
  calc
    _ ≤ ∑ a ∈ s, c * (M a * L a) := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [mul_left_comm]
      exact (hy.fits _).self.pair_le ((h a).ap (hx.fits _).self)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      have q : ∑ a ∈ s, M a * L a ≤ ∑ a ∈ s, (L a ^ 2 + M a ^ 2) / 2 :=
        Finset.sum_le_sum fun a _ => by linarith only [sq_nonneg (L a - M a)]
      rw [← Finset.sum_div, Finset.sum_add_distrib] at q
      refine q.trans ((div_le_iff₀ zero_lt_two).mpr ?_)
      rw [mul_two]
      exact add_le_add (hu.bound hD s hx bx) (hv.bound hD s hy by')
end

/-! ## Large-scale version -/

open Ultra

section

-- Here `α` too can vary.

variable {A B ι : Hy Type} {w w' : [UIdx] → Wt A} {z z' : [UIdx] → Wt B}
  {u : [UIdx] → ι → Wt A} {v : [UIdx] → ι → Wt B}
  {T : [UIdx] → ι → MatOp A B} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {c D : Hy ℝ}

/-- A uniform bound on partial sums, with cost related to `c` by `R`
(e.g. big or little O). -/
@[expose] def RMSeries (R : Hy ℝ → Hy ℝ → Prop) (w : [UIdx] → Wt A) (z : [UIdx] → Wt B)
    (T : [UIdx] → ι → MatOp A B) (c : Hy ℝ) : Prop :=
  ∃ a : Hy ℝ, Ev (MSeriesBd w z T a) ∧ R a c

abbrev OMSeries (b : Budget) := @RMSeries A B ι b.Bound

namespace RMSeries

theorem sum (h : RMSeries R w z T c) (s : [UIdx] → Finset ι) :
    RMB R w z (∑ i ∈ s, T i) c := by
  obtain ⟨a, ha, g⟩ := h
  exact ⟨a, ha.mono (fun h => h s), g⟩

theorem summable (h : RMSeries R w z T c) : Ev (Summable T) := by
  obtain ⟨a, ha, _⟩ := h
  exact ha.mono (fun h => h.summable)

theorem tsum (h : RMSeries R w z T c) : RMB R w z (∑' i, T i) c := by
  obtain ⟨a, ha, g⟩ := h
  exact ⟨a, ha.mono (fun h => h.tsum), g⟩

theorem wmono_ev (h : RMSeries R w z T c) (hw : Ev (w ≤ w')) (hz : Ev (z' ≤ z)) :
    RMSeries R w' z' T c := by
  obtain ⟨a, ha, g⟩ := h
  refine ⟨a, ?_, g⟩
  filter_upwards [ha, hw, hz] with _ ha hw hz
  exact ha.wmono hw hz

end RMSeries

variable [hr : GRel R b]
include hr

/-- A bound on costs for each hyper-index yields a uniform bound. -/
theorem RMB.uniform_cost [Testable ι]
    (h : ∀ i : [UIdx] → ι, RMB R (u i) (v i) (T i) c) :
    ∃ a : Hy ℝ, R a c ∧ Ev (0 ≤ a) ∧ Ev (∀ i, MBd (u i) (v i) (T i) a) := by
  have hm : Ev (∀ i, MMaps (u i) (v i) (T i)) := Testable.ev_all fun i => (h i).maps
  obtain ⟨a, g, ha, hu⟩ := Testable.uniform_mul (R := R)
    (fun i => bdNorm (u i) (v i) (T i).run) (fun _ => 1) c
    (fun i => by simp only [mul_one]; exact (RMB.iff.mp (h i)).2)
    (.of_forall (fun _ => zero_le_one))
  refine ⟨a, g, ha, ?_⟩
  filter_upwards [hm, hu] with _ hm hu
  exact fun i => (hm i).self.mono (by simpa using hu i)

theorem RMSeries.lp [Testable ι] (hD : Ev (0 ≤ D)) (hD' : D ≲[b] 1)
    (hu : Ev (SparseWeights w u D))
    (hv : Ev (SparseWeights z⁻¹ (fun i => (v i)⁻¹) D))
    (h : ∀ i : [UIdx] → ι, RMB R (u i) (v i) (T i) c) :
    RMSeries R w z T c := by
  obtain ⟨a, g, ha, he⟩ := RMB.uniform_cost h
  refine ⟨a * D, ?_, by simpa only [mul_one] using GRel.mul_left g hD'⟩
  filter_upwards [hD, hu, hv, ha, he] with _ hD hu hv ha he
  exact MSeriesBd.lp hD ha hu hv he

/-! Meets, joins, balancing -/

variable {S : [UIdx] → MatOp A B}

theorem RMB.inf_w (h : RMB R w z S c) (k : RMB R w' z S c) :
    RMB R (w ⊓ w') z S c := by
  obtain ⟨a, ha, ga⟩ := h
  obtain ⟨d, hd, gd⟩ := k
  refine ⟨a + d, ?_, GRel.add ga gd⟩
  filter_upwards [ha, hd] with _ ha hd
  have := ha.inf hd
  rwa [inf_idem] at this

theorem RMB.sup_z (h : RMB R w z S c) (k : RMB R w z' S c) :
    RMB R w (z ⊔ z') S c := by
  obtain ⟨a, ha, ga⟩ := h
  obtain ⟨d, hd, gd⟩ := k
  refine ⟨a + d, ?_, GRel.add ga gd⟩
  filter_upwards [ha, hd] with _ ha hd
  have := ha.sup hd
  rwa [sup_idem] at this

/-- Change weights to balance out a factor of the cost. -/
theorem RMB.balance (h : RMB R w z S (c * D)) (hd : Ev (0 < D))
    (le : Ev (∀ j i, S.get j i ≠ 0 → z' j / z j ≤ D⁻¹ * (w' i / w i))) :
    RMB R w' z' S c := by
  obtain ⟨a, ha, g⟩ := h
  refine ⟨a * D⁻¹, ?_, GRel.post (GRel.mul_left g (.refl (D⁻¹))) ?_⟩
  · filter_upwards [ha, hd, le] with _ ha hd le
    exact MBd.change (T := S) ha (inv_pos.mpr hd).le le
  · apply b.of_bound
    apply Bound.of_abs_le
    filter_upwards [hd] with _ hd
    rw [mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]

end

/-! ## Geometric sums -/

namespace Dyad

variable {g x : ℝ}

/-- Small off scale `x ~ p`. -/
@[expose] def matchCost (x p : ℝ) : ℝ := min (x / p) (p / x)

theorem matchCost_pos (hx : 0 < x) {p : ℝ} (hp : 0 < p) : 0 < matchCost x p :=
  lt_min (div_pos hx hp) (div_pos hp hx)

theorem matchCost_one (hx : 0 < x) {p : ℝ} (hp : 0 < p) : matchCost x p ≤ 1 := by
  rcases le_total x p with h|h
  · exact (min_le_left ..).trans ((div_le_one hp).mpr h)
  · exact (min_le_right ..).trans ((div_le_one hx).mpr h)

theorem matchCost_sq (hx : 0 < x) {p : ℝ} (hp : 0 < p) : matchCost x p ^ 2 ≤ matchCost x p := by
  rw [sq]
  exact mul_le_of_le_one_right (matchCost_pos hx hp).le (matchCost_one hx hp)

/-- A convenient constant for geometric sums at ratio `g > 1`. -/
@[expose] def geoCost (g : ℝ) : ℝ := 2 * (g + 1) / (g - 1)

theorem geoCost_pos (hg : 1 < g) : 0 < geoCost g := by
  unfold geoCost
  have := zero_lt_one.trans hg
  have := sub_pos.mpr hg
  positivity

private theorem telescoping (hg : 1 < g) {y : ℝ} (hy : 0 < y) :
    matchCost y 1 ≤ geoCost g * (1 / (1 + y / g) - 1 / (1 + y)) := by
  have hg' := zero_lt_one.trans hg
  have h := sub_pos.mpr hg
  set M := matchCost y 1
  have h1 : M ≤ y := (min_le_left ..).trans_eq (div_one _)
  have h2 : M * y ≤ y := mul_le_of_le_one_left hy.le (matchCost_one hy one_pos)
  have h3 : M * y ≤ 1 := (le_div_iff₀ hy).mp (min_le_right ..)
  have h4 : M * ((g+y) * (1+y)) ≤ 2 * (g+1) * y := by
    linarith only [mul_le_mul_of_nonneg_right h1 hg'.le,
      h2, mul_le_mul_of_nonneg_right h2 hg'.le,
      mul_le_mul_of_nonneg_right h3 hy.le]
  calc
    M ≤ 2 * (g+1) * y / ((g+y) * (1+y)) := (le_div_iff₀ (by positivity)).mpr h4
    _ = _ := by
      unfold geoCost
      have e : 1 + y / g = (g+y) / g := by rw [add_div, div_self hg'.ne']
      rw [e, one_div, inv_div]
      field_simp
      ring

theorem sum_matchCost_le (hg : 1 < g) (hx : 0 < x) (s : Finset ℕ) :
    ∑ k ∈ s, matchCost x (g ^ k) ≤ geoCost g := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  have hg' := zero_lt_one.trans hg
  have gp (k : ℕ) : 0 < g ^ k := pow_pos hg' _
  let f (k : ℕ) := 1 / (1 + x / g ^ k)
  calc
    _ ≤ ∑ k ∈ Finset.range n, matchCost x (g ^ k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hn (fun k _ _ => (matchCost_pos hx (gp k)).le)
    _ ≤ ∑ k ∈ Finset.range n, geoCost g * (f (k+1) - f k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have e : matchCost (x / g^k) 1 = matchCost x (g^k) := by
        unfold matchCost
        rw [div_one, one_div, inv_div]
      dsimp only [f]
      rw [← e, pow_succ, ← div_div]
      exact telescoping hg (div_pos hx (gp k))
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub]
      apply mul_le_of_le_one_right (geoCost_pos hg).le
      have h0 : 0 ≤ f 0 := by unfold f; positivity
      refine (sub_le_self _ h0).trans ?_
      unfold f
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (div_pos hx (gp n)).le)

/-! ## Shifting Sobolev exponents -/

variable (w : SobWt I)

/-- Shift by `r` powers of (frequency / scale). -/
private def stripe (s r : ℝ) {p : ℝ} (hp : 0 < p) : Wt I :=
  ⟨fun i => w (s+r) i / p ^ r, fun i => div_pos ((w _).pos i) (Real.rpow_pos_of_pos hp _)⟩

private theorem stripe_ratio (s r : ℝ) {p : ℝ} (hp : 0 < p) (i) :
    stripe w s r hp i / w (s+r) i = (p ^ r)⁻¹ := by
  change _ / p ^ r / _ = _
  rw [div_right_comm, div_self ((w _).ne_zero i), one_div]

private theorem inf_stripe (s : ℝ) {p : ℝ} (hp : 0 < p) (i) :
    (stripe w s 1 hp ⊓ stripe w s (-1) hp) i = matchCost (w.freq i) p * w s i := by
  rw [matchCost, min_mul_of_nonneg _ _ ((w s).pos i).le, Wt.inf_apply]
  change min (w (s+1) i / p ^ (1:ℝ)) (w (s + -1) i / p ^ (-1:ℝ)) = _
  rw [w.add, w.add, w.neg, Wt.mul_apply, Wt.mul_apply, Wt.inv_apply, w.one,
    Real.rpow_one, Real.rpow_neg hp.le, Real.rpow_one]
  congr 1
  · ring
  · rw [div_inv_eq_mul]
    ring

private theorem sparse_stripe (s : ℝ) (hg : 1 < g) (gp : ∀ k : ℕ, 0 < g^k) :
    SparseWeights (w s)
      (fun k => stripe w s 1 (gp k) ⊓ stripe w s (-1) (gp k))
      (geoCost g) := by
  intro a i
  simp only [inf_stripe, mul_pow, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_trans
    (Finset.sum_le_sum fun k _ => matchCost_sq (w.freq_pos i) (gp k))
    (sum_matchCost_le hg (w.freq_pos i) _)

private theorem inv_stripe (s r : ℝ) {p : ℝ} (hp : 0 < p) :
    (stripe w s r hp)⁻¹ = stripe w (-s) (-r) hp := by
  refine Wt.ext' fun i => ?_
  change (w (s+r) i / p ^ r)⁻¹ = w (-s + -r) i / p ^ (-r)
  rw [← neg_add, w.neg, Wt.inv_apply, Real.rpow_neg hp.le, inv_div, inv_div_inv]

private theorem sparse_dual (s : ℝ) (hg : 1 < g) (gp : ∀ k : ℕ, 0 < g^k) :
    SparseWeights (w s)⁻¹
      (fun k => (stripe w s (-1) (gp k) ⊔ stripe w s 1 (gp k))⁻¹)
      (geoCost g) := by
  simp only [inv_sup, inv_stripe, neg_neg, SobWt.inv]
  exact sparse_stripe w (-s) hg gp

end Dyad

section

variable {A B : Hy Type} {w : [UIdx] → SobWt A} {z : [UIdx] → SobWt B}
  {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
  {T : [UIdx] → ℕ → MatOp A B} {c : Hy ℝ} {s t g : ℝ}
include hr

open Dyad

/-- Dyadic assembly criterion. Suppose we can bound each term at scale
`p = g ^ k`, with shifts `u`, `v` in the Sobolev exponents on source and
target sides respectively, at the corresponding cost `p ^ (v-u)`.
Then we have an estimate for the series at the given exponents. -/
theorem RMSeries.dyad (hg : 1 < g)
    (h : ∀ (k : Hy ℕ), ∀ u : ℝ, (u = 1 ∨ u = -1) → ∀ v : ℝ, (v = 1 ∨ v = -1) →
      RMB R (w (s+u)) (z (t+v)) (T k) (c * (g ^ k) ^ (v-u))) :
    RMSeries R (w s) (z t) T c := by
  have gp (k : ℕ) : 0 < g ^ k := pow_pos (zero_lt_one.trans hg) _
  refine RMSeries.lp (.of_forall (geoCost_pos hg).le) (b.of_bound (.const _))
    (.of_forall (sparse_stripe w s hg gp)) (.of_forall (sparse_dual z t hg gp))
    fun k => ?_
  have H (u : ℝ) (hu : u = 1 ∨ u = -1) (v : ℝ) (hv : v = 1 ∨ v = -1) :
      RMB R (stripe w s u (gp k)) (stripe z t v (gp k)) (T k) c := by
    refine (h k u hu v hv).balance (.of_forall (Real.rpow_pos_of_pos (gp k) _)) ?_
    refine .of_forall (fun j i _ => ?_)
    rw [stripe_ratio, stripe_ratio, Real.rpow_sub (gp k), inv_div,
      mul_comm, ← mul_div_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (gp k) _).ne', one_div]
  exact ((H _ (.inl rfl) _ (.inr rfl)).sup_z (H _ (.inl rfl) _ (.inl rfl))).inf_w
    ((H _ (.inr rfl) _ (.inr rfl)).sup_z (H _ (.inr rfl) _ (.inl rfl)))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
