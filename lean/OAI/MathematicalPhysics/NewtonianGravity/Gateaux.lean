module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Complex analyticity via lines

Criterion `AnalyticOnNhd.of_line`: on an open set in a complex normed space,
locally bounded maps into a complex Banach space which are holomorphic on
lines have convergent power series. In particular:

* `DifferentiableOn.analyticOnNhd_banach`
* `TendstoLocallyUniformlyOn.analyticOnNhd`
* `AnalyticOnNhd.of_separate`, `.of_postcomp`, `.of_eval`,
  `.exists_curry`, `.intervalIntegral`, etc.

Proof sketch for `of_line`:

* Weak criterion in one variable. If continuous, test the Cauchy integral
  formula via a separating family of continuous linear maps. With a norming
  family and local boundedness, continuity follows by Schwarz.
* For a bounded separately holomorphic function on a bidisk, slopes in the
  second variable converge uniformly, so the partial derivative in the second
  variable is holomorphic in the first. Also the derivative along the diagonal
  is the sum of partials.
* By restriction to bidisks we now have a linear directional derivative operator;
  the operator-valued function again satisfies our hypotheses: for holomorphicity
  on lines use the weak criterion testing on unit vectors.
* Iterate to obtain the power series. To bound the iterated derivative of order n,
  shrink the domain n times, each time by a 1/(n+1) fraction of the original radius;
  this gives the needed norm bounds after dividing by n!. Check the series sums to
  our function by restriction to lines and classical one-variable theory.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Metric
open scoped Topology

namespace Gateaux

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {r M : ℝ}

omit [NormedSpace ℂ F] in
lemma mapsTo {f : ℂ → F} {z : ℂ}
    (hb : ∀ w ∈ ball z r, ‖f w‖ ≤ M) :
    MapsTo f (ball z r) (closedBall (f z) (2 * M)) := by
  intro w hw
  rw [mem_closedBall, two_mul]
  exact (dist_le_norm_add_norm ..).trans
    (add_le_add (hb w hw) (hb z (mem_ball_self (pos_of_mem_ball hw))))

section weak

variable [CompleteSpace F] [CompleteSpace G]
variable {ι : Type*} {f : ℂ → F} {z : ℂ} {s : Set ℂ}

lemma map_circle (L : F →L[ℂ] G) (h : CircleIntegrable f z r) :
    L (∮ w in C(z, r), f w) = ∮ w in C(z, r), L (f w) := by
  rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm h.out]
  simp only [map_smul]

lemma weak (hs : s ∈ 𝓝 z) (hc : ContinuousOn f s) (L : ι → F →L[ℂ] G)
    (sep : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (h : ∀ i, DifferentiableOn ℂ (fun w => L i (f w)) s) : DifferentiableAt ℂ f z := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hs
  have hc := hc.mono (sphere_subset_closedBall.trans hs)
  have ha := hasFPowerSeriesOn_cauchy_integral (R := ⟨r, hr.le⟩) (hc.circleIntegrable hr.le) hr
  apply ha.analyticAt.differentiableAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z hr] with w hw
  symm
  apply sep
  intro i
  have c : ContinuousOn (fun u => (u - w)⁻¹) (sphere z r) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun u hu => sub_ne_zero.mpr ?_
    rintro rfl
    exact (mem_ball.mp hw).ne hu
  rw [map_smul, map_circle]
  swap
  · exact (c.smul hc).circleIntegrable hr.le
  simp only [map_smul]
  exact ((h i).diffContOnCl_ball hs).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

lemma norming (hs : s ∈ 𝓝 z) (hb : ∃ M, ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ M)
    (L : ι → F →L[ℂ] G) (le : ∀ i y, ‖L i y‖ ≤ ‖y‖)
    (norm : ∀ y M, 0 ≤ M → (∀ i, ‖L i y‖ ≤ M) → ‖y‖ ≤ M)
    (h : ∀ i, DifferentiableOn ℂ (fun w => L i (f w)) s) : DifferentiableAt ℂ f z := by
  obtain ⟨M, hb⟩ := hb
  have hM := (norm_nonneg _).trans hb.self_of_nhds
  obtain ⟨t, ht, op, hz⟩ := _root_.mem_nhds_iff.mp (inter_mem hs hb)
  have hd i := (h i).mono (ht.trans inter_subset_left)
  have sep x y (eq : ∀ i, L i x = L i y) : x = y := by
    refine sub_eq_zero.mp (norm_le_zero_iff.mp (norm _ _ le_rfl fun i => ?_))
    rw [map_sub, eq i, sub_self, norm_zero]
  refine weak (op.mem_nhds hz) ?_ L sep hd
  intro u hu
  obtain ⟨r, hr, ht'⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hu)
  apply ContinuousAt.continuousWithinAt
  have h0 := (tendsto_iff_dist_tendsto_zero.mp
    (show Tendsto (fun w => w) (𝓝 u) (𝓝 u) from tendsto_id)).const_mul (2 * M / r)
  rw [mul_zero] at h0
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0)
  filter_upwards [ball_mem_nhds u hr] with w hw
  rw [dist_eq_norm]
  apply norm _ _ (by positivity)
  intro i
  rw [map_sub, ← dist_eq_norm]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hd i).mono ht')
    (mapsTo fun v hv => (le i _).trans (ht (ht' hv)).2) hw

end weak

section
variable [CompleteSpace F]

-- The separately holomorphic bidisk. Schwarz's lemma gives uniform convergence
-- of slopes; hence the partial derivative is holomorphic in the other variable,
-- and we can also differentiate along the diagonal.
lemma bidisk' (f : ℂ → ℂ → F) (hr : 0 < r)
    (hb : ∀ z ∈ ball 0 r, ∀ w ∈ ball 0 r, ‖f z w‖ ≤ M)
    (h₁ : ∀ w ∈ ball 0 r, DifferentiableOn ℂ (fun z => f z w) (ball 0 r))
    (h₂ : ∀ z ∈ ball 0 r, DifferentiableOn ℂ (f z) (ball 0 r)) :
    DifferentiableAt ℂ (fun z => deriv (f z) 0) 0 ∧
    HasDerivAt (fun z => f z z) (deriv (fun z => f z 0) 0 + deriv (f 0) 0) 0 := by
  have hr₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hs := isOpen_ball.mem_nhds hr₀
  have hu : TendstoUniformlyOn (fun w z => slope (f z) 0 w)
      (fun z => deriv (f z) 0) (𝓝[≠] 0) (ball 0 r) := by
    let C := 2 * (2 * M / r) / r
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have sm : ∀ᶠ w : ℂ in 𝓝[≠] 0, C * dist w 0 < ε := by
      have c := (tendsto_iff_dist_tendsto_zero.mp
        (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from
          tendsto_id'.mpr nhdsWithin_le_nhds)).const_mul C
      rw [mul_zero] at c
      exact c.eventually (gt_mem_nhds hε)
    filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin, sm] with w hw hw' hε'
    intro z hz
    rw [← dslope_of_ne _ (show w ≠ 0 from hw'), ← dslope_same, dist_comm]
    have hz' := h₂ z hz
    exact lt_of_le_of_lt (Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((Complex.differentiableOn_dslope hs).mpr hz')
      (mapsTo fun v => Complex.norm_dslope_le_div_of_mapsTo_ball hz' (mapsTo (hb z hz))) hw) hε'
  have hd : DifferentiableAt ℂ (fun z => deriv (f z) 0) 0 := by
    refine (hu.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball).differentiableAt hs
    filter_upwards [nhdsWithin_le_nhds hs] with w hw
    simp only [slope_def_module]
    exact ((h₁ w hw).sub (h₁ 0 hr₀)).const_smul _
  refine ⟨hd, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝[ball 0 r] 0) := by
    rw [isOpen_ball.nhdsWithin_eq hr₀]
    exact tendsto_id'.mpr nhdsWithin_le_nhds
  have hl := hasDerivAt_iff_tendsto_slope.mp ((h₁ 0 hr₀).differentiableAt hs).hasDerivAt
  refine (hl.add (hu.tendsto_comp hd.continuousAt.continuousWithinAt hz)).congr fun z => ?_
  rw [slope_def_module, slope_def_module, slope_def_module, ← smul_add,
      add_comm (_ - _), sub_add_sub_cancel]

lemma bidisk (f : ℂ → ℂ → F) {s : Set (ℂ × ℂ)} (hs : s ∈ 𝓝 (0, 0))
    (hb : ∃ M, ∀ᶠ p in 𝓝 ((0, 0) : ℂ × ℂ), ‖f p.1 p.2‖ ≤ M)
    (h₁ : ∀ z w, (z, w) ∈ s → DifferentiableAt ℂ (fun z => f z w) z)
    (h₂ : ∀ z w, (z, w) ∈ s → DifferentiableAt ℂ (f z) w) :
    DifferentiableAt ℂ (fun z => deriv (f z) 0) 0 ∧
    HasDerivAt (fun z => f z z) (deriv (fun z => f z 0) 0 + deriv (f 0) 0) 0 := by
  obtain ⟨M, hb⟩ := hb
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hb)
  rw [← ball_prod_same] at hr'
  exact bidisk' f hr
    (fun z hz w hw => (hr' (mk_mem_prod hz hw)).2)
    (fun w hw z hz => (h₁ z w (hr' (mk_mem_prod hz hw)).1).differentiableWithinAt)
    (fun z hz w hw => (h₂ z w (hr' (mk_mem_prod hz hw)).1).differentiableWithinAt)
end

variable {s : Set E} {f : E → F} {x u : E} {z : ℂ}

lemma affine (x u : E) : Differentiable ℂ (fun z : ℂ => x + z • u) :=
  (differentiable_id.smul_const _).const_add _

lemma tendsto_affine (x u : E) : Tendsto (fun z : ℂ => x + z • u) (𝓝 0) (𝓝 x) := by
  simpa only [zero_smul, add_zero] using ((affine x u 0).continuousAt.tendsto)

def Lines (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ u : E, DifferentiableAt ℂ (fun z : ℂ => f (x + z • u)) 0

lemma Lines.hasDerivAt (h : Lines f s) (hz : x + z • u ∈ s) :
    HasDerivAt (fun w : ℂ => f (x + w • u)) (lineDeriv ℂ f (x + z • u) u) z := by
  have hd := (h _ hz u).hasDerivAt.scomp_of_eq z
    ((hasDerivAt_id' z).sub_const z) (sub_self _).symm
  rw [one_smul, Function.comp_def] at hd
  simpa only [lineDeriv, sub_smul, add_assoc, add_sub_cancel] using hd

lemma Lines.at' (h : Lines f s) (hz : x + z • u ∈ s) :
    DifferentiableAt ℂ (fun w : ℂ => f (x + w • u)) z :=
  (h.hasDerivAt hz).differentiableAt

lemma lines_of_diff (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) : Lines f s :=
  fun x hx u => (hd.differentiableAt (hs.mem_nhds (by rwa [zero_smul, add_zero]))).comp 0
    (affine x u 0)

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
def BoundedAt (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ M, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
lemma bounded_of_cont (hs : IsOpen s) (hc : ContinuousOn f s) : BoundedAt f s :=
  fun _ hx => ⟨_, (hc.continuousAt (hs.mem_nhds hx)).norm.eventually
    (ge_mem_nhds (lt_add_one _))⟩

structure Hol (f : E → F) (s : Set E) : Prop where
  op : IsOpen s
  bound : BoundedAt f s
  line : Lines f s

lemma hol_of_norming [CompleteSpace F] [CompleteSpace G] {ι : Type*}
    (hs : IsOpen s) (hb : BoundedAt f s)
    (L : ι → F →L[ℂ] G) (le : ∀ i y, ‖L i y‖ ≤ ‖y‖)
    (norm : ∀ y M, 0 ≤ M → (∀ i, ‖L i y‖ ≤ M) → ‖y‖ ≤ M)
    (h : ∀ i, Lines (fun x => L i (f x)) s) : Hol f s := by
  refine ⟨hs, hb, fun x hx u => ?_⟩
  obtain ⟨M, hM⟩ := hb x hx
  have t := tendsto_affine x u
  refine norming (t (hs.mem_nhds hx)) ⟨M, t.eventually hM⟩ L le norm ?_
  exact fun i _ hz => ((h i).at' hz).differentiableWithinAt

namespace Hol

lemma pair [CompleteSpace F] (h : Hol f s) (hx : x ∈ s) (u v : E) :
    DifferentiableAt ℂ (fun z : ℂ => lineDeriv ℂ f (x + z • u) v) 0 ∧
    lineDeriv ℂ f x (u + v) = lineDeriv ℂ f x u + lineDeriv ℂ f x v := by
  obtain ⟨M, hM⟩ := h.bound x hx
  let l := fun z w : ℂ => f (x + z • u + w • v)
  have t : Tendsto (fun p : ℂ × ℂ => x + p.1 • u + p.2 • v) (𝓝 (0, 0)) (𝓝 x) := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      ((tendsto_affine x u).comp (continuous_fst.tendsto ((0, 0) : ℂ × ℂ))).add
        (continuous_snd.continuousAt.tendsto.smul_const v)
  have hd₁ z w (hz : x + z • u + w • v ∈ s) :
      DifferentiableAt ℂ (fun z => l z w) z := by
    rw [add_right_comm] at hz
    simp only [l, add_right_comm _ _ (w • v)]
    exact h.line.at' hz
  obtain ⟨a, b⟩ := bidisk l (t (h.op.mem_nhds hx)) ⟨M, t.eventually hM⟩
    hd₁ (fun z w hz => h.line.at' hz)
  refine ⟨a, ?_⟩
  simpa only [lineDeriv, l, smul_add, add_assoc, zero_smul, add_zero, zero_add] using b.deriv

def Tube (f : E → F) (s : Set E) (x : E) (r M : ℝ) : Prop :=
  ∀ y ∈ ball x r, y ∈ s ∧ ‖f y‖ ≤ M

lemma tube (h : Hol f s) (hx : x ∈ s) : ∃ r M : ℝ, 0 < r ∧ Tube f s x r M := by
  obtain ⟨M, hM⟩ := h.bound x hx
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (h.op.mem_nhds hx) hM)
  exact ⟨r, M, hr, fun _ => @hs _⟩

lemma line_bound (h : Hol f s) (hr : 0 < r) (hb : Tube f s x r M) (u : E) :
    ‖lineDeriv ℂ f x u‖ ≤ 2 * M / r * ‖u‖ := by
  by_cases hu : u = 0
  · rw [hu, lineDeriv_zero, norm_zero, norm_zero, mul_zero]
  have hu := norm_pos_iff.mpr hu
  have hz (z : ℂ) (hz : z ∈ ball 0 (r / ‖u‖)) : x + z • u ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (lt_div_iff₀ hu).mp (mem_ball_zero_iff.mp hz)
  have hd : DifferentiableOn ℂ (fun z : ℂ => f (x + z • u)) (ball 0 (r / ‖u‖)) :=
    fun z h' => (h.line.at' (hb _ (hz z h')).1).differentiableWithinAt
  have d := Complex.norm_deriv_le_div_of_mapsTo_ball hd
    (mapsTo fun z h' => (hb _ (hz z h')).2) (div_pos hr hu)
  rwa [div_div_eq_mul_div, mul_div_right_comm] at d

variable [CompleteSpace F]

lemma exists_derivative (h : Hol f s) (hx : x ∈ s) :
    ∃ L : E →L[ℂ] F, ∀ u, L u = lineDeriv ℂ f x u := by
  obtain ⟨r, M, hr, hb⟩ := h.tube hx
  let L : E →ₗ[ℂ] F := {
    toFun := lineDeriv ℂ f x
    map_add' := fun u v => (h.pair hx u v).2
    map_smul' := fun _ _ => lineDeriv_smul }
  exact ⟨L.mkContinuous _ (h.line_bound hr hb), fun _ => rfl⟩

lemma differentiate (h : Hol f s) :
    ∃ D : E → E →L[ℂ] F, Hol D s ∧
      (∀ x ∈ s, ∀ u, D x u = lineDeriv ℂ f x u) ∧
      ∀ x r M, 0 < r → Tube f s x r M → ‖D x‖ ≤ 2 * M / r := by
  choose! D hD using fun x hx => h.exists_derivative (x := x) hx
  have le x r M (hr : 0 < r) (hb : Tube f s x r M) : ‖D x‖ ≤ 2 * M / r := by
    have ⟨hx, hx'⟩ := hb x (mem_ball_self hr)
    have hM := (norm_nonneg _).trans hx'
    refine (D x).opNorm_le_bound (by positivity) fun u => ?_
    rw [hD x hx]
    exact h.line_bound hr hb _
  refine ⟨D, ?_, hD, le⟩
  refine hol_of_norming h.op ?_
    (fun v : {v : E // ‖v‖ = 1} => ContinuousLinearMap.apply ℂ F v.val) ?_ ?_ ?_
  · intro x hx
    obtain ⟨r, M, hr, hb⟩ := h.tube hx
    refine ⟨2 * M / (r / 2), ?_⟩
    filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
    refine le _ _ _ (half_pos hr) (fun z hz => hb z ?_)
    exact ball_half_subset y hy hz
  · intro v L
    exact (L.le_opNorm v.val).trans_eq (by rw [v.prop, mul_one])
  · exact fun L M hM hv => ContinuousLinearMap.opNorm_le_of_unit_norm hM
      fun v h => hv ⟨v, h⟩
  · intro v x hx u
    refine (h.pair hx u v.val).1.congr_of_eventuallyEq ?_
    filter_upwards [tendsto_affine x u (h.op.mem_nhds hx)] with z hz
    exact hD _ hz _

end Hol

lemma Hol.isometry (h : Hol f s) (L : F ≃ₗᵢ[ℂ] G) : Hol (fun x => L (f x)) s := by
  refine ⟨h.op, ?_, fun x hx u => L.differentiableAt.comp 0 (h.line x hx u)⟩
  intro x hx
  obtain ⟨M, hb⟩ := h.bound x hx
  exact ⟨M, hb.mono fun y hy => (L.norm_map _).le.trans hy⟩

namespace Hol

variable [CompleteSpace F]

-- The derivative is again Hol; iterate, charging a cost 2/r for losing r
-- of domain radius. We also track the diagonal evaluations on lines.
lemma iterate (h : Hol f s) (n : ℕ) :
    ∃ g : E → (E [×n]→L[ℂ] F), Hol g s ∧
      (∀ (x u : E) (z : ℂ), x + z • u ∈ s →
        iteratedDeriv n (fun z : ℂ => f (x + z • u)) z = g (x + z • u) (fun _ => u)) ∧
      ∀ x r M, 0 < r → Tube f s x ((n + 1 : ℝ) * r) M → ‖g x‖ ≤ (2 / r) ^ n * M := by
  induction n with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℂ E F).symm
    refine ⟨fun x => L (f x), h.isometry L, ?_, ?_⟩
    · intro x u z _
      rw [iteratedDeriv_zero]
      rfl
    · intro x r M hr hb
      rw [L.norm_map, pow_zero, one_mul]
      exact (hb x (mem_ball_self (by positivity))).2
  | succ n ih =>
    obtain ⟨g, hg, eg, bg⟩ := ih
    obtain ⟨D, hD, eD, bD⟩ := hg.differentiate
    let L := (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (n + 1) => E) F).symm
    refine ⟨fun x => L (D x), hD.isometry L, ?_, ?_⟩
    · intro x u z hz
      let ev := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => u)
      rw [iteratedDeriv_succ]
      change _ = ev (D _ u)
      rw [eD _ hz]
      have hd := ev.hasFDerivAt.comp_hasDerivAt z (hg.line.hasDerivAt hz)
      refine (hd.congr_of_eventuallyEq ?_).deriv
      filter_upwards [(affine x u z).continuousAt (h.op.mem_nhds hz)] with w hw
      exact eg _ _ _ hw
    · intro x r M hr hb
      rw [L.norm_map, pow_succ', mul_assoc, div_mul_eq_mul_div]
      refine bD _ _ _ hr fun y hy => ?_
      have hy' : Tube f s y ((n + 1 : ℝ) * r) M := by
        refine fun z hz => hb z (ball_subset_ball' ?_ hz)
        rw [Nat.cast_succ, add_one_mul (_ + 1)]
        exact add_le_add_right (mem_ball.mp hy).le _
      exact ⟨(hy' y (mem_ball_self (by positivity))).1, bg _ _ _ hr hy'⟩

lemma coeff_bound (n : ℕ) (hr : 0 < r) (hM : 0 ≤ M) {a : ℝ}
    (ha : a ≤ (2 / (r / (n + 1 : ℝ))) ^ n * M) :
    (n.factorial : ℝ)⁻¹ * a * (r / 2 / Real.exp 1) ^ n ≤ Real.exp 1 * M := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)).trans ?_
  rw [mul_assoc, mul_right_comm _ M, ← mul_pow]
  have eq : 2 / (r / (n + 1 : ℝ)) * (r / 2) = (n + 1 : ℝ) := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_right_comm,
      div_mul_div_cancel₀ hr.ne', div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  rw [← mul_div_assoc, eq, ← mul_assoc, inv_mul_eq_div]
  refine mul_le_mul_of_nonneg_right ?_ hM
  rw [div_pow, div_right_comm, div_le_iff₀ (by positivity), mul_comm, ← Real.exp_nat_mul,
    mul_one, ← Real.exp_add]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

lemma analytic (h : Hol f s) : AnalyticOnNhd ℂ f s := by
  intro x hx
  obtain ⟨r, M, hr, hb⟩ := h.tube hx
  have hM := (norm_nonneg _).trans (hb _ (mem_ball_self hr)).2
  choose g hg eg bg using h.iterate
  let p : FormalMultilinearSeries ℂ E F := fun n => (n.factorial : ℂ)⁻¹ • g n x
  have hr' : 0 < r / 2 / Real.exp 1 := by positivity
  let r' : NNReal := ⟨_, hr'.le⟩
  refine ⟨p, r', p.le_radius_of_bound (Real.exp 1 * M) ?_, ENNReal.coe_pos.mpr hr', ?_⟩
  · intro n
    dsimp only [p]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine coeff_bound n hr hM (bg n _ _ _ (by positivity) ?_)
    rwa [mul_div_cancel₀ _ (by positivity : (n + 1 : ℝ) ≠ 0)]
  · intro u hu
    rw [eball_coe, mem_ball_zero_iff] at hu
    have hu : ‖u‖ < r / 2 := hu.trans_le
      (div_le_self (half_pos hr).le (Real.one_le_exp (by norm_num)))
    have hd : DifferentiableOn ℂ (fun z : ℂ => f (x + z • u)) (ball 0 2) := by
      intro z hz
      refine (h.line.at' (hb _ ?_).1).differentiableWithinAt
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)) ?_
      rwa [mul_comm, ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have t := Complex.hasSum_taylorSeries_on_ball hd (z := 1)
      (by rw [mem_ball_zero_iff, norm_one]; exact one_lt_two)
    simp only [one_smul, sub_zero, one_pow] at t
    refine t.congr_fun fun n => ?_
    rw [eg _ _ _ _ (by rwa [zero_smul, add_zero]), zero_smul, add_zero]
    rfl

end Hol

end Gateaux

public section

open OAI.MathematicalPhysics.NewtonianGravity.Gateaux

section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {s : Set E} {f : E → F}

/-- Locally bounded, complex linewise differentiable functions are analytic. -/
theorem AnalyticOnNhd.of_line (hs : IsOpen s)
    (hb : ∀ x ∈ s, ∃ M, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M)
    (hd : ∀ x ∈ s, ∀ u : E, DifferentiableAt ℂ (fun z : ℂ => f (x + z • u)) 0) :
    AnalyticOnNhd ℂ f s :=
  Hol.analytic ⟨hs, hb, hd⟩

theorem AnalyticOnNhd.of_line_of_continuousOn (hs : IsOpen s)
    (hc : ContinuousOn f s)
    (hd : ∀ x ∈ s, ∀ u : E, DifferentiableAt ℂ (fun z : ℂ => f (x + z • u)) 0) :
    AnalyticOnNhd ℂ f s :=
  AnalyticOnNhd.of_line hs (bounded_of_cont hs hc) hd

/-- Complex Fréchet differentiable implies analytic (arbitrary input dimension). -/
theorem DifferentiableOn.analyticOnNhd_banach (hd : DifferentiableOn ℂ f s) (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s :=
  AnalyticOnNhd.of_line_of_continuousOn hs hd.continuousOn (lines_of_diff hs hd)

theorem DifferentiableOn.analyticAt_banach {x : E} (hd : DifferentiableOn ℂ f s)
    (hs : s ∈ 𝓝 x) : AnalyticAt ℂ f x :=
  DifferentiableOn.analyticOnNhd_banach (hd.mono interior_subset) isOpen_interior x
    (mem_interior_iff_mem_nhds.mpr hs)

theorem AnalyticAt.of_eventually_differentiableAt {x : E}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : AnalyticAt ℂ f x :=
  DifferentiableOn.analyticAt_banach
    (fun _ hy => DifferentiableAt.differentiableWithinAt hy) hd

/-- Weak criterion: continuous and holomorphic after post-composing with a
separating family of continuous linear maps. -/
theorem AnalyticOnNhd.of_postcomp [CompleteSpace G] {ι : Type*}
    (hs : IsOpen s) (hc : ContinuousOn f s)
    (L : ι → F →L[ℂ] G) (sep : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (h : ∀ i, DifferentiableOn ℂ (fun x => L i (f x)) s) : AnalyticOnNhd ℂ f s := by
  refine AnalyticOnNhd.of_line_of_continuousOn hs hc fun x hx u => ?_
  refine weak (tendsto_affine x u (hs.mem_nhds hx))
    (hc.comp (affine x u).continuous.continuousOn (mapsTo_preimage ..)) L sep ?_
  exact fun i => (h i).comp (affine x u).differentiableOn (mapsTo_preimage ..)

/-- Weak criterion with a norming family of continuous linear maps:
local boundedness suffices in place of continuity. -/
theorem AnalyticOnNhd.of_norming [CompleteSpace G] {ι : Type*}
    (hs : IsOpen s) (hb : ∀ x ∈ s, ∃ M, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M)
    (L : ι → F →L[ℂ] G) (le : ∀ i y, ‖L i y‖ ≤ ‖y‖)
    (norm : ∀ y M, 0 ≤ M → (∀ i, ‖L i y‖ ≤ M) → ‖y‖ ≤ M)
    (h : ∀ i, DifferentiableOn ℂ (fun x => L i (f x)) s) : AnalyticOnNhd ℂ f s :=
  (hol_of_norming hs hb L le norm fun i => lines_of_diff hs (h i)).analytic

theorem TendstoLocallyUniformlyOn.analyticOnNhd {ι : Type*} {p : Filter ι} [p.NeBot]
    {g : ι → E → F} (ht : TendstoLocallyUniformlyOn g f p s)
    (hd : ∀ᶠ i in p, DifferentiableOn ℂ (g i) s) (hs : IsOpen s) : AnalyticOnNhd ℂ f s := by
  refine AnalyticOnNhd.of_line_of_continuousOn hs
    (ht.continuousOn (hd.mono fun i h => h.continuousOn).frequently) fun x hx u => ?_
  have c := (affine x u).continuous
  have hu := ht.comp _ (mapsTo_preimage ..) c.continuousOn
  refine (hu.differentiableOn ?_ (hs.preimage c)).differentiableAt
    (tendsto_affine x u (hs.mem_nhds hx))
  exact hd.mono fun i h => h.comp (affine x u).differentiableOn (mapsTo_preimage ..)

/-- Separate holomorphicity plus local boundedness implies joint analyticity. -/
theorem AnalyticOnNhd.of_separate {s : Set (E × G)} {f : E × G → F}
    (hs : IsOpen s) (hb : ∀ p ∈ s, ∃ M, ∀ᶠ q in 𝓝 p, ‖f q‖ ≤ M)
    (h₁ : ∀ p ∈ s, DifferentiableAt ℂ (fun x => f (x, p.2)) p.1)
    (h₂ : ∀ p ∈ s, DifferentiableAt ℂ (fun y => f (p.1, y)) p.2) :
    AnalyticOnNhd ℂ f s := by
  refine AnalyticOnNhd.of_line hs hb ?_
  rintro ⟨x, y⟩ hp ⟨u, v⟩
  obtain ⟨M, hM⟩ := hb _ hp
  have t : Tendsto (fun q : ℂ × ℂ => (x + q.1 • u, y + q.2 • v))
      (𝓝 (0, 0)) (𝓝 (x, y)) := by
    have := (tendsto_affine x u).prodMap_nhds (tendsto_affine y v)
    exact this
  refine (bidisk (fun z w => f (x + z • u, y + w • v)) (t (hs.mem_nhds hp))
    ⟨M, t.eventually hM⟩ ?_ ?_).2.differentiableAt
  · intro z w h
    have := (h₁ _ h).comp z (affine x u z)
    exact this
  · intro z w h
    have := (h₂ _ h).comp w (affine y v w)
    exact this

theorem AnalyticOnNhd.of_separate_of_continuousOn {s : Set (E × G)} {f : E × G → F}
    (hs : IsOpen s) (hc : ContinuousOn f s)
    (h₁ : ∀ p ∈ s, DifferentiableAt ℂ (fun x => f (x, p.2)) p.1)
    (h₂ : ∀ p ∈ s, DifferentiableAt ℂ (fun y => f (p.1, y)) p.2) :
    AnalyticOnNhd ℂ f s :=
  AnalyticOnNhd.of_separate hs (bounded_of_cont hs hc) h₁ h₂

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem AnalyticOnNhd.of_eval {f : E → C(X, F)}
    (hs : IsOpen s) (hb : ∀ x ∈ s, ∃ M, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M)
    (hd : ∀ t : X, DifferentiableOn ℂ (fun x => f x t) s) : AnalyticOnNhd ℂ f s :=
  AnalyticOnNhd.of_norming hs hb (ContinuousMap.evalCLM ℂ)
    (fun t g => g.norm_coe_le_norm t) (fun g _ h => (g.norm_le h).mpr) hd

theorem AnalyticOnNhd.of_eval_of_continuousOn {f : E → C(X, F)}
    (hs : IsOpen s) (hc : ContinuousOn f s)
    (hd : ∀ t : X, DifferentiableOn ℂ (fun x => f x t) s) : AnalyticOnNhd ℂ f s :=
  AnalyticOnNhd.of_eval hs (bounded_of_cont hs hc) hd

theorem AnalyticOnNhd.exists_curry {f : E → X → F} (hs : IsOpen s)
    (hc : ContinuousOn (Function.uncurry f) (s ×ˢ univ))
    (hd : ∀ t : X, DifferentiableOn ℂ (fun x => f x t) s) :
    ∃ g : E → C(X, F), AnalyticOnNhd ℂ g s ∧ ∀ x ∈ s, ∀ t, g x t = f x t := by
  let g (x : E) := ContinuousMap.mkD (f x) 0
  have eq x (hx : x ∈ s) t : g x t = f x t :=
    ContinuousMap.mkD_apply_of_continuous <|
      hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hx, trivial⟩
  refine ⟨g, AnalyticOnNhd.of_eval_of_continuousOn hs ?_ ?_, eq⟩
  · apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    exact hc.congr fun p hp => eq _ hp.1 _
  · exact fun t => (hd t).congr fun x hx => eq _ hx _

end

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The continuous linear map integrating over a fixed interval. -/
lemma Gateaux.exists_intervalIntegral (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    (a b : ℝ) :
    ∃ L : C(uIcc a b, F) →L[𝕜] F, ∀ (g : C(uIcc a b, F)) (f : ℝ → F),
      (∀ t : uIcc a b, g t = f (t : ℝ)) →
      L g = ∫ t in a..b, f t := by
  have : CompactSpace (uIcc a b) := by unfold uIcc; infer_instance
  let p : ℝ → uIcc a b := projIcc _ _ inf_le_sup
  have hint (g : C(uIcc a b, F)) := (g.continuous.comp
    (show Continuous p from continuous_projIcc)).intervalIntegrable
      (μ := MeasureTheory.volume) a b
  let L : C(uIcc a b, F) →ₗ[𝕜] F := {
    toFun := fun g => ∫ t in a..b, g (p t)
    map_add' := fun g h => intervalIntegral.integral_add (hint g) (hint h)
    map_smul' := fun c g => intervalIntegral.integral_smul c (g ∘ p) }
  refine ⟨L.mkContinuous |b - a| (fun g => ?_), ?_⟩
  · rw [mul_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => g.norm_coe_le_norm _)
  · intro g f eq
    refine intervalIntegral.integral_congr (f := g ∘ p) fun t ht => ?_
    change g (p t) = f t
    rw [show p t = ⟨t, ht⟩ from projIcc_of_mem _ ht, eq]

variable [NormedSpace ℂ F] [CompleteSpace F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Integrate a jointly continuous family of holomorphic functions. -/
theorem AnalyticOnNhd.intervalIntegral {a b : ℝ} {s : Set E} {f : E → ℝ → F}
    (hs : IsOpen s) (hc : ContinuousOn (Function.uncurry f) (s ×ˢ uIcc a b))
    (hd : ∀ t ∈ uIcc a b, DifferentiableOn ℂ (fun x => f x t) s) :
    AnalyticOnNhd ℂ (fun x => ∫ t in a..b, f x t) s := by
  have : CompactSpace (uIcc a b) := by unfold uIcc; infer_instance
  have c : ContinuousOn (fun p : E × uIcc a b => f p.1 p.2) (s ×ˢ univ) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, p.2.prop⟩
  obtain ⟨g, hg, eq⟩ := AnalyticOnNhd.exists_curry (f := fun x (t : uIcc a b) => f x t)
    hs c (fun t => hd _ t.prop)
  obtain ⟨L, hL⟩ := exists_intervalIntegral (F := F) ℂ a b
  exact AnalyticOnNhd.congr hs (f := L ∘ g)
    (fun x hx => (L.analyticAt _).comp (hg x hx))
    (fun x hx => hL _ _ (eq x hx))

end

end OAI.MathematicalPhysics.NewtonianGravity
