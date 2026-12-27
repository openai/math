module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Axis

/-!
# Busemann functions in W spaces

They satisfy a submean inequality for W centers. Thus parallel sets are
W-stable; split coordinates are harmonic, and split shifts are W morphisms.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open Ad _root_.Filter Filter Topology
open scoped Real

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

section Average

open Real

private structure Mean (f : ℂ → ℝ) (r : ℝ) : Prop where
  cont : ContinuousOn f W.edge
  eq : circleAverage f 0 1 = r

variable {f g : ℂ → ℝ} {r s : ℝ}

private theorem Mean.of_continuous (h : ContinuousOn f W.edge) :
    Mean f (circleAverage f 0 1) := ⟨h,rfl⟩

private theorem Mean.const (r : ℝ) : Mean (fun _ => r) r :=
  ⟨continuousOn_const,circleAverage_const ..⟩

private theorem Mean.ci (h : Mean f r) : CircleIntegrable f 0 1 :=
  h.cont.circleIntegrable zero_le_one

private theorem Mean.add (h : Mean f r) (k : Mean g s) :
    Mean (fun z => f z + g z) (r + s) :=
  ⟨h.cont.add k.cont, by rw [circleAverage_fun_add h.ci k.ci, h.eq, k.eq]⟩

private theorem Mean.mul (h : Mean f r) (a : ℝ) :
    Mean (fun z => a * f z) (a * r) :=
  ⟨continuousOn_const.mul h.cont, by rw [← h.eq]; exact circleAverage_fun_smul (f := f) (a := a)⟩

private theorem Mean.le (h : Mean f r) (k : Mean g s)
    (hle : ∀ z ∈ W.edge, f z ≤ g z) : r ≤ s := by
  rw [← h.eq, ← k.eq]
  exact circleAverage_mono h.ci k.ci (by simpa using hle)

private theorem Mean.nonpos (h : Mean f r) (hle : ∀ z ∈ W.edge, f z ≤ 0) : r ≤ 0 :=
  h.le (.const _) hle

private theorem Mean.eq_zero (h : Mean f r) (he : ∀ z ∈ W.edge, f z = 0) : r = 0 :=
  le_antisymm (h.nonpos fun z hz => (he z hz).le)
    ((Mean.const 0).le h fun z hz => (he z hz).ge)

private theorem Mean.congr (h : Mean f r) (he : ∀ z ∈ W.edge, g z = f z) :
    Mean g r := by
  refine ⟨h.cont.congr (fun _ hz => he _ hz), ?_⟩
  rw [← h.eq]
  exact circleAverage_congr_sphere (by simpa [Set.EqOn] using he)

private theorem Mean.unique (h : Mean f r) (k : Mean f s) : r = s :=
  h.eq.symm.trans k.eq

end Average

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.center_dist_sq {a b : ℂ → X}
    (ha : ContinuousOn a W.edge) (hb : ContinuousOn b W.edge) :
    dist (W.center a) (W.center b) ^ 2 ≤
      Real.circleAverage (fun z => dist (a z) (b z) ^ 2) 0 1 := by
  let d := dist (W.center a) (W.center b)
  have hc : ContinuousOn (fun z => dist (a z) (b z)) W.edge :=
    continuous_dist.comp_continuousOn (ha.prodMk hb)
  have h := ((Mean.of_continuous hc).mul (2 * d)).le
    ((Mean.of_continuous (hc.fun_pow 2)).add (.const (d^2)))
    (fun z _ => by linarith only [sq_nonneg (d - dist (a z) (b z))])
  exact (show d^2 ≤ _ by
    linarith only [h, mul_le_mul_of_nonneg_left (W.center_dist ha hb)
      (show 0 ≤ d from dist_nonneg)])

section Direction

variable (D : Direction X) {b : ℂ → X}

omit [CompleteSpace X] [WSpace X] in
private theorem mean_bus (o : X) (hb : ContinuousOn b W.edge) :
    Mean (fun z => D.bus o (b z)) (Real.circleAverage (fun z => D.bus o (b z)) 0 1) := by
  have : Nonempty X := ⟨o⟩
  exact .of_continuous ((show Continuous (D.bus o) by fun_prop).comp_continuousOn hb)

/-- Submean inequality at the W center. -/
theorem Direction.bus_center_le (o : X) (hb : ContinuousOn b W.edge) :
    D.bus o (W.center b) ≤ Real.circleAverage (fun z => D.bus o (b z)) 0 1 := by
  have md (p : X) : Mean (fun z => dist (b z) p ^ 2)
      (Real.circleAverage (fun z => dist (b z) p ^ 2) 0 1) :=
    .of_continuous ((show Continuous (fun x => dist x p ^ 2) by fun_prop).comp_continuousOn hb)
  let c := Real.circleAverage (fun z => dist (b z) o ^ 2) 0 1
  have h : Tendsto (fun t : ℝ => c / (2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  rw [← add_zero (Real.circleAverage _ 0 1)]
  apply le_of_tendsto_of_tendsto (D.q_lim ..) (h.const_add _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hcenter := W.center_dist_sq hb (continuousOn_const (c := D.flow o t))
  rw [W.center_const] at hcenter
  have hsq := hcenter.trans ((md (D.flow o t)).le
    (((md o).add ((mean_bus D o hb).mul (2*t))).add (.const (t^2 * D.speed^2)))
    (fun _ _ => D.prox _ _ ht.le))
  rw [Direction.q]
  dsimp [c]
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [hsq]

/-- The parallel set is stable under W interpolation. -/
theorem Axis.par_stable (A : Axis X) : W.Stable A.par := by
  refine ⟨inferInstance, inferInstance, fun {b} hb h => A.par_of_nonpos ?_⟩
  apply (add_le_add (A.pos.bus_center_le _ hb) (A.neg.bus_center_le _ hb)).trans
  exact ((mean_bus _ _ hb).add (mean_bus _ _ hb)).nonpos
    (fun z hz => (show A.cost (b z) = 0 from h hz).le)

end Direction

namespace Splitter

variable (S : Splitter X) {b : ℂ → X}

private theorem mean_coord (o : X) (hb : ContinuousOn b W.edge) :
    Mean (fun z => S.coord o (b z)) (S.coord o (W.center b)) := by
  have e (x : X) : S.coord o x = S.rev.dir.bus o x := by
    rw [← neg_neg (S.coord ..), ← S.rev_coord, coord, neg_neg]
  simp only [e]
  have p := mean_bus S.dir o hb
  have n := mean_bus S.rev.dir o hb
  have z := (p.add n).eq_zero (fun z _ => by rw [← e, coord, add_neg_cancel])
  refine ⟨n.cont, ?_⟩
  have hp := S.dir.bus_center_le o hb
  have hn := S.rev.dir.bus_center_le o hb
  have he := e (W.center b)
  rw [coord] at he
  linarith only [hp,hn,z,he]

/-- Exact mean for split coordinates. -/
theorem coord_center (o : X) (hb : ContinuousOn b W.edge) :
    S.coord o (W.center b) = Real.circleAverage (fun z => S.coord o (b z)) 0 1 :=
  (mean_coord S o hb).eq.symm

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
private theorem continuous_shift_pair : Continuous (fun p : ℝ × X => S.shift p.1 p.2) := by
  fun_prop

private theorem center_shift_pos {r : ℂ → ℝ} {t : ℝ}
    (hb : ContinuousOn b W.edge) (m : Mean r t) (h : ∀ z ∈ W.edge, 0 ≤ r z) :
    W.center (fun z => S.shift (r z) (b z)) = S.shift t (W.center b) := by
  let c z := S.shift (r z) (b z)
  have hc : ContinuousOn c W.edge :=
    (continuous_shift_pair S).comp_continuousOn (m.cont.prodMk hb)
  have d : dist (W.center b) (W.center c) ≤ S.speed * t := by
    refine (W.center_dist hb hc).trans (Eq.le ?_)
    exact ((m.mul S.speed).congr (g := fun z => dist (b z) (c z)) (fun z hz => by
      dsimp only [c]; rw [S.dist_shift, abs_of_nonneg (h z hz), mul_comm])).eq
  have q : S.coord (W.center b) (W.center c) = S.speed^2 * t := by
    have a := mean_coord S (W.center b) hb
    rw [coord_self] at a
    refine (mean_coord S (W.center b) hc).unique ?_
    rw [← zero_add (S.speed^2 * t)]
    exact (a.add (m.mul _)).congr (fun z _ => by dsimp only [c]; rw [coord_shift]; ring)
  change W.center c = _
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_shift_sq, S.coord_swap, q, dist_comm]
  linarith only [pow_le_pow_left₀ dist_nonneg d 2]

/-- A variable split shift on boundary data becomes its mean shift on the
center. For nonnegative shifts: the distance between the two centers is
bounded above by the average displacement by disk comparison; the
mean-coordinate identity forces equality. -/
theorem center_shift {r : ℂ → ℝ} (hr : ContinuousOn r W.edge)
    (hb : ContinuousOn b W.edge) :
    W.center (fun z => S.shift (r z) (b z)) = S.shift (Real.circleAverage r 0 1) (W.center b) := by
  obtain ⟨u,hu⟩ := (isCompact_sphere (0:ℂ) 1).bddBelow_image hr
  let a := |u|
  have h (z) (hz : z ∈ W.edge) : 0 ≤ a + r z :=
    neg_le_iff_add_nonneg'.mp ((neg_abs_le u).trans (hu ⟨z,hz,rfl⟩))
  have hc : ContinuousOn (fun z => S.shift (r z) (b z)) W.edge :=
    (continuous_shift_pair S).comp_continuousOn (hr.prodMk hb)
  apply dist_eq_zero.mp
  rw [← S.dist_shift_shift _ _ a,
    ← center_shift_pos S hc (Mean.const a) (fun _ _ => abs_nonneg _)]
  simp only [← S.shift_add, center_shift_pos S hb ((Mean.const a).add (.of_continuous hr)) h,
    dist_self]

theorem shift_preserves (t : ℝ) : W.Preserves (S.shift t) :=
  .of_center (by fun_prop) (fun b hb => by
    simpa only [Real.circleAverage_const, Function.comp_def] using
      (S.center_shift (r := fun _ => t) continuousOn_const hb).symm)

end Splitter

section Cost

open Ad.RS

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R] [CompactSpace R] [ConnectedSpace R]
  {ι : Type} [Finite ι] [Nonempty ι]

/-- A common ray shift contracts cost, by approximating with segments and
applying convexity (no degeneration of the hole geometry). -/
theorem Direction.j_flow_le (D : Direction X) (H : Config R ι) (x : ι → X) (t : ℝ) :
    W.j H (fun i => D.flow (x i) t) ≤ W.j H x := by
  rcases le_total t 0 with ht|ht
  · simp [D.start _ ht]
  let o := x (Classical.arbitrary ι)
  let y (s : ℝ) (i : ι) := mix (t/s) (x i) (D.flow o s)
  have h : Tendsto y atTop (𝓝 (fun i => D.flow (x i) t)) :=
    tendsto_pi_nhds.mpr (fun i => D.project (x i) o ht)
  apply le_of_tendsto (((W.j_continuous H).tendsto _).comp h)
  filter_upwards [eventually_ge_atTop t] with s hs
  refine (W.j_mix H (in_div ht hs) x (fun _ => D.flow o s)).trans ?_
  rw [W.j_const, mul_zero, add_zero, sub_mul, one_mul]
  exact sub_le_self _ (mul_nonneg (in_div ht hs).1 (W.j_nonneg ..))

theorem Splitter.j_shift (S : Splitter X) (H : Config R ι) (x : ι → X) (t : ℝ) :
    W.j H (fun i => S.shift t (x i)) = W.j H x := by
  have bound (x : ι → X) (t : ℝ) : W.j H (fun i => S.shift t (x i)) ≤ W.j H x := by
    rcases le_total 0 t with ht|ht
    · simpa only [S.dir_flow _ ht] using S.dir.j_flow_le H x t
    · simpa only [S.rev.dir_flow _ (neg_nonneg.mpr ht), rev_shift, neg_neg] using
        S.rev.dir.j_flow_le H x (-t)
  exact (bound x t).antisymm (by simpa using bound (fun i => S.shift t (x i)) (-t))

end Cost

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
