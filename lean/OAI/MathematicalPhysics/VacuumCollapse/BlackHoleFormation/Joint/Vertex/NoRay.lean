module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Ray test in the echo

A nonconstant complete null geodesic with flat tide staying in the disk
would run through unbounded slice time (the exponential of a suitable
multiple of it is convex with positive initial derivative). By periodicity,
this gives arbitrarily long slope segments starting at time zero, also for
past complete rays. Hence a whole future slope trajectory with flat tide,
excluded by the station test.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.World SmoothBranching.Slope SmoothBranching.Coord

def cylinder : Set X := {x | sp x ∈ disk}

lemma tx_mem {x} (h : x ∈ disk) (t) : tx t x ∈ cylinder := by
  rwa [cylinder, mem_ofPred, sp_tx]

structure PeriodicTest (g : Field) (P : ℝ) : Prop where
  period_pos : 0 < P
  periodic (k : ℤ) : ∃ L : ℝ, L ≠ 0 ∧ window g (k • P) L = g
  metric : ∀ x ∈ cylinder, IsMetricAt 2 g x
  slices : ∀ x ∈ cylinder, SpacelikeTime (g x)
  test : ¬ Tip.BadRay (Lor.ofSlice g)

namespace PeriodicTest

private structure Hit (g : Field) (t : ℝ) (z : Z) : Prop where
  mem : z.1 ∈ disk
  null : b g t z = 0
  tide : FlatTide g (pos t z) (vec z)

variable {g : Field} {P s t : ℝ} {z : Z} {x v : X}
  (h : PeriodicTest g P)

private lemma Hit.window [API] {L : ℝ} (hL : L ≠ 0) (hz : Hit g (s+t) z) :
    Hit (window g s L) t z := by
  refine ⟨hz.mem, by rw [b_window, hz.null, mul_zero], fun w hw => ?_⟩
  have shift : tx s 0 + pos t z = pos (s+t) z := by rw [pos, pos, ← tx_add, zero_add]
  have nz := inv_ne_zero (pow_ne_zero 2 hL)
  rw [Coord.window, shift, smul_bil] at hw
  rw [show Coord.window g s L = (L^2)⁻¹ • (fun y => g (y + tx s 0)) from
    funext fun y => by rw [Coord.window, add_comm]; rfl,
    riemannApply_smul nz, Pi.smul_apply, riemannApply_comp_add_right, add_comm, shift]
  simp only [Pi.smul_apply, hz.tide w ((mul_eq_zero.mp hw).resolve_left nz), smul_zero]

private lemma hit [GeoAPI] {a} (hx : x ∈ cylinder) (f : Free g x v a)
    (r : ℝ) (hr : r ≠ 0) (ne : (r • v) 0 ≠ 0) :
    Hit g (x 0) (state x (r • v)) := by
  have c := mul_ne_zero (inv_ne_zero ne) hr
  refine ⟨hx, ?_, ?_⟩
  · rw [b, pos_state, vec_state x ne, smul_smul, bil_smul_left, bil_smul_right,
      f.null, mul_zero, mul_zero, neg_zero]
  · rw [pos_state, vec_state x ne, smul_smul]
    exact Tip.FlatTide.smul (g := Lor.ofSlice g) f.flat c

include h

private lemma compact [CompactAPI] :
    ∃ K, IsCompact K ∧ (∀ t ∈ Icc 0 P, ∀ z, Hit g t z → z ∈ K) ∧
      ∀ z ∈ K, z.1 ∈ disk := by
  obtain ⟨R, -, bd⟩ := CompactAPI.bound (l := pure ()) (s := 0) (t := P) isCompact_disk
    (fun _ _ _ hx => (h.metric _ (tx_mem hx _)).tendsMetricAt)
    (fun _ _ _ hx => h.slices _ (tx_mem hx _))
  refine ⟨_, (isCompact_closedBall 0 R).inter_right (isCompact_disk.isClosed.preimage
    continuous_fst), fun t ht z hz => ⟨?_, hz.mem⟩, fun _ m => m.2⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (eventually_pure.mp bd t (Icc_subset_uIcc ht) z hz.mem hz.null.ge).1

private lemma q_bound [API] [CompactAPI] :
    ∃ C > 0, ∀ t z, Hit g t z → |q g t z| ≤ C := by
  obtain ⟨K, c, m, d⟩ := h.compact
  have ct : ContinuousOn (Function.uncurry (q g)) (Icc 0 P ×ˢ K) := by
    rintro ⟨t,z⟩ p
    exact (contDiffAt_q (k := 1) (h.metric _ (tx_mem (d _ p.2) t))).continuousAt.continuousWithinAt
  obtain ⟨B, bd⟩ := (isCompact_Icc.prod c).exists_bound_of_continuousOn ct
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun t z hz => le_max_of_le_left ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico h.period_pos t 0
  obtain ⟨L, nz, eq⟩ := h.periodic k
  have ht : t - k • P ∈ Icc 0 P :=
    ⟨hk.1, (hk.2.trans_eq (zero_add _)).le⟩
  rw [← add_sub_cancel (k • P) t] at hz ⊢
  rw [← q_window nz, eq]
  exact bd (_,z) ⟨ht, m _ ht _ (eq ▸ hz.window nz)⟩

private lemma bound [API] [CompactAPI] [GeoAPI] :
    ∃ C > 0, ∀ x ∈ cylinder, ∀ v a, Free g x v a → |a 0| ≤ C * v 0 ^ 2 := by
  obtain ⟨C, cp, b⟩ := h.q_bound
  refine ⟨C, cp, fun x hx v a f => ?_⟩
  rw [f.geo, Pi.neg_apply, abs_neg]
  by_cases ne : v 0 = 0
  · have := h.slices _ hx v f.null.le ne
    rw [ne, this, christApply_linear1.map_zero]
    simp
  have hz := hit hx f 1 one_ne_zero (by rwa [one_smul])
  rw [one_smul] at hz
  have le := b _ _ hz
  rw [q, gamma, pos_state, vec_state x ne, christApply_linear1.map_smul,
      christApply_linear2.map_smul, smul_smul, ← sq, inv_pow,
      Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos (sq_pos_of_ne_zero ne)] at le
  rwa [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_ne_zero ne)] at le

omit h

/-! ## Unbounded slice time -/

private lemma lower {f v : ℝ → ℝ} {r : ℝ} (d : ∀ t, 0 ≤ t → HasDerivAt f (v t) t)
    (b : ∀ t, 0 ≤ t → r ≤ v t) (ht : 0 ≤ t) :
    r*t ≤ f t - f 0 := by
  nth_rw 1 [← sub_zero t]
  exact (convex_Ici (0:ℝ)).mul_sub_le_image_sub_of_le_deriv
    (fun t h => (d _ h).continuousAt.continuousWithinAt)
    (fun t h => (d _ (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun t h => by rw [(d _ (interior_subset h)).deriv]; exact b _ (interior_subset h))
    0 self_mem_Ici t ht ht

private lemma grow {f v a : ℝ → ℝ} (p : 0 < v 0)
    (d : ∀ t, 0 ≤ t → HasDerivAt f (v t) t)
    (d' : ∀ t, 0 ≤ t → HasDerivAt v (a t) t)
    (b : ∀ t, 0 ≤ t → -(v t^2) ≤ a t) :
    (∀ t, 0 ≤ t → 0 < v t) ∧ SurjOn f (Ici 0) (Ici (f 0)) := by
  let E t := Real.exp (f t)
  have pos t : 0 < E t := Real.exp_pos _
  have p₀ := mul_pos (pos 0) p
  have df t (ht : 0 ≤ t) : HasDerivAt E (E t * v t) t := (d t ht).exp
  have mono t (ht : 0 ≤ t) : E 0 * v 0 ≤ E t * v t := by
    apply sub_nonneg.mp
    nth_rw 1 [← zero_mul t]
    refine lower (f := fun t => E t * v t) (v := fun t => E t * v t * v t + E t * a t)
      (fun u hu => (df u hu).mul (d' u hu)) (fun u hu => ?_) ht
    rw [mul_assoc, ← mul_add, ← sq]
    exact mul_nonneg (pos u).le (neg_le_iff_add_nonneg'.mp (b u hu))
  refine ⟨fun t ht => pos_of_mul_pos_right (p₀.trans_le (mono t ht)) (pos t).le, fun y hy => ?_⟩
  let T := (Real.exp y - E 0) / (E 0 * v 0)
  have nn : 0 ≤ T := div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hy)) p₀.le
  have le : y ≤ f T := by
    have lo := lower df mono nn
    rw [show (E 0 * v 0)*T = Real.exp y - E 0 from mul_div_cancel₀ _ p₀.ne'] at lo
    exact Real.exp_le_exp.mp ((sub_le_sub_iff_right _).mp lo)
  exact (image_mono Icc_subset_Ici_self) (intermediate_value_Icc nn
    (fun _ ht => (d _ ht.1).continuousAt.continuousWithinAt) ⟨hy,le⟩)

variable {γ w a : ℝ → X}

include h

private lemma diverges [API] [CompactAPI] [GeoAPI] (ray : Ray cylinder (Free g) γ w a)
    (nw : w 0 ≠ 0) :
    ∃ r ≠ 0, (∀ t, 0 ≤ t → 0 < r * w t 0) ∧
      SurjOn (fun t => r * γ t 0) (Ici 0) (Ici (r * γ 0 0)) := by
  obtain ⟨C, cp, b⟩ := h.bound
  obtain ⟨hx, -, -, f⟩ := ray 0 le_rfl
  have ne : w 0 0 ≠ 0 := fun e => nw (h.slices _ hx _ f.null.le e)
  obtain ⟨r, abs, pos⟩ : ∃ r, |r| = C ∧ 0 < r * w 0 0 := by
    rcases ne.lt_or_gt with neg|pos
    · exact ⟨-C, (abs_neg _).trans (abs_of_pos cp), mul_pos_of_neg_of_neg (neg_neg_of_pos cp) neg⟩
    · exact ⟨C, abs_of_pos cp, mul_pos cp pos⟩
  refine ⟨r, left_ne_zero_of_mul pos.ne', grow (v := fun t => r * w t 0)
    (a := fun t => r * a t 0) pos
    (fun t ht => (hasDerivAt_pi.mp (ray t ht).2.1 0).const_mul _)
    (fun t ht => (hasDerivAt_pi.mp (ray t ht).2.2.1 0).const_mul _)
    (fun t ht => (abs_le.mp (show |r * a t 0| ≤ (r * w t 0)^2 from ?_)).1)⟩
  rw [abs_mul, mul_pow, ← sq_abs r, abs, sq C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (b _ (ray t ht).1 _ _ (ray t ht).2.2.2) cp.le

/-! ## Reparametrize -/

private lemma slope [API] [CompactAPI] [GeoAPI] (ray : Ray cylinder (Free g) γ w a)
    (nw : w 0 ≠ 0) :
    ∃ r ≠ 0, ∃ s : ℝ, ∀ t₀, s ≤ r*t₀ → ∃ z, ∀ t, s ≤ r*t →
      Lives g t₀ z t ∧ Hit g t (flow g t₀ z t) := by
  obtain ⟨r, nr, pos, surj⟩ := h.diverges ray nw
  let I := {t | 0 ≤ r*t}
  let G t := γ (r*t)
  let V t := r • w (r*t)
  have geo : Geo g G V I := by
    intro t ht
    obtain ⟨m, d, d', f⟩ := ray _ ht
    have lin : HasDerivAt (fun t => r*t) r t := by simpa using (hasDerivAt_id' t).const_mul r
    refine ⟨h.metric _ m, (d.scomp _ lin).hasDerivWithinAt, ?_⟩
    rw [show V t = r • _ from rfl, christApply_linear1.map_smul, christApply_linear2.map_smul,
      ← smul_neg, ← smul_neg, show G t = γ (r*t) from rfl, ← f.geo]
    exact ((d'.scomp _ lin).const_smul r).hasDerivWithinAt
  have reach t (ht : r * γ 0 0 ≤ r*t) : ∃ x ∈ I, G x 0 = t := by
    obtain ⟨u, hu, e⟩ := surj (show r*t ∈ Ici _ from ht)
    refine ⟨u/r, ?_, ?_⟩
    · change 0 ≤ r * _
      rwa [mul_div_cancel₀ _ nr]
    · change γ _ 0 = _
      rw [mul_div_cancel₀ _ nr]
      exact mul_left_cancel₀ nr e
  have connected : Set.OrdConnected I :=
    (convex_halfSpace_ge (f := fun t => r*t) ⟨mul_add r, fun _ _ => mul_left_comm ..⟩ _).ordConnected
  refine ⟨r, nr, r * γ 0 0, fun t₀ ht₀ => ?_⟩
  obtain ⟨x, hx, rfl⟩ := reach _ ht₀
  refine ⟨state (G x) (V x), fun t ht => ?_⟩
  obtain ⟨y, hy, rfl⟩ := reach _ ht
  have seg := connected.uIcc_subset hx hy
  obtain ⟨l,e,-⟩ := geo.toSlope seg (fun u hu => pos _ (seg hu))
  obtain ⟨m,-,-,f⟩ := ray _ hy
  exact ⟨l, e.symm ▸ hit m f r nr (pos _ hy).ne'⟩

private lemma long [API] [CompactAPI] [GeoAPI] (ray : Ray cylinder (Free g) γ w a)
    (nw : w 0 ≠ 0) {T : ℝ} (nn : 0 ≤ T) :
    ∃ z, ∀ t ∈ Icc 0 T, Stays g 0 z t disk ∧ Hit g t (flow g 0 z t) := by
  obtain ⟨r,nr,s,ray'⟩ := h.slope ray nw
  obtain ⟨k, high⟩ : ∃ k : ℤ, ∀ t ∈ Icc 0 T, s ≤ r * (k • P + t) := by
    rcases nr.lt_or_gt with n|p
    · obtain ⟨k,hk⟩ := exists_int_lt ((s/r - T)/P)
      refine ⟨k, fun t ht => ?_⟩
      rw [mul_comm, ← le_div_iff_of_neg n, ← le_sub_iff_add_le, zsmul_eq_mul]
      exact le_trans ((lt_div_iff₀ h.period_pos).mp hk).le (sub_le_sub_left ht.2 _)
    · obtain ⟨k,hk⟩ := exists_int_gt ((s/r)/P)
      refine ⟨k, fun t ht => ?_⟩
      rw [mul_comm, ← div_le_iff₀ p, zsmul_eq_mul]
      exact le_trans ((div_lt_iff₀ h.period_pos).mp hk).le (le_add_of_nonneg_right ht.1)
  obtain ⟨L,nz,eq⟩ := h.periodic k
  obtain ⟨z,hz⟩ := ray' _ (high 0 (left_mem_Icc.mpr nn))
  have h' t (ht : t ∈ Icc 0 T) : Lives g 0 z t ∧ Hit g t (flow g 0 z t) := by
    rw [← eq, lives_window nz, flow_window nz]
    obtain ⟨l,p⟩ := hz _ (high t ht)
    exact ⟨l, p.window nz⟩
  refine ⟨z, fun t ht => ⟨⟨(h' t ht).1, fun u hu => ?_⟩, (h' t ht).2⟩⟩
  rw [uIcc_of_le ht.1] at hu
  exact (h' u ⟨hu.1, hu.2.trans ht.2⟩).2.mem

/-! ## Take the limit -/

private lemma closed [API] {y : ℕ → Z} (lim : Tendsto y atTop (𝓝 z))
    (hz : z.1 ∈ disk) (hy : ∀ᶠ i in atTop, Hit g t (y i)) : Hit g t z := by
  have m := h.metric _ (tx_mem hz t)
  have l := (tendsto_const_nhds (x := t)).prodMk_nhds lim
  have b := (contDiffAt_b m).continuousAt.tendsto.comp l
  refine ⟨hz, tendsto_nhds_unique_of_eventuallyEq b tendsto_const_nhds
    (hy.mono fun _ he => he.null), ?_⟩
  exact Projection.flat_limit m.tendsMetricAt.tends m.det_ne
    (((contDiff_pos (k := 1)).continuous.tendsto _).comp l)
    (((contDiff_vec (k := 1)).continuous.tendsto _).comp lim) fun _ _ _ _ orth =>
      tendsto_const_nhds.congr' ((hy.and orth).mono fun _ he => (he.1.tide _ he.2).symm)

theorem no_ray [API] [CompactAPI] [GeoAPI] : NoRay g cylinder := by
  intro γ w a ray
  by_contra nw
  choose y hy using fun n : ℕ => h.long ray nw (Nat.cast_nonneg n)
  have start n : Hit g 0 (y n) := by
    simpa only [flow_self] using (hy n 0 ⟨le_rfl, Nat.cast_nonneg _⟩).2
  obtain ⟨K,c,m,d⟩ := h.compact
  obtain ⟨z,hz,f,inc,lim⟩ := c.tendsto_subseq
    (fun n => m 0 (left_mem_Icc.mpr h.period_pos.le) _ (start n))
  have hz₀ := h.closed lim (d _ hz) (.of_forall fun i => start (f i))
  have ray' t (ht : 0 ≤ t) : Stays g 0 z t disk ∧ Hit g t (flow g 0 z t) := by
    have seg := ((tendsto_natCast_atTop_atTop.comp inc.tendsto_atTop).eventually
      (eventually_ge_atTop t)).mono fun i hi => hy (f i) t ⟨ht, hi⟩
    have stays := stays_of_tendsto isCompact_disk
      (fun _ _ _ hx => (h.metric _ (tx_mem hx _)).tendsMetricAt)
      (fun _ _ _ hx => h.slices _ (tx_mem hx _)) lim
      (seg.mono fun i he => ⟨he.1, (start _).null.ge⟩)
    exact ⟨stays, h.closed (stays.lives.contDiffAt_slice.continuousAt.tendsto.comp lim)
      stays.finish (seg.mono fun _ he => he.2)⟩
  exact h.test ⟨z, hz₀.null, fun _ ht => (ray' _ ht).1,
    fun _ ht => ⟨(ray' _ ht).2.null, (ray' _ ht).2.tide⟩⟩

end PeriodicTest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
