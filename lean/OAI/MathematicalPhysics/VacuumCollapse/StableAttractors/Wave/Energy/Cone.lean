module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Finite propagation cones

A simple example of `Window` with `Escapes`: a shrinking ball. The speed only
needs to dominate causal speeds on the closed cone (`Quiet.cone_zero`).
Two applications:

* `Quiet.initial`: propagation from an initial patch into a full neighborhood.
* `zero_outflow`: localization in an outflow tube without spatial size constraints,
  by intersecting with arbitrarily large cones.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open scoped Price
open Set Filter
open scoped Topology

/-- Shrinking sup-norm ball, radius R at time a, shrinking with speed c. -/
def cone (a b : ℝ) (z : X 3) (R c : ℝ) : Set (X 4) :=
  slab (uIcc a b) ∩ {x | ‖x.tail - z‖ + c * |x 0 - a| < R}

variable {a b R c : ℝ} {z : X 3} {x : X 4}

lemma cone_dist (y x : X 4) :
    dist y x = max |y 0 - x 0| ‖y.tail - x.tail‖ := /-impl-/ by
  rw [dist_eq_norm, ← X.cons_tail (y-x), X.norm_cons, Real.norm_eq_abs]
  rfl

-- begin internal

private lemma gauge : Continuous (fun x : X 4 => ‖x.tail - z‖ + c * |x 0 - a|) := by fun_prop

-- end internal

theorem cone_window : Window (uIcc a b) (cone a b z R c) := /-impl-/ by
  refine ⟨inter_subset_left, ?_, ?_⟩
  · intro x hx
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (gauge.continuousAt.eventually (gt_mem_nhds hx.2)))
  · refine (Metric.isBounded_closedBall (x := X.cons a z)
      (r := max |b-a| (R + |c| * |b-a|))).subset ?_
    rintro x ⟨ht, hx⟩
    rw [Metric.mem_closedBall, cone_dist, X.cons_zero, X.tail_cons]
    have ht' : |x 0 - a| ≤ |b-a| := abs_sub_left_of_mem_uIcc ht
    refine max_le_max ht' ?_
    simp only [mem_ofPred_eq] at hx
    price! only [hx, ht']

lemma cone_closure_bound (hx : x ∈ closure (cone a b z R c)) :
    x 0 ∈ uIcc a b ∧ ‖x.tail - z‖ + c * |x 0 - a| ≤ R := /-impl-/
  ⟨closure_minimal cone_window.sub (isClosed_Icc.preimage (continuous_apply 0)) hx,
    closure_minimal (fun _ h => le_of_lt h.2)
      (isClosed_le gauge continuous_const) hx⟩

theorem closure_cone (hR : 0 < R) :
    closure (cone a b z R c) =
      slab (uIcc a b) ∩ {x | ‖x.tail - z‖ + c * |x 0 - a| ≤ R} := /-impl-/ by
  refine Subset.antisymm (fun _ => cone_closure_bound) ?_
  intro x hx
  let y := fun t : ℝ => X.cons (a + t * (x 0 - a)) (z + t • (x.tail - z))
  have cont : Continuous y := by unfold y; fun_prop
  have lim : Tendsto y (𝓝[<] 1) (𝓝 x) := by
    have h := (cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [show y 1 = x by simp [y]] at h
  refine mem_closure_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  constructor
  · change min a b ≤ a + t * (x 0 - a) ∧ a + t * (x 0 - a) ≤ max a b
    price! only [hx.1.1, hx.1.2, ht.1, ht.2]
  · simp only [y, mem_ofPred_eq, X.tail_cons, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1, X.cons_zero, abs_mul]
    have hn := ht.1
    have xm : ‖x.tail - z‖ + c * |x 0 - a| ≤ R := hx.2
    linear_combination t * xm + R * ht.2

lemma cone_ray {v : X 4} {σ t : ℝ}
    (hσ : (a ≤ b ∧ σ = 1) ∨ (b ≤ a ∧ σ = -1)) (ht : 0 ≤ t)
    (hx : x 0 ∈ uIcc a b) (hv : ‖v.tail‖ ≤ c * v 0)
    (hy : x + (σ * t) • v ∈ cone a b z R c) : x ∈ cone a b z R c := /-impl-/ by
  let w := (σ * t) • v
  have hm : |(x + w) 0 - a| = |x 0 - a| + t * v 0 := by
    have hk : x 0 + σ * t * v 0 ∈ uIcc a b := hy.1
    change |x 0 + σ * t * v 0 - a| = _
    rcases hσ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      price! only [hk.1, hk.2, hx.1, hx.2, h]
  refine ⟨hx, ?_⟩
  have hy' : ‖x.tail + w.tail - z‖ + c * |(x + w) 0 - a| < R := hy.2
  have e : ‖w.tail‖ = t * ‖v.tail‖ := by
    rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [w, norm_smul, abs_of_nonneg ht]
  have n := norm_sub_le (x.tail + w.tail - z) w.tail
  rw [sub_right_comm, add_sub_cancel_right, e] at n
  rw [hm] at hy'
  simp only [mem_ofPred_eq]
  linear_combination n + hy' + t * hv

/-- A sufficiently fast cone has only escape rays at its lateral boundary. -/
theorem cone_escapes {g : X 4 → Mat 4}
    (h : ∀ x ∈ closure (cone a b z R c), ∀ v, Timelike (g x) dtCov v →
      ‖v.tail‖ ≤ c * v 0) :
    Escapes g (Real.sign (b-a)) (cone a b z R c) := /-impl-/ by
  rcases eq_or_ne a b with rfl | hne
  · simpa only [sub_self, Real.sign_zero] using escapes_zero
  intro x hx hn v hv
  filter_upwards [self_mem_nhdsWithin] with t ht hy
  refine hn (cone_ray ?_ (le_of_lt ht) (cone_closure_bound hx).1 (h x hx v hv) hy)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact .inl ⟨hlt.le, Real.sign_of_pos (sub_pos.mpr hlt)⟩
  · exact .inr ⟨hlt.le, Real.sign_of_neg (sub_neg.mpr hlt)⟩

lemma cone_ball (hc : 1 ≤ c) (hx : x ∈ closure (cone a b z R c)) :
    dist x (X.cons a z) ≤ R := /-impl-/ by
  rw [cone_dist, X.cons_zero, X.tail_cons]
  price only [(cone_closure_bound hx).2, hc]

/-- Uniform bound on causal speeds (no quantitative ellipticity constant needed). -/
theorem speed_bound {q : WP} {M : ℝ} (hq : q.Good) (hM : 1 ≤ M) (hb : ‖q‖ ≤ M)
    {v : X 4} (hv : Future q.metric dtCov v) :
    ‖v.tail‖ ≤ (3 * M) * v 0 := /-impl-/ by
  have ht : 0 ≤ v 0 := by simpa using hv.2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hc : |q.c i i| ≤ M :=
    (norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ i).trans (le_trans (le_max_left ..) hb))
  have hd : |q.d i| ≤ M := (norm_le_pi_norm _ i).trans (le_trans (le_max_right ..) hb)
  have he : q.quad (Pi.single i 1) = q.c i i + q.d i * q.d i := by
    simp [WP.quad, WP.a, Pi.single_apply]
  have hs : Real.sqrt (q.c i i + q.d i * q.d i) ≤ 2 * M :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by price only [hc, hd, hM]⟩
  have h := hq.root_le hv (Pi.single i 1)
  simp only [root, sign, Bool.false_eq_true, ↓reduceIte, he, neg_mul, one_mul,
    dotProduct_single, mul_one, single_dotProduct] at h
  rw [Real.norm_eq_abs]
  price! only [h, hs, ht, hd]

theorem speed_timelike {q : WP} {M : ℝ} (hq : q.Good) (hM : 1 ≤ M) (hb : ‖q‖ ≤ M)
    {v : X 4} (hv : Timelike q.metric dtCov v) :
    ‖v.tail‖ ≤ (3 * M) * v 0 := /-impl-/
  speed_bound hq hM hb hv.future

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : X 4 → WP} {u v : X 4 → E}

/-- Finite propagation: vanishing on the initial ball propagates to
the closed cone, including the tip (if any). -/
theorem Quiet.cone_zero (hq : Quiet p u v (closure (cone a b z R c)))
    (hc : ∀ x ∈ closure (cone a b z R c), ∀ w, Timelike (p x).metric dtCov w →
      ‖w.tail‖ ≤ c * w 0)
    (hz : ∀ y, ‖y - z‖ < R → u (X.cons a y) = 0 ∧ v (X.cons a y) = 0) :
    EqOn (jet u v) 0 (closure (cone a b z R c)) := /-impl-/ by
  refine hq.zero cone_window (cone_escapes hc) (fun x hx ht => ?_)
  have hz' : ‖x.tail - z‖ < R := by simpa [ht] using hx.2
  rw [← X.cons_tail x, ht]
  exact hz _ hz'

/-- Local vanishing near an initial point, on either side of the slice. -/
theorem Quiet.initial {I : Set ℝ} (hI : I.OrdConnected) (hi : x 0 ∈ I)
    {s : Set (X 4)} (hs : s ∈ 𝓝[slab I] x) (hq : Quiet p u v s)
    (hz : ∀ᶠ y in 𝓝 x.tail,
      u (X.cons (x 0) y) = 0 ∧ v (X.cons (x 0) y) = 0) :
    jet u v =ᶠ[𝓝[slab I] x] 0 := /-impl-/ by
  have hc := (hq.smooth x (mem_of_mem_nhdsWithin hi hs)).continuousAt.norm
  let M := ‖p x‖ + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hs (mem_nhdsWithin_of_mem_nhds
    (hc.eventually (ge_mem_nhds (show ‖p x‖ < M from lt_add_one _)))))
  obtain ⟨ε, hε, init⟩ := Metric.mem_nhds_iff.mp hz
  let R := min (δ / 2) ε
  have rpos : 0 < R := by unfold R; positivity
  have ev : ∀ᶠ y in 𝓝 x, ‖y.tail - x.tail‖ + 3 * M * |y 0 - x 0| < R :=
    gauge.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ev] with y hy hy'
  let K := cone (x 0) (y 0) x.tail R (3 * M)
  have inK : y ∈ K := ⟨right_mem_uIcc, hy'⟩
  have small (z) (h : z ∈ closure K) : z ∈ s ∧ ‖p z‖ ≤ M := by
    have hb := cone_ball (by linarith only [hM]) h
    rw [X.cons_tail] at hb
    exact sub ⟨hb.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)),
      hI.uIcc_subset hi hy (cone_closure_bound h).1⟩
  exact (hq.mono (show closure K ⊆ s from fun z h => (small z h).1)).cone_zero
    (fun z h _ => speed_timelike (hq.good _ (small z h).1) hM (small z h).2)
    (fun _ h => init (by rw [Metric.mem_ball, dist_eq_norm]; exact h.trans_le (min_le_right ..)))
    (subset_closure inK)

/-- Domain of dependence on the evolving torus, in the covering space. -/
theorem zero_outflow {D : ℝ → Set (X 3)} (hab : a ≤ b)
    (hout : Outflow p (Icc a b) D)
    (hp : Regular p (slab (Icc a b)))
    (hb : ∃ M, ∀ x ∈ slab (Icc a b), ‖p x‖ ≤ M)
    (hq : Quiet p u v (closure (slab (Icc a b) ∩ tube D)))
    (hz : ∀ y ∈ Torus.cell (D a), u (X.cons a y) = 0 ∧ v (X.cons a y) = 0) :
    EqOn (jet u v) 0 (closure (slab (Icc a b) ∩ tube D)) := /-impl-/ by
  obtain ⟨m, hm⟩ := hb
  let M := max 1 m
  let s := slab (Icc a b) ∩ tube D
  let g x := (p x).metric
  have es : Escapes g (Real.sign (b-a)) s := by
    rcases hab.eq_or_lt with e | e
    · rw [show b-a = 0 from sub_eq_zero.mpr e.symm, Real.sign_zero]
      exact escapes_zero
    rw [Real.sign_of_pos (sub_pos.mpr e)]
    exact escapes_outflow hout hp isClosed_Icc ordConnected_Icc
  intro x hx
  obtain ⟨R, hR⟩ := exists_gt (3 * M * |x 0 - a|)
  let K := cone a b x.tail R (3 * M)
  have ks : K ⊆ slab (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact inter_subset_left
  have w : Window (uIcc a b) (K ∩ s) :=
    cone_window.inter fun y hy => inter_mem
      (mem_of_superset self_mem_nhdsWithin ks)
      (nhdsWithin_mono y ks (hout.nhds _ hy.2.1 hy.2.2))
  have ek : Escapes g (Real.sign (b-a)) K := by
    refine cone_escapes fun y hy _ => ?_
    have t : y 0 ∈ Icc a b := by simpa [uIcc_of_le hab] using (cone_closure_bound hy).1
    exact speed_timelike (hp.good y t) (le_max_left ..) ((hm y t).trans (le_max_right ..))
  refine (hq.mono (closure_mono inter_subset_right)).zero w (ek.inter es) ?_ ?_
  · intro y hy ht
    have t : y.tail ∈ Torus.cell (D a) := by rw [← ht]; exact hy.2.2
    rw [← X.cons_tail y, ht]
    exact hz _ t
  · have ev : ∀ᶠ y in 𝓝 x, ‖y.tail - x.tail‖ + 3 * M * |y 0 - a| < R :=
      gauge.continuousAt.eventually (gt_mem_nhds (by simpa))
    refine mem_closure_iff_frequently.mpr ((mem_closure_iff_frequently.mp hx).mp ?_)
    filter_upwards [ev] with y hy hm
    exact ⟨⟨by rw [uIcc_of_le hab]; exact hm.1, hy⟩, hm⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
