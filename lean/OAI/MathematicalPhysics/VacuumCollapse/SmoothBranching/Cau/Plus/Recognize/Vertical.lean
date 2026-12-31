module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize.Maximizer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Box experiments and vertical endpoint lemma

Cone supports in coordinates. Quantitative midpoint estimate. The vertical
experiment of §§ Gf2 and 3: find a fast geodesic for each short vertical.
Tempering by global hyperbolicity puts narrow cones inside the spacetime.

§§ Gf2 and 3. On a timelike coordinate segment whose **open** part
is interior, we get

* interiority of the initial end;
* convergence to a point in the canonical extension at the final end.

The first part gives chronological past stability in the extension,
the second lets us work with the vertical to a boundary point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize

set_option autoImplicit false

noncomputable section

open Lor Set Filter Metric
open scoped Topology Matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt

section Box
variable {H : Lor (flat 4)} {U : Set (V 4)}
variable {x y z v w : V 4}
variable {r s a b ε δ : ℝ}

/-! ### Cone support with quantified rigidity

For pairs (b,w), b nonnegative, w causal of proper speed ≥ A b,
we establish
```
  b + δ (‖w − b v‖ − ε b) ≤ L w
```
with L the clock covector normalized by L v = 1, and A just
below the speed of v. First at the center with A the exact speed:
rigidity allows a positive penalty δ, picked uniformly on
the sphere of pairs. Then stability as the center **of the
causal and speed tests** and A both vary (L fixed).
-/

public lemma tangent_limit {ι : Type} {L : Filter ι} {f d : ι → V 4}
    (hf : Tendsto f L (𝓝 x)) (hd : Tendsto d L (𝓝 v)) :
    Tendsto (fun i => ⟨f i, d i⟩) L (𝓝 (⟨x, v⟩ : Tangent (flat 4))) := by
  have he : Tangent.coord (flat 4) ((flat 4).chart x) = Tangent.vec := by
    funext p
    rw [Tangent.coord, show ⇑((flat 4).chart x) = id from rfl, jac_id, Matrix.one_mulVec]
  rw [Tangent.tendsto_iff (M := flat 4) x trivial, he]
  exact ⟨hf, hd⟩

public lemma speed_limit {ι : Type} {L : Filter ι} {f d : ι → V 4}
    (hg : H.GoodOn U) (hx : U ∈ 𝓝 x)
    (hf : Tendsto f L (𝓝 x)) (hd : Tendsto d L (𝓝 v)) :
    Tendsto (fun i => speed H ⟨f i, d i⟩) L (𝓝 (speed H ⟨x, v⟩)) := by
  have hs : ContinuousAt (speed H) ⟨x, v⟩ :=
    (continuousOn_speed hg).continuousAt (Tangent.continuous_base.continuousAt.preimage_mem_nhds hx)
  exact hs.tendsto.comp (tangent_limit hf hd)

def clock (H : Lor (flat 4)) (x v : V 4) : V 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun w := -bil (H.mat x) v w / speed H ⟨x, v⟩ ^ 2
    map_add' _ _ := by rw [bil_add_right, neg_add, add_div]
    map_smul' _ _ := by rw [bil_smul_right, ← mul_neg, mul_div_assoc]; rfl
  }

lemma clock_unit (hg : (H.cone x).Good) (hv : H.time x v) : clock H x v v = 1 := by
  have hs : 0 < speed H ⟨x, v⟩ := speed_pos.mpr (hg.neg hv)
  change -H.normSq ⟨x, v⟩ / speed H ⟨x, v⟩ ^ 2 = _
  rw [div_eq_one_iff_eq (pow_pos hs 2).ne', sq_speed]
  exact hg.causal_of_time hv

def FastPair (H : Lor (flat 4)) (x : V 4) (r : ℝ) (p : ℝ × V 4) :=
  0 ≤ p.1 ∧ H.causal x p.2 ∧ r * p.1 ≤ speed H ⟨x, p.2⟩

lemma support (hg : (H.cone x).Good) (hv : H.time x v) {p}
    (hp : FastPair H x (speed H ⟨x, v⟩) p) :
    p.1 ≤ clock H x v p.2 ∧ (p.1 = clock H x v p.2 → p.2 = p.1 • v) := by
  have hs : 0 < speed H ⟨x, v⟩ := speed_pos.mpr (hg.neg hv)
  have h := hg.causal_of_time hv
  have hl : speed H ⟨x, v⟩ * speed H ⟨x, p.2⟩ ≤ -bil (H.mat x) v p.2 :=
    hg.sqrt_mul_le h hp.2.1
  have hl' : p.1 * speed H ⟨x, v⟩ ^ 2 ≤ speed H ⟨x, v⟩ * speed H ⟨x, p.2⟩ := by
    rw [mul_comm, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp.2.2 hs.le
  have he : clock H x v p.2 * speed H ⟨x, v⟩ ^ 2 = -bil (H.mat x) v p.2 :=
    div_mul_cancel₀ _ (pow_pos hs 2).ne'
  refine ⟨le_of_mul_le_mul_right ((hl'.trans hl).trans he.ge) (pow_pos hs 2), fun heq => ?_⟩
  rw [heq, he] at hl'
  obtain ⟨r, -, hr⟩ := cone_rigid hg h hp.2.1 (hg.ne_zero hv) (le_antisymm hl' hl)
  rw [heq, hr, map_smul, clock_unit hg hv, smul_eq_mul, mul_one]

/-- Closed condition in convergent families. -/
lemma persists {ι : Type} {L : Filter ι} {f : ι → V 4} {A : ι → ℝ}
    {p : ι → ℝ × V 4} {q : ℝ × V 4}
    (hg : H.GoodOn U) (ho : IsOpen U) (hx : x ∈ U)
    (hf : Tendsto f L (𝓝 x)) (hA : Tendsto A L (𝓝 r)) (hp : Tendsto p L (𝓝 q)) :
    ∀ᶠ i in L, FastPair H (f i) (A i) (p i) → FastPair H x r q := by
  rw [nhds_prod_eq] at hp
  have hc : ∀ᶠ i in L, H.causal (f i) (p i).2 → H.causal x q.2 := by
    by_cases h : H.causal x q.2
    · exact .of_forall fun _ _ => h
    filter_upwards [(tangent_limit hf hp.snd).eventually
      ((hg.isOpen_not_causal ho).mem_nhds ⟨hx, h⟩)] with i hi
    exact fun hi' => (hi.2 hi').elim
  have mon {u v : ι → ℝ} {a b} (hu : Tendsto u L (𝓝 a)) (hv : Tendsto v L (𝓝 b)) :
      ∀ᶠ i in L, u i ≤ v i → a ≤ b := by
    rcases le_or_gt a b with h | h
    · exact .of_forall fun _ _ => h
    · exact (hv.eventually_lt hu h).mono fun _ h h' => (h.not_ge h').elim
  filter_upwards [hc, mon (tendsto_const_nhds (x := 0)) hp.fst,
    mon (hA.mul hp.fst) (speed_limit hg (ho.mem_nhds hx) hf hp.snd)] with i hi hn hs h
  exact ⟨hn h.1, hi h.2.1, hs h.2.2⟩

def loss (v : V 4) (ε : ℝ) (p : ℝ × V 4) :=
  ‖p.2 - p.1 • v‖ - ε * p.1

lemma continuous_loss : Continuous (loss v ε) :=
  (continuous_snd.sub (continuous_fst.smul continuous_const)).norm.sub
    (continuous_const.mul continuous_fst)

lemma choose_penalty (hg : H.GoodOn U) (ho : IsOpen U) (hx : x ∈ U)
    (hv : H.time x v) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ sphere 0 1, FastPair H x (speed H ⟨x, v⟩) p →
      p.1 + δ * loss v ε p < clock H x v p.2 := by
  let P δ p := FastPair H x (speed H ⟨x, v⟩) p → 0 < δ →
    p.1 + δ * loss v ε p < clock H x v p.2
  suffices h : ∀ᶠ δ in 𝓝 0, ∀ p ∈ sphere 0 1, P δ p by
    obtain ⟨δ, hd, hh⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨δ, hd, fun p hp hf => hh p hp hf hd⟩
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro p hp
  have t : Tendsto Prod.snd (𝓝 ((0 : ℝ), p)) (𝓝 p) := continuousAt_snd
  by_cases hf : FastPair H x (speed H ⟨x, v⟩) p
  swap
  · exact (persists hg ho hx tendsto_const_nhds tendsto_const_nhds t).mono
      fun _ h hq => (hf (h hq)).elim
  have tl := ((continuous_loss (v := v) (ε := ε)).tendsto p).comp t
  obtain ⟨hl, he⟩ := support (hg.good _ hx) hv hf
  rcases hl.lt_or_eq with hl | heq
  · have tt := t.fst_nhds.add (continuousAt_fst.tendsto.mul tl)
    filter_upwards [tt.eventually_lt (((clock H x v).continuous.tendsto _).comp t.snd_nhds)
      (by rwa [zero_mul, add_zero])] with q h
    exact fun _ _ => h
  · have hp1 : 0 < p.1 := by
      refine lt_of_le_of_ne hf.1 fun hz => ?_
      have : p = 0 := Prod.ext hz.symm (by rw [he heq, ← hz, zero_smul]; rfl)
      simp [this] at hp
    have hn : loss v ε p < 0 := by
      rw [loss, he heq, sub_self, norm_zero]
      exact sub_neg.mpr (mul_pos hε hp1)
    filter_upwards [tl.eventually (gt_mem_nhds hn)] with q h hq hd
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hd h)).trans_le
      (support (hg.good _ hx) hv hq).1

/-- The desired inequality, strict for nonzero pairs. -/
def Goal (H : Lor (flat 4)) (v : V 4) (ε δ : ℝ) (L : V 4 →L[ℝ] ℝ)
    (z : V 4) (A : ℝ) (p : ℝ × V 4) :=
  FastPair H z A p → p.1 + δ * loss v ε p < L p.2

lemma goal_unit {L} (h : ∀ p ∈ sphere 0 1, Goal H v ε δ L z r p) {p} (hp : p ≠ 0) :
    Goal H v ε δ L z r p := by
  intro hf
  let s := ‖p‖⁻¹
  have hs := inv_pos.mpr (norm_pos_iff.mpr hp)
  have hsp : s • p ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hp
  have ha : FastPair H z r (s • p) := by
    refine ⟨mul_nonneg hs.le hf.1, Cone.causal.smul hf.2.1 hs.le, ?_⟩
    change r * (s * p.1) ≤ speed H (s • (⟨z, p.2⟩ : Tangent (flat 4)))
    rw [mul_left_comm, speed_smul hs.le]
    exact mul_le_mul_of_nonneg_left hf.2.2 hs.le
  have hd : loss v ε (s • p) = s * loss v ε p := by
    rw [loss, loss, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
      ← smul_sub, norm_smul_of_nonneg hs.le, mul_left_comm ε, mul_sub]
  have hh := h _ hsp ha
  rwa [hd, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, smul_eq_mul,
    mul_left_comm δ, ← mul_add, mul_lt_mul_iff_right₀ hs] at hh

lemma dissipative (hg : H.GoodOn U) (ho : IsOpen U) (hx : x ∈ U)
    (hv : H.time x v) (hε : 0 < ε) :
    ∃ δ > 0, ∃ A > 0, ∀ᶠ z in 𝓝 x,
      A ≤ speed H ⟨z, v⟩ ∧ ∀ p ≠ 0, Goal H v ε δ (clock H x v) z A p := by
  obtain ⟨δ, hd, h⟩ := choose_penalty hg ho hx hv hε
  let a := speed H ⟨x, v⟩
  let L := clock H x v
  have ha : 0 < a := speed_pos.mpr ((hg.good _ hx).neg hv)
  have hn : ∀ᶠ u in 𝓝 (x, a), ∀ p ∈ sphere 0 1, Goal H v ε δ L u.1 u.2 p := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro p hp
    have t : Tendsto Prod.snd (𝓝 ((x, a), p)) (𝓝 p) := continuousAt_snd
    by_cases hf : FastPair H x a p
    · have tt := t.fst_nhds.add ((((continuous_loss (v := v) (ε := ε)).tendsto p).comp t).const_mul δ)
      exact (tt.eventually_lt ((L.continuous.tendsto _).comp t.snd_nhds)
        (h _ hp hf)).mono fun _ h _ => h
    · have tf : Tendsto Prod.fst (𝓝 ((x, a), p)) (𝓝 (x, a)) := continuousAt_fst
      exact (persists hg ho hx tf.fst_nhds tf.snd_nhds t).mono
        fun _ h hq => (hf (h hq)).elim
  obtain ⟨B, hb, R, hr, hh⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨A, haR, ha0, hlt⟩ :=
    Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hr) (Ioo_mem_nhdsLT ha))
  refine ⟨δ, hd, A, ha0, ?_⟩
  filter_upwards [hb, (speed_limit hg (ho.mem_nhds hx) tendsto_id
    (tendsto_const_nhds (x := v))).eventually (le_mem_nhds hlt)] with z hz hs
  exact ⟨hs, fun _ => goal_unit (hh (a := (z, A)) ⟨hz, haR⟩)⟩

/-! ### Coarse bounds (both sides will have these) -/

/-- Region with uniform cones and speed bound. Available around any point with
choice of vertical future timelike direction; the speed bound follows e.g. from
the quantified rigidity estimate applied with b = 0. -/
public structure Patch (H : Lor (flat 4)) (v : V 4) where
  Ω : Set (V 4)
  cv : Convex ℝ Ω
  op : IsOpen Ω
  good : H.GoodOn Ω
  L : V 4 →L[ℝ] ℝ
  unit : L v = 1
  C : ℝ
  cpos : 0 < C
  quick : ∀ x ∈ Ω, ∀ w, H.causal x w → w ≠ 0 → ‖w‖ < C * L w
  r : ℝ
  rpos : 0 < r
  narrow : ∀ x ∈ Ω, ∀ w, dist w v ≤ r → H.time x w

public theorem patch (hg : H.GoodOn U) (ho : IsOpen U) (hx : x ∈ U)
    (hv : H.time x v) : ∃ P : Patch H v, x ∈ P.Ω ∧ P.Ω ⊆ U := by
  obtain ⟨d, hd, A, -, ha⟩ := dissipative hg ho hx hv zero_lt_one
  have ht : ∀ᶠ p in 𝓝 (x, v), p.1 ∈ U ∧ H.time p.1 p.2 :=
    (tangent_limit continuousAt_fst continuousAt_snd).eventually
      ((hg.isOpen_time ho).mem_nhds ⟨hx, hv⟩)
  obtain ⟨B, hb, R, hr, h⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨r, hr0, hR⟩ := nhds_basis_closedBall.mem_iff.mp hr
  obtain ⟨s, hs0, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem ha (inter_mem hb (ho.mem_nhds hx)))
  have hU : ball x s ⊆ U := fun _ hz => (hs hz).2.2
  refine ⟨⟨_, convex_ball x s, isOpen_ball, hg.mono hU, _, clock_unit (hg.good _ hx) hv, _,
    inv_pos.mpr hd, ?_, _, hr0, fun z hz w hw =>
      (h (a := (z, w)) ⟨(hs hz).2.1, hR hw⟩).2⟩, mem_ball_self hs0, hU⟩
  intro z hz w hw hn
  have hg := (hs hz).1.2 (0, w) (ne_of_apply_ne Prod.snd hn)
    ⟨le_rfl, hw, by simpa only [mul_zero] using speed_nonneg (p := ⟨z, w⟩) (g := H)⟩
  rw [lt_inv_mul_iff₀ hd]
  simpa [loss] using hg

namespace Patch
variable (P : Patch H v)

public lemma vert (hx : x ∈ P.Ω) : H.time x v :=
  P.narrow _ hx _ (by simpa only [dist_self] using P.rpos.le)

public lemma quick_le (hx : x ∈ P.Ω) (hw : H.causal x w) : ‖w‖ ≤ P.C * P.L w := by
  by_cases hn : w = 0
  · simp [hn]
  · exact (P.quick _ hx _ hw hn).le

public lemma narrow_time (hx : x ∈ P.Ω) (hs : 0 < s)
    (hw : dist w (s • v) ≤ s * P.r) : H.time x w := by
  have h : dist (s⁻¹ • w) v ≤ P.r := by
    rw [← mul_le_mul_iff_right₀ hs, dist_eq_norm,
      ← norm_smul_of_nonneg hs.le, smul_sub, smul_inv_smul₀ hs.ne', ← dist_eq_norm]
    exact hw
  simpa only [smul_inv_smul₀ hs.ne'] using
    (P.good.good _ hx).time_smul hs (P.narrow _ hx _ h)

public lemma chord [PathCalc] (hx : x ∈ P.Ω) (hy : y ∈ P.Ω)
    (hs : 0 < s) (h : dist (y - x) (s • v) ≤ s * P.r) : H.Chron P.Ω x y :=
  .of_segment (P.cv.segment_subset hx hy)
    (fun _ hz => P.narrow_time (P.cv.segment_subset hx hy hz) hs h)

public lemma dist_bound [PathTheory] (h : H.Causal P.Ω x y) :
    dist x y ≤ P.C * (P.L y - P.L x) := by
  by_cases he : x = y
  · simp [he]
  refine h.of_chords P.good he (fun x y => dist x y ≤ P.C * (P.L y - P.L x)) ?_ ?_
  · intro x y z hx hy
    rw [← sub_add_sub_cancel (P.L z) (P.L y) (P.L x), add_comm, mul_add]
    exact (dist_triangle x y z).trans (add_le_add hx hy)
  intro x hx w hw hn
  let D := {w | ‖w‖ < P.C * P.L w}
  have hD : IsOpen D := isOpen_lt continuous_norm (continuous_const.mul P.L.continuous)
  have local_bound {x y : V 4} {c : ℝ} (hc : 0 < c) (hd : c • (y - x) ∈ D) :
      dist x y ≤ P.C * (P.L y - P.L x) := by
    rw [dist_comm, dist_eq_norm, ← mul_le_mul_iff_right₀ hc, ← norm_smul_of_nonneg hc.le,
      mul_left_comm c, ← map_sub, ← smul_eq_mul c, ← map_smul]
    exact le_of_lt hd
  exact ⟨D, hD.mem_nhds (P.quick _ hx _ hw hn), .of_forall fun y c hc =>
    ⟨fun h => local_bound h hc, fun h => local_bound (neg_pos.mpr h)
      (by rw [neg_smul, ← smul_neg, neg_sub]; exact hc)⟩⟩

public lemma mono [PathTheory] (h : H.Causal P.Ω x y) : P.L x ≤ P.L y :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right (dist_nonneg.trans (P.dist_bound h)) P.cpos)

end Patch

/-! ### Small coordinate error for fast travel parallel to v -/

public lemma mid_sub : Icc (1/3 : ℝ) (2/3) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)

lemma small_error {f f' : ℝ → V 4} {B B' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 1, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc 0 1, HasDerivAt B (B' t) t)
    (hz : ‖f 0‖ ≤ B 0) (he : B 1 = b) (hd : ∀ t ∈ Icc 0 1, ‖f' t‖ ≤ B' t) :
    (∀ t ∈ Icc 0 1, ‖f t‖ ≤ b) ∧ ∃ t ∈ Icc (1/3) (2/3), ‖f' t‖ ≤ 3 * b := by
  subst b
  have hc : ContinuousOn B (Icc 0 1) := fun _ ht => (hb _ ht).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) hc
    (f' := B') (fun _ ht => (hb _ (interior_subset ht)).hasDerivWithinAt)
    (fun _ ht => (norm_nonneg _).trans (hd _ (interior_subset ht)))
  have hu {t} (ht : t ∈ Icc (0 : ℝ) 1) : B t ≤ B 1 :=
    hm ht (right_mem_Icc.mpr zero_le_one) ht.2
  have hnorm {t} (ht : t ∈ Icc (0 : ℝ) 1) : ‖f t‖ ≤ B t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f' := f') (B' := B')
      (fun _ hs => (hf _ hs).continuousAt.continuousWithinAt)
      (fun _ hs => (hf _ (Ico_subset_Icc_self hs)).hasDerivWithinAt) hz hc
      (fun _ hs => (hb _ (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (fun _ hs => hd _ (Ico_subset_Icc_self hs)) ht
  have hi : (1/3 : ℝ) < 2/3 := by norm_num
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope B B' hi (hc.mono mid_sub)
    (fun _ ht => hb _ (mid_sub (Ioo_subset_Icc_self ht)))
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨fun _ hs => (hnorm hs).trans (hu hs), t, ht', (hd _ (mid_sub ht')).trans ?_⟩
  rw [h, div_le_iff₀ (sub_pos.mpr hi)]
  have h1 := (norm_nonneg _).trans (hnorm (mid_sub (left_mem_Icc.mpr hi.le)))
  have h2 := hu (mid_sub (right_mem_Icc.mpr hi.le))
  linarith only [h1, h2]

/-- Small coordinate error, and small velocity error at some mid time. -/
@[expose] public def Tracks (v : V 4) (ε b : ℝ) (f : ℝ → V 4) :=
  (∀ t ∈ Icc 0 1, dist (f t) (f 0 + t • b • v) ≤ ε * b) ∧
    ∃ t ∈ Icc (1/3) (2/3), dist (vel (flat 4) f t) (b • v) ≤ 3 * (ε * b)

/-- Compare the coordinate error e with the scalar L(e)/δ + ε b t. The
latter has derivative at least ‖e'‖ by the dissipation inequality, and its
*total* variation is known (same endpoints). -/
lemma tracks {f : ℝ → V 4} {A L} (hb : 0 < b)
    (hf : Fast H f (Icc 0 1) (A * b)) (hy : f 1 = f 0 + b • v)
    (hδ : 0 < δ)
    (hd : ∀ t ∈ Icc 0 1, ∀ p ≠ 0, Goal H v ε δ L (f t) A p)
    (hL : L v = 1) : Tracks v ε b f := by
  let e := fun t => f t - (f 0 + t • b • v)
  let w := vel (flat 4) f
  have he (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt e (w t - b • v) t := by
    apply (hasVelAt_flat_iff.mp ((hf.cd _ ht).hasVelAt le_rfl)).sub
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (b • v)).const_add (f 0)
  let B := fun t => L (e t) / δ + t * (ε * b)
  have hB (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt B (L (w t - b • v) / δ + ε * b) t :=
    ((L.hasFDerivAt.comp_hasDerivAt t (he t ht)).div_const δ).add
      (show HasDerivAt (fun t => t * (ε * b)) _ t by
        simpa only [one_mul] using (hasDerivAt_id' t).mul_const (ε * b))
  simp only [Tracks, dist_eq_norm]
  refine small_error (f' := fun t => w t - b • v)
    (B' := fun t => L (w t - b • v) / δ + ε * b) he hB (by simp [B, e]) (by simp [B, e, hy]) ?_
  intro t ht
  have h : b + δ * (‖w t - b • v‖ - ε * b) < L (w t) :=
    hd _ ht (b, w t) (ne_of_apply_ne Prod.fst hb.ne') ⟨hb.le, hf.causal _ ht, hf.lower _ ht⟩
  rw [← sub_le_iff_le_add, le_div_iff₀' hδ, map_sub, map_smul, hL, smul_eq_mul, mul_one,
    le_sub_iff_add_le']
  exact h.le

/-! ### The vertical experiment -/

variable {N : Mfd 4} {g : Lor N} {M : Set N} {o : OpenPartialHomeomorph N (V 4)}
variable {P : Patch H v}

/-- Lab: external coordinates available on part of the spacetime.
`closed` is a closed graph condition; this is how we can still take
advantage of diamond compactness in `M`, for experiments within a box. -/
public structure Lab (g : Lor N) (M : Set N) (o : OpenPartialHomeomorph N (V 4))
    (P : Patch H v) : Prop where
  reg : g.Regular 2 M
  gh : g.GH M
  sub : o.source ⊆ M
  iso : g.LocalIso H 0 o.source o.target o
  closed : ∀ K : Set N, IsCompact K → K ⊆ M →
    ∀ D, IsCompact D → D ⊆ P.Ω → IsCompact (K ∩ o.source ∩ o ⁻¹' D)

public lemma Lab.inv (R : Lab g M o P) : H.LocalIso g 0 o.target M o.symm :=
  R.iso.symm.toLocalIso.maps (fun _ h => R.sub (o.map_target h))

public lemma compact_between (hh : g.GH M) {m n} (hm : m ∈ M) (hn : n ∈ M) :
    IsCompact (between g M m n) := by
  convert hh.diamond isCompact_singleton (singleton_subset_iff.mpr hm)
    isCompact_singleton (singleton_subset_iff.mpr hn) using 1
  ext
  simp [between, future, past]

lemma Fast.map {X : Mfd 4} {h : Lor X} {W : Set X} {f : N → X} {p : ℝ → N} {I : Set ℝ}
    (hp : Fast g p I b) (hm : MapsTo p I M) (hi : g.LocalIso h 0 M W f) : Fast h (f ∘ p) I b := by
  have hv (t) (ht : t ∈ I) : vel X (f ∘ p) t = jac N X f (p t) *ᵥ vel N p t :=
    (((hi.cdAt_one (hm ht)).hasJacAt le_rfl).comp_hasVelAt t
      ((hp.cd _ ht).hasVelAt le_rfl)).vel
  refine ⟨fun t ht => (hi.cdAt_one (hm ht)).comp t (hp.cd _ ht), ?_, ?_⟩
  · intro t ht
    rw [hv _ ht]
    exact (hi.causal_iff (hm ht)).mpr (hp.causal _ ht)
  · intro t ht
    rw [hv _ ht, speed, normSq, Function.comp_apply, hi.bil (hm ht)]
    exact hp.lower _ ht

/-- Restrict endpoints so causal travel in patch automatically stays within D. -/
lemma Patch.trap [PathTheory] (P : Patch H v) {D} (hx : D ∈ 𝓝 x) :
    ∃ B ∈ 𝓝 x, B ⊆ D ∧ Convex ℝ B ∧
      ∀ y ∈ B, ∀ z ∈ B, between H P.Ω y z ⊆ D := by
  obtain ⟨r, hr, hd⟩ := Metric.mem_nhds_iff.mp hx
  have h : ∀ᶠ p in 𝓝 (x, x), P.C * (P.L p.2 - P.L p.1) + dist p.1 x < r := by
    apply ContinuousAt.eventually_lt <;> first | fun_prop | simpa
  obtain ⟨A, ha, C, hc, hh⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hx (inter_mem ha hc))
  refine ⟨_, ball_mem_nhds x hs, fun _ hy => (hsub hy).1, convex_ball .., ?_⟩
  intro y hy z hz w hw
  apply hd
  refine (dist_triangle w y x).trans_lt ((add_le_add_left ?_ _).trans_lt
    (hh (a := (y, z)) ⟨(hsub hy).2.1, (hsub hz).2.2⟩))
  rw [dist_comm]
  exact (P.dist_bound hw.1).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (P.mono hw.2) _) P.cpos.le)

/-- One successful vertical experiment. -/
public structure Trip (g : Lor N) (M : Set N) (o : OpenPartialHomeomorph N (V 4))
    (D : Set (V 4)) (v : V 4) (ε A : ℝ) (y z : V 4) (b : ℝ) (p : Tangent N) : Prop where
  live : g.Lives M p 1
  time : g.Time p
  fast : A * b ≤ speed g p
  stays : MapsTo (g.pos M p) (Icc 0 1) (o.source ∩ o ⁻¹' D)
  left : o p.base = y
  right : o (g.pos M p 1) = z
  tracks : Tracks v ε b (o ∘ g.pos M p)

section
variable [PathTheory] [GeoAPI] [NormalAPI] [PushAPI]

lemma journey (R : Lab g M o P)
    (hc : IsCompact U) (hu : U ⊆ P.Ω)
    {f : ℝ → V 4} (hm : MapsTo f (Icc 0 1) (o.target ∩ P.Ω))
    (hf : Fast H f (Icc 0 1) b) (hb : 0 < b)
    (ht : between H P.Ω (f 0) (f 1) ⊆ U) :
    ∃ p, g.Lives M p 1 ∧ g.Time p ∧ b ≤ speed g p ∧
      MapsTo (g.pos M p) (Icc 0 1) (o.source ∩ o ⁻¹' U) ∧
      o p.base = f 0 ∧ o (g.pos M p 1) = f 1 := by
  let W := o.source ∩ o ⁻¹' P.Ω
  have hw : W ⊆ M := inter_subset_left.trans R.sub
  have hg := R.reg.mono (o.isOpen_inter_preimage P.op) hw
  let q := o.symm ∘ f
  have hq : MapsTo q (Icc 0 1) W := by
    intro t h
    exact ⟨o.map_target (hm h).1, show o (o.symm (f t)) ∈ P.Ω by
      rw [o.right_inv (hm h).1]; exact (hm h).2⟩
  have h0 := left_mem_Icc.mpr (zero_le_one' ℝ)
  have h1 := right_mem_Icc.mpr (zero_le_one' ℝ)
  have ha : o (q 0) = f 0 := o.right_inv (hm h0).1
  have hd : o (q 1) = f 1 := o.right_inv (hm h1).1
  have hK := compact_between R.gh (hw (hq h0)) (hw (hq h1))
  have htrap := R.closed _ hK (fun _ h => h.1.right_mem) U hc hu
  have hsub : between g W (q 0) (q 1) ⊆ o.source ∩ o ⁻¹' U := by
    intro z hz
    have hm' : MapsTo o W P.Ω := fun _ h => h.2
    rw [← ha, ← hd] at ht
    exact ⟨hz.1.right_mem.1, ht
      ⟨R.iso.map_causal' inter_subset_left hm' hz.1, R.iso.map_causal' inter_subset_left hm' hz.2⟩⟩
  obtain ⟨p, hx, hy, hl, hp, hs⟩ := exists_fast hg (R.gh.strong.mono hw) zero_lt_one
    (hf.map (hm.mono_right inter_subset_left) R.inv) hq hb htrap
    (fun _ h => ⟨h.1.2, hu h.2⟩)
    (fun _ h => ⟨⟨⟨h.1.mono hw, h.2.mono hw⟩, (hsub h).1⟩, (hsub h).2⟩)
  rw [sub_zero, mul_one] at hs
  refine ⟨p, hl.mono hw, hp, hs, ?_, (congrArg o hx).trans ha, ?_⟩
  · have hc' : g.IsCausal p := (hg.good _ hl.base_mem).causal_of_time hp
    change p.base = q 0 at hx
    change g.pos W p 1 = q 1 at hy
    intro t h
    have hl' := hl.of_mem (mem_uIcc.mpr (.inl h))
    rw [hl'.pos_mono R.reg hw]
    rw [← hx, ← hy] at hsub
    exact hsub ⟨hl'.causal hg hc' h.1, hg.causal_pos hc' hl' hl h.2⟩
  · exact (congrArg o ((hl.pos_mono R.reg hw).trans hy)).trans hd

/-- Experiments at arbitrary accuracy. For sufficiently short vertical segments
in the interior part, a timelike geodesic almost vertically traverses the lab
(staying in a fixed compact coordinate region); lower bound on proper speed.

For existence, restrict the lab so the dissipation inequality is available;
cone-trap travel within a smaller lab, so the required diamond is confined
in a compact subset of the travel zone; then use the maximization argument. -/
public theorem Lab.box (R : Lab g M o P) (hx : x ∈ P.Ω) (hε : 0 < ε) :
    ∃ D, IsCompact D ∧ D ⊆ P.Ω ∧ ∃ B ∈ 𝓝 x, B ⊆ P.Ω ∧
      ∃ A > 0, ∀ y ∈ B, ∀ z ∈ B, ∀ b : ℝ, 0 < b → z - y = b • v →
        segment ℝ y z ⊆ o.target → ∃ p, Trip g M o D v ε A y z b p := by
  have hv := P.vert hx
  obtain ⟨δ, hd, A, ha, hl⟩ := dissipative P.good P.op hx hv hε
  obtain ⟨r, hr, hD⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (P.op.mem_nhds hx) hl)
  have hu := hD.trans inter_subset_left
  have hc := isCompact_closedBall x r
  obtain ⟨B, hb, hB, cv, ht⟩ := P.trap (closedBall_mem_nhds x hr)
  refine ⟨_, hc, hu, B, hb, hB.trans hu, A, ha, ?_⟩
  intro y hy z hz b hp he hm
  let f : ℝ → V 4 := AffineMap.lineMap y z
  have fm : MapsTo f (Icc 0 1) (segment ℝ y z) := by
    rw [segment_eq_image_lineMap]
    exact fun _ h => ⟨_, h, rfl⟩
  have fd := fm.mono_right ((cv.segment_subset hy hz).trans hB)
  have fy : f 0 = y := AffineMap.lineMap_apply_zero ..
  have fz : f 1 = z := AffineMap.lineMap_apply_one ..
  have hf : Fast H f (Icc 0 1) (A * b) := by
    have hvf (t) : vel (flat 4) f t = b • v :=
      (hasVelAt_flat_iff.mpr AffineMap.hasDerivAt_lineMap).vel.trans he
    refine ⟨fun t _ => (cdAt_iff_contDiffAt line (flat 4)).mpr
      (AffineMap.contDiff_lineMap ..).contDiffAt, ?_, ?_⟩
    · intro t h
      rw [hvf]
      have hw := hu (fd h)
      exact Cone.causal.smul ((P.good.good _ hw).causal_of_time (P.vert hw)) hp.le
    · intro t h
      rw [hvf, mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left (hD (fd h)).2.1 hp.le) (speed_smul hp.le).ge
  obtain ⟨p, live, time, fast, stays, left, right⟩ := journey R hc hu
    (fun _ h => ⟨hm (fm h), hu (fd h)⟩) hf (mul_pos ha hp) (by rw [fy, fz]; exact ht y hy z hz)
  rw [fy] at left
  rw [fz] at right
  have cp := (R.reg.good _ live.base_mem).causal_of_time time
  have fp : Fast g (g.pos M p) (Icc 0 1) (A * b) := by
    have h := live.uIcc_subset
    rw [uIcc_of_le zero_le_one] at h
    have h' := (fast_pos R.reg cp).mono h
    exact ⟨h'.cd, h'.causal, fun _ ht => fast.trans (h'.lower _ ht)⟩
  exact ⟨p, live, time, fast, stays, left, right, tracks hp
    (fp.map (stays.mono_right inter_subset_left) R.iso)
    (by rw [Function.comp_apply, right, Function.comp_apply, pos_zero, left,
      ← he, add_sub_cancel])
    hd (fun _ ht => (hD (stays ht).2).2.2) (clock_unit (P.good.good _ hx) hv)⟩

end

/-! ### Tempering -/

lemma Lab.close (R : Lab g M o P) {K} (hc : IsCompact K) (hk : K ⊆ M)
    (hx : x ∈ P.Ω) (h : x ∈ closure (o '' (K ∩ o.source))) : x ∈ o.target := by
  obtain ⟨D, hd, hm, hs⟩ := exists_compact_subset P.op hx
  have hcl := ((R.closed K hc hk D hd hs).image_of_continuousOn
    (o.continuousOn.mono (fun _ h => h.1.2))).isClosed
  have hf := (mem_closure_iff_frequently.mp h).and_eventually
    (mem_interior_iff_mem_nhds.mp hm)
  have hx' : x ∈ o '' (K ∩ o.source ∩ o ⁻¹' D) := by
    apply hcl.closure_subset
    rw [mem_closure_iff_frequently]
    refine hf.mono ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hd⟩
    exact ⟨z, ⟨hz, hd⟩, rfl⟩
  obtain ⟨_, hw, rfl⟩ := hx'
  exact o.map_source hw.1.2

lemma open_seg {f g : V 4 → V 4} (hf : Continuous f) (hg : Continuous g) (ho : IsOpen U) :
    IsOpen {x | segment ℝ (f x) (g x) ⊆ U} := by
  simp only [segment_eq_image_lineMap, image_subset_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (f y) (g y) t ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact (((hf.comp continuous_fst).lineMap (hg.comp continuous_fst) continuous_snd).tendsto
      (x, t)).eventually (ho.mem_nhds (hx ht))
  exact h

lemma close_seg {T : Set (V 4)} {f g : V 4 → V 4} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y ∈ U, segment ℝ (f y) (g y) ⊆ T) (hx : x ∈ closure U) :
    segment ℝ (f x) (g x) ⊆ closure T := by
  simp only [segment_eq_image_lineMap] at *
  rintro _ ⟨t, ht, rfl⟩
  have hsub : (fun y => AffineMap.lineMap (f y) (g y) t) '' U ⊆ T :=
    image_subset_iff.mpr fun y hy => h y hy ⟨t, ht, rfl⟩
  have hlim := mem_closure_image (hf.lineMap hg (continuous_const (y := t))).continuousAt hx
  exact closure_mono hsub hlim

lemma Lab.bend [PathCalc] (R : Lab g M o P) (hx : x ∈ P.Ω) (hy : y ∈ P.Ω)
    (hs : 0 < s) (h : dist (y - x) (s • v) ≤ s * P.r)
    (hm : segment ℝ x y ⊆ o.target) (hz : z ∈ segment ℝ x y) :
    g.Causal M (o.symm x) (o.symm z) ∧ g.Causal M (o.symm z) (o.symm y) := by
  have hΩ := P.cv.segment_subset hx hy
  rw [segment_eq_image_lineMap] at hΩ hm hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hf : H.CausalOn (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) := by
    refine .of_deriv (fun _ _ => AffineMap.hasDerivAt_lineMap.differentiableAt) ?_
    intro u hu
    have hw := hΩ ⟨u, hu, rfl⟩
    rw [AffineMap.hasDerivAt_lineMap.deriv]
    exact (P.good.good _ hw).causal_of_time (P.narrow_time hw hs h)
  have mm := mapsTo_iff_image_subset.mpr hm
  have h₁ := hf.causal_of_le mm ht.1 (Icc_subset_Icc le_rfl ht.2)
  have h₂ := hf.causal_of_le mm ht.2 (Icc_subset_Icc ht.1 le_rfl)
  rw [AffineMap.lineMap_apply_zero] at h₁
  rw [AffineMap.lineMap_apply_one] at h₂
  exact ⟨R.inv.map_causal h₁, R.inv.map_causal h₂⟩

/-- Tempering. Wiggle the midpoint of two consecutive vertical segments
of displacement `s • v`, both in the spacetime. The new point is still
in the spacetime. -/
public theorem Lab.temper [PathCalc] (R : Lab g M o P)
    (hx : x ∈ P.Ω) (hy : y ∈ P.Ω) (hw : w ∈ P.Ω) (hs : 0 < s)
    (h₁ : w - x = s • v) (h₂ : y - w = s • v)
    (hl : segment ℝ x w ⊆ o.target) (hr : segment ℝ w y ⊆ o.target)
    (hz : z ∈ P.Ω) (hd : dist z w < s * P.r) : z ∈ o.target := by
  let S := P.Ω ∩ ball w (s * P.r)
  let T := S ∩ ({m | segment ℝ x m ⊆ o.target} ∩ {m | segment ℝ m y ⊆ o.target})
  have cv : Convex ℝ S := P.cv.inter (convex_ball ..)
  have ho : IsOpen T :=
    (P.op.inter isOpen_ball).inter
      ((open_seg continuous_const continuous_id o.open_target).inter
        (open_seg continuous_id continuous_const o.open_target))
  have wt : w ∈ T := ⟨⟨hw, mem_ball_self (mul_pos hs P.rpos)⟩, hl, hr⟩
  have xt := hl (left_mem_segment ..)
  have yt := hr (right_mem_segment ..)
  let K := between g M (o.symm x) (o.symm y)
  have hc : IsCompact K := compact_between R.gh (R.inv.mapsTo xt) (R.inv.mapsTo yt)
  have hk : K ⊆ M := fun _ h => h.1.right_mem
  let D := o '' (K ∩ o.source)
  have hh (m) (hm : m ∈ T) : segment ℝ x m ⊆ D ∧ segment ℝ m y ⊆ D := by
    have he := (mem_ball.mp hm.1.2).le
    have L' : dist (m - x) (s • v) ≤ s * P.r := by rwa [← h₁, dist_sub_right]
    have B' : dist (y - m) (s • v) ≤ s * P.r := by rwa [← h₂, dist_sub_left]
    constructor
    · intro q hq
      have qt := hm.2.1 hq
      obtain ⟨ha, hb⟩ := R.bend hx hm.1.1 hs L' hm.2.1 hq
      have he := R.bend hm.1.1 hy hs B' hm.2.2 (left_mem_segment ..)
      exact ⟨_, ⟨⟨ha, hb.trans he.2⟩, o.map_target qt⟩, o.right_inv qt⟩
    · intro q hq
      have qt := hm.2.2 hq
      obtain ⟨ha, hb⟩ := R.bend hm.1.1 hy hs B' hm.2.2 hq
      have he := R.bend hx hm.1.1 hs L' hm.2.1 (right_mem_segment ..)
      exact ⟨_, ⟨⟨he.1.trans ha, hb⟩, o.map_target qt⟩, o.right_inv qt⟩
  suffices S ⊆ T from (this ⟨hz, hd⟩).2.1 (right_mem_segment ..)
  refine cv.isPreconnected.subset_of_closure_inter_subset ho ⟨w, wt.1, wt⟩ ?_
  rintro m ⟨hmc, hm⟩
  have hL : segment ℝ x m ⊆ closure D :=
    close_seg continuous_const continuous_id (fun q h => (hh q h).1) hmc
  have hR : segment ℝ m y ⊆ closure D :=
    close_seg continuous_id continuous_const (fun q h => (hh q h).2) hmc
  exact ⟨hm,
    fun _ h => R.close hc hk (P.cv.segment_subset hx hm.1 h) (hL h),
    fun _ h => R.close hc hk (P.cv.segment_subset hm.1 hy h) (hR h)⟩

end Box

/-! ## The continuous extension -/

variable {N X : Mfd 4} {g : Lor N} {G : Lor X} {P : Set N}
variable {i : OpenPartialHomeomorph N X} {e : OpenPartialHomeomorph X (V 4)}

local notation "M" => i.source
local notation "o" => i.trans e

variable {v x y z : V 4} {a b s t : ℝ}

/-- Standing assumptions. `caught` is our consequence of canonical end coverage. -/
public structure Scene (g : Lor N) (P : Set N) (G : Lor X)
    (i : OpenPartialHomeomorph N X) : Prop where
  reg : g.Regular 2 P
  strong : g.StronglyCausal P
  sub : i.source ⊆ P
  past : g.PastSet P i.source
  gh : g.GH i.source
  complete : g.PastComplete i.source
  good : G.GoodOn univ
  iso : g.LocalIso G 0 i.source i.target i
  caught : ∀ {p}, p.base ∈ i.source → g.Time p →
    ∀ K, IsCompact K → MapsTo (i ∘ g.pos i.source p) (g.life i.source p ∩ Ici 0) K →
      ∃ z ∈ P, Tendsto (g.pos i.source p) (upperEnd (g.life i.source p)) (𝓝 z)

public lemma iso_trans {Y : Mfd 4} {j : OpenPartialHomeomorph X Y} {J : Lor Y}
    (hi : g.LocalIso G 0 M i.target i) (hj : G.LocalIso J 0 j.source j.target j) :
    g.LocalIso J 0 (i.trans j).source (i.trans j).target (i.trans j) :=
  (hj.comp ((hi.restrict (i.trans j).open_source inter_subset_left).maps fun _ h => h.2)).maps
    (i.trans j).mapsTo

variable {Q : Patch (G.inChart e) v}

namespace Scene
variable (R : Scene g P G i)
include R

public lemma regM : g.Regular 2 M := R.reg.mono i.open_source R.sub

public lemma chart_iso (he : IsChart X 1 e) :
    g.LocalIso (G.inChart e) 0 (o).source (o).target (o) :=
  iso_trans R.iso (G.isoEmb_chart₁ he).toLocalIso

public lemma lab (he : IsChart X 1 e) (hq : Q.Ω ⊆ e.target) : Lab g M (o) Q where
  reg := R.regM
  gh := R.gh
  sub := inter_subset_left
  iso := R.chart_iso he
  closed := by
    intro K hc hk D hd hs
    have hu := hs.trans hq
    have hcl := (i.continuousOn.mono hk).preimage_isClosed_of_isClosed hc.isClosed
      (hd.image_of_continuousOn (e.symm.continuousOn.mono hu)).isClosed
    convert hc.of_isClosed_subset hcl inter_subset_left using 1
    ext m
    constructor
    · rintro ⟨⟨hm, ho⟩, hd⟩
      exact ⟨hm, _, hd, e.left_inv ho.2⟩
    · rintro ⟨hm, z, hz, he⟩
      have hx : i m ∈ e.source := he ▸ e.map_target (hu hz)
      refine ⟨⟨hm, hk hm, hx⟩, show e (i m) ∈ D from ?_⟩
      rwa [← he, e.right_inv (hu hz)]

section
variable [PathTheory]

public lemma past_closed {x y : N} (h : g.Chron P x y) (hy : y ∈ closure M) : x ∈ M := by
  obtain ⟨z, hz, hh⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (h.eventually_right R.reg.toGoodOn R.reg.isOpen)).exists
  exact R.past (hh.causal R.reg.toGoodOn) hz

/-- A finite timelike geodesic obtained by limiting from the interior,
confined to a fixed compact set on the external side, cannot die
prematurely on the canonical side. -/
lemma reach [GeoAPI] {K} (hc : IsCompact K) {p} (hp : g.Time p) (hm : p.base ∈ M) (hb : 0 ≤ b)
    (h : ∀ s ∈ Ico 0 b, g.Lives P p s →
      g.pos P p s ∈ closure M ∧ (g.pos P p s ∈ M → i (g.pos P p s) ∈ K)) :
    g.Lives P p b := by
  by_contra hn
  have lt (t) (ht : g.Lives P p t) : t < b :=
    lt_of_not_ge fun h => hn (ht.of_mem (mem_uIcc.mpr (.inl ⟨hb, h⟩)))
  have inM (t) (ht : g.Lives P p t) (ht0 : 0 ≤ t) : g.pos P p t ∈ M := by
    obtain ⟨s, hs, hts⟩ : ∃ s, g.Lives P p s ∧ t < s :=
      ((ht.eventually_time R.reg).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := Ioi t))).exists
    exact R.past_closed (R.reg.chron_pos hp ht hs hts) (h _ ⟨ht0.trans hts.le, lt s hs⟩ hs).1
  have hg := R.regM.good _ hm
  have he : g.life M p = g.life P p := by
    refine Subset.antisymm (fun _ ht => Lives.mono ht R.sub) ?_
    intro t ht
    rcases le_total t 0 with ht0 | ht0
    · exact R.complete _ hm (hg.causal_of_time hp) ht0
    · exact Lives.restrict ht R.reg fun _ hs => inM _ (Lives.of_mem ht hs)
        (by rw [uIcc_of_le ht0] at hs; exact hs.1)
  have hstay : MapsTo (i ∘ g.pos M p) (g.life M p ∩ Ici 0) K := by
    rintro t ⟨ht, ht0⟩
    rw [Function.comp_apply, ← Lives.pos_mono ht R.reg R.sub]
    rw [he] at ht
    exact (h _ ⟨ht0, lt t ht⟩ ht).2 (inM _ ht ht0)
  obtain ⟨z, hz, tz⟩ := R.caught hm hp K hc hstay
  exact R.reg.no_endpoint (R.sub hm) (hg.ne_zero hp) (.inl (congrArg _ he)) hz
    (tz.congr' ((upperEnd_mem _).mono fun _ ht => (Lives.pos_mono ht R.reg R.sub).symm))

end
end Scene

public lemma member {p} (h : g.Lives M p 1) (ht : t ∈ Icc (0:ℝ) 1) : g.Lives M p t :=
  h.of_mem (mem_uIcc.mpr (.inl ht))

/-- If a state somewhere on the journey converges to a timelike state in M,
the endpoints converge (initial end in M by past completeness; final end in
P by `reach`). -/
lemma Scene.endpoints [PathTheory] [GeoAPI] (R : Scene g P G i)
    {ι : Type} {L : Filter ι} [L.NeBot] {p : ι → Tangent N} {u : ι → ℝ}
    {K} (hc : IsCompact K)
    (h : ∀ᶠ j in L, g.Lives M (p j) 1 ∧ u j ∈ Icc 0 1 ∧
      MapsTo (i ∘ g.pos M (p j)) (Icc 0 1) K)
    (tu : Tendsto u L (𝓝 s))
    {q} (tq : Tendsto (fun j => g.flow M (p j) (u j)) L (𝓝 q))
    (hp : g.Time q) (hm : q.base ∈ M) :
    (∃ m ∈ M, Tendsto (fun j => g.pos M (p j) 0) L (𝓝 m)) ∧
    (∃ n ∈ P, Tendsto (fun j => g.pos M (p j) 1) L (𝓝 n)) := by
  have hs := isClosed_Icc.mem_of_tendsto tu (h.mono fun _ h => h.2.1)
  have lim (a) (ha : g.Lives P q a) (t) (ht : t ∈ Icc (0 : ℝ) 1) (he : a = t - s) :
      Tendsto (fun j => g.pos M (p j) t) L (𝓝 (g.pos P q a)) := by
    subst a
    refine ((ha.continuousAt_pos R.reg).tendsto.comp (tq.prodMk_nhds (tu.const_sub t))).congr' ?_
    filter_upwards [h] with j hj
    have h1 := member hj.1 hj.2.1
    have h2 := member hj.1 ht
    exact ((h1.sub R.regM h2).pos_mono R.reg R.sub).trans
      (congrArg Tangent.base (h1.flow_sub R.regM h2))
  constructor
  · have hl : g.Lives M q (0 - s) :=
      R.complete _ hm ((R.regM.good _ hm).causal_of_time hp) (sub_nonpos.mpr hs.1)
    exact ⟨_, (hl.pos_mono R.reg R.sub).symm ▸ hl.pos_mem,
      lim _ (hl.mono R.sub) _ (left_mem_Icc.mpr zero_le_one) rfl⟩
  · have hl : g.Lives P q (1 - s) := by
      apply R.reach hc hp hm (sub_nonneg.mpr hs.2)
      intro a ha hq
      have ht : a + s ∈ Icc (0 : ℝ) 1 :=
        ⟨add_nonneg ha.1 hs.1, le_sub_iff_add_le.mp ha.2.le⟩
      have hh := lim _ hq _ ht (add_sub_cancel_right ..).symm
      exact ⟨isClosed_closure.mem_of_tendsto hh
        (h.mono fun _ hj => subset_closure (member hj.1 ht).pos_mem),
        fun hm => hc.isClosed.mem_of_tendsto ((i.continuousAt hm).tendsto.comp hh)
          (h.mono fun _ hj => hj.2.2 ht)⟩
    exact ⟨_, hl.pos_mem, lim _ hl _ (right_mem_Icc.mpr zero_le_one) rfl⟩

section
variable {ι : Type} {L : Ultrafilter ι}

public lemma coord_cluster {f : OpenPartialHomeomorph N (V 4)} {p : ι → Tangent N}
    {c : ι → V 4} {r : ι → ℝ}
    (hf : IsChart N 1 f) (hx : x ∈ f.target)
    (hp : Tendsto (fun j => f (p j).base) L (𝓝 x))
    (tc : Tendsto c L (𝓝 v)) (tr : Tendsto r L (𝓝 a))
    (h : ∀ᶠ j in L, (p j).base ∈ f.source ∧ dist (Tangent.coord N f (p j)) (c j) ≤ r j) :
    ∃ q, q.base ∈ f.source ∧ Tendsto p L (𝓝 q) := by
  have hK : ∀ᶠ j in L, Tangent.coord N f (p j) ∈ closedBall v (a + 1) := by
    filter_upwards [h, (tr.add (tc.dist (tendsto_const_nhds (x := v)))).eventually
      (ge_mem_nhds (a := a + 1) (by simp))] with j hj hd
    exact (dist_triangle _ (c j) v).trans ((add_le_add_left hj.2 _).trans hd)
  obtain ⟨w, -, tw⟩ := compact_lim (isCompact_closedBall ..) hK
  have hm := f.map_target hx
  refine ⟨⟨_, jac (flat 4) N f.symm (f (f.symm x)) *ᵥ w⟩, hm,
    (Tangent.tendsto_iff_chart hf hm).mpr ⟨?_, ?_⟩⟩
  · exact ((f.continuousAt_symm hx).tendsto.comp hp).congr' (h.mono fun _ hj => f.left_inv hj.1)
  · change Tendsto _ _ (𝓝 (jac N (flat 4) f (f.symm x) *ᵥ _ *ᵥ w))
    rw [Matrix.mulVec_mulVec, hf.jac_right_inv hm, Matrix.one_mulVec]
    exact tw

/-- Limit of vertical experiments. The hypothesis `temper` guarantees the
midpoint limit is still interior. -/
lemma Scene.limit_trips [PathTheory] [GeoAPI] (R : Scene g P G i) (he : IsChart X 1 e)
    {D} (hc : IsCompact D) (hs : D ⊆ e.target)
    {ε A} (ha : 0 < A) (hb : 0 < b)
    {Y Z : ι → V 4} (ty : Tendsto Y L (𝓝 y)) {d : ι → ℝ} (td : Tendsto d L (𝓝 b))
    (h : ∀ᶠ j in L, ∃ p, Trip g M (o) D v ε A (Y j) (Z j) (d j) p)
    (temper : ∀ s ∈ Icc (1/3 : ℝ) (2/3), ∀ x ∈ D,
      dist x (y + s • b • v) ≤ ε * b → x ∈ (o).target) :
    y ∈ (o).target ∧ ∃ n ∈ P, Tendsto ((o).symm ∘ Z) L (𝓝 n) := by
  obtain ⟨p, hp⟩ := eventually_exists_iff_exists_fn.mp h
  let f := fun j => (o) ∘ g.pos M (p j)
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ᶠ j in L, u j ∈ Icc (1/3) (2/3) ∧
      dist (vel (flat 4) (f j) (u j)) (d j • v) ≤ 3 * (ε * d j) :=
    eventually_exists_iff_exists_fn.mp (hp.mono fun _ h => h.tracks.2)
  let m := fun j => g.flow M (p j) (u j)
  obtain ⟨s, hs', ts⟩ := compact_lim isCompact_Icc (hu.mono fun _ h => h.1)
  have hx : ∀ᶠ j in L, (o) (m j).base ∈ D :=
    (hp.and hu).mono fun _ h => (h.1.stays (mid_sub h.2.1)).2
  obtain ⟨x, xd, tx⟩ := compact_lim hc hx
  have tv := td.smul (tendsto_const_nhds (x := v))
  have xt : x ∈ (o).target := by
    refine temper s hs' x xd
      (le_of_tendsto_of_tendsto (tx.dist (ty.add (ts.smul tv))) (td.const_mul ε) ?_)
    filter_upwards [hp, hu] with j hj hu
    have h := hj.tracks.1 _ (mid_sub hu.1)
    rwa [Function.comp_apply, Function.comp_apply, pos_zero, hj.left] at h
  have hi := R.chart_iso he
  have hf : IsChart N 1 (o) := ⟨hi.cd, hi.symm.cd⟩
  obtain ⟨q, hq, tq⟩ := coord_cluster hf xt tx tv ((td.const_mul ε).const_mul 3) (by
    filter_upwards [hp, hu] with j hj hu
    have hs := (hj.stays (mid_sub hu.1)).1
    have hl := member hj.live (mid_sub hu.1)
    have hv : vel (flat 4) (f j) (u j) = Tangent.coord N (o) (m j) :=
      (((hi.cdAt_one hs).hasJacAt le_rfl).comp_hasVelAt _ (hl.hasVelAt_pos R.regM)).vel
    exact ⟨hs, by rw [← hv]; exact hu.2⟩)
  have hm : q.base ∈ M := hq.1
  have ht : g.Time q := by
    apply (R.regM.good _ hm).time_of_causal
    · refine causal_limit R.regM.toGoodOn i.open_source tq hm ?_
      filter_upwards [hp, hu] with j hj hu
      exact (member hj.live (mid_sub hu.1)).isCausal R.regM
        ((R.regM.good _ hj.live.base_mem).causal_of_time hj.time)
    · have hcont : ContinuousAt (speed g) q :=
        (continuousOn_speed R.regM.toGoodOn).continuousAt
          ((i.open_source.preimage Tangent.continuous_base).mem_nhds hm)
      refine speed_pos.mp ((mul_pos ha hb).trans_le
        (le_of_tendsto_of_tendsto (td.const_mul A) (hcont.tendsto.comp tq) ?_))
      filter_upwards [hp, hu] with j hj hu
      exact hj.fast.trans (speed_flow R.regM (member hj.live (mid_sub hu.1))).ge
  have map (m) (hx : m ∈ (o).source) : e.symm ((o) m) = i m := e.left_inv hx.2
  obtain ⟨⟨m₀, hm₀, tm⟩, n, hn, tn⟩ := R.endpoints
    (hc.image_of_continuousOn (e.symm.continuousOn.mono hs)) (by
      filter_upwards [hp, hu] with j hj hu
      exact ⟨hj.live, mid_sub hu.1, fun _ ht =>
        ⟨_, (hj.stays ht).2, map _ (hj.stays ht).1⟩⟩) ts tq ht hm
  constructor
  · have left : ∀ᶠ j in L, Y j ∈ D ∧ e.symm (Y j) = i (g.pos M (p j) 0) := by
      filter_upwards [hp] with j hj
      have h := hj.stays (left_mem_Icc.mpr zero_le_one)
      rw [pos_zero] at h
      rw [← hj.left, pos_zero]
      exact ⟨h.2, map _ h.1⟩
    have hy := hs (hc.isClosed.mem_of_tendsto ty (left.mono fun _ h => h.1))
    have hy' := tendsto_nhds_unique_of_eventuallyEq
      ((e.continuousAt_symm hy).tendsto.comp ty) ((i.continuousAt hm₀).tendsto.comp tm)
      (left.mono fun _ h => h.2)
    have : e.symm y ∈ i.target := hy'.symm ▸ i.map_source hm₀
    exact ⟨hy, this⟩
  · refine ⟨n, hn, tn.congr' ?_⟩
    filter_upwards [hp] with j hj
    rw [Function.comp_apply, ← hj.right, (o).left_inv
      (hj.stays (right_mem_Icc.mpr zero_le_one)).1]

end

/-! ### Endpoint lemma -/

@[expose] public def Vertical (v : V 4) (f : ℝ → V 4) :=
  ∀ a b, f b - f a = (b - a) • v

public lemma vertical (x v : V 4) : Vertical v (fun t => x + t • v) :=
  fun _ _ => by rw [add_sub_add_left_eq_sub, sub_smul]

namespace Vertical
variable {f : ℝ → V 4} (hf : Vertical v f)
include hf

public lemma continuous : Continuous f :=
  ((continuous_id.sub continuous_const).smul continuous_const |>.add continuous_const).congr
    (fun t => (sub_eq_iff_eq_add.mp (hf 0 t)).symm)

public lemma add (a t : ℝ) : f (a + t) = f a + t • v := by
  rw [add_comm (f a), ← sub_eq_iff_eq_add, hf, add_sub_cancel_left]

public lemma seg (hab : a ≤ b) : segment ℝ (f a) (f b) = f '' Icc a b := by
  rw [← segment_eq_Icc hab, segment_eq_image_lineMap, segment_eq_image_lineMap, ← image_comp]
  congr 1
  funext t
  rw [Function.comp_apply, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
    hf, add_comm _ a, hf.add, smul_eq_mul, mul_smul, add_comm]

variable {H : Lor (flat 4)} {B : Patch H v}

public lemma chron [PathCalc] {U} (hab : a < b)
    (hs : U ⊆ B.Ω) (hm : MapsTo f (Icc a b) U) :
    H.Chron U (f a) (f b) := by
  refine .of_segment ((hf.seg hab.le).symm ▸ image_subset_iff.mpr hm) ?_
  rw [hf.seg hab.le, hf]
  intro z hz
  have hx := hs (image_subset_iff.mpr hm hz)
  exact (B.good.good _ hx).time_smul (sub_pos.mpr hab) (B.vert hx)

lemma temper [PathCalc] (R : Lab g M (o) B)
    (hab : a < b) (hm : MapsTo f (Ioo a b) (B.Ω ∩ (o).target))
    (hs : s ∈ Icc (1/3) (2/3)) (hx : x ∈ B.Ω)
    (hd : dist x (f a + s • (b - a) • v) ≤ (B.r / 8) * (b - a)) :
    x ∈ (o).target := by
  let m := a + s * (b - a)
  let h := (b - a) / 4
  have hp := sub_pos.mpr hab
  have hh := div_pos hp (by norm_num : (0:ℝ) < 4)
  have hl : a < m - h := by
    dsimp [m, h]
    linarith only [mul_le_mul_of_nonneg_right hs.1 hp.le, hp]
  have hr : m + h < b := by
    dsimp [m, h]
    linarith only [mul_le_mul_of_nonneg_right hs.2 hp.le, hp]
  have ml : m - h ≤ m := sub_le_self _ hh.le
  have mr : m ≤ m + h := le_add_of_nonneg_right hh.le
  have am := hl.trans_le ml
  have mb := mr.trans_lt hr
  have seg' {u v} (huv : u ≤ v) (hu : a < u) (hv : v < b) :
      segment ℝ (f u) (f v) ⊆ (o).target := by
    rw [hf.seg huv, image_subset_iff]
    exact fun _ ht => (hm ⟨hu.trans_le ht.1, ht.2.trans_lt hv⟩).2
  refine R.temper (hm ⟨hl, ml.trans_lt mb⟩).1 (hm ⟨am.trans_le mr, hr⟩).1
    (hm ⟨am, mb⟩).1 (show 0 < h from hh) (by rw [hf, sub_sub_cancel]) (by rw [hf, add_sub_cancel_left])
    (seg' ml hl mb) (seg' mr am hr) hx ?_
  rw [show f m = _ from hf.add _ _, mul_smul]
  refine hd.trans_lt ?_
  unfold h
  linarith only [mul_pos B.rpos hp]

end Vertical

lemma strong_limit {f : ℝ → N} (hs : g.StronglyCausal P)
    (hab : a < b) (hf : ∀ s t, a < s → s < t → t < b → g.Causal P (f s) (f t))
    {n} (hn : n ∈ P) {ι : Type} {L : Filter ι} [L.NeBot] {B : ι → ℝ}
    (tb : Tendsto B L (𝓝[<] b)) (tn : Tendsto (f ∘ B) L (𝓝 n)) :
    Tendsto f (𝓝[<] b) (𝓝 n) := by
  intro U hu
  change f ⁻¹' U ∈ 𝓝[<] b
  obtain ⟨W, hw, h⟩ := hs hn U hu
  have often {s} (hs : s < b) := ((tb.eventually (Ioo_mem_nhdsLT hs)).and (tn.eventually hw)).exists
  obtain ⟨j, ⟨ha, hb⟩, hj⟩ := often hab
  filter_upwards [Ioo_mem_nhdsLT hb] with t ht
  obtain ⟨k, ⟨htk, hkb⟩, hk⟩ := often ht.2
  exact h hj hk (hf _ _ ha ht.1 ht.2) (hf _ _ (ha.trans ht.1) htk hkb)

namespace Scene
variable (R : Scene g P G i)
include R

variable [PathTheory] [GeoAPI] [NormalAPI] [PushAPI]
variable {f : ℝ → V 4}

/-- Vertical endpoint lemma. Shrink the segment from both ends, perform
experiments and take a limit. -/
public lemma vertical_ends (he : IsChart X 1 e) (hx : x ∈ e.target)
    (hv : (G.inChart e).time x v) :
    ∃ W ∈ 𝓝 x, ∀ {a b} {f : ℝ → V 4}, Vertical v f → a < b →
      MapsTo f (Ioo a b) (W ∩ (o).target) →
      f a ∈ (o).target ∧ ∃ n ∈ P, Tendsto ((o).symm ∘ f) (𝓝[<] b) (𝓝 n) := by
  have hg := R.good.inChart he Subset.rfl (mapsTo_univ ..)
  obtain ⟨Q, hx', hq⟩ := patch hg e.open_target hx hv
  have lab := R.lab he hq
  obtain ⟨D, hc, hd, W, hw, hw', A, ha, box⟩ :=
    lab.box hx' (div_pos Q.rpos (by norm_num : (0:ℝ) < 8))
  refine ⟨W, hw, ?_⟩
  intro a b f hf hab hm
  have hm' : MapsTo f (Ioo a b) (Q.Ω ∩ (o).target) :=
    fun _ ht => ⟨hw' (hm ht).1, (hm ht).2⟩
  let μ := 𝓝[>] a ×ˢ 𝓝[<] b
  let L := Ultrafilter.of μ
  have tl : Tendsto id L μ := tendsto_id'.mpr (Ultrafilter.of_le _)
  have ta : Tendsto Prod.fst (L : Filter (ℝ × ℝ)) (𝓝 a) := tl.fst.mono_right nhdsWithin_le_nhds
  have tb : Tendsto Prod.snd (L : Filter (ℝ × ℝ)) (𝓝 b) := tl.snd.mono_right nhdsWithin_le_nhds
  have trip : ∀ᶠ (j : ℝ × ℝ) in L, ∃ p, Trip g M (o) D v (Q.r / 8) A (f j.1) (f j.2) (j.2 - j.1) p := by
    filter_upwards [tl.fst.eventually (Ioo_mem_nhdsGT hab), tl.snd.eventually (Ioo_mem_nhdsLT hab),
      ta.eventually_lt tb hab] with j hs ht h
    simp only [id_eq] at hs ht
    apply box _ (hm hs).1 _ (hm ht).1 _ (sub_pos.mpr h) (hf _ _)
    rw [hf.seg h.le, image_subset_iff]
    exact fun _ hj => (hm ⟨hs.1.trans_le hj.1, hj.2.trans_lt ht.2⟩).2
  obtain ⟨hl, n, hn, tn⟩ := R.limit_trips he hc (hd.trans hq) ha (sub_pos.mpr hab)
    ((hf.continuous.tendsto a).comp ta) (tb.sub ta) trip
    (fun _ hs _ hx => hf.temper lab hab hm' hs (hd hx))
  refine ⟨hl, n, hn, strong_limit R.strong hab ?_ hn tl.snd tn⟩
  intro s t hs h ht
  have ch : (G.inChart e).Chron (Q.Ω ∩ (o).target) (f s) (f t) :=
    hf.chron h (B := Q) inter_subset_left fun _ hu => hm' ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩
  exact ((lab.inv.map_chron (ch.mono inter_subset_right)).mono R.sub).causal R.reg.toGoodOn

lemma vertical_back (he : IsChart X 1 e) (hf : Vertical v f) (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, f s ∈ e.target ∧ (G.inChart e).time (f s) v)
    (hb : f b ∈ (o).target) : f a ∈ (o).target := by
  by_contra hn
  obtain ⟨t, ⟨ht, hn⟩, hmax⟩ := (isCompact_Icc.inter_right
    ((o).open_target.isClosed_compl.preimage hf.continuous)).exists_isMaxOn
      ⟨a, left_mem_Icc.mpr hab, hn⟩ continuousOn_id
  change f t ∉ (o).target at hn
  have htb := lt_of_le_of_ne ht.2 (ne_of_apply_ne f (Ne.symm (ne_of_mem_of_not_mem hb hn)))
  obtain ⟨W, hw, hs⟩ := R.vertical_ends he (h _ ht).1 (h _ ht).2
  obtain ⟨u, hu, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (inter_mem (mem_nhdsWithin_of_mem_nhds ((hf.continuous.tendsto t) hw)) (Ioo_mem_nhdsGT htb))
  refine hn (hs hf (show t < u from hu) ?_).1
  intro s hs'
  have hs := hh hs'
  exact ⟨hs.1, of_not_not fun hn => hs'.1.not_ge
    (hmax ⟨⟨ht.1.trans hs'.1.le, hs.2.2.le⟩, hn⟩)⟩

lemma local_back (he : IsChart X 1 e) (hq : Q.Ω ⊆ e.target)
    {u w : X} (hu : u ∈ e.source ∩ e ⁻¹' Q.Ω) (hw : w ∈ e.source ∩ e ⁻¹' Q.Ω)
    {c : ℝ} (hc : 0 < c) (hd : c • (e w - e u) ∈ closedBall v Q.r) (hw' : w ∈ i.target) :
    u ∈ i.target := by
  let f := fun t : ℝ => e u + t • (e w - e u)
  have h (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      f t ∈ e.target ∧ (G.inChart e).time (f t) (e w - e u) := by
    have hm := Q.cv.add_smul_sub_mem (x := e u) (y := e w) hu.2 hw.2 ht
    refine ⟨hq hm, ?_⟩
    simpa only [inv_smul_smul₀ hc.ne'] using
      (Q.good.good _ hm).time_smul (inv_pos.mpr hc) (Q.narrow _ hm _ hd)
  have hf : f 1 ∈ (o).target := by
    dsimp [f]
    rw [one_smul, add_sub_cancel]
    exact ⟨hq hw.2, show e.symm (e w) ∈ i.target from (e.left_inv hw.1).symm ▸ hw'⟩
  have he' : e.symm (f 0) ∈ i.target :=
    (R.vertical_back he (vertical _ _) zero_le_one h hf).2
  simpa [f, e.left_inv hu.1] using he'

lemma chron_back {u w : X} (h : G.Chron univ u w) : w ∈ i.target → u ∈ i.target := by
  refine h.of_chords (fun u w => w ∈ i.target → u ∈ i.target) (fun h h' hx => h (h' hx)) ?_
  intro x _ v hv
  have he := X.isChart x
  have hx := X.mem x
  have ht : (G.inChart (X.chart x)).time (X.chart x x) v := by
    rwa [Lor.time, G.inChart_chart_cone]
  obtain ⟨Q, hm, hq⟩ := patch (R.good.inChart he Subset.rfl (mapsTo_univ ..))
    (X.chart x).open_target ((X.chart x).map_source hx) ht
  refine ⟨_, closedBall_mem_nhds v Q.rpos, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (((X.chart x).isOpen_inter_preimage Q.op).mem_nhds ⟨hx, hm⟩)] with y hy c hc
  exact ⟨fun hp => R.local_back he hq ⟨hx, hm⟩ hy hp hc,
    fun hn => R.local_back he hq hy ⟨hx, hm⟩ (neg_pos.mpr hn)
      (by rwa [neg_smul, ← smul_neg, neg_sub])⟩

/-- Chronological past of the closure is interior. -/
public theorem past_target {u w : X} (h : G.Chron univ u w) (hw : w ∈ closure i.target) :
    u ∈ i.target := by
  obtain ⟨_, hz, hh⟩ := ((mem_closure_iff_frequently.mp hw).and_eventually
    (h.eventually_right R.good isOpen_univ)).exists
  exact R.chron_back hh hz

public lemma past_chart (he : IsChart X 1 e) (hq : Q.Ω ⊆ e.target)
    (h : (G.inChart e).Chron Q.Ω x y) (hy : e.symm y ∈ closure i.target) :
    x ∈ (o).target :=
  ⟨hq h.left_mem, R.past_target (h.of_inChart he hq (mapsTo_univ ..)) hy⟩

public lemma past_in (he : IsChart X 1 e) (hq : Q.Ω ⊆ e.target)
    (h : (G.inChart e).Chron Q.Ω x y) (hy : y ∈ (o).target) : x ∈ (o).target :=
  R.past_chart he hq h (subset_closure hy.2)

public lemma internal (he : IsChart X 1 e) (hq : Q.Ω ⊆ e.target)
    (h : (G.inChart e).Chron Q.Ω x y) (hy : y ∈ (o).target) :
    g.Causal M ((o).symm x) ((o).symm y) := by
  suffices (G.inChart e).Chron (o).target x y from
    ((R.lab he hq).inv.map_chron this).causal R.regM.toGoodOn
  obtain ⟨p, hp, hm, rfl, rfl⟩ := h
  refine ⟨p, hp, ?_, rfl, rfl⟩
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · exact R.past_in he hq (hp.chron_of_lt hm h (Icc_subset_Icc ht.1 le_rfl)) hy
  · exact hy

/-- The central vertical to any point of the closure. -/
public theorem central (he : IsChart X 1 e) (hq : Q.Ω ⊆ e.target)
    (hx : x ∈ Q.Ω) (hw : e.symm x ∈ closure i.target) :
    (∀ᶠ t in 𝓝[<] (0 : ℝ), x + t • v ∈ (o).target) ∧
      ∃ n ∈ P, Tendsto (fun t : ℝ => (o).symm (x + t • v)) (𝓝[<] 0) (𝓝 n) := by
  obtain ⟨W, hW, hh⟩ := R.vertical_ends he (hq hx) (Q.vert hx)
  let f := fun t : ℝ => x + t • v
  have hf : Vertical v f := vertical _ _
  have h0 : f 0 = x := by simp [f]
  have ht : Tendsto f (𝓝[≤] (0 : ℝ)) (𝓝 x) :=
    h0 ▸ hf.continuous.continuousAt.continuousWithinAt
  obtain ⟨a, ha, hm⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (ht (inter_mem hW (Q.op.mem_nhds hx)))
  have hv : MapsTo f (Ioo a 0) (W ∩ (o).target) := by
    intro t ht
    refine ⟨(hm (Ioo_subset_Icc_self ht)).1, R.past_chart he hq ?_ hw⟩
    rw [← h0]
    exact hf.chron ht.2 (B := Q) Subset.rfl fun _ hs => (hm ⟨ht.1.le.trans hs.1, hs.2⟩).2
  exact ⟨mem_of_superset (Ioo_mem_nhdsLT ha) (fun _ ht => (hv ht).2), (hh hf ha hv).2⟩

end Scene

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize
