module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Poly

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

variable {ι E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (Q : ι → E →L[ℝ] F)

/-! ## Collision projections and bodies -/

private def Supported (g : E → ℝ) :=
  ∀ x, ∃ a, ⟪a, x⟫ = g x ∧ ∀ y, ⟪a, y⟫ ≤ g y

private lemma Supported.smul {g : E → ℝ} (h : Supported g) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    g (t • x) = t * g x := by
  apply le_antisymm
  · obtain ⟨a, he, ha⟩ := h (t • x)
    rw [← he, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (ha x) ht
  · obtain ⟨a, he, ha⟩ := h x
    rw [← he, ← real_inner_smul_right]
    exact ha _

private lemma Supported.convex {g : E → ℝ} (h : Supported g) : ConvexOn ℝ univ g :=
  ⟨convex_univ, by
    intro x _ y _ s t hs ht _
    obtain ⟨a, he, ha⟩ := h (s • x + t • y)
    rw [← he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha x) hs)
      (mul_le_mul_of_nonneg_left (ha y) ht)⟩

private lemma Supported.lipschitz {g : E → ℝ} (h : Supported g) {K : ℝ≥0}
    (hu : ∀ x, g x ≤ K * ‖x‖) : LipschitzWith K g :=
  .of_le_add_mul _ fun x y => by
    obtain ⟨a, he, ha⟩ := h x
    rw [← he, dist_eq_norm]
    exact (show ⟪a, x⟫ = _ by rw [← inner_add_right, add_sub_cancel]).trans_le
      (add_le_add (ha y) ((ha _).trans (hu _)))

def plane (s : Set ι) : Submodule ℝ E := ⨅ i ∈ s, (Q i).ker

lemma mem_plane {s : Set ι} {x : E} : x ∈ plane Q s ↔ ∀ i ∈ s, Q i x = 0 := by
  simp only [plane, Submodule.mem_iInf]
  rfl

section Bodies

variable [FiniteDimensional ℝ E]

/-- Projection onto an intersection of collision planes.
The projection `proj Q univ` reads the free component. -/
def proj (s : Set ι) : E →L[ℝ] E := (plane Q s).starProjection

lemma proj_ker (s : Set ι) (x : E) : ∀ i ∈ s, Q i (proj Q s x) = 0 :=
  (mem_plane Q).mp ((plane Q s).starProjection_apply_mem x)

lemma proj_eq (s : Set ι) {x : E} (h : ∀ i ∈ s, Q i x = 0) : proj Q s x = x :=
  Submodule.starProjection_eq_self_iff.mpr ((mem_plane Q).mpr h)

lemma proj_inner (s : Set ι) (x y : E) : ⟪proj Q s x, y⟫ = ⟪x, proj Q s y⟫ :=
  (plane Q s).inner_starProjection_left_eq_right x y

lemma norm_proj_le (s : Set ι) (x : E) : ‖proj Q s x‖ ≤ ‖x‖ :=
  (plane Q s).norm_starProjection_apply_le x

lemma proj_norm (s : Set ι) : ‖proj Q s‖ ≤ 1 := (plane Q s).starProjection_norm_le

lemma proj_proj {s t : Set ι} (hst : s ⊆ t) (x : E) :
    proj Q t (proj Q s x) = proj Q t x := by
  have h : plane Q t ≤ plane Q s := fun _ hy =>
    (mem_plane Q).mpr fun i hi => (mem_plane Q).mp hy i (hst hi)
  exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) x

/-- A compact convex neighborhood of zero, stable under all collision projections. -/
structure Body where
  K : Set E
  isCompact : IsCompact K
  convex : Convex ℝ K
  nhds : K ∈ 𝓝 (0 : E)
  invariant (s : Set ι) : MapsTo (proj Q s) K K

namespace Body

variable {Q} (B : Body Q)

/-- Support function. -/
def g (x : E) : ℝ := sSup ((fun a => ⟪a, x⟫) '' B.K)

lemma zero_mem : (0 : E) ∈ B.K := mem_of_mem_nhds B.nhds

lemma support (x : E) : ∃ a ∈ B.K, ⟪a, x⟫ = B.g x :=
  (B.isCompact.image (continuous_id'.inner continuous_const)).sSup_mem
    (Nonempty.image _ ⟨0, B.zero_mem⟩)

lemma le {a : E} (ha : a ∈ B.K) (x : E) : ⟪a, x⟫ ≤ B.g x :=
  le_csSup (B.isCompact.image (continuous_id'.inner continuous_const)).bddAbove ⟨_, ha, rfl⟩

lemma nonneg (x : E) : 0 ≤ B.g x := by
  simpa only [inner_zero_left] using B.le B.zero_mem x

private lemma supported : Supported B.g := fun x => by
  obtain ⟨a, ha, he⟩ := B.support x
  exact ⟨a, he, B.le ha⟩

lemma convexOn : ConvexOn ℝ univ B.g := B.supported.convex

lemma smul {t : ℝ} (ht : 0 ≤ t) (x : E) : B.g (t • x) = t * B.g x :=
  B.supported.smul ht x

lemma zero : B.g 0 = 0 := by simpa only [zero_smul, zero_mul] using B.smul le_rfl 0

lemma lipschitz : ∃ K, LipschitzWith K B.g := by
  obtain ⟨a, _, ha⟩ := B.isCompact.exists_isMaxOn ⟨0, B.zero_mem⟩ continuous_norm.continuousOn
  refine ⟨‖a‖₊, B.supported.lipschitz fun x => ?_⟩
  obtain ⟨b, hb, he⟩ := B.support x
  rw [← he]
  exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (ha hb) (norm_nonneg x))

lemma continuous : Continuous B.g := B.lipschitz.choose_spec.continuous

lemma proj_le (s : Set ι) (x : E) : B.g (proj Q s x) ≤ B.g x := by
  obtain ⟨a, ha, he⟩ := B.support (proj Q s x)
  rw [← he, ← proj_inner]
  exact B.le (B.invariant s ha) x

variable (Q)

def ball : Body Q where
  K := Metric.closedBall 0 1
  isCompact := isCompact_closedBall ..
  convex := convex_closedBall ..
  nhds := Metric.closedBall_mem_nhds _ one_pos
  invariant s _ hx := mem_closedBall_zero_iff.mpr
    ((norm_proj_le Q s _).trans (mem_closedBall_zero_iff.mp hx))

lemma ball_g (x : E) : (ball Q).g x = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, zero, norm_zero]
  have hp := norm_pos_iff.mpr hx
  apply le_antisymm
  · obtain ⟨a, ha, he⟩ := (ball Q).support x
    rw [← he]
    exact (real_inner_le_norm ..).trans
      (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp ha))
  · have h : ‖x‖⁻¹ • x ∈ (ball Q).K := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])
    have := (ball Q).le h x
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne'] at this

variable {Q}

lemma lower : ∃ d : ℝ, 0 < d ∧ ∀ x, d * ‖x‖ ≤ B.g x := by
  obtain ⟨d, hd, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp B.nhds
  refine ⟨d, hd, fun x => ?_⟩
  obtain ⟨u, hu, e⟩ := (ball Q).support x
  rw [← ball_g Q, ← e, ← real_inner_smul_left]
  refine B.le (hB ?_) x
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hd.le]
  exact mul_le_of_le_one_right hd.le (mem_closedBall_zero_iff.mp hu)

lemma pos {x : E} (hx : x ≠ 0) : 0 < B.g x := by
  obtain ⟨d, hd, h⟩ := B.lower
  exact (mul_pos hd (norm_pos_iff.mpr hx)).trans_le (h x)

end Body

/-! ### Testing support inequalities

If `x` is smaller in all body tests, every nonnegative upper bound for a
functional on an invariant set containing `y` also holds at `x`. Indeed
the set of all functionals so bounded is invariant under projections
(by symmetry of the projections); we relax the bound at z by adding
ε‖z‖, then intersect with a closed ball to make a body.
-/

private lemma test_bound {x y e : E} (h : ∀ B : Body Q, B.g x ≤ B.g y)
    {S : Set E} (hy : y ∈ S) (hinv : ∀ s, MapsTo (proj Q s) S S)
    {d : ℝ} (hd : 0 ≤ d) (he : ∀ z ∈ S, ⟪e, z⟫ ≤ d) : ⟪e, x⟫ ≤ d := by
  have h0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (h0.mul_const ‖y‖).const_add d
  rw [zero_mul, add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let C := ⋂ z ∈ S, {a | ⟪a, z⟫ ≤ d + ε * ‖z‖}
  have memC (a) : a ∈ C ↔ ∀ z ∈ S, ⟪a, z⟫ ≤ d + ε * ‖z‖ := mem_iInter₂
  have hC : C ∈ 𝓝 (0 : E) := by
    filter_upwards [Metric.closedBall_mem_nhds _ hε] with a ha
    exact (memC _).mpr fun z _ => (real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_right
      (mem_closedBall_zero_iff.mp ha) (norm_nonneg _)).trans (le_add_of_nonneg_left hd))
  have hc : IsClosed C := isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le (continuous_id'.inner continuous_const) continuous_const
  have hv : Convex ℝ C := convex_iInter fun _ => convex_iInter fun _ =>
    convex_halfSpace_le (𝕜 := ℝ)
      ⟨fun _ _ => inner_add_left .., fun _ _ => real_inner_smul_left ..⟩ _
  have hinvC (s) : MapsTo (proj Q s) C C := by
    intro a ha
    apply (memC _).mpr
    intro z hz
    rw [proj_inner]
    exact ((memC _).mp ha _ (hinv s hz)).trans <| add_le_add_right
      (mul_le_mul_of_nonneg_left (norm_proj_le ..) hε.le) _
  obtain ⟨r, hr⟩ := exists_gt ‖e‖
  let B : Body Q :=
    { K := Metric.closedBall 0 r ∩ C
      isCompact := (isCompact_closedBall ..).inter_right hc
      convex := (convex_closedBall ..).inter hv
      nhds := inter_mem (Metric.closedBall_mem_nhds _ ((norm_nonneg _).trans_lt hr)) hC
      invariant := fun s _ ha =>
        ⟨mem_closedBall_zero_iff.mpr ((norm_proj_le Q s _).trans
          (mem_closedBall_zero_iff.mp ha.1)), hinvC s ha.2⟩ }
  have heB : e ∈ B.K := ⟨mem_closedBall_zero_iff.mpr hr.le, (memC _).mpr fun z hz =>
    (he z hz).trans (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _)))⟩
  obtain ⟨a, ha, hay⟩ := B.support y
  exact ((B.le heB x).trans (h B)).trans (hay.ge.trans ((memC _).mp ha.2 y hy))

omit [FiniteDimensional ℝ E] in
private lemma inner_lt {x y : E} (hy : ‖y‖ ≤ ‖x‖) (hne : x ≠ y) :
    ⟪x, y⟫ < ‖x‖ ^ 2 := by
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real] at h
  linarith only [h, pow_le_pow_left₀ (norm_nonneg y) hy 2]

/-- Rigidity. If `x ≠ y` and `‖y‖ ≤ ‖x‖`, on the orbit of `y` we have
`⟪x, ·⟫ < ‖x‖²` with a uniform gap. Choose a bound `d` just below
`‖x‖²`: since there are only finitely many projections, and each
projection preserves `x` or strictly decreases `‖x‖`, we can arrange
that this bound at `y` is invariant. -/
private lemma rigidity [Finite ι] {x y : E}
    (h : ∀ B : Body Q, B.g x ≤ B.g y) (hy : ‖y‖ ≤ ‖x‖) : x = y := by
  by_contra hne
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (by
    rintro rfl
    rw [norm_zero] at hy
    exact hne (norm_eq_zero.mp (le_antisymm hy (norm_nonneg y))).symm)
  have hb : ∀ᶠ d in 𝓝[<] (‖x‖ ^ 2), ∀ s, proj Q s x ≠ x → ‖proj Q s x‖ * ‖x‖ < d := by
    apply eventually_all.mpr
    intro s
    by_cases hs : proj Q s x = x
    · exact Eventually.of_forall fun _ h => (h hs).elim
    have hlt : ‖proj Q s x‖ < ‖x‖ := (norm_proj_le Q s x).lt_of_ne fun he =>
      hs (Submodule.starProjection_eq_self_iff.mpr
        (((plane Q s).mem_iff_norm_starProjection x).mpr he))
    rw [sq]
    filter_upwards [Ioo_mem_nhdsLT (mul_lt_mul_of_pos_right hlt hx)]
      with d hd _ using hd.1
  obtain ⟨d, hb, hd, hd'⟩ := (hb.and (Ioo_mem_nhdsLT
    (max_lt (inner_lt hy hne) (sq_pos_of_pos hx)))).exists
  apply hd'.not_ge
  rw [← real_inner_self_eq_norm_sq]
  refine test_bound Q (S := {z | ‖z‖ ≤ ‖x‖ ∧ ⟪x, z⟫ ≤ d}) h
    ⟨hy, (max_lt_iff.mp hd).1.le⟩ ?_ (max_lt_iff.mp hd).2.le fun _ hz => hz.2
  intro s z hz
  refine ⟨(norm_proj_le Q s z).trans hz.1, ?_⟩
  rw [← proj_inner]
  by_cases hs : proj Q s x = x
  · rw [hs]; exact hz.2
  exact (real_inner_le_norm ..).trans
    ((mul_le_mul_of_nonneg_left hz.1 (norm_nonneg _)).trans (hb s hs).le)

/-! ## Averaging order -/

def projWord (l : List (Set ι)) : E →L[ℝ] E :=
  l.foldr (fun s A => proj Q s ∘L A) (.id ℝ E)

/-- The closed convex hull of all finite products of collision projections
(including the identity). -/
def averages : Set (E →L[ℝ] E) := closedConvexHull ℝ (range (projWord Q))

/-- `x` is an average of `y`. -/
def AvgLE (x y : E) : Prop := ∃ A ∈ averages Q, x = A y

lemma projWord_avgLE (l) (y : E) : AvgLE Q (projWord Q l y) y :=
  ⟨_, subset_closedConvexHull (mem_range_self l), rfl⟩

private lemma AvgLE.mem {x y : E} (h : AvgLE Q x y) {s : Set E}
    (hv : Convex ℝ s) (hc : IsClosed s) (hy : y ∈ s)
    (hinv : ∀ t, MapsTo (proj Q t) s s) : x ∈ s := by
  obtain ⟨A, hA, rfl⟩ := h
  let f := ContinuousLinearMap.apply ℝ E y
  suffices averages Q ⊆ f ⁻¹' s from this hA
  refine closedConvexHull_min ?_ (hv.linear_preimage f.toLinearMap) (hc.preimage f.continuous)
  rintro _ ⟨l, rfl⟩
  change projWord Q l y ∈ s
  induction l with
  | nil => exact hy
  | cons t _ ih => exact hinv t ih

variable {Q} {x y z : E}

lemma AvgLE.free (h : AvgLE Q x y) : proj Q univ x = proj Q univ y := by
  have hv := (convex_singleton (proj Q univ y) (𝕜 := ℝ)).linear_preimage (proj Q univ).toLinearMap
  exact AvgLE.mem Q h hv (isClosed_singleton.preimage (proj Q univ).continuous)
    rfl fun t a ha => (proj_proj Q (subset_univ t) a).trans ha

lemma AvgLE.body (h : AvgLE Q x y) (B : Body Q) : B.g x ≤ B.g y := by
  have hv := B.convexOn.convex_le (B.g y)
  simp only [mem_univ, true_and] at hv
  exact AvgLE.mem Q h hv (isClosed_le B.continuous continuous_const)
    (le_refl (B.g y)) fun t a ha => (B.proj_le t a).trans ha

lemma AvgLE.norm_le (h : AvgLE Q x y) : ‖x‖ ≤ ‖y‖ := by
  simpa only [Body.ball_g] using h.body (Body.ball Q)

lemma AvgLE.eq [Finite ι] (h : AvgLE Q x y) : ‖y‖ ≤ ‖x‖ → x = y :=
  rigidity Q h.body

variable (Q)

lemma isCompact_averages : IsCompact (averages Q) := by
  refine (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closedConvexHull fun A hA =>
    mem_closedBall_zero_iff.mpr (A.opNorm_le_bound zero_le_one fun a => ?_)
  have h : AvgLE Q (A a) a := ⟨A, hA, rfl⟩
  rw [one_mul]
  exact h.norm_le

lemma AvgLE.refl (x : E) : AvgLE Q x x := projWord_avgLE Q [] x

/-- Characterization of the averaging order.

For the converse, project x onto the compact convex set of averages of y.
Then the difference vector has no free component and gives (if nonzero) a
separating functional; apply `test_bound`. -/
lemma avgLE_iff : AvgLE Q x y ↔
    proj Q univ x = proj Q univ y ∧ ∀ B : Body Q, B.g x ≤ B.g y := by
  refine ⟨fun h => ⟨h.free, h.body⟩, ?_⟩
  rintro ⟨he, h⟩
  let f := ContinuousLinearMap.apply ℝ E y
  let K := f '' averages Q
  have hK (a) : a ∈ K ↔ AvgLE Q a y :=
    exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hkc : IsCompact K := (isCompact_averages Q).image f.continuous
  have hkv : Convex ℝ K := convex_closedConvexHull.linear_image f.toLinearMap
  obtain ⟨z, hz, hn⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨y, (hK y).mpr (.refl Q y)⟩ hkc.isComplete hkv x
  have haz := (hK z).mp hz
  let d := ⟪x - z, z⟫
  have hup (l) : ⟪x - z, projWord Q l y⟫ ≤ d := by
    unfold d
    rw [← sub_nonpos, ← inner_sub_right]
    exact (norm_eq_iInf_iff_real_inner_le_zero hkv hz).mp hn _
      ((hK _).mpr (projWord_avgLE Q l y))
  have hd : 0 ≤ d := by
    have h0 : ⟪x - z, proj Q univ y⟫ ≤ d := hup [univ]
    rwa [← proj_inner, map_sub, he, haz.free, sub_self, inner_zero_left] at h0
  suffices x = z from this.symm ▸ haz
  by_contra hne
  have hpos : 0 < ⟪x - z, x - z⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  rw [inner_sub_right, sub_pos] at hpos
  apply hpos.not_ge
  refine test_bound Q h (S := range fun l => projWord Q l y) ⟨[], rfl⟩ ?_ hd ?_
  · rintro s _ ⟨l, rfl⟩
    exact ⟨s :: l, rfl⟩
  · rintro _ ⟨l, rfl⟩
    exact hup l

variable {Q} in
lemma AvgLE.trans (h : AvgLE Q x y) (h' : AvgLE Q y z) : AvgLE Q x z :=
  (avgLE_iff Q).mpr ⟨h.free.trans h'.free, fun B => (h.body B).trans (h'.body B)⟩

lemma isClosed_avgLE : IsClosed {z : E × E | AvgLE Q z.1 z.2} := by
  simp only [avgLE_iff, ofPred_and, ofPred_forall]
  have c := (proj Q univ).continuous
  exact (isClosed_eq (c.comp continuous_fst) (c.comp continuous_snd)).inter
    (isClosed_iInter fun B => isClosed_le
      (B.continuous.comp continuous_fst) (B.continuous.comp continuous_snd))

end Bodies

/-! ## Gauges -/

/-- Properties we use of the polyhedral gauge: it dominates the norm,
and everywhere admits a support satisfying a clearance condition (for
each collision plane, either the support is tangent or the robust lower
bound on distance to the plane holds). We only require these properties,
not a polyhedral representation. -/
structure Gauge (Q : ι → E →L[ℝ] F) where
  g : E → ℝ
  lower (x : E) : ‖x‖ ≤ g x
  c : ℝ
  c_pos : 0 < c
  K : ℝ≥0
  one_le_K : 1 ≤ (K : ℝ)
  support (x : E) : ∃ a, ‖a‖ ≤ K ∧ ⟪a, x⟫ = g x ∧
    (∀ y, ⟪a, y⟫ ≤ g y) ∧ (∀ i, Q i a ≠ 0 → c * g x ≤ ‖Q i x‖)

variable {Q}

namespace Gauge

variable (G : Gauge Q)

lemma upper (x : E) : G.g x ≤ G.K * ‖x‖ := by
  obtain ⟨a, ha, hx, _⟩ := G.support x
  rw [← hx]
  exact (real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg x))

lemma K_pos : 0 < (G.K : ℝ) := one_pos.trans_le G.one_le_K

lemma nonneg (x : E) : 0 ≤ G.g x := (norm_nonneg _).trans (G.lower x)

private lemma supported : Supported G.g := fun x => by
  obtain ⟨a, _, he, ha, _⟩ := G.support x
  exact ⟨a, he, ha⟩

lemma smul {t : ℝ} (ht : 0 ≤ t) (x : E) : G.g (t • x) = t * G.g x :=
  G.supported.smul ht x

lemma zero : G.g 0 = 0 := by simpa only [zero_smul, zero_mul] using G.smul le_rfl 0

lemma lipschitz : LipschitzWith G.K G.g := G.supported.lipschitz G.upper

lemma continuous : Continuous G.g := G.lipschitz.continuous

lemma convex : ConvexOn ℝ univ G.g := G.supported.convex

lemma add_le (x y : E) : G.g (x + y) ≤ G.g x + G.g y := by
  obtain ⟨a, he, ha⟩ := G.supported (x + y)
  rw [← he, inner_add_right]
  exact add_le_add (ha x) (ha y)

end Gauge

/-! ## Polyhedral approximation

Here is a compact variant of the net argument in the paper. We approximate
a large multiple `M` of a support function by a polyhedral gauge (maximum
of finitely many linear pieces), reserving some room to put us above the
required lower bound `M * B.g x + ‖x‖`.

At each unit vector `x`, use a maximizer `a` projected to all collision
planes through `x`; take as piece the pairing with `M • a + r • x`
for `r` slightly larger than one. This gives strict advantage at and
around `x`. For each collision plane, either `x` lies in that plane,
so the piece is tangent, or a thin cone around `x` is uniformly
separated from that plane on the unit sphere. Outside that cone the
piece cannot be active (it cannot attain even the required lower bound,
by choice of `r`).

These pieces give an open covering to pass to a finite list.
-/

variable [FiniteDimensional ℝ E] (B : Body Q) (M : ℝ)

/-- Admissible pieces: the required upper bound, and clearance anywhere on the
unit sphere that the lower bound is attained. -/
private def Safe (b : E) : Prop :=
  (∀ y, ⟪b, y⟫ ≤ M * B.g y + 2 * ‖y‖) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ y ∈ Metric.sphere (0 : E) 1, M * B.g y + 1 ≤ ⟪b, y⟫ →
    ∀ i, Q i b ≠ 0 → c * ⟪b, y⟫ ≤ ‖Q i y‖

variable {M}

private lemma find_piece [Finite ι] (hM : 0 ≤ M) (x : E) (hx : ‖x‖ = 1) :
    ∃ b, Safe B M b ∧ M * B.g x + 1 < ⟪b, x⟫ := by
  obtain ⟨a₀, ha₀, he₀⟩ := B.support x
  let s := {i | Q i x = 0}
  let a := proj Q s a₀
  have ha : a ∈ B.K := B.invariant s ha₀
  have he : ⟪a, x⟫ = B.g x := by
    unfold a
    rw [proj_inner, proj_eq Q s (x := x) (fun _ hi => hi), he₀]
  let b (r : ℝ) := M • a + r • x
  have hc : Continuous fun z : ℝ × E => ⟪b z.1, z.2⟫ :=
    (continuous_const.add (continuous_fst.smul continuous_const)).inner continuous_snd
  have hup (r) (y) : ⟪b r, y⟫ ≤ M * B.g y + r * ⟪x, y⟫ := by
    unfold b
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (B.le ha y) hM) _
  have h : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ y ∈ Metric.sphere (0 : E) 1, M * B.g y + 1 ≤ ⟪b r, y⟫ →
      ∀ i, Q i (b r) ≠ 0 → (r - 1) * ⟪b r, y⟫ ≤ ‖Q i y‖ := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro y hy
    by_cases hxy : x = y
    · subst y
      have : ∀ᶠ z : ℝ × E in 𝓝 (1, x), ∀ i,
          Q i (b z.1) ≠ 0 → (z.1 - 1) * ⟪b z.1, z.2⟫ ≤ ‖Q i z.2‖ := by
        rw [eventually_all]
        intro i
        by_cases hzero : Q i x = 0
        · have hai : Q i a = 0 := proj_ker Q s a₀ i hzero
          exact Eventually.of_forall (fun _ hz => False.elim (hz (by
            unfold b
            rw [map_add, map_smul, map_smul, hai, hzero, smul_zero, smul_zero, add_zero])))
        · have hc₁ : Continuous fun z : ℝ × E => (z.1 - 1) * ⟪b z.1, z.2⟫ :=
            (continuous_fst.sub continuous_const).mul hc
          have hc₂ : Continuous fun z : ℝ × E => ‖Q i z.2‖ :=
            ((Q i).continuous.comp continuous_snd).norm
          exact (hc₁.continuousAt.eventually_lt hc₂.continuousAt (by
            simpa only [sub_self, zero_mul] using (norm_pos_iff.mpr hzero))).mono
            (fun _ h _ => h.le)
      exact this.mono fun _ hz _ => hz
    · have hlt : ⟪b 1, y⟫ < M * B.g y + 1 := by
        rw [Metric.mem_sphere, dist_zero_right] at hy
        refine (hup ..).trans_lt (add_lt_add_right ?_ _)
        simpa only [one_mul, hx, one_pow] using inner_lt (hy.trans hx.symm).le hxy
      have hc' : Continuous fun z : ℝ × E => M * B.g z.2 + 1 :=
        (continuous_const.mul (B.continuous.comp continuous_snd)).add continuous_const
      exact (hc.continuousAt.eventually_lt hc'.continuousAt hlt).mono
        fun _ hz hy => (hz.not_ge hy).elim
  obtain ⟨r, hr, hr₁, hr₂⟩ :=
    (h.filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT one_lt_two)).exists
  refine ⟨b r, ⟨?_, _, sub_pos.mpr hr₁, hr⟩, ?_⟩
  · intro y
    have hxy : ⟪x, y⟫ ≤ ‖y‖ := by simpa only [hx, one_mul] using real_inner_le_norm x y
    refine (hup ..).trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_left hxy (one_pos.trans hr₁).le).trans
      (mul_le_mul_of_nonneg_right hr₂.le (norm_nonneg _))
  · unfold b
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, hx, one_pow, mul_one]
    exact add_lt_add_right hr₁ _

omit [FiniteDimensional ℝ E] in
private lemma unit {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
      (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma sphere_test (a : E) {x : E} (hx : x ≠ 0) :
    (M * B.g (‖x‖⁻¹ • x) + 1 ≤ ⟪a, ‖x‖⁻¹ • x⟫) ↔ M * B.g x + ‖x‖ ≤ ⟪a, x⟫ := by
  have hp := norm_pos_iff.mpr hx
  rw [B.smul (inv_nonneg.mpr hp.le), real_inner_smul_right,
    ← div_eq_inv_mul, ← div_eq_inv_mul, ← mul_div_assoc, div_add_one hp.ne',
    div_le_div_iff_of_pos_right hp]

private lemma Safe.clear {a : E} (ha : Safe B M a) (hM : 0 ≤ M) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x, M * B.g x + ‖x‖ ≤ ⟪a, x⟫ →
      ∀ i, Q i a ≠ 0 → c * ⟪a, x⟫ ≤ ‖Q i x‖ := by
  obtain ⟨d, hd, ha⟩ := ha.2
  filter_upwards [Ioo_mem_nhdsGT hd] with c hc x hax i hi
  have han : 0 ≤ ⟪a, x⟫ :=
    (add_nonneg (mul_nonneg hM (B.nonneg _)) (norm_nonneg _)).trans hax
  refine (mul_le_mul_of_nonneg_right hc.2.le han).trans ?_
  by_cases hx : x = 0
  · rw [hx, inner_zero_right, mul_zero]
    exact norm_nonneg _
  have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
  have h := ha _ (unit hx) ((sphere_test B a hx).mpr hax) i hi
  rwa [real_inner_smul_right, mul_left_comm, map_smul, norm_smul,
    Real.norm_of_nonneg hp.le, mul_le_mul_iff_right₀ hp] at h

variable [Finite ι]

private lemma finite_cover (hM : 0 ≤ M) :
    ∃ s : Finset E, (∀ a ∈ s, Safe B M a) ∧
      ∀ x, ∃ a ∈ s, M * B.g x + ‖x‖ ≤ ⟪a, x⟫ := by
  classical
  let S := {a | Safe B M a}
  let U (a : E) := {y | M * B.g y + 1 < ⟪a, y⟫}
  have hopen : ∀ a ∈ S, IsOpen (U a) := fun _ _ => isOpen_lt
    ((continuous_const.mul B.continuous).add continuous_const)
    (continuous_const.inner continuous_id')
  have hcover : Metric.sphere (0 : E) 1 ⊆ ⋃ a ∈ S, U a := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    obtain ⟨b, hb, h⟩ := find_piece B hM x hx
    exact mem_iUnion₂.mpr ⟨b, hb, h⟩
  obtain ⟨s, hs, hf, hc⟩ := (isCompact_sphere ..).elim_finite_subcover_image hopen hcover
  refine ⟨insert 0 hf.toFinset, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · refine ⟨fun y => ?_, 1, one_pos, fun _ _ _ i hi => (hi (map_zero (Q i))).elim⟩
      rw [inner_zero_left]
      exact add_nonneg (mul_nonneg hM (B.nonneg _)) (mul_nonneg zero_le_two (norm_nonneg _))
    · exact hs (hf.mem_toFinset.mp h)
  · intro x
    by_cases hx : x = 0
    · exact ⟨0, Finset.mem_insert_self .., by
        rw [hx, B.zero, mul_zero, norm_zero, add_zero, inner_zero_left]⟩
    obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp (hc (unit hx))
    exact ⟨a, Finset.mem_insert_of_mem (hf.mem_toFinset.mpr ha),
      (sphere_test B a hx).mp (le_of_lt h)⟩

/-- Approximation lemma. Large `M` gives a fine approximation by `G.g / M`. -/
lemma Body.approx (hM : 0 ≤ M) :
    ∃ G : Gauge Q, ∀ x,
      G.g x ∈ Icc (M * B.g x + ‖x‖) (M * B.g x + 2 * ‖x‖) := by
  obtain ⟨s, hs, cover⟩ := finite_cover B hM
  have hn : s.Nonempty := by
    obtain ⟨a, ha, _⟩ := cover 0; exact ⟨a, ha⟩
  let g (x : E) := s.sup' hn (fun a => ⟪a, x⟫)
  have le_g {a : E} (ha : a ∈ s) (x : E) : ⟪a, x⟫ ≤ g x :=
    Finset.le_sup' (fun a => ⟪a, x⟫) ha
  have lower (x) : M * B.g x + ‖x‖ ≤ g x := by
    obtain ⟨a, ha, h⟩ := cover x
    exact h.trans (le_g ha x)
  have clear : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ a ∈ s,
      ∀ x, M * B.g x + ‖x‖ ≤ ⟪a, x⟫ → ∀ i, Q i a ≠ 0 → c * ⟪a, x⟫ ≤ ‖Q i x‖ :=
    s.eventually_all.mpr fun a ha => (hs a ha).clear B hM
  obtain ⟨c, clear, hc⟩ := (clear.and self_mem_nhdsWithin).exists
  let K := max 1 (s.sup' hn (fun a => ‖a‖))
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨⟨g, ?_, c, hc, ⟨K, zero_le_one.trans hK⟩, hK, ?_⟩, fun x =>
    ⟨lower x, Finset.sup'_le hn _ fun a ha => (hs a ha).1 x⟩⟩
  · intro x
    exact (le_add_of_nonneg_left (mul_nonneg hM (B.nonneg _))).trans (lower x)
  · intro x
    obtain ⟨a, ha, he⟩ := s.exists_mem_eq_sup' hn (fun a => ⟪a, x⟫)
    change g x = ⟪a, x⟫ at he
    refine ⟨a, ?_, he.symm, le_g ha, ?_⟩
    · exact (Finset.le_sup' (fun a => ‖a‖) ha).trans (le_max_right ..)
    · rw [he]
      exact clear a ha x ((lower x).trans he.le)

lemma Body.le_of_gauge {x y : E} {K : ℝ} (h : ∀ G : Gauge Q, G.g x ≤ G.g y + K) :
    B.g x ≤ B.g y := by
  by_contra! hy
  obtain ⟨M, hM⟩ := exists_gt (max 0 ((2 * ‖y‖ + K) / (B.g x - B.g y)))
  obtain ⟨hM0, hM⟩ := max_lt_iff.mp hM
  obtain ⟨G, hG⟩ := B.approx hM0.le
  rw [div_lt_iff₀ (sub_pos.mpr hy), mul_sub, lt_sub_iff_add_lt', ← add_assoc] at hM
  exact hM.not_ge ((le_add_of_nonneg_right (norm_nonneg x)).trans
    ((hG x).1.trans ((h G).trans (add_le_add_left (hG y).2 K))))

variable (Q)

lemma nonempty_gauge : Nonempty (Gauge Q) := by
  obtain ⟨G, _⟩ := (Body.ball Q).approx le_rfl; exact ⟨G⟩

lemma eq_of_gauge {x y : E} (h : ∀ G : Gauge Q, G.g x = G.g y) : x = y := by
  have he (B : Body Q) : B.g x = B.g y := le_antisymm
    (B.le_of_gauge (K := 0) fun G => by rw [add_zero, h G])
    (B.le_of_gauge (K := 0) fun G => by rw [add_zero, h G])
  refine rigidity Q (fun B => (he B).le) ?_
  simpa only [Body.ball_g] using (he (Body.ball Q)).ge

end OAI.MathematicalPhysics.NewtonianGravity.Poly
