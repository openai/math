module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Column
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.FlatLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Segments
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevNonlinear

/-!
# Patching constraint parametrices

We set up the partition-of-unity argument of Zd1.3 in an additive induction form:
to verify something additive about the weight 1, it's enough to verify it for each smooth
periodic weight supported where there is a single cone direction. As a first application,
we give an approximation with advanced support (cf. Zd1.2).

The main result is a supported parametrix. We work on the torus, patching together translation
invariant operators on single cones. By using sufficiently short segments *after* fixing
the cutoffs, we can ensure the lower-order error is small, so only the smooth endpoint
error potentially needs correction. In detail:

* `weak_one`: patched parametrix `P` with endpoint error `B`. The composition `T P` is small
  in operator norm at the fixed low level; here `T` is the lower-order linearized operator.
* `Weak.directed`: this already suffices for partial repair (see also Al1), since on a source
  supported in the given domain, the error is supported away from the front.
* `Liftable.cutoff`: assuming density, approximate `χ B` by `(L+T) R` in operator norm for an
  interior cutoff `χ`. Use Fourier truncation between `B` and multiplication by `χ`.
* `Param.column`: improve the parametrix to `P+R` with new smoothing error `χ B - L R`, taking `χ`
  to be one at sufficient depth, so `χ B = B` on supported sources. This way we get precision
  throughout the domain.

For precision throughout we allow auxiliary error columns; take their space to be zero
for the original statement.

See `Cone` and `ParamAPI` for the statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

open Filter Function Set
open scoped Topology ContDiff

open PDE

/-! ## Geometry and partition of unity -/

namespace Patching

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝒟 : Set (Set (V 3))} {D : Set (V 3)}

lemma ball_shift (hp : IsPeriodicSet D) (x : V 3) (r : ℝ) (n : Freq) :
    Metric.ball (x + latt n) r ⊆ D ↔ Metric.ball x r ⊆ D := by
  symm
  simp only [subset_def, Metric.mem_ball]
  refine (Equiv.addRight (latt n)).forall_congr fun y => ?_
  rw [Equiv.coe_addRight, dist_add_right, hp y n]

lemma tsupport_subset {χ : V 3 → ℝ} (h : ∀ᶠ y in 𝓝ˢ Dᶜ, χ y = 0) :
    tsupport χ ⊆ D :=
  fun y hy => by_contra fun hy' =>
    (notMem_tsupport_iff_eventuallyEq.mpr (eventually_nhdsSet_iff_forall.mp h y hy')) hy

/-- Set of points where `v` is admissible for all members of the support family. -/
def good (𝒟 : Set (Set (V 3))) (v : V 3) (r : ℝ) : Set (V 3) :=
  {y | ∀ D ∈ 𝒟, y ∈ D → ∀ t ∈ Ioc (0 : ℝ) 1, Metric.ball (y + t • v) (t * r) ⊆ D}

lemma good_periodic (hc : ConeFamily 𝒟) (v : V 3) (r : ℝ) :
    IsPeriodicSet (good 𝒟 v r) := by
  intro y n
  simp only [good, mem_ofPred_eq]
  refine forall₂_congr fun D hD => ?_
  have hd : IsPeriodicSet D := hc.periodic hD
  rw [hd y n]
  simp only [add_right_comm y (latt n), ball_shift hd]

lemma exists_patch (hc : ConeFamily 𝒟) (x : V 3) :
    ∃ χ, IsPeriodic χ ∧ ContDiff ℝ ∞ χ ∧
      (∀ᶠ y in 𝓝 x, χ y = (1 : ℝ)) ∧ ∃ v r, 0 < r ∧ tsupport χ ⊆ good 𝒟 v r := by
  obtain ⟨r, hr, v, hv⟩ := hc.cone x
  have hx : x ∈ interior (good 𝒟 v r) := by
    rw [mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨r, hr, fun y hy D hD hyD => hv D hD y hyD ?_⟩
    rw [dist_comm]
    exact hy
  obtain ⟨χ, hp, hs, _, h1, h0⟩ :=
    exists_contDiff_cutoff_at (good_periodic hc v r).interior isOpen_interior hx
  exact ⟨χ, hp, hs, h1, v, r, hr, (tsupport_subset h0).trans interior_subset⟩

/-- Additive partition-of-unity argument: assemble local constructions on patches with a
single cone direction. -/
theorem induction_one (hc : ConeFamily 𝒟) (Q : (V 3 → ℝ) → Prop)
    (hadd : ∀ χ ψ, Q χ → Q ψ → Q (χ + ψ))
    (hpatch : ∀ χ, IsPeriodic χ → ContDiff ℝ ∞ χ →
      ∀ v r, 0 < r → tsupport χ ⊆ good 𝒟 v r → Q χ) : Q 1 := by
  classical
  -- Take a finite subcover of the cube.
  choose β hp hs h1 hg using exists_patch hc
  obtain ⟨s, _, hcov⟩ :=
    isCompact_cube.elim_nhds_subcover (fun x => {y | β x y = 1}) (fun x _ => h1 x)
  suffices h : ∀ t : Finset (V 3), ∀ χ, IsPeriodic χ → ContDiff ℝ ∞ χ →
      (∀ y, χ y ≠ 0 → ∃ x ∈ t, β x y = 1) → Q χ by
    refine h s _ (isPeriodic_const _) contDiff_const fun y _ => ?_
    obtain ⟨n, hn⟩ := exists_mem_cube_add y
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hcov hn)
    exact ⟨x, hx, (hp x y n).symm.trans hxy⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro χ p d h
    refine hpatch _ p d 0 1 zero_lt_one ?_
    have : χ = 0 := by
      refine funext fun y => by_contra fun hy => ?_
      obtain ⟨x, hx, _⟩ := h y hy
      exact Finset.notMem_empty x hx
    rw [this, tsupport_zero]
    exact empty_subset _
  | @insert x t _ ih =>
    intro χ p d h
    -- Split off the part with cutoff β x.
    have p' : IsPeriodic (χ * β x) := by
      intro y n
      rw [Pi.mul_apply, Pi.mul_apply, p y n, hp x y n]
    have d' : ContDiff ℝ ∞ (χ * β x) := d.mul (hs x)
    rw [← sub_add_cancel χ (χ * β x)]
    apply hadd
    · refine ih _ (p.sub p') (d.sub d') fun y hy => ?_
      change χ y - χ y * β x y ≠ 0 at hy
      have hy' : χ y ≠ 0 := fun he => hy (by rw [he, zero_mul, sub_self])
      obtain ⟨z, hz, he⟩ := h y hy'
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hy (by rw [he, mul_one, sub_self])).elim
      exact ⟨z, hz, he⟩
    · obtain ⟨v, r, hr, hv⟩ := hg x
      exact hpatch _ p' d' v r hr (tsupport_mul_subset_right.trans hv)

/-! ## The margin and a cutoff -/

lemma front_mono {a b : ℝ} (hab : a ≤ b) : front D a ⊆ front D b :=
  fun _ h hb => h ((Metric.ball_subset_ball hab).trans hb)

lemma front_open (D : Set (V 3)) (a : ℝ) : IsOpen (front D a) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨y, hy, hyD⟩ := not_subset.mp hx
  have hy' : x ∈ Metric.ball y a := Metric.mem_ball'.mpr hy
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds hy')
    (fun _ hz hb => hyD (hb (Metric.mem_ball'.mpr hz)))

lemma front_periodic (hp : IsPeriodicSet D) (a : ℝ) : IsPeriodicSet (front D a) :=
  fun x n => not_congr (ball_shift hp x a n)

/-- Smooth interior cutoff, one where the single-cone endpoint errors will be. -/
lemma deep_cutoff (hp : IsPeriodicSet D) {a : ℝ} (ha : 0 < a) :
    ∃ χ : V 3 → ℝ, IsPeriodic χ ∧ ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ interior D ∧ EqOn χ 1 (front D a)ᶜ := by
  have h : (front D a)ᶜ ⊆ interior D := fun x hx =>
    mem_interior_iff_mem_nhds.mpr <|
      mem_of_superset (Metric.ball_mem_nhds x ha) (not_not.mp hx)
  obtain ⟨χ, p, d, _, h1, h0⟩ := exists_contDiff_cutoff _ _
    (front_periodic hp a).compl (front_open _ _).isClosed_compl
    hp.interior.compl isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left h)
  exact ⟨χ, p, d, tsupport_subset h0,
    fun x hx => (eventually_nhdsSet_iff_forall.mp h1 x hx).self_of_nhds⟩

/-! ## Sobolev facts -/

variable {m : ℕ} {f g : V 3 → E} {a : ℝ}

lemma smooth_bound (hp : IsPeriodic f) (hd : ContDiff ℝ ∞ f) :
    ∃ C, 0 < C ∧ HBall m f C := by
  obtain ⟨b, hb⟩ := hp.exists_hBall (m := m) (hd.of_le (WithTop.coe_le_coe.mpr le_top))
  exact ⟨_, add_pos_of_nonneg_of_pos hb.nonneg zero_lt_one,
    hb.mono (le_add_of_nonneg_right zero_le_one)⟩

/-- Smooth periodic multipliers are bounded at the orders used here. -/
lemma mul_bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {χ : V 3 → ℝ} (hp : IsPeriodic χ) (hd : ContDiff ℝ ∞ χ)
    (hm : 6 ≤ m) :
    ∃ C, 0 < C ∧ ∀ {f : V 3 → E} {a}, HBall m f a → HBall m (χ • f) (C * a) := by
  obtain ⟨C, hC, hc⟩ := smooth_bound (m := m) hp hd
  obtain ⟨M, hM, hb⟩ := mul_estimate (ContinuousLinearMap.lsmul ℝ ℝ (E := E))
    (le_refl m) le_rfl (by omega)
  exact ⟨_, mul_pos hM hC, fun hf => hb hc hf⟩

/-- Strong continuity of translations on each fixed function. By truncation, it's enough to
handle functions with a few more derivatives; then use compact embedding. -/
theorem translate_small [FiniteDimensional ℝ E] (hf : HBall m f a)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : V 3), HBall m ((fun x => f (x + v)) - f) ε := by
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := (hf.eventually_truncate he').exists
  let g := truncate N f
  change HBall m (g - f) _ at hN
  have hg := hf.truncate_higher N 3
  have ht : Tendsto (fun v x => g (x + v)) (𝓝 0) (𝓝 g) := by
    rw [tendsto_pi_nhds]
    intro x
    have c : Continuous (fun v => g (x + v)) :=
      hg.continuous.comp (continuous_const.add continuous_id)
    simpa only [add_zero] using c.tendsto 0
  have h := HBall.tendsto_lower (k := m) (by omega)
    (Eventually.of_forall (fun v => hg.translate v)) ht (by omega) _ he'
  refine h.mono fun v hv => ?_
  have h1 : HBall m ((fun x => f (x + v)) - (fun x => g (x + v))) (ε / 3) :=
    hN.sub_swap.translate v
  exact ((h1.sub_trans hv).sub_trans hN).mono (by linarith only)

/-! ## Approximation with advancing support -/

def CanApprox (D : Set (V 3)) (m : ℕ) (f : V 3 → E) : Prop :=
  ∀ ε > 0, ∃ δ, 0 < δ ∧ ∃ g, HBall m (g - f) ε ∧ EqOn g 0 (front D δ)

lemma CanApprox.add (hf : CanApprox D m f) (hg : CanApprox D m g) :
    CanApprox D m (f + g) := by
  intro ε he
  obtain ⟨a, ha, f', hf', hf0⟩ := hf _ (half_pos he)
  obtain ⟨b, hb, g', hg', hg0⟩ := hg _ (half_pos he)
  refine ⟨min a b, lt_min ha hb, f' + g', ?_, ?_⟩
  · rw [add_sub_add_comm]
    exact (hf'.add' hg').mono (add_halves ε).le
  · intro x hx
    rw [Pi.add_apply, hf0 (front_mono (min_le_left ..) hx),
      hg0 (front_mono (min_le_right ..) hx), Pi.zero_apply, add_zero]

theorem canApprox [FiniteDimensional ℝ E] (hc : ConeFamily 𝒟) (hD : D ∈ 𝒟)
    (hm : 6 ≤ m) (hf : HBall m f a) (hs : support f ⊆ D) : CanApprox D m f := by
  rw [← one_smul (V 3 → ℝ) f]
  refine induction_one hc (fun χ => CanApprox D m (χ • f)) ?_ ?_
  · intro χ ψ hχ hψ
    rw [add_smul]
    exact hχ.add hψ
  · intro χ hp hd v r hr hv ε he
    obtain ⟨_, _, hb⟩ := mul_bound E hp hd hm
    have ht : Tendsto (fun t : ℝ => -(t • v)) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous (fun t : ℝ => -(t • v)) :=
        (continuous_id.smul continuous_const).neg
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa only [zero_smul, neg_zero] using c.tendsto 0
    obtain ⟨t, ht1, h⟩ := (Eventually.and (Ioc_mem_nhdsGT zero_lt_one)
      (ht.eventually (translate_small (hb hf) he))).exists
    refine ⟨t * r, mul_pos ht1.1 hr, _, h, fun x hx => by_contra fun hne => ?_⟩
    change x + -(t • v) ∈ support (χ • f) at hne
    have hgood := hv (subset_tsupport _ (support_smul_subset_left _ _ hne))
    have hy := hs (support_smul_subset_right _ _ hne)
    have H := hgood D hD hy t ht1
    rw [neg_add_cancel_right] at H
    exact hx H

end Patching

public theorem Advance.make : Advance.API where
  advance := by
    intro _ hc _ hD _ _ _ _ _ hm _ _ hf hs _ he
    exact Patching.canApprox hc hD hm hf hs _ he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Constraint.Advance.make

/-! ## Elementary operations on pairs -/

variable {P P' : Source → Pair} {B B' : Source → Source}
variable {χ ψ : V 3 → ℝ} {f : Source} {a : ℝ}

open Patching

namespace BasePair

lemma low (h : BasePair P B) (hf : HBall 6 f a) : ∃ b, PairBall 6 (P f) b := by
  obtain ⟨_, _, h⟩ := h.P_bound 6 le_rfl
  exact ⟨_, (h hf).lower (by decide)⟩

lemma add (h : BasePair P B) (h' : BasePair P' B') :
    BasePair (P + P') (B + B') where
  P_sub hf hg := by
    rw [Pi.add_apply, h.P_sub hf hg, h'.P_sub hf hg, sub_add_sub_comm]
    rfl
  B_sub hf hg := by
    rw [Pi.add_apply, h.B_sub hf hg, h'.B_sub hf hg, sub_add_sub_comm]
    rfl
  P_symm hf := (h.P_symm hf).add (h'.P_symm hf)
  P_bound m hm := by
    obtain ⟨C, hC, hc⟩ := h.P_bound m hm
    obtain ⟨C', hC', hc'⟩ := h'.P_bound m hm
    refine ⟨C + C', add_pos hC hC', fun hf => ?_⟩
    rw [add_mul]
    exact (hc hf).add (hc' hf)
  B_bound m hm := by
    obtain ⟨C, hC, hc⟩ := h.B_bound m hm
    obtain ⟨C', hC', hc'⟩ := h'.B_bound m hm
    refine ⟨C + C', add_pos hC hC', fun hf => ?_⟩
    rw [add_mul]
    exact (hc hf).add' (hc' hf)

lemma input_mul (h : BasePair P B) (hp : IsPeriodic χ) (hd : ContDiff ℝ ∞ χ) :
    BasePair (fun f => P (χ • f)) (fun f => B (χ • f)) := by
  obtain ⟨C, hC, hc⟩ := mul_bound (ℝ × V 3) hp hd le_rfl
  refine ⟨?_, ?_, fun hf => h.P_symm (hc hf), ?_, ?_⟩
  · intro f g _ _ hf hg
    rw [smul_sub, h.P_sub (hc hf) (hc hg)]
  · intro f g _ _ hf hg
    rw [smul_sub, h.B_sub (hc hf) (hc hg)]
  · intro m hm
    obtain ⟨C, hC, hc⟩ := mul_bound (ℝ × V 3) hp hd hm
    obtain ⟨A, hA, ha⟩ := h.P_bound m hm
    refine ⟨A * C, mul_pos hA hC, fun hf => ?_⟩
    rw [mul_assoc]
    exact ha (hc hf)
  · intro m hm
    obtain ⟨A, hA, ha⟩ := h.B_bound m hm
    refine ⟨A * C, mul_pos hA hC, fun hf => ?_⟩
    rw [mul_assoc]
    exact ha (hc hf)

lemma output_mul (h : BasePair P B) (hp : IsPeriodic χ) (hd : ContDiff ℝ ∞ χ) :
    BasePair P (fun f => χ • B f) := by
  refine { h with B_sub := ?_, B_bound := ?_ }
  · intro f g _ _ hf hg
    rw [h.B_sub hf hg, smul_sub]
  · intro m hm
    obtain ⟨C, hC, hc⟩ := mul_bound (ℝ × V 3) hp hd hm
    obtain ⟨A, hA, ha⟩ := h.B_bound m hm
    refine ⟨C * A, mul_pos hC hA, fun hf => ?_⟩
    rw [mul_assoc]
    exact hc (ha hf)

end BasePair

variable {𝒟 : Set (Set (V 3))} {D : Set (V 3)} {T : Pair → Source}

lemma BasePair.linear (ht : LowerOrder T) (h : BasePair P B) (h' : BasePair P' B')
    (hf : HBall 6 f a) :
    L (P f + P' f) = L (P f) + L (P' f) ∧ T (P f + P' f) = T (P f) + T (P' f) := by
  obtain ⟨_, h⟩ := h.low hf
  obtain ⟨_, h'⟩ := h'.low hf
  exact ⟨L_add (by decide) h h', ht.add h h'⟩

/-! ## Parametrix before finite-rank correction -/

/-- Solving for the flat part up to smooth error, that error supported away from the front.
We allow a weight on the input to the equation for patching purposes. -/
def Weak (T : Pair → Source) (𝒟 : Set (Set (V 3))) (χ : V 3 → ℝ) : Prop :=
  ∀ ε > 0, ∃ P B, BasePair P B ∧ ∃ a > 0, ∀ {f b}, HBall 6 f b →
    L (P f) + B f = χ • f ∧ HBall 6 (T (P f)) (ε * b) ∧
    ∀ D ∈ 𝒟, support f ⊆ D → support (P f) ⊆ D ∧ EqOn (B f) 0 (front D a)

lemma Weak.add (ht : LowerOrder T) (h : Weak T 𝒟 χ) (h' : Weak T 𝒟 ψ) :
    Weak T 𝒟 (χ + ψ) := by
  intro ε he
  obtain ⟨P, B, hp, a, ha, h⟩ := h _ (half_pos he)
  obtain ⟨P', B', hp', a', ha', h'⟩ := h' _ (half_pos he)
  refine ⟨_, _, hp.add hp', _, lt_min ha ha', ?_⟩
  intro f b hf
  obtain ⟨lh, th, sh⟩ := h hf
  obtain ⟨lh', th', sh'⟩ := h' hf
  obtain ⟨lp, tp⟩ := hp.linear ht hp' hf
  rw [Pi.add_apply, Pi.add_apply, lp, tp]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_add_add_comm, lh, lh', add_smul]
  · simpa only [← add_mul, add_halves] using th.add' th'
  · intro D hD hs
    obtain ⟨s, z⟩ := sh D hD hs
    obtain ⟨s', z'⟩ := sh' D hD hs
    refine ⟨(support_add _ _).trans (union_subset s s'), fun x hx => ?_⟩
    rw [Pi.add_apply, z (front_mono (min_le_left ..) hx),
      z' (front_mono (min_le_right ..) hx), Pi.zero_apply, add_zero]

/-- Segment endpoint advances into the set, with a margin, on a cone patch. -/
lemma advances {x v w : V 3} {t r : ℝ} (hD : D ∈ 𝒟)
    (hy : x - t • w ∈ good 𝒟 v r) (hyD : x - t • w ∈ D)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hw : w ∈ Metric.ball v (r / 2)) :
    Metric.ball x (t * (r / 2)) ⊆ D := by
  refine subset_trans (Metric.ball_subset_ball' ?_) (hy D hD hyD t ht)
  have hd : dist x (x - t • w + t • v) = t * dist w v := by
    nth_rw 1 [← sub_add_cancel x (t • w)]
    rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos ht.1]
  rw [hd, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ht.1.le
  exact (add_le_add le_rfl (Metric.mem_ball.mp hw).le).trans_eq (add_halves r)

lemma weak_one (ht : LowerOrder T) (hc : ConeFamily 𝒟) : Weak T 𝒟 1 := by
  refine induction_one hc _ (fun _ _ => Weak.add ht) ?_
  intro χ χp χs v r hr hv ε he
  obtain ⟨C, _, hm⟩ := mul_bound (ℝ × V 3) χp χs le_rfl
  obtain ⟨A, _, ha⟩ := ht.bound
  -- Choose short segments after fixing multiplier and lower order bounds.
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt he (A * C)
  have hk := Segments.kernel (Metric.ball v (r / 2)) Metric.isOpen_ball
    ⟨v, Metric.mem_ball_self (half_pos hr)⟩ η hη
  obtain ⟨δ, hδ, P, B, hp, h⟩ := (Eventually.and (Ioc_mem_nhdsGT zero_lt_one) hk).exists
  refine ⟨_, _, hp.input_mul χp χs, _, mul_pos hδ.1 (half_pos hr), ?_⟩
  intro f b hf
  obtain ⟨eq, small, hP, hB⟩ := h (hm hf)
  refine ⟨?_, ?_, ?_⟩
  · rw [eq, sub_add_cancel]
  · refine (ha small).mono ?_
    rw [← mul_assoc η, mul_comm η, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hηε.le hf.nonneg
  intro D hD hs
  have s₁ : tsupport (χ • f) ⊆ good 𝒟 v r :=
    (tsupport_smul_subset_left χ f).trans hv
  have s₂ : tsupport (χ • f) ⊆ D :=
    (tsupport_smul_subset_right χ f).trans (closure_minimal hs (hc.closed hD))
  constructor
  · intro x hx
    obtain ⟨w, hw, t, ht₁, hy⟩ := hP x hx
    rcases ht₁.1.eq_or_lt with heq | ht'
    · rw [← heq, zero_smul, sub_zero] at hy
      exact s₂ hy
    · exact advances hD (s₁ hy) (s₂ hy) ⟨ht', ht₁.2.trans hδ.2⟩ hw
        (Metric.mem_ball_self (mul_pos ht' (half_pos hr)))
  · intro x hx
    refine by_contra fun hne => ?_
    obtain ⟨w, hw, hy⟩ := hB x hne
    exact hx (advances hD (s₁ hy) (s₂ hy) hδ hw)

lemma Weak.directed (h : Weak T 𝒟 1) {ε : ℝ} (he : 0 < ε) :
    ∃ a > 0, ∃ P B, Parametrix T 𝒟 (fun D => front D a) ε P B := by
  obtain ⟨P, B, hp, a, ha, h⟩ := h ε he
  have hp' := hp.output_mul (χ := 0) (isPeriodic_const _) contDiff_const
  simp only [zero_smul] at hp'
  refine ⟨a, ha, _, _, hp', fun hf => ?_, ?_⟩
  · rw [zero_sub]
    exact (h hf).2.1.neg'
  · intro D hD f b hf hs
    obtain ⟨lh, _, sh⟩ := h hf
    obtain ⟨s, z⟩ := sh D hD hs
    rw [support_zero, add_zero]
    refine ⟨s, empty_subset _, fun x hx => ?_⟩
    rw [one_smul] at lh
    simpa only [Pi.add_apply, z hx, Pi.zero_apply, add_zero] using congrFun lh x

/-! ## Lifting operators through the linearized constraint -/

variable {U : Submodule ℝ Source}

/-- `H` can be approximated in operator norm by operators of the form `(L + T) ∘ R`,
with `R` supported in `D`, plus auxiliary columns. We track `-L ∘ R` modulo columns. -/
def Liftable (T : Pair → Source) (D : Set (V 3)) (U : Submodule ℝ Source)
    (H : Source → Source) : Prop :=
  ∀ ε > 0, ∃ R S, BasePair R S ∧ ∀ {f b}, HBall 6 f b →
    L (R f) + S f ∈ U ∧ HBall 6 (H f + S f - T (R f)) (ε * b) ∧ support (R f) ⊆ D

namespace Liftable

lemma add (ht : LowerOrder T) {H H' : Source → Source}
    (h : Liftable T D U H) (h' : Liftable T D U H') :
    Liftable T D U (H + H') := by
  intro ε he
  obtain ⟨R, S, hp, h⟩ := h _ (half_pos he)
  obtain ⟨R', S', hp', h'⟩ := h' _ (half_pos he)
  refine ⟨_, _, hp.add hp', ?_⟩
  intro f b hf
  obtain ⟨lh, th, sh⟩ := h hf
  obtain ⟨lh', th', sh'⟩ := h' hf
  obtain ⟨lp, tp⟩ := hp.linear ht hp' hf
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, lp, tp]
  refine ⟨?_, ?_, (support_add _ _).trans (union_subset sh sh')⟩
  · rw [add_add_add_comm]
    exact U.add_mem lh lh'
  · rw [add_add_add_comm, add_sub_add_comm]
    simpa only [← add_mul, add_halves] using th.add' th'

lemma approx {H : Source → Source}
    (h : ∀ δ > 0, ∃ G, Liftable T D U G ∧ ∀ {f b}, HBall 6 f b →
      HBall 6 (H f - G f) (δ * b)) : Liftable T D U H := by
  intro ε he
  obtain ⟨G, hg, h⟩ := h _ (half_pos he)
  obtain ⟨R, S, hp, hg⟩ := hg _ (half_pos he)
  refine ⟨_, _, hp, ?_⟩
  intro f b hf
  obtain ⟨lh, th, sh⟩ := hg hf
  refine ⟨lh, ?_, sh⟩
  simpa only [← add_mul, add_halves, ← add_sub_assoc, ← add_assoc,
    sub_add_cancel] using (h hf).add' th

open scoped Matrix.Norms.Elementwise in
/-- Rank one: just the density hypothesis for one target. -/
lemma rank_one (ht : LowerOrder T) (hu : Columns D U)
    (hd : ColumnDensity T D U) {w : Source}
    (hp : IsPeriodic w) (hs : ContDiff ℝ ∞ w) (hw : tsupport w ⊆ interior D)
    (c : Source → ℝ) (hc : ∀ {f g a b}, HBall 6 f a → HBall 6 g b → c (f - g) = c f - c g)
    {C : ℝ} (hC : 0 < C) (hb : ∀ {f b}, HBall 6 f b → |c f| ≤ C * b) :
    Liftable T D U (fun f => c f • w) := by
  intro ε he
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt he C
  obtain ⟨z, zp, zs, zsymm, zsupp, g, hg, hz⟩ := hd w hp hs hw δ hδ
  have zb (m : ℕ) : ∃ A, 0 < A ∧ PairBall m z A := by
    obtain ⟨A, hA, ha⟩ := smooth_bound (m := m + 1) zp zs
    exact ⟨_, hA, PairBall.of_both ha⟩
  have est {f b A} (hf : HBall 6 f b) (hA : 0 < A) :
      |c f| * A ≤ C * A * b :=
    (mul_le_mul_of_nonneg_right (hb hf) hA.le).trans_eq (mul_right_comm ..)
  refine ⟨fun f => c f • z, fun f => c f • -(L z + g), ?_, ?_⟩
  · refine ⟨fun hf hg => ?_, fun hf hg => ?_, fun _ => zsymm.smul _, ?_, ?_⟩
    · rw [hc hf hg, sub_smul]
    · rw [hc hf hg, sub_smul]
    · intro m hm
      obtain ⟨A, hA, ha⟩ := zb (m + 1)
      exact ⟨_, mul_pos hC hA, fun hf => (ha.smul _).mono (est (hf.lower hm) hA)⟩
    · intro m hm
      obtain ⟨A, hA, ha⟩ := zb (m + 1)
      obtain ⟨M, hM, hl⟩ := L_bound m (le_trans (by decide : 3 ≤ 6) hm)
      obtain ⟨gp, gs, _⟩ := hu _ hg
      obtain ⟨_, hN, gb⟩ := smooth_bound (m := m) gp gs
      have hpos := add_pos (mul_pos hM hA) hN
      exact ⟨_, mul_pos hC hpos, fun hf =>
        (((hl ha).add' gb).neg'.smul' _).mono (est hf hpos)⟩
  · intro f b hf
    obtain ⟨_, _, zp6⟩ := zb 6
    dsimp only
    rw [L_smul, ht.smul _ zp6]
    refine ⟨?_, ?_, (support_const_smul_subset _ _).trans zsupp⟩
    · rw [← smul_add, neg_add, ← add_assoc, add_neg_cancel, zero_add]
      exact U.smul_mem _ (U.neg_mem hg)
    rw [← smul_add, ← smul_sub,
      show w + -(L z + g) - T z = w - (L z + T z) - g by abel]
    exact (hz.smul' _).mono ((est hf hδ).trans
      (mul_le_mul_of_nonneg_right hδε.le hf.nonneg))

lemma zero (ht : LowerOrder T) (hu : Columns D U)
    (hd : ColumnDensity T D U) : Liftable T D U 0 := by
  have h0 : (0 : Source → Source) = fun _ => (0 : ℝ) • (0 : Source) := by
    funext
    rw [zero_smul]
    rfl
  rw [h0]
  refine rank_one (w := 0) ht hu hd (isPeriodic_const _) contDiff_const ?_
    (fun _ => 0) ?_ zero_lt_one ?_
  · rw [tsupport_zero]
    exact empty_subset _
  · exact fun _ _ => (sub_self _).symm
  · intro _ _ hf
    rw [abs_zero, one_mul]
    exact hf.nonneg

lemma sum (ht : LowerOrder T) (hu : Columns D U)
    (hd : ColumnDensity T D U)
    {ι : Type} (s : Finset ι) (H : ι → Source → Source)
    (h : ∀ i, Liftable T D U (H i)) :
    Liftable T D U (fun f x => ∑ i ∈ s, H i f x) := by
  have e : (fun f x => ∑ i ∈ s, H i f x) = ∑ i ∈ s, H i := by
    funext f x
    rw [Finset.sum_apply, Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction H _ (fun _ _ => add ht) (zero ht hu hd) (fun i _ => h i)

open MeasureTheory

/-- Each real component in the Fourier truncation. -/
lemma mode_lift (ht : LowerOrder T) (hu : Columns D U)
    (hd : ColumnDensity T D U) (h : BasePair P B)
    (hp : IsPeriodic χ) (hs : ContDiff ℝ ∞ χ) (hχ : tsupport χ ⊆ interior D)
    (q : V 3 → ℝ) (qp : IsPeriodic q) (qs : ContDiff ℝ ∞ q) (qb : ∀ x, ‖q x‖ ≤ 1) :
    Liftable T D U (fun f x => χ x • q x • ∫ y, q y • B f y ∂vol) := by
  obtain ⟨C, hC, hb⟩ := h.B_bound 6 le_rfl
  let v f := ∫ y, q y • B f y ∂vol
  have vi {f a} (hf : HBall 6 f a) : Integrable (fun y => q y • B f y) vol :=
    integrable_vol (qs.continuous.smul (hb hf).continuous)
  have va {f g a b} (hf : HBall 6 f a) (hg : HBall 6 g b) :
      v (f - g) = v f - v g := by
    unfold v
    rw [h.B_sub hf hg, ← integral_sub (vi hf) (vi hg)]
    simp only [Pi.sub_apply, smul_sub]
  have vb {f a} (hf : HBall 6 f a) : ‖v f‖ ≤ embConst * (C * a) := by
    have he (y : V 3) : ‖q y • B f y‖ ≤ embConst * (C * a) := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (qb y)).trans
        ((hb hf).norm_le (by decide) y)
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := vol) (Eventually.of_forall he)
  -- Expand in a fixed basis of the value space.
  let e := Module.finBasis ℝ (ℝ × V 3)
  let w i x := χ x • q x • e i
  let H i f := (e.repr (v f) i) • w i
  have eq : (fun f x => χ x • q x • v f) = fun f x => ∑ i, H i f x := by
    funext f x
    nth_rw 1 [← e.sum_repr (v f)]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm (q x), smul_comm (χ x)]
    rfl
  rw [eq]
  refine sum ht hu hd _ H fun i => ?_
  let l := (e.coord i).toContinuousLinearMap
  have hc := mul_pos (add_pos_of_nonneg_of_pos (norm_nonneg l) zero_lt_one)
    (mul_pos embConst_pos hC)
  refine rank_one (w := w i) ht hu hd ?_ (hs.smul (qs.smul contDiff_const)) ?_
    (fun f => l (v f)) ?_ hc ?_
  · intro x n
    unfold w
    rw [hp x n, qp x n]
  · exact (tsupport_smul_subset_left χ _).trans hχ
  · intro f g _ _ hf hg
    rw [va hf hg, map_sub]
  · intro f _ hf
    rw [mul_assoc, mul_assoc, ← Real.norm_eq_abs]
    exact (l.le_opNorm _).trans (mul_le_mul
      (le_add_of_nonneg_right zero_le_one) (vb hf) (norm_nonneg _)
      (add_nonneg (norm_nonneg l) zero_le_one))

lemma trunc_lift (ht : LowerOrder T) (hu : Columns D U)
    (hd : ColumnDensity T D U) (h : BasePair P B)
    (hp : IsPeriodic χ) (hs : ContDiff ℝ ∞ χ) (hχ : tsupport χ ⊆ interior D)
    (N : ℕ) : Liftable T D U (fun f => χ • truncate N (B f)) := by
  change Liftable T D U (fun f x => χ x • truncate N (B f) x)
  simp only [truncate, Finset.smul_sum]
  refine sum ht hu hd _ (fun n f x => χ x • modePart n (B f) x) fun n => ?_
  simp only [modePart, smul_add]
  exact add ht
    (mode_lift ht hu hd h hp hs hχ _ ((isPeriodic_mode n).comp Complex.re)
      (Complex.reCLM.contDiff.comp (contDiff_mode n))
      (fun x => (Complex.abs_re_le_norm _).trans_eq (norm_mode n x)))
    (mode_lift ht hu hd h hp hs hχ _ ((isPeriodic_mode n).comp Complex.im)
      (Complex.imCLM.contDiff.comp (contDiff_mode n))
      (fun x => (Complex.abs_im_le_norm _).trans_eq (norm_mode n x)))

/-- Localized smooth error: the high frequencies are small by regularization; treat low
frequencies by rank-one lifting. The cutoff ensures interior support. -/
lemma cutoff (ht : LowerOrder T) (hu : Columns D U)
    (hd : ColumnDensity T D U) (h : BasePair P B)
    (hp : IsPeriodic χ) (hs : ContDiff ℝ ∞ χ) (hχ : tsupport χ ⊆ interior D) :
    Liftable T D U (fun f => χ • B f) := by
  refine approx fun δ hδ => ?_
  obtain ⟨C, hC, hb⟩ := h.B_bound (6 + 1) (by decide)
  obtain ⟨M, hM, hm⟩ := mul_bound (ℝ × V 3) hp hs le_rfl
  obtain ⟨N, hN⟩ := exists_nat_gt (M * C / δ)
  have hN' : 0 < (N : ℝ) := (div_pos (mul_pos hM hC) hδ).trans hN
  have hsmall : M * C / N ≤ δ :=
    (div_le_iff₀' hN').mpr ((div_le_iff₀ hδ).mp hN.le)
  refine ⟨_, trunc_lift ht hu hd h hp hs hχ N, ?_⟩
  intro f a hf
  have he : HBall 6 (truncate N (B f) - B f) (C * a / N) :=
    (hb hf).truncate_error (Nat.cast_pos.mp hN')
  change HBall 6 (χ • B f - χ • truncate N (B f)) _
  rw [← smul_sub]
  refine (hm he.sub_swap).mono ?_
  rw [← mul_div_assoc, ← mul_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hsmall hf.nonneg

end Liftable

/-! ## Final assembly -/

/-- Supported parametrix with residual identity modulo auxiliary columns. -/
public theorem Param.column (ht : LowerOrder T) (hc : ConeFamily {D}) (hu : Columns D U)
    (hd : ColumnDensity T D U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P B, Parametrix T {D} (fun _ => ∅) ε P B ∧
      ∀ {f : Source} {b}, HBall 6 f b → support f ⊆ D → L (P f) + B f - f ∈ U := by
  obtain ⟨P, B, hp, a, ha, h⟩ := weak_one ht hc _ (half_pos he)
  obtain ⟨χ, χp, χs, χsupp, χ1⟩ := deep_cutoff (hc.periodic (mem_singleton D)) ha
  obtain ⟨R, S, hr, h'⟩ := Liftable.cutoff ht hu hd hp χp χs χsupp _ (half_pos he)
  have suff {f b} (hf : HBall 6 f b) (hs : support f ⊆ D) :
      support (P f + R f) ⊆ D ∧ support (χ • B f + S f) ⊆ D ∧
        L (P f + R f) + (χ • B f + S f) - f ∈ U := by
    have hd' := mem_singleton D
    obtain ⟨lh, _, sh⟩ := h hf
    obtain ⟨s, z⟩ := sh _ hd' hs
    obtain ⟨lh', _, s'⟩ := h' hf
    have sp : support (P f + R f) ⊆ D := (support_add _ _).trans (union_subset s s')
    -- On supported inputs we could have omitted the cutoff.
    have eq : χ • B f = B f := by
      funext x
      by_cases hx : x ∈ front D a
      · rw [Pi.smul_apply', z hx, Pi.zero_apply, smul_zero]
      · rw [Pi.smul_apply', χ1 hx, Pi.one_apply, one_smul]
    have spec : L (P f + R f) + (χ • B f + S f) - f ∈ U := by
      rw [eq, (hp.linear ht hr hf).1, add_add_add_comm, lh, one_smul, add_sub_cancel_left]
      exact lh'
    refine ⟨sp, ?_, spec⟩
    have sl := (L_support _).trans (closure_minimal sp (hc.closed hd'))
    have su := (subset_tsupport _).trans ((hu _ spec).2.2.trans interior_subset)
    apply compl_subset_compl.mp
    intro x hx
    have hz := notMem_support.mp (mt (@su x) hx)
    rw [Pi.sub_apply, Pi.add_apply, notMem_support.mp (mt (@sl x) hx),
      notMem_support.mp (mt (@hs x) hx), zero_add, sub_zero] at hz
    exact notMem_support.mpr hz
  refine ⟨_, _, ⟨(hp.output_mul χp χs).add hr, ?_, ?_⟩,
    fun hf hs => (suff hf hs).2.2⟩
  · intro f b hf
    rw [Pi.add_apply, Pi.add_apply, (hp.linear ht hr hf).2,
      add_comm (T (P f)), sub_add_eq_sub_sub]
    simpa only [← add_mul, add_halves] using (h' hf).2.1.sub' (h hf).2.1
  · intro D' hD f b hf hs
    have : D' = D := hD
    subst D'
    exact ⟨(suff hf hs).1, (suff hf hs).2.1, eqOn_empty ..⟩

public theorem Param.make : Param.API where
  full := by
    intro T ht D hc hd ε he
    obtain ⟨P, B, h, hspec⟩ := Param.column ht hc (columns_bot D)
      ((columnDensity_bot _ _).mpr hd) he
    refine ⟨_, _, h.toBasePair, h.small, ?_⟩
    intro D' hD f b hf hs
    obtain ⟨s, s', _⟩ := h.spec hD hf hs
    have : D' = D := hD
    subst D'
    exact ⟨s, s', fun x _ => congrFun (sub_eq_zero.mp
      (Submodule.mem_bot _ |>.mp (hspec hf hs))) x⟩
  directed := by
    intro _ ht _ hc _ he
    exact (weak_one ht hc).directed he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Constraint.Param.make

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
