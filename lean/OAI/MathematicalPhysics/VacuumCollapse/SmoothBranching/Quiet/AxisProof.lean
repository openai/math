module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.AxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Radial sign under perturbations

For the closed diamond chart.

The test near the collapsing tip only needs linear asymptotics for
the gradient of Ω there. Even in the frame case, this follows by a
mean value argument — apply it to the parallel tractor, not to dΩ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.AxisProof

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan CEFE _root_.Matrix _root_.Filter _root_.Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
  FastInstances.Normed
sb_fix_matrix

variable {ι : Type}

lemma choose_eventually {l : Filter ι} {X : Type} [Nonempty X] {P : ι → X → Prop}
    (h : ∀ᶠ i in l, ∃ x, P i x) : ∃ x : ι → X, ∀ᶠ i in l, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

lemma converges {X : Type} [TopologicalSpace X] {K : Set X} {u : Ultrafilter ι}
    (hK : IsCompact K) {x : ι → X} (hx : Tendsto x u (𝓝ˢ K)) :
    ∃ p ∈ K, Tendsto x u (𝓝 p) := by
  change ∃ p ∈ K, (u.map x : Filter X) ≤ 𝓝 p
  by_contra! h
  simp_rw [← Ultrafilter.disjoint_iff_not_le] at h
  exact Ultrafilter.disjoint_iff_not_le.mp (hK.disjoint_nhdsSet_right.mpr h) hx

variable {c : Cap} {K : Set (V 4)} {v : V 4}

abbrev α (c : Cap) (p : V 4) : V 4 := parts c.Ω p

lemma test (c : Cap) (p h : V 4) : fderiv ℝ c.Ω p h = h ⬝ᵥ α c p :=
  fderiv_apply_eq_sum_pd c.Ω p h

lemma crit (cap : PastShape c K v) : α c v = 0 := by
  funext j
  simp [α, parts, pd, cap.crit]

lemma hess (cap : PastShape c K v) (slice : Sliced (c.g v)) :
    ∃ b : ℝ, b < 0 ∧ ∀ j d, fderiv ℝ (pd j c.Ω) v d = b * (c.g v *ᵥ d) j := by
  obtain ⟨b, hb, eq⟩ := cap.hess
  refine ⟨b, hb, fun j d => ?_⟩
  have hz (j) : pd j c.Ω v = 0 := congrFun (crit cap) j
  rw [fderiv_apply_eq_sum_pd, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := congrArg (fun A : Mat 4 4 => A i j) eq
  simp [Coord.hessian, hz] at he
  rw [he, slice.isSymm.apply i j, smul_eq_mul]
  ring

/-- The strict sign in the linearized test. -/
lemma polar {g : Mat 4 4} (slice : Sliced g)
    (time : bil g (tx 1 0) (tx 1 0) < 0) {d : V 4}
    (hne : d ≠ 0) (hd : bil g d d = 0) : 0 < bil g (tx 0 (sp d)) d := by
  have hn : d 0 ≠ 0 := fun h => hne (slice.spacelikeTime d hd.le h)
  let x := tx 0 (sp d)
  have he : d - x = d 0 • tx 1 0 := by
    rw [sub_eq_iff_eq_add, ← tx_smul, ← tx_add, add_zero, mul_one, smul_zero, zero_add, tx_sp]
  have ht : bil g (d - x) (d - x) < 0 := by
    rw [he, bil_smul_smul]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) time
  rw [bil_sub_left, bil_sub_right, bil_sub_right, hd, bil_comm slice.isSymm d x] at ht
  have hs : 0 ≤ bil g x x := by
    by_cases e : x = 0
    · simp [e, bil]
    · exact (slice.bil_pos (tx_zero ..) e).le
  change 0 < bil g x d
  linarith only [hs, ht]

/-! ### Compactness test

Work along any ultrafilter specializing the given convergence.
Upgrade tightness of compacta to subnet-free convergence of points,
then check radial sign in the limit (after rescaling about the
vertex, in the collapsing case).
-/

structure Test (c : Cap) (K : Set (V 4)) (v : V 4) (u : Ultrafilter ι)
    (f : ι → Cap) (L : ι → Set (V 4)) (w : ι → V 4) : Prop where
  cap : PastShape c K v
  slice : Sliced (c.g v)
  caps : ∀ᶠ i in (u : Filter ι), PastShape (f i) (L i) (w i)
  tight : ∀ U ∈ 𝓝ˢ K, ∀ᶠ i in (u : Filter ι), L i ⊆ U
  sample {p : ι → V 4} {x} :
    (∀ᶠ i in (u : Filter ι), p i ∈ L i) → x ∈ K → Tendsto p u (𝓝 x) →
      Tendsto (fun i => (f i).g (p i)) u (𝓝 (c.g x)) ∧
      Tendsto (fun i => (f i).Ω (p i)) u (𝓝 (c.Ω x)) ∧
      Tendsto (fun i => α (f i) (p i)) u (𝓝 (α c x))
  linear {p : ι → V 4} {r : ι → ℝ} {d} :
    Tendsto w u (𝓝 v) → Tendsto p u (𝓝 v) →
    Tendsto (fun i => r i • (p i - w i)) u (𝓝 d) →
    ∀ j, Tendsto (fun i => r i * pd j (f i).Ω (p i)) u (𝓝 (fderiv ℝ (pd j c.Ω) v d))

lemma horiz {l : Filter ι} {p : ι → V 4} {x} (h : Tendsto p l (𝓝 x)) :
    Tendsto (fun i => tx 0 (sp (p i))) l (𝓝 (tx 0 (sp x))) :=
  ((continuous_const.tx continuous_sp).tendsto x).comp h

namespace Test
variable {u : Ultrafilter ι} {f : ι → Cap} {L : ι → Set (V 4)} {w : ι → V 4} {R : ℝ}
  (t : Test c K v u f L w)
local notation "ℓ" => (u : Filter ι)
include t

lemma point {p : ι → V 4} (hp : ∀ᶠ i in ℓ, p i ∈ L i) : ∃ x ∈ K, Tendsto p u (𝓝 x) :=
  converges t.cap.compact fun U hU =>
    ((t.tight U hU).and hp).mono fun _ h => h.1 h.2

lemma vertex : ∀ᶠ i in ℓ, w i ∈ L i := t.caps.mono fun _ hi => hi.vertex

lemma vertex_limit : Tendsto w u (𝓝 v) := by
  obtain ⟨x, hx, h⟩ := t.point t.vertex
  obtain ⟨-, ho, ha⟩ := t.sample t.vertex hx h
  have ho' : c.Ω x = 0 := tendsto_nhds_unique_of_eventuallyEq ho tendsto_const_nhds
    (t.caps.mono fun _ hi => hi.Ω_zero)
  have ha' : α c x = 0 := tendsto_nhds_unique_of_eventuallyEq ha tendsto_const_nhds
    (t.caps.mono fun _ hi => crit hi)
  by_cases e : x = v
  · rwa [← e]
  · have hpos : 0 < ((c.g x)⁻¹ *ᵥ α c x) 0 := (t.cap.scri hx e ho').1
    rw [ha', mulVec_zero] at hpos
    exact absurd hpos (lt_irrefl _)

variable {p : ι → V 4}

lemma collapse (star : AxisStar R c K v)
    (hp : ∀ᶠ i in ℓ, p i ∈ L i) (hne : ∀ᶠ i in ℓ, p i ≠ w i)
    (hz : ∀ᶠ i in ℓ, (f i).Ω (p i) = 0)
    (tp : Tendsto p u (𝓝 v)) :
    ∀ᶠ i in ℓ, tx 0 (sp (p i - w i)) ⬝ᵥ α (f i) (p i) < 0 := by
  let r i := ‖p i - w i‖⁻¹
  let dir i := r i • (p i - w i)
  have dir_mem : ∀ᶠ i in ℓ, dir i ∈ Metric.sphere 0 1 := by
    filter_upwards [hne] with i hi
    simp [dir, r, norm_smul, sub_ne_zero.mpr hi]
  obtain ⟨d, hd, td⟩ := converges (isCompact_sphere (0 : V 4) 1)
    ((tendsto_principal.mpr dir_mem).mono_right principal_le_nhdsSet)
  have dne : d ≠ 0 := by rintro rfl; simp at hd

  -- Normalized covector converges to a multiple of g d.
  obtain ⟨b, hb, eq⟩ := hess t.cap t.slice
  have ta : Tendsto (fun i => r i • α (f i) (p i)) u (𝓝 (b • (c.g v *ᵥ d))) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have tl := t.linear t.vertex_limit tp td j
    rw [eq] at tl
    exact tl

  -- Thus d is null.
  have tg := (t.sample hp t.cap.vertex tp).1
  have det := t.slice.det_ne
  have tn := (tg.matrix_inv det).matrix_mulVec ta
  rw [mulVec_smul (c.g v)⁻¹, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),
    one_mulVec] at tn
  have null : bil (c.g v) d d = 0 := by
    have hn : bil (c.g v) (b • d) (b • d) = 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq (tg.bil tn tn) tendsto_const_nhds ?_
      filter_upwards [t.caps, hp, hne, hz] with i cap hm hm' hzero
      rw [mulVec_smul, bil_smul_smul]
      exact mul_eq_zero_of_right _ (cap.scri hm hm' hzero).2
    rw [bil_smul_smul] at hn
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ hb.ne)

  have neg : tx 0 (sp d) ⬝ᵥ b • (c.g v *ᵥ d) < 0 := by
    rw [dotProduct_smul]
    exact mul_neg_of_neg_of_pos hb (polar t.slice star.timelike dne null)
  filter_upwards [((horiz td).dotProduct ta).eventually (gt_mem_nhds neg)] with i hi
  have hh : tx 0 (sp (dir i)) = r i • tx 0 (sp (p i - w i)) := by
    rw [← tx_smul, mul_zero, ← sp_smul]
  rw [hh, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hi
  exact lt_of_not_ge fun hn => hi.not_ge (mul_nonneg (mul_self_nonneg _) hn)

lemma radial (star : AxisStar R c K v) :
    ∀ᶠ i in ℓ, ∀ p ∈ L i, p ≠ w i → (f i).Ω p = 0 →
      tx 0 (sp (p - w i)) ⬝ᵥ α (f i) p < 0 := by
  by_contra! h
  obtain ⟨p, hp'⟩ := choose_eventually h
  rw [eventually_and, eventually_and, eventually_and] at hp'
  obtain ⟨hp, hne, hz, bad⟩ := hp'
  obtain ⟨x, hx, tp⟩ := t.point hp
  have good : ∀ᶠ i in ℓ, tx 0 (sp (p i - w i)) ⬝ᵥ α (f i) (p i) < 0 := by
    by_cases e : x = v
    · exact t.collapse star hp hne hz (e ▸ tp)
    obtain ⟨-, ho, ta⟩ := t.sample hp hx tp
    have neg := star.radial hx e (tendsto_nhds_unique_of_eventuallyEq ho tendsto_const_nhds hz)
    rw [test, ← sp_sub] at neg
    exact ((horiz (tp.sub t.vertex_limit)).dotProduct ta).eventually (gt_mem_nhds neg)
  obtain ⟨_, h₁, h₂⟩ := (good.and bad).exists
  exact h₁.not_ge h₂

lemma stable (star : AxisStar R c K v) : ∀ᶠ i in ℓ, AxisStar R (f i) (L i) (w i) := by
  have tr := ((continuous_rad.comp continuous_sp).tendsto v).comp t.vertex_limit
  have tg := (t.sample t.vertex t.cap.vertex t.vertex_limit).1
  filter_upwards [tr.eventually (gt_mem_nhds star.range),
    (tg.bil tendsto_const_nhds tendsto_const_nhds).eventually (gt_mem_nhds star.timelike),
    t.radial star] with i hr ht hp
  refine ⟨hr, ht, fun {p} hx hne hz => ?_⟩
  rw [test, ← sp_sub]
  exact hp p hx hne hz

end Test

/-! ### Scalar secant limit -/

variable {l : Filter ι} {w p : ι → V 4} {r : ι → ℝ} {d : V 4}

lemma secant {f : ι → V 4 → ℝ} {F : V 4 → ℝ}
    (diff : ∀ᶠ z in l ×ˢ 𝓝 v, DifferentiableAt ℝ (f z.1) z.2)
    (grad : ∀ (z : ι → V 4), Tendsto z l (𝓝 v) → ∀ j,
      Tendsto (fun i => pd j (f i) (z i)) l (𝓝 (pd j F v)))
    (tw : Tendsto w l (𝓝 v)) (tp : Tendsto p l (𝓝 v))
    (td : Tendsto (fun i => r i • (p i - w i)) l (𝓝 d)) :
    Tendsto (fun i => r i * (f i (p i) - f i (w i))) l (𝓝 (fderiv ℝ F v d)) := by
  have hmv : ∀ᶠ i in l, ∃ z ∈ segment ℝ (w i) (p i),
      f i (p i) - f i (w i) = fderiv ℝ (f i) z (p i - w i) := by
    obtain ⟨A, hA, U, hU, h⟩ := eventually_prod_iff.mp diff
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hU
    have hb := Metric.ball_mem_nhds v hε
    filter_upwards [hA, tw hb, tp hb] with i hi hw hp
    exact domain_mvt (fun _ hx => (h hi (hs hx)).hasFDerivAt.hasFDerivWithinAt)
      (convex_ball v ε) hw hp
  obtain ⟨z, hz⟩ := choose_eventually hmv
  have tz : Tendsto z l (𝓝 v) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hb := Metric.ball_mem_nhds v hε
    filter_upwards [hz, tw hb, tp hb] with i hi hw hp
    exact (convex_ball v ε).segment_subset hw hp hi.1
  have t : Tendsto (fun i => fderiv ℝ (f i) (z i) (r i • (p i - w i))) l
      (𝓝 (fderiv ℝ F v d)) := by
    simp_rw [fderiv_apply_eq_sum_pd]
    exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp td j).smul (grad z tz j)
  exact t.congr' (hz.mono fun _ hi => by beta_reduce; rw [hi.2, map_smul, smul_eq_mul])

/-! ### Smooth case -/

lemma tends_pd {n : WithTop ℕ∞} {f : ι → V 4 → ℝ} {F : V 4 → ℝ}
    (h : TendsCAt (n+1) l f F v) (j : Fin 4) :
    TendsCAt n l (fun i => pd j (f i)) (pd j F) v :=
  (h.fderiv_right le_rfl).andThen
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.contDiffAt.tendsCAt

variable {f : ι → Cap} {L : ι → Set (V 4)}

lemma smooth_linear (caps : ∀ᶠ i in l, PastShape (f i) (L i) (w i))
    (h : TendsCAt 2 l (fun i => (f i).Ω) c.Ω v)
    (tw : Tendsto w l (𝓝 v)) (tp : Tendsto p l (𝓝 v))
    (td : Tendsto (fun i => r i • (p i - w i)) l (𝓝 d)) (j : Fin 4) :
    Tendsto (fun i => r i * pd j (f i).Ω (p i)) l (𝓝 (fderiv ℝ (pd j c.Ω) v d)) := by
  have t := tends_pd (n := 1) h j
  have diff := (t.eventually_contDiffAt le_rfl (by decide)).mono fun _ hz =>
    hz.differentiableAt (by decide)
  refine (secant diff (fun z tz k => (tends_pd (n := 0) t k).tendsto_apply tz) tw tp td).congr' ?_
  filter_upwards [caps] with i hi
  rw [show pd j (f i).Ω (w i) = 0 from congrFun (crit hi) j, sub_zero]

lemma strong {R} (cap : PastShape c K v) (star : AxisStar R c K v)
    (slice : Sliced (c.g v))
    (tight : ∀ U ∈ 𝓝ˢ K, ∀ᶠ i in l, L i ⊆ U)
    (caps : ∀ᶠ i in l, PastShape (f i) (L i) (w i))
    (metric : ∀ x ∈ K, TendsCAt 2 l (fun i => (f i).g) c.g x)
    (scale : ∀ x ∈ K, TendsCAt 2 l (fun i => (f i).Ω) c.Ω x) :
    ∀ᶠ i in l, AxisStar R (f i) (L i) (w i) := by
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  refine Test.stable ⟨cap, slice, hu caps, fun U hU => hu (tight U hU), ?_, ?_⟩ star
  · intro p x _ hx tp
    have t := (scale x hx).filter_mono hu
    exact ⟨((metric x hx).filter_mono hu).tendsto_apply tp, t.tendsto_apply tp,
      tendsto_pi_nhds.mpr fun j => (tends_pd (n := 1) t j).tendsto_apply tp⟩
  · exact smooth_linear (hu caps) ((scale v cap.vertex).filter_mono hu)

/-! ### Low regularity case

Write the tractor in six-vector form `I`. Its first component
is Ω. Parallelism gives convergence of ∂I, since both I and
the frame connection A converge.

Crucially, not only is ∂ⱼΩ the top component of −Aⱼ I,
we can replace I here by I minus its value at the vertex.
This allows a linear asymptotic at the vertex without
convergence of ∂A.
-/

namespace Low
variable {u : V 4 → FrameData} {x : V 4}

def tr (a : FrameData) : V 6 := a.1.vec
def conn (a : FrameData) (j : Fin 4) := (a.2 j).mat

lemma tr_cd (h : FrameAt c u x) : ContDiffAt ℝ 2 (fun y => tr (u y)) x :=
  Tcr.cd_vec h.cd.fst

lemma parallel (h : FrameAt c u x) (k : Fin 6) (j : Fin 4) :
    pd j (fun y => tr (u y) k) x = -(conn (u x) j *ᵥ tr (u x)) k := by
  have he : pd j (fun y => (u y).1) x = -((u x).2 j).act (u x).1 :=
    eq_neg_of_add_eq_zero_left (congrFun h.parallel j)
  have hp : pd j (fun y => tr (u y)) x = -(conn (u x) j *ᵥ tr (u x)) := by
    refine (pd_clm_comp Tcr.vecCL (h.cd.fst.differentiableAt (by decide))).trans ?_
    rw [he, map_neg, conn, tr, TAlg.mulVec_vec]
    rfl
  rw [pd_apply ((tr_cd h).differentiableAt (by decide)), hp]
  rfl

abbrev Good (c : Cap) (u : V 4 → FrameData) (x : V 4) :=
  ∀ᶠ y in 𝓝 x, FrameAt c u y

lemma scale (h : Good c u x) : c.Ω =ᶠ[𝓝 x] fun y => tr (u y) 0 :=
  h.mono fun _ hy => hy.Ω

lemma pd_scale (h : Good c u x) (j : Fin 4) :
    pd j c.Ω x = -(conn (u x) j *ᵥ tr (u x)) 0 :=
  (scale h).pd_eq.trans (parallel h.self_of_nhds 0 j)

/-- Even with the connection sampled elsewhere, its action on the
vertex tractor has zero top component. -/
lemma annihilate (cap : PastShape c K v) (h : Good c u v) (a : TAlg) :
    (a.mat *ᵥ tr (u v)) 0 = 0 := by
  let M := legsMat (legs (u v).2)
  have det : Mᵀ.det ≠ 0 := by
    have hg := h.self_of_nhds.sliced.det_ne
    rw [h.self_of_nhds.metric, det_pull] at hg
    rw [det_transpose]
    exact (pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (left_ne_zero_of_mul hg)

  have hz : tr (u v) 0 = 0 := (scale h).self_of_nhds.symm.trans cap.Ω_zero
  let P := eta 4 *ᵥ middle (tr (u v))
  have he (b : TAlg) : (b.mat *ᵥ tr (u v)) 0 = -(b.e ⬝ᵥ P) := by
    rw [TAlg.mulVec_top, hz, mul_zero, zero_sub, mdot_eq_bil, bil]
  have hp : P = 0 := by
    apply mulVec_injective_iff_det_ne.mpr det
    rw [mulVec_zero]
    funext j
    have hc : pd j c.Ω v = 0 := congrFun (crit cap) j
    rw [pd_scale h, conn, he, neg_neg] at hc
    exact hc
  rw [he, hp, dotProduct_zero, neg_zero]

lemma tr_limit {a : FrameData} {z : ι → FrameData} (t : Tendsto z l (𝓝 a)) :
    Tendsto (fun i => tr (z i)) l (𝓝 (tr a)) :=
  (Tcr.vecCL.continuous.tendsto _).comp t.fst_nhds

lemma conn_limit {a : FrameData} {z : ι → FrameData} (t : Tendsto z l (𝓝 a)) (j : Fin 4) :
    Tendsto (fun i => conn (z i) j) l (𝓝 (conn a j)) :=
  (TAlg.matCL.continuous.tendsto _).comp (tendsto_pi_nhds.mp t.snd_nhds j)

lemma coframe_limit {a : FrameData} {z : ι → FrameData} (t : Tendsto z l (𝓝 a)) :
    Tendsto (fun i => legsMat (legs (z i).2)) l (𝓝 (legsMat (legs a.2))) :=
  tendsto_matrix.mpr fun k j =>
    tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp t.snd_nhds j).snd_nhds.fst_nhds) k

variable {a : ι → V 4 → FrameData}

lemma sample (h : Good c u x)
    (ha : ∀ᶠ i in l, Good (f i) (a i) (p i))
    (t : Tendsto (fun i => a i (p i)) l (𝓝 (u x))) :
    Tendsto (fun i => (f i).g (p i)) l (𝓝 (c.g x)) ∧
    Tendsto (fun i => (f i).Ω (p i)) l (𝓝 (c.Ω x)) ∧
    Tendsto (fun i => α (f i) (p i)) l (𝓝 (α c x)) := by
  refine ⟨?_, ?_, tendsto_pi_nhds.mpr fun j => ?_⟩
  · rw [h.self_of_nhds.metric]
    exact (tendsto_const_nhds.pull (coframe_limit t)).congr'
      (ha.mono fun _ hi => hi.self_of_nhds.metric.symm)
  · rw [(scale h).self_of_nhds]
    exact (tendsto_pi_nhds.mp (tr_limit t) 0).congr'
      (ha.mono fun _ hi => (scale hi).self_of_nhds.symm)
  · change Tendsto _ _ (𝓝 (pd j c.Ω x))
    rw [pd_scale h]
    exact (tendsto_pi_nhds.mp ((conn_limit t j).matrix_mulVec (tr_limit t)) 0).neg.congr'
      (ha.mono fun _ hi => (pd_scale hi j).symm)

def derivative (u : V 4 → FrameData) (v d : V 4) : V 6 :=
  fun k => fderiv ℝ (fun y => tr (u y) k) v d

lemma linear_value (h : Good c u v)
    (caps : ∀ᶠ i in l, PastShape (f i) (L i) (w i))
    (ha : ∀ᶠ z in l ×ˢ 𝓝 v, Good (f z.1) (a z.1) z.2)
    (t : Tendsto (fun z => a z.1 z.2) (l ×ˢ 𝓝 v) (𝓝 (u v)))
    (tw : Tendsto w l (𝓝 v)) (tp : Tendsto p l (𝓝 v))
    (td : Tendsto (fun i => r i • (p i - w i)) l (𝓝 d)) (j : Fin 4) :
    Tendsto (fun i => r i * pd j (f i).Ω (p i)) l
      (𝓝 (-(conn (u v) j *ᵥ derivative u v d) 0)) := by
  have sec : Tendsto (fun i => r i • (tr (a i (p i)) - tr (a i (w i)))) l
      (𝓝 (derivative u v d)) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    refine secant (f := fun i y => tr (a i y) k) ?_ ?_ tw tp td
    · exact ha.mono fun _ hi =>
        (contDiffAt_pi.mp (tr_cd hi.self_of_nhds) k).differentiableAt (by decide)
    · intro z tz m
      rw [parallel h.self_of_nhds k m]
      have hz := tendsto_id.prodMk tz
      have tn := t.comp hz
      exact (tendsto_pi_nhds.mp ((conn_limit tn m).matrix_mulVec (tr_limit tn)) k).neg.congr'
        ((hz.eventually ha).mono fun _ hi => (parallel hi.self_of_nhds k m).symm)
  have cp : Tendsto (fun i => conn (a i (p i)) j) l (𝓝 (conn (u v) j)) :=
    conn_limit (t.comp (tendsto_id.prodMk tp)) j
  refine (tendsto_pi_nhds.mp (cp.matrix_mulVec sec) 0).neg.congr' ?_
  filter_upwards [caps, (tendsto_id.prodMk tw).eventually ha,
    (tendsto_id.prodMk tp).eventually ha] with i hi hw hp
  simp only [id_eq] at hw hp
  rw [mulVec_smul, mulVec_sub, Pi.smul_apply, Pi.sub_apply, pd_scale hp,
    conn, annihilate hi hw, sub_zero, smul_eq_mul, mul_neg]

/-- Identify this linear limit using the constant family on rays. -/
lemma identify (cap : PastShape c K v) (h : Good c u v) (d : V 4) (j : Fin 4) :
    fderiv ℝ (pd j c.Ω) v d = -(conn (u v) j *ᵥ derivative u v d) 0 := by
  have cd : ContDiffAt ℝ 2 c.Ω v :=
    (contDiffAt_pi.mp (tr_cd h.self_of_nhds) 0).congr_of_eventuallyEq (scale h)
  let l := 𝓝[>] (0 : ℝ)
  have tp : Tendsto (fun t : ℝ => v + t • d) l (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).add
      ((show Tendsto (fun t => t) l (𝓝 0) from nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := d)))
  have td : Tendsto (fun t : ℝ => t⁻¹ • (v + t • d - v)) l (𝓝 d) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  have caps : ∀ᶠ _ in l, PastShape c K v := Eventually.of_forall fun _ => cap
  refine tendsto_nhds_unique (smooth_linear caps cd.tendsCAt tendsto_const_nhds tp td j)
    (linear_value h caps (a := fun _ => u) (tendsto_snd.eventually h.eventually_nhds)
      (h.self_of_nhds.cd.continuousAt.tendsto.comp tendsto_snd) tendsto_const_nhds tp td j)

lemma nonneg_time (cap : PastShape c K v) (hx : x ∈ K) : 0 ≤ x 0 := by
  by_cases e : x = v
  · exact e ▸ cap.time_pos.le
  · exact ((cap.local_iff hx e).self_of_nhds.mp hx).1

lemma uniform {R} (cap : PastShape c K v) (star : AxisStar R c K v)
    (frame : ∀ x ∈ K, Good c u x)
    {U : Set (V 4)} (hU : U ∈ 𝓝ˢ K) :
    ∃ δ > 0, ∀ f L w (a : V 4 → FrameData),
      PastShape f L w → L ⊆ Metric.thickening δ K →
      (∀ x ∈ U, 0 ≤ x 0 → Good f a x ∧ dist (a x) (u x) < δ) →
      AxisStar R f L w := by
  by_contra! h
  obtain ⟨δ, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f L w a caps near close bad using fun i => h (δ i) (pos i)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have tδ : Tendsto δ l (𝓝 0) := lim.mono_left (Ultrafilter.of_le _)

  -- Transfer the C⁰ bound to converging samples (and product filters).
  have compare {J : Type} {m : Filter J} {i : J → ℕ} {x : V 4} {p : J → V 4}
      (hi : Tendsto i m l) (hx : x ∈ K)
      (tp : Tendsto p m (𝓝 x)) (hp : ∀ᶠ j in m, 0 ≤ p j 0) :
      (∀ᶠ j in m, Good (f (i j)) (a (i j)) (p j)) ∧
      Tendsto (fun j => a (i j) (p j)) m (𝓝 (u x)) := by
    have hu : ∀ᶠ j in m, p j ∈ U := tp (nhds_le_nhdsSet hx hU)
    have hc := (frame x hx).self_of_nhds.cd.continuousAt
    refine ⟨(hu.and hp).mono fun _ hj => (close _ _ hj.1 hj.2).1,
      (hc.tendsto.comp tp).congr_dist
        (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tδ.comp hi))⟩
    filter_upwards [hu, hp] with j hj hj'
    rw [dist_comm]
    exact (close _ _ hj hj').2.le

  have hv := frame v cap.vertex
  have test : Test c K v l f L w := by
    refine ⟨cap, hv.self_of_nhds.sliced, Eventually.of_forall caps, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨ε, hε, hsub⟩ := (Metric.hasBasis_nhdsSet_thickening cap.compact).mem_iff.mp hS
      exact (tδ.eventually (ge_mem_nhds hε)).mono fun i hi =>
        (near i).trans ((Metric.thickening_mono hi K).trans hsub)
    · intro p x hp hx tp
      obtain ⟨ha, ta⟩ := compare tendsto_id hx tp
        (hp.mono fun i => nonneg_time (caps i))
      exact sample (frame x hx) ha ta
    · intro p r d tw tp td j
      have pos : ∀ᶠ x in 𝓝 v, 0 ≤ x 0 :=
        ((continuous_apply 0).tendsto v).eventually (le_mem_nhds cap.time_pos)
      obtain ⟨ha, ta⟩ := compare tendsto_fst cap.vertex tendsto_snd (tendsto_snd.eventually pos)
      rw [identify cap hv]
      exact linear_value hv (Eventually.of_forall caps) ha ta tw tp td j
  obtain ⟨i, hi⟩ := (test.stable star).exists
  exact bad i hi

end Low

public theorem makeAPI [Pole] : AxisStarAPI where
  strong {_ _ _ _} cap star slice {_ _ _ _ _} tight caps metric scale :=
    strong cap star slice tight caps metric scale
  persists {c K v u R} cap star frame {U} hU := by
    obtain ⟨δ, hδ, hs⟩ := Low.uniform cap star frame hU
    obtain ⟨ε, hε, hp⟩ := Pole.persists cap frame
      (inter_mem hU (Metric.thickening_mem_nhdsSet K hδ))
    refine ⟨min δ ε, lt_min hδ hε, fun c' u' base frame' close => ?_⟩
    obtain ⟨K', v', cap', sub, same⟩ := hp c' u'
      (fun p h => base p h.1) (fun p h => frame' p h.1)
      (fun p h ht => (lt_min_iff.mp (close p h.1 ht)).2)
    exact ⟨K', v', cap', hs _ _ _ u' cap' (sub.trans inter_subset_right)
      (fun p h ht => ⟨frame' p h ht, (lt_min_iff.mp (close p h ht)).1⟩),
      sub.trans inter_subset_left, same⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.AxisProof.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.AxisProof
