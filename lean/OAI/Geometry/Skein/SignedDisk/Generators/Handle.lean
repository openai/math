import OAI.Geometry.Skein.SignedDisk.Generators.Folding
import OAI.Topology.LinkEuler

/-!
An explicit surface with one handle has the connectedness and Euler characteristic required of a dot
movie.
-/

/-! Planar regions for an explicit handle. A square, a disc, and two holes. Smooth function with
two regular levels. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

namespace Handle

open Metric

/-- Compact connected piece and its Euler. -/
structure HasEulerChar (S : Set ℂ) (n : ℤ) : Prop where
  compact : IsCompact S
  conn : IsConnected S
  count : Topology.AlexanderSpanier.HasEuler S n

lemma hasEulerChar_disc (c : ℂ) (r : ℝ) (p : 0 < r) :
    HasEulerChar (closedBall c r) 1 :=
  ⟨isCompact_closedBall .., isConnected_closedBall p.le,
    Topology.AlexanderSpanier.hasEuler_convex (isCompact_closedBall ..) (convex_closedBall ..)
      ⟨c, mem_closedBall_self p.le⟩⟩

lemma hasEulerChar_sphere (c : ℂ) (r : ℝ) (p : 0 < r) :
    HasEulerChar (sphere c r) 0 := by
  let : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
  have unit : Topology.AlexanderSpanier.HasEuler (sphere (0 : ℂ) 1) 0 :=
    Topology.NeighborhoodRetract.hasEuler_oneManifold _
  refine ⟨isCompact_sphere ..,
    isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ p.le,?_⟩
  let f (z : ℂ) := c + r • z

  have b : BijOn f (sphere 0 1) (sphere c r) := by
    refine ⟨?_, fun _ _ _ _ e => smul_right_injective ℂ p.ne' (add_left_cancel e), ?_⟩
    · rintro z mz
      rw [mem_sphere, dist_eq_norm]
      unfold f; rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.mp mz,
        Real.norm_of_nonneg p.le, mul_one]
    · intro z mz
      rw [mem_sphere, dist_eq_norm] at mz
      refine ⟨r⁻¹ • (z-c), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, mz,
          norm_inv, Real.norm_of_nonneg p.le, inv_mul_cancel₀ p.ne']
      · unfold f; rw [smul_inv_smul₀ p.ne', add_sub_cancel]
  exact Topology.AlexanderSpanier.hasEuler_homeomorph
    (Continuous.homeoOfEquivCompactToT2 (f := b.equiv _)
      (((show Continuous f by unfold f; fun_prop).comp continuous_subtype_val).subtype_mk _))
    unit

private lemma conn_remains {B C : Set ℂ} (b : IsClosed B) (c : IsClosed C)
    (h : IsConnected (B ∪ C)) (k : IsConnected (B ∩ C)) : IsConnected B := by
  refine ⟨k.nonempty.mono inter_subset_left, isPreconnected_closed_iff.mpr ?_⟩
  intro u v hu hv cover l r
  by_contra n
  have step {u v : Set ℂ} (hu : IsClosed u) (hv : IsClosed v)
      (cover : B ⊆ u ∪ v) (l : (B ∩ u).Nonempty) (r : (B ∩ v).Nonempty)

      (n : ¬ (B ∩ (u ∩ v)).Nonempty) :
      (B ∩ C ∩ u).Nonempty := by
    obtain ⟨x, _, ⟨xb, xu⟩, m⟩ := isPreconnected_closed_iff.mp h.isPreconnected
      (B ∩ u) (v ∪ C) (b.inter hu) (hv.union c)
      (by
        rintro z (m|m)
        · rcases cover m with p|p
          · exact .inl ⟨m, p⟩
          · exact .inr (.inl p)
        exact .inr (.inr m))
      (l.mono fun _ m => ⟨.inl m.1, m⟩)
      (r.mono fun _ m => ⟨.inl m.1, .inl m.2⟩)
    rcases m with xv|xc
    · exact (n ⟨x, xb, xu, xv⟩).elim
    exact ⟨x, ⟨xb, xc⟩, xu⟩
  obtain ⟨x, bx, w⟩ := isPreconnected_closed_iff.mp k.isPreconnected
    u v hu hv (inter_subset_left.trans cover)
    (step hu hv cover l r n)
    (step hv hu (by rwa [union_comm]) r l (by rwa [inter_comm v]))
  exact n ⟨x, bx.1, w⟩

lemma HasEulerChar.punch {S n} (h : HasEulerChar S n) {c : ℂ} {r : ℝ} (p : 0 < r)
    (sub : closedBall c r ⊆ S) :
    HasEulerChar (S \ ball c r) (n-1) := by
  let B := S \ ball c r
  let C := closedBall c r
  have eq : B ∪ C = S := by

    refine Subset.antisymm (union_subset sdiff_subset sub) ?_
    intro x m; by_cases t : x ∈ ball c r
    · exact .inr (ball_subset_closedBall t)
    exact .inl ⟨m, t⟩
  have i : B ∩ C = sphere c r := by
    ext z; rw [mem_sphere]
    exact ⟨fun m => (mem_closedBall.mp m.2).antisymm (le_of_not_gt m.1.2),
      fun e => ⟨⟨sub (mem_closedBall.mpr e.le), not_lt.mpr e.ge⟩,
        mem_closedBall.mpr e.le⟩⟩
  have k : HasEulerChar (B ∩ C) 0 := i.symm ▸ hasEulerChar_sphere _ _ p
  have b : IsCompact B := h.compact.inter_right isOpen_ball.isClosed_compl
  have j := hasEulerChar_disc c r p
  refine ⟨b, conn_remains b.isClosed j.compact.isClosed (eq.symm ▸ h.conn) k.conn, ?_⟩
  have t := Topology.AlexanderSpanier.hasEuler_sdiff sub j.compact h.compact j.count h.count
  rw [show S \ closedBall c r = B \ (B ∩ C) by
    change S \ C = _
    rw [← eq]; ext; simp] at t
  simpa using Topology.AlexanderSpanier.hasEuler_of_sdiff inter_subset_left k.compact b k.count t

def field : Set ℂ := {z | z.re ∈ band ∧ z.im ∈ band}

lemma field_hasEulerChar : HasEulerChar field 1 := by
  have eq : field = Complex.equivRealProdCLM ⁻¹' (band ×ˢ band) := rfl
  have v : Convex ℝ field := by
    rw [eq]; exact ((convex_Icc ..).prod (convex_Icc ..)).linear_preimage
      Complex.equivRealProdCLM.toContinuousLinearMap.toLinearMap
  have k : IsCompact field :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  have n : field.Nonempty := ⟨0, by norm_num [field, band]⟩
  exact ⟨k, ⟨n, v.isPreconnected⟩, Topology.AlexanderSpanier.hasEuler_convex k v n⟩

def inside (c : ℂ) (r : ℝ) (z : ℂ) :=
  (dist z c/r)^2 - 1

lemma inside_cd (c r) : ContDiff ℝ ∞ (inside c r) := by
  unfold inside
  simp_rw [div_pow, dist_eq_norm]
  exact (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _).sub
    contDiff_const

def radialTransition (lo m hi d : ℝ) :=
  (1-cut d-cut (-d))*(m-d) + cut d * lo + cut (-d)*hi

def wave (c : ℂ) (r lo m hi : ℝ) := radialTransition lo m hi ∘ inside c r

lemma wave_cd (c r lo m hi) : ContDiff ℝ ∞ (wave c r lo m hi) := by
  have : ContDiff ℝ ∞ cut :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (show ContDiff ℝ ∞ (radialTransition lo m hi) by unfold radialTransition; fun_prop).comp
    (inside_cd ..)

variable {lo m hi r d : ℝ} {z v : ℂ}

lemma wave_far (p : 0 < r) (far : 3/2 * r ≤ dist z v) :
    wave v r lo m hi z = lo := by
  have h : 1/2 ≤ inside v r z := by
    have := (le_div_iff₀ p).mpr far
    unfold inside; nlinarith
  simp [wave, radialTransition, cut_right h, cut_left (show -(inside v r z) ≤ 1/4 by linarith)]

lemma wave_inner (p : 0 < r) (near : dist z v ≤ r/2) :
    wave v r lo m hi z = hi := by
  have h : 1/2 ≤ -(inside v r z) := by
    have : dist z v/r ≤ 1/2 := (div_le_iff₀ p).mpr (by linarith)
    unfold inside; nlinarith [div_nonneg (dist_nonneg (x := z) (y := v)) p.le]
  simp [wave, radialTransition, cut_right h, cut_left (show inside v r z ≤ 1/4 by linarith)]

lemma wave_spec (p : 0 < r) (l : lo ≤ m-1) (u : m+1 ≤ hi) (v z : ℂ) :
    wave v r lo m hi z ∈ Icc lo hi ∧
    (m ≤ wave v r lo m hi z ↔ dist z v ≤ r) ∧
    (wave v r lo m hi z ≤ m ↔ r ≤ dist z v) := by
  have n : 0 ≤ dist z v / r := by positivity
  have a : dist z v ≤ r ↔ inside v r z ≤ 0 := by
    rw [← div_le_one p, inside]; constructor <;> intro <;> nlinarith [sq_nonneg (1-dist z v/r)]
  have b : r ≤ dist z v ↔ 0 ≤ inside v r z := by
    rw [← one_le_div p, inside]
    constructor
    · intro; nlinarith
    · intro; by_contra!; nlinarith
  rw [a, b, wave, comp_apply]
  generalize inside v r z = d
  have g (x) : 0 ≤ cut x := Real.smoothTransition.nonneg _
  have t (x) : cut x ≤ 1 := Real.smoothTransition.le_one _
  rw [mem_Icc, radialTransition]
  rcases lt_trichotomy 0 d with h|h|h
  · rw [cut_left (t := -d) (by linarith)]
    by_cases f : 1/2 ≤ d
    · rw [cut_right f]; simp; constructor <;> grind
    push Not at f
    have k : (1-cut d-0)*(m-d) + cut d*lo + 0*hi < m := by nlinarith [g d]
    exact ⟨⟨by nlinarith [t d], by linarith⟩,
      iff_of_false k.not_ge h.not_ge, iff_of_true k.le h.le⟩
  · subst d; rw [neg_zero, cut_left (by norm_num)]; simp; constructor <;> linarith

  · rw [cut_left (t := d) (by linarith)]
    by_cases f : 1/2 ≤ -d
    · rw [cut_right f]; simp; constructor <;> grind
    push Not at f
    have k : m < (1-0-cut (-d))*(m-d) + 0*lo + cut (-d)*hi := by nlinarith [g (-d)]
    exact ⟨⟨by linarith, by nlinarith [t (-d)]⟩,
      iff_of_true k.le h.le, iff_of_false k.not_ge h.not_ge⟩

lemma wave_rank (p : 0 < r) (z v : ℂ) (j : dist z v = r) (lo m hi : ℝ) :
    Surjective (fderiv ℝ (wave v r lo m hi) z) := by
  let f (t : ℝ) := (1+t) • (z-v) + v
  have a (t) : inside v r (f t) = (1+t)^2 - 1 := by
    unfold f inside
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, ← dist_eq_norm, j,
      mul_div_cancel_right₀ _ p.ne', Real.norm_eq_abs, sq_abs]
  have e : wave v r lo m hi ∘ f =ᶠ[𝓝 0] fun t => m - ((1+t)^2 - 1) := by
    have c : Continuous (fun t : ℝ => (1+t)^2 - 1) := by fun_prop
    filter_upwards [c.continuousAt (x := 0) |>.eventually
      (isOpen_Ioo.mem_nhds (show _ ∈ Ioo (-1/4) (1/4) by norm_num))] with t ht
    rw [comp_apply, wave, comp_apply, a, radialTransition, cut_left ht.2.le, cut_left]
    · ring
    · linarith [ht.1]
  have h : HasDerivAt (wave v r lo m hi ∘ f) (-2) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).sub_const 1).const_sub m
    norm_num at this
    exact this.congr_of_eventuallyEq e
  have ez : f 0 = z := by simp [f]

  have d : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have g := (((wave_cd v r lo m hi).differentiable (by simp)) (f 0)).hasFDerivAt
  have w := (g.comp_hasDerivAt 0 d.hasDerivAt).unique h
  rw [ez] at w
  intro b; exact ⟨(-b/2) • deriv f 0, by rw [map_smul, w, smul_eq_mul]; ring⟩

end Handle

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

namespace Handle

open Metric

def holeCenter : Bool → ℂ := fun b => (endpt b : ℂ) / 8

lemma holeCenter_dist (b) : dist (holeCenter b) 0 = 1/8 := by
  cases b <;> norm_num [holeCenter, endpt]

lemma holeCenter_gap (b) : dist (holeCenter b) (holeCenter (!b)) = 1/4 := by
  have : dist (holeCenter true) (holeCenter false) = 1/4 := by
    rw [dist_eq_norm, show holeCenter true - holeCenter false = 1/4 by norm_num [holeCenter, endpt]]
    norm_num
  cases b; exact (dist_comm ..).trans this; exact this

def disc := closedBall (0 : ℂ) (1/2)

def boundaryCircle := sphere (0 : ℂ) (1/2)

def hole (b) := ball (holeCenter b) (1/32)

def holeBoundary (b) := sphere (holeCenter b) (1/32)

lemma subdisc : disc ⊆ field := by
  intro z m
  have := mem_closedBall_zero_iff.mp m
  exact ⟨abs_le.mp ((Complex.abs_re_le_norm _).trans (by linarith)),
    abs_le.mp ((Complex.abs_im_le_norm _).trans (by linarith))⟩

lemma near_gap {z b} (h : dist z (holeCenter b) < 1/16) :
    1/16 < dist z (holeCenter (!b)) := by
  linarith [dist_triangle (holeCenter b) z (holeCenter (!b)), holeCenter_gap b,
    dist_comm z (holeCenter b)]

lemma near_inner {z b} (h : dist z (holeCenter b) < 1/16) :
    dist z 0 < 1/4 := by
  linarith [dist_triangle z (holeCenter b) 0, holeCenter_dist b]

lemma hole_sub (b) : closedBall (holeCenter b) (1/32) ⊆ disc := by
  intro z m
  apply mem_closedBall.mpr
  linarith [near_inner (b := b) (z := z) (by linarith [mem_closedBall.mp m])]

lemma holes_sep :
    Disjoint (closedBall (holeCenter false) (1/32)) (closedBall (holeCenter true) (1/32)) := by
  refine disjoint_left.mpr fun z m n => ?_
  have := near_gap (b := false) (z := z) (by linarith [mem_closedBall.mp m])
  simp only [Bool.not_false] at this
  linarith [mem_closedBall.mp n]

lemma holes_hasEulerChar {S n} (h : HasEulerChar S n) (sub : disc ⊆ S) :
    HasEulerChar (S \ (hole false ∪ hole true)) (n-2) := by
  rw [← sdiff_sdiff, show n - 2 = n-1-1 by ring]
  exact (h.punch (by norm_num) ((hole_sub false).trans sub)).punch (by norm_num)
    (fun _ m => ⟨sub (hole_sub true m), fun k => disjoint_left.mp holes_sep
      (ball_subset_closedBall k) m⟩)

def large := wave 0 (1/2) (-18) (-2) 0

def little (b) := wave (holeCenter b) (1/32) 0 2 4

def profile (z) := large z + little false z + little true z

lemma profile_cd : ContDiff ℝ ∞ profile :=
  ((wave_cd ..).add (wave_cd ..)).add (wave_cd ..)

lemma profile_large {z} (h : ∀ b, 3/64 < dist z (holeCenter b)) :
    Handle.profile =ᶠ[𝓝 z] large := by
  have a (b) : ∀ᶠ w in 𝓝 z, little b w = 0 := by
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
      (lt_mem_nhds (h b))] with w k
    exact wave_far (by norm_num) (by change 3/64 < dist w (holeCenter b) at k; linarith)
  filter_upwards [a true, a false] with w t f
  rw [Handle.profile, t, f, add_zero, add_zero]

lemma profile_little {z b} (h : dist z (holeCenter b) < 1/16) :
    Handle.profile =ᶠ[𝓝 z] little b := by
  filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
    (gt_mem_nhds h)] with w k
  change dist w (holeCenter b) < 1/16 at k
  have l : large w = 0 := wave_inner (by norm_num) (by linarith [near_inner k])
  have m : little (!b) w = 0 := wave_far (by norm_num) (by linarith [near_gap k])
  rw [Handle.profile, l, zero_add]
  cases b <;> simp at m <;> simp [m]

structure Layers (z : ℂ) : Prop where
  bound : Handle.profile z ∈ Icc (-18) 4
  inner : -2 ≤ Handle.profile z ↔ z ∈ disc
  outer : Handle.profile z = -2 ↔ z ∈ boundaryCircle
  solid : Handle.profile z ≤ 2 ↔ z ∉ hole false ∪ hole true
  thin : Handle.profile z = 2 ↔ z ∈ holeBoundary false ∪ holeBoundary true

lemma layers (z) : Layers z := by
  by_cases h : ∀ b, 3/64 < dist z (holeCenter b)
  · obtain ⟨⟨l, u⟩, a, b⟩ : large z ∈ Icc (-18) 0 ∧
        (-2 ≤ large z ↔ dist z 0 ≤ 1/2) ∧
        (large z ≤ -2 ↔ 1/2 ≤ dist z 0) :=
      wave_spec (by norm_num) (by norm_num) (by norm_num) _ _
    constructor <;> rw [(profile_large h).self_of_nhds]
    · exact ⟨l, by linarith⟩
    · exact a
    · rw [boundaryCircle, mem_sphere, le_antisymm_iff, b, a, and_comm, ← le_antisymm_iff]
    · simp [hole]; constructor
      · exact fun _ => ⟨by linarith [h false], by linarith [h true]⟩
      · intro; linarith
    · refine iff_of_false (by linarith) ?_
      simp only [mem_union, holeBoundary, mem_sphere, not_or]; constructor <;> linarith [h true, h false]
  push Not at h
  obtain ⟨b, h⟩ := h
  have k : dist z (holeCenter b) < 1/16 := by linarith

  have union (f : Bool → Set ℂ) : f false ∪ f true = f b ∪ f (!b) := by
    cases b; rfl; exact union_comm ..
  obtain ⟨⟨l, u⟩, a, d⟩ : little b z ∈ Icc 0 4 ∧
      (2 ≤ little b z ↔ dist z (holeCenter b) ≤ 1/32) ∧
      (little b z ≤ 2 ↔ 1/32 ≤ dist z (holeCenter b)) :=
    wave_spec (by norm_num) (by norm_num) (by norm_num) _ _
  constructor <;> rw [(profile_little k).self_of_nhds]
  · exact ⟨by linarith, u⟩
  · exact iff_of_true (by linarith)
      (mem_closedBall.mpr (by linarith [near_inner k]))
  · rw [boundaryCircle, mem_sphere]
    exact iff_of_false (by linarith) (by linarith [near_inner k])
  · have n : z ∉ hole (!b) := by rw [hole,mem_ball]; linarith [near_gap k]
    rw [d, union, mem_union, or_iff_left n, hole, mem_ball, not_lt]
  · have n : z ∉ holeBoundary (!b) := by rw [holeBoundary,mem_sphere]; linarith [near_gap k]
    rw [union, mem_union, or_iff_left n, holeBoundary, mem_sphere, le_antisymm_iff,
      d, a, and_comm, ← le_antisymm_iff]

lemma profile_edge {z} (h : 3/4 ≤ ‖z‖) : Handle.profile z = -18 := by
  rw [← dist_zero_right] at h
  have l (b) : 3/64 < dist z (holeCenter b) := by
    linarith [holeCenter_dist b, dist_triangle z (holeCenter b) 0]
  rw [(profile_large l).self_of_nhds]; exact wave_far (by norm_num) (by linarith)

lemma profile_rank {z} (h : Handle.profile z = -2 ∨ Handle.profile z = 2) :
    Surjective (fderiv ℝ Handle.profile z) := by
  rcases h with h|h
  · have mem := mem_sphere.mp ((layers z).outer.mp h)
    have l (b) : 3/64 < dist z (holeCenter b) := by
      linarith [holeCenter_dist b, dist_triangle z (holeCenter b) 0]
    rw [(profile_large l).fderiv_eq]
    exact wave_rank (by norm_num) z _ mem _ _ _
  obtain ⟨b, m⟩ : ∃ b, z ∈ holeBoundary b :=
    ((layers z).thin.mp h).elim (fun m => ⟨_, m⟩) (fun m => ⟨_, m⟩)
  have k : dist z (holeCenter b) < 1/16 := by rw [mem_sphere.mp m]; norm_num
  rw [(profile_little k).fderiv_eq]
  exact wave_rank (by norm_num) z _ (mem_sphere.mp m) _ _ _

lemma hole_boundaries_euler :
    Topology.AlexanderSpanier.HasEuler (holeBoundary false ∪ holeBoundary true : Set ℂ) 0 := by
  have h (b) : HasEulerChar (holeBoundary b) 0 := hasEulerChar_sphere _ _ (by norm_num)
  exact Topology.AlexanderSpanier.hasEuler_disjoint_union (h false).compact (h true).compact
    (h false).count (h true).count
    (holes_sep.mono sphere_subset_closedBall sphere_subset_closedBall)

end Handle

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Implicit handle graph, as three sheets. Euler and connectedness. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

namespace Handle

open Metric

def cubic (y : ℝ) := y^3 - 3*y

def left := Icc (-3 : ℝ) (-1)

def mid := Icc (-1 : ℝ) 1

def right := Icc (1 : ℝ) 3

lemma cubic_c : Continuous cubic := by unfold cubic; fun_prop

lemma cubic_strict_right : StrictMonoOn cubic (Ici 1) := by
  intro x hx y hy l
  change 1 ≤ x at hx
  have p : 0 < y^2 + x*y + x^2 - 3 := by nlinarith
  unfold cubic
  nlinarith [mul_pos p (sub_pos.mpr l)]

lemma cubic_strict_left : StrictMonoOn cubic (Iic (-1)) := by
  intro x hx y hy l
  change y ≤ -1 at hy
  have p := cubic_strict_right
    (show -y ∈ Ici 1 from mem_Ici.mpr (by linarith))
    (mem_Ici.mpr (by linarith)) (neg_lt_neg l)
  unfold cubic at *
  linarith

lemma cubic_strict_mid : StrictAntiOn cubic mid := by
  rintro x ⟨x₁, x₂⟩ y ⟨y₁, y₂⟩ l
  have p : y^2 + x*y + x^2 - 3 < 0 := by nlinarith [sq_pos_of_pos (sub_pos.mpr l)]
  unfold cubic
  nlinarith [mul_neg_of_neg_of_pos p (sub_pos.mpr l)]

lemma cubic_mem {z y} (e : cubic y = Handle.profile z) :
    y ∈ Icc (-3 : ℝ) 3 := by
  obtain ⟨l, u⟩ := (layers z).bound
  constructor
  · by_contra! h
    have p := cubic_strict_left (mem_Iic.mpr (by linarith))
      (mem_Iic.mpr (by norm_num)) h
    rw [e, cubic] at p; linarith
  · by_contra! h
    have p := cubic_strict_right (mem_Ici.mpr (by norm_num))
      (mem_Ici.mpr (by linarith)) h
    rw [e, cubic] at p; linarith

lemma cubic_base {y} : cubic y = -18 ↔ y = -3 := by
  have q : y^2-3*y+6 ≠ 0 := by nlinarith [sq_nonneg (y - 3/2)]
  unfold cubic
  rw [← add_eq_zero_iff_eq_neg,
    show y^3 - 3*y + 18 = (y+3)*(y^2-3*y+6) by ring,
    mul_eq_zero, or_iff_left q, add_eq_zero_iff_eq_neg]

def handleSurface : Set (ℂ × ℝ) :=
  {p | p.1 ∈ field ∧ cubic p.2 = Handle.profile p.1}

lemma handleSurface_compact : IsCompact handleSurface :=
  (field_hasEulerChar.compact.prod (isCompact_Icc (a := (-3 : ℝ)) (b := 3))).of_isClosed_subset
    ((field_hasEulerChar.compact.isClosed.preimage continuous_fst).inter
      (isClosed_eq (cubic_c.comp continuous_snd)
        (profile_cd.continuous.comp continuous_fst)))
    (fun _ m => ⟨m.1, cubic_mem m.2⟩)

def sheet (I : Set ℝ) := handleSurface ∩ Prod.snd ⁻¹' I

def sheetDomain (I : Set ℝ) := field ∩ Handle.profile ⁻¹' (cubic '' I)

lemma sheet_cp {I} (h : IsClosed I) : IsCompact (sheet I) :=
  handleSurface_compact.inter_right (h.preimage continuous_snd)

lemma sheet_bij {I} (h : InjOn cubic I) :
    BijOn Prod.fst (sheet I) (sheetDomain I) := by
  refine ⟨fun p m => ⟨m.1.1, p.2, m.2, m.1.2⟩, ?_, ?_⟩
  · exact fun _ x _ y e => Prod.ext e
      (h x.2 y.2 (by rw [x.1.2, y.1.2, e]))
  · rintro z ⟨m, y, k, e⟩; exact ⟨(z, y), ⟨⟨m, e⟩, k⟩, rfl⟩

def sheet_home {I} (c : IsClosed I) (h : InjOn cubic I) :
    sheet I ≃ₜ sheetDomain I := by
  haveI := isCompact_iff_compactSpace.mp (sheet_cp c)
  exact Continuous.homeoOfEquivCompactToT2 (f := (sheet_bij h).equiv _)
    (continuous_subtype_val.fst.subtype_mk _)

lemma sheet_main {I n} (c : IsClosed I) (h : InjOn cubic I)
    (b : HasEulerChar (sheetDomain I) n) :
    IsConnected (sheet I) ∧ Topology.AlexanderSpanier.HasEuler (sheet I) n := by
  have := isConnected_iff_connectedSpace.mp b.conn
  let e := (sheet_home c h).symm
  exact ⟨isConnected_iff_connectedSpace.mpr
    (e.surjective.connectedSpace e.continuous),
    Topology.AlexanderSpanier.hasEuler_homeomorph e b.count⟩

lemma sheet_left :
    IsConnected (sheet Handle.left) ∧ Topology.AlexanderSpanier.HasEuler (sheet Handle.left)
      (-1) := by
  have s : StrictMonoOn cubic left := cubic_strict_left.mono Icc_subset_Iic_self
  apply sheet_main isClosed_Icc s.injOn
  have g : cubic '' Handle.left = Icc (-18) 2 := by
    unfold Handle.left; rw [cubic_c.continuousOn.image_Icc_of_monotoneOn
      (by norm_num) s.monotoneOn]; norm_num [cubic]
  have : sheetDomain Handle.left = field \ (hole false ∪ hole true) := by
    ext z; rw [sheetDomain, g, mem_inter_iff, mem_preimage,
      mem_Icc, and_iff_right (layers z).bound.1, (layers z).solid]; rfl
  change HasEulerChar (sheetDomain Handle.left) _
  rw [this]
  exact holes_hasEulerChar field_hasEulerChar subdisc

lemma sheet_mid :
    IsConnected (sheet mid) ∧ Topology.AlexanderSpanier.HasEuler (sheet mid) (-1) := by
  apply sheet_main isClosed_Icc cubic_strict_mid.injOn
  have g : cubic '' mid = Icc (-2) 2 := by
    unfold mid; rw [cubic_c.continuousOn.image_Icc_of_antitoneOn
      (by norm_num) cubic_strict_mid.antitoneOn]; norm_num [cubic]
  have : sheetDomain mid = disc \ (hole false ∪ hole true) := by
    ext z; rw [sheetDomain, g, mem_inter_iff, mem_preimage,
      mem_Icc, (layers z).inner, (layers z).solid]
    exact ⟨fun m => m.2, fun m => ⟨subdisc m.1, m⟩⟩
  change HasEulerChar (sheetDomain mid) _
  rw [this]
  exact holes_hasEulerChar (hasEulerChar_disc _ _ (by norm_num)) Subset.rfl

lemma sheet_right :
    IsConnected (sheet Handle.right) ∧ Topology.AlexanderSpanier.HasEuler
      (sheet Handle.right) 1 := by

  have s : StrictMonoOn cubic right := cubic_strict_right.mono Icc_subset_Ici_self
  apply sheet_main isClosed_Icc s.injOn
  have g : cubic '' Handle.right = Icc (-2) 18 := by
    unfold Handle.right; rw [cubic_c.continuousOn.image_Icc_of_monotoneOn
      (by norm_num) s.monotoneOn]; norm_num [cubic]
  have : sheetDomain Handle.right = disc := by
    ext z; rw [sheetDomain, g, mem_inter_iff, mem_preimage,
      mem_Icc,(layers z).inner,and_iff_left ((layers z).bound.2.trans (by norm_num))]
    exact ⟨fun m => m.2, fun m => ⟨subdisc m, m⟩⟩
  change HasEulerChar (sheetDomain Handle.right) _
  rw [this]
  exact hasEulerChar_disc _ _ (by norm_num)

lemma sheet_overlap {I J} (y : ℝ) (e : I ∩ J = {y})
    (B : Set ℂ)
    (w : sheetDomain {y} = B) (n : B.Nonempty) (c : Topology.AlexanderSpanier.HasEuler B 0) :
    (sheet I ∩ sheet J).Nonempty ∧
      Topology.AlexanderSpanier.HasEuler (sheet I ∩ sheet J : Set (ℂ × ℝ)) 0 := by
  have : sheet I ∩ sheet J = sheet {y} := by
    rw [← e]; unfold sheet; rw [preimage_inter]; grind
  rw [this]
  subst B
  let h := (sheet_home (I := {y}) isClosed_singleton (injOn_singleton ..)).symm
  obtain ⟨z, m⟩ := n
  exact ⟨⟨_, (h ⟨z, m⟩).2⟩, Topology.AlexanderSpanier.hasEuler_homeomorph h c⟩

lemma handleSurface_main :
    IsConnected handleSurface ∧ Topology.AlexanderSpanier.HasEuler handleSurface (-1) := by
  have low : sheetDomain {-1} = holeBoundary false ∪ holeBoundary true := by
    ext z; rw [sheetDomain, image_singleton, mem_inter_iff, mem_preimage, mem_singleton_iff,
      show cubic (-1) = 2 by norm_num [cubic],(layers z).thin]
    refine ⟨fun m => m.2, fun m => ⟨subdisc ?_, m⟩⟩
    rcases m with m|m <;> exact hole_sub _ (sphere_subset_closedBall m)
  have hi : sheetDomain {1} = boundaryCircle := by
    ext z; rw [sheetDomain, image_singleton, mem_inter_iff, mem_preimage, mem_singleton_iff,
      show cubic 1 = -2 by norm_num [cubic],(layers z).outer]
    exact ⟨fun m => m.2, fun m => ⟨subdisc (sphere_subset_closedBall m), m⟩⟩
  have l : (holeBoundary false).Nonempty := (hasEulerChar_sphere _ _ (by norm_num)).conn.nonempty
  have r : HasEulerChar boundaryCircle 0 := hasEulerChar_sphere _ _ (by norm_num)
  obtain ⟨m, c⟩ := sheet_overlap (-1)
    (show Handle.left ∩ mid = _ by ext; simp [Handle.left, mid]) _
    low (l.mono subset_union_left) hole_boundaries_euler
  obtain ⟨n, d⟩ := sheet_overlap 1
    (show mid ∩ Handle.right = _ by ext; simp [mid, Handle.right]) _
    hi r.conn.nonempty r.count
  have eq : handleSurface = (sheet Handle.left ∪ sheet mid) ∪ sheet right := by
    ext z; constructor
    · intro k
      obtain ⟨lo, hi⟩ := cubic_mem k.2

      rcases le_total z.2 (-1) with a|a
      · exact .inl (.inl ⟨k, lo, a⟩)
      rcases le_total z.2 1 with b|b
      · exact .inl (.inr ⟨k, a, b⟩)
      exact .inr ⟨k, b, hi⟩
    · rintro ((k|k)|k) <;> exact k.1
  have i : (sheet Handle.left ∪ sheet mid) ∩ sheet Handle.right = sheet mid ∩ sheet right := by
    have p : sheet Handle.left ∩ sheet Handle.right = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z k
      have a : z.2 ≤ -1 := k.1.2.2
      have b : 1 ≤ z.2 := k.2.2.1
      linarith
    rw [union_inter_distrib_right, p, empty_union]
  rw [← i] at n d
  have lcp : IsCompact (sheet Handle.left) := sheet_cp isClosed_Icc
  have mcp : IsCompact (sheet mid) := sheet_cp isClosed_Icc
  have rcp : IsCompact (sheet Handle.right) := sheet_cp isClosed_Icc
  rw [eq]
  exact ⟨(sheet_left.1.union m sheet_mid.1).union n sheet_right.1,
    Topology.AlexanderSpanier.hasEuler_union (lcp.union mcp) rcp
      (Topology.AlexanderSpanier.hasEuler_union lcp mcp sheet_left.2 sheet_mid.2 c)
      sheet_right.2 d⟩

end Handle

end

end OAI.Geometry.Skein.SignedDisk.Generators
