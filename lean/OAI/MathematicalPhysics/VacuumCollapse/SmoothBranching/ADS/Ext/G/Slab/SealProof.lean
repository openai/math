module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Seal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Ellipse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mirror
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The slab energy reduction

Provider for Seal. Under the slice hypotheses:

1. Algebra: recovery formulas, variation of the selected energy on
   a fixed input, using effective derivative of the constraint projection.
2. Work at infinitesimal m. Use an infinite augmentation coefficient d
   to obtain bounds with K=d². The slice analysis and stationary columns
   give a positive energy and slow variation. In particular the loss
   m⁻¹ for controlling phase norm by energy norm need only be allowed on
   the finite-dimensional modes.
3. Return to standard d by underspill.

See namespace Slice below for the analysis of the gauge slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## The fixed gauge slice

Under the spatial criteria of Seal, show:
* the slice gives good control of the auxiliary field;
* exterior gauge phases plus the slice span the whole test space;
* the fast coercivity test yields coercivity on the zero-moment
  subspace after adding penalties;
* there are controlled, almost stationary columns for the moment directions.

These inputs are used to obtain slow variation of energy.
-/

namespace Slice
open ContinuousLinearMap High Mirror Energy

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ G]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem adj_left (A : E →L[ℝ] F) (x : F) (y : E) :
    ⟪adj A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := adjoint_inner_left ..

theorem adj_right (A : E →L[ℝ] F) (x : E) (y : F) :
    ⟪x, adj A y⟫_ℝ = ⟪A x, y⟫_ℝ := adjoint_inner_right ..

theorem adj_twice (A : E →L[ℝ] F) : adj (adj A) = A := adjoint_adjoint ..

theorem adj_comp (A : F →L[ℝ] G) (B : E →L[ℝ] F) :
    adj (A ∘L B) = adj B ∘L adj A := adjoint_comp ..

theorem adj_symmetric {A : E →L[ℝ] E} (h : adj A = A) (x y : E) :
    ⟪A x, y⟫_ℝ = ⟪A y, x⟫_ℝ := by rw [← adj_right, h, real_inner_comm]
end

theorem lens_id (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lens (fun _ => True) (fun x : E => x) where
  zero := trivial
  mix := by intros; trivial
  lin := by intro _ _ _ _ _; rfl
  dense x := subset_closure ⟨x, trivial, rfl⟩

theorem op_witness {E F : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedAddCommGroup F]
    [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], NormedSpace ℝ F]
    (A : Family (E →L[ℝ] F)) :
    ∃ x : Family E, (‖x‖ ≲ 1) ∧ (‖A‖ ≲ ‖A x‖) := by
  obtain ⟨x, h⟩ := ev_exists'.mp (.of_forall ((lens_id E).op_witness A))
  exact ⟨x, by ugrow [h.right], by ugrow [h.right]⟩

theorem max_facts (x : Hy ℝ) : Ev (0 ≤ max x 0 ∧ x ≤ max x 0 ∧
    (max x 0 = 0 ∨ max x 0 = x)) :=
  .of_forall ⟨le_max_right .., le_max_left .., (le_total x 0).imp max_eq_right max_eq_left⟩

/-! ## Basic identities for the slice -/

section
variable {m : ℝ} {x : Y m}

theorem project_mem (x : Y m) : project m x ∈ slice m :=
  ((slice m).orthogonalProjectionOnto x).property

theorem project_eq (h : x ∈ slice m) : project m x = x :=
  Submodule.starProjection_eq_self_iff.mpr h

theorem norm_project (m : ℝ) : ‖project m‖ ≤ 1 := (slice m).starProjection_norm_le

theorem symp_null (h : x ∈ slice m) (y : He m) :
    ⟪symp m x, J m y⟫_ℝ = 0 := by
  change adj (J m) (symp m x) = 0 at h
  rw [← adj_left, h, inner_zero_left]

theorem slice_iff : x ∈ slice m ↔ retreat m (aux m x) = 0 := by
  change adj (J m) (symp m x) = 0 ↔ _
  rw [J, adj_comp, adj_twice]
  rfl

theorem aux_lift (hp : 0 < m) (v : H m) : aux m (lift m v) = 0 := by
  apply ext_inner_right ℝ
  intro y
  rw [aux, comp_apply, adj_left, inner_zero_left]
  exact B_iso hp _ _

theorem lift_slice (hp : 0 < m) (v : H m) : lift m v ∈ slice m := by
  rw [slice_iff, aux_lift hp, map_zero]

theorem J_slice (hp : 0 < m) (z : He m) : J m z ∈ slice m := lift_slice hp _

theorem aux_J (hp : 0 < m) (z : He m) : aux m (J m z) = 0 := aux_lift hp _

end

theorem incl_bound (m : Hy ℝ) : ‖incl m‖ ≲ 1 :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_incl m))

theorem penalty_bound (m : Hy ℝ) : ‖penalty m‖ ≲ 1 :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_penalty m))

theorem project_bound (m : Hy ℝ) : ‖project m‖ ≲ 1 :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_project m))

section

variable [Ellipse] {m : Hy ℝ} (hp : Ev (0 < m)) (hm : m ≺ 1)

theorem lift_bound (hm : m ≺ 1) : ‖lift m‖ ≲ 1 := by
  unfold lift
  vgrow [B_bound hm.bound, inverse_bound m]

include hp hm

theorem J_bound : ‖J m‖ ≲ 1 := by
  unfold J
  slab_bound [lift_bound hm, retreat_bound hp hm]

theorem membership :
    Ev (∀ x : Y m, x ∈ slice m ↔ retract m (detect m x) = 0) := by
  filter_upwards [hp, kernel hp hm] with i h e
  intro x
  rw [slice_iff, aux_factor h, e]

/-- Bounded expense for the strong auxiliary field on this slice. -/
theorem expense {x : Family (Y m)} (h : Ev (x ∈ slice m)) (b : ‖x‖ ≲ 1) :
    ‖detect m x‖ ≲ 1 := by
  have k : Ev (retract m (detect m x) = 0) :=
    (h.and (membership hp hm)).mono fun g => (g.2 x).mp g.1
  obtain ⟨η, t, i, e, _⟩ := localized hp hm k hp
  have fi := (i.and (fitting hm 3)).mono fun j =>
    test_elliptic (fun y hy => j.2 (show rad y ≤ 3 from le_of_lt hy)) j.1
  have l : ‖adj (detect m) (hat m η)‖ ≲ ‖hat m η‖ :=
    detect_local hp hm.bound (t.mono (test_elliptic .rfl)) fi
  have q : Ev (‖hat m η‖^2 = ⟪hat m η, hat m η - detect m x⟫_ℝ +
      ⟪adj (detect m) (hat m η), x⟫_ℝ) := by
    apply Ev.of_forall
    intro
    simp [inner_sub_right, adj_left]
  slab_bound! [e, l, q, b, hm]

theorem meter_bound : ‖meter m‖ ≲ 1 := by
  obtain ⟨x, b, k⟩ := op_witness (meter m)
  have e := expense hp hm (.of_forall (project_mem x)) (by vgrow [project_bound m, b])
  apply k.trans
  have f : Ev (meter m x = unpack m (detect m (project m x))) :=
    hp.mono fun h => aux_factor h _
  vgrow [e, f, unpack_bound m]

end

/-! ## Coercivity test on the fast subspace -/

section

variable {E F : Hy Type}
  [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
  [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], InnerProductSpace ℝ F]

theorem delta {A : Family (E →L[ℝ] F)} {x y : Family E} {p q : Family F}
    {z : Hy ℝ} (hz : z ≲ 1) (b : ‖A‖ ≲ 1) (c : ‖x‖ ≲ 1) (d : ‖p‖ ≲ 1)
    (h : ‖y - x‖ ≲ z) (k : ‖q - p‖ ≲ z) :
    ⟪A y, q⟫_ℝ - ⟪A x, p⟫_ℝ ≲ z := by
  have j : Ev (⟪A y, q⟫_ℝ - ⟪A x, p⟫_ℝ = ⟪A (y-x), q⟫_ℝ + ⟪A x, q-p⟫_ℝ) :=
    .of_forall (by intro; rw [map_sub, inner_sub_left, inner_sub_right]; ring)
  slab_bound! [hz, b, c, d, h, k, j]

end

section
variable {m : Hy ℝ} {u : Hy FieldPair} {y : Hy Smearing}

/-- Weighted residual is exactly a strong-space error, up to constants. -/
theorem gauge_error (hp : Ev (0 < m))
    (hu : Ev (PairTest (ball m) u)) (hy : Ev (Test (ball m) y)) :
    ‖detect m ((yCore m).ι u) - hat m y‖ ≐ weight (gauge m u - elliptic m y) ∧
    ltwo (gauge m u - elliptic m y) ≲ ‖detect m ((yCore m).ι u) - hat m y‖ := by
  have g := hu.mono fun t => test_gauge .rfl t.toTest
  have f := hy.mono (test_elliptic .rfl)
  have e : Ev (‖detect m ((yCore m).ι u) - hat m y‖ =
      ‖(core m).ι (gauge m u - elliptic m y)‖) := by
    filter_upwards [hp, hu, g, f] with i h t j k
    rw [detect_rule h t, (valid m).map_sub j k]
    rfl
  have t := (g.and f).mono fun h => h.1.sub' h.2
  have k := SameOrder.of_ev_eq e
  exact ⟨k.trans (size t), (size_lower t).trans k.2⟩

end

section
variable [Ellipse] {m : Hy ℝ} {a a' : Family (Forms m)} {g : Hy (Smearing → FieldPair)}
  (hp : Ev (0 < m)) (hm : m ≺ 1) (hs : SoundSlice a a' g)
include hp hm hs

theorem fast_unit {x : Family (Y m)} (h : Ev (x ∈ slice m))
    (hz : Ev (readout m (aux m x) = 0)) (b : ‖x‖ ≲ 1)
    (hQ : max ⟪a.1 x, x⟫_ℝ 0 ≺ 1)
    (hC : ‖a.2 x‖ ≺ 1)
    (hP : ⟪penalty m x, x⟫_ℝ ≺ 1) :
    ‖x‖ ≺ 1 := by
  have k : Ev (retract m (detect m x) = 0) :=
    (h.and (membership hp hm)).mono fun j => (j.2 x).mp j.1
  obtain ⟨y, t, i, e, c⟩ := localized hp hm k hp
  obtain ⟨u, f, bf⟩ := lens_approx (.of_forall (yValid m).toLens) x
    (hp.mono (pow_pos · 2))
  change Ev (PairTest (ball m) u) at f
  have err : ‖(yCore m).ι u - x‖ ≲ m := by ugrow [bf, hm]
  suffices res : inside2 m y ≺ 1 ∧
      ((cost m y ≺ 1) → (‖(yCore m).ι u‖ ≺ 1)) by
    vgrow! [err, hm, res.2 (by ugrow [hm, c, res.1])]
  apply hs.fast u y f i
  · vgrow! [err, hm, b]
  · vgrow! [expense hp hm h b, e, hm, hat_size hm.bound t]
  · have s := delta hm.bound (penalty_bound m) b b err err
    ugrow [s, hm, hP, f.mono fun j => penalty_rule j j]
  · have s : Ev (a.2 ((yCore m).ι u) - a.2 x = a.2 ((yCore m).ι u - x)) :=
      .of_forall (map_sub ..).symm
    vgrow! [err, s, hm, hs.norm_a, hC]
  · apply (gauge_error hp f t).2.trans_strict
    have s : Ev (detect m ((yCore m).ι u) - hat m y =
        detect m ((yCore m).ι u - x) - (hat m y - detect m x)) :=
      .of_forall (by intro; rw [map_sub]; abel)
    vgrow [s, e, bf, hp, hm, detect_bound hp hm.bound]
  · have s : Ev (moments y = readout m (unpack m (hat m y - detect m x))) := by
      filter_upwards [hp, hz, t] with j mpos z yt
      rw [map_sub, map_sub, ← aux_factor mpos, z, sub_zero, unpack_hat yt, readout_rule yt]
    vgrow [s, readout_bound m, unpack_bound m, e, hm]
  · have ba : ‖a.1‖ ≲ 1 := by vgrow [hs.norm_a]
    have s := delta hm.bound ba b b err err
    ugrow [hm, hQ, s, max_facts ⟪a.1 x, x⟫_ℝ, max_facts ⟪a.1 ((yCore m).ι u), (yCore m).ι u⟫_ℝ]

/-- Coercivity modulo penalties, on the zero-moment slice subspace. -/
theorem fast {x : Family (Y m)} {n : Hy ℝ} (h : Ev (x ∈ slice m))
    (hz : Ev (readout m (aux m x) = 0)) (b : ‖x‖ ≲ n)
    (hQ : max ⟪a.1 x, x⟫_ℝ 0 ≺ n^2)
    (hC : ‖a.2 x‖ ≺ n)
    (hP : ⟪penalty m x, x⟫_ℝ ≺ n^2) :
    ‖x‖ ≺ n := by
  suffices r : ‖n⁻¹ • x‖ ≺ 1 by vgrow [r, hC.nz]
  apply fast_unit hp hm hs
  · exact h.mono ((slice m).smul_mem _)
  · exact hz.mono fun k => by rw [map_smul, map_smul, k, smul_zero]
  · vgrow [b]
  · simp only [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
    ugrow [hQ, max_facts ⟪a.1 x, x⟫_ℝ, max_facts ((n⁻¹)^2 * ⟪a.1 x, x⟫_ℝ)]
  · simp only [map_smul]
    vgrow [hC]
  · simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ugrow [hP]

end

/-! ## The exterior constraint block -/

def discrepancy {m : ℝ} (a : Forms m) : H m →L[ℝ] He m :=
  adj (incl m) ∘L (a.2 ∘L B m - L m)

theorem block_diff [Ellipse] {m : ℝ} (a : Forms m) (h : ∀ y, retreat m (incl m y) = y) :
    block a - 1 = discrepancy a ∘L (L m).inverse ∘L adj (retreat m) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [block, Energy.restrict, J, lift, discrepancy, comp_apply,
    sub_apply, map_sub, (L_inverse m).1.self_apply_inverse, one_apply_eq_self]
  congr 1
  apply ext_inner_right ℝ
  intro y
  rw [adj_left, adj_left, h]

section
variable {m : Hy ℝ} {a a' : Family (Forms m)} {g : Hy (Smearing → FieldPair)}

theorem discrepancy_small (hs : SoundSlice a a' g) : ‖discrepancy a‖ ≺ 1 := by
  obtain ⟨φ, t, b, e⟩ := lens_op (.of_forall (hValid m).toLens) (discrepancy a)
  obtain ⟨ξ, r, c, f⟩ := lens_norm (.of_forall (eValid m).toLens) (discrepancy a ((hCore m).ι φ))
  change Ev (Test (exterior m) ξ) at r
  have eq : Ev (⟪discrepancy a ((hCore m).ι φ), (eCore m).ι ξ⟫_ℝ =
      ⟪a.2 ((yCore m).ι (bRaw m φ)), (hCore m).ι ξ⟫_ℝ - lRaw m φ ξ) := by
    filter_upwards [t, r] with i t r
    rw [discrepancy, comp_apply, adj_left, incl_rule r, sub_apply, comp_apply,
      inner_sub_left, B_rule t, L_rule t r.full]
  exact (e.trans (f.trans (.of_ev_eq eq))).trans_strict
    (hs.weak φ ξ t r b (by ugrow [c, r.mono e_norm]))

theorem block_close [Ellipse] (hp : Ev (0 < m)) (hm : m ≺ 1) (hs : SoundSlice a a' g) :
    ‖block a - 1‖ ≺ 1 := by
  have eq := (retreat_incl hp hm).mono (block_diff a)
  slab_bound [eq, discrepancy_small hs, inverse_bound m, retreat_bound hp hm]

end

/-! ## Gauge splitting -/

section
variable (m : ℝ) (g : Smearing → FieldPair)

def phase : W m →L[ℝ] Y m :=
  (wall m).map (fun ξ => (yCore m).ι (g ξ))

def link : W m →L[ℝ] W m := -(retract m ∘L detect m ∘L phase m g)

/-- The parameter to put u onto the slice is tune (detect u). -/
def tune : Z m →L[ℝ] W m :=
  (link m g).inverse ∘L retract m

end

section

variable [Ellipse] {m : Hy ℝ} {a a' : Family (Forms m)} {g : Hy (Smearing → FieldPair)}
  (hp : Ev (0 < m)) (hm : m ≺ 1) (hs : SoundSlice a a' g)
include hm hs

theorem phase_ok :
    Ev ((wall m).HasMap (fun ξ => (yCore m).ι (g ξ)) (phase m g)) ∧
    (‖phase m g‖ ≲ 1) := by
  apply map_bound (.of_forall (valid_wall m))
  · filter_upwards [hs.test, hs.linear] with i t l
    intro c ξ η h k
    beta_reduce
    rw [l c ξ η h k]
    exact (yValid m).lin c (t ξ h).full (t η k).full
  intro ξ h b
  exact (hs.strong ξ h ((wall_size hm.bound h).2.trans b)).1

theorem penalty_phase :
    Ev (∀ w : W m, penalty m (phase m g w) = 0) := by
  filter_upwards [hs.test, (phase_ok hm hs).1] with i t p
  refine (valid_wall m).induct (p := fun w => penalty m (phase m g w) = 0)
    (isClosed_eq ((penalty m).continuous.comp (phase m g).continuous) continuous_const) ?_
  intro ξ h
  rw [p h, penalty_zero (t ξ h)]

include hp

theorem phase_error :
    ‖detect m ∘L phase m g + push m‖ ≺ 1 := by
  obtain ⟨ξ, h, b, k⟩ := lens_op (.of_forall (valid_wall m).toLens)
    (detect m ∘L phase m g + push m)
  change Ev (Test (exterior m) ξ) at h
  have t := (hs.test.and h).mono fun j => (j.1 ξ j.2).full
  have s := t.mono fun v => test_gauge .rfl v.toTest
  have r := h.mono fun v => test_elliptic .rfl v.full
  have e : Ev (‖(detect m ∘L phase m g + push m) ((wall m).ι ξ)‖ =
      ‖(core m).ι (gauge m (g ξ) + elliptic m ξ)‖) := by
    filter_upwards [hp, h, t, s, r, (phase_ok hm hs).1] with i p h t s r f
    rw [add_apply, comp_apply, f h, detect_rule p t, push_rule h, (valid m).map_add s r]
    rfl
  exact (k.trans (.of_ev_eq e)).trans_strict
    ((size ((s.and r).mono fun j => j.1.add j.2)).1.trans_strict
      (hs.strong ξ h ((wall_size hm.bound h).2.trans b)).2)

theorem link_close : ‖link m g - 1‖ ≺ 1 := by
  have e : Ev (link m g - 1 = -(retract m ∘L (detect m ∘L phase m g + push m))) := by
    filter_upwards [retract_push hp hm] with i k
    apply ContinuousLinearMap.ext
    intro w
    simp only [link, sub_apply, one_apply_eq_self, neg_apply, comp_apply, add_apply, map_add, k]
    abel
  vgrow [e, retract_bound hp hm, phase_error hp hm hs]

theorem tune_bound : ‖tune m g‖ ≲ 1 := by
  unfold tune
  vgrow [(inverse_small (link_close hp hm hs)).2, retract_bound hp hm]

/-- Add this gauge variation to land in S. -/
theorem tuned :
    Ev (∀ x : Y m, x + phase m g (tune m g (detect m x)) ∈ slice m) := by
  have j := (inverse_small (link_close hp hm hs)).1
  filter_upwards [membership hp hm, j] with i k j
  intro x
  rw [k, map_add, map_add, ← eq_neg_iff_add_eq_zero]
  exact (j.self_apply_inverse _).symm

theorem spanning {v : Family (Y m)} {η : Hy ℝ}
    (h : Ev (‖adj (project m) v‖ ≤ η))
    (k : Ev (∀ ξ, Test (exterior m) ξ →
      |⟪v, (yCore m).ι (g ξ)⟫_ℝ| ≤ η * cost m ξ)) :
    m * ‖v‖ ≲ η := by
  have a : ‖adj (phase m g) v‖ ≲ η := by
    obtain ⟨ξ, t, b, e⟩ := lens_norm (.of_forall (valid_wall m).toLens) (adj (phase m g) v)
    have f : Ev (|⟪adj (phase m g) v, (wall m).ι ξ⟫_ℝ| ≤ η * cost m ξ) := by
      filter_upwards [(phase_ok hm hs).1, k, t] with i p r t
      rw [adj_left, p t]
      exact r ξ t
    ugrow [f, e, b, wall_size hm.bound t]
  let w : Family (W m) := tune m g (detect m v)
  have b : ‖w‖ ≲ m⁻¹ * ‖v‖ := by
    unfold w
    vgrow [tune_bound hp hm hs, detect_bound hp hm.bound]
  have f : Ev (‖v‖^2 =
      ⟪adj (project m) v, v + phase m g w⟫_ℝ - ⟪adj (phase m g) v, w⟫_ℝ) := by
    filter_upwards [tuned hp hm hs] with i t
    rw [adj_left, adj_left, project_eq (t v), inner_add_right, real_inner_self_eq_norm_sq]
    ring
  slab_bound [hp, hm, a, b, f, h, (phase_ok hm hs).2]

theorem spans {K : Hy ℝ} (hK : 1 ≺ K) (pK : Ev (0 ≤ K)) :
    Ev (Spans m K g) := by
  unfold Spans
  rw [ev_forall']
  intro v
  rw [ev_forall]
  intro η
  rw [ev_imp]
  intro h
  rw [ev_imp]
  intro k
  ugrow [spanning hp hm hs h k, h, hK, pK]

end

/-! ## Stationary columns -/

/-- Self-pairing of the phase/multiplier in the action Hessian. -/
def action {m : ℝ} (a : Forms m) (u : Y m) (z : H m) : ℝ :=
  ⟪a.1 u, u⟫_ℝ + 2 * ⟪a.2 u, z⟫_ℝ

theorem expand {m : ℝ} {a : Forms m} (h : adj a.1 = a.1) (u v : Y m) (z : H m) :
    action a u z - ⟪a.1 (u-v), u-v⟫_ℝ =
    action a v z + 2 * ⟪a.1 v + adj a.2 z, u-v⟫_ℝ := by
  unfold action
  rw [inner_add_left, adj_left, real_inner_comm _ z]
  simp only [map_sub, inner_sub_left, inner_sub_right]
  rw [adj_symmetric h u v]
  ring

def Balanced {m : Hy ℝ} (a : Family (Forms m)) (v : Family (Y m))
    (z : Family (H m)) (r : Hy ℝ) : Prop :=
  (‖a.1 v + adj a.2 z‖ ≲ r) ∧
  (‖a.2 v‖ ≲ r) ∧
  (action a v z ≲ r^2)

section
variable {m r : Hy ℝ} {a : Family (Forms m)} {u v : Family (Y m)} {z : Family (H m)}

theorem rest_scale (h : AtRest a v z) (t : Hy ℝ) :
    Balanced a (t • v) (t • z) (m*t) := by
  obtain ⟨p, q, k⟩ := h
  unfold Balanced action
  simp only [map_smul, ← smul_add, real_inner_smul_left, real_inner_smul_right]
  refine ⟨by vgrow [p], by vgrow [q], ?_⟩
  have e : Ev (t * (t * ⟪a.1 v, v⟫_ℝ) + 2 * (t * (t * ⟪a.2 v, z⟫_ℝ)) =
      t^2 * (⟪a.1 v, v⟫_ℝ + 2 * ⟪a.2 v, z⟫_ℝ)) := .of_forall (by intro; ring)
  ugrow [e, k]

theorem Balanced.transport {n : Hy ℝ} (h : Balanced a v z r)
    (s : Ev (adj a.1 = a.1)) (b : ‖a‖ ≲ 1)
    (br : r ≲ n) (d : ‖u - v‖ ≲ n) :
    Balanced a u z n ∧
    (action a u z - ⟪a.1 (u-v), u-v⟫_ℝ ≲ n*r) := by
  have e := s.mono fun k => expand k u v z
  have f : action a u z - ⟪a.1 (u-v), u-v⟫_ℝ ≲ n*r := by
    slab_bound [h.1, h.2.2, br, d, e]
  refine ⟨⟨?_, ?_, ?_⟩, f⟩
  · have j : Ev (a.1 u + adj a.2 z = a.1 (u-v) + (a.1 v + adj a.2 z)) :=
      .of_forall (by intro; rw [map_sub]; abel)
    vgrow [b, d, h.1, br, j]
  · have j : Ev (a.2 u - a.2 v = a.2 (u-v)) := .of_forall (map_sub ..).symm
    vgrow! [b, d, h.2.1, br, j]
  · slab_bound [b, d, br, f]

theorem rest_transport (s : Ev (adj a.1 = a.1)) (b : ‖a‖ ≲ 1) (d : ‖u - v‖ ≲ m)
    (h : AtRest a v z) : AtRest a u z :=
  (Balanced.transport h s b .rfl d).1

end

/-- The map putting raw columns onto the slice is linear. -/
theorem corrected {m : ℝ} (g : Smearing → FieldPair) {w : Modes → FieldPair}
    (t : ∀ b, PairTest (exterior m) (w b))
    (k : ∀ (r : ℝ) b c, w (r • b + c) = r • w b + w c) :
    ∃ T : Modes →L[ℝ] Y m, ∀ b, T b =
      (yCore m).ι (w b) + phase m g (tune m g (detect m ((yCore m).ι (w b)))) := by
  have h : Line (fun _ => True) (fun b => (yCore m).ι (w b)) := by
    intro r b c _ _
    beta_reduce
    rw [k]
    exact (yValid m).lin r (t b).full (t c).full
  let j : Modes →ₗ[ℝ] Y m :=
    ⟨⟨fun b => (yCore m).ι (w b), fun _ _ => h.add trivial trivial⟩,
      fun r _ => h.smul trivial r trivial⟩
  exact ⟨(1 + phase m g ∘L tune m g ∘L detect m) ∘L j.toContinuousLinearMap, fun _ => rfl⟩

def Candidate {m : Hy ℝ} (a a' : Family (Forms m)) (v : Family (Y m)) : Prop :=
  (‖v‖ ≲ 1) ∧ Ev (v ∈ slice m) ∧ Ev (penalty m v = 0) ∧
  ∃ z : Family (H m), Ev (∃ l, incl m l = z) ∧ AtRest a v z ∧ AtRest a' v z

section
variable [Ellipse] {m : Hy ℝ} {a a' : Family (Forms m)} {g : Hy (Smearing → FieldPair)}
  (hp : Ev (0 < m)) (hm : m ≺ 1) (hs : SoundSlice a a' g)
include hp hm hs

theorem corrected_error {u : Hy FieldPair} {v : Family (Y m)} {w : Family (W m)} {b : Hy Modes}
    (t : Ev (PairTest (ball m) u)) (hb : ‖b‖ ≲ 1)
    (hw : Ev (w = tune m g (detect m ((yCore m).ι u))))
    (hv : Ev (v = (yCore m).ι u + phase m g w))
    (err : weight (gauge m u - elliptic m (target b)) ≺ 1) :
    (‖w‖ ≲ 1) ∧ (‖readout m (aux m v) - b‖ ≺ 1) := by
  have r : Ev (Test (ball m) (target b)) := (fitting hm 2.5).mono (test_target b).mono
  have e := (gauge_error hp t r).1.1.trans_strict err
  have d : ‖detect m ((yCore m).ι u)‖ ≲ 1 := by
    vgrow! [e, hat_size hm.bound r, target_cost hm b, hb]
  have bw : ‖w‖ ≲ 1 := by vgrow [hw, d, tune_bound hp hm hs]
  have eq : Ev (readout m (aux m v) - b = readout m (unpack m (
      (detect m ((yCore m).ι u) - hat m (target b)) +
      (detect m ∘L phase m g + push m) w))) := by
    filter_upwards [hp, hv, r] with i p k t
    rw [aux_factor p, k, add_apply, comp_apply]
    simp only [map_sub, map_add, readout_push, unpack_hat t, readout_rule t, moments_target]
    abel
  exact ⟨bw, by vgrow [bw, e, eq, phase_error hp hm hs, unpack_bound m, readout_bound m]⟩

theorem columns :
    ∃ T : Family (Modes →L[ℝ] Y m), ∀ b : Hy Modes, (‖b‖ ≲ 1) →
      Candidate a a' (T b) ∧ (‖readout m (aux m (T b)) - b‖ ≺ 1) := by
  obtain ⟨raw, t, l, h⟩ := hs.columns
  obtain ⟨T, eq⟩ := ev_exists'.mp ((t.and l).mono fun j => corrected g j.1 j.2)
  refine ⟨T, ?_⟩
  intro b hb
  obtain ⟨k, err, stationary⟩ := h b hb
  have u := t.all b
  let w : Family (W m) := tune m g (detect m ((yCore m).ι (raw b)))
  have hv : Ev (T b = (yCore m).ι (raw b) + phase m g w) := eq.all b
  obtain ⟨bw, e⟩ := corrected_error hp hm hs (u.mono PairTest.full) hb (.of_forall rfl) hv err
  refine ⟨⟨?_, ?_, ?_, ?_⟩, e⟩
  · vgrow [k, bw, hv, (phase_ok hm hs).2]
  · filter_upwards [hv, tuned hp hm hs] with i v t
    rw [v]
    exact t _
  · filter_upwards [hv, u, penalty_phase hm hs] with i v t j
    rw [v, map_add, penalty_zero t, j, zero_add]
  -- Use density once more for the stationarity estimates.
  obtain ⟨ξ, p, d⟩ := lens_approx (.of_forall (valid_wall m).toLens) w hp
  obtain ⟨η, y, _, r, r'⟩ := stationary ξ p (by vgrow! [d, bw, hm, wall_size hm.bound p])
  have f : Ev (T b - (yCore m).ι (raw b + g ξ) =
      -(phase m g ((wall m).ι ξ - w))) := by
    filter_upwards [hv, u, p, hs.test, (phase_ok hm hs).1] with i v t x j rule
    rw [v, (yValid m).map_add t.full (j ξ x).full, map_sub, rule x]
    abel
  have bd : ‖T b - (yCore m).ι (raw b + g ξ)‖ ≲ m := by vgrow [d, f, (phase_ok hm hs).2]
  exact ⟨(hCore m).ι η, y.mono (fun h => ⟨_, incl_rule h⟩),
    rest_transport hs.symm hs.norm_a bd r, rest_transport hs.symm' hs.norm_a' bd r'⟩

theorem candidate {b : Hy Modes} (hb : ‖b‖ ≲ 1) :
    ∃ v : Family (Y m), Candidate a a' v ∧ Ev (readout m (aux m v) = b) := by
  obtain ⟨T, h⟩ := columns hp hm hs
  let M : Hy (Modes →L[ℝ] Modes) := readout m ∘L aux m ∘L T
  have e : ‖M - 1‖ ≺ 1 := by
    obtain ⟨c, d, k⟩ := op_witness (M - 1)
    exact k.trans_strict (h c d).2
  obtain ⟨i, d⟩ := inverse_small e
  exact ⟨_, (h (M.inverse b) (by vgrow [d, hb])).1, i.mono (·.self_apply_inverse b)⟩

/-- Match any moment, with exact vanishing of interior penalty
and stationary control of both form and velocity. -/
theorem matched (b : Hy Modes) :
    ∃ (v : Family (Y m)) (z : Family (H m)),
      (‖v‖ ≲ ‖b‖) ∧ Ev (v ∈ slice m) ∧ Ev (readout m (aux m v) = b) ∧
      Ev (penalty m v = 0) ∧ Ev (∃ l, incl m l = z) ∧
      Balanced a v z (m*‖b‖) ∧ Balanced a' v z (m*‖b‖) := by
  have h : ‖‖b‖⁻¹ • b‖ ≲ 1 := by vgrow []
  obtain ⟨v, ⟨k, s, p, z, t, r, r'⟩, e⟩ := candidate hp hm hs h
  refine ⟨‖b‖ • v, ‖b‖ • z, by vgrow [k], s.mono ((slice m).smul_mem _),
    ?_, p.mono (fun f => by rw [map_smul, f, smul_zero]), ?_, rest_scale r _, rest_scale r' _⟩
  · filter_upwards [e] with i f
    rw [map_smul, map_smul, f]
    by_cases j : b = 0
    · rw [j, smul_zero, smul_zero]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr j) _
  · filter_upwards [t] with i f
    obtain ⟨l, j⟩ := f
    exact ⟨‖b‖ • l, by rw [map_smul, j]⟩

end

end Slice

namespace Energy
open ContinuousLinearMap Slice

/-! ## Constraint projection and algebra -/

section

variable {m : ℝ} {a : Forms m}

theorem restrict_restore (h : (block a).IsInvertible) (i : He m) :
    restrict a (restore a i) = i :=
  h.self_apply_inverse i

theorem restore_J (h : (block a).IsInvertible) (i : He m) :
    restore a (restrict a (J m i)) = J m i :=
  congrArg (J m) (h.inverse_apply_self i)

theorem select_apply (a : Forms m) (x : Y m) :
    select a x = project m x - restore a (restrict a (project m x)) :=
  rfl

theorem restrict_select (h : (block a).IsInvertible) (x : Y m) :
    restrict a (select a x) = 0 := by
  rw [select_apply, map_sub, restrict_restore h, sub_self]

theorem select_slice (hp : 0 < m) (a : Forms m) (x : Y m) :
    select a x ∈ slice m := by
  rw [select_apply]
  exact (slice m).sub_mem (project_mem x) (J_slice hp _)

theorem meter_apply (hp : 0 < m) (a : Forms m) (x : Y m) :
    meter m x = aux m (select a x) := by
  rw [select_apply, map_sub, restore, comp_apply, aux_J hp, sub_zero]
  rfl

theorem motion_eq (a : Forms m) (b : Load m) (x : Y m) :
    motion a b x = select a x + restore a (adj (incl m) b.2) := by
  have e : motion a b x = project m x +
      restore a (adj (incl m) (b.2 - a.2 (project m x))) := rfl
  rw [e, map_sub, map_sub, select_apply, restrict, comp_apply]
  abel

theorem solves (h : (block a).IsInvertible) (b : Load m) (x : Y m) :
    violation a b (motion a b x) = 0 := by
  rw [violation, map_sub]
  change restrict a (motion a b x) - _ = _
  rw [motion_eq, map_add, restrict_select h, restrict_restore h, zero_add, sub_self]

theorem antisym (hp : 0 < m) (x y : Y m) :
    ⟪symp m x, y⟫_ℝ = -⟪symp m y, x⟫_ℝ := by
  rw [← adj_right, adj_symp hp, neg_apply, inner_neg_right, real_inner_comm]

theorem skew_apply (x y : Y m) :
    ⟪skew m x, y⟫_ℝ = ⟪symp m (project m x), project m y⟫_ℝ :=
  adj_left ..

theorem skew_adj (hp : 0 < m) : adj (skew m) = -skew m := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adj_left, real_inner_comm, neg_apply, inner_neg_left, skew_apply, skew_apply, antisym hp]

theorem pen_pair (d : ℝ) (a : Forms m) (u v : Y m) :
    ⟪penalized d a u, v⟫_ℝ = ⟪a.1 u, v⟫_ℝ +
      d * (⟪penalty m u, v⟫_ℝ + ⟪a.2 u, a.2 v⟫_ℝ) := by
  rw [penalized, add_apply, smul_apply, add_apply, comp_apply,
    inner_add_left, real_inner_smul_left, inner_add_left, adj_left]

theorem total_pair (d : ℝ) (a : Forms m) (x y : Y m) :
    ⟪total d a x, y⟫_ℝ = ⟪penalized d a (select a x), select a y⟫_ℝ +
      ⟪x - select a x, y - select a y⟫_ℝ +
      (d*m^2) * ⟪meter m x, meter m y⟫_ℝ := by
  simp only [total, add_apply, comp_apply, inner_add_left, smul_apply,
    real_inner_smul_left, adj_left, sub_apply, one_apply_eq_self]

theorem symmetric (h : adj a.1 = a.1) (d : ℝ) : adj (total d a) = total d a := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adj_left, real_inner_comm, total_pair, total_pair, pen_pair, pen_pair,
    adj_symmetric h, adj_symmetric (adj_penalty m)]
  simp only [real_inner_comm]

theorem skew_drift (hp : 0 < m) (d : ℝ) (x y : Y m) :
    ⟪skew m (drift m d x), y⟫_ℝ = (d*m^2) * ⟪meter m x, meter m y⟫_ℝ := by
  have e : ⟪meter m x, meter m y⟫_ℝ =
      ⟪lift m (meter m x), symp m (project m y)⟫_ℝ :=
    adj_right (lift m) _ _
  rw [e, drift, smul_apply, comp_apply, map_smul, real_inner_smul_left,
    skew_apply, project_eq (lift_slice hp _), antisym hp, neg_mul_neg, real_inner_comm]

theorem rhs (hp : 0 < m) (d : ℝ) (a : Forms m) (b : Load m) (x xd y : Y m) :
    ⟪skew m (xd - drift m d x) + total d a x - force d a b, y⟫_ℝ =
      ⟪skew m xd, y⟫_ℝ + ⟪penalized d a (motion a b x) - b.1, select a y⟫_ℝ +
      ⟪x - select a x, y - select a y⟫_ℝ := by
  rw [map_sub, inner_sub_left, inner_add_left, inner_sub_left, skew_drift hp, total_pair,
    force, adj_left, motion_eq, map_add]
  simp only [inner_sub_left, inner_add_left]
  ring

theorem defect_pair (d : ℝ) (a : Forms m) (b : Load m) (u ud y w : Y m) :
    ⟪defect d a b u ud (d • a.2 u + incl m (adj (restore a) w)), y⟫_ℝ =
      ⟪symp m ud, y⟫_ℝ + ⟪penalized d a u - b.1, y⟫_ℝ +
      ⟪w, restore a (restrict a y)⟫_ℝ := by
  rw [defect, inner_sub_left, inner_add_left, inner_add_left, inner_add_left, adj_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, ← adj_right (incl m), adj_left,
    inner_sub_left, pen_pair, restrict, comp_apply]
  ring

theorem recovery (hp : 0 < m) (d : ℝ) (a : Forms m) (b : Load m) (x xd : Y m) (i : He m) :
    adj (project m) (defect d a b (motion a b x) (project m xd + J m i) (multiplier d a b x)) =
    adj (project m) (skew m (xd - drift m d x) + total d a x - force d a b) := by
  apply ext_inner_right ℝ
  intro y
  rw [adj_left, adj_left, rhs hp, multiplier, defect_pair, map_add, inner_add_left,
    antisym hp (J m i), symp_null (project_mem y), skew_apply, project_eq (project_mem y)]
  have e : restore a (restrict a (project m y)) = project m y - select a (project m y) := by
    rw [select_apply, project_eq (project_mem y), sub_sub_cancel]
  rw [e]
  simp only [inner_add_left, inner_sub_left, inner_sub_right]
  ring

end

/-! ## Varying the projected energy -/

def arc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (t : ℝ) :=
  x + t • y

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem origin (x y : E) : arc x y 0 = x := by rw [arc, zero_smul, add_zero]

theorem arc_deriv (x y : E) : HasDerivAt (arc x y) y 0 := by
  unfold arc
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x

theorem tangent {f g : ℝ → E} {v : E} (h : Tendsto g (𝓝 0) (𝓝 v))
    (e : ∀ᶠ t in 𝓝 0, f t - f 0 = -(t • g t)) : HasDerivAt f (-v) 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (h.neg.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t k j
  rw [slope_def_module, sub_zero, k, smul_neg, inv_smul_smul₀ (show t ≠ 0 from j)]

end

section

variable {m : ℝ} {a : Forms m}

theorem restrict_arc (a b : Forms m) (t : ℝ) (x : Y m) :
    restrict (arc a b t) x = restrict a x + t • restrict b x := by
  simp only [restrict, comp_apply]
  change adj (incl m) (a.2 x + t • b.2 x) = _
  rw [map_add, map_smul]

theorem block_lim (a b : Forms m) :
    Tendsto (fun t => block (arc a b t)) (𝓝 0) (𝓝 (block a)) := by
  have e : (fun t => block (arc a b t)) = arc (block a) (block b) := by
    funext t
    exact ContinuousLinearMap.ext (fun i => restrict_arc a b t (J m i))
  rw [e]
  simpa only [ContinuousAt, origin] using (arc_deriv (block a) (block b)).continuousAt

theorem good (h : ‖block a - 1‖ < 1/2) : (block a).IsInvertible :=
  (inverse_near_one h.le).1

theorem arc_good (h : ‖block a - 1‖ < 1/2) (b : Forms m) :
    ∀ᶠ t in 𝓝 (0:ℝ), (block (arc a b t)).IsInvertible :=
  (((block_lim a b).sub_const 1).norm.eventually (gt_mem_nhds h)).mono fun _ => good

theorem restore_lim (h : (block a).IsInvertible) (b : Forms m) (i : He m) :
    Tendsto (fun t => restore (arc a b t) i) (𝓝 0) (𝓝 (restore a i)) := by
  have l := (h.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp (block_lim a b)
  exact ((J m).continuous.tendsto _).comp (((apply ℝ _ i).continuous.tendsto _).comp l)

theorem select_sub (a c : Forms m) (h : (block c).IsInvertible) (x : Y m) :
    select c x - select a x = -(restore c (restrict c (select a x))) := by
  have e (i : He m) : restore c (restrict c (restore a i)) = restore a i :=
    restore_J h _
  rw [select_apply, select_apply, map_sub, map_sub, e]
  abel

def speed (a a' : Forms m) (u : Y m) :=
  -(restore a (restrict a' u))

theorem select_deriv (h : ‖block a - 1‖ < 1/2) (a' : Forms m) (x : Y m) :
    HasDerivAt (fun t => select (arc a a' t) x) (speed a a' (select a x)) 0 := by
  refine tangent (restore_lim (good h) a' (restrict a' (select a x))) ?_
  filter_upwards [arc_good h a'] with t k
  rw [origin, select_sub _ _ k, restrict_arc, restrict_select (good h), zero_add, map_smul]

/-- Energy formula with an arbitrary exterior multiplier. This
will let us use the full Hessian bounds for phase/multiplier pairs. -/
theorem identity (h : (block a).IsInvertible) {x u : Y m} (e : select a x = u)
    {z : H m} (hz : ∃ l, incl m l = z) (d : ℝ) :
    ⟪total d a x, x⟫_ℝ =
      action a u z + ‖x-u‖^2 +
      d * (⟪penalty m u, u⟫_ℝ + ‖a.2 u‖^2 + m^2 * ‖meter m x‖^2) := by
  have k : ⟪a.2 u, z⟫_ℝ = 0 := by
    obtain ⟨l, rfl⟩ := hz
    rw [← adj_left, ← e]
    change ⟪restrict a (select a x), l⟫_ℝ = 0
    rw [restrict_select h, inner_zero_left]
  rw [total_pair, e, pen_pair, action, k]
  simp only [real_inner_self_eq_norm_sq]
  ring

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem inner_deriv {g : ℝ → F} {v : F} (h : HasDerivAt g v 0) (x : F) :
    HasDerivAt (fun t => ⟪g t, x⟫_ℝ) ⟪v, x⟫_ℝ 0 := by
  refine (h.inner ℝ (hasDerivAt_const 0 x)).congr_deriv ?_
  rw [inner_zero_right, zero_add]

theorem compare {f : E → F →L[ℝ] F} {a b : E} {x : F} {v : ℝ}
    (h : HasDerivAt (fun t => ⟪f (arc a b t) x, x⟫_ℝ) v 0) :
    |⟪fderiv ℝ f a b x, x⟫_ℝ| ≤ |v| := by
  by_cases j : DifferentiableAt ℝ f a
  · have j0 : HasFDerivAt f (fderiv ℝ f a) (arc a b 0) := by rw [origin]; exact j.hasFDerivAt
    have e : HasDerivAt (fun t => f (arc a b t) x) (fderiv ℝ f a b x) 0 :=
      (apply ℝ F x).hasFDerivAt.comp_hasDerivAt _ (j0.comp_hasDerivAt _ (arc_deriv ..))
    rw [(inner_deriv e x).unique h]
  · rw [fderiv_zero_of_not_differentiableAt j, zero_apply, zero_apply, inner_zero_left, abs_zero]
    exact abs_nonneg _
end

section
variable {m : ℝ} {a : Forms m}

def velocity (d : ℝ) (a a' : Forms m) (x u s : Y m) (z : H m) : ℝ :=
  action a' u z + 2 * ⟪a.1 u + adj a.2 z, s⟫_ℝ + 2 * ⟪x-u, -s⟫_ℝ +
  d * (2 * ⟪penalty m u, s⟫_ℝ + 2 * ⟪a.2 u, a'.2 u + a.2 s⟫_ℝ)

theorem differentiate (hs : adj a.1 = a.1) (d : ℝ) (a' : Forms m) (x : Y m) (z : H m)
    {y : ℝ → Y m} {u s : Y m} (h : HasDerivAt y s 0) (e : y 0 = u) :
    HasDerivAt (fun t =>
      action (arc a a' t) (y t) z + ‖x-y t‖^2 +
      d * (⟪penalty m (y t), y t⟫_ℝ + ‖(arc a a' t).2 (y t)‖^2 + m^2 * ‖meter m x‖^2))
      (velocity d a a' x u s z) 0 := by
  have q := ((arc_deriv a.1 a'.1).clm_apply h).inner ℝ h
  have c := (arc_deriv a.2 a'.2).clm_apply h
  have p := ((penalty m).hasFDerivAt.comp_hasDerivAt _ h).inner ℝ h
  have r := (q.add ((inner_deriv c z).const_mul 2)).add (h.const_sub x).norm_sq
  refine (r.add (((p.add c.norm_sq).add_const _).const_mul d)).congr_deriv ?_
  simp only [Function.comp_apply, origin, e, inner_add_left, velocity, action, adj_left]
  rw [adj_symmetric hs s u, adj_symmetric (adj_penalty m) s u, real_inner_comm _ z]
  ring

theorem rate (h : ‖block a - 1‖ < 1/2) (hs : adj a.1 = a.1)
    {x u : Y m} (e : select a x = u) {z : H m} (hz : ∃ l, incl m l = z)
    (d : ℝ) (a' : Forms m) :
    |⟪fderiv ℝ (total d) a a' x, x⟫_ℝ| ≤ |velocity d a a' x u (speed a a' u) z| := by
  subst u
  apply compare
  refine (differentiate hs d a' x z (select_deriv h a' x)
    (by rw [origin])).congr_of_eventuallyEq ?_
  filter_upwards [arc_good h a'] with t k using identity k rfl hz d

end

/-! ## Energy comparison

Action has controlled signed error relative to the fast subspace,
after allowing the stationary column and its multiplier.
-/

/-- Scalar comparison. F is action on the slice. w measures the phase
remainder after subtracting the moment column. q is its quadratic form.
p, c, y are interior penalty, constraint norm and m times the auxiliary norm.
r measures the size of the column times m. -/
theorem positive {F total w q p c y gap d n r : Hy ℝ}
    (hd : 1 ≺ d) (pd : Ev (0 < d))
    (hn : Ev (n = w + y))
    (hr : r ≲ y)
    (hp : Ev (0 ≤ p))
    (eq : Ev (total = F + d * (p + c^2 + y^2) + gap^2))
    (bd : F ≲ n^2)
    (err : F - q ≲ n*r)
    (fastDir : r ≺ n → c ≺ n → p ≺ n^2 → max q 0 ≺ n^2 → w ≺ n) :
    (n+gap)^2 ≲ total ∧ Ev (0 ≤ total) := by
  by_cases cost : n^2 ≲ p + c^2 + y^2
  · ugrow [hp, eq, cost, hd, pd, bd]
  -- Otherwise the penalties are small on the comparison scale n.
  have rsmall : r ≺ n := by ugrow [hr, hp, cost]
  have pos : n^2 ≲ max q 0 := by
    by_contra h
    have := fastDir rsmall (by ugrow [hp, cost]) (by ugrow [hp, cost]) h
    exact cost (by ugrow [hp, hn, this])
  ugrow [rsmall, err, pos, max_facts q, pd, hp, eq]

theorem inner_bound {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E]
    [∀ [UIdx], InnerProductSpace ℝ E] {x y : Family E} {n : Hy ℝ}
    (h : ‖x‖ ≲ n) (k : ‖y‖ ≲ n) :
    2 * ⟪x, y⟫_ℝ ≲ n^2 := by
  slab_bound [h, k]

section

variable {m d : Hy ℝ} {a a' : Family (Forms m)}

/-- The derivative bound when balanced at scale n. -/
theorem velocity_bound {x u : Family (Y m)} {z : Family (H m)} {n : Hy ℝ}
    (hd : 1 ≺ d) (hn : Ev (0 ≤ n))
    (h : Balanced a u z n)
    (h' : Balanced a' u z n)
    (p : ‖penalty m u‖ ≲ n)
    (ba : ‖a‖ ≲ 1)
    (br : ‖restore a‖ ≲ 1) :
    velocity d a a' x u (speed a a' u) z ≲ d * (n + ‖x-u‖)^2 := by
  have s : ‖speed a a' u‖ ≲ n := by
    simp only [speed, restrict, comp_apply, norm_neg]
    slab_bound [br, incl_bound m, h'.2.1]
  have c : ‖a'.2 u + a.2 (speed a a' u)‖ ≲ n := by vgrow [h'.2.1, s, ba]
  have j : n^2 ≲ d * (n + ‖x-u‖)^2 := by ugrow [hn, hd]
  refine (((h'.2.2.add (inner_bound h.1 s)).trans j).add ?_).add ?_
  · slab_bound [hn, hd, s]
  · exact Bound.mul .rfl (((inner_bound p s).add (inner_bound h.2.1 c)).trans
      (by ugrow [hn]))

structure Ready (d : Hy ℝ) (a a' : Family (Forms m)) (g : Hy (Smearing → FieldPair)) : Prop where
  pos : Ev (0 < m)
  small : m ≺ 1
  sound : SoundSlice a a' g
  dpos : Ev (0 < d)
  large : 1 ≺ d

variable [Ellipse] {g : Hy (Smearing → FieldPair)} (h : Ready d a a' g)

namespace Ready

include h

theorem near : Ev (‖block a - 1‖ < 1/2) :=
  tiny_lt (block_close h.pos h.small h.sound) (by norm_num)

theorem restore_bound : ‖restore a‖ ≲ 1 := by
  have i := (inverse_small (block_close h.pos h.small h.sound)).2
  unfold restore
  vgrow [i, J_bound h.pos h.small]

omit h [Ellipse] in
theorem pen_diff {m : ℝ} (u v : Y m) (k : penalty m v = 0) :
    penalty m u = penalty m (u-v) ∧
    ⟪penalty m (u-v), u-v⟫_ℝ = ⟪penalty m u, u⟫_ℝ := by
  rw [map_sub, k, sub_zero]
  refine ⟨rfl, ?_⟩
  rw [inner_sub_right, adj_symmetric (adj_penalty m) u v, k, inner_zero_left, sub_zero]

theorem remainder {u v : Family (Y m)} {n r : Hy ℝ}
    (hu : Ev (u ∈ slice m)) (hv : Ev (v ∈ slice m))
    (hmom : Ev (readout m (aux m v) = readout m (aux m u)))
    (hp : Ev (penalty m v = 0))
    (hw : ‖u-v‖ ≲ n) (hc : ‖a.2 v‖ ≲ r)
    (hr : r ≺ n) (c : ‖a.2 u‖ ≺ n) (p : ⟪penalty m u, u⟫_ℝ ≺ n^2)
    (q : max ⟪a.1 (u-v), u-v⟫_ℝ 0 ≺ n^2) :
    ‖u-v‖ ≺ n := by
  refine fast h.pos h.small h.sound ?_ ?_ hw q ?_ ?_
  · exact (hu.and hv).mono (fun k => (slice m).sub_mem k.1 k.2)
  · exact hmom.mono fun k => by rw [map_sub, map_sub, k, sub_self]
  · simp only [map_sub]
    vgrow [c, hc, hr]
  · exact (Bound.of_ev_eq (hp.mono (fun k => (pen_diff u v k).2))).trans_strict p

/-- Compare at the expense scale n. -/
theorem estimate {x u v : Family (Y m)} {z : Family (H m)} {n r : Hy ℝ}
    (ex : Ev (select a x = u)) (hv : Ev (v ∈ slice m))
    (hmom : Ev (readout m (aux m v) = readout m (aux m u)))
    (hp : Ev (penalty m v = 0)) (hz : Ev (∃ l, incl m l = z))
    (b : Balanced a v z r) (b' : Balanced a' v z r)
    (hn : Ev (n = ‖u-v‖ + m * ‖meter m x‖))
    (hr : r ≲ m * ‖meter m x‖) :
    ((n + ‖x-u‖)^2 ≲ ⟪total d a x, x⟫_ℝ) ∧ Ev (0 ≤ ⟪total d a x, x⟫_ℝ) ∧
    (⟪fderiv ℝ (total d) a a' x, x⟫_ℝ ≲ d * (n + ‖x-u‖)^2) := by
  have hu : Ev (u ∈ slice m) := by
    filter_upwards [ex, h.pos] with i e p
    rw [← e]
    exact select_slice p ..
  have hw : ‖u-v‖ ≲ n := by ugrow [hn, h.pos]
  have br : r ≲ n := by ugrow [hr, hn, h.pos]
  obtain ⟨bal, err⟩ := b.transport h.sound.symm h.sound.norm_a br hw
  have comparePos := positive (total := ⟪total d a x, x⟫_ℝ) (gap := ‖x-u‖)
    h.large h.dpos hn hr (.of_forall (penalty_pos u))
    (by
      filter_upwards [h.near, ex, hz] with i t e k
      rw [identity (good t) e k, mul_pow]
      abel) bal.2.2 err
    (h.remainder hu hv hmom hp hw b.2.1)
  refine ⟨comparePos.1, comparePos.2, ?_⟩
  have bal' := (b'.transport h.sound.symm' h.sound.norm_a' br hw).1
  have p : ‖penalty m u‖ ≲ n := by
    vgrow [hw, hp.mono (fun k => (pen_diff u v k).1), penalty_bound m]
  refine (Bound.of_abs_le ?_).trans (velocity_bound h.large (by ugrow [hn, h.pos])
    bal bal' p h.sound.norm_a h.restore_bound)
  filter_upwards [h.near, h.sound.symm, ex, hz] with i t s e k using rate t s e k d a'

theorem energy :
    Ev (∀ x : Y m, m^2 * ‖x‖^2 ≤ d^2 * ⟪total d a x, x⟫_ℝ ∧
      |⟪fderiv ℝ (total d) a a' x, x⟫_ℝ| ≤ d^2 * ⟪total d a x, x⟫_ℝ) := by
  rw [ev_forall']
  intro x
  let u : Family (Y m) := select a x
  obtain ⟨v, z, bv, hv, mom, p, hz, b, b'⟩ := matched h.pos h.small h.sound (readout m (aux m u))
  let n : Hy ℝ := ‖u-v‖ + m * ‖meter m x‖
  have hn : Ev (n = ‖u-v‖ + m * ‖meter m x‖) := .of_forall rfl
  have k : ‖readout m (aux m u)‖ ≲ ‖meter m x‖ := by
    have e : Ev (meter m x = aux m u) := h.pos.mono (fun i => meter_apply i a x)
    vgrow [e, readout_bound m]
  have ex : Ev (select a x = u) := .of_forall rfl
  obtain ⟨pos, s, t⟩ := h.estimate ex hv mom p hz b b' hn (.mul .rfl k)
  have ucost : m * ‖u‖ ≲ n := by vgrow! [h.pos, h.small, hn, bv.trans k]
  have xcost : m * ‖x‖ ≲ n + ‖x-u‖ := by
    have nn : Ev (0 ≤ n) := by ugrow [h.pos, hn]
    vgrow! [ucost, nn, h.small]
  ugrow [xcost, pos, s, t, h.large]

theorem total_bound : ‖total d a‖ ≲ d := by
  have i : ‖ContinuousLinearMap.id ℝ (Y m)‖ ≲ 1 :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall norm_id_le)
  have r : ‖restrict a‖ ≲ 1 := by
    unfold restrict
    slab_bound [incl_bound m, h.sound.norm_a]
  have s : ‖select a‖ ≲ 1 := by
    change ‖(ContinuousLinearMap.id ℝ (Y m) - restore a ∘L restrict a) ∘L project m‖ ≲ 1
    vgrow [i, r, h.restore_bound, project_bound m]
  have p : ‖penalized d a‖ ≲ d := by
    unfold penalized
    slab_bound [h.large, h.sound.norm_a, penalty_bound m]
  unfold total
  simp only [show ∀ m, (1 : Operator m) = ContinuousLinearMap.id ℝ _ from fun _ => rfl]
  slab_bound [p, s, i, h.small, h.large, meter_bound h.pos h.small]

theorem drift_bound : Ev (‖drift m d‖ ≤ d^2 * m^2) := by
  unfold drift
  vgrow [lift_bound h.small, meter_bound h.pos h.small, h.large]

theorem stable : Ev (Stable d (d^2) a a' g) := by
  have k : 1 ≺ d^2 := by ugrow [h.large]
  have major : ∀ {x : Hy ℝ}, (x ≲ 1) → Ev (x ≤ d^2) := by intro x t; ugrow [k, t]
  have b : m * ‖symp m‖ ≲ 1 := by ugrow [(symp_bound h.pos h.small.bound).2]
  have t : Ev (‖total d a‖ ≤ d^2) := by ugrow [h.total_bound, h.large]
  filter_upwards [major h.sound.norm_a, major h.sound.norm_a', major b,
    major (J_bound h.pos h.small), major (meter_bound h.pos h.small), h.near, h.sound.symm,
    h.energy, t, h.pos, h.drift_bound,
    spans h.pos h.small h.sound k (.of_forall (sq_nonneg _))]
    with i f v w j r t s e z p dcost gen
  exact ⟨f, v, norm_project m, norm_incl m, norm_penalty m, w, j, r, t.le,
    symmetric s d, fun x => (e x).1, fun x => (e x).2, z, skew_adj p, dcost,
    solves (good t), recovery p d a, gen⟩

end Ready
end

theorem underspill (p : Hy (ℝ → Prop))
    (h : ∀ d : Hy ℝ, Ev (0 < d) → (1 ≺ d) → Ev (p d)) :
    ∃ d : ℝ, 0 < d ∧ Ev (p d) := by
  by_contra k
  obtain ⟨N, t, f⟩ := overspill (fun n => ¬p (n+1))
    (fun n => ev_not.mpr fun b => k ⟨n+1, by positivity, b⟩)
  apply ev_not.mp f
  refine h (N+1) (.of_forall (by intro; positivity)) ?_
  rintro ⟨c, _, e⟩
  obtain ⟨n, j⟩ := exists_nat_gt c
  obtain ⟨i, g, r⟩ := (e.and (near_atTop.mp t n)).exists_point
  rw [abs_one, mul_one] at g
  exact (not_le_of_gt j) (((Nat.cast_le.mpr r).trans
    (le_add_of_nonneg_right zero_le_one)).trans ((le_abs_self _).trans g))

end Energy

public theorem makeSeal [Ellipse] : Seal where
  uniform P h := by
    have large (d : Hy ℝ) (p : Ev (0 < d)) (q : 1 ≺ d) :
        Ev (∀ s, P s → s.stable d (d^2)) := by
      rw [ev_forall]
      intro s
      rw [ev_imp]
      intro hs
      obtain ⟨pos, small, sound⟩ := h s hs
      exact Energy.Ready.stable ⟨pos, small, sound, p, q⟩
    obtain ⟨d, p, r⟩ := Energy.underspill (fun d => ∀ s, P s → s.stable d (d^2)) large
    exact ⟨d, d^2, p, pow_pos p _, r⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Slab.makeSeal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
