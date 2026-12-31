module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ribbon.Basic
public import OAI.Analysis.IncompressibleFlow.Cubature.DiffusionStretching
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.Analysis.Calculus.JetBounds.Pointwise
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Charging one slice of a moving piece

With fixed affine spatial chart and its velocity at a time, Lie
differentiation in `Calculus` compared the local and posed laws. Here we
actually move the charts. The estimate needs only a test at one point in
the arena; the local law or smallness alternatives have to cover that point
through the slice, even though their regions in posed coordinates may change.

We use crude polynomial constants everywhere. In dependence on the length
of the slice the powers must be better. Even interpolating the spatial
jets, we can afford the square root loss in the Euler defect.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.Ribbon

open Set
open scoped FastVector

/-! ## Identity for the instantaneous defect -/

namespace Piece

theorem defect (p : Piece) {t x u} (hg : ContDiffAt ℝ 2 (p.g t) ((p.pose t).home x))
    (hu : DifferentiableAt ℝ u x) (sol : coordDivergence u x = 0) (ν α : ℝ) :
    p.q' t x - α • Cubature.rate ν u (p.q t) x =
    p.L • (p.pose t).push
      (p.g' t - (p.pose t).rate (α * ν) ((p.pose t).plan (α • u)) (p.g t)) x := by
  have h (f : Wind) :
      α • Cubature.rate ν u f x =
        (α * ν) • coordLaplacian f x - lieTwo (α • u) f x := by
    rw [Cubature.rate_eq, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_smul,
      lieTwo_op.const_smul_left_pi, Pi.smul_apply, lieTwo_of_coordDivergence_zero sol]
  rw [h, ← (p.pose t).defect hg (hu.const_smul α)]
  have l (f : Wind) : coordLaplacian (p.L • f) x =
    p.L • coordLaplacian f x := coordLaplacian_const_smul p.L f x
  unfold q' q
  rw [l, lieTwo_op.const_smul_right_pi, smul_comm (α * ν), smul_sub, smul_sub]
  rfl

end Piece

namespace Ride

variable {p : ℝ → Ride} {I : Set ℝ} {g g' : ℝ → Wind}

theorem Moves.push (hp : Moves p I)
    (hd : HasDtR g g' I) (hc : SpatialContDiffOn 1 g (I ×ˢ univ)) :
    HasDtR (fun t => (p t).push (g t)) (fun t => (p t).pushRate (g t) (g' t)) I := by
  intro x
  constructor
  · exact hp.coeff.cont.clm_apply (hc.continuousOn.comp
      (continuousOn_id.prodMk (hp.home x).cont) (fun t ht => ⟨ht, trivial⟩))
  · intro t ht
    have hi := (hp.coeff.deriv t ht).clm_apply
      (hc.chain ht Filter.univ_mem (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left)
        ((hp.home x).deriv t ht) ((hd _).deriv t ht))
    have hg : DifferentiableAt ℝ (g t) ((p t).home x) := hc.diff le_rfl ⟨ht, trivial⟩
    refine hi.congr_deriv ?_
    change _ = (p t).push (g' t) x - lieTwo (p t).spin ((p t).push (g t)) x
    change _ = _ - (_ + mtrace (fderiv ℝ (p t).spin x) • _)
    rw [lieBracket, advect_eq_fderiv, advect_eq_fderiv, ((p t).hasFDerivAt_spin x).fderiv,
      ((p t).hasFDerivAt_push hg).fderiv]
    simp only [map_add, map_neg, sub_apply, smul_apply, mul_apply_eq_comp, Seat.push,
      spin, expansion]
    abel

end Ride

variable {p : Piece} {a b d t ν P ε : ℝ} {u v g : Wind} {x : R3}

theorem Piece.Good.derivative (hp : p.Good a b P) :
    HasDtR p.q p.q' (Icc a b) := by
  have hc : SpatialContDiffOn 1 p.g (Icc a b ×ˢ univ) :=
    SpatialContDiffOn.of_pointwise (m := 1) isOpen_univ zero_lt_one
      (fun t ht => (hp.jet t ht).order (by decide)) (fun y _ => (hp.evolves y).cont)
  exact (hp.moves.push hp.evolves hc).map (p.L • 1)

/-! ## Elementary costs -/

variable {A B : ℝ}

theorem lie_le (hu : JetBoundAt 1 1 1 u x A) (hg : JetBoundAt 1 1 1 g x B) :
    ‖lieTwo u g x‖ ≤ 9 * A * B := by
  have h := (hu.lieTwo hg (k := 0) zero_lt_one).norm_le
  norm_num [pdCost] at h
  exact h

theorem Ride.spin_jet (h : 1024 ≤ P) {r : Ride}
    (hr : r.Bounds P) (hv : ‖r.A'‖ ≤ P ∧ ‖r.c'‖ ≤ P) (hx : ‖x‖ ≤ 2 * P) :
    JetBoundAt 1 1 1 r.spin x (P ^ 4) := by
  refine ((((JetBoundAt.id.sub (JetBoundAt.const r.c)).map r.inv).map r.A').add
    (JetBoundAt.const r.c')).weaken ?_
  rw [max_eq_right zero_le_one]
  pay [h, hr.c, hr.inv, hv.1, hv.2, hx]

theorem Seat.Bounds.push_norm {s : Seat} (hs : s.Bounds P)
    (h : ‖g (s.home x)‖ ≤ B) : ‖s.push g x‖ ≤ P ^ 4 * B :=
  (s.coeff.le_opNorm _).trans (mul_le_mul hs.coeff h (norm_nonneg _) (by positivity))

namespace Piece.Good
variable (hp : p.Good a b P)
include hp

public theorem tail (ht : t ∈ Ico a b) (y) : p.Tail P t y :=
  ⟨(hp.jet t (Ico_subset_Icc_self ht) y trivial).order (by decide), hp.dot t ht y⟩

public theorem qbound (ht : t ∈ Icc a b) :
    JetBoundOn 4 1 1 (p.q t) univ (P ^ 10) := fun _ _ =>
  (((hp.pose t ht).push_jet zero_le_one (hp.jet t ht _ trivial)).const_smul p.L).weaken
    (by pay [hp.scale])

theorem tail_bound (h : 1024 ≤ P) (ht : t ∈ Ico a b) (hx : ‖x‖ ≤ 2 * P)
    (he : p.Tail ε t ((p.pose t).home x)) :
    JetBoundAt 2 1 1 (p.q t) x (P ^ 8 * ε) ∧ ‖p.q' t x‖ ≤ P ^ 20 * ε := by
  have hr := hp.pose t (Ico_subset_Icc_self ht)
  have hs := Ride.spin_jet h hr (hp.vel t ht) hx
  have hq := hr.push_jet zero_le_one he.1
  constructor
  · exact (hq.const_smul p.L).weaken (by pay [hp.scale, h, he.1.nonneg])
  · change ‖p.L • ((p.pose t).push (p.g' t) x -
      lieTwo (p.pose t).spin ((p.pose t).push (p.g t)) x)‖ ≤ _
    pay [hr.push_norm he.2, lie_le hs (hq.order (by decide)), hp.scale, h, he.1.nonneg]

/-- Coarse Lipschitz estimate (arena and fixed unit enlargement). -/
public theorem flicker (h : 1024 ≤ P) (ht : t ∈ Icc a b) (hx : ‖x‖ ≤ 2 * P) :
    ‖p.q t x - p.q a x‖ ≤ P ^ 50 * (t - a) := by
  refine (hp.derivative x).norm_sub_left (fun t ht => ?_) ht
  exact (hp.tail_bound h ht hx (hp.tail ht _)).2.trans (by pay [h])

end Piece.Good

/-- The bill to be tested at an arena point x. u and d are the velocity and
duration seen by this step; we need the velocity jet only **at x**.

`fits` allows the source some error both in the speed (ratio to nominal
time) and in matching its drift to u in posed coordinates. Or the source
can always claim to be negligible! This last alternative gives the coarse
charge, taking ε = P (`Piece.Good.tail`).
-/
public structure Test (a b d ν P ε : ℝ) (p : Piece) (u : Wind) (x : R3) : Prop where
  large : 1024 ≤ P
  pos : a < b
  effective : d ∈ Icc ((b - a) / 2) (2 * (b - a))
  visc : ν ∈ Icc 0 P
  loc : ‖x‖ ≤ P
  jet : JetBoundAt 1 1 1 u x P
  sol : coordDivergence u x = 0
  good : p.Good a b P
  ok : 0 ≤ ε
  fits : ∀ t ∈ Ico a b, ∃ α, |α - d / (b - a)| ≤ ε ∧ p.Fits ε ν α t u x

private theorem residual {s : Seat} {y : R3} {μ : ℝ}
    (hd : DifferentiableAt ℝ u y)
    (he : JetBoundAt 1 1 1 (v - u) y ε) (hg : JetBoundAt 1 1 1 g y A) :
    ‖s.rate μ v g y - s.rate μ u g y‖ ≤ 9 * ε * A := by
  have hv : DifferentiableAt ℝ v y := by
    simpa using (he.smooth.differentiableAt (by simp)).add hd
  rw [norm_sub_rev, Seat.rate, Seat.rate, sub_sub_sub_cancel_left,
      ← lieTwo_op.sub_left_pi hv hd]
  exact lie_le he hg

namespace Test

variable (h : Test a b d ν P ε p u x)
include h

theorem left : a ∈ Icc a b := left_mem_Icc.mpr h.pos.le
theorem right : b ∈ Icc a b := right_mem_Icc.mpr h.pos.le
theorem gap : 0 < b - a := sub_pos.mpr h.pos
theorem dt : 0 < d := lt_of_lt_of_le (half_pos h.gap) h.effective.1
theorem time (ht : t ∈ Icc a b) : t - a ≤ 2 * d := (sub_le_sub_right ht.2 a).trans
  ((div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp h.effective.1)
theorem ratio : |d / (b - a)| ≤ 2 := by pay [h.effective.2, h.dt, h.gap]

abbrev quote (_h : Test a b d ν P ε p u x) (t : ℝ) := Cubature.rate ν u (p.q t) x

theorem q2 (ht : t ∈ Icc a b) : JetBoundAt 2 1 1 (p.q t) x (P ^ 10) :=
  (h.good.qbound ht x trivial).order (by decide)

theorem quoted (hg : JetBoundAt 2 1 1 (p.q t) x B) : ‖h.quote t‖ ≤ P ^ 2 * B :=
  (Cubature.norm_rate_le ν h.jet hg).trans (by pay [h.visc.1, h.visc.2, hg.nonneg, h.large])

/-! ## Across-slice variation

Interpolating difference jets saves us needing any chamber's estimate
of derivatives on its velocity through a whole inner slice.
-/

theorem qdiff (ht : t ∈ Icc a b) :
    JetBoundAt 2 1 1 (p.q t - p.q a) x (P ^ 60 * √d) := by
  have hl : ∀ y ∈ Metric.closedBall x 1, ‖(p.q t - p.q a) y‖ ≤ P ^ 50 * (2 * d) := by
    intro y hy
    have hy' : ‖y‖ ≤ 2 * P := by
      rw [← dist_zero_right, two_mul]
      exact (dist_triangle y x 0).trans (add_le_add
        ((Metric.mem_closedBall.mp hy).trans (by pay [h.large]))
        ((dist_zero_right x).trans_le h.loc))
    exact (h.good.flicker h.large ht hy').trans
      (mul_le_mul_of_nonneg_left (h.time ht) (by positivity))
  refine ((((h.good.qbound ht).sub (h.good.qbound h.left)).subset (subset_univ _)).interp_half
    (k := 2) zero_lt_one hl).weaken ?_
  pay [interpCost_one_le, h.large, interpCost_pos 1, h.dt]

theorem rate_diff (ht : t ∈ Icc a b) :
    ‖h.quote t - h.quote a‖ ≤ P ^ 70 * √d := by
  rw [quote, quote, ← Cubature.rate_sub_right ν u (h.q2 ht).smooth (h.q2 h.left).smooth]
  exact (Cubature.norm_rate_le ν h.jet (h.qdiff ht)).trans
    (by pay [h.visc.1, h.visc.2, h.large])

/-! ## Fine test -/

/-- The defect in the raw chart, on matching rate to residual. -/
theorem tuned (ht : t ∈ Ico a b) :
    ‖p.q' t x - (d / (b - a)) • h.quote t‖ ≤ P ^ 24 * ε := by
  obtain ⟨α, he, hf⟩ := h.fits t ht
  have hi := Ico_subset_Icc_self ht
  rcases hf with hf | ⟨_, v, hv, hj⟩
  · obtain ⟨hq, hq'⟩ := h.good.tail_bound h.large ht (by pay [h.loc]) hf
    pay [h.quoted hq, hq', h.ok, h.ratio, h.large]
  · have hd : DifferentiableAt ℝ u x := h.jet.smooth.differentiableAt (by simp)
    have hg := (h.good.jet t hi ((p.pose t).home x) trivial).order (by decide : 2 ≤ 4)
    suffices bound : ‖p.q' t x - α • h.quote t‖ ≤ P ^ 10 * ε by
      rw [← sub_add_sub_cancel _ (α • h.quote t), ← sub_smul]
      pay [bound, h.quoted (h.q2 hi), he, h.ok, h.large]
    unfold quote
    rw [p.defect hg.smooth hd h.sol]
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left ((h.good.pose t hi).push_norm (B := 9 * ε * P) ?_)
      (norm_nonneg _)).trans (by pay [h.large, h.good.scale, h.ok])
    rw [Pi.sub_apply, hv]
    apply residual _ hj (hg.order (by decide))
    exact ((p.pose t).hasFDerivAt_plan
      (by rw [Seat.place_home]; exact hd.const_smul α)).differentiableAt

theorem derivative (ht : t ∈ Ico a b) :
    ‖p.q' t x - (d / (b - a)) • h.quote a‖ ≤ P ^ 100 * (ε + √d) := by
  rw [← sub_add_sub_cancel _ ((d / (b - a)) • h.quote t), ← smul_sub]
  pay [h.tuned ht, h.rate_diff (Ico_subset_Icc_self ht), h.ratio, h.ok, h.large]

/-- The factor d buys summability over a mesh. -/
public theorem charge :
    ‖Cubature.defect ν d u (p.q a) (p.q b) x‖ ≤ P ^ 2000 * (ε + √d) * d := by
  have bound := (h.good.derivative x).increment h.pos.le (fun _ => h.derivative)
  rw [smul_smul, mul_div_cancel₀ _ h.gap.ne'] at bound
  exact bound.trans (by pay [h.ok, h.time h.right, h.gap, h.large, h.dt])

end Test

end StableCascade.Ribbon

end

end OAI.MathematicalPhysics.NavierStokes
