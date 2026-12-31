module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track.Center
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Persistent rooms and physical estimates

See `Persistence.Good` and related commentary for statements.
We use the cabin as observation room. For birth and lateral
boundaries through the age cutoff use the residual curl localization
in `Lens`: these boundary tests (with clearance) fall in the shell
there, and assigned vorticity in that slot is also small there.
Epoch localization lets us use the more expensive time estimate
for short intervals, namely one mesh plate or the entire remaining
time after retirement, to extend the curl test from knots through
all physical times.

* `layer`, `near`: Lemma 8.1
* `birth`, `lateral`, `peak`: Lemma 8.2
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track

open Analysis.AsymptoticField StableCascade.PhysicalCascade Locking Set Filter StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i : ℕ} (x : Track i)

/-- Observation radius in raw units. -/
public abbrev cabin (i : ℕ) : ℝ := acr 1068 i

public theorem spoke (b t y) :
    dist ((x.slot b t).space y) (x.center b t) = x.ℓ b * ‖y‖ := by
  rw [show x.center b t = (x.slot b t).space 0 from ((x.slot b t).space_zero).symm,
    Frame.dist_space, x.len_slot, dist_zero_right]

variable {b e j : ℕ} {s t : ℝ} {y : R3}

/-! ## Room geometry -/

section

variable [Separated p] [Funded i] [Snapshots i]

private theorem newest (ht : t ∈ x.epoch e) :
    dist (x.center e t) x.z ≤ big 303 i * x.ℓ e := by
  apply (dist_triangle_right _ _ (x.F e).c).trans
  have h := (x.F e).dist_space (x.sway e t) 0
  rw [show (x.F e).space (x.sway e t) = x.center e t from (x.F e).space_space_symm _,
    Frame.space_zero, x.lenF, dist_zero_right] at h
  bank [x.origin e, x.sway_small ht, h]

variable [Stamped i]

private theorem deep (hb : b ≤ e) (ht : t ∈ x.epoch e) :
    dist (x.center b t) (x.center e t) ≤ cabin i * x.ℓ b / 1000 := by
  induction hb using Nat.decreasingInduction with
  | self =>
    rw [dist_self]
    bank []
  | of_succ b hb ih =>
    apply (dist_triangle _ (x.center (b+1) t) _).trans
    have gap := x.child_gap b t 0
    rw [Frame.space_zero, show (x.slot b t).c = x.center b t from rfl, dist_zero_left] at gap
    bank [gap, x.offset_small hb ht, ih, x.shrink b]

public theorem nest (ht : t ∈ Ico (x.τ (b+1)) x.T) :
    ‖(x.insert b t).c‖ ≤ cabin i / 4 := by
  obtain ⟨e, he, ht⟩ := x.cover_from ht
  bank [x.offset_small he ht]

public theorem near (ht : t ∈ Ico (x.τ b) x.T)
    (hy : dist y (x.center b t) ≤ cabin i * x.ℓ b) :
    dist y x.z ≤ big 910 i * x.ℓ b := by
  obtain ⟨e, he, ht⟩ := x.cover_from ht
  apply (dist_triangle4 _ (x.center b t) (x.center e t) _).trans
  bank [hy, x.newest ht, x.deep he ht, x.anti he]

public theorem margin (hb : b ≤ e) (ht : t ∈ x.epoch e)
    (hy : cabin i * x.ℓ b / 10 ≤ dist y (x.center b t)) :
    x.ℓ b ≤ big 304 i * x.rad e y := by
  have d := x.deep hb ht
  have inner : cabin i * x.ℓ b / 20 ≤ dist y (x.center e t) := by
    linarith only [hy, d, dist_triangle_right y (x.center b t) (x.center e t),
      show 0 ≤ cabin i * x.ℓ b by bank []]
  bank [inner.trans (dist_triangle_right _ _ x.z), x.newest ht, x.radius e y]

public theorem margin_child (hb : b ≤ e) (ht : t ∈ x.epoch e)
    (hy : b < e → cabin i * x.ℓ (b+1) / 10 ≤ dist y (x.center (b+1) t)) :
    x.ℓ b ≤ big 305 i * x.rad e y := by
  rcases hb.eq_or_lt with rfl|hb
  · bank []
  bank [x.margin (b := b+1) hb ht (hy hb), x.next_down b]

public theorem layer (hb : b ≤ e) (ht : t ∈ x.epoch e)
    (hy : b < e → cabin i * x.ℓ (b+1) / 10 ≤ dist y (x.center (b+1) t)) :
    x.ℓ b * ‖x.v t y‖ +
      x.ℓ b ^ 2 * (‖curl (x.v t) y‖ + ‖fderiv ℝ (x.v t) y‖) ≤ big 910 i := by
  have jet := x.sharp ht y
  have hp := (x.rad e).pos y
  have curl := (jet.curl (k := 0) hp).norm_le
  norm_num [pdCost] at curl
  bank [x.margin_child hb ht hy, jet.norm_le, jet.fderiv_le hp le_rfl, curl]

end

/-! ## Observations at knots -/

private theorem differentiable (ht : t ∈ Ico 0 x.T) :
    Differentiable ℝ (x.v t) := by
  obtain ⟨e, he, h⟩ := x.cover ht
  exact fun y => (x.sharp (e := e) ⟨he, h.le⟩ y).smooth.differentiableAt (by simp)

private theorem readout (b e j) :
    x.u e (e-b) j = (x.pose b e j).vel (x.v (x.date e j)) := by
  rw [History.u, x.U_lab, pose, Frame.vel_comp,
    ← Frame.vel_still, show (x.F e).still = x.F e from Frame.ext rfl rfl rfl (x.static _).symm]
  rfl

variable [Snapshots i]

private theorem observed (hb : b ≤ e) (he : e ≤ b + maxAge) (hj : j ≤ K i) (y) :
    ‖curl (x.u e (e-b) j) y‖ =
      x.ℓ b ^ 2 * ‖curl (x.v (x.date e j)) ((x.slot b (x.date e j)).space y)‖ := by
  rw [x.readout, Frame.curl_vel _ (x.differentiable (x.alive (x.date_mem e hj))),
    Frame.norm_vort, x.slot_date hb he hj, Frame.space_still, x.len_pose hb he hj]

variable [Separated p] [Funded i]

-- Funded instance used by bank.
omit [Funded i] in
public theorem peak (b) : ∃ t ∈ Ico (x.τ b) (x.τ (b+1)), ∃ y,
    dist y (x.center b t) ≤ cabin i * x.ℓ b ∧ (big 910 i)⁻¹ ≤ x.ℓ b * ‖x.v t y‖ := by
  obtain ⟨j, hj, pos, y, hy, h⟩ := (x.good.verified b).peak
  rw [x.good.cost.K] at hj
  rw [x.good.cost.Q, x.good.cost.W] at h
  have dt : x.date b j < x.date b (j+1) :=
    sub_pos.mp ((x.date_step b j).symm ▸ mul_pos (sq_pos_of_pos (x.pos _)) pos)
  refine ⟨_, ⟨(x.date_mem b hj.le).1, dt.trans_le (x.date_mem b hj).2⟩, _, ?_,
    le_trans (by bank []) h⟩
  have s := x.spoke b (x.date b j) y
  rw [x.slot_date le_rfl (by omega) hj.le, Frame.space_still, pose, Frame.space_comp,
    Nat.sub_self, mul_comm] at s
  exact s.le.trans (mul_le_mul_of_nonneg_right hy (x.pos _).le)

variable [Stamped i] [Shown i]

/-- At the knots, residual test. The boundary annulus lies in the
tested shell and the assigned vorticity vanishes there. At birth
the test covers the whole room, with small issue vorticity. -/
private theorem test (hb : b ≤ e) (he : e ≤ b + maxAge) (hj : j ≤ K i)
    (upper : dist y (x.center b (x.date e j)) ≤ 2 * cabin i * x.ℓ b)
    (lower : (e = b ∧ j = 0) ∨
      cabin i * x.ℓ b / 2 ≤ dist y (x.center b (x.date e j))) :
    x.ℓ b ^ 2 * ‖curl (x.v (x.date e j)) y‖ ≤ 0.002 := by
  obtain ⟨z, rfl⟩ : ∃ z, (x.slot b (x.date e j)).space z = y := ⟨_, Frame.space_space_symm ..⟩
  rw [← x.observed hb he hj]
  rw [x.spoke] at upper lower
  have shell : z ∈ Lens.shell i (e-b) j := by
    constructor
    · exact le_trans (by norm_num) (Stamped.inscribed (time_season ..) (by bank [upper]))
    · intro ha
      have h := lower.resolve_left (by rintro ⟨rfl, -⟩; omega)
      by_contra! hz
      have c := Stamped.e.small (time_pockets ha.ne') (le_trans (by norm_num) hz.le)
      exact (not_lt_of_ge h) (by bank [c])
  have ha : e-b ≤ maxAge := by omega
  have seen := x.good.seen e ha hj
  have assigned : ‖(x.spot e (e-b) j).q z‖ ≤ 0.001 := by
    rcases lower with ⟨rfl, rfl⟩ | h
    · rw [Nat.sub_self] at seen ⊢
      exact Shown.start seen z
    · have eq : (x.spot e (e-b) j).q z = 0 := by
        by_contra hn
        have c : ‖z‖ ≤ acr 1067 i := (Snapshots.store seen).support hn
        exact (not_lt_of_ge h) (by bank [c])
      rw [eq, norm_zero]; norm_num
  have aim := (x.good.ok e ha hj).aim_bound z shell _ ((x.good.obs e ha hj).aims z)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add aim assigned).trans (by
    rw [x.good.cost.h, x.good.cost.B]
    linarith only [show (high 960 i)⁻¹ / big 300 i ^ 20 ≤ 0.001 by bank []]))

public theorem birth (hy : dist y (x.center b (x.τ b)) ≤ cabin i * x.ℓ b) :
    x.ℓ b ^ 2 * ‖curl (x.v (x.τ b)) y‖ < 0.01 := by
  rw [← x.zero] at hy ⊢
  exact (x.test le_rfl (by omega) (Nat.zero_le _) (by bank [hy]) (.inl ⟨rfl, rfl⟩)).trans_lt
    (by norm_num)

/-! ## Recover the lateral test even after retirement -/

section
omit [Stamped i] [Shown i]

/-- Last available test is recent and nearby. -/
private theorem anchor (hb : b ≤ e) (ht : t ∈ x.epoch e) :
    ∃ d ∈ Icc b (b + maxAge), ∃ j ≤ K i,
      t - x.date d j ∈ Icc 0 ((x.ℓ b / high 951 i)^2) ∧
      dist (x.center b t) (x.center b (x.date d j)) ≤ x.ℓ b / 100 := by
  rcases le_total e (b + maxAge) with h|h
  · obtain ⟨j, hj, ht⟩ := x.find_plate ht
    obtain ⟨z, u⟩ := x.mesh hj.lt ht
    exact ⟨e, ⟨hb, h⟩, j, hj.lt.le, ⟨z, by bank [z, u, x.anti hb]⟩, x.movement hb hj.lt ht⟩
  · refine ⟨_, ⟨Nat.le_add_right .., le_rfl⟩, 0, Nat.zero_le _, ?_⟩
    have p := (x.strict.monotone h).trans ht.1
    rw [x.zero, x.retired p le_rfl, dist_self]
    refine ⟨⟨sub_nonneg.mpr p, (sub_le_sub_right (x.alive ht).2.le _).trans ?_⟩, by bank []⟩
    bank [(x.remaining (b + maxAge)).2, retire_far (i := i) b, x.stretches (Nat.le_add_right b maxAge)]

end

public theorem lateral (ht : t ∈ Ico (x.τ b) x.T)
    (hy : dist y (x.center b t) = cabin i * x.ℓ b) :
    x.ℓ b ^ 2 * ‖curl (x.v t) y‖ < 0.01 := by
  obtain ⟨e, hb, he⟩ := x.cover_from ht
  obtain ⟨d, hd, j, hj, ⟨hz, hu⟩, hc⟩ := x.anchor hb he
  have gap := abs_dist_sub_le (x.center b t) (x.center b (x.date d j)) y
  rw [dist_comm _ y, hy, dist_comm _ y] at gap
  have gap := abs_le.mp (gap.trans (hc.trans
    (show _ ≤ cabin i * x.ℓ b / 2 by bank [])))
  have base := x.test (y := y) hd.1 hd.2 hj (by
    linarith only [gap, show 0 ≤ cabin i * x.ℓ b by bank []]) (.inr (by linarith only [gap]))
  have margin := x.margin (y := y) hb he (by rw [hy]; bank [])
  have hs := x.alive (x.date_mem d hj)
  have jet := ((x.time_jet hs.1 (sub_nonneg.mp hz) he.2 y).curl (k := 0) ((x.rad e).pos y)).norm_le
  norm_num [pdCost] at jet
  have diff : curl (x.v t - x.v (x.date d j)) y = curl (x.v t) y - curl (x.v (x.date d j)) y :=
    curl_op.sub_pi (x.differentiable (x.alive he) y) (x.differentiable hs y)
  have tri := norm_le_norm_sub_add (curl (x.v t) y) (curl (x.v (x.date d j)) y)
  rw [← diff] at tri
  bank [hz, hu, margin, jet, tri, base]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track
