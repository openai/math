module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track

/-!
# Persistent moving frames

March along every plate of every epoch through the age cutoff.
The frame retired at the age cutoff is already static; just keep
it. With lab-time input each motion law is a finite sum of ramps.
`slot` gives the spatial frame as a function of lab time, `pose`
the full frame at each knot through the cutoff.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track

open Analysis.AsymptoticField StableCascade.PhysicalCascade Locking Set Filter StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i : ℕ} (x : Track i)

variable {b e j : ℕ} {s t : ℝ}

@[expose] public def pose (b e j : ℕ) : Frame :=
  (x.F e).comp (x.place e (e-b) j)

private def ramp (e j : ℕ) (t : ℝ) : ℝ :=
  min (x.date e (j+1)) (max (x.date e j) t) - x.date e j

private def drift (b e : ℕ) (t : ℝ) : R3 :=
  ∑ j ∈ Finset.range (K i), x.ramp e j t • (x.pose b e j).u

public def center (b : ℕ) (t : ℝ) : R3 :=
  (x.F b).c + ∑ e ∈ Finset.Ico b (b + maxAge), x.drift b e t

public theorem continuous (b) : Continuous (x.center b) := by
  unfold center drift ramp
  fun_prop

private theorem ramp_before (hj : j < K i) (ht : t ≤ x.date e j) :
    x.ramp e j t = 0 := by
  rw [ramp, max_eq_left ht, min_eq_right (x.date_le e hj), sub_self]

private theorem ramp_after (hs : x.date e (j+1) ≤ s) (ht : x.date e (j+1) ≤ t) :
    x.ramp e j s = x.ramp e j t := by
  rw [ramp, ramp, min_eq_left (le_max_of_le_right hs), min_eq_left (le_max_of_le_right ht)]

private theorem before (b) (ht : t ≤ x.τ e) : x.drift b e t = 0 :=
  Finset.sum_eq_zero fun j hj => by
    have hj := Finset.mem_range.mp hj
    rw [x.ramp_before hj (ht.trans (x.date_mem e hj.le).1), zero_smul]

private theorem after (b) (hs : x.τ (e+1) ≤ s) (ht : x.τ (e+1) ≤ t) :
    x.drift b e s = x.drift b e t :=
  Finset.sum_congr rfl fun j hj => by
    have h := (x.date_mem e (Finset.mem_range.mp hj)).2
    rw [x.ramp_after (h.trans hs) (h.trans ht)]

public theorem init (b) : x.center b (x.τ b) = (x.F b).c := by
  rw [center, Finset.sum_eq_zero, add_zero]
  exact fun _ he => x.before b (x.strict.monotone (Finset.mem_Ico.mp he).1)

public theorem retired (hs : x.τ (b + maxAge) ≤ s) (ht : x.τ (b + maxAge) ≤ t) :
    x.center b s = x.center b t := by
  rw [center, center, add_right_inj]
  exact Finset.sum_congr rfl fun _ he =>
    have h := x.strict.monotone (Finset.mem_Ico.mp he).2
    x.after b (h.trans hs) (h.trans ht)

/-- Only one term contributes to motion. -/
private theorem one_plate (hb : b ≤ e) (he : e < b + maxAge)
    (hj : j < K i) (ht : t ∈ x.plate e j) :
    x.center b t - x.center b (x.date e j) = (t - x.date e j) • (x.pose b e j).u := by
  rw [center, center, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem e (Finset.mem_Ico.mpr ⟨hb, he⟩)]
  · rw [drift, drift, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [x.ramp_before hj le_rfl, zero_smul, sub_zero, ramp, max_eq_right ht.1,
        min_eq_right ht.2]
    · intro k hk h
      rw [sub_eq_zero]
      congr 1
      have hk := Finset.mem_range.mp hk
      rcases h.lt_or_gt with h|h
      · have a := x.date_mono e h hj.le
        exact x.ramp_after (a.trans ht.1) a
      · have a := ht.2.trans (x.date_mono e h hk.le)
        rw [x.ramp_before hk a, x.ramp_before hk (ht.1.trans a)]
  · intro k _ h
    rw [sub_eq_zero]
    rcases h.lt_or_gt with h|h
    · have a := (x.strict.monotone h).trans (x.date_mem e hj.le).1
      exact x.after b (a.trans ht.1) a
    · have a := (x.plate_sub hj ht).2.trans (x.strict.monotone h)
      rw [x.before b a, x.before b (ht.1.trans a)]

@[expose] public def cadence (b e j : ℕ) : R3 :=
  if e ≤ b + maxAge then (x.pose b e j).u else 0

private theorem zero_cadence (he : b + maxAge ≤ e) (j) : x.cadence b e j = 0 := by
  rw [cadence]
  split
  · have h : (x.place e (e-b) j).u = 0 := by
      rw [show e-b = maxAge by omega, History.place, SlotFrame.place_top]
      rfl
    rw [pose, Frame.u_comp, h, map_zero, smul_zero, add_zero, x.static]
  · rfl

public theorem march (hb : b ≤ e) (hj : j < K i) (ht : t ∈ x.plate e j) :
    x.center b t = x.center b (x.date e j) + (t - x.date e j) • x.cadence b e j := by
  rcases lt_or_ge e (b + maxAge) with h|h
  · rw [cadence, ite_eq_left h.le]
    exact sub_eq_iff_eq_add'.mp (x.one_plate hb h hj ht)
  · have a := (x.strict.monotone h).trans (x.date_mem e hj.le).1
    rw [x.zero_cadence h, smul_zero, add_zero]
    exact x.retired (a.trans ht.1) a

public theorem center_mix (hb : b ≤ e) (hj : j < K i) {u : ℝ} (hu : u ∈ Icc 0 1) :
    x.center b (x.when e j u) =
      (1-u) • x.center b (x.date e j) + u • x.center b (x.date e (j+1)) := by
  rw [x.march hb hj (x.when_mem e hj hu), x.march hb hj ⟨x.date_le e hj, le_rfl⟩,
    when, add_sub_cancel_left, smul_add, ← add_assoc, ← add_smul, sub_add_cancel,
    one_smul, smul_smul]

@[expose] public def slot (b : ℕ) (t : ℝ) : Frame :=
  { x.F b with c := x.center b t, u := 0 }

public theorem len_slot (b t) : (x.slot b t).l = x.ℓ b := rfl

public theorem slot_init (b) : x.slot b (x.τ b) = x.F b :=
  Frame.ext rfl rfl (x.init b) (x.static _).symm

private theorem across (hb : b ≤ e) (he : e ≤ b + maxAge) (j) (hj : j ≤ K i)
    (h : x.slot b (x.date e 0) = (x.pose b e 0).still) :
    x.slot b (x.date e j) = (x.pose b e j).still := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have march : (x.pose b e j).March (x.pose b e (j+1)) (x.date e (j+1) - x.date e j) :=
      Frame.March.comp (.static (x.static _)) (x.good.march e (by omega) hj) (x.date_step e j)
    have ih := ih (by omega)
    refine Frame.ext ((congrArg Frame.l ih).trans march.len.symm)
      ((congrArg Frame.R ih).trans march.rot.symm) ?_ rfl
    change x.center .. = _
    rw [x.march hb hj ⟨x.date_le e hj, le_rfl⟩, cadence, ite_eq_left he, Frame.c_still,
      march.center, add_left_inj]
    exact congrArg Frame.c ih

variable [Snapshots i]

public theorem slot_date (hb : b ≤ e) (he : e ≤ b + maxAge) (hj : j ≤ K i) :
    x.slot b (x.date e j) = (x.pose b e j).still := by
  induction e, hb using Nat.le_induction generalizing j with
  | base =>
    apply x.across le_rfl he _ hj
    rw [x.zero, x.slot_init, pose, Nat.sub_self, Frame.still_comp, x.place_zero, Frame.comp_refl]
    exact Frame.ext rfl rfl rfl (x.static _)
  | succ e hb ih =>
    apply x.across (by omega) he _ hj
    rw [x.zero, ← x.endpt, ih (by omega) le_rfl, pose, pose, x.nextF,
      Frame.still_comp _ (x.place (e+1) _ _), Frame.still_still,
      ← Frame.still_comp, Frame.comp_assoc, Frame.still_comp, Frame.still_comp (x.F e),
      Nat.succ_sub hb, x.good.seam_place e (by omega)]

public theorem len_pose (hb : b ≤ e) (he : e ≤ b + maxAge) (hj : j ≤ K i) :
    (x.pose b e j).l = x.ℓ b := by
  have h := congrArg Frame.l (x.slot_date hb he hj).symm
  exact h

/-! ## The absolute boost in slot units -/

@[expose] public def impulse (b e j : ℕ) : R3 :=
  x.ℓ b • transp (x.F b).R (x.cadence b e j)

omit [Snapshots i] in
public theorem cadence_eq (b e j) :
    x.cadence b e j = (x.ℓ b)⁻¹ • (x.F b).R (x.impulse b e j) := by
  rw [impulse, map_smul, (x.F b).rot.apply_transpose, inv_smul_smul₀ (x.pos _).ne']

public theorem impulse_local (hb : b ≤ e) (he : e ≤ b + maxAge) (hj : j ≤ K i) :
    x.impulse b e j = (x.place e (e-b) j).boost := by
  unfold Frame.boost
  have rot : (x.F b).R = (x.pose b e j).R := by
    have h := congrArg Frame.R (x.slot_date hb he hj)
    exact h
  rw [impulse, rot, ← x.len_pose hb he hj, cadence, ite_eq_left he, pose,
    Frame.l_comp, Frame.R_comp, Frame.u_comp, x.static,
    zero_add, transp_comp, map_smul, ContinuousLinearMap.comp_apply,
    (x.F e).rot.transpose_apply, smul_smul, mul_right_comm, mul_inv_cancel₀ (x.F e).ne,
    one_mul]

omit [Snapshots i] in
public theorem impulse_retired (he : b + maxAge ≤ e) (j) : x.impulse b e j = 0 := by
  rw [impulse, x.zero_cadence he, map_zero, smul_zero]

public theorem cheap (hb : b ≤ e) (hj : j ≤ K i) :
    ‖x.impulse b e j‖ ≤ big 300 i := by
  rcases le_total e (b + maxAge) with he|he
  · rw [x.impulse_local hb he hj, Frame.boost, norm_smul_of_nonneg (Frame.pos _).le,
      (Frame.rot _).transpose.norm]
    exact (x.tight e).boost j hj _ (by omega)
  · rw [x.impulse_retired he, norm_zero]
    exact (scalePower_pos ..).le

variable [Separated p] [Funded i]

public theorem movement (hb : b ≤ e) (hj : j < K i) (ht : t ∈ x.plate e j) :
    dist (x.center b t) (x.center b (x.date e j)) ≤ x.ℓ b / 100 := by
  obtain ⟨hz, hu⟩ := x.mesh hj ht
  rw [dist_eq_norm, x.march hb hj ht, add_sub_cancel_left, norm_smul_of_nonneg hz,
    x.cadence_eq, norm_smul_of_nonneg (inv_nonneg.mpr (x.pos b).le), (x.F b).rot.norm]
  bank [hz, hu, x.anti hb, x.cheap hb hj.le]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track
end

/-!
# Child coordinates and the newest slot

Two elementary change-of-frame laws: the raw child insertion and
the translation from newest raw to epoch frame. Spatial only,
with zero boost; only translations vary in time. These allow us to
read velocities recursively starting in the epoch frame and coming
down through all ancestors, even long-retired ones.
-/

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track

open Analysis.AsymptoticField StableCascade.PhysicalCascade Locking Set Filter StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

theorem convex_cost {y z : R3} {C u : ℝ} (hu : u ∈ Icc 0 1)
    (hy : ‖y‖ ≤ C) (hz : ‖z‖ ≤ C) :
    ‖(1-u) • y + u • z‖ ≤ C := by
  rw [← dist_zero_right] at hy hz ⊢
  exact convex_closedBall _ _ hy hz (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel ..)

variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i : ℕ} (x : Track i)

variable {b e j : ℕ} {t u : ℝ}

/-- Child insertion (child to parent). -/
def insert (b : ℕ) (t : ℝ) : Frame :=
  (x.slot b t).symm.comp (x.slot (b+1) t)

theorem slot_insert (b t) :
    (x.slot b t).comp (x.insert b t) = x.slot (b+1) t := by
  rw [insert, ← Frame.comp_assoc, Frame.self_comp_symm, Frame.refl_comp]

theorem len_insert (b t) : (x.insert b t).l = (x.out b).l := by
  rw [insert, Frame.l_comp, Frame.l_symm, x.len_slot, x.len_slot, x.len_step, mul_comm,
    mul_assoc, mul_inv_cancel₀ (x.pos b).ne', mul_one]

theorem rot_insert (b t) : (x.insert b t).R = (x.out b).R := by
  change (transp (x.F b).R).comp (x.F (b+1)).R = _
  rw [x.nextF]
  exact ContinuousLinearMap.ext fun y => (x.F b).rot.transpose_apply ((x.out b).R y)

theorem offset (b t) :
    (x.insert b t).c =
      (x.ℓ b)⁻¹ • transp (x.F b).R (x.center (b+1) t - x.center b t) := by
  rw [map_sub, smul_sub, sub_eq_neg_add]
  rfl

theorem offset_mix (hb : b < e) (hj : j < K i) (hu : u ∈ Icc 0 1) :
    (x.insert b (x.when e j u)).c =
      (1-u) • (x.insert b (x.date e j)).c + u • (x.insert b (x.date e (j+1))).c := by
  rw [x.offset, x.offset, x.offset, x.center_mix hb hj hu, x.center_mix hb.le hj hu,
    add_sub_add_comm, ← smul_sub, ← smul_sub, map_add, map_smul, map_smul, smul_add,
    smul_comm _ (1-u), smul_comm _ u]

theorem child_gap (b t y) :
    dist ((x.slot b t).space y) (x.center (b+1) t) =
      x.ℓ b * dist y (x.insert b t).c := by
  rw [show x.center (b+1) t = (x.slot (b+1) t).c from rfl, ← x.slot_insert, Frame.c_comp,
    Frame.dist_space, x.len_slot]

theorem offset_retired (ht : x.τ (b + maxAge + 1) ≤ t) :
    (x.insert b t).c = (x.insert b (x.date (b + maxAge) (K i))).c := by
  have p := (x.strict (Nat.lt_succ_self (b + maxAge))).le
  have c := x.strict.monotone (show b+1 + maxAge ≤ b + maxAge + 1 by omega)
  rw [x.endpt, x.offset, x.offset, x.retired (p.trans ht) p, x.retired (c.trans ht) c]

/-- Translation in the newest coordinates. -/
def sway (e : ℕ) (t : ℝ) : R3 :=
  (x.F e).symm.space (x.center e t)

theorem slot_posn (e t y) :
    (x.slot e t).space y = (x.F e).space (x.sway e t + y) := by
  rw [Frame.space_add, sway, Frame.space_space_symm]
  rfl

omit [Scale] p [Calendar] [Almanac] [Markers] [Cinema] in
private theorem space_mix (f : Frame) (u : ℝ) (y z) :
    f.space ((1-u) • y + u • z) = (1-u) • f.space y + u • f.space z := by
  unfold Frame.space
  rw [map_add, map_smul, map_smul, smul_add, smul_comm _ (1-u), smul_comm _ u,
    smul_add, smul_add, add_add_add_comm ((1-u) • f.c), ← add_smul, sub_add_cancel, one_smul]

theorem sway_mix (e) (hj : j < K i) (hu : u ∈ Icc 0 1) :
    x.sway e (x.when e j u) =
      (1-u) • x.sway e (x.date e j) + u • x.sway e (x.date e (j+1)) := by
  rw [sway, x.center_mix le_rfl hj hu, space_mix]
  rfl

variable [Snapshots i]

theorem sway_date (e) (hj : j ≤ K i) :
    x.sway e (x.date e j) = (x.place e 0 j).c := by
  change (x.F e).symm.space (x.slot _ _).c = _
  rw [x.slot_date le_rfl (by omega) hj, pose, Nat.sub_self, Frame.c_still,
    Frame.c_comp, Frame.space_symm_space]

/-- Child insertion at coexisting knots. -/
theorem at_date (hb : b < e) (he : e ≤ b + maxAge) (hj : j ≤ K i) :
    x.insert b (x.date e j) = (x.spot e (e-b) j).arm.still := by
  apply (x.slot b (x.date e j)).comp_left_injective
  have k : e-(b+1) < maxAge := by omega
  rw [x.slot_insert, x.slot_date hb (by omega) hj, x.slot_date hb.le he hj,
    pose, pose, x.place_link e j k, show e-(b+1)+1 = e-b by omega,
    ← Frame.comp_assoc, Frame.still_comp]

theorem nominal (hb : b < e) (he : e ≤ b + maxAge) (hj : j ≤ K i) :
    Position i (time i (e-b) j) (x.insert b (x.date e j)) := by
  rw [x.at_date hb he hj]
  have h := (x.armed e (show e-b ≤ maxAge by omega) hj).place (.inl (by omega))
  exact ⟨h.scale, h.axes, h.center⟩

theorem last_nominal (ht : x.τ (b + maxAge + 1) ≤ t) :
    dist (x.insert b t).c (pole i (time i maxAge (K i))) ≤ (vpow 0.1 i)⁻¹ := by
  rw [x.offset_retired ht, dist_eq_norm]
  have h := x.nominal (show b < b + maxAge by unfold maxAge; omega) le_rfl le_rfl
  rw [Nat.add_sub_cancel_left] at h
  exact h.center

theorem sway_small (ht : t ∈ x.epoch e) : ‖x.sway e t‖ ≤ big 300 i ^ 2 := by
  have at_date j (hj : j ≤ K i) : ‖x.sway e (x.date e j)‖ ≤ big 300 i ^ 2 := by
    rw [x.sway_date e hj]
    have h := (x.tight e).center j hj 0 (Nat.zero_le _)
    rw [(x.tight e).len_zero j hj, mul_one] at h
    exact h
  obtain ⟨j, hj, u, hu, rfl⟩ := x.find_when ht
  rw [x.sway_mix e hj.lt hu]
  exact convex_cost hu (at_date j hj.lt.le) (at_date _ hj.lt)

variable [Separated p] [Funded i] [Stamped i]

theorem offset_small (hb : b < e) (ht : t ∈ x.epoch e) :
    ‖(x.insert b t).c‖ ≤ acr 1062 i := by
  have at_date {d j} (hd : b < d) (he : d ≤ b + maxAge) (hj : j ≤ K i) :=
    Eyelet.center_small (time_pockets (show d-b ≠ 0 by omega)) (x.nominal hd he hj)
  rcases le_or_gt e (b + maxAge) with he|he
  · obtain ⟨j, hj, u, hu, rfl⟩ := x.find_when ht
    rw [x.offset_mix hb hj.lt hu]
    exact convex_cost hu (at_date hb he hj.lt.le) (at_date hb he hj.lt)
  · rw [x.offset_retired ((x.strict.monotone he).trans ht.1)]
    exact at_date (by unfold maxAge; omega) le_rfl le_rfl

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track
