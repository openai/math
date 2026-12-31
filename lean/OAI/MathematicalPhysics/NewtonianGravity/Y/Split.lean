module
public import OAI.MathematicalPhysics.NewtonianGravity.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
# Splitting traveler off a station

A site of the joined system splits into station and traveler at a given relative
position and velocity, with unchanged center variables. Linear isomorphism to the
split system; mass-form orthogonality gives the symplectic formula (internal factor
weighted by reduced mass), angular momentum and kinetic formulas.

Also proves smooth (even analytic) dependence of site-coordinate operations on
all their variables and masses.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Y
open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed RealInnerProductSpace

variable {κ : Type} {d e : ℕ}

/-! ### Split labels -/

lemma station_ne_traveler (i : Option κ) : station i ≠ traveler := by
  cases i <;> simp only [traveler, station, Option.map_none, Option.map_some] <;> exact nofun

lemma station_injective : Function.Injective (station (κ := κ)) :=
  Option.map_injective (fun _ _ => Option.some.inj)

lemma cases_split {P : Option (Option κ) → Prop} (ht : P traveler)
    (hs : ∀ j, P (station j)) (k : Option (Option κ)) : P k := by
  cases k with
  | none => exact hs none
  | some k =>
    cases k with
    | none => exact ht
    | some k => exact hs (some k)

lemma labelCases_traveler {α : Type} (t : α) (s : Option κ → α) :
    labelCases t s traveler = t := rfl

lemma labelCases_station {α : Type} (t : α) (s : Option κ → α) (i : Option κ) :
    labelCases t s (station i) = s i := by
  cases i <;> rfl

section

variable [Fintype κ] {M : Type*} [AddCommMonoid M]

lemma sum_split (f : Option (Option κ) → M) :
    ∑ i, f i = f traveler + ∑ i, f (station i) := by
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  exact add_left_comm _ _ _

/-- Collect two summands into one on joining; residual `r`. -/
lemma sum_join_add (i : Option κ) {f : Option (Option κ) → M}
    {g : Option κ → M} {r : M}
    (h : f (station i) + f traveler = g i + r)
    (ho : ∀ j ≠ i, f (station j) = g j) :
    ∑ k, f k = (∑ j, g j) + r := by
  classical
  rw [sum_split, add_comm,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_assoc, h, ← add_assoc,
    ← Finset.sum_erase_add _ g (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun j hj => ho j (Finset.mem_erase.mp hj).1)]

lemma sum_join (i : Option κ) {f : Option (Option κ) → M}
    {g : Option κ → M}
    (h : f (station i) + f traveler = g i)
    (ho : ∀ j ≠ i, f (station j) = g j) :
    ∑ k, f k = ∑ j, g j :=
  (sum_join_add i (h.trans (add_zero _).symm) ho).trans (add_zero _)

end

/-! ### Masses -/

section
variable (m : Mass (Option (Option κ))) (i : Option κ)

lemma joined_same :
    joined m i i = m (station i) + m traveler := by
  rw [joined, ite_eq_left rfl]

lemma joined_other {j : Option κ} (h : j ≠ i) :
    joined m i j = m (station j) := by
  rw [joined, ite_eq_right h, add_zero]

lemma total_joined [Fintype κ] : (joined m i).total = m.total :=
  (sum_join i (joined_same m i).symm (fun _ h => (joined_other m i h).symm)).symm

lemma mul_fraction : m (station i) * fraction m i = red m i :=
  (mul_div_assoc ..).symm

end

section
variable {m : Mass (Option (Option κ))} (hm : m.Pos) (i : Option κ)
include hm

lemma joined_pos : (joined m i).Pos := by
  intro j
  by_cases h : j = i
  · rw [h, joined_same]
    exact add_pos (hm _) (hm _)
  · rw [joined_other m i h]
    exact hm _

lemma fraction_pos : 0 < fraction m i :=
  div_pos (hm _) (add_pos (hm _) (hm _))

lemma one_sub_fraction :
    1 - fraction m i = m (station i) / (m (station i) + m traveler) := by
  have h := add_pos (hm (station i)) (hm traveler)
  rw [fraction, ← div_self h.ne', ← sub_div, add_sub_cancel_right]

lemma one_sub_fraction_pos : 0 < 1 - fraction m i := by
  rw [one_sub_fraction hm]
  exact div_pos (hm _) (add_pos (hm _) (hm _))

lemma joined_mul_fraction : joined m i i * fraction m i = m traveler := by
  rw [joined_same, fraction, mul_div_cancel₀ _ (add_pos (hm _) (hm _)).ne']

lemma mul_one_sub_fraction : m traveler * (1 - fraction m i) = red m i := by
  rw [one_sub_fraction hm, ← mul_div_assoc, mul_comm (m traveler), red]

lemma red_pos : 0 < red m i :=
  div_pos (mul_pos (hm _) (hm _)) (add_pos (hm _) (hm _))

end

/-! ### Configurations -/

section
variable (m : Mass (Option (Option κ))) (i : Option κ)

lemma offset_apply (q : Config (Option (Option κ)) d) :
    offset i q = q traveler - q (station i) := rfl

lemma joinCfg_same (q : Config (Option (Option κ)) d) :
    joinCfg m i q i = q (station i) + fraction m i • offset i q := by
  rw [joinCfg, pi_apply, ite_eq_left rfl]
  rfl

lemma joinCfg_other (q : Config (Option (Option κ)) d) {j : Option κ} (h : j ≠ i) :
    joinCfg m i q j = q (station j) := by
  rw [joinCfg, pi_apply, ite_eq_right h, add_zero]
  rfl

lemma splitCfg_traveler (x : Config (Option κ) d × V d) :
    splitCfg m i x traveler = x.1 i + (1 - fraction m i) • x.2 := rfl

lemma splitCfg_same (x : Config (Option κ) d × V d) :
    splitCfg m i x (station i) = x.1 i - fraction m i • x.2 := by
  rw [splitCfg, pi_apply, labelCases_station, ite_eq_left rfl]
  rfl

lemma splitCfg_other (x : Config (Option κ) d × V d) {j : Option κ} (h : j ≠ i) :
    splitCfg m i x (station j) = x.1 j := by
  rw [splitCfg, pi_apply, labelCases_station, ite_eq_right h, sub_zero]
  rfl

lemma offset_splitCfg (x : Config (Option κ) d × V d) :
    offset i (splitCfg m i x) = x.2 := by
  rw [offset_apply, splitCfg_traveler, splitCfg_same, add_sub_sub_cancel, ← add_smul,
    sub_add_cancel, one_smul]

lemma joinCfg_splitCfg (x : Config (Option κ) d × V d) :
    joinCfg m i (splitCfg m i x) = x.1 := by
  funext j
  by_cases h : j = i
  · rw [h, joinCfg_same, splitCfg_same, offset_splitCfg, sub_add_cancel]
  · rw [joinCfg_other m i _ h, splitCfg_other m i _ h]

lemma splitCfg_joinCfg (q : Config (Option (Option κ)) d) :
    splitCfg m i (joinCfg m i q, offset i q) = q := by
  funext j
  induction j using cases_split with
  | ht =>
    simp only [splitCfg_traveler, joinCfg_same]
    rw [add_assoc, ← add_smul, add_sub_cancel, one_smul, offset_apply, add_sub_cancel]
  | hs j =>
    by_cases h : j = i
    · simp only [h, splitCfg_same, joinCfg_same, add_sub_cancel_right]
    · exact (splitCfg_other m i _ h).trans (joinCfg_other m i q h)

lemma joinCfg_map (R : V d →L[ℝ] V e) (q : Config (Option (Option κ)) d) (j : Option κ) :
    joinCfg m i (fun k => R (q k)) j = R (joinCfg m i q j) := by
  by_cases h : j = i
  · rw [h, joinCfg_same, joinCfg_same, map_add, map_smul, offset_apply, offset_apply, map_sub]
  · rw [joinCfg_other m i _ h, joinCfg_other m i _ h]

end

section
variable {m : Mass (Option (Option κ))} (hm : m.Pos) (i : Option κ)
include hm

lemma smul_joinCfg (q : Config (Option (Option κ)) d) :
    joined m i i • joinCfg m i q i =
      m (station i) • q (station i) + m traveler • q traveler := by
  rw [joinCfg_same, smul_add, smul_smul, joined_mul_fraction hm, offset_apply, joined_same,
    add_smul, add_assoc, ← smul_add, add_sub_cancel]

variable [Fintype κ]

lemma cm_joinCfg (q : Config (Option (Option κ)) d) :
    (joined m i).cm (joinCfg m i q) = m.cm q := by
  rw [Mass.cm_apply, m.cm_apply, total_joined]
  refine congrArg _ (sum_join i (smul_joinCfg hm i q).symm ?_).symm
  intro j h
  rw [joined_other m i h, joinCfg_other m i q h]

lemma cm_splitCfg (x : Config (Option κ) d × V d) :
    m.cm (splitCfg m i x) = (joined m i).cm x.1 := by
  rw [← cm_joinCfg hm i, joinCfg_splitCfg]

end

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma pair_form {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (B : Biform A F) {m s t a b r : ℝ} {y u v : A}
    (hy : m • y = s • u + t • v) (ha : s * a = r) (hb : t * b = r)
    (x z : A) :
    s • B (x - a • z) u + t • B (x + b • z) v =
    m • B x y + r • B z (v - u) := by
  rw [← map_smul (B x) m, hy]
  simp only [map_sub, map_add, map_smul, smul_apply, add_apply, sub_apply]
  rw [smul_sub, smul_add, smul_sub, smul_smul, ha, smul_smul, hb,
    sub_add_eq_add_sub, ← add_assoc, add_sub_assoc]

variable [Fintype κ] {m : Mass (Option (Option κ))} (hm : m.Pos) (i : Option κ)
variable (B : Biform (V d) F)
include hm

lemma form_splitCfg_left (x : Config (Option κ) d × V d) (q : Config (Option (Option κ)) d) :
    m.form B (splitCfg m i x) q =
    (joined m i).form B x.1 (joinCfg m i q) + red m i • B x.2 (offset i q) := by
  rw [Mass.form_apply, Mass.form_apply]
  apply sum_join_add i
  · rw [splitCfg_same, splitCfg_traveler]
    exact pair_form B (smul_joinCfg hm i q) (mul_fraction m i) (mul_one_sub_fraction hm i) _ _
  · intro j h
    rw [splitCfg_other m i _ h, joined_other m i h, joinCfg_other m i _ h]

lemma form_splitCfg (x y : Config (Option κ) d × V d) :
    m.form B (splitCfg m i x) (splitCfg m i y) =
    (joined m i).form B x.1 y.1 + red m i • B x.2 y.2 := by
  rw [form_splitCfg_left hm, joinCfg_splitCfg, offset_splitCfg]

end

/-! ### Phase-space split isomorphism -/

variable [Fintype κ]

section
variable (m : Mass (Option (Option κ))) (i : Option κ)

omit [Fintype κ] in
lemma offsetPos_apply (z : Y (Option κ) d) :
    offsetPos i z = gap traveler z - gap (station i) z := rfl

lemma offsetPos_eq (z : Y (Option κ) d) :
    offsetPos i z = offset i (pos m z) :=
  (pos_sub m z ..).symm

lemma offsetVel_eq (z : Y (Option κ) d) :
    offsetVel m i z = offset i (vel m z) := rfl

lemma offsetVel_apply (z : Y (Option κ) d) :
    offsetVel m i z = vel m z traveler - vel m z (station i) := rfl

lemma join_apply (z : Y (Option κ) d) :
    join m i z = ofPhase (joined m i) (joinCfg m i (pos m z), joinCfg m i (vel m z)) := rfl

lemma unsplit_apply (z : Y (Option κ) d) :
    unsplit m i z = (join m i z, offsetPos i z, offsetVel m i z) := rfl

lemma splitL_apply (x : Y κ d × V d × V d) : splitL m i x = split m i x.1 x.2.1 x.2.2 := rfl

lemma split_eq (y : Y κ d) (r v : V d) :
    split m i y r v = ofPhase m
      (splitCfg m i (pos (joined m i) y, r), splitCfg m i (vel (joined m i) y, v)) := rfl

lemma split_add (x y : Y κ d) (r s v w : V d) :
    split m i (x+y) (r+s) (v+w) = split m i x r v + split m i y s w :=
  map_add (splitL m i) (x,r,v) (y,s,w)

lemma split_smul (a : ℝ) (y : Y κ d) (r v : V d) :
    split m i (a • y) (a • r) (a • v) = a • split m i y r v :=
  map_smul (splitL m i) a (y,r,v)

end

section
variable {m : Mass (Option (Option κ))} (hm : m.Pos) (i : Option κ)
include hm

lemma pos_join (z : Y (Option κ) d) :
    pos (joined m i) (join m i z) = joinCfg m i (pos m z) := by
  rw [join_apply, pos_ofPhase (joined_pos hm i)]
  exact Mass.central_of_cm_zero _ ((cm_joinCfg hm ..).trans (cm_pos hm z))

lemma vel_join (z : Y (Option κ) d) :
    vel (joined m i) (join m i z) = joinCfg m i (vel m z) := by
  rw [join_apply, vel_ofPhase (joined_pos hm i)]
  exact Mass.central_of_cm_zero _ ((cm_joinCfg hm ..).trans (cm_vel hm z))

lemma pos_split (y : Y κ d) (r v : V d) :
    pos m (split m i y r v) = splitCfg m i (pos (joined m i) y, r) := by
  rw [split_eq, pos_ofPhase hm]
  apply m.central_of_cm_zero
  exact (cm_splitCfg hm ..).trans (cm_pos (joined_pos hm i) y)

lemma vel_split (y : Y κ d) (r v : V d) :
    vel m (split m i y r v) = splitCfg m i (vel (joined m i) y, v) := by
  rw [split_eq, vel_ofPhase hm]
  apply m.central_of_cm_zero
  exact (cm_splitCfg hm ..).trans (cm_vel (joined_pos hm i) y)

lemma offsetPos_split (y : Y κ d) (r v : V d) :
    offsetPos i (split m i y r v) = r := by
  rw [offsetPos_eq m, pos_split hm, offset_splitCfg]

lemma offsetVel_split (y : Y κ d) (r v : V d) :
    offsetVel m i (split m i y r v) = v := by
  rw [offsetVel_eq, vel_split hm, offset_splitCfg]

lemma join_split (y : Y κ d) (r v : V d) :
    join m i (split m i y r v) = y := by
  apply ext_phase (joined_pos hm i)
  · rw [pos_join hm, pos_split hm, joinCfg_splitCfg]
  · rw [vel_join hm, vel_split hm, joinCfg_splitCfg]

lemma split_join (z : Y (Option κ) d) :
    split m i (join m i z) (offsetPos i z) (offsetVel m i z) = z := by
  apply ext_phase hm
  · rw [pos_split hm, pos_join hm, offsetPos_eq m, splitCfg_joinCfg]
  · rw [vel_split hm, vel_join hm, offsetVel_eq, splitCfg_joinCfg]

lemma unsplit_splitL (x : Y κ d × V d × V d) :
    unsplit m i (splitL m i x) = x := by
  rw [splitL_apply, unsplit_apply, join_split hm, offsetPos_split hm, offsetVel_split hm]

lemma splitL_unsplit (z : Y (Option κ) d) :
    splitL m i (unsplit m i z) = z :=
  split_join hm i z

lemma ext_split {z w : Y (Option κ) d}
    (hj : join m i z = join m i w) (hr : offsetPos i z = offsetPos i w)
    (hv : offsetVel m i z = offsetVel m i w) :
    z = w := by
  rw [← split_join hm i z, hj, hr, hv, split_join hm]

lemma eq_split {z : Y (Option κ) d} {y : Y κ d} {r v : V d}
    (hj : join m i z = y) (hr : offsetPos i z = r) (hv : offsetVel m i z = v) :
    z = split m i y r v := by
  rw [← hj, ← hr, ← hv, split_join hm]

lemma mom_join_same (z : Y (Option κ) d) :
    mom i (join m i z) = mom (station i) z + mom traveler z := by
  rw [← smul_vel (joined_pos hm i), vel_join hm, smul_joinCfg hm, smul_vel hm, smul_vel hm]

lemma mom_join_other (z : Y (Option κ) d) {j : Option κ} (h : j ≠ i) :
    mom j (join m i z) = mom (station j) z := by
  rw [← smul_vel (joined_pos hm i), vel_join hm, joined_other m i h, joinCfg_other m i _ h,
    smul_vel hm]

lemma mom_split_other (y : Y κ d) (r v : V d) {j : Option κ} (h : j ≠ i) :
    mom (station j) (split m i y r v) = mom j y := by
  rw [← mom_join_other hm i _ h, join_split hm]

lemma gap_split_station (y : Y κ d) (v : V d) (j : Option κ) :
    gap (station j) (split m i y 0 v) = gap j y := by
  have h (k) : pos m (split m i y 0 v) (station k) = pos (joined m i) y k := by
    rw [pos_split hm]
    by_cases hk : k = i
    · simp only [hk, splitCfg_same, smul_zero, sub_zero]
    · exact splitCfg_other m i _ hk
  rw [← pos_sub_none m, h, show (none : Option (Option κ)) = station none from rfl, h,
    pos_sub_none]

lemma gap_split_traveler (y : Y κ d) (v : V d) :
    gap traveler (split m i y 0 v) = gap i y :=
  (sub_eq_zero.mp (show _ - gap (station i) _ = 0 from offsetPos_split hm i y 0 v)).trans
    (gap_split_station hm i y v i)

end

/-! ### Invariants -/

section
variable {m : Mass (Option (Option κ))} (hm : m.Pos) (i : Option κ)
include hm

lemma form_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : Biform (V d) F)
    (x y : Y κ d) (r s v w : V d) :
    form B (split m i x r v) (split m i y s w) =
    form B x y + red m i • B r w := by
  rw [form_eq B hm, pos_split hm, vel_split hm, form_eq B (joined_pos hm i)]
  exact form_splitCfg hm i B _ _

lemma angular_split (y : Y κ d) (r v : V d) :
    angular (split m i y r v) = angular y + red m i • wedge r v := by
  rw [angular_eq, angular_eq, form_split hm]

lemma pairing_split (x y : Y κ d) (r s v w : V d) :
    pairing (Option κ) d (split m i x r v) (split m i y s w) =
    pairing κ d x y + red m i * ⟪r,w⟫ :=
  form_split hm i (innerSL ℝ) ..

lemma omega_split (x y : Y κ d) (r s v w : V d) :
    omega (Option κ) d (split m i x r v) (split m i y s w) =
    omega κ d x y + red m i * (⟪r,w⟫ - ⟪s,v⟫) := by
  rw [omega_pairing, pairing_split hm, pairing_split hm, omega_pairing, mul_sub,
    add_sub_add_comm]

lemma preserves_splitL :
    Symp.Preserves
      (Symp.prodForm (omega κ d) (red m i • Symp.canon (V d)))
      (omega (Option κ) d) (splitL m i) := by
  intro x y
  rw [splitL_apply, splitL_apply, omega_split hm, Symp.prodForm_apply, smul_apply,
    smul_apply, Symp.canon_apply]
  rfl

lemma pairing_vel_split (x y : Y κ d) (r s v w : V d) :
    m.pairing (vel m (split m i x r v)) (vel m (split m i y s w)) =
    (joined m i).pairing (vel (joined m i) x) (vel (joined m i) y) + red m i * ⟪v,w⟫ := by
  rw [vel_split hm, vel_split hm]
  exact form_splitCfg hm i (innerSL ℝ) _ _

lemma kinetic_split (y : Y κ d) (r v : V d) :
    kinetic m (split m i y r v) =
    kinetic (joined m i) y + red m i * ‖v‖ ^ 2 / 2 := by
  unfold kinetic Mass.K Mass.inertia
  rw [pairing_vel_split hm, real_inner_self_eq_norm_sq, add_div]

end

/-! ### Naturality -/

section
variable (m : Mass (Option (Option κ))) (i : Option κ)

omit [Fintype κ] in
lemma offsetPos_act (R : V d →L[ℝ] V e) (z : Y (Option κ) d) :
    offsetPos i (act R z) = R (offsetPos i z) := by
  rw [offsetPos_apply, gap_act, gap_act, offsetPos_apply, map_sub]

lemma offsetVel_act (R : V d →L[ℝ] V e) (z : Y (Option κ) d) :
    offsetVel m i (act R z) = R (offsetVel m i z) := by
  rw [offsetVel_apply, vel_act, vel_act, offsetVel_apply, map_sub]

lemma offsetPos_scale (a b : ℝ) (z : Y (Option κ) d) :
    offsetPos i (scale a b z) = a • offsetPos i z := by
  rw [offsetPos_apply, gap_scale, gap_scale, offsetPos_apply, smul_sub]

lemma offsetVel_scale (a b : ℝ) (z : Y (Option κ) d) :
    offsetVel m i (scale a b z) = b • offsetVel m i z := by
  rw [offsetVel_eq, vel_scale, map_smul, offsetVel_eq]

lemma offsetPos_free (t : ℝ) (z : Y (Option κ) d) :
    offsetPos i (free m t z) = offsetPos i z + t • offsetVel m i z := by
  rw [offsetPos_apply, gap_free, gap_free, add_sub_add_comm, ← smul_sub,
    sub_sub_sub_cancel_right, offsetPos_apply, offsetVel_apply]

lemma offsetVel_free (t : ℝ) (z : Y (Option κ) d) :
    offsetVel m i (free m t z) = offsetVel m i z := by
  rw [offsetVel_eq, vel_free, offsetVel_eq]

end

section
variable {m : Mass (Option (Option κ))} (hm : m.Pos) (i : Option κ)
include hm

lemma join_act (R : V d →L[ℝ] V e) (z : Y (Option κ) d) :
    join m i (act R z) = act R (join m i z) := by
  apply ext_phase (joined_pos hm i) <;> funext j
  · rw [pos_join hm, pos_act, pos_join hm, funext (pos_act m R z), joinCfg_map]
  · rw [vel_join hm, vel_act, vel_join hm, funext (vel_act m R z), joinCfg_map]

lemma join_scale (a b : ℝ) (z : Y (Option κ) d) :
    join m i (scale a b z) = scale a b (join m i z) := by
  apply ext_phase (joined_pos hm i)
  · rw [pos_join hm, pos_scale, map_smul, pos_scale, pos_join hm]
  · rw [vel_join hm, vel_scale, map_smul, vel_scale, vel_join hm]

lemma join_rev (z : Y (Option κ) d) :
    join m i (rev z) = rev (join m i z) :=
  join_scale hm i _ _ z

lemma join_free (t : ℝ) (z : Y (Option κ) d) :
    join m i (free m t z) = free (joined m i) t (join m i z) := by
  apply ext_phase (joined_pos hm i)
  · rw [pos_join hm, pos_free hm, map_add, map_smul, pos_free (joined_pos hm i), pos_join hm,
      vel_join hm]
  · rw [vel_join hm, vel_free, vel_free, vel_join hm]

lemma act_split (R : V d →L[ℝ] V e) (y : Y κ d) (r v : V d) :
    act R (split m i y r v) = split m i (act R y) (R r) (R v) := by
  apply eq_split hm
  · rw [join_act hm, join_split hm]
  · rw [offsetPos_act, offsetPos_split hm]
  · rw [offsetVel_act, offsetVel_split hm]

lemma scale_split (a b : ℝ) (y : Y κ d) (r v : V d) :
    scale a b (split m i y r v) = split m i (scale a b y) (a • r) (b • v) := by
  apply eq_split hm
  · rw [join_scale hm, join_split hm]
  · rw [offsetPos_scale, offsetPos_split hm]
  · rw [offsetVel_scale, offsetVel_split hm]

lemma rev_split (y : Y κ d) (r v : V d) :
    rev (split m i y r v) = split m i (rev y) r (-v) := by
  simp only [rev, scale_split hm, one_smul, neg_one_smul]

lemma free_split (t : ℝ) (y : Y κ d) (r v : V d) :
    free m t (split m i y r v) =
    split m i (free (joined m i) t y) (r + t • v) v := by
  apply eq_split hm
  · rw [join_free hm, join_split hm]
  · rw [offsetPos_free, offsetPos_split hm, offsetVel_split hm]
  · rw [offsetVel_free, offsetVel_split hm]

end

end OAI.MathematicalPhysics.NewtonianGravity.Y

/-! ## Smooth dependence

Chain combinators (`cd_pos`, ...) include dependence on mass parameters.
For CLM targets one can use `cd_columns` to test on constant input vectors.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Y
open scoped FastNormed

variable {κ : Type} {d e : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : WithTop ℕ∞} {x : P}

local notation:50 "C " f:51 => ContDiffAt ℝ n f x

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma cd_map (L : E →L[ℝ] F) {f : P → E} (hf : C f) : C (fun t => L (f t)) :=
  L.contDiff.contDiffAt.comp _ hf

lemma cd_eval [Fintype κ] {f : P → κ → E} (hf : C f) (i : κ) :
    C (fun t => f t i) :=
  contDiffAt_pi.mp hf i

lemma cd_smul {a : P → ℝ} {f : P → E} (ha : C a) (hf : C f) :
    C (fun t => a t • f t) :=
  ha.smul hf

lemma cd_binary {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : P → E} {g : P → F} {w : E × F → G} (hf : C f) (hg : C g)
    (hw : ContDiffAt ℝ n w (f x, g x)) : C (fun t => w (f t, g t)) :=
  hw.comp (f := fun t => (f t, g t)) x (hf.prodMk hg)

lemma cd_columns [FiniteDimensional ℝ E] {f : P → E →L[ℝ] F}
    (h : ∀ y : E, C (fun t => f t y)) : C f := by
  -- `At` analogue of Mathlib's `contDiffOn_clm_apply`; same `piRing` trick.
  let b := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  apply (b.arrowCongr (.refl ℝ F)).comp_contDiffAt_iff.mp
  apply (ContinuousLinearEquiv.piRing _).comp_contDiffAt_iff.mp
  exact contDiffAt_pi.mpr fun _ => h _

end

variable [Fintype κ]

section
variable {m : P → Mass (Option κ)} {y : P → Y κ d}

lemma cd_rows
    (hg : ∀ i, C (fun t => gap (some i) (y t)))
    (hp : ∀ i, C (fun t => mom (some i) (y t))) :
    C y :=
  contDiffAt_pi.mpr fun a =>
    (contDiffAt_euclidean.mpr (fun i => contDiffAt_euclidean.mp (hg i) a)).prodMk
      (contDiffAt_euclidean.mpr (fun i => contDiffAt_euclidean.mp (hp i) a))

lemma cd_act {R : P → V d →L[ℝ] V e} (hR : C R) (hy : C y) :
    C (fun t => act (R t) (y t)) :=
  cd_rows
    (fun i => hR.clm_apply (cd_map (gap (some i)) hy))
    (fun i => hR.clm_apply (cd_map (mom (some i)) hy))

lemma cd_row_scale {a b : P → ℝ} {r : P → SiteRow κ}
    (ha : C a) (hb : C b) (hr : C r) :
    C (fun t => SiteRow.scale (a t) (b t) (r t)) :=
  (cd_smul ha hr.fst).prodMk (cd_smul hb hr.snd)

lemma cd_scale {a b : P → ℝ}
    (ha : C a) (hb : C b) (hy : C y) :
    C (fun t => scale (a t) (b t) (y t)) :=
  contDiffAt_pi.mpr fun j => cd_row_scale ha hb (cd_eval hy j)

private lemma cd_central {q : P → Config (Option κ) d} (hm : C m) (hq : C q)
    (hp : (m x).Pos) : C (fun t => (m t).central (q t)) :=
  (((m x).contDiffAt_central hp.total_pos.ne').fun_comp x hm).clm_apply hq

lemma cd_pos (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => pos (m t) (y t)) :=
  cd_central (q := fun t i => gap i (y t)) hm (contDiffAt_pi.mpr fun i => cd_map (gap i) hy) hp

lemma cd_vel (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => vel (m t) (y t)) :=
  contDiffAt_pi.mpr fun i => cd_smul ((cd_eval hm i).inv (hp i).ne') (cd_map (mom i) hy)

lemma cd_phase (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => phase (m t) (y t)) :=
  (cd_pos hm hy hp).prodMk (cd_vel hm hy hp)

lemma cd_ofPhase {z : P → Phase (Option κ) d} (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => ofPhase (m t) (z t)) :=
  cd_rows
    (fun i => cd_map (delta (some i) none) hz.fst)
    (fun i => cd_smul (cd_eval hm (some i)) (cd_eval (cd_central hm hz.snd hp) (some i)))

lemma cd_relVel (i : Option κ) (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => relVel (m t) i (y t)) :=
  contDiffAt_pi.mpr fun j => cd_map (delta (other i j) i) (cd_vel hm hy hp)

lemma cd_rel (i : Option κ) (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => rel (m t) i (y t)) :=
  (cd_map (relPos i) hy).prodMk (cd_relVel i hm hy hp)

lemma cd_ofRel (i : Option κ) {z : P → Phase κ d} (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => ofRel (m t) i (z t)) :=
  cd_ofPhase hm ((cd_map (insertZero i) hz.fst).prodMk (cd_map (insertZero i) hz.snd)) hp

lemma cd_drift (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => drift (m t) (y t)) :=
  cd_rows
    (fun i => cd_map (delta (some i) none) (cd_vel hm hy hp))
    (fun _ => by simp only [mom_drift]; exact contDiffAt_const)

lemma cd_free {a : P → ℝ} (hm : C m) (ha : C a) (hy : C y) (hp : (m x).Pos) :
    C (fun t => free (m t) (a t) (y t)) :=
  hy.add (cd_smul ha (cd_drift hm hy hp))

lemma cd_kinetic (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => kinetic (m t) (y t)) :=
  cd_binary (E := Mass (Option κ)) (w := fun p => p.1.K p.2)
    hm (cd_vel hm hy hp) Mass.contDiff_K_joint.contDiffAt

lemma cd_potential (hm : C m) (hy : C y) (hd : y x ∈ dom κ d) :
    C (fun t => potential (m t) (y t)) :=
  cd_binary (E := Mass (Option κ)) (g := fun t i => gap i (y t)) (w := fun p => p.1.U p.2)
    hm (contDiffAt_pi.mpr fun i => cd_map (gap i) hy)
    ((m x).contDiffAt_U_joint (q := fun i => gap i (y x)) hd)

lemma cd_kick (hm : C m) (hy : C y) (hp : (m x).Pos) (hd : y x ∈ dom κ d) :
    C (fun t => kick (m t) (y t)) :=
  cd_ofPhase hm (contDiffAt_const.prodMk
    (cd_binary hm (cd_pos hm hy hp) ((m x).contDiffAt_accel_joint ((pos_mem _).mpr hd)))) hp

variable {ε : P → ℝ}

lemma cd_H (hm : C m) (he : C ε) (hy : C y) (hp : (m x).Pos) (hd : y x ∈ dom κ d) :
    C (fun t => H (m t) (ε t) (y t)) :=
  (cd_kinetic hm hy hp).sub (he.mul (cd_potential hm hy hd))

lemma cd_vec (hm : C m) (he : C ε) (hy : C y) (hp : (m x).Pos) (hd : y x ∈ dom κ d) :
    C (fun t => (vf (m t) (ε t)).vec (y t)) := by
  refine ((cd_drift hm hy hp).add
    (cd_smul he (cd_kick hm hy hp hd))).congr_of_eventuallyEq ?_
  exact ((hm.continuousAt.eventually (Mass.isOpen_pos.eventually_mem hp)).and
    (hy.continuousAt.eventually (isOpen_dom.eventually_mem hd))).mono
      (fun _ h => vec_apply h.1 _ h.2)

end

section
variable {m : P → Mass (Option (Option κ))} (i : Option κ)

lemma cd_joined (hm : C m) :
    C (fun t => joined (m t) i) := by
  refine contDiffAt_pi.mpr fun j => ?_
  by_cases h : j = i
  · simp only [h, joined_same]
    exact (cd_eval hm _).add (cd_eval hm _)
  · simp only [joined_other _ i h]
    exact cd_eval hm _

lemma cd_fraction (hm : C m) (hp : (m x).Pos) :
    C (fun t => fraction (m t) i) :=
  (cd_eval hm traveler).div ((cd_eval hm (station i)).add (cd_eval hm traveler))
    (add_pos (hp _) (hp _)).ne'

lemma cd_red (hm : C m) (hp : (m x).Pos) :
    C (fun t => red (m t) i) := by
  simp only [← mul_fraction]
  exact (cd_eval hm _).mul (cd_fraction i hm hp)

lemma cd_joinCfg {q : P → Config (Option (Option κ)) d}
    (hm : C m) (hq : C q) (hp : (m x).Pos) :
    C (fun t => joinCfg (m t) i (q t)) := by
  refine contDiffAt_pi.mpr fun j => ?_
  by_cases h : j = i
  · simp only [h, joinCfg_same]
    exact (cd_eval hq _).add (cd_smul (cd_fraction i hm hp) (cd_map _ hq))
  · simp only [joinCfg_other _ i _ h]
    exact cd_eval hq _

lemma cd_splitCfg {q : P → Config (Option κ) d × V d}
    (hm : C m) (hq : C q) (hp : (m x).Pos) :
    C (fun t => splitCfg (m t) i (q t)) := by
  refine contDiffAt_pi.mpr fun j => ?_
  induction j using cases_split with
  | ht =>
    simp only [splitCfg_traveler]
    exact (cd_eval hq.fst _).add (cd_smul (contDiffAt_const.sub (cd_fraction i hm hp)) hq.snd)
  | hs j =>
    by_cases h : j = i
    · simp only [h, splitCfg_same]
      exact (cd_eval hq.fst _).sub (cd_smul (cd_fraction i hm hp) hq.snd)
    · simp only [splitCfg_other _ i _ h]
      exact cd_eval hq.fst _

variable {z : P → Y (Option κ) d}

lemma cd_join (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => join (m t) i (z t)) := by
  simp only [join_apply]
  exact cd_ofPhase (cd_joined i hm)
    ((cd_joinCfg i hm (cd_pos hm hz hp) hp).prodMk (cd_joinCfg i hm (cd_vel hm hz hp) hp))
    (joined_pos hp i)

lemma cd_offsetVel (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => offsetVel (m t) i (z t)) :=
  cd_map (offset i) (cd_vel hm hz hp)

lemma cd_unsplit (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => unsplit (m t) i (z t)) :=
  (cd_join i hm hz hp).prodMk ((cd_map (offsetPos i) hz).prodMk (cd_offsetVel i hm hz hp))

lemma cd_split {y : P → Y κ d} {r v : P → V d}
    (hm : C m) (hy : C y) (hr : C r) (hv : C v) (hp : (m x).Pos) :
    C (fun t => split (m t) i (y t) (r t) (v t)) := by
  simp only [split_eq]
  have h := cd_joined i hm
  have hp' := joined_pos hp i
  exact cd_ofPhase hm
    ((cd_splitCfg i hm ((cd_pos h hy hp').prodMk hr) hp).prodMk
      (cd_splitCfg i hm ((cd_vel h hy hp').prodMk hv) hp)) hp

lemma cd_splitL {y : P → Y κ d × V d × V d} (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => splitL (m t) i (y t)) := by
  simp only [splitL_apply]
  exact cd_split i hm hy.fst hy.snd.fst hy.snd.snd hp

end

end OAI.MathematicalPhysics.NewtonianGravity.Y
