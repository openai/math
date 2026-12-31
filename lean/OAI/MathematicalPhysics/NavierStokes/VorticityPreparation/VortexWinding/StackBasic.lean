module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CoordinatesForWinding
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models

/-!
# Stacks of winding motions

Zero-angle and general stacks: composition laws (allowing dilation and cyclic
permutation of axes), ambient support and derivative bounds, and combinatorics
of the winding and chosen rotation angles. Also identification of certain
composite label maps in the warm zone (Ward).
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding

open Set Filter
open scoped Real Topology FastVector

/-! ## Changing axes -/

@[simp] theorem spinZ_axial (z : ℝ) (x : R3) : Coil.spinZ z x 2 = x 2 := by simp [Coil.spinZ_apply]

@[simp] theorem spin_location (z : ℝ) (b : Bool) :
    Coil.spin z (Twin.location b) = Twin.location b := by
  cases b <;> simp [Twin.location, Coil.spin_apply]

theorem location_add_volumeCoordinates (b : Bool) (p : R3) :
    Twin.location b + volumeCoordinates p = volumeCoordinates (Twin.location b + p) := by
  cases b
  · simp [Twin.location]
  · ext i; fin_cases i <;> simp [Twin.location, volumeCoordinates]

/-! ## Rolling up prefixes -/

theorem motion_assoc (F G H : Motion) : (F.trans G).trans H = F.trans (G.trans H) := rfl
theorem motion_zero (F : Motion) : F.trans .refl = F := rfl
theorem zero_motion (F : Motion) : Motion.refl.trans F = F := rfl
theorem freeze_conj (F : Motion) (t : ℝ) (O : R3 ≃ₗᵢ[ℝ] R3) :
    (F.freeze t).conjOrtho O = (F.conjOrtho O).freeze t := rfl

theorem freeze_dilate (F : Motion) (t : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (F.freeze t).dilate c = (F.dilate c).freeze t :=
  Motion.ext fun _ _ => by simp only [Motion.dilate_apply _ hc, Motion.freeze_apply]

section
variable (M : Motion) (L : ℝ)

theorem rollAng_zero_angle : rollAng M L (fun _ => 0) = rollPlain M L := by
  simp [rollAng, Coil.spin_zero, Motion.conjOrtho_refl, rollPlain]

theorem rollAng_succ (θ : ℕ → ℝ) (n : ℕ) :
    rollAng M L θ (n + 1) = (rollAng M L θ n).trans
      (((M.conjOrtho (Coil.spin (θ n))).dilate (L ^ n)).freeze 1) := rfl

theorem rollPlain_succ (n : ℕ) : rollPlain M L (n + 1) =
    (rollPlain M L n).trans ((M.dilate (L ^ n)).freeze 1) := rfl

theorem rollAng_congr {θ θ' : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, θ i = θ' i) :
    rollAng M L θ n = rollAng M L θ' n := by
  induction n with
  | zero => simp only [rollAng, Motion.endpoints]
  | succ n ih => rw [rollAng_succ, rollAng_succ, h n (by omega), ih fun i hi => h i (by omega)]

@[simp] theorem rollPlain_zero : rollPlain M L 0 = .refl := rfl
@[simp] theorem rollAng_zero (θ : ℕ → ℝ) : rollAng M L θ 0 = .refl := rfl

variable {L}

theorem rollPlain_add (hL : L ≠ 0) (m n : ℕ) : rollPlain M L (m + n) =
    (rollPlain M L m).trans ((rollPlain M L n).dilate (L ^ m)) := by
  induction n with
  | zero => rw [Nat.add_zero, rollPlain_zero, Motion.refl_dilate, motion_zero]
  | succ n ih =>
    have hm := pow_ne_zero m hL
    rw [← Nat.add_assoc, rollPlain_succ, ih, rollPlain_succ, motion_assoc,
      Motion.dilate_trans _ _ hm, freeze_dilate _ _ hm,
      Motion.dilate_dilate _ (pow_ne_zero _ hL) hm, pow_add]

variable {c : ℝ}

/-- Support grows at most by the dilation factor in each step of either roll. -/
theorem roll_step_supp (hL : 1 ≤ L) (hc : 0 ≤ c) {F G : Motion} {n : ℕ}
    (h : F.SupportedIn (Metric.closedBall 0 (c * L ^ n)))
    (g : G.SupportedIn (Metric.closedBall 0 (c * L))) :
    (F.trans (G.dilate (L ^ n))).SupportedIn (Metric.closedBall 0 (c * L ^ (n + 1))) := by
  rw [pow_succ]
  have hp := pow_nonneg (zero_le_one.trans hL) n
  refine (h.mono (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp hL) hc))).trans ?_
  rw [mul_left_comm]
  exact g.dilate_closedBall hp

theorem rollAng_supp (hL : 1 ≤ L) (hs : M.SupportedIn (Metric.closedBall 0 (c * L)))
    (θ : ℕ → ℝ) (n : ℕ) (hc : 0 ≤ c := by positivity) :
    (rollAng M L θ n).SupportedIn (Metric.closedBall 0 (c * L ^ n)) := by
  induction n with
  | zero => rw [rollAng_zero]; exact Motion.supportedIn_refl
  | succ n ih =>
    rw [rollAng_succ, ← freeze_dilate _ _ (pow_ne_zero n (one_pos.trans_le hL).ne')]
    exact roll_step_supp hL hc ih ((hs.conjOrtho_closedBall _).freeze _)

theorem rollPlain_supp (hL : 1 ≤ L) (hc : 0 ≤ c)
    (hs : M.SupportedIn (Metric.closedBall 0 (c * L))) (n : ℕ) :
    (rollPlain M L n).SupportedIn (Metric.closedBall 0 (c * L ^ n)) := by
  rw [← rollAng_zero_angle]
  exact rollAng_supp _ hL hs _ n hc

end

/-! ## Twin costs -/

namespace Twin
variable (t : Twin)

namespace Law

variable {t} {k : ℕ} (h : t.Law k)
include h

theorem d_ge : 3 ≤ (t.d : ℝ) := by exact_mod_cast h.d_large
theorem b_ge : 100 ≤ (t.b : ℝ) := by exact_mod_cast h.b_large
theorem L_ge : 10 ≤ (t.L : ℝ) := by exact_mod_cast h.L_large
theorem m_ge : 9 ≤ (t.m : ℝ) := by
  rw [m, Nat.cast_pow, show (9 : ℝ) = 3 ^ 2 by norm_num]
  exact pow_le_pow_left₀ (by norm_num) h.d_ge 2
theorem one_le_L : 1 ≤ (t.L : ℝ) := (by norm_num : (1 : ℝ) ≤ 10).trans h.L_ge
theorem one_le_m : 1 ≤ (t.m : ℝ) := (by norm_num : (1 : ℝ) ≤ 9).trans h.m_ge
theorem L_pos : 0 < (t.L : ℝ) := one_pos.trans_le h.one_le_L

theorem scale_pos : 0 < t.scale := by
  unfold Twin.scale
  have : 0 < (t.d : ℝ) := by linarith [h.d_ge]
  have : 0 < (t.b : ℝ) := by linarith [h.b_ge]
  positivity

theorem scale_le : t.scale ≤ 1 / 300 := squeeze_bound h.b_ge h.d_ge

theorem det : (t.L : ℝ) ^ 3 * t.scale ^ 2 * t.m = 1 := by
  have hb := h.b_ge
  have hd := h.d_ge
  rw [Twin.scale, Twin.m, Nat.cast_pow,
    show (t.L : ℝ) ^ 3 = (t.b : ℝ) ^ 2 by exact_mod_cast h.scale]
  field_simp

theorem L_le_b : t.L ≤ t.b :=
  have hb : 1 ≤ t.b := (by decide : 1 ≤ 100).trans h.b_large
  le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) (h.scale.le.trans
    (Nat.pow_le_pow_right hb (by decide)))

theorem cheap_knobs {j : ℕ} (le : j ≤ k) : (t.L : ℝ) ^ j ≤ t.m ∧ t.K ^ j ≤ t.m := by
  constructor
  · apply (pow_le_pow_right₀ h.one_le_L le).trans
    exact_mod_cast (Nat.pow_le_pow_left h.L_le_b k).trans h.b_small
  · exact (pow_le_pow_right₀ h.K_ge le).trans h.K_small

theorem roll_tame (θ : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    (rollAng t.M t.L θ n).Tame u ((t.K * t.m) ^ n) := by
  intro x
  obtain ⟨l, r, hl, hr, _, _, hw⟩ := h.warp θ n x
  have hK := zero_le_one.trans (one_le_pow₀ (n := n) h.K_ge)
  refine (hw u).weaken (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h.K_ge h.one_le_m))
    le_rfl le_rfl ?_ ?_
  · rw [mul_one, mul_pow]; exact mul_le_mul_of_nonneg_left hl hK
  · rw [mul_one, mul_pow]; exact mul_le_mul_of_nonneg_left hr hK

theorem roll_bound (θ : ℕ → ℝ) (n : ℕ) :
    (rollAng t.M t.L θ n).Bound (100 * ((t.L : ℝ) * t.m * t.K) ^ n) := by
  have hm := one_le_pow₀ (n := n) (one_le_mul_of_one_le_of_one_le h.K_ge h.one_le_m)
  have hL := one_le_pow₀ (n := n) h.one_le_L
  rw [show (t.L : ℝ) * t.m * t.K = t.L * (t.K * t.m) by ring, mul_pow]
  rw [rollAng, ← Motion.freeze_endpoints _ n 0]
  refine (h.roll_tame θ n 0).bound ?_ (rollAng_supp _ h.one_le_L h.supp θ n) ?_ ?_
  · positivity
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans hm)
      (one_le_mul_of_one_le_of_one_le (by norm_num) hL)
  · linarith [le_mul_of_one_le_right (zero_le_one.trans hL) hm]

end Law

/-! ## Arbitrary stacks -/

open Asymptotic

variable (l : List Ang)

@[simp] theorem off_nil : t.off [] = 0 := by simp [off]
@[simp] theorem off_singleton (θ : Ang) :
    t.off [θ] = ((t.m : ℝ) - 1) * Ang.real θ := by simp [off]

theorem off_append (s : List Ang) : t.off (l ++ s) = t.off l + t.off s := by
  rw [off, List.length_append, Finset.sum_range_add, off, off]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left this]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right]

theorem off_snoc (θ : Ang) : t.off (l ++ [θ]) = t.off l + ((t.m : ℝ) - 1) * Ang.real θ := by
  rw [off_append, off_singleton]

theorem tilt_append (s : List Ang) (θ : Ang) :
    t.tilt (l ++ s) θ = t.tilt s θ + t.off l := by rw [tilt, off_append, tilt]; ring

theorem turns_left (s : List Ang) (i : ℕ) (hi : i < l.length) :
    t.turns (l ++ s) i = t.turns l i := by
  rw [turns, turns, List.take_append_of_le_length hi.le]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

theorem turns_last (θ : Ang) :
    t.turns (l ++ [θ]) l.length = t.tilt l θ := by
  simp [turns]

@[simp] theorem ambient_nil : t.ambient [] = .refl := by
  simp only [ambient, List.length_nil, rollAng_zero, Motion.refl_conjOrtho]

private theorem roll_snoc (θ : Ang) :
    rollAng t.M t.L (t.turns (l ++ [θ])) (l ++ [θ]).length =
    (rollAng t.M t.L (t.turns l) l.length).trans
      (((t.M.conjOrtho (Coil.spin (t.tilt l θ))).dilate ((t.L : ℝ) ^ l.length)).freeze 1) := by
  rw [List.length_append, List.length_singleton, rollAng_succ, turns_last,
    rollAng_congr _ _ (t.turns_left l _)]

theorem ambient_snoc (θ : Ang) :
    t.ambient (l ++ [θ]) = (t.ambient l).trans
      (((t.sail.conjOrtho (Coil.spinZ (t.tilt l θ))).dilate ((t.L : ℝ) ^ l.length)).freeze 1) := by
  have e (z : ℝ) : (Coil.spin z).trans cyc3 = cyc3.trans (Coil.spinZ z) :=
    LinearIsometryEquiv.ext fun _ => (Coil.spinZ_cyc ..).symm
  rw [ambient, roll_snoc, Motion.trans_conjOrtho, freeze_conj, Motion.conjOrtho_dilate,
    Motion.conjOrtho_conjOrtho, e, ← Motion.conjOrtho_conjOrtho, ambient, sail]

/-- In the list concatenation rule one must remember the phase offset of
the first list, which changes the actual angles for the second. It amounts
to conjugating its entire motion by one extra rotation. -/
theorem ambient_append (hL : (t.L : ℝ) ≠ 0) (s : List Ang) :
    t.ambient (l ++ s) = (t.ambient l).trans
      (((t.ambient s).conjOrtho (Coil.spinZ (t.off l))).dilate ((t.L : ℝ) ^ l.length)) := by
  have hl := pow_ne_zero l.length hL
  have e (x y : ℝ) : (Coil.spinZ x).trans (Coil.spinZ y) = Coil.spinZ (x + y) := by
    rw [add_comm]
    exact LinearIsometryEquiv.ext fun _ => (Coil.spinZ_add y x _).symm
  induction s using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, ambient_nil, Motion.refl_conjOrtho, Motion.refl_dilate, motion_zero]
  | append_singleton s θ ih =>
    rw [← List.append_assoc, ambient_snoc, ih, motion_assoc, tilt_append, List.length_append,
      pow_add, ambient_snoc, Motion.trans_conjOrtho, Motion.dilate_trans _ _ hl, freeze_conj,
      Motion.conjOrtho_dilate, Motion.conjOrtho_conjOrtho, e, freeze_dilate _ _ hl,
      Motion.dilate_dilate _ (pow_ne_zero _ hL) hl]

@[simp] theorem freeze_ambient (u : ℝ) : (t.ambient l).freeze u = t.ambient l := by
  rw [ambient, ← freeze_conj, rollAng, Motion.freeze_endpoints]

@[simp] theorem memory_nil (z : ℝ) : t.memory [] z = 0 := by simp [memory]

theorem memory_snoc (θ : Ang) (z : ℝ) : t.memory (l ++ [θ]) z =
    t.scale • t.memory l z + t.c ((t.m : ℝ) ^ l.length * z + Ang.real θ) := by
  rw [memory, List.length_append, List.length_singleton, Finset.sum_range_succ,
    memory, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [smul_smul, ← pow_succ', show l.length + 1 - 1 - i = l.length - 1 - i + 1 by omega]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left this]
  · simp

@[simp] theorem folded_nil (p : R3) : t.folded [] p = p := by
  ext i; fin_cases i <;> simp [folded]

/-- Three views of adding the last letter: `ambient_snoc` in space;
`roll_snoc` before axis permutation; this formula inside a room
(undo the phase, wind, restore the phase). `roll_placed` checks that
they do correspond after interpreting coordinates. -/
theorem folded_snoc (θ : Ang) (p : R3) :
    t.folded (l ++ [θ]) p =
      t.wind (t.folded l p + !₂[0, 0, -t.tilt l θ]) + !₂[0, 0, t.tilt l θ] := by
  ext i
  fin_cases i <;>
    simp [folded, memory_snoc, off_snoc, tilt, wind, coil, pow_succ, scale, m] <;> ring

theorem spin_chart (z : ℝ) (b : Bool) (p : R3) :
    Coil.spin z (chart b p) = chart b (p + !₂[0, 0, z]) := by
  rw [chart, map_add, spin_location, spin_volumeCoordinates, chart]

theorem add_vertical {p : R3} {a b : ℝ} (hp : p ∈ ctube a b) (z : ℝ) :
    p + !₂[0, 0, z] ∈ ctube a b := by simpa [ctube] using hp

namespace Law
variable {t} {k : ℕ} (h : t.Law k)
include h

theorem wind_maps : MapsTo t.wind (ctube 1 1) (ctube 0.313 0.313) :=
  let a := (abs_of_pos h.scale_pos).trans_le h.scale_le
  coil_maps h.bound a a (by norm_num)

private theorem folded_lands_of {p} (hp : p ∈ ctube 1 1) (l : List Ang) :
    t.folded l p ∈ ctube 1 1 ∧
    (0 < l.length → t.folded l p ∈ ctube 0.313 0.313) := by
  induction l using List.reverseRecOn with
  | nil => simpa
  | append_singleton l θ ih =>
    rw [folded_snoc]
    have land := add_vertical (h.wind_maps (add_vertical ih.1 (-t.tilt l θ))) (t.tilt l θ)
    exact ⟨ctube_mono (by norm_num) (by norm_num) land, fun _ => land⟩

theorem folded_lands {l : List Ang} (hn : 0 < l.length) {p} (hp : p ∈ ctube 1 1) :
    t.folded l p ∈ ctube 0.313 0.313 := (h.folded_lands_of hp l).2 hn

variable (l : List Ang)

theorem folded_maps : MapsTo (t.folded l) (ctube 1 1) (ctube 1 1) := by
  intro p hp
  exact (h.folded_lands_of hp l).1

theorem roll_placed (u : ℝ) (b : Bool) {p : R3} (hp : p ∈ ctube 1 1) :
    rollAng t.M t.L (t.turns l) l.length u (chart b p) =
      (t.L : ℝ) ^ l.length • chart b (t.folded l p) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l θ ih =>
    have hL := pow_ne_zero l.length h.L_pos.ne'
    rw [roll_snoc, Motion.trans_apply, ih, Motion.freeze_apply, Motion.dilate_apply _ hL,
      inv_smul_smul₀ hL, Motion.conjOrtho_apply, ← Coil.spin_neg, spin_chart,
      (h.endpoint b _ (add_vertical (h.folded_maps l hp) _)).self_of_nhds,
      map_smul, spin_chart, smul_smul, List.length_append, List.length_singleton, pow_succ,
      folded_snoc]

theorem ambient_placed (u : ℝ) (b : Bool) {p : R3} (hp : p ∈ ctube 1 1) :
    t.ambient l u (cyc3 (chart b p)) =
      (t.L : ℝ) ^ l.length • cyc3 (chart b (t.folded l p)) := by
  rw [ambient, Motion.conjOrtho_apply, cyc3.symm_apply_apply, h.roll_placed _ _ _ hp, map_smul]

theorem ambient_bound :
    (t.ambient l).Bound (100 * ((t.L : ℝ) * t.m * t.K) ^ l.length) :=
  (h.roll_bound ..).conjOrtho _

theorem ambient_supp :
    (t.ambient l).SupportedIn (Metric.closedBall 0 (6 * (t.L : ℝ) ^ l.length)) :=
  (rollAng_supp _ h.one_le_L h.supp _ _).conjOrtho_closedBall _

end Law

/-! ## The zero-angle stack -/

@[simp] theorem off_zeros (n : ℕ) : t.off (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ', off_snoc, ih, Ang.real_zero, mul_zero, add_zero]

theorem ambient_zeros (n : ℕ) : t.ambient (List.replicate n 0) = t.stack n := by
  rw [ambient, stack, List.length_replicate, ← rollAng_zero_angle]
  congr 1
  apply rollAng_congr
  intro i hi
  simp [turns, tilt, hi, Ang.real_zero]

theorem stack_add (hL : (t.L : ℝ) ≠ 0) (m n : ℕ) : t.stack (m + n) =
    (t.stack m).trans ((t.stack n).dilate ((t.L : ℝ) ^ m)) := by
  rw [stack, rollPlain_add _ hL, Motion.trans_conjOrtho, Motion.conjOrtho_dilate, stack, stack]

@[simp] theorem stack_zero : t.stack 0 = .refl := by
  rw [stack, rollPlain_zero, Motion.refl_conjOrtho]

@[simp] theorem freeze_stack (n : ℕ) (u : ℝ) :
    (t.stack n).freeze u = t.stack n := by
  rw [← ambient_zeros, freeze_ambient]

theorem stack_const (n : ℕ) (u v : ℝ) : t.stack n u = t.stack n v := by
  rw [← t.freeze_stack n u]
  simp only [Motion.freeze_apply]

end Twin

/-! ## Composition rules on a warm zone -/

namespace Ward

variable {t : Twin} {w : Ward} {P : ℝ} {n : ℕ} {p q : R3}

open scoped ContDiff

namespace Spine

variable (h : w.Spine t n P)
include h

theorem stack_placed (hp : p ∈ w.zone) (u : ℝ) :
    t.stack n u (circZ p) = (t.L : ℝ) ^ n • circZ (w.spine n p) := by
  rw [t.stack_const n u 1, Twin.stack, circZ, Motion.conjOrtho_apply, cyc3.symm_apply_apply,
    h.placed _ hp, map_smul, circZ]

theorem smooth : ContDiff ℝ ∞ (w.spine n) := by
  apply contDiff_piLp'
  intro i
  by_cases hi : i = 2
  · simp only [hi, h.longitude]; fun_prop
  exact contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x => (h.jet k x i hi).smooth

theorem diff : Differentiable ℝ (w.spine n) := h.smooth.differentiable (by simp)

theorem triangular :
    Triangular (w.spine n) w.zone (t.scale ^ n) ((t.m : ℝ) ^ n) :=
  ⟨h.smooth, h.longitude, h.horizontal⟩

theorem chord (hpq : ∀ u ∈ Icc (0 : ℝ) 1, p + u • (q - p) ∈ w.zone) (he : q 2 = p 2) :
    w.spine n q = w.spine n p + t.scale ^ n • (q - p) := by
  refine h.triangular.chord (convex_segment p q) ?_ (left_mem_segment ..)
    (right_mem_segment ..) he
  rw [segment_eq_image']
  rintro _ ⟨u, hu, rfl⟩
  exact hpq u hu

end Spine

namespace Law
variable (h : w.Law t P)
include h

theorem P_pos : 0 < P := one_pos.trans_le h.P_ge

theorem warm_smooth : ContDiff ℝ ∞ w.warm :=
  contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x => (h.warm_jet k x).smooth

theorem zone_open : IsOpen w.zone := isOpen_lt continuous_const h.warm_smooth.continuous

theorem room_mem (b : Bool) (hp : p ∈ ctube 1 1) : Twin.location b + p ∈ w.zone :=
  show (0 : ℝ) < w.warm _ from (h.warm_room b _ hp).symm ▸ one_pos

theorem level (hp : p ∈ w.zone) : -π < p 1 := by linarith [abs_le.mp (h.box p hp).2, Real.two_le_pi]

theorem eq_of_volumeCoordinates_eq (hp : p ∈ w.zone) (hq : q ∈ w.zone) (he : p 2 = q 2)
    (hc : volumeCoordinates p = volumeCoordinates q) : p = q := by
  obtain ⟨i, rfl⟩ := (volumeCoordinates_eq_volumeCoordinates (h.level hp) (h.level hq)).mp hc
  exact Clasp.vec_ext (by simp [period]) (by simp [period]) he

variable {k : ℕ} (ht : t.Law k)
include ht

/-- Both sides match after circular projection and have the same longitude. -/
theorem spine_add (m n : ℕ) (hp : p ∈ w.zone) :
    w.spine (m + n) p = w.spine n (w.spine m p) := by
  have hm := (h.spine m).image hp
  apply h.eq_of_volumeCoordinates_eq ((h.spine _).image hp) ((h.spine _).image hm)
  · simp only [(h.spine _).longitude, pow_add]; ring
  apply smul_right_injective _ (pow_ne_zero (m + n) ht.L_pos.ne')
  beta_reduce
  have hL := pow_ne_zero m ht.L_pos.ne'
  rw [← (h.spine _).placed _ hp, rollPlain_add _ ht.L_pos.ne', Motion.trans_apply,
    Motion.dilate_apply _ hL, (h.spine _).placed _ hp, inv_smul_smul₀ hL, (h.spine _).placed _ hm,
    smul_smul, pow_add]

/-- Compatibility on each of the two rooms. -/
theorem spine_folded (n : ℕ) (b : Bool) (hp : p ∈ ctube 1 1) :
    w.spine n (Twin.location b + p) =
      Twin.location b + t.folded (List.replicate n 0) p := by
  have hm := h.room_mem b hp
  apply h.eq_of_volumeCoordinates_eq ((h.spine _).image hm) (h.room_mem b (ht.folded_maps _ hp))
  · cases b <;> simp [(h.spine _).longitude, Twin.folded, Twin.location]
  apply smul_right_injective _ (pow_ne_zero n ht.L_pos.ne')
  apply cyc3.injective
  rw [map_smul, map_smul, ← circZ, ← (h.spine _).stack_placed hm 1, circZ,
    ← location_add_volumeCoordinates, ← location_add_volumeCoordinates, ← t.ambient_zeros,
    ← Twin.chart, ht.ambient_placed _ _ _ hp, List.length_replicate, Twin.chart]

theorem room (b n) (hn : 0 < n) (p) (hp : p ∈ ctube 1 1) :
    w.spine n (Twin.location b + p) - Twin.location b ∈ ctube 0.313 0.313 := by
  rw [h.spine_folded ht n b hp, add_sub_cancel_left]
  exact ht.folded_lands (by simpa) hp

theorem spine_mark (b : Bool) (hp : p ∈ ctube 1 1) (hz : |(t.m : ℝ) ^ n * p 2| ≤ 1 / P) :
    w.spine n (Twin.location b + p) =
      Twin.location b + !₂[t.scale ^ n * p 0, t.scale ^ n * p 1, (t.m : ℝ) ^ n * p 2] := by
  have h0 : t.memory (List.replicate n 0) (p 2) = 0 := by
    rw [Twin.memory, List.length_replicate]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    have hz' : |(t.m : ℝ) ^ i * p 2| ≤ 1 / P := by
      refine le_trans ?_ hz
      simpa only [abs_mul, abs_pow, Nat.abs_cast] using
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht.one_le_m this.le) (abs_nonneg (p 2))
    simp [this, Ang.real_zero, h.mark _ hz']
  rw [h.spine_folded ht _ _ hp]
  simp [Twin.folded, h0]

end Law

end Ward

end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
