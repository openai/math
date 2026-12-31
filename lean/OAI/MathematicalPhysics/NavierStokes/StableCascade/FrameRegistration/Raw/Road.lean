module

public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration.Raw

open Set Analysis.AsymptoticField Ribbon
open scoped FastVector

/-! ## Affine views -/

def frame (p : Sim ℝ) (u : R3 := 0) : StableCascade.Frame where
  l := max p.2.1 (1 / 4)
  R := rot p.1
  c := WithLp.toLp 2 p.2.2
  u := u
  pos := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  rot := rot_isRot _

def ride (p v : Sim ℝ) : Ride where
  toSeat := (frame p).seat
  A' := dlin p v
  c' := WithLp.toLp 2 v.2.2

theorem frame_l {p : Sim ℝ} (h : 1 / 4 ≤ p.2.1) (u) :
    (frame p u).l = p.2.1 := max_eq_left h

theorem ride_lin {p : Sim ℝ} (h : 1 / 4 ≤ p.2.1) (v) :
    (ride p v).lin = Raw.lin p := by
  simp only [ride, Frame.seat_lin, lin_eq, frame, max_eq_left h]

@[simp] theorem frame_id : frame (0, 1, 0) = .refl := by
  ext <;> simp [frame]
  norm_num

@[simp] theorem ride_id : ride (0, 1, 0) 0 = .refl := by
  simp [ride, Ride.refl, Ride.still]

def vec : Triple ℝ →L[ℝ] R3 :=
  (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap

theorem ride_moves {I} {p v : ℝ → Sim ℝ} (hp : HasDerivR p v I)
    (h : ∀ t ∈ I, 1 / 4 ≤ (p t).2.1) :
    Ride.Moves (fun t => ride (p t) (v t)) I where
  lin := {
    cont := (contDiff_lin (n := 1)).continuous.comp_continuousOn hp.cont |>.congr
      fun t ht => ride_lin (h t ht) _
    deriv := fun t ht =>
      (lin_deriv (hp.deriv t ht)).congr
        (fun s hs => ride_lin (h s hs.1) _) (ride_lin (h t ht) _)
  }
  c := by
    let m : Sim ℝ →L[ℝ] R3 :=
      vec.comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _))
    exact ⟨m.continuous.comp_continuousOn hp.cont, fun t ht =>
      m.hasFDerivAt.comp_hasDerivWithinAt t (hp.deriv t ht)⟩

/-! ## Reading small poses

Across both the chamber journey and installation of the
pose wire we use these elementary estimates:
Cayley rotation is globally Lipschitz, so near nominal we
pay linear fees for chart and speed.

We use `goodSim` for the allowed coordinate ball. There
the pose gives a genuine frame, with no length clipping.
-/

section

abbrev Safe (x : ℝ) := x ∈ Icc (1 / 2) 2

lemma near_one {x} (h : |x - 1| ≤ 1 / 2) : Safe x := by
  obtain ⟨a, b⟩ := abs_le.mp h
  constructor
  · linear_combination a
  · linear_combination b

lemma Safe.pos {x} (h : Safe x) : 0 < x :=
  lt_of_lt_of_le (by norm_num) h.1

lemma Safe.floor {x} (h : Safe x) : 1 / 4 ≤ x :=
  (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2).trans h.1

lemma Safe.inv_le {x} (h : Safe x) : x⁻¹ ≤ 2 :=
  (inv_anti₀ (by norm_num) h.1).trans (by norm_num)

abbrev goodSim := Metric.closedBall ((0, 1, 0) : Sim ℝ) (1 / 2)

variable {p : Sim ℝ}

lemma mem_goodSim : p ∈ goodSim ↔ ‖p - (0, 1, 0)‖ ≤ 1 / 2 :=
  Metric.mem_closedBall.trans (by rw [dist_eq_norm])

lemma length_bounds (h : p ∈ goodSim) : Safe p.2.1 :=
  near_one ((le_max_left ..).trans ((le_max_right ..).trans (mem_goodSim.mp h)))

theorem norm_vec : ‖vec‖ ≤ 3 :=
  vec.opNorm_le_bound (by positivity) fun x =>
    norm_le_three_mul _ (fun i => norm_le_pi_norm x i)

theorem norm_center (p : Sim ℝ) :
    ‖(frame p).c‖ ≤ 3 * ‖p - (0, 1, 0)‖ := by
  have h := norm_snd_le (p - (0, 1, 0))
  have hy : ‖p.2.2‖ ≤ ‖p - (0, 1, 0)‖ := by
    simpa using (norm_snd_le _).trans h
  exact (vec.le_of_opNorm_le norm_vec p.2.2).trans (by gcongr)

open scoped Matrix

/-! ## Rotation Lipschitz -/

private lemma crossHat_cross (p : Triple ℝ) (v : R3) :
    matEquiv (crossHat p) v = cross (WithLp.toLp 2 p) v := by
  ext i
  refine (congrFun (crossHat_mulVec p v.ofLp) i).trans ?_
  fin_cases i <;> rfl

private lemma crossHat_lip (p q : Triple ℝ) :
    ‖matEquiv (crossHat p - crossHat q)‖ ≤ 3 * ‖p - q‖ := by
  refine (matEquiv (crossHat p - crossHat q)).opNorm_le_bound (by positivity) fun v => ?_
  rw [map_sub, sub_apply, crossHat_cross, crossHat_cross, ← cross_sub_left]
  exact (norm_cross_le ..).trans (mul_le_mul_of_nonneg_right
    (vec.le_of_opNorm_le norm_vec (p - q)) (norm_nonneg _))

lemma norm_rot (p : Triple ℝ) : ‖rot p‖ ≤ 1 :=
  (rot p).opNorm_le_bound zero_le_one fun v => by rw [(rot_isRot p).norm, one_mul]

private lemma norm_inv_den (p : Triple ℝ) : ‖matEquiv (den p)⁻¹‖ ≤ 1 := by
  have : (2 : ℝ) • matEquiv (den p)⁻¹ = rot p + 1 := by
    apply matEquiv.symm.injective
    rw [LinearEquiv.map_smul, LinearEquiv.map_add, rot, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, matEquiv_symm_one, cay, sub_add_cancel]
  have h : ‖rot p + 1‖ ≤ 1 + 1 := (norm_add_le ..).trans (add_le_add (norm_rot _) norm_one.le)
  rw [← this, norm_smul] at h
  norm_num at h
  exact h

-- Difference factors via the inverse-difference identity.
-- Each inverse costs ≤ 1 since (I + rotation)/2.
private lemma cay_diff (p q : Triple ℝ) :
    cay p - cay q = (den p)⁻¹ * (crossHat p - crossHat q) * (den q)⁻¹ := by
  have : (2 : ℝ) • (den q - den p) = crossHat p - crossHat q := by
    simp [den, ← smul_sub]
  rw [← this, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_den_ne q)),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_den_ne p))]
  simp [cay, smul_sub]

theorem rot_lip (p q : Triple ℝ) : ‖rot p - rot q‖ ≤ 3 * ‖p - q‖ := by
  have : rot p - rot q =
      matEquiv (den p)⁻¹ * matEquiv (crossHat p - crossHat q) * matEquiv (den q)⁻¹ := by
    apply matEquiv.symm.injective
    rw [map_sub]
    simp only [rot, LinearEquiv.symm_apply_apply, cay_diff, matEquiv_symm_mul]
  rw [this]
  refine (norm_mul_le ..).trans <|
    (mul_le_mul ((norm_mul_le ..).trans (mul_le_mul (norm_inv_den _) (crossHat_lip ..)
      (norm_nonneg _) zero_le_one)) (norm_inv_den _) (norm_nonneg _)
      (by positivity)).trans_eq (by simp)

lemma frame_bounds (h : p ∈ goodSim) : (frame p).seat.Bounds 2 := by
  have hp := length_bounds h
  apply Frame.seat_bounds
  · rw [frame_l hp.floor]
    exact hp.2
  · rw [frame_l hp.floor]
    exact hp.inv_le
  · exact (norm_center p).trans <|
      (mul_le_mul_of_nonneg_left (mem_goodSim.mp h) (by norm_num)).trans (by norm_num)

lemma frame_lin (h : p ∈ goodSim) : (frame p).seat.lin = lin p :=
  ride_lin (length_bounds h).floor 0

lemma lin_lip (h : p ∈ goodSim) (q : Sim ℝ) :
    ‖lin q - lin p‖ ≤ 7 * ‖q - p‖ := by
  have hp := length_bounds h
  rw [lin_eq, lin_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.2.1 • rot q.1) _).trans ?_
  rw [← sub_smul, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg hp.pos.le]
  have hd : ‖q.2.1 - p.2.1‖ ≤ ‖q - p‖ :=
    (norm_fst_le _).trans (norm_snd_le (q - p))
  have dr : ‖rot q.1 - rot p.1‖ ≤ 3 * ‖q - p‖ :=
    (rot_lip ..).trans (mul_le_mul_of_nonneg_left (norm_fst_le (q - p)) (by norm_num))
  refine (add_le_add (mul_le_mul hd (norm_rot _) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul hp.2 dr (norm_nonneg _) (by norm_num))).trans ?_
  exact le_of_eq (by ring)

lemma lin_near (p : Sim ℝ) : ‖lin p - 1‖ ≤ 7 * ‖p - (0, 1, 0)‖ := by
  simpa using lin_lip (Metric.mem_closedBall_self (by norm_num)) p

lemma norm_dlin (h : p ∈ goodSim) (v : Sim ℝ) : ‖dlin p v‖ ≤ 7 * ‖v‖ := by
  rw [dlin_eq]
  have f := (contDiff_lin (n := 1)).differentiable one_ne_zero
  exact (fderiv ℝ lin p).le_of_opNorm_le
    ((f p).hasFDerivAt.le_of_lip' (by norm_num) (Filter.Eventually.of_forall (lin_lip h))) v

end

variable [Scale] [p : Params]

/-! ## Coordinates

Functions of the bundle only. The scalar m is the dilation main →
current, α rate in slot itself, a Main rate, F maps current → slot,
C maps child → current (hence has length exactly 1/N); both with
instantaneous boosts.
-/

abbrev main (i : ℕ) := Ico (0.13 : ℝ) (Age.R.last i)
abbrev cavity (i : ℕ) := Ico (1 : ℝ) (Age.R.last i)

section
variable (b : Bundle)
def feed := b.1.1.2
def note := b.1.2.1
def travel := b.1.2.2

def m := (feed b).2.2.2.2
def α (t : ℝ) := 1 + b.1.1.1.2.1 t
def warp := b.1.1.1.2.2
def a (t : ℝ) := 1 + (feed b).2.1.1 t

def regular := b.1.1.1.1
def portJ := (feed b).2.2.2.1
def current := (note b).1.1

def F (t : ℝ) : StableCascade.Frame :=
  let p := lookFrame (note b).1.2 t
  frame (p.1, p.2.1, p.2.2.1) (WithLp.toLp 2 p.2.2.2)

/-- Translation intrinsic → current. -/
def z (t : ℝ) : R3 := WithLp.toLp 2 ((note b).2.1.2.1 t)
def zBoost (t : ℝ) : R3 := WithLp.toLp 2 ((note b).2.1.2.2 t)

/-- Placement of Main (frame boost unused; velocity given on ride). -/
def P (t : ℝ) : StableCascade.Frame :=
  frame (lookChart (travel b).2.2 t)

def mainRide (t : ℝ) : Ride where
  toSeat := (P b t).seat
  A' := 0
  c' := α b t • (F b t).u + (a b t * (F b t).l) • (F b t).R (zBoost b t)

/-- Trip1 posing ToMain, through landing. -/
def toMain (t : ℝ) : Ride :=
  if t < 0.13 then
    let v := lookCharts (travel b).1 t
    ride v.1 v.2
  else mainRide b t

/-- Trip2 posing Side, through issue. -/
def side (t : ℝ) : Ride :=
  if t < 1 then
    let v := lookCharts (travel b).2.1 t
    ride v.1 v.2
  else Ride.still (F b t).seat

end

def C (i : ℕ) (b : Bundle) (t : ℝ) : StableCascade.Frame where
  l := (Age.R.n i)⁻¹
  R := 1
  c := WithLp.toLp 2 ((note b).2.2.1 t)
  u := WithLp.toLp 2 ((note b).2.2.2 t)
  pos := inv_pos.mpr (Age.R.good i).pos
  rot := IsRot.one

def arm (i : ℕ) (b : Bundle) (t : ℝ) := (F b t).comp (C i b t)

/-! ## Slot and feed velocities -/

def unitFill (i : ℕ) := (scalePower (p.S 1170) i)⁻¹

def atLarge (i : ℕ) (k : HighJet) (x : R3) :=
  k.eval ((rc i)⁻¹ • x)

def atSmall (i : ℕ) (k : HighJet) (x : R3) :=
  k.eval ((rm i)⁻¹ • x)

def singular (i : ℕ) (b : Bundle) (t : ℝ) : Wind :=
  if t < 1 then 0
  else (arm i b t).symm.pull fun x => (portJ b t).fill (unitFill i) ((rc i)⁻¹ • x)

def Air (i : ℕ) (b : Bundle) (t : ℝ) : Wind :=
  atLarge i (regular b t) + singular i b t

/-- Singular Main input ingredient in cavity only, including amplitude N/m
(before speed multiplier a). -/
def mainSingular (i : ℕ) (f : Feed) (t : ℝ) : Wind :=
  let c := WithLp.toLp 2 (f.2.2.1 t)
  let j := f.2.2.2.1 t
  let m := f.2.2.2.2
  let N := Age.R.n i
  if t < 1 then 0
  else fun y => (N / m) • j.fill (unitFill i) ((rc i)⁻¹ • N • (m • y - c))

/-! ## Invoice on actual runs

Applies with offset zero input only. Half-open conventions throughout.
Values at an endpoint not in life are *not* charged (e.g. `mainRide`
through ages used but not at E). Main chart and arm include actual
payload values at 1; Trip chart endpoints use the placements in
`toMain` and `side`, extension justified by `Moves`.
-/

structure Geared [Score] (i : ℕ) (x : Input) (b : Bundle) : Prop where
  /-- Minus and Trip feeds are exactly the corresponding masks. -/
  phase (t) : look b t = Mask.bundle t (lookGear b.1 t)

  regular_eq {t} : t ∈ Age.R.life i →
    regular b t = Score.rawH i t + x.1 t + warp b t • Score.rawH' i t
  portJ_eq {t} : t ∈ Age.R.life i →
    portJ b t = if t < 1 then 0
      else Score.rawJ i (Age.R.up i t) + x.2.2.1 (Age.R.up i t)
  slow {t} : t ∈ Ico 0 0.126 → α b t = 1
  speed {t} : t ∈ main i → α b t = (F b t).l ^ 2 * a b t
  rate {t} : t ∈ Age.R.life i →
    a b t = if t < 1 then 1 else 1 + x.2.1 (Age.R.up i t)

  current_eq {t} : t ∈ main i →
    atLarge i (current b t) = (F b t).vel (atLarge i (regular b t))
  fixed {t} : t ∈ main i → (F b t).l = (F b 1).l ∧ (F b t).R = (F b 1).R

  viscosity : (feed b).2.1.2 = ((m b)⁻¹ ^ 2, (m b)⁻¹ ^ 2)
  axis {t} : t ∈ main i →
    (note b).2.1.1 t = m b ∧
    (P b t).l = (F b t).l * m b ∧
    (P b t).R = (F b t).R ∧
    (P b t).c = (F b t).space (z b t)

  /-- Air in intrinsic coordinates (wide version by `wide`). -/
  narrow {t} : t ∈ main i →
    (mainRide b t).plan (α b t • Air i b t) =
      a b t • (atSmall i ((feed b).1.1 t) + mainSingular i (feed b) t)
  wide {t} : t ∈ main i → wideStart i ≤ t →
    atLarge i ((feed b).1.2 t) = atSmall i ((feed b).1.1 t)
  moves : Ride.Moves (mainRide b) (main i)

  issue : (C i b 1).c = 0
  issued {t} : t ∈ cavity i → (C i b t).u = -(WithLp.toLp 2 (boost i))
  armMoves : HasDerivR (fun t => (arm i b t).c) (fun t => α b t • (arm i b t).u) (cavity i)

  toMainMoves : Ride.Moves (toMain b) (Icc 0 0.13)
  toMainRefl {t} : t ∈ Ico 0 0.129 → toMain b t = .refl
  sideMoves : Ride.Moves (side b) (Icc 0 1)
  sideRefl {t} : t ∈ Ico 0 0.35 → side b t = .refl

namespace Geared

variable [Score] {i : ℕ} {x : Input} {b : Bundle} {t : ℝ}

theorem plan_air_add (h : Geared i x b) (ht : t ∈ main i) (e : Wind) :
    (mainRide b t).plan (α b t • (Air i b t + e)) =
      a b t • (atSmall i ((feed b).1.1 t) + mainSingular i (feed b) t) +
      α b t • (P b t).seat.turn e := by
  rw [← h.narrow ht, smul_add]
  funext y
  simp only [Ride.plan, Seat.turn, mainRide, Pi.add_apply, Pi.smul_apply]
  rw [add_sub_right_comm, map_add, map_smul]

end Geared

section
variable (b : Bundle)

omit [Scale]
theorem toMain_land : toMain b 0.13 = mainRide b 0.13 := by simp [toMain]
theorem side_issue : (side b 1).toSeat = (F b 1).seat := by simp [side, Ride.still]

end

end StableCascade.FrameRegistration.Raw

end

end OAI.MathematicalPhysics.NavierStokes
