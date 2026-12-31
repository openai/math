module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.SeparatedPathsAndScalarTransport
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.CycleData.Helix

/-!
# Cycle schedule and transported barriers

The effective operation will use an initial kick pair then a
sequence of drift pairs cycling through axes.

Mask these with cutoffs in superlevel sets of an aperture gear:
kick at highest level; drift levels increasing with round. Thus at any knob location where
a drift pair is active all preceding rounds were fully on,
so its velocity profile matches the current path. The profile
itself need not be adjusted depending on aperture.

During the long sequence of drift steps we propagate transported
barriers, proving both stability and accuracy very locally, under
weak error assumptions at each pair (`Trail`).
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Cycle.CycleData
open scoped FastNormed FastVector

/-! ## Masking and scheduling -/

section

variable (p : CycleData)

/-- Number of drift pairs. -/
def count := 3 * p.rounds

@[scoped trop_rule] theorem count_rule : (p.count : ℝ) = 3 * p.rounds := by
  simp [count]

theorem full : (p.rounds : ℝ) * p.δ = 1 := by pay

theorem portion (m : ℕ) :
    ((min m p.rounds : ℕ) : ℝ) * p.δ ∈ Icc 0 1 := by
  have : ((min m p.rounds : ℕ) : ℝ) ≤ p.rounds := by exact_mod_cast min_le_right _ _
  exact ⟨by pay, by pay⟩

def signal (o : R3) := (p.rounds : ℝ) * p.gear o

def mask (m : ℕ) (o : R3) :=
  Real.smoothTransition (p.signal o - (min m p.rounds : ℕ))

theorem mask_ok (m) : MaskOK p (p.mask m) := by
  have hm : ((min m p.rounds : ℕ) : ℝ) ≤ p.rounds := by exact_mod_cast min_le_right ..
  refine {
    mask := fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    mask_cost := fun k o => ?_
    support := fun o ho => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (p.gear_ok.supp o ho)).trans
        (Nat.cast_nonneg _)))
    plateau := fun o ho => Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, signal]
      pay)
  }
  have h := ((p.gear_ok.cost k o).const_smul (p.rounds : ℝ)).sub
    (JetBoundAt.const ((min m p.rounds : ℕ) : ℝ))
  refine ((jetAt_smoothTransition _).comp' h.smooth ?_).weaken (by pay)
  refine le_trans (jetSeminorm_mono le_rfl le_rfl
    (by pay : p.q⁻¹ ≤ p.L⁻¹ * (p.N ^ᵣ 100)⁻¹)) ?_
  refine (jetSeminorm_shrink (by pay) (by pay)).trans ?_
  pay [hm, h.hle]

def onLevel (m : ℕ) (o : R3) : Time :=
  ⟨p.mask m o ^ 3, by
    obtain ⟨hl, hu⟩ := (p.mask_ok m).mask o
    exact ⟨by pay, by pay⟩⟩

variable {o : R3}

theorem on_plateau (ho : 2 ≤ p.gear o) (m) : (p.onLevel m o : ℝ) = 1 := by
  simp [onLevel, (p.mask_ok m).plateau _ ho]

theorem on_low {m : ℕ} (hm : m ≤ p.rounds) (ho : p.signal o ≤ m) :
    (p.onLevel m o : ℝ) = 0 := by
  simp [onLevel, mask, min_eq_left hm, Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ho)]

theorem on_high {m : ℕ} (hm : m ≤ p.rounds) (ho : (m : ℝ) + 1 ≤ p.signal o) :
    (p.onLevel m o : ℝ) = 1 := by
  simp [onLevel, mask, min_eq_left hm, Real.smoothTransition.one_of_one_le
    (le_sub_comm.mp (le_sub_iff_add_le.mpr ho))]

theorem on_prior {m : ℕ} (hm : m ≤ p.rounds)
    (hon : (p.onLevel m o : ℝ) ≠ 0)
    (n : ℕ) (hn : n < m) : (p.onLevel n o : ℝ) = 1 := by
  refine p.on_high (hn.le.trans hm) ((show (n : ℝ) + 1 ≤ m by exact_mod_cast hn).trans ?_)
  exact le_of_not_ge (fun h => hon (p.on_low hm h))

/-- Time accumulated after the first m rounds. One round is three
jumps (one per axis); total time may vary with aperture. -/
def progress (m : ℕ) (o : R3) : Time :=
  ⟨∑ n ∈ Finset.range (min m p.rounds), (p.onLevel n o : ℝ) * p.δ, by
    refine ⟨Finset.sum_nonneg (fun _ _ => by pay), ?_⟩
    refine (Finset.sum_le_sum (g := fun _ => p.δ) (fun _ _ => by pay)).trans ?_
    simpa using (p.portion m).2⟩

theorem progress_all (ho : ∀ n < p.rounds, (p.onLevel n o : ℝ) = 1) :
    p.progress p.rounds o = 1 := by
  apply Subtype.ext
  simp only [progress, min_self]
  refine (Finset.sum_congr (g := fun _ => p.δ) rfl
    (fun n hn => by rw [ho n (Finset.mem_range.mp hn), one_mul])).trans ?_
  simpa using p.full

def shift (o : R3) := p.progress p.rounds o
def gain (o : R3) := p.onLevel p.rounds o

theorem plateau (ho : 2 ≤ p.gear o) :
    p.shift o = 1 ∧ p.gain o = 1 :=
  ⟨p.progress_all (fun _ _ => p.on_plateau ho _), Subtype.ext (p.on_plateau ho _)⟩

def taper (R : ℝ) : Taper where
  shift x := p.shift (R⁻¹ • x)
  gain x := p.gain (R⁻¹ • x)
  full := { x | 2 ≤ p.gear (R⁻¹ • x) }

theorem valid (R) : (p.taper R).Follows R p.gear where
  shift _ := (p.shift _).property
  gain _ := (p.gain _).property
  either _ := or_iff_not_imp_right.mpr fun h =>
    congrArg Subtype.val (p.progress_all (p.on_prior le_rfl h))
  plateau x hx := by
    obtain ⟨h₁, h₂⟩ := p.plateau (o := R⁻¹ • x) hx
    exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  full _ := id
  shift_on x hx := by
    refine congrArg Subtype.val (p.progress_all fun n hn => p.on_high hn.le ?_)
    exact (show (n : ℝ) + 1 ≤ p.rounds by exact_mod_cast hn).trans (by unfold signal; pay)
  shift_off x hx := by
    simp only [taper, shift, progress, min_self]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [p.on_low (Finset.mem_range.mp hn).le ((mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) hx).trans (Nat.cast_nonneg _)), zero_mul]
  gain_off x hx := p.on_low le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) hx)

def axis (n : ℕ) : Fin 3 := ⟨n % 3, by omega⟩

/-- Times after n drift pairs. -/
def times (o : R3) (n : ℕ) : Times :=
  fun i => p.progress ((n + 2 - i.val) / 3) o

theorem times_zero (o) : p.times o 0 = 0 := by
  funext i
  rw [times, show (0 + 2 - i.val) / 3 = 0 by omega]
  apply Subtype.ext
  simp [progress]

theorem times_end (o) : p.times o p.count = (fun _ => p.shift o) := by
  funext i
  rw [times, count, show (3 * p.rounds + 2 - i.val) / 3 = p.rounds by omega, shift]

def jump (o : R3) (n) (hn : n < p.count) : Jump p where
  r := p.times o n
  r' := p.times o (n + 1)
  k := axis n
  h := (p.onLevel (n / 3) o : ℝ) * p.δ
  bound := ⟨by pay, by pay⟩
  next := by
    unfold count at hn
    have : n / 3 < p.rounds := by omega
    rw [times, times, show (n + 1 + 2 - (axis n).val) / 3 = n / 3 + 1 by simp only [axis]; omega,
      show (n + 2 - (axis n).val) / 3 = n / 3 by simp only [axis]; omega]
    simp [progress, min_eq_left this.le, min_eq_left (show n / 3 + 1 ≤ _ from this),
      Finset.sum_range_succ]
  other i hi := by
    have : i.val ≠ n % 3 := fun he => hi (Fin.ext he)
    have := Nat.mod_add_div n 3
    rw [times, times, show (n + 1 + 2 - i.val) / 3 = (n + 2 - i.val) / 3 by omega]

theorem times_active {n} (hn : n < p.count) (hon : (p.onLevel (n / 3) o : ℝ) ≠ 0) :
    p.times o n (axis n) = p.progress (n / 3) 0 := by
  unfold count at hn
  have hm : n / 3 ≤ p.rounds := by omega
  rw [times, show (n + 2 - (axis n).val) / 3 = n / 3 by simp only [axis]; omega]
  apply Subtype.ext
  simp only [progress, min_eq_left hm]
  exact Finset.sum_congr rfl fun k hk => by
    rw [p.on_prior hm hon k (Finset.mem_range.mp hk), p.on_plateau p.gear_ok.center]

/-! ### The pairs -/

theorem shape_cost {f : ℝ → ℝ} (h : Cost p.H f) : Cost p.shapeMax f :=
  h.mono (by pay) (by pay)

theorem shape_one (i) : ShapeOK p i (fun _ => 1) where
  per _ := rfl
  cost _ _ := (JetBoundAt.const _).weaken (by pay)

def initial : Duo p where
  heat := p.kickHeat
  α := ⟨0, 1, 2, by decide, by decide, by decide,
    (fun x => -p.d.a x), p.d.b, p.d.c,
    ⟨(fun x => congrArg Neg.neg (p.design.a_per x)),
      fun k x => (p.shape_cost p.design.a_cost k x).neg⟩,
    ⟨p.design.b_per, p.shape_cost p.design.b_cost⟩,
    ⟨p.design.c_per, p.shape_cost p.design.c_cost⟩,
    _, p.mask_ok p.rounds⟩
  β := ⟨1, 0, 2, by decide, by decide, by decide,
    (fun _ => 1), (fun _ => 1), (fun _ => 0),
    p.shape_one _, p.shape_one _,
    ⟨(fun _ => rfl), (fun _ _ => JetBoundAt.zero.weaken (by pay))⟩,
    _, p.mask_ok p.rounds⟩
  compat := rfl
  range := ⟨by pay, le_rfl⟩

theorem initial_predict (o) (W) :
    p.initial.predict o W = p.kick (p.gain o) (filterK p.N p.kickHeat W) := by
  have hdir : cross (unitVec 2) (unitVec 1) = -(unitVec 0 : C3) := by
    ext i; fin_cases i <;> simp [cross]
  have h w : p.initial.pot o w = fun x => p.pot (p.gain o) w x • unitVec 0 := by
    funext x
    rw [pot, smul_assoc]
    simp [Duo.pot, initial, Helix.top, Helix.dir, hdir, Helix.coef,
      gain, onLevel, Design.kick, mul_assoc]
  funext x
  rw [Duo.predict, kick, h]
  rfl

def motion (m : ℕ) (x : ℝ) : ℝ :=
  p.δ * p.vel (p.progress m 0) x

theorem shape_motion (m k) : ShapeOK p k (p.motion m) where
  per x := congrArg (p.δ * ·) (stride_per k (p.vel_per (p.progress m 0)) x)
  cost n x :=
    ((((p.vel_cost (p.progress m 0) n x).const_smul p.δ).shrink
      (by pay))).weaken (by pay)

def motionHelix (m : ℕ) (i j k : Fin 3) (h : i ≠ j ∧ j ≠ k ∧ k ≠ i) : Helix p :=
  ⟨i, j, k, h.1, h.2.1, h.2.2, _, _, _, p.shape_one i, p.shape_one j, p.shape_motion m k,
    _, p.mask_ok m⟩

theorem triple (k : Fin 3) : k + 1 ≠ k + 2 ∧ k + 2 ≠ k ∧ k ≠ k + 1 := by
  revert k; decide

/-- Drift pair. -/
def drift (n : ℕ) : Duo p :=
  let k := axis n
  { heat := p.driftHeat
    α := p.motionHelix (n / 3) (k + 1) (k + 2) k (triple k)
    β := p.motionHelix (n / 3) (k + 2) (k + 1) k
      ⟨(triple k).1.symm, (triple k).2.2.symm, (triple k).2.1.symm⟩
    compat := rfl
    range := ⟨le_rfl, by pay⟩ }

private theorem split_cross (k : Fin 3) (v : C3) :
    v (k + 2) • cross (unitVec k) (unitVec (k + 2)) +
      v (k + 1) • cross (unitVec k) (unitVec (k + 1)) = cross (unitVec k) v := by
  have h : v (k + 2) • unitVec (k + 2) + v (k + 1) • unitVec (k + 1) +
      v k • unitVec k = v := by
    refine Eq.trans ?_ (sum_unitVec v)
    rw [Fin.sum_univ_three]
    fin_cases k <;> abel!
  simpa [cross_add_right, cross_smul_right] using congrArg (cross (unitVec k)) h

private theorem drift_pot (o) (n) (hn : n < p.count) (w) :
    (p.drift n).pot o w = fun x =>
      ((p.jump o n hn).h * (p.jump o n hn).speed x) •
      cross (unitVec (p.jump o n hn).k) (w x) := by
  funext x
  simp only [Duo.pot, Helix.top, Helix.dir, Helix.coef, drift, motionHelix, mul_one,
    ← smul_add, split_cross, jump, Jump.speed, motion]
  rw [← mul_assoc]
  by_cases h : (p.onLevel (n / 3) o : ℝ) = 0
  · unfold onLevel at *
    dsimp only at *
    simp [h]
  · rw [p.times_active hn h]
    rfl

private theorem jump_curl (j : Jump p) {w : VF} (hw : Sol w) (x i) :
    (w x + curl (fun z => (j.h * j.speed z) • cross (unitVec j.k) (w z)) x) i =
      (1 - j.h * j.damp i x) • w x i - (j.h * j.speed x) • partialDeriv j.k w x i := by
  have hs : Sm (fun z => j.h * j.speed z) :=
    contDiff_const.mul (sm_axis _ (p.vel_sm _))
  have hd (l) :
      partialDeriv l (fun z => j.h * j.speed z) x =
        if j.k = l then j.h * deriv (p.vel (j.r j.k)) (x j.k) else 0 := by
    change partialDeriv l (fun z => j.h • j.speed z) x = _
    unfold Jump.speed
    rw [partialDeriv_const_smul, pd_axis (p.vel_sm _)]
    split <;> simp
  rw [curl_scalar_axis hs hw.smooth, hw.div]
  by_cases h : i = j.k <;> simp [hd, Jump.damp, h] <;> ring

/-- Drift pair specializes to the near-positive Euler operator, per component. -/
theorem drift_predict (o) (n) (hn : n < p.count) {W} (hw : Sol W) (x i) :
    (p.drift n).predict o W x i =
      (p.jump o n hn).step i (fun z => W z i) x := by
  have h := (p.ker.nice_filt p.d p.driftHeat).sol hw
  change (filterK p.N p.driftHeat W x +
    curl ((p.drift n).pot o (filterK p.N p.driftHeat W)) x) i = _
  rw [drift_pot p o n hn, jump_curl _ _ h, Jump.step, p.ker.filt_proj hw.cont,
    partialDeriv_val _ (dd h.smooth)]

end

/-!
## Local comparison by transported barriers

We control error to an exact transported field by a positive transported
barrier. Both transport componentwise. Allow a tiny fractional increase
of the barrier amplitude in each step; this buys space for consistency,
positivity and pulse errors. The induction uses shrinking neighborhoods.

The trail can represent the calibrated chain, a physical realization
sampled at the drift knots, or a difference chain for high-accuracy
comparison.
-/

variable (p : CycleData)

/-- Local error allowance from desired Z at a step W → W'.
On a large window centered at z; error negligible relative to
a local input max plus floor a. -/
def Slack (z : R3) (a radius : ℝ) (W W' Z : VF) : Prop :=
  ∀ y, ‖y - z‖ ≤ p.L → ∀ {A : ℝ},
    (∀ x, ‖x - y‖ ≤ radius → ‖W x‖ ≤ A) →
    ‖W' y - Z y‖ ≤ p.G ^ᵣ -100 * (A + a)

structure Trail (o z : R3) (a : ℝ) (l u : ℕ) (W : ℕ → VF) : Prop where
  nonneg : 0 ≤ a
  le : l ≤ u
  bound : u ≤ p.count
  sol : ∀ n ∈ Icc l u, Sol (W n)
  step : ∀ n ∈ Ico l u, p.Slack z a p.win (W n) (W (n + 1)) ((p.drift n).run o (W n))

/-- Comparison data: field to transport and base for component barriers. -/
structure Barrier where
  goal : VF
  base : R3 → ℝ
  nonneg (x) : Tropical.Trop.Trigger (base x) (0 ≤ base x)
  goal_sm : Sm goal
  base_sm : Sm base
  goal_jet (x) : CJ 3 goal x (p.G ^ 4 * base x)
  base_jet (x) : CJ 3 base x (p.G ^ 4 * base x)
  comparable {x y} : ‖x - y‖ ≤ p.F ^ᵣ -3 → base x ≤ 4 * base y

attribute [scoped trop_rule] Barrier.nonneg

theorem by_coordinates {x : C3} {A B : ℝ} (h : ∀ i, ‖x i‖ ≤ A) (hB : 3 * A ≤ B) :
    ‖x‖ ≤ B :=
  (norm_le_sum_coord x).trans ((Finset.sum_le_sum (fun i _ => h i)).trans (by simpa))

variable {p}

namespace Barrier

variable (b : Barrier p)

private def weight (s : ℝ) (x : R3) : ℝ := s * b.base x

private def Under (r : Times) (s : ℝ) (x : R3) (v : C3) : Prop :=
  ∀ i, ‖v i - p.moved r b.goal x i‖ ≤ p.move r i (b.weight s) x

theorem goal_bound (r x) :
    ‖p.moved r b.goal x‖ ≤ p.G ^ᵣ 4.1 * b.base (p.pre r x) := by
  refine by_coordinates (A := p.G ^ᵣ 4.01 * b.base (p.pre r x)) ?_ (by pay)
  intro i; rw [moved_coord]
  pay [(b.goal_jet (p.pre r x)).norm_le]

variable {r : Times} {s : ℝ} {v : C3} {x : R3}

private theorem error (hs : 0 ≤ s ∧ s ≤ 4) (h : b.Under r s x v) :
    ‖v - p.moved r b.goal x‖ ≤ p.G ^ᵣ 0.1 * b.base (p.pre r x) := by
  refine by_coordinates (A := p.G ^ᵣ 0.01 * b.base (p.pre r x)) ?_ (by pay)
  intro i
  refine (h i).trans ?_
  rw [move, weight, smul_eq_mul]
  pay

private theorem size (hs : 0 ≤ s ∧ s ≤ 4) (h : b.Under r s x v) :
    ‖v‖ ≤ p.G ^ᵣ 4.2 * b.base (p.pre r x) :=
  norm_via (p.moved r b.goal x) (by pay [b.error hs h, b.goal_bound r x])

private theorem local_compare (j : Jump p) {y} (h : ‖x - y‖ ≤ p.win) :
    b.base (p.pre j.r x) ≤ 4 * b.base (p.pre j.r' y) := by
  obtain ⟨z, rfl⟩ : ∃ z, p.path j.r' z = y := ⟨_, p.path_pre _ _⟩
  rw [pre_path]
  apply b.comparable
  have hp := p.pre_lip j.r x (p.path j.r z)
  rw [pre_path] at hp
  pay [hp, err_link h (j.gap z)]

/-- The single step. The scalar Euler comparison uses only local
information. It lets a smooth barrier and a smooth solution advance by
exact transport, while the field W under the barrier need not have
any derivative bounds. -/
private theorem advance (j : Jump p) {W : VF} (hw : Sm W) {y}
    (hs : 0 ≤ s ∧ s ≤ 4)
    (under : ∀ x, ‖x - y‖ ≤ p.win → b.Under j.r s x (W x))
    (update : ∀ i, ‖v i - j.step i (fun x => W x i) y‖ ≤
      p.G ^ᵣ -50 * b.base (p.pre j.r' y)) :
    b.Under j.r' (s + p.δ) y v := by
  intro i
  let B := b.base (p.pre j.r' y)
  let A := p.G ^ 6 * B
  let f x := W x i
  let g x := b.goal x i
  let w := b.weight s
  have hf : Sm f := sm_coord i hw
  have hg : Sm g := sm_coord i b.goal_sm
  have hwt : Sm w := contDiff_const.mul b.base_sm
  have loc x (hx : ‖x - y‖ ≤ p.G ^ᵣ -29) :
      CJ 3 (p.move j.r i g) x A ∧ CJ 3 (p.move j.r i w) x A := by
    have hh := b.local_compare j (x := x) (y := y) (by pay [hx])
    exact ⟨(p.move_jet j.r i ((b.goal_jet _).coord i)).weaken (by pay [hh]),
      (p.move_jet j.r i ((b.base_jet _).const_smul s)).weaken (by pay [hh, hs])⟩
  have cg := j.consistent i hg (fun z hz => (loc z hz).1)
  have cw := j.consistent i hwt (fun z hz => (loc z hz).2)
  have hdiff : Sm (fun x => f x - p.move j.r i g x) :=
    hf.sub (p.move_sm j.r i hg)
  have comp := j.compare i hdiff (p.move_sm j.r i hwt) (y := y) (A := A) (fun x hx =>
    ⟨under x (by pay [hx]) i, (le_abs_self _).trans (loc x hx).2.norm_le⟩)
  rw [j.step_sub i hf (p.move_sm j.r i hg)] at comp
  change ‖v i - p.move j.r' i g y‖ ≤ _
  have up : ‖v i - j.step i f y‖ ≤ p.G ^ᵣ -50 * B := update i
  rw [Real.norm_eq_abs, abs_le] at cw
  have wg := sub_le_iff_le_add'.mp cw.2
  refine (err_link up (err_link (comp.trans (add_le_add wg le_rfl)) cg)).trans ?_
  have margin : p.G ^ᵣ -50 * B + (p.G ^ᵣ -58 * A + p.G ^ᵣ -100 * A +
      p.G ^ᵣ -58 * A) ≤ p.factor j.r' i y * (p.δ * B) := by unfold A B; pay []
  unfold w
  rw [move, move, weight, weight, smul_eq_mul, smul_eq_mul, add_mul, mul_add]
  linarith only [margin]

private theorem drift (o z) {n} (hn : n < p.count) {W W' : VF} (hw : Sol W)
    {a} (floor : ∀ x, a ≤ b.base x)
    (slack : p.Slack z a p.win W W' ((p.drift n).run o W))
    (hs : 0 ≤ s ∧ s ≤ 4)
    {y} (hy : ‖y - z‖ ≤ p.L)
    (under : ∀ x, ‖x - y‖ ≤ p.win → b.Under (p.times o n) s x (W x)) :
    b.Under (p.times o (n + 1)) (s + p.δ) y (W' y) := by
  let j := p.jump o n hn
  change ∀ x, _ → b.Under j.r s x (W x) at under
  refine b.advance j hw.smooth hs under ?_
  have loc x (hx : ‖x - y‖ ≤ p.win) :
      ‖W x‖ ≤ p.G ^ 5 * b.base (p.pre j.r' y) := by
    pay [b.size hs (under x hx), b.local_compare j hx]
  have h := err_link (slack y hy loc) ((p.drift n).effective o hw loc)
  intro i
  rw [show j = p.jump o n hn from rfl, ← p.drift_predict o n hn hw]
  pay [h, floor (p.pre j.r' y)]

private theorem s_bound {n : ℕ} (hn : n ≤ p.count) :
    1 ≤ 1 + n * p.δ ∧ 1 + n * p.δ ≤ 4 := by
  have : (n : ℝ) ≤ p.count := by exact_mod_cast hn
  exact ⟨le_add_of_nonneg_right (by pay),
    (add_le_add le_rfl (show n * p.δ ≤ 3 by pay)).trans (by norm_num)⟩

/-- Drift error across an arbitrary interval. -/
theorem follow {o z a l u W} (t : p.Trail o z a l u W)
    (floor : ∀ x, a ≤ b.base x)
    (start : ∀ x, ‖x - z‖ ≤ p.L →
      ‖W l x - p.moved (p.times o l) b.goal x‖ ≤
        p.G ^ᵣ -0.1 * b.base (p.pre (p.times o l) x))
    (hx : ‖x - z‖ ≤ p.G) :
    ‖W u x - p.moved (p.times o u) b.goal x‖ ≤
      p.G ^ᵣ 0.1 * b.base (p.pre (p.times o u) x) := by
  have hs n (hn : n ≤ u) : 0 ≤ 1 + n * p.δ ∧ 1 + n * p.δ ≤ 4 := by
    have h := s_bound (hn.trans t.bound)
    exact ⟨zero_le_one.trans h.1, h.2⟩
  suffices h : ∀ n, l ≤ n → n ≤ u → ∀ y, ‖y - z‖ + n ≤ p.L →
      b.Under (p.times o n) (1 + n * p.δ) y (W n y) from
    b.error (hs u le_rfl) (h u t.le le_rfl x
      (by pay [hx, show (u : ℝ) ≤ p.count by exact_mod_cast t.bound]))
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro hu y hy i
    rw [move, weight, smul_eq_mul]
    pay [start y ((le_add_of_nonneg_right (by positivity)).trans hy),
      (s_bound (hu.trans t.bound)).1]
  | succ n hn ih =>
    intro hu y hy
    rw [Nat.cast_succ] at *
    rw [add_mul, one_mul, ← add_assoc]
    have hn' : n ≤ u := le_of_lt hu
    refine b.drift o z (lt_of_lt_of_le hu t.bound) (t.sol n ⟨hn, hn'⟩) floor
      (t.step n ⟨hn, hu⟩) (hs n hn') ((le_add_of_nonneg_right (by positivity)).trans hy) ?_
    intro y' hy'
    apply ih hn'
    linarith only [hy, hy', norm_sub_le_norm_sub_add_norm_sub y' y z,
      show p.win ≤ 1 by pay []]

end Barrier

/-- Local stability. -/
theorem Trail.stable {o z a l u W} (t : p.Trail o z a l u W)
    {m} (start : ∀ x, ‖x - z‖ ≤ p.L → ‖W l x‖ ≤ m)
    {x} (hx : ‖x - z‖ ≤ p.G) :
    ‖W u x‖ ≤ p.G * (m + a) := by
  have hm := (norm_nonneg _).trans (start z (by pay []))
  have ha := t.nonneg
  let b : Barrier p := {
    goal := fun _ => 0
    base := fun _ => p.G ^ᵣ 0.2 * (m + a)
    nonneg := fun _ => by pay
    goal_sm := contDiff_const
    base_sm := contDiff_const
    goal_jet := fun _ => JetBoundAt.zero.weaken (by pay)
    base_jet := fun _ => (JetBoundAt.const _).weaken (by pay)
    comparable := fun _ => by pay
  }
  have hz r x : p.moved r b.goal x = 0 := by
    ext; simp [moved_coord, b]
  have hb x : b.base x = p.G ^ᵣ 0.2 * (m + a) := rfl
  have h := b.follow t (fun _ => by rw [hb]; pay) (fun y hy => by
    rw [hz, hb, sub_zero]; pay [start y hy, ha]) hx
  rw [hz, hb, sub_zero] at h
  pay

end VorticityPreparation.LocalizedVorticity.Cycle.CycleData

end

end OAI.MathematicalPhysics.NavierStokes
