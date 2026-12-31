module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Generator of the early response

For our treatment of ADS via operator transport and
energy, the wave is computed on the full ambient signed-tensor space.
In addition to setting up the generator here, we give a spatial
symmetrization (TT, reflection, real), and verify its exact properties.
It is applied **after** the frequency-truncated evolution, so we do
not need to consider which symmetries the truncation preserves.

We give the wave exactly (through the pre-cone step):

* `pulse`: raw, very loosely frequency truncated.
* `core`: insert a moving cutoff to the desired band
  (operator `Cups.J` with angle test identically 1) and symmetrize.
* `pre`: taper and periodize.

We have the following.

* The `pulse` energy estimates with observables.
* The exact equation across the whole frequency range is now available
  on `core`, `pre`, with error terms from the cutoff (`Setup.evolution`,
  `Setup.equation`); no error from symmetrization.
* The same terms control the energy discrepancy between `pulse` and
  `core` (`Setup.stable`); we don't have to transport any observable
  through symmetrization.

Finally, `Marker` specifies the required estimates on the observables
and the attendant errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Micro RM Ultra Years Lamp Action Set
open RM.MatOp hiding neg_mul mul_zero zero_mul one_mul mul_one
open scoped ComplexConjugate

abbrev Slot := S3.Freq × WaveIx
abbrev Beam := SField WaveIx
abbrev Tool := SOp WaveIx WaveIx

/-! ## Symmetrization -/

/-- Half sum. -/
def middle (x y : Beam) : Beam :=
  (2 : ℝ)⁻¹ • (x + y)

abbrev flip := sreflectWave .wall

def ground (x : Beam) := middle x (scbar x)
def echo (x : Beam) := middle x (flip x)

/-- Enforce the three constraints, after solving. -/
def align (x : Beam) := sprojectTT (echo (ground x))

structure Aligned (x : Beam) : Prop where
  tt : sprojectTT x = x
  wall : flip x = x
  real : scbar x = x

theorem middle_self (x : Beam) : middle x x = x := by
  rw [middle, ← two_smul ℝ, inv_smul_smul₀ (NeZero.ne (2 : ℝ))]

theorem middle_add (x y z w : Beam) :
    middle (x + y) (z + w) = middle x z + middle y w := by
  rw [middle, add_add_add_comm, smul_add]
  rfl

theorem align_add (x y : Beam) : align (x + y) = align x + align y := by
  simp only [align, ground, echo, map_add, middle_add]

theorem align_zero : align 0 = 0 := by
  simp [align, ground, echo, middle_self]

theorem align_sub (x y : Beam) : align (x - y) = align x - align y := by
  rw [eq_sub_iff_add_eq, ← align_add, sub_add_cancel]

theorem Aligned.align {x} (h : Aligned x) : align x = x := by
  rw [Para.align, echo, ground, h.real, middle_self, h.wall, middle_self, h.tt]

theorem bar_rsmul (x : Beam) (r : ℝ) : scbar (r • x) = r • scbar x := by
  rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]

theorem Aligned.smul {x} (h : Aligned x) (r : ℝ) : Aligned (r • x) := by
  constructor
  · rw [LinearMap.map_smul_of_tower, h.tt]
  · rw [LinearMap.map_smul_of_tower, h.wall]
  · rw [bar_rsmul, h.real]

theorem act_middle (T : Tool) (x y : Beam) :
    T (middle x y) = middle (T x) (T y) := by
  simp only [middle, LinearMap.map_smul_of_tower, map_add]

theorem bar_middle (x y : Beam) :
    scbar (middle x y) = middle (scbar x) (scbar y) := by
  simp only [middle, bar_rsmul, map_add]

theorem middle_comm (x y : Beam) : middle x y = middle y x := by
  rw [middle, add_comm]
  rfl

theorem byTime_scbar [Period] [TimeAPI] (f : Signal) :
    byTime (fun t => scbar (f t)) = cbar (byTime f) := by
  funext i
  rw [cbar_apply, ← byTime_sbarOp]
  change fiber i.1.1 (byTime (fun t => scbar (f t))) (i.1.2, i.2) =
    fiber i.1.1 (byTime (fun t => sbarOp (f t))) (i.1.2, Swap.rev i.2)
  simp only [fiber_byTime, scbar_apply]

theorem bar_of_fiber {T : Tool}
    (h : cbarMat (fiberOp (fun _ => T)) = fiberOp (fun _ => T)) :
    scbarMat T = T := by
  apply MatOp.ext
  intro j i
  rw [scbarMat, Signed.bars_get]
  have g := congrArg (fun X => X.get ((0, j.1), j.2) ((0, i.1), i.2)) h
  simp only [cbarMat, Signed.bars_get, fiberOp_get, cbarSigned, ↓reduceIte] at g
  exact g

theorem bar_act [BaseAPI] {T : Tool} (row : T.RowFin)
    (h : scbarMat T = T) (x : Beam) : scbar (T x) = T (scbar x) := by
  calc
    _ = scbarMat T (scbar x) := by
      rw [scbarMat, scbar]
      exact (Signed.bars_ap_bar _ _ fun j => (row.hasSum _ j).summable).symm
    _ = _ := by rw [h]

section
variable [JointAPI]

theorem rowFlip : flip.RowFin := rowFin_sreflectWave _
theorem rowTT : sprojectTT.RowFin := rowFin_jointDegree _

theorem barFlip : scbarMat flip = flip := bar_of_fiber (cbarMat_reflectWave .wall)

theorem barTT : scbarMat sprojectTT = sprojectTT := by
  apply bar_of_fiber
  change cbarMat projectTT = projectTT
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => by split <;> simp

theorem tt_flip : flip ⊚ sprojectTT = sprojectTT ⊚ flip := by
  rw [flip, sprojectTT, sreflectWave_mul_jointDegree]
  exact congrArg (· ⊚ flip) (jointDegree_congr fun _ _ _ _ => by simp only [or_comm])

theorem flip_echo (x : Beam) : flip (echo x) = echo x := by
  rw [echo, act_middle, ← rowFlip.mul_ap, flip, sreflectWave_sq, one_ap, middle_comm]

theorem aligned [BaseAPI] (x : Beam) : Aligned (align x) := by
  rw [align]
  constructor
  · have : sprojectTT ⊚ sprojectTT = sprojectTT := by
      joint_norm
      exact jointDegree_congr fun _ _ _ _ => by split <;> simp
    rw [← rowTT.mul_ap, this]
  · rw [← rowFlip.mul_ap, tt_flip, rowTT.mul_ap, flip_echo]
  · have : scbar (ground x) = ground x := by
      rw [ground, bar_middle, scbar_scbar, middle_comm]
    rw [bar_act rowTT barTT, echo, bar_middle, bar_act rowFlip barFlip, this]

theorem aligned_wave [Period] [TimeAPI] {x : Signal}
    (h : ∀ t, Aligned (x t)) :
    IsTT (byTime x) ∧ reflectWave .wall (byTime x) = byTime x ∧ cbar (byTime x) = byTime x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsTT, projectTT, ← byTime_rowFin rowTT, show (fun t => sprojectTT (x t)) = x from
      funext fun t => (h t).tt]
  · rw [reflectWave, ← byTime_rowFin rowFlip, show (fun t => flip (x t)) = x from
      funext fun t => (h t).wall]
  · rw [← byTime_scbar, show (fun t => scbar (x t)) = x from funext fun t => (h t).real]

end

theorem middle_ball {x y : Beam} {r} (hx : Ball 1 x r) (hy : Ball 1 y r) :
    Ball 1 (middle x y) r := by
  refine ((hx.add hy).rsmul _).mono ?_
  norm_num
  rarith

theorem align_le [JointAPI] {x} (hx : Fits 1 x) : wnorm 1 (align x) ≤ wnorm 1 x := by
  have hbar : Ball 1 (scbar x) (wnorm 1 x) := by
    rw [scbar]
    exact Signed.bar_ball _ (fun _ => rfl) hx.self
  have g := middle_ball hx.self hbar
  have wall : MBd 1 1 flip 1 :=
    mbd_sreflectWave _ zero_le_one fun _ _ _ _ => by simp
  have tt : MBd 1 1 sprojectTT 1 :=
    mbd_jointDegree _ zero_le_one fun _ _ _ _ _ _ => by split <;> simp
  exact ((tt.ap (middle_ball g ((wall.ap g).mono (by simp)))).mono (by simp)).wnorm_le

section
variable {E : Type} [TopologicalSpace E] {T : Set E} {x y : E → Beam}

theorem columns_const {I J : Type} {A : MatOp I J} (h : A.ColFin) :
    Columns T (fun _ => A) :=
  fun i => ⟨continuousOn_const, _, h i, fun _ _ _ hj => not_not.mp hj⟩

theorem Narrow.fixed {I J : Type} {v : E → Arr I} (hv : Narrow T v)
    {A : MatOp I J} (h : A.ColFin) : Narrow T (fun t => A (v t)) :=
  (columns_const h).act hv

theorem Narrow.bar (hx : Narrow T x) : Narrow T (fun t => scbar (x t)) := by
  constructor
  · rw [continuousOn_pi]
    intro i
    simp only [scbar_apply, sbarOp_apply]
    exact continuousOn_const.mul (hx.component _).star
  · obtain ⟨s, hs, f⟩ := hx.support
    refine ⟨_, hs.image scbarSigned.idx, fun t ht i hi => ?_⟩
    rw [scbar, Signed.bar_apply, f t ht _ (fun h => hi ⟨_, h, Signed.idx_idx ..⟩),
        map_zero]
    simp

theorem Narrow.middle (hx : Narrow T x) (hy : Narrow T y) :
    Narrow T (fun t => middle (x t) (y t)) :=
  (hx.add hy).rsmul continuousOn_const

theorem Narrow.ground (hx : Narrow T x) : Narrow T (fun t => ground (x t)) :=
  hx.middle hx.bar

variable [JointAPI]

theorem Narrow.echo (hx : Narrow T x) : Narrow T (fun t => echo (x t)) :=
  hx.middle (hx.fixed (colFin_sreflectWave _))

theorem Narrow.align (hx : Narrow T x) : Narrow T (fun t => align (x t)) :=
  hx.ground.echo.fixed (colFin_jointDegree _)

end

theorem deriv_middle {T} {x x' y y' : Signal} (hx : PathDerivOn T x x')
    (hy : PathDerivOn T y y') :
    PathDerivOn T (fun t => middle (x t) (y t)) (fun t => middle (x' t) (y' t)) :=
  fun i t ht => (hx.add hy i t ht).const_smul _

theorem deriv_align [JointAPI] {T} {x y : Signal} (hd : PathDerivOn T x y)
    (hx : Narrow T x) (hy : Narrow T y) :
    PathDerivOn T (fun t => align (x t)) (fun t => align (y t)) := by
  have bar : PathDerivOn T (fun t => scbar (x t)) (fun t => scbar (y t)) := by
    intro i t ht
    simp only [scbar_apply, sbarOp_apply]
    exact (deriv_conj (hd _ t ht)).const_mul _
  have g : PathDerivOn T (fun t => ground (x t)) (fun t => ground (y t)) :=
    deriv_middle hd bar
  exact hx.ground.echo.const_act_deriv _
    (deriv_middle g (hx.ground.const_act_deriv _ g (fun _ => hy.ground.fin)))
    (fun _ => hy.ground.echo.fin)

/-! ### Spectral widening -/

theorem entry_of_seen {I J : Type} {A : MatOp I J} {x : Arr I} {j}
    (h : A x j ≠ 0) : ∃ i, A.get j i ≠ 0 ∧ x i ≠ 0 := by
  by_contra! e
  apply h
  apply A.produces
  refine hasSum_zero.congr_fun fun i => ?_
  by_cases hi : A.get j i = 0
  · simp [hi]
  · simp [e i hi]

theorem middle_seen {x y : Beam} {i} (h : middle x y i ≠ 0) :
    x i ≠ 0 ∨ y i ≠ 0 := by
  by_contra! e
  exact h (by simp [middle, e.1, e.2])

theorem ground_seen {x : Beam} {j} (h : ground x j ≠ 0) :
    ∃ i, x i ≠ 0 ∧ slam i.1 = slam j.1 := by
  rcases middle_seen h with h | h
  · exact ⟨j, h, rfl⟩
  rw [scbar_apply, sbarOp_apply] at h
  exact ⟨(sbarIdx j.1, Swap.rev j.2), fun hh => h (by simp [hh]), rfl⟩

theorem echo_seen [JointAPI] {x : Beam} {j} (h : echo x j ≠ 0) :
    ∃ i, x i ≠ 0 ∧ |slam j.1 - slam i.1| ≤ 4 := by
  rcases middle_seen h with h | h
  · exact ⟨j, h, by simp⟩
  obtain ⟨i, e, hi⟩ := entry_of_seen h
  refine ⟨i, hi, ?_⟩
  obtain ⟨h₁, h₂, _⟩ := (sreflectWave_support _ e).2
  unfold slam
  rw [add_sub_add_right_eq_sub, abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add'] <;> assumption_mod_cast

theorem align_seen [JointAPI] {x : Beam} {j} (h : align x j ≠ 0) :
    ∃ i, x i ≠ 0 ∧ |slam j.1 - slam i.1| ≤ 4 := by
  obtain ⟨m, e, f⟩ := entry_of_seen h
  obtain ⟨k, f, hb⟩ := echo_seen f
  obtain ⟨i, hi, eq⟩ := ground_seen f
  refine ⟨i, hi, ?_⟩
  rw [eq, slam, (jointDegree_support _ e).2.1]
  exact hb

/-! ## The signed time derivative

`turn` is the factor taking our equation to an ordinary evolution.
Indeed, the principal time derivative `senseTau` means
`(-turn) ∂t`. -/

def twist (s : Sense) : ℂ := -Complex.I * s.val

def turn : Tool := diag fun i => twist i.2.1

def cturn : COp WaveIx WaveIx := fiberOp fun _ => turn

theorem twist_conj (s : Sense) : conj (twist s) = -twist s := by simp [twist]

theorem twist_real (s : Sense) : conj (twist (-s)) = twist s := by simp [twist]

theorem twist_norm (s : Sense) : ‖twist s‖ = 1 := by simp [twist]

theorem twist_twice (s : Sense) : twist s * twist s = -1 := by
  cases s <;> simp [twist, Sense.val]

theorem turn_at (x : Beam) (i) : turn x i = twist i.2.1 * x i := diag_ap ..

theorem turn_twice (x : Beam) : turn (turn x) = -x := by
  funext i
  rw [turn_at, turn_at, ← mul_assoc, twist_twice, neg_one_mul]; rfl

theorem cturn_diag : cturn = diag (fun i => twist i.2.1) := fiberOp_diag _

theorem cturn_at (x : Wave) (i) : cturn x i = twist i.2.1 * x i := by rw [cturn_diag, diag_ap]

theorem cturn_twice (x : Wave) : cturn (cturn x) = -x := by
  funext i
  rw [cturn_at, cturn_at, ← mul_assoc, twist_twice, neg_one_mul]; rfl

theorem turn_norm (x : Beam) : wnorm 1 (turn x) = wnorm 1 x := by
  refine wnorm_eq fun r => ⟨fun h => h.of_le ?_, fun h => h.of_le ?_⟩ <;> simp [turn_at, twist_norm]

theorem turn_dag : turn† = -turn := by
  apply MatOp.ext
  intro j i
  rw [neg_get, turn, dag_diag, diag_get, diag_get, Pi.star_apply, Complex.star_def,
    twist_conj, neg_mul]

theorem turn_local [TimeAPI] [Period] : LocalTime cturn (fun _ => turn) :=
  .const (.diag _) (.diag _)

theorem to_sense [JointAPI] [Period] (x : Wave) :
    senseTau x = -cturn (frameOp 0 x) := by
  funext i
  rw [Pi.neg_apply, cturn_at, frameOp_zero_apply, ← mul_assoc,
    senseTau, csp_eq, cjoint_right (fun s k _ => s.val * tau k), diag_ap, ←neg_mul]
  congr 1
  rw [twist]
  calc
    _ = -(Complex.I * Complex.I) * ((i.2.1.val : ℂ) * tau i.1.1) := by simp
    _ = _ := by ring

/-- Diagonal in sense. -/
def Split (T : Tool) : Prop := ∀ j i, T.get j i ≠ 0 → j.2.1 = i.2.1

namespace Split

variable {T U : Tool}

theorem comm (h : Split T) : T ⊚ turn = turn ⊚ T := by
  apply MatOp.ext
  intro j i
  rw [turn, diag_mul_get, mul_diag_get]
  by_cases e : T.get j i = 0
  · simp [e]
  rw [h j i e, mul_comm]

theorem commute (h : Split T) (x : Beam) : T (turn x) = turn (T x) := by
  rw [turn, ← mul_diag_ap, ←turn, h.comm]
  exact diag_mul_ap ..

theorem sub (h : Split T) (g : Split U) : Split (T - U) := by
  intro j i
  rw [sub_get]
  contrapose!
  exact fun e => sub_eq_zero.mpr ((not_imp_comm.mp (h j i) e).trans
    (not_imp_comm.mp (g j i) e).symm)

theorem tt [JointAPI] : Split sprojectTT := fun _ _ h => (jointDegree_support _ h).1
theorem wall [JointAPI] : Split flip := fun _ _ h => (sreflectWave_support _ h).1
end Split

def Buddy (T : Tool) : Prop := ∀ x, align (T x) = T (align x)

theorem Buddy.sub {T U} (h : Buddy T) (g : Buddy U) : Buddy (T - U) := by
  intro x
  rw [sub_ap, align_sub, h, g, sub_ap]

theorem Buddy.mul {T U} (h : Buddy T) (g : Buddy U) (hr : T.RowFin) : Buddy (T ⊚ U) := by
  intro x
  rw [hr.mul_ap, h, g, hr.mul_ap]

theorem buddy [JointAPI] [BaseAPI] {T : Tool} (row : T.RowFin)
    (tt : T ⊚ sprojectTT = sprojectTT ⊚ T)
    (wall : T ⊚ flip = flip ⊚ T) (bar : scbarMat T = T) :
    Buddy T := by
  intro x
  simp only [align, echo, ground, bar_act row bar]
  rw [← row.mul_ap, tt, rowTT.mul_ap, act_middle T, ← row.mul_ap, wall,
    rowFlip.mul_ap, act_middle T]

theorem buddy_turn [JointAPI] [BaseAPI] : Buddy turn := by
  apply buddy (T := turn) (.diag _) Split.tt.comm.symm Split.wall.comm.symm
  rw [turn, scbarMat, Signed.bars_diag]
  exact congrArg diag (funext fun _ => twist_real _)

/-- Spatial generator dictated by a spatial potential `H-B-V`. -/
def motor (K : Tool) := turn ⊚ K

theorem motor_skew {K : Tool} (sp : Split K) (sa : K† = K) :
    (motor K)† = -motor K := by
  rw [motor, dag_mul, sa, turn_dag, MatOp.mul_neg, sp.comm]

/-- Conditions for using the motor.
Apply to each part of the potential. -/
structure Sound [Period] (L : COp WaveIx WaveIx) (K : ℝ → Tool) : Prop where
  localTime : LocalTime L K
  split (t) : Split (K t)
  dag (t) : (K t)† = K t
  buddy (t) : Buddy (K t)

section
variable [Period] [TimeAPI] {L M : COp WaveIx WaveIx} {K R : ℝ → Tool}

theorem Sound.sub (h : Sound L K) (g : Sound M R) : Sound (L - M) (fun t => K t - R t) :=
  ⟨h.localTime.sub g.localTime, fun t => (h.split t).sub (g.split t),
    fun t => by rw [dag_sub, h.dag, g.dag], fun t => (h.buddy t).sub (g.buddy t)⟩

theorem exact_sound [JointAPI] [BaseAPI] (h : Harness.Exact L K) : Sound L K :=
  ⟨h.localTime, fun t _ _ e => (h.snarrow t e).1, h.sdag, fun t =>
    buddy (h.localTime.slice_rowFin t) (h.stt t) (h.sreflect _ t) (h.sbar t)⟩

end

/-! ### Turning a path -/

def wind (x : Signal) (t : ℝ) := turn (x t)

def unwind (x : Signal) := wind (wind (wind x))

theorem wind_zero : wind 0 = 0 := funext fun _ => map_zero _

theorem wind_sub (x y : Signal) : wind (x - y) = wind x - wind y :=
  funext fun _ => map_sub ..

theorem unwind_neg (x : Signal) : unwind x = -wind x :=
  funext fun _ => turn_twice _

theorem wind_bulk (T) (x : Signal) : bulk T (wind x) = bulk T x := by
  simp only [bulk, wind, turn_norm]

theorem wind_mass (T) (x : Signal) : mass T (wind x) = mass T x := by
  simp only [mass, wind, turn_norm]

theorem wind_span (x : Signal) : spanSize (wind x) = spanSize x := by
  simp only [spanSize, wind, turn_norm]

theorem Burst.wind {x : Signal} (h : Burst x) : Burst (wind x) :=
  ⟨h.toNarrow.fixed (.diag _), fun _ ht => by rw [Para.wind, h.short _ ht, map_zero]⟩

section
variable [Request] [Design] [Moment]

theorem wind_loop [TimeAPI] (x : Signal) : cturn (loop x) = loop (wind x) :=
  (byTime_rowFin (.diag _) _).symm

theorem unwind_loop [TimeAPI] (x : Signal) : -cturn (loop x) = loop (unwind x) := by
  rw [unwind, ← wind_loop, ← wind_loop, ← wind_loop, cturn_twice]

variable [Tempo]

theorem Early.wind {x} (h : Early x) : Early (wind x) :=
  h.act (columns_const (.diag _))

theorem Early.unwind {x} (h : Early x) : Early (unwind x) :=
  h.wind.wind.wind

end

/-! ## The generator on self-adjoint phase input -/

open Action.Harness (sliceLower opLower Lower)

section

variable [Kit] [Lower] [Press]

def forceOp [UIdx] (v : Veil) (t : ℝ) : Tool :=
  sliceH t - sliceLower t - v.space t

def cforceOp [UIdx] (v : Veil) : COp WaveIx WaveIx :=
  opH - opLower - v.op

/-- Generator for the spatial evolution. -/
def gen [UIdx] (v : Veil) (t : ℝ) : Tool :=
  motor (forceOp v t)

def cgen [UIdx] (v : Veil) : COp WaveIx WaveIx :=
  cturn ⊚ cforceOp v

variable [Request] [Design] [Scene]

section
variable [UIdx]

structure Powered (v : Veil) : Prop where
  total : Sound (cforceOp v) (forceOp v)
  part : Sound v.op v.space

namespace Powered

variable {v : Veil} (h : Powered v)
include h

theorem buddy [JointAPI] [BaseAPI] (t) : Buddy (gen v t) :=
  buddy_turn.mul (h.total.buddy t) (.diag _)

theorem localTime [TimeAPI] : LocalTime (cgen v) (gen v) :=
  turn_local.mul h.total.localTime

theorem cell [TimeAPI] {s} (hs : s.Finite) {T} (ht : Window T) : Cell T s (gen v) :=
  ⟨ht, hs, (fun t => motor_skew (h.total.split t) (h.total.dag t)), loc_columns h.localTime⟩

variable [Pace] [JointAPI] [TimeAPI]

/-- Exact equation of the pre-cone wave: an evolution with error
`e` (on the interval) gives an equation relative to the path derivative
on the cylinder. -/
theorem equation (w : Wrap) {x φ e : Signal}
    (hx : Start x) (hf : Burst φ) (he : Start e)
    (hd : PathDerivOn hours x (tested (gen v) x + wind φ + e)) :
    let z := loop (fade x)
    opPath z + v.op z =
        loop φ + loop (unwind (tip x)) + loop (unwind (fade e)) - opLower z ∧
      Fits (full 1) z := by
  obtain ⟨hz, hfit⟩ := w.periodize h.localTime hx hf.wind he hd
  refine ⟨?_, hfit⟩
  have cgear (z : Wave) : cturn (cgen v z) = -(opH z - opLower z - v.op z) := by
    have row : cturn.RowFin := by rw [cturn_diag]; exact .diag _
    rw [cgen, row.mul_ap, cturn_twice, cforceOp, sub_ap, sub_ap]
  rw [opPath, sub_ap, to_sense, hz, map_add, map_add, map_add, cgear,
    ← wind_loop φ, cturn_twice, ← unwind_loop, ← unwind_loop]
  abel

end Powered
end
end

/-! ## The pre-cone wave

Here is the spatial part of the recipe, through the periodization.
We verify exact properties at classical indices, given the corresponding
properties of the inputs. Estimates will follow in later files. -/

section
variable [Request] [Design]

/-- Large truncation. -/
def arena [Moment] : Set Slot :=
  {i | slam i.1 ≤ m⁻¹ ^ 2}

variable [Scene]

section
variable [Kit] [Lower] [Press] [UIdx]

/-- Spatial response. -/
def pulse (v : Veil) (φ : Signal) : Signal :=
  answer arena (gen v) (wind φ)

variable [WGeo.Yard] [Cups]

/-- Our response after forcing the constraints.
It is important to do this on roomier frequency support,
to avoid the cutoff in the equation. -/
def core (hot : Bool) (v : Veil) (φ : Signal) (t : ℝ) : Beam :=
  align (Cups.J hot 1 t (pulse v φ t))

/-- Tapered and periodized. -/
def pre [Pace] (hot : Bool) (v : Veil) (φ : Signal) : Wave :=
  loop (fade (core hot v φ))

omit [WGeo.Yard] [Cups] in
theorem pulse_zero (v : Veil) : pulse v 0 = 0 := by
  rw [pulse, wind_zero, answer, ignite_zero]

theorem core_zero (hot : Bool) (v : Veil) : core hot v 0 = 0 := by
  funext t
  rw [core, pulse_zero, Pi.zero_apply, map_zero, align_zero]

theorem pre_zero [Pace] (hot : Bool) (v : Veil) : pre hot v 0 = 0 := by
  rw [pre, core_zero, fade_zero, loop_zero]

end

section
variable [UIdx]

theorem arena_finite [BaseAPI] : arena.Finite := finite_spat_le _

variable [Pace] {hot : Bool} {X : ℝ → Tool}

theorem BandRoom.inside (r : BandRoom hot) {i : Slot} (hi : slam i.1 ∈ Lamp.band hot) :
    i ∈ arena := by
  rw [band_eq] at hi
  exact hi.2.trans ((show Para.hi hot ≤ 100 * Para.hi hot by rarith [r.low.trans hi.1,
    hi.2]).trans r.high)

theorem BandRoom.in_track (r : BandRoom hot) {t} (ht : t ∈ hours)
    {i : Slot} (hi : slam i.1 ∈ Cups.track hot (10 ^ 6) t) :
    i ∈ arena :=
  r.inside (r.shift ht hi (by simp))

theorem rim_columns [BaseAPI] (r : BandRoom hot) (h : Cups.Rim hot X) :
    Columns hours X := by
  intro i
  refine ⟨continuousOn_pi.mpr fun j => h.continuous j i,
    _, arena_finite, fun t ht j hj => ?_⟩
  by_contra! e
  exact hj (r.in_track ht (h.support t ht j i e).1)

theorem tested_wind (h : Cups.Rim hot X) {x : Signal} (hx : Early x) :
    tested X (wind x) = wind (tested X x) := by
  funext t
  by_cases ht : t ∈ hours
  · exact Split.commute (fun j i e => (h.support t ht j i e).2.2.2.2) _
  simp [tested, wind, hx.vanishes ht]

end

variable [Pace] [Kit] [Lower] [Press] [WGeo.Yard] [Cups]

section
variable [UIdx]

structure Shop : Prop where
  wrap : Wrap
  room (hot) : BandRoom hot
  test (hot) : Cups.Rim hot (Cups.J hot 1)
  path : Harness.Exact opH sliceH
  lower : Harness.Exact opLower sliceLower

namespace Shop

variable (r : Shop) {hot : Bool} {v : Veil} {φ : Signal}
include r

section
variable [JointAPI]

theorem seen {t} (ht : t ∈ hours) {i} (hi : core hot v φ t i ≠ 0) :
    ∃ p ∈ Cups.track hot (10 ^ 6) t, |slam i.1 - p| ≤ 4 := by
  obtain ⟨j, hj, b⟩ := align_seen hi
  obtain ⟨k, e, _⟩ := entry_of_seen hj
  exact ⟨_, ((r.test hot).support t ht _ _ e).1, b⟩

theorem in_band {t} (ht : t ∈ hours) {i} (hi : core hot v φ t i ≠ 0) :
    slam i.1 ∈ Lamp.band hot := by
  obtain ⟨_, hp, b⟩ := r.seen ht hi
  exact (r.room hot).shift ht hp (b.trans (by norm_num))

theorem spectrum {i} (hi : pre hot v φ i ≠ 0) : slam i.1.2 ∈ Lamp.band hot := by
  by_contra e
  apply hi
  rw [pre]
  apply loop_miss
  intro t
  have e : core hot v φ (clip t) (i.1.2, i.2) = 0 := by
    by_contra! f
    exact e (r.in_band (r.wrap.clip_mem _) f)
  rw [fade, Pi.smul_apply, e, smul_zero]

omit r in
theorem pre_aligned [BaseAPI] [TimeAPI] (hot : Bool) (v : Veil) (φ : Signal) :
    IsTT (pre hot v φ) ∧ reflectWave .wall (pre hot v φ) = pre hot v φ ∧
      cbar (pre hot v φ) = pre hot v φ :=
  aligned_wave fun _ => (aligned _).smul _

end

/-! ### Parameter continuity -/

variable [TimeAPI] {E : Type} [TopologicalSpace E]

theorem continuous_gen {v : E → Veil}
    (hv : ∀ j i, Continuous (fun z : E × ℝ => ((v z.1).space z.2).get j i))
    (j i) : Continuous (fun z : E × ℝ => (gen (v z.1) z.2).get j i) := by
  simp only [gen, motor, forceOp, turn, diag_mul_get, sub_get]
  exact continuous_const.mul ((((r.path.localTime.contDiff _ _).continuous.comp
    continuous_snd).sub ((r.lower.localTime.contDiff _ _).continuous.comp
    continuous_snd)).sub (hv _ _))

variable [JointAPI] [BaseAPI]

omit r [Kit] [Lower] [Press] [WGeo.Yard] [Cups] [JointAPI] [BaseAPI] in
theorem loop_fade_joint (w : Wrap) {x : E → Signal}
    (hx : Narrow (Prod.snd ⁻¹' hours) (fun z : E × ℝ => x z.1 z.2))
    (hz : ∀ u, x u 0 = 0) :
    Continuous (fun u => loop (fade (x u))) := by
  apply w.loop_cont
  · exact (taper_smooth.continuous.comp continuous_snd).smul
      (hx.continuousOn.comp_continuous (continuous_fst.prodMk (clip_cont.comp continuous_snd))
        (fun _ => w.clip_mem _))
  · intro u
    exact w.early_fade (hx.comp ((continuous_const (y := u)).prodMk continuous_id).continuousOn
      (fun _ h => h)) (hz _)

theorem continuous {v : E → Veil} {φ : E → Signal}
    (hv : ∀ j i, Continuous (fun z : E × ℝ => ((v z.1).space z.2).get j i))
    (hf : ∀ i, Continuous (fun z : E × ℝ => φ z.1 z.2 i))
    (hot) : Continuous (fun u => pre hot (v u) (φ u)) := by
  have hw : Continuous (fun z : E × ℝ => wind (φ z.1) z.2) := by
    apply continuous_pi
    intro i
    simp only [wind, turn_at]
    exact continuous_const.mul (hf i)
  have g := r.continuous_gen hv
  have p : Narrow univ (fun z : E × ℝ => pulse (v z.1) (φ z.1) z.2) :=
    narrow_ignite_skew arena_finite (A := fun u => gen (v u)) (f := fun u => wind (φ u)) g hw
  have z (u) : pulse (v u) (φ u) 0 = 0 := by
    rw [pulse, answer]
    refine (circuit_ignite arena_finite ?_ ?_).zero
    swap
    · exact hw.comp ((continuous_const (y := u)).prodMk continuous_id)
    intro j i
    have f j i := (g j i).comp ((continuous_const (y := u)).prodMk continuous_id)
    simp only [skew, smul_get, sub_get, dag_get]
    exact continuous_const.mul ((f j i).sub (f i j).star)
  have x : Narrow (Prod.snd ⁻¹' hours)
      (fun z : E × ℝ => core hot (v z.1) (φ z.1) z.2) :=
    (((rim_columns (r.room hot) (r.test hot)).comp continuous_snd.continuousOn
      (fun _ h => h)).act (p.mono (subset_univ _))).align
  refine loop_fade_joint (x := fun u => core hot (v u) (φ u)) r.wrap x ?_
  intro u
  rw [core, z, map_zero, align_zero]

end Shop
end
end

/-! ## The eventual shop and motor -/

section

theorem slice_real [Period] [TimeAPI] {X : COp WaveIx WaveIx} {K}
    (g : LocalTime X K) (h : cbarMat X = X) (t) : scbarMat (K t) = K t := by
  apply MatOp.ext
  intro j i
  rw [scbarMat_get]
  apply HasSum.unique (g.bar.hasSum t _ _)
  refine (g.hasSum t j i).congr_fun fun k => ?_
  rw [fiberBlock_get, fiberBlock_get, ← cbarMat_get _ ((k, _), _) ((0, _), _), h]

variable [Request] [Design] [Scene]

open scoped Years.TimePrice

theorem spice_one [Sparse] : Optic.Spice angleRate 1 := by
  refine ⟨.of_forall (fun _ => contDiff_const), fun k => ?_⟩
  cases k with
  | zero =>
    have h : Ev (1 ≤ N ^ angleRate) := by unfold angleRate; price []
    exact h.mono fun e _ _ => by simpa using e
  | succ k =>
    refine .of_forall (fun _ _ => ?_)
    change ‖iteratedFDeriv ℝ _ (fun _ : V 3 => (1 : ℝ)) _‖ ≤ _
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact Real.rpow_nonneg N_pos.le _

variable [Kit] [Lower] [Stage] [Harness.Path] [Harness.Precise]

theorem shop [Pace] [WGeo.Yard] [Cups] [Sparse] [Timing] [CupsAPI] : Ev Shop := by
  filter_upwards [wrap, bandRoom true, bandRoom false,
    (CupsAPI.j true 1 spice_one).rim, (CupsAPI.j false 1 spice_one).rim,
    Harness.Path.tension.regular, Harness.Precise.regular]
    with i hw rt rf jt jf hp hl
  refine ⟨hw, ?_, ?_, hp, hl⟩
  · rintro (_|_) <;> assumption
  · rintro (_|_) <;> assumption

theorem powered [Press] [PressAPI] [JointAPI] [TimeAPI] [BaseAPI]
    {v : Hy Veil} (h : Veil.Scalar v)
    (hw : Ev (reflectWave .wall ⊚ v.op = v.op ⊚ reflectWave .wall)) :
    Ev (Powered v) := by
  filter_upwards [PressAPI.rules, PressAPI.selfAdjoint_space h, PressAPI.real h,
    hw, Harness.Path.tension.regular, Harness.Precise.regular] with i r d b w p l
  suffices s : Sound v.op v.space from ⟨((exact_sound p).sub (exact_sound l)).sub s, s⟩
  have loc := r.localTime v
  refine ⟨loc, fun t j k e => ?_, d, fun t => ?_⟩
  · obtain ⟨_, _, s⟩ := r.veil_space v t e
    exact s.sense
  · have wall : LocalTime (reflectWave .wall) (fun _ => flip) :=
      .const rowFlip (colFin_sreflectWave _)
    exact buddy (loc.slice_rowFin t) (r.tt_space v t).symm
      (((loc.mul wall).iff_eq (wall.mul loc)).mp w.symm t) (slice_real loc b t)

end

/-! ## Observable estimates and equation at a single index -/

variable [Request] [Design] [Scene] [Pace] [Kit] [Lower] [Press] [WGeo.Yard] [Cups]

section
variable [UIdx]

/-- Commutation error tested on the pulse. -/
def debt (v : Veil) (φ : Signal) (X Y : ℝ → Tool) : Signal :=
  tested (defect (gen v) X Y) (pulse v φ)

/-- Capture error on the source. -/
def miss (hot : Bool) (φ : Signal) :=
  wind (tested (Cups.J hot 1) φ - φ)

/-- Interior error of the line evolution, using derivative observable `Y`. -/
def drift (hot : Bool) (v : Veil) (φ : Signal) (Y : ℝ → Tool) : Signal :=
  fun t => align ((miss hot φ + debt v φ (Cups.J hot 1) Y) t)

/-- Taper error. -/
def broke (hot : Bool) (v : Veil) (φ : Signal) : Signal :=
  unwind (tip (core hot v φ))

/-- Evolution error after reverting the turn. -/
def arrears (hot : Bool) (v : Veil) (φ : Signal) (Y : ℝ → Tool) :=
  unwind (fade (drift hot v φ Y))

structure Setup (hot : Bool) (v : Veil) (φ : Signal) : Prop where
  shop : Shop
  power : Powered v
  source : Source hot φ

namespace Setup

variable {hot : Bool} {v : Veil} {φ : Signal} {X Y : ℝ → Tool} (h : Setup hot v φ)
include h

theorem wrap : Wrap := h.shop.wrap

theorem start {t} (ht : t ≤ N ^ (-Optic.tau)) : φ t = 0 := by
  have b : EqOn φ (fun _ => 0) (Iio (N ^ (-Optic.tau))) :=
    fun _ ht => by by_contra! e; exact ht.not_ge (h.source.supp e).1
  exact b.closure (continuous_pi h.source.cont) continuous_const (by rw [closure_Iio]; exact ht)

variable [BaseAPI]

theorem burst : Burst φ := by
  refine ⟨⟨(continuous_pi h.source.cont).continuousOn, _, finite_spat_le (Optic.weHigh hot),
    fun t _ i f => by by_contra! e; exact f (h.source.band t i e).2⟩, ?_⟩
  intro t ht
  by_contra! e
  obtain ⟨l, r⟩ := h.source.supp e
  exact ht ⟨(Real.rpow_nonneg N_pos.le _).trans l, r.trans (by norm_num)⟩

theorem tested_burst (r : Cups.Rim hot X) : Burst (tested X φ) :=
  h.burst.act ((rim_columns (h.shop.room hot) r).mono h.wrap.window.start)

theorem miss_burst : Burst (miss hot φ) :=
  ((h.tested_burst (h.shop.test hot)).sub h.burst).wind

theorem turned (r : Cups.Rim hot X) : tested X (wind φ) = wind (tested X φ) :=
  tested_wind r (h.wrap.burst h.burst)

variable [TimeAPI]

theorem cell : Cell hours arena (gen v) := h.power.cell arena_finite h.wrap.window

theorem all_times : Circuit univ arena (gen v) (wind φ) (pulse v φ) := h.cell.circuit h.burst.wind

theorem local_eqn : Circuit hours arena (gen v) (wind φ) (pulse v φ) :=
  h.cell.local_circuit h.burst.wind

theorem young : Start (pulse v φ) := ⟨h.local_eqn.narrow, h.all_times.zero⟩

theorem debt_young (p : Probe hours arena X Y) : Start (debt v φ X Y) :=
  h.young.act (h.cell.defect_columns p)

theorem starts (t) (ht : t ≤ N ^ (-Optic.tau)) : pulse v φ t = 0 := by
  apply h.all_times.zero_through (fun t _ => h.cell.anti t) (subset_univ _)
  intro r e
  rw [wind, h.start (e.2.trans (max_le (Real.rpow_nonneg N_pos.le _) ht)), map_zero]

theorem finite (t i) (hi : m⁻¹ ^ 2 < slam i.1) : pulse v φ t i = 0 :=
  h.all_times.support t trivial i hi.not_ge

theorem bounded (t) : wnorm 1 (pulse v φ t) ≤ spanSize φ / 2 := by
  rw [← wind_span]
  exact h.cell.bound h.burst.wind _

variable {t : ℝ}

theorem test (r : Cups.Rim hot X) (p : Probe hours arena X Y) (ht : t ∈ hours) :
    wnorm 1 (X t (pulse v φ t)) ≤
      spanSize (tested X φ) / 2 + mass hours (debt v φ X Y) := by
  rw [← wind_span, ← h.turned r]
  exact h.cell.test_bound h.local_eqn h.burst.wind p ht

theorem energy (r : Cups.Rim hot X) (p : Probe hours arena X Y) (ht : t ∈ hours) :
    |wnorm 1 (pulse v (tested X φ) t) ^ 2 - wnorm 1 (X t (pulse v φ t)) ^ 2| ≤
      (spanSize (tested X φ) + mass hours (debt v φ X Y)) * mass hours (debt v φ X Y) := by
  rw [pulse, ← wind_span, ← h.turned r]
  exact h.cell.test_energy h.local_eqn h.burst.wind p ht

theorem caught (p : Probe hours arena (Cups.J hot 1) Y) (ht : t ∈ hours) :
    wnorm 1 (Cups.J hot 1 t (pulse v φ t) - pulse v φ t) ≤
      spanSize (miss hot φ) / 2 + mass hours (debt v φ (Cups.J hot 1) Y) := by
  rw [miss, wind_sub, ← h.turned (h.shop.test hot)]
  exact h.cell.capture h.local_eqn h.burst.wind p ht

/-- Get the exact bin laws from testing and a smallness premise. -/
theorem ember [Lamp] (eq : hot = true) (f : Bool → V 3 → ℝ)
    (recipe : ∀ ψ, raw true v ψ = pulse v ψ)
    (r : Cups.Rim true (Cups.Y true f)) (p : Probe hours arena (Cups.Y true f) Y)
    (ok : (spanSize (weighed f φ) + mass hours (debt v φ (Cups.Y true f) Y)) *
      mass hours (debt v φ (Cups.Y true f) Y) ≤ error true) :
    EmberLaw v φ f := by
  subst hot
  have b : Burst (wind (weighed f φ)) := (h.tested_burst r).wind
  have c : Circuit univ arena (gen v) (wind (weighed f φ)) (pulse v (weighed f φ)) :=
    h.cell.circuit b
  have s : timeSize (weighed f φ) = spanSize (wind (weighed f φ)) := (wind_span _).symm
  have e : Lamp.ember v φ f = fun t => wnorm 1 (pulse v (weighed f φ) t)^2 := by
    funext t; rw [Lamp.ember, recipe]
  constructor
  · rw [e]
    exact c.smooth_energy b.toNarrow h.cell.anti
  · simp [e, c.zero]
  · intro t ht
    rw [e]
    exact c.energy_flat h.cell.anti (by simp [wind, weighed, ht])
  · intro t
    rw [s, e]
    exact pow_le_pow_left₀ (wnorm_nonneg ..)
      ((h.cell.bound b t).trans (half_le_self (spanSize_nonneg _))) _
  · rw [e, s]
    exact c.energy_deriv_bound b h.cell.anti
  · intro t ht
    rw [e, recipe]
    exact (h.energy r p ht).trans ok

/-! ### The core -/

theorem shell : Start (tested (Cups.J hot 1) (pulse v φ)) :=
  h.young.act (rim_columns (h.shop.room hot) (h.shop.test hot))

variable [JointAPI]

theorem core_start : Start (core hot v φ) :=
  ⟨h.shell.narrow.align, by rw [core, h.young.zero, map_zero, align_zero]⟩

theorem veil_start : Start (tested v.space (core hot v φ)) :=
  h.core_start.act (loc_columns h.power.part.localTime)

theorem veil_faded :
    v.op (pre hot v φ) = loop (fade (tested v.space (core hot v φ))) :=
  h.wrap.act_faded h.core_start h.power.part.localTime

theorem veil_cost :
    Fits 1 (v.op (pre hot v φ)) ∧
      wnorm 1 (v.op (pre hot v φ)) ≤
        bulk hours (tested v.space (tested (Cups.J hot 1) (pulse v φ))) := by
  rw [h.veil_faded]
  have b := h.wrap.faded h.veil_start
  refine ⟨h.wrap.loop_fits b, ?_⟩
  rw [h.wrap.loop_bulk b]
  apply (h.wrap.fade_bulk h.veil_start).trans
  have n := (h.shell.act (loc_columns h.power.part.localTime)).narrow
  apply h.veil_start.narrow.bulk_mono n h.wrap.window
  intro t ht
  rw [tested, core, ← h.power.part.buddy]
  exact align_le (n.fits ht)

omit [TimeAPI] in
theorem align_source (t) : align (wind φ t) = wind φ t := by
  have g : Aligned (φ t) :=
    ⟨h.source.tt t, h.source.mirror t, funext fun i => by rw [scbar_apply, h.source.real]⟩
  rw [wind, buddy_turn, g.align]

section
variable (p : Probe hours arena (Cups.J hot 1) Y)
include p

omit [JointAPI] in
theorem faults : Start (miss hot φ + debt v φ (Cups.J hot 1) Y) :=
  (h.wrap.start h.miss_burst).add (h.debt_young p)

theorem drift_start : Start (drift hot v φ Y) :=
  ⟨(h.faults p).narrow.align, by rw [drift, (h.faults p).zero, align_zero]⟩

/-- Crucial full-generator equation from testing the truncated pulse. -/
theorem evolution :
    PathDerivOn hours (core hot v φ)
      (tested (gen v) (core hot v φ) + wind φ + drift hot v φ Y) := by
  let g := tested (gen v) (tested (Cups.J hot 1) (pulse v φ)) + wind φ +
    (miss hot φ + debt v φ (Cups.J hot 1) Y)
  have warm : Start g :=
    ((h.shell.act (loc_columns h.power.localTime)).add (h.wrap.start h.burst.wind)).add
      (h.faults p)
  suffices d : PathDerivOn hours (tested (Cups.J hot 1) (pulse v φ)) g by
    have e : (fun t => align (g t)) =
        tested (gen v) (core hot v φ) + wind φ + drift hot v φ Y := by
      funext t
      simp only [g, Pi.add_apply, align_add, h.align_source, drift, tested, core]
      rw [h.power.buddy]
    rw [← e]
    exact deriv_align d h.shell.narrow warm.narrow
  dsimp only [g]
  rw [miss, wind_sub, ← h.turned (h.shop.test hot), add_assoc, ← add_assoc (wind φ),
      add_sub_cancel]
  exact h.local_eqn.test_equation p

theorem stable (ht : t ∈ hours) :
    wnorm 1 (core hot v φ t - pulse v φ t) ≤ mass hours (drift hot v φ Y) := by
  refine h.cell.stability h.local_eqn (h.drift_start p).narrow
    ⟨h.core_start.zero, arena_finite, ?_, ?_⟩ ht
  · intro t ht i hi
    by_contra! e
    exact hi ((h.shop.room hot).inside (h.shop.in_band ht e))
  · have g := h.evolution p
    rw [add_assoc] at g
    exact fun i _ => g i

theorem equation :
    opPath (pre hot v φ) + v.op (pre hot v φ) =
        loop φ + loop (broke hot v φ) + loop (arrears hot v φ Y) - opLower (pre hot v φ) ∧
      Fits (full 1) (pre hot v φ) :=
  h.power.equation h.wrap h.core_start h.burst (h.drift_start p) (h.evolution p)

theorem arrears_early : Early (arrears hot v φ Y) :=
  (h.wrap.faded (h.drift_start p)).unwind

end

theorem early : Early (fade (core hot v φ)) := h.wrap.faded h.core_start

theorem broke_early : Early (broke hot v φ) := (h.wrap.early_tip h.core_start.narrow).unwind

theorem broke_taper : TaperTerm hot (broke hot v φ) := by
  refine ⟨fun i => continuousOn_univ.mp (h.broke_early.narrow.component i), ?_, ?_⟩
  · intro t ht
    apply h.wrap.tip_mem (core hot v φ)
    exact fun e => ht (by simp [broke, unwind_neg, wind, e])
  · intro t i hi
    apply h.shop.in_band (v := v) (φ := φ) (h.wrap.clip_mem t)
    exact fun e => hi (by simp [broke, unwind_neg, wind, turn_at, tip, e])

theorem broke_cost :
    timeSize (broke hot v φ) ≤ bulk hours (core hot v φ) := by
  rw [h.broke_early.timeSize, broke, unwind, wind_bulk, wind_bulk, wind_bulk]
  exact h.wrap.tip_bulk h.core_start.narrow

theorem cost :
    wnorm 1 (pre hot v φ) ≤ bulk hours (core hot v φ) := by
  rw [pre, h.wrap.loop_bulk h.early]
  exact h.wrap.fade_bulk h.core_start

theorem slice (t) : atTime (pre hot v φ) t = fade (core hot v φ) (foldTime t) :=
  congrFun (h.wrap.loop_at h.early) t

theorem close (p : Probe hours arena (Cups.J hot 1) Y) (t) :
    wnorm 1 (atTime (pre hot v φ) t -
      taper (foldTime t) • pulse v φ (foldTime t)) ≤ mass hours (drift hot v φ Y) := by
  rw [h.slice]
  generalize foldTime t = s
  by_cases hs : s ∈ hours
  · rw [fade_eq _ hs, ← smul_sub]
    exact (unit_rsmul ((h.core_start.narrow.fits hs).sub (h.young.narrow.fits hs))
      (taper_le s)).trans (h.stable p hs)
  · have z : taper s • pulse v φ s = 0 := by
      rw [hours, mem_Icc, not_and_or] at hs
      rcases hs with hs | hs
      · rw [h.starts s (le_trans (not_le.mp hs).le (Real.rpow_nonneg N_pos.le _)), smul_zero]
      · rw [(h.wrap.endgame (not_le.mp hs).le).1, zero_smul]
    rw [h.early.vanishes hs, z, sub_zero, wnorm_zero]
    exact mass_nonneg ..

theorem arrears_cost (p : Probe hours arena (Cups.J hot 1) Y) :
    mass hours (arrears hot v φ Y) ≤ mass hours (drift hot v φ Y) ∧
      bulk hours (arrears hot v φ Y) ≤ bulk hours (drift hot v φ Y) := by
  simp only [arrears, unwind, wind_mass, wind_bulk]
  exact ⟨h.wrap.fade_mass (h.drift_start p), h.wrap.fade_bulk (h.drift_start p)⟩

end Setup
end

/-! ## Interface: almost commuting observables

The analytic estimate still needed for transport:
after following the flow, our observables have appropriately
small commutation defect. We state it on a calm path, so that
we can directly control the defect in both the energy and
cylinder arguments.
-/

/-- Small transport defect, including bulk control. -/
def Charged (hot : Bool) (v : Hy Veil) (X : Hy (ℝ → Tool)) : Prop :=
  ∃ Y : Hy (ℝ → Tool),
    Ev (Probe hours arena X Y) ∧
      ∀ x : Hy Signal, Calm x → Quiet hot (tested (defect (gen v) X Y) x)

/-- For the order-one observable we only need to budget the mass. -/
def LargeCharge (hot : Bool) (v : Hy Veil) (X : Hy (ℝ → Tool)) : Prop :=
  ∃ Y : Hy (ℝ → Tool),
    Ev (Probe hours arena X Y) ∧
      ∀ x : Hy Signal, Calm x →
        mass hours (tested (defect (gen v) X Y) x) ≲[faint] zfee hot

/-- Estimates on an input phase, for the angular, energy and distance observables.
Also charge the effect of the phase itself on the core, through the `cover` estimate. -/
structure Charges (hot : Bool) (v : Hy Veil) : Prop where
  angle (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice angleRate f) :
    Charged hot v (Cups.J hot f)
  bin (h : hot = true) (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice binRate f) :
    Charged hot v (Cups.Y true f)
  z (a i) : LargeCharge hot v (Cups.Z hot a i)
  cover (x : Hy Signal) (hx : Calm x) :
    bulk hours (tested v.space (tested (Cups.J hot 1) x)) ≲[faint] budget hot

/-- Transport estimates and a crude bound on bin observables. -/
class Marker : Prop where
  charge [Span] {hot : Bool} {v : Hy Veil} {φ : Hy Signal} {q : Hy ℝ}
      (h : Fire hot v φ q) :
    Charges hot v
  bin (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice binRate f) :
    Ev (∀ t ∈ hours, MBd 1 1 (Cups.Y true f t) (N ^ (0.001 : ℝ)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para
