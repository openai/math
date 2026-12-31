module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.RecognitionOfMotionVariations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.PullPush
import OAI.Analysis.AsymptoticField.MatrixNorm

/-!
# Replaying a stack on a recognized solution

Paper III RF.r. Input: nominal motion data, and a leaf candidate.
See `Replay`, conditions `Good`. Ultimately, `Good.exists_done`
completes these data to a run over duals; we also define the resulting
root velocity and moment and prove the identities we'll need for
the comparison; and we track angle and support properties.

The Piola velocities and defects are recovered in reverse order. The
velocities determine the deformation and layer velocity variations;
this gives the stresses too by reverse recursion. The resulting replay
is defined here. Even though we will need estimates for these fields,
making the replay does *not* require any size bound on the candidate.

Layer velocities are in cell wavelength units; at nodes we also
use physical units.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.DifferentialLayer

open FirstVariation Matrix

/-- Data for backward recognition. `y` are actual nominal positions;
`v` are layer velocities. `leaf` is the candidate Piola velocity on
the leaf, `k` its momentum covector, `pulse` the actuator in final-slot
wavelength units. `lane` is a second support, within `s.core`:
the candidate Piola velocity oscillations (as well as nominal
layer velocities) are supported in the lanes. -/
structure Replay (A : Type) (J : ℕ) [CommRing A] where
  s : DifferentialLayer.Stack A J
  y : Fin (J+2) → DifferentialLayer.Vec A
  v : Fin (J+1) → DifferentialLayer.Vec A
  leaf : DifferentialLayer.Vec A
  k : DifferentialLayer.Vec A
  pulse : DifferentialLayer.Vec A
  lane : A → Prop

namespace Replay

variable {A : Type} {J : ℕ}

/- Use backwards recursion through its equations only: the opacity
also avoids expensive defeq checks unfolding the recursion. -/
opaque backwardData {X : Type} {n : ℕ} (x : X) (f : Fin n → X → X) :
    { y : Fin (n + 1) → X // y (Fin.last _) = x ∧ ∀ i : Fin n, y i.castSucc = f i (y i.succ) } :=
  ⟨Fin.reverseInduction x f, Fin.reverseInduction_last, fun i => Fin.reverseInduction_castSucc i⟩

def backwards {X : Type} {n : ℕ} (x : X) (f : Fin n → X → X) := (backwardData x f).val

section Data

variable [NormedCommRing A] [Algebra ℚ A]
  (b : Replay A J)

/-- Nominal deformation pair. -/
def f (j) := b.s.deform (b.y j)

def leafF := b.f (Fin.last _)

/-- Physical launch covector. At leaf: initial pullback of velocity.
At each parent: average. -/
def r : Fin (J+2) → DifferentialLayer.Vec A :=
  backwards
    (b.s.init ∘ (b.leafF.1ᵀ *ᵥ b.s.velocity (b.y (Fin.last _))))
    fun i rc => (b.s.cell i).avg ∘ rc

/-- Actuator in physical units. -/
def act := b.s.ell (Fin.last J).castSucc • b.pulse

/-- Defect of the candidate in the momentum equation. -/
def defect :=
  b.k + DifferentialLayer.beta b.leafF *ᵥ (b.s.prim ∘ b.leaf) - b.act

/-- Inverse cell wavelength. -/
def freq (i : Fin (J+1)) := b.s.ei i.castSucc

/-- Nominal input position in cell units. -/
def input (i : Fin (J+1)) := b.freq i • b.y i.castSucc

/-- Piola velocity variation in physical units. -/
def a : Fin (J+2) → DifferentialLayer.Vec A :=
  backwards b.leaf fun i ac =>
    b.s.ell i.castSucc • (Cell.returned (b.s.cell i)) (b.v i) (b.freq i • ac)

/-- Primitive defect in physical units. -/
def d : Fin (J+2) → DifferentialLayer.Vec A :=
  backwards b.defect fun i dc =>
    b.s.ell i.castSucc • (b.s.cell i).source (b.input i) (b.v i) (b.freq i • dc)

/-- Twin position in physical units. -/
def Y (j) := Stack.twin b.s (b.y j) (b.a j)

/-- Twin layer velocity. -/
def V (i : Fin (J+1)) :=
  Cell.twinV (b.s.cell i) (b.v i) (b.freq i • b.a i.castSucc) (b.freq i • b.a i.succ)

def F (j) := (Stack.dual b.s).deform (b.Y j)

/-- Twin stress, in node wavelength squared units as in `Run`. -/
def S : Fin (J+2) → DifferentialLayer.Mat3 (Tgt A) :=
  backwards 0 fun i σ =>
    ((Stack.dual b.s).cell i).stress (b.F i.castSucc) ((Stack.dual b.s).ratio i ^ 2 • σ) (b.V i)

/-- In physical units. -/
def stress (j) := (Stack.dual b.s).ell j ^ 2 • b.S j

/-- Stress supplied to the cell equation. -/
def supplied (i : Fin (J+1)) := (Stack.dual b.s).ratio i ^ 2 • b.S i.succ

/-- Twin launch including defect, in physical units. -/
def R (j : Fin (J+2)) : DifferentialLayer.Vec (Tgt A) :=
  both (b.r j) ((if j = Fin.last _ then b.act else 0) + b.d j)

/-- Actuator. -/
def kick (i) := if i = Fin.last J then b.pulse else 0

/-- Twin covector input including defect. The entire child source
in cell units; we don't need to subtract the parent launch here. -/
def m (i : Fin (J+1)) : DifferentialLayer.Vec (Tgt A) :=
  both (b.freq i • b.r i.succ)
    (b.kick i + b.freq i • b.d i.succ)

/-- The replay as a run, given the potential in each cell. -/
def run (pot : Fin (J+1) → Tgt A) : DifferentialLayer.Run (Tgt A) J where
  F := b.F
  X i := (b.V i, pot i)
  m := b.m
  S := b.S

/-- The effective impulse at the root after subtracting stress forcing. -/
def impulse :=
  b.R 0 - (Stack.dual b.s).prim ∘ DifferentialLayer.force (Stack.dual b.s).dx (b.F 0).1 (b.stress 0)

/-- Effective root momentum, after accounting for label displacement. -/
def effective :=
  var b.impulse - DifferentialLayer.beta (b.f 0) *ᵥ (b.s.prim ∘ b.a 0)

/-- Root velocity, physical components. -/
def current := (b.f 0).1 *ᵥ b.a 0

/-- Root momentum, physical components. -/
def moment := (b.f 0).1.adjugateᵀ *ᵥ b.effective

/-! ### Replay recursions -/

omit [Algebra ℚ A] in
theorem r_last :
    b.r (Fin.last _) = b.s.init ∘ (b.leafF.1ᵀ *ᵥ b.s.velocity (b.y (Fin.last _))) :=
  (backwardData _ _).property.1

theorem a_last : b.a (Fin.last _) = b.leaf := (backwardData _ _).property.1
theorem d_last : b.d (Fin.last _) = b.defect := (backwardData _ _).property.1
theorem S_last : b.S (Fin.last _) = 0 := (backwardData _ _).property.1
theorem stress_last : b.stress (Fin.last _) = 0 := by rw [stress, S_last, smul_zero]

theorem R_last :
    b.R (Fin.last _) = both (b.r (Fin.last _)) (b.act + b.defect) := by
  rw [R, ite_eq_left rfl, d_last]

variable (i : Fin (J+1))

omit [Algebra ℚ A] in
theorem r_castSucc :
    b.r i.castSucc = (b.s.cell i).avg ∘ b.r i.succ :=
  (backwardData _ _).property.2 i

theorem a_castSucc :
    b.a i.castSucc =
      b.s.ell i.castSucc • (Cell.returned (b.s.cell i)) (b.v i) (b.freq i • b.a i.succ) :=
  (backwardData _ _).property.2 i

theorem d_castSucc :
    b.d i.castSucc =
      b.s.ell i.castSucc • (b.s.cell i).source (b.input i) (b.v i) (b.freq i • b.d i.succ) :=
  (backwardData _ _).property.2 i

theorem S_castSucc :
    b.S i.castSucc = ((Stack.dual b.s).cell i).stress (b.F i.castSucc) (b.supplied i) (b.V i) :=
  (backwardData _ _).property.2 i

theorem R_castSucc :
    b.R i.castSucc = both (b.r i.castSucc) (b.d i.castSucc) := by
  rw [R, ite_eq_right i.castSucc_lt_last.ne, zero_add]

theorem R_succ :
    b.R i.succ =
      both (b.r i.succ) (b.s.ell i.castSucc • b.kick i + b.d i.succ) := by
  rw [R, kick]
  have h : i.succ = Fin.last _ ↔ i = Fin.last _ := by rw [← Fin.succ_last, Fin.succ_inj]
  by_cases hi : i = Fin.last _
  · rw [ite_eq_left (h.mpr hi), ite_eq_left hi, hi, act]
  · rw [ite_eq_right (mt h.mp hi), ite_eq_right hi, smul_zero]

theorem R_zero : b.R 0 = both (b.r 0) (b.d 0) := by
  simpa only [Fin.castSucc_zero] using b.R_castSucc 0

theorem scale_supplied :
    (Stack.dual b.s).ei i.castSucc ^ 2 • b.stress i.succ = b.supplied i := by
  rw [stress, ← mul_smul, ← mul_pow]; rfl

theorem base_F (j) : base (b.F j) = b.f j := rfl
theorem var_m : var (b.m i) = b.kick i + b.freq i • b.d i.succ := rfl

omit [Algebra ℚ A] in
private theorem base_scale (c : Tgt A) (S : DifferentialLayer.Mat3 (Tgt A)) :
    base (c ^ 2 • S) = base c ^ 2 • base S := by
  ext; simp [sq]

theorem base_supplied :
    base (b.supplied i) = b.s.ratio i ^ 2 • base (b.S i.succ) := by
  rw [supplied, base_scale]
  rfl

theorem base_stress (j) :
    base (b.stress j) = b.s.ell j ^ 2 • base (b.S j) := by
  rw [stress, base_scale]
  rfl

end Data

/-! ## Hypotheses and basic consequences -/

variable [NormedCommRing A] [Algebra ℚ A] [IsUltrametricDist A]

/-- Qualitative hypotheses and the norm bounds used in transfer.
`last` says the last prefix contains all angles (a single cell can
add multiple angles). -/
structure Good (b : Replay A J) (g : Gauge A) (p gap : ℝ) : Prop
    extends b.s.Good g p gap where
  last : ∀ x, b.s.pref (Fin.last _) x
  large : 100*p < gap
  fast (i) : (b.s.cell i).FastHom g p
  lanes (i) : (b.s.cell i).Ideal b.lane
  inset {x} : b.lane x → b.s.core x

  -- Nominal motion
  pref_y (j) : DifferentialLayer.VPred (b.s.pref j) (b.y j)
  vol (j) : (DifferentialLayer.jacobian b.s.dx (b.y j)).det = 1
  pref_v (i : Fin (J+1)) : DifferentialLayer.VPred (b.s.pref i.succ) (b.v i)
  muted (i) : DifferentialLayer.VPred b.lane (b.v i)
  bound_v (i) : g.vec.B (b.v i) p
  y_child (i : Fin (J+1)) :
    b.freq i • b.y i.succ = (b.s.cell i).lift (b.input i) (b.v i)
  push (i) : (b.s.cell i).push ((b.s.cell i).h (b.v i)) ∘ b.v i = 0
  static : (DifferentialLayer.beta b.leafF).map b.s.init = DifferentialLayer.beta b.leafF
  supported : DifferentialLayer.MPred b.s.core (DifferentialLayer.beta b.leafF)

  -- Leaf variation
  leaf_div : DifferentialLayer.divergence b.s.dx b.leaf = 0
  curl_k : DifferentialLayer.curl b.s.dx (b.k - DifferentialLayer.gram b.leafF *ᵥ b.leaf) = 0
  k_core : DifferentialLayer.VPred b.s.core b.k
  quiet (i) : DifferentialLayer.VPred b.lane ((b.s.cell i).avg ∘ b.leaf - b.leaf)
  pulse_launch : b.s.LaunchCov (Fin.last J) b.pulse
  pulse_core : DifferentialLayer.VPred b.s.core b.pulse

namespace Good

variable {b : Replay A J} {g : Gauge A} {p gap : ℝ} (h : b.Good g p gap)
include h

theorem var_F (j) : var (b.F j) = (Stack.variation b.s) (b.f j) (b.a j) :=
  Stack.Structure.var_deform_twin h.toStructure _ _

section
variable (i : Fin (J+1))

theorem a_equation :
    b.freq i • b.a i.castSucc = (Cell.returned (b.s.cell i)) (b.v i) (b.freq i • b.a i.succ) := by
  rw [a_castSucc, freq, Stack.Structure.ei_ell_smul h.toStructure]

theorem d_equation :
    b.freq i • b.d i.castSucc =
      (b.s.cell i).source (b.input i) (b.v i) (b.freq i • b.d i.succ) := by
  rw [d_castSucc, freq, Stack.Structure.ei_ell_smul h.toStructure]

theorem const_freq : b.s.Const (b.freq i) := h.ei _

theorem pref_input : DifferentialLayer.VPred (b.s.pref i.castSucc) (b.input i) :=
  (h.left i).smulV ((h.const_freq i).pref _) (h.pref_y _)

theorem slow_input : (b.s.cell i).Slow (b.input i) :=
  fun k => Stack.Structure.slow h.toStructure i (h.pref_input i k)

theorem deform_input : (b.s.cell i).deform (b.input i) = b.f i.castSucc := by
  rw [input, freq, Stack.Structure.cell_deform h.toStructure, f]
  exact fun k => Stack.Structure.pref_succ h.toStructure i ((h.pref_y _) k)

theorem deform_child :
    (b.s.cell i).deform ((b.s.cell i).lift (b.input i) (b.v i)) = b.f i.succ := by
  rw [← h.y_child i, freq, Stack.Structure.cell_deform h.toStructure i (h.pref_y _), f]

theorem Y_parent :
    (Stack.dual b.s).ei i.castSucc • b.Y i.castSucc =
      (Cell.twin (b.s.cell i)) (b.input i) (b.freq i • b.a i.castSucc) :=
  (Stack.Structure.cell_twin h.toStructure i
    (fun k => Stack.Structure.pref_succ h.toStructure i ((h.pref_y _) k)) _).symm

theorem Y_child :
    (Stack.dual b.s).ei i.castSucc • b.Y i.succ =
      (Cell.twin (b.s.cell i)) ((b.s.cell i).lift (b.input i) (b.v i)) (b.freq i • b.a i.succ) := by
  rw [← h.y_child i, freq, Stack.Structure.cell_twin h.toStructure i (h.pref_y _), Y]

end

variable [CompleteSpace A] (i : Fin (J+1))

theorem transfer : (b.s.cell i).Shift (b.v i) :=
  (h.cell i).transfer h.large (h.bound_v i)

/-- Access dual transfer without requiring an estimate on layer velocity
variation; only loosen its equivalent gauge. -/
theorem dualShift : (Cell.DualShift (b.s.cell i)) (b.v i) (b.V i) := by
  obtain ⟨q, hu⟩ := (h.cell i).equiv.full.vec (var (b.V i))
  let s := q - p
  refine ⟨rfl, h.transfer i, ?_⟩
  refine ((h.cell i).dual ((h.cell i).moduleGood.shift s)).transfer h.large ?_
  refine Gauge.dual_vec.mpr ⟨h.bound_v i, ?_⟩
  change g.vec.B (var (b.V i)) (p + (q - p))
  rwa [add_sub_cancel]

/-! ## Prefix locality

Every node variable respects the node's angle prefix. This matters
e.g. when converting cell derivatives to physical ones, and to read
root variables entirely without angles. We also use it to know
which variables are independent of the final angle.
-/

omit [CompleteSpace A] in
theorem pref_r (j) : DifferentialLayer.VPred (b.s.pref j) (b.r j) := by
  induction j using Fin.reverseInduction with
  | last => exact fun _ => h.last _
  | cast i ih =>
    rw [r_castSucc]
    exact fun k => (h.shorter i _).mpr ⟨(h.pref i).avg (ih k), (h.laws i).slow_avg _⟩

theorem pref_a (j) : DifferentialLayer.VPred (b.s.pref j) (b.a j) := by
  induction j using Fin.reverseInduction with
  | last => exact fun _ => h.last _
  | cast i ih =>
    rw [a_castSucc]
    refine (h.left i).smulV ((h.ell _).pref _) ?_
    have l := h.pref i
    have hv := h.pref_v i
    have t := h.transfer i
    have ha := l.mulVec (l.km hv) (l.smulV ((h.const_freq i).pref _) ih)
    exact fun k => (h.shorter i _).mpr
      ⟨l.push t.converges (l.h hv) (ha k), Cell.Shift.slow_returned t _ k⟩

theorem pref_d (j) : DifferentialLayer.VPred (b.s.pref j) (b.d j) := by
  induction j using Fin.reverseInduction with
  | last => exact fun _ => h.last _
  | cast i ih =>
    rw [d_castSucc]
    refine (h.left i).smulV ((h.ell _).pref _) ?_
    have l := h.pref i
    have t := h.transfer i
    have hs := h.slow_input i
    have h₁ := l.source t.converges hs
      (fun k => Stack.Structure.pref_succ h.toStructure i (h.pref_input i k))
      (h.pref_v i) (l.smulV ((h.const_freq i).pref _) ih)
    exact fun k => (h.shorter i _).mpr ⟨h₁ k, Cell.Shift.slow_source t hs _ k⟩

theorem pref_Y (j) : DifferentialLayer.VPred ((Stack.dual b.s).pref j) (b.Y j) := by
  have l := Stack.Structure.pref_inv h.toStructure j
  have hy := h.pref_y j
  have hv := l.mulVec (l.jacobian hy) (l.h (h.pref_a j))
  exact fun k => ⟨hy k, hv k⟩

theorem pref_F (j) : DifferentialLayer.DPred ((Stack.dual b.s).pref j) (b.F j) :=
  Stack.Structure.pref_deform (Stack.Structure.dual h.toStructure) (h.pref_Y j)

theorem pref_parent_a :
    DifferentialLayer.VPred (b.s.pref i.castSucc) (b.freq i • b.a i.castSucc) :=
  (h.left i).smulV ((h.const_freq i).pref _) (h.pref_a _)

theorem slow_parent_a : (b.s.cell i).Slow (b.freq i • b.a i.castSucc) :=
  fun k => Stack.Structure.slow h.toStructure i (h.pref_parent_a i k)

theorem inv_var_V {P} (l : (b.s.cell i).Inv1 P)
    (hv : DifferentialLayer.VPred P (b.v i)) (hp : P (b.freq i))
    (ha : DifferentialLayer.VPred P (b.a i.castSucc)) (hc : DifferentialLayer.VPred P (b.a i.succ)) :
    DifferentialLayer.VPred P (var (b.V i)) := by
  have t := h.transfer i
  have he := l.mulVec (l.km hv) (l.h (l.smulV hp hc))
  have he' := l.lift t.converges (fun k => t.slow_prim (h.slow_parent_a i k))
    (l.h (l.smulV hp ha)) hv
  exact fun k => l.dt (l.subV he he' k)

theorem pref_V : DifferentialLayer.VPred ((Stack.dual b.s).pref i.succ) (b.V i) :=
  fun k => ⟨h.pref_v i k, h.inv_var_V i (h.pref i) (h.pref_v i)
    ((h.const_freq i).pref _)
      (fun j => Stack.Structure.pref_succ h.toStructure i (h.pref_a _ j)) (h.pref_a _) k⟩

theorem pref_R (j) : DifferentialLayer.VPred ((Stack.dual b.s).pref j) (b.R j) := by
  cases j using Fin.lastCases with
  | last => exact fun _ => ⟨h.last _, h.last _⟩
  | cast i =>
    rw [R_castSucc]
    exact fun k => ⟨h.pref_r _ k, h.pref_d _ k⟩

theorem pref_S (j) : DifferentialLayer.MPred ((Stack.dual b.s).pref j) (b.S j) := by
  induction j using Fin.reverseInduction with
  | last => exact fun _ _ => ⟨h.last _, h.last _⟩
  | cast i ih =>
    have w := Stack.Structure.dual h.toStructure
    have l := w.pref i
    have t := (h.dualShift i).dual
    have hf := h.pref_F i.castSucc
    have hf' : DifferentialLayer.DPred ((Stack.dual b.s).pref i.succ) (b.F i.castSucc) :=
      ⟨fun k m => Stack.Structure.pref_succ w i (hf.1 k m),
        fun k m => Stack.Structure.pref_succ w i (hf.2 k m)⟩
    have hs : DifferentialLayer.MPred ((Stack.dual b.s).pref i.succ) (b.supplied i) :=
      l.smulM ((Stack.Structure.const_pow w (Stack.Structure.ratio w i) 2).pref _) ih
    rw [S_castSucc]
    exact fun k m => (w.shorter i _).mpr
      ⟨l.stress (w.laws i) t.converges hf' hs (h.pref_V i) k m, t.slow_push _⟩

theorem pref_stress (j) : DifferentialLayer.MPred ((Stack.dual b.s).pref j) (b.stress j) := by
  have w := Stack.Structure.dual h.toStructure
  exact (Stack.Structure.pref_inv w j).smulM
    ((Stack.Structure.const_pow w (w.ell j) 2).pref _) (h.pref_S j)

theorem div_a (j) : DifferentialLayer.divergence b.s.dx (b.a j) = 0 := by
  induction j using Fin.reverseInduction with
  | last => rw [a_last]; exact h.leaf_div
  | cast i ih =>
    rw [← (Stack.Structure.cell_divergence h.toStructure) i
      (fun k => Stack.Structure.pref_succ h.toStructure i (h.pref_a _ k)), ← freq,
      h.a_equation i]
    apply Cell.Shift.divergence_returned (h.transfer i)
    rwa [freq, Stack.Structure.cell_divergence h.toStructure i (h.pref_a i.succ)]

private theorem div_scaled :
    DifferentialLayer.divergence (b.s.cell i).d (b.freq i • b.a i.succ) = 0 := by
  rw [freq, Stack.Structure.cell_divergence h.toStructure i (h.pref_a i.succ), h.div_a]

theorem volume (j) : (DifferentialLayer.jacobian (Stack.dual b.s).dx (b.Y j)).det = 1 :=
  Stack.Structure.volume_twin h.toStructure (h.vol j) (h.div_a j)

theorem gauge :
    ((Stack.dual b.s).cell i).push (((Stack.dual b.s).cell i).h (b.V i)) ∘ b.V i = 0 :=
  Cell.Shift.push_twin (h.transfer i) (h.dualShift i).dual (h.push i)
    (h.a_equation i) (h.div_scaled i)

theorem lift :
    (Stack.dual b.s).ei i.castSucc • b.Y i.succ =
      ((Stack.dual b.s).cell i).lift ((Stack.dual b.s).ei i.castSucc • b.Y i.castSucc) (b.V i) := by
  rw [h.Y_child i, h.Y_parent i]
  exact (Cell.Shift.lift_twin (h.transfer i) (h.dualShift i).dual
    (h.slow_input i) (h.slow_parent_a i)).symm

theorem slow_parent :
    ((Stack.dual b.s).cell i).Slow ((Stack.dual b.s).ei i.castSucc • b.Y i.castSucc) := by
  rw [h.Y_parent i]
  exact Cell.Laws.slow_twin (h.laws i) (h.slow_input i) (h.slow_parent_a i)

theorem deform_parent :
    ((Stack.dual b.s).cell i).deform
      ((Stack.dual b.s).ei i.castSucc • b.Y i.castSucc) = b.F i.castSucc := by
  have w := Stack.Structure.dual h.toStructure
  exact Stack.Structure.cell_deform w i (fun k => Stack.Structure.pref_succ w i (h.pref_Y _ k))

theorem child_eq :
    b.F i.succ = ((Stack.dual b.s).cell i).child (b.F i.castSucc) (b.V i) := by
  rw [← h.deform_parent i, F, ← (Stack.Structure.cell_deform
    (Stack.Structure.dual h.toStructure)) i (h.pref_Y i.succ),
    h.lift i]
  exact (h.dualShift i).dual.deform_lift (h.slow_parent i)

/-! ### The returned source including actuator -/

section
omit [CompleteSpace A]

private theorem scale_R : (Stack.dual b.s).ei i.castSucc • b.R i.succ = b.m i := by
  rw [m, R_succ, Stack.scale_both, smul_add, Stack.Structure.ei_ell_smul h.toStructure]
  rfl

private theorem init_r (j) (k) : b.s.init (b.r j k) = b.r j k := by
  induction j using Fin.reverseInduction with
  | last => rw [r_last]; exact (Stack.Structure.physical_laws h.toStructure).init_init _
  | cast i ih =>
    rw [r_castSucc, Function.comp_apply, ← h.init i,
      (h.laws i).init_avg _, h.init, ih]

private theorem init_scale_r :
    (b.s.cell i).init ∘ (b.freq i • b.r i.succ) = b.freq i • b.r i.succ := by
  rw [h.init]
  funext k
  rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul,
    Stack.Structure.init_eq h.toStructure (h.const_freq i).dt, h.init_r]

private theorem avg_scale_r :
    (b.s.cell i).avg ∘ (b.freq i • b.r i.succ) = b.freq i • b.r i.castSucc := by
  rw [r_castSucc]
  exact funext fun k => (h.laws i).avg_mul_left
    (Stack.Structure.const_slow h.toStructure i (h.const_freq i)) _

private theorem kick_launch : b.s.LaunchCov i (b.kick i) := by
  rw [kick]
  split
  · subst i
    exact h.pulse_launch
  · exact ⟨DifferentialLayer.post_zero _, DifferentialLayer.post_zero _⟩

end

private theorem source :
    ((Stack.dual b.s).cell i).source
      ((Stack.dual b.s).ei i.castSucc • b.Y i.castSucc) (b.V i) (b.m i) =
      (Stack.dual b.s).ei i.castSucc • b.R i.castSucc := by
  have init_kick : (b.s.cell i).init ∘ b.kick i = b.kick i := by
    rw [h.init]; exact (h.kick_launch i).1
  rw [m, Stack.dual_cell,
    (h.dualShift i).source_eq (h.slow_parent i) (h.init_scale_r i)
      init_kick (h.kick_launch i).2,
    R_castSucc, Stack.scale_both, ← freq, h.avg_scale_r, h.Y_parent i, Cell.base_twin, h.d_equation]

/-! ### Backward propagation -/

private theorem backward (hc : (Stack.dual b.s).Momentum (b.Y i.succ)
    (b.stress i.succ) (b.R i.succ)) :
    (Stack.dual b.s).Momentum (b.Y i.castSucc) (b.stress i.castSucc) (b.R i.castSucc) ∧
      ∃ q, ((Stack.dual b.s).cell i).res (b.F i.castSucc) (b.supplied i) (b.m i) (b.V i, q) = 0 := by
  have w := Stack.Structure.dual h.toStructure
  have yp : DifferentialLayer.VPred ((Stack.dual b.s).pref i.succ) (b.Y i.castSucc) :=
    fun k => Stack.Structure.pref_succ w i (h.pref_Y _ k)
  rw [← (Stack.Structure.cell_momentum w) i (h.pref_Y _) (h.pref_stress _) (h.pref_R _),
    scale_supplied, h.scale_R i, h.lift i] at hc
  have vp := (Stack.Structure.cell_volume w i yp).mpr (h.volume _)
  have vc := (Stack.Structure.cell_volume w i (h.pref_Y _)).mpr (h.volume _)
  rw [h.lift i] at vc
  -- Apply transfer in cell units. Source scaled here is exactly the
  -- launch in the desired residual equation.
  have c := h.cell i
  have e := (c.dual (c.moduleGood.shift 0)).exact_osc h.large ((h.fast i).dual 0)
  have t : ((Stack.dual b.s).cell i).Shift (b.V i) := (h.dualShift i).dual
  obtain ⟨momentum, potential⟩ := t.backward e (h.slow_parent i) vp vc (h.gauge i) hc
  rw [h.deform_parent] at momentum potential
  rw [h.source, ← S_castSucc] at momentum
  refine ⟨?_, potential⟩
  rwa [← (Stack.Structure.cell_momentum w) i yp
    (fun k l => Stack.Structure.pref_succ w i (h.pref_stress _ k l))
    (fun k => Stack.Structure.pref_succ w i (h.pref_R _ k)),
      stress, ← mul_smul, ← mul_pow, Stack.Structure.inv' w,
    one_pow, one_smul]

omit [CompleteSpace A] in
theorem final_momentum :
    b.s.Momentum (b.y (Fin.last _)) 0 (b.r (Fin.last _)) := by
  rw [Stack.Structure.momentum_iff h.toStructure, DifferentialLayer.force_zero,
    DifferentialLayer.post_zero, sub_zero, r_last]
  dsimp only
  change DifferentialLayer.beta b.leafF = _
  rw [← h.static, leafF, f, DifferentialLayer.Stack.deform, DifferentialLayer.beta_eq_jacobian h.xx,
    Matrix.map_sub _ (map_sub b.s.init), transpose_map,
    DifferentialLayer.jacobian_map _ (show ∀ i, Function.Commute b.s.init
      (b.s.dx i) from (Stack.Structure.physical_laws h.toStructure).init_d)]

/-- The momentum invariant through the replay. -/
theorem momentum (j) : (Stack.dual b.s).Momentum (b.Y j) (b.stress j) (b.R j) := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [stress_last, Y, a_last, R_last]
    refine Cell.Laws.momentum_twin_zero
      (Stack.Structure.physical_laws h.toStructure) h.final_momentum ?_
    change DifferentialLayer.curl b.s.dx (DifferentialLayer.gram b.leafF *ᵥ b.leaf +
      DifferentialLayer.beta b.leafF *ᵥ (b.s.prim ∘ b.leaf)
      - (b.act + b.defect)) = 0
    rw [defect, add_sub_cancel, add_sub_add_right_eq_sub, DifferentialLayer.curl_sub, sub_eq_zero]
    have hc := h.curl_k
    rw [DifferentialLayer.curl_sub, sub_eq_zero] at hc
    exact hc.symm
  | cast i ih => exact (h.backward i ih).1

/-- Completion of the replay to a run: all equations hold in dual numbers,
including stress propagation and exact vanishing of the residual. -/
theorem exists_done : ∃ pot, NonlinearStack.Done (Stack.dual b.s) (Fin.last _) (b.run pot) := by
  choose pot res using fun i => (h.backward i (h.momentum _)).2
  exact ⟨pot, fun i _ => h.child_eq i, fun i _ => b.S_castSucc i, b.S_last, fun i _ => res i⟩

/-! ## Reading off the nominal run -/

theorem base_child :
    b.f i.succ = (b.s.cell i).child (b.f i.castSucc) (b.v i) := by
  rw [← h.deform_child, ← h.deform_input]
  exact (h.transfer i).deform_lift (h.slow_input i)

theorem base_S :
    base (b.S i.castSucc) = (b.s.cell i).stress (b.f i.castSucc)
      (b.s.ratio i ^ 2 • base (b.S i.succ)) (b.v i) := by
  have d := (h.dualShift i).dual
  have t := h.transfer i
  rw [S_castSucc, ← b.base_supplied]
  exact (b.s.cell i).hom_base.stress _ _ _ d.toLaws t.toLaws d.converges t.converges

/-! ## Reading off identities at the root -/

theorem effective_curl :
    DifferentialLayer.curl b.s.dx (DifferentialLayer.gram (b.f 0) *ᵥ b.a 0 - b.effective) = 0 :=
  Cell.Laws.momentum_of_twin (Stack.Structure.physical_laws h.toStructure) (h.momentum 0)

theorem beta_eq :
    DifferentialLayer.beta (b.F 0) = DifferentialLayer.jacobian (Stack.dual b.s).dx b.impulse -
      (DifferentialLayer.jacobian (Stack.dual b.s).dx b.impulse)ᵀ :=
  (Stack.Structure.momentum_iff (Stack.Structure.dual h.toStructure) ..).mp (h.momentum 0)

theorem impulse_pref : DifferentialLayer.VPred ((Stack.dual b.s).pref 0) b.impulse := by
  have w := Stack.Structure.dual h.toStructure
  have l := Stack.Structure.pref_inv w 0
  exact l.subV (h.pref_R 0) (l.h (Stack.Structure.pref_force w (h.pref_F 0).1 (h.pref_stress 0)))

theorem effective_pref : DifferentialLayer.VPred (b.s.pref 0) b.effective := by
  have pf := Stack.Structure.pref_deform h.toStructure (h.pref_y 0)
  have l := Stack.Structure.pref_inv h.toStructure 0
  exact l.subV (fun k => (h.impulse_pref k).2)
    (l.mulVec (l.beta pf) (l.h (h.pref_a 0)))

theorem pref_current : DifferentialLayer.VPred (b.s.pref 0) b.current :=
  (Stack.Structure.pref_inv h.toStructure 0).mulVec
    (Stack.Structure.pref_deform h.toStructure (h.pref_y 0)).1 (h.pref_a 0)

theorem pref_moment : DifferentialLayer.VPred (b.s.pref 0) b.moment :=
  let l := Stack.Structure.pref_inv h.toStructure 0
  l.mulVec (DifferentialLayer.Cell.Inv.transpose
    (l.adjugate (Stack.Structure.pref_deform h.toStructure
    (h.pref_y 0)).1)) h.effective_pref

section
omit [CompleteSpace A]

theorem mass : (b.f 0).1.det = 1 := h.vol _

theorem piola : (b.f 0).1.adjugate *ᵥ b.current = b.a 0 :=
  adj_mulVec_cancel h.mass _

theorem cov : (b.f 0).1ᵀ *ᵥ b.moment = b.effective := by
  rw [moment, mulVec_mulVec, ← transpose_mul, adj_mul_cancel h.mass, transpose_one, one_mulVec]

end

theorem curl_moment :
    DifferentialLayer.curl b.s.dx ((b.f 0).1ᵀ *ᵥ (b.moment - b.current)) = 0 := by
  rw [mulVec_sub, h.cov, current, mulVec_mulVec, DifferentialLayer.curl_sub, sub_eq_zero]
  exact (sub_eq_zero.mp ((DifferentialLayer.curl_sub ..).symm.trans h.effective_curl)).symm

/-!
## Recognition on the spatial collar

At every layer the Piola velocity agrees with the leaf off the core,
even off the lanes. Off the core the stresses vanish, as does
the recovered effective momentum.
-/

theorem collar (j) : DifferentialLayer.VPred b.lane (b.a j - b.leaf) := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [a_last, sub_self]
    exact (h.lanes 0).zeroV
  | cast i ih =>
    -- Compare to a slow field matching the leaf off-lane.
    let y := (b.s.cell i).avg ∘ b.leaf
    have t := h.transfer i
    have l := h.lanes i
    have hy : (b.s.cell i).Slow (b.freq i • y) :=
      fun _ => t.slow_mul (Stack.Structure.const_slow h.toStructure i (h.const_freq i)) (t.slow_avg _)
    have hy' : DifferentialLayer.VPred b.lane (y - b.leaf) := h.quiet i
    have hx : DifferentialLayer.VPred b.lane (b.freq i • b.a i.succ - b.freq i • y) := by
      rw [← smul_sub, ← sub_sub_sub_cancel_right _ y b.leaf]
      exact l.smulV_left _ (l.subV ih hy')
    have hr := l.smulV_left (b.s.ell i.castSucc)
      (Cell.Shift.core_returned t l (h.muted i) (t.push_one (h.push i)) hy hx)
    rw [← h.a_equation, ← smul_sub, freq, Stack.Structure.ell_ei_smul h.toStructure] at hr
    rw [← sub_add_sub_cancel _ y]
    exact l.addV hr hy'

theorem muted_V : DifferentialLayer.VPred b.lane (var (b.V i)) := by
  have l := h.lanes i
  have hv := h.muted i
  have hx : DifferentialLayer.VPred b.lane (b.freq i • b.a i.succ - b.freq i • b.a i.castSucc) := by
    rw [← smul_sub, ← sub_sub_sub_cancel_right _ _ b.leaf]
    exact l.smulV_left _ (l.subV (h.collar _) (h.collar _))
  have hm := Cell.Shift.core_mismatch (h.transfer i) l hv (h.slow_parent_a i) hx
  exact fun k => l.dt (hm k)

private theorem core_V : DifferentialLayer.VPred (Stack.dual b.s).core (b.V i) :=
  fun k => ⟨h.inset (h.muted i k), h.inset (h.muted_V i k)⟩

omit [CompleteSpace A] in
private theorem core_d (j) : DifferentialLayer.VPred b.s.core (b.d j) := by
  induction j using Fin.reverseInduction with
  | last =>
    have l := h.core 0
    rw [d_last, defect]
    exact l.subV (l.addV h.k_core (l.mulVec_right _ h.supported)) (l.smulV_left _ h.pulse_core)
  | cast i ih =>
    have l := h.core i
    rw [d_castSucc]
    exact l.smulV_left _ (l.source_core _ _ (l.smulV_left _ ih))

private theorem core_S (j) : DifferentialLayer.MPred (Stack.dual b.s).core (b.S j) := by
  have w := Stack.Structure.dual h.toStructure
  induction j using Fin.reverseInduction with
  | last => rw [S_last]; exact (w.core 0).zeroM
  | cast i ih =>
    have l := w.core i
    rw [S_castSucc]
    exact l.stress_core _ (l.smulM_left _ ih) (h.core_V i)

theorem core_stress (j) : DifferentialLayer.MPred (Stack.dual b.s).core (b.stress j) :=
  ((Stack.Structure.dual h.toStructure).core 0).smulM_left _ (h.core_S j)

private theorem core_impulse : DifferentialLayer.VPred b.s.core (var b.impulse) := by
  have l := Stack.Structure.core_ideal (Stack.Structure.dual h.toStructure)
    (fun _ => ⟨h.last _, h.last _⟩)
  have k := l.h (l.force_core (b.F 0).1 (h.core_stress 0))
  rw [impulse, R_zero, var_sub, var_both]
  exact (h.core 0).subV (h.core_d 0) (fun i => (k i).2)

private theorem core_y (j) : DifferentialLayer.VPred b.s.core (b.y j - b.y (Fin.last _)) := by
  induction j using Fin.reverseInduction with
  | last => rw [sub_self]; exact (h.core 0).zeroV
  | cast i ih =>
    have l := h.core i
    have hv := Cell.Shift.core_lift (h.transfer i) l (fun k => h.inset (h.muted i k)) (h.slow_input i)
    have hshift := l.smulV_left (b.s.ell i.castSucc) hv
    rw [← h.y_child, input, ← smul_sub, freq, Stack.Structure.ell_ei_smul h.toStructure] at hshift
    rw [← sub_sub_sub_cancel_left _ _ (b.y i.succ)]
    exact l.subV ih hshift

private theorem core_f : DifferentialLayer.DRel (fun x y => b.s.core (x - y)) (b.f 0) b.leafF :=
  (Stack.Structure.core_ideal h.toStructure h.last).rel.deform (h.core_y 0)

theorem velocity_collar :
    DifferentialLayer.VPred b.s.core (b.current - b.leafF.1 *ᵥ b.leaf) :=
  (h.core 0).rel.mulVec h.core_f.1 (fun i => h.inset (h.collar 0 i))

private theorem core_beta : DifferentialLayer.MPred b.s.core (DifferentialLayer.beta (b.f 0)) := by
  have l := h.core 0
  have eq : DifferentialLayer.MPred b.s.core
    (DifferentialLayer.beta (b.f 0) - DifferentialLayer.beta b.leafF) := l.rel.beta h.core_f
  simpa only [sub_add_cancel] using l.addM eq h.supported

theorem core_effective : DifferentialLayer.VPred b.s.core b.effective :=
  (h.core 0).subV h.core_impulse ((h.core 0).mulVec_right _ h.core_beta)

theorem core_moment : DifferentialLayer.VPred b.s.core b.moment :=
  (h.core 0).mulVec_left _ h.core_effective

end Good
end Replay
end PressureFeedback.DifferentialLayer

end

end OAI.MathematicalPhysics.NavierStokes
