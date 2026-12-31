module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Basis
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Compact
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.Remote
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.Join
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.OrbitBasic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Tail.Rates

/-!
# The bound tail

After some setup for integration on the half-line we solve for the tail,
check physical continuation, and calculate leading terms for jets via a work
integral. The result here is `late`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
    OAI.MathematicalPhysics.NewtonianGravity.FastNormed OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-!
## Bounded continuous functions and operators of integration

Finite-dimensional range. Use the Stone–Čech compactification so all
superposition and open-condition arguments are on a compact space.
Functions are considered on ℝ (often extended from the right half-line
by truncating the argument below at zero).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Tail

abbrev Stone := StoneCech ℝ

def incl : ℝ → Stone := stoneCechUnit

lemma continuous_incl : Continuous incl := continuous_stoneCechUnit

lemma dense_incl : DenseRange incl := denseRange_stoneCechUnit

abbrev Paths (E : Type*) [TopologicalSpace E] := C(Stone, E)

section
variable {E : Type*} [NormedAddCommGroup E]

lemma ext_paths {f g : Paths E} (h : ∀ t, f (incl t) = g (incl t)) : f = g :=
  DFunLike.coe_injective (stoneCech_hom_ext f.continuous g.continuous (funext h))

def prolong (f : ℝ → E) : Paths E := by
  classical
  exact if h : ∃ g : Paths E, ∀ t, g (incl t) = f t then h.choose else 0

lemma prolong_incl [ProperSpace E] {f : ℝ → E} (hf : Continuous f)
    {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (t : ℝ) : prolong f (incl t) = f t := by
  have k (x : ℝ) : f x ∈ Metric.closedBall 0 M := by simpa using hM x
  have h : ∃ g : Paths E, ∀ x, g (incl x) = f x := by
    refine ⟨⟨_, continuous_subtype_val.comp
        (continuous_stoneCechExtend (hf.subtype_mk k))⟩, fun x => ?_⟩
    simp [incl]
  rw [prolong, dite_eq_left h]
  exact h.choose_spec t

end

/-! ### Weights -/

def pos (t : ℝ) := max t 0

lemma pos_nonneg (t : ℝ) : 0 ≤ pos t := le_max_right _ _

lemma pos_eq {t : ℝ} (ht : 0 ≤ t) : pos t = t := max_eq_left ht

lemma continuous_pos : Continuous pos := continuous_id'.max continuous_const

def weight (t : ℝ) := (1 + pos t)⁻¹

lemma one_pos_pos (t : ℝ) : 0 < 1 + pos t := add_pos_of_pos_of_nonneg one_pos (pos_nonneg t)

lemma weight_pos (t : ℝ) : 0 < weight t := inv_pos.2 (one_pos_pos t)

lemma norm_weight (t : ℝ) : ‖weight t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (weight_pos t).le, weight, inv_le_one₀ (one_pos_pos t)]
  simpa using pos_nonneg t

lemma continuous_weight : Continuous weight :=
  (continuous_const.add continuous_pos).inv₀ fun t => (one_pos_pos t).ne'

lemma tends_weight : Tendsto weight atTop (𝓝 0) := by
  have p : Tendsto pos atTop atTop := tendsto_atTop_mono (fun t => le_max_left t _) tendsto_id
  exact (tendsto_atTop_add_const_left atTop 1 p).inv_tendsto_atTop

lemma we_deriv (x) (hx : x ∈ Ici (0 : ℝ)) :
    HasDerivAt (fun t => -(1 + t)⁻¹) (weight x ^ 2) x := by
  have h : 0 < 1 + x := add_pos_of_pos_of_nonneg one_pos hx
  rw [weight, pos_eq hx]
  rw [show (1 + x)⁻¹ ^ 2 = -(-1 / (1 + x) ^ 2) by rw [inv_pow]; ring]
  exact (((hasDerivAt_id' x).const_add 1).inv h.ne').neg

lemma integrable_weight : IntegrableOn (fun t => weight t ^ 2) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' we_deriv (fun _ _ => sq_nonneg _)
    ((tendsto_atTop_add_const_left atTop 1 tendsto_id).inv_tendsto_atTop.neg)

lemma bound_weight {t : ℝ} (ht : 0 ≤ t) : ∫ u in (0 : ℝ)..t, weight u ^ 2 ≤ 1 := by
  have c : Continuous (fun t => weight t ^ 2) := continuous_weight.pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -(1 + t)⁻¹) _ (c.intervalIntegrable _ _)]
  · simp; positivity
  rw [uIcc_of_le ht]
  exact fun x hx => we_deriv x hx.1

lemma deriv_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
    (hf.stronglyMeasurableAtFilter ..) hf.continuousAt

/-! ### Volterra operators -/

structure Kernel where
  a : ℝ → ℝ
  b : ℝ → ℝ
  ca : Continuous a
  cb : Continuous b
  pa (t : ℝ) : 0 ≤ a t
  pb (t : ℝ) : 0 ≤ b t
  bound (t : ℝ) : a t * (∫ s in (0 : ℝ)..pos t, b s) ≤ 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Kernel

variable (k : Kernel)

def input (f : Paths E) (s : ℝ) : E := k.b s • f (incl s)

lemma cin (f : Paths E) : Continuous (k.input f) :=
  k.cb.smul (f.continuous.comp continuous_incl)

def volterra (f : Paths E) (t : ℝ) : E :=
  k.a t • ∫ s in (0 : ℝ)..pos t, k.input f s

lemma norm_input (f : Paths E) (s : ℝ) : ‖k.input f s‖ ≤ k.b s * ‖f‖ := by
  rw [input, norm_smul, Real.norm_of_nonneg (k.pb s)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (k.pb s)

lemma norm_volterra (f : Paths E) (t : ℝ) : ‖k.volterra f t‖ ≤ ‖f‖ := by
  rw [volterra, norm_smul, Real.norm_of_nonneg (k.pa t)]
  calc
    _ ≤ k.a t * (∫ s in (0 : ℝ)..pos t, k.b s * ‖f‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (k.pa t)
      exact intervalIntegral.norm_integral_le_of_norm_le (pos_nonneg t)
        (.of_forall fun s _ => k.norm_input f s)
        ((k.cb.mul continuous_const).intervalIntegrable _ _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const, ← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) (k.bound _)

variable [ProperSpace E]

lemma cout (f : Paths E) : Continuous (k.volterra f) :=
  k.ca.smul ((continuous_iff_continuousAt.mpr fun t =>
    (deriv_integral (k.cin f) t).continuousAt).comp continuous_pos)

lemma eq (f : Paths E) (t : ℝ) :
    prolong (k.volterra f) (incl t) = k.volterra f t :=
  prolong_incl (k.cout f) (k.norm_volterra f) t

def op : Paths E →L[ℝ] Paths E :=
  LinearMap.mkContinuous
    { toFun := fun f => prolong (k.volterra f)
      map_add' := by
        intro f g
        apply ext_paths; intro t
        simp only [ContinuousMap.add_apply, k.eq, volterra]
        rw [← smul_add, ← intervalIntegral.integral_add ((k.cin f).intervalIntegrable _ _)
          ((k.cin g).intervalIntegrable _ _)]
        simp [input, smul_add]
      map_smul' := by
        intro c f
        apply ext_paths; intro t
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, k.eq, volterra]
        rw [smul_comm c, ← intervalIntegral.integral_smul c]
        simp only [input, ContinuousMap.smul_apply, smul_comm c] }
    1 (by
      intro f
      rw [one_mul]
      let h := prolong (k.volterra f)
      refine (h.norm_le (norm_nonneg f)).2 fun x => dense_incl.induction_on x
        (isClosed_le h.continuous.norm continuous_const) (fun t => ?_)
      unfold h
      rw [k.eq]; exact k.norm_volterra ..)

lemma op_eval (f : Paths E) (t : ℝ) : k.op f (incl t) = k.volterra f t := k.eq f t

def simple : Kernel where
  a := weight
  b _ := 1
  ca := continuous_weight
  cb := continuous_const
  pa t := (weight_pos t).le
  pb _ := zero_le_one
  bound t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, weight,
      inv_mul_le_iff₀ (one_pos_pos t)]
    simp

def decaying : Kernel where
  a _ := 1
  b t := weight t ^ 2
  ca := continuous_const
  cb := continuous_weight.pow _
  pa _ := zero_le_one
  pb _ := sq_nonneg _
  bound t := by rw [one_mul]; exact bound_weight (pos_nonneg t)

end Kernel

variable [ProperSpace E]

def avg : Paths E →L[ℝ] Paths E := Kernel.simple.op

def acc : Paths E →L[ℝ] Paths E := Kernel.decaying.op

lemma avg_incl (f : Paths E) (t : ℝ) :
    avg f (incl t) = weight t • ∫ s in (0 : ℝ)..pos t, f (incl s) := by
  rw [avg, Kernel.op_eval]
  simp [Kernel.volterra, Kernel.simple, Kernel.input]

lemma acc_incl (f : Paths E) (t : ℝ) :
    acc f (incl t) = ∫ s in (0 : ℝ)..pos t, weight s ^ 2 • f (incl s) := by
  rw [acc, Kernel.op_eval, Kernel.volterra]
  exact one_smul ..

lemma acc_integrable (f : Paths E) :
    IntegrableOn (fun s => weight s ^ 2 • f (incl s)) (Ioi (0 : ℝ)) := by
  refine (integrable_weight.mul_const ‖f‖).mono'
    (Kernel.decaying.cin f).aestronglyMeasurable ?_
  exact .of_forall (Kernel.decaying.norm_input f)

def endpoint : Stone :=
  (exists_clusterPt_of_compactSpace (map incl atTop)).choose

def total : Paths E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ endpoint).comp acc

lemma total_eq (f : Paths E) :
    total f = ∫ s in Ioi (0 : ℝ), weight s ^ 2 • f (incl s) := by
  let l := 𝓝 endpoint ⊓ map incl atTop
  have : l.NeBot := (exists_clusterPt_of_compactSpace (map incl atTop)).choose_spec
  have h : Tendsto (acc f) l (𝓝 (total f)) :=
    ((acc f).continuous.tendsto _).mono_left inf_le_left
  refine tendsto_nhds_unique h (Tendsto.mono_left (tendsto_map'_iff.mpr ?_) inf_le_right)
  simp only [Function.comp_def, acc_incl]
  exact intervalIntegral_tendsto_integral_Ioi _ (acc_integrable f)
    (tendsto_atTop_mono (fun t => le_max_left t _) tendsto_id)

lemma tends_total (f : Paths E) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, weight s ^ 2 • f (incl s)) atTop (𝓝 (total f)) := by
  rw [total_eq]
  exact intervalIntegral_tendsto_integral_Ioi _ (acc_integrable f) tendsto_id

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Tail

/-!
## Solve the tail on a fixed half-line

This gives a smooth family. We use an implicit function argument at zero
scale. The unknowns are *bounded* continuous paths:

* the outer position divided by 1 + elapsed eccentric anomaly,
* a block consisting of outer velocity and inner elliptic elements.

Having factored off powers for decay and removed dependence on absolute
anomaly in favor of periodic dependence, we can operate in the ordinary
sup norm. The integral operators were set up above.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Tail
open Triple

abbrev Block := V 2 × Elem

def binding : Block →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp (.snd ..)

def block (x : Scene) : Block := (x.1.2, x.2.2)

def startB (d : TailData) : Block := (startU d, initial d.2.2.2)

def start (d : TailData) : Scene :=
  ((startX d, startU d), d.2.2.1, initial d.2.2.2)

def center (t : ℝ) : TailData := (0, 1, t, 0)

def rhsB (m : Model) (w : ℝ) (p : Probe) : Block :=
  (accel m p, w • response m p)

/-- An anomaly-time solution together with some bounded observables.
The `g` here will also play a direct role in defining the expansion:
this is the rate for our second block with factors removed. -/
structure Solution (m : Model) (d : TailData)
    (g : Paths Block) (x : ℝ → Scene) (P : Paths Probe) : Prop where
  init : x 0 = start d
  anomaly (h : ℝ) : (x h).2.1 = d.2.2.1 + h
  probe_eq {h : ℝ} : 0 ≤ h → P (incl h) = probe d.1 (weight h) (x h)
  stable (y : Stone) : Stable m (P y)
  deriv {h : ℝ} : 0 ≤ h → HasDerivAt x (velocity m d.1 (weight h) (x h)) h
  rhs {h : ℝ} : 0 ≤ h → g (incl h) = rhsB m (weight h) (P (incl h))
  integral (h : ℝ) :
    block (x h) = startB d + d.1 ^ 3 • ∫ u in (0 : ℝ)..h, weight u ^ 2 • g (incl u)

namespace Solver

/-- Triangular special case of the implicit function theorem. The B
update doesn't depend on either input at the reference parameter; and
then, with B already updated, likewise for A. -/
lemma triangular {D A B : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {f : D × A × B → A} {g : D × A × B → B}
    {d : D} {a : A} {b : B}
    (df : ContDiffAt ℝ ω f (d, a, b)) (dg : ContDiffAt ℝ ω g (d, a, b))
    (hf : ∀ᶠ x in 𝓝 a, f (d, x, b) = a) (hg : ∀ x, g (d, x) = b) :
    ∃ z : D → A × B, z d = (a, b) ∧ ContDiffAt ℝ ω z d ∧
      ∀ᶠ t in 𝓝 d, (z t).1 = f (t, z t) ∧ (z t).2 = g (t, z t) := by
  let r (p : D × A × B) := p.2 - (f (p.1, p.2.1, g p), g p)
  have dr : ContDiffAt ℝ ω r (d, a, b) := by
    unfold r
    cd [dg, df]
    rw [hg]
  have eq : (fun x => r (d, x)) =ᶠ[𝓝 (a, b)] (fun x => x - (a, b)) := by
    filter_upwards [(continuous_fst.tendsto (a, b)).eventually hf] with x hx
    simp only [r, hg, hx]
  have zero : r (d, a, b) = 0 := eq.eq_of_nhds.trans (sub_self _)
  obtain ⟨z, ez, dz, hz, -⟩ := exists_implicit dr (by decide) zero (by
    rw [eq.fderiv_eq, fderiv_sub_const, fderiv_fun_id]
    exact ⟨.refl .., rfl⟩)
  refine ⟨z, ez, dz, ?_⟩
  filter_upwards [hz] with t ht
  have h : z t = (f (t, (z t).1, g (t, z t)), g (t, z t)) := sub_eq_zero.mp ht
  have eb : (z t).2 = g (t, z t) := congrArg Prod.snd h
  rw [← eb] at h
  exact ⟨congrArg Prod.fst h, eb⟩

/-! ### Right hand sides -/

abbrev Z := Paths (V 2) × Paths Block
abbrev Input := TailData × Z

def W : Paths ℝ := prolong weight
def L : Paths Pulse := prolong (pulse ∘ pos)

lemma w_incl (h : ℝ) : W (incl h) = weight h := prolong_incl continuous_weight norm_weight h

lemma l_incl (h : ℝ) : L (incl h) = pulse (pos h) :=
  prolong_incl (cd_pulse.continuous.comp continuous_pos) (fun _ => norm_pulse _) h

/-- Arguments at which to evaluate the right hand sides.
`((scale, launch anomaly), (weight, pulse of increment), position, block)`. -/
abbrev Sample := (ℝ × ℝ) × (ℝ × Pulse) × V 2 × Block

open _root_.ContinuousMap

def samples (i : Input) : Paths Sample :=
  (const _ (i.1.1, i.1.2.2.1)).prodMk ((W.prodMk L).prodMk (i.2.1.prodMk i.2.2))

lemma cd_samples (i : Input) : ContDiffAt ℝ ω samples i :=
  ContDiffAt.cprodMk (ContDiffAt.cconst (contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.snd.fst))
    (ContDiffAt.cprodMk contDiffAt_const (ContDiffAt.cprodMk contDiffAt_snd.fst contDiffAt_snd.snd))

def view (s : Sample) : Probe :=
  (s.1.1 * s.2.1.1, s.2.2.1, shift s.2.1.2 s.1.2, s.2.2.2.2)

lemma cd_view : ContDiff ℝ ω view := by unfold view shift; cd

def readout (i : Input) : Paths Probe :=
  ⟨fun y => view (samples i y), cd_view.continuous.comp (samples i).continuous⟩

lemma readout_incl (i : Input) (h : ℝ) :
    readout i (incl h) =
      (i.1.1 * weight h, i.2.1 (incl h), compact (i.1.2.2.1 + pos h, (i.2.2 (incl h)).2)) := by
  rw [compact, pulse_add, ← w_incl, ← l_incl]
  rfl

variable (m : Model)

def fx (s : Sample) : V 2 := rate m (view s) • s.2.2.2.1
def fb (s : Sample) : Block := rhsB m s.2.1.1 (view s)

def F (i : Input) := superpose Stone (fx m) (samples i)
def G (i : Input) := superpose Stone (fb m) (samples i)

def Admits (i : Input) : Prop := ∀ y, Stable m (readout i y)

variable {m}

lemma cd_fx {s : Sample} (h : Stable m (view s)) : ContDiffAt ℝ ω (fx m) s := by
  unfold fx; cd [cd_view, h.cd_rate]

lemma cd_fb {s : Sample} (h : Stable m (view s)) : ContDiffAt ℝ ω (fb m) s := by
  unfold fb rhsB; cd [cd_view, h.cd_accel, h.cd_response]

namespace Admits

variable {i : Input} (h : Admits m i)
include h

lemma eventually : ∀ᶠ j in 𝓝 i, Admits m j :=
  (cd_samples i).continuousAt.eventually
    (Superpose.eventually (P := fun s => Stable m (view s))
      (fun y => cd_view.continuous.continuousAt.eventually (h y).eventually))

lemma cd_F : ContDiffAt ℝ ω (F m) i :=
  (Superpose.contDiffAt (fun y => cd_fx (h y))).comp i (cd_samples i)

lemma cd_G : ContDiffAt ℝ ω (G m) i :=
  (Superpose.contDiffAt (fun y => cd_fb (h y))).comp i (cd_samples i)

lemma F_eq (y : Stone) : F m i y = rate m (readout i y) • (i.2.2 y).1 :=
  superpose_apply (fun y => (cd_fx (h y)).continuousAt) y

lemma G_incl (a : ℝ) : G m i (incl a) = rhsB m (weight a) (readout i (incl a)) := by
  rw [← w_incl]
  exact superpose_apply (fun y => (cd_fb (h y)).continuousAt) _

end Admits

/-! ### Integral equations -/

def embed : V 2 →L[ℝ] Paths (V 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨fun y => W y • v, W.continuous.smul continuous_const⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => smul_add ..
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => smul_comm .. }

lemma embed_incl (v : V 2) (h : ℝ) : embed v (incl h) = weight h • v := by
  rw [← w_incl]; rfl

lemma cd_startB : ContDiff ℝ ω startB := by unfold startB; cd [cd_startU, cd_initial]

variable (m)

def updateX (i : Input) := embed (startX i.1) + avg (F m i)
def updateB (i : Input) := const Stone (startB i.1) + i.1.1 ^ 3 • acc (G m i)

variable {m}

lemma Admits.cd_updateX {t : ℝ} {z : Z} (h : Admits m (center t, z)) :
    ContDiffAt ℝ ω (updateX m) (center t, z) := by
  unfold updateX
  have d : ContDiffAt ℝ ω startX (center t) := cd_startX t
  cd [d, h.cd_F]

lemma Admits.cd_updateB {i : Input} (h : Admits m i) :
    ContDiffAt ℝ ω (updateB m) i := by
  refine (ContDiffAt.cconst (cd_startB.contDiffAt.comp i contDiffAt_fst)).add ?_
  cd [h.cd_G]

/-! ### Reference solution -/

def refRadius (t : ℝ) : Paths ℝ where
  toFun y := 1 + W y * (t - 1 - (shift (L y) t).2)
  continuous_toFun := by
    dsimp [shift]
    fun_prop

lemma radius_incl (t h : ℝ) : refRadius t (incl h) = weight h * radial (t + pos h) := by
  dsimp [refRadius]
  rw [w_incl, l_incl, ← pulse_add]
  unfold pulse radial weight
  vector [one_pos_pos h]

lemma radius_pos {t : ℝ} (ht : 0 < t) (y : Stone) : 0 < refRadius t y := by
  have n : 0 ≤ W y := dense_incl.induction_on y
    (isClosed_le continuous_const W.continuous) (fun h => (w_incl h).symm ▸ (weight_pos h).le)
  have r : 0 < radial t := radial_zero ▸ radial_mono ht
  rcases n.lt_or_eq with n|n
  · refine (mul_pos n r).trans_le (dense_incl.induction_on y
      (isClosed_le (W.continuous.mul continuous_const) (refRadius t).continuous) (fun h => ?_))
    rw [radius_incl, w_incl]
    exact mul_le_mul_of_nonneg_left
      (radial_mono.monotone (le_add_of_nonneg_right (pos_nonneg h))) (weight_pos h).le
  · simp [refRadius, ← n]

def refX (t : ℝ) : Paths (V 2) :=
  ⟨fun y => refRadius t y • dir 0, (refRadius t).continuous.smul continuous_const⟩

def refB : Paths Block := const _ (dir 0, initial 0)

lemma refX_incl (t h : ℝ) : refX t (incl h) = weight h • track (t + pos h) 0 := by
  rw [track_zero, smul_smul, ← radius_incl];rfl

variable (m)

lemma admits_ref {t : ℝ} (ht : 0 < t) : Admits m (center t, refX t, refB) := by
  intro y
  change Stable m (0 * W y, refX t y, shift (L y) t, initial 0)
  rw [zero_mul]
  refine stable_zero m _ (smul_ne_zero (radius_pos ht y).ne' ?_) _
  rw [← norm_ne_zero_iff, norm_dir]
  exact one_ne_zero

lemma refB_eq (t : ℝ) (z : Z) : updateB m (center t, z) = refB := by
  simp [updateB, center, startB, startU, refB]

lemma refX_eq {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x in 𝓝 (refX t), updateX m (center t, x, refB) = refX t := by
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually (admits_ref m ht).eventually]
    with x hx
  let i := (center t, x, refB)
  have d (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun s => track (t + s) 0) (F m i (incl u)) u := by
    have hi : Admits m i := hx
    rw [hi.F_eq, readout_incl, pos_eq hu]
    simp only [i, center, zero_mul, rate, den_zero, div_one]
    exact deriv_track t u 0
  change updateX m i = _
  apply ext_paths
  intro h
  have c : Continuous (fun u => F m i (incl u)) := (F m i).continuous.comp continuous_incl
  rw [updateX, ContinuousMap.add_apply, embed_incl, avg_incl, refX_incl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => track (t + s) 0)
      _ (c.intervalIntegrable ..), add_zero]
  · rw [show startX i.1 = track t 0 from startX_track _ _]
    vector
  rw [uIcc_of_le (pos_nonneg h)]
  exact fun u hu => d u hu.1

/-! ### Fixed points give solutions -/

def X (i : Input) (h : ℝ) :=
  startX i.1 + ∫ u in (0 : ℝ)..h, F m i (incl u)

def bundle (i : Input) (h : ℝ) :=
  startB i.1 + i.1.1 ^ 3 • ∫ u in (0 : ℝ)..h, weight u ^ 2 • G m i (incl u)

def path (i : Input) (h : ℝ) : Scene :=
  ((X m i h, (bundle m i h).1), i.1.2.2.1 + h, (bundle m i h).2)

lemma derivX (i : Input) (h : ℝ) : HasDerivAt (X m i) (F m i (incl h)) h :=
  (deriv_integral ((F m i).continuous.comp continuous_incl) h).const_add _

lemma derivB (i : Input) (h : ℝ) :
    HasDerivAt (bundle m i) (i.1.1 ^ 3 • weight h ^ 2 • G m i (incl h)) h :=
  ((deriv_integral (Kernel.decaying.cin (G m i)) h).const_smul (i.1.1 ^ 3)).const_add (startB i.1)

structure Fixed (i : Input) : Prop where
  adm : Admits m i
  xpos : i.2.1 = updateX m i
  bpos : i.2.2 = updateB m i

namespace Fixed

variable {m} {i : Input} (k : Fixed m i)
include k

lemma block_eq {h : ℝ} (hh : 0 ≤ h) : i.2.2 (incl h) = bundle m i h := by
  rw [k.bpos, updateB, ContinuousMap.add_apply, ContinuousMap.smul_apply, acc_incl, pos_eq hh]
  rfl

lemma probe_eq {h : ℝ} (hh : 0 ≤ h) :
    readout i (incl h) = probe i.1.1 (weight h) (path m i h) := by
  rw [readout_incl, pos_eq hh, k.block_eq hh, k.xpos, updateX,
    ContinuousMap.add_apply, embed_incl, avg_incl, pos_eq hh, ← smul_add]
  rfl

lemma deriv {h : ℝ} (hh : 0 ≤ h) :
    HasDerivAt (path m i) (velocity m i.1.1 (weight h) (path m i h)) h := by
  unfold path
  cd [derivX m i h, derivB m i h]
  rw [k.adm.F_eq, k.adm.G_incl, k.block_eq hh, k.probe_eq hh]
  unfold path velocity probe motion rhsB
  vector

lemma solution : Solution m i.1 (G m i) (path m i) (readout i) where
  init := by simp [path, X, bundle, startB, start]
  anomaly _ := rfl
  probe_eq := k.probe_eq
  stable := k.adm
  deriv := k.deriv
  rhs _ := k.adm.G_incl _
  integral _ := rfl

end Fixed

end Solver

open Solver in
theorem solve (m : Model) {t : ℝ} (ht : 0 < t) :
    ∃ g : TailData → Paths Block, ContDiffAt ℝ ω g (center t) ∧
      ∀ᶠ d in 𝓝 (center t), ∃ x P, Solution m d (g d) x P := by
  have h := admits_ref m ht
  obtain ⟨z, ez, dz, hz⟩ :=
    triangular h.cd_updateX h.cd_updateB (refX_eq m ht) (refB_eq m t)
  rw [← ez] at h
  have d : ContDiffAt ℝ ω (fun a => (a, z a)) (center t) := contDiffAt_id.prodMk dz
  refine ⟨fun a => G m (a, z a), h.cd_G.comp (f := fun a => (a, z a)) _ d, ?_⟩
  filter_upwards [hz, d.continuousAt.eventually h.eventually] with a ha ka
  have f : Fixed m (a, z a) := ⟨ka, ha.1, ha.2⟩
  exact ⟨_, _, f.solution⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Tail

/-!
## From the elliptic solution to physical asymptotics

At positive scale, for feasible launch. We give the path in regularized
phase space via Join (applies through inner contacts). The clock runs to
infinity by a lower bound on the time conversion rate, and we read off
the outer speed limit using conservation of energy.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Tail
open Triple

/-! ### Regularized state -/

def base (e : ℝ) (x : Scene) : Pt 2 := (((e ^ 3)⁻¹ • x.1.1, 0), x.1.2, 0)

def elt (e : ℝ) (x : Scene) := x.2.2.dil e⁻¹

def arg (e : ℝ) (x : Scene) := e⁻¹ * universal x.2

def point (e : ℝ) (x : Scene) :=
  Kepler.point 1 (elt e x).energy (elt e x).axis (elt e x).twist (arg e x)

def glue (m : Model) (e : ℝ) (x : Scene) := m.sys.join m.s (base e x) (point e x)

lemma put_eq (m : Model) (z : Pt 2) (y : Pair) :
    m.sys.put m.s z y = ((z.1.1, y.1), z.2.1, y.2) := by
  have p : m.sys.proj m.s z = (z.1.2, z.2.2) := by
    change binary 2 (m.s.change m.s m.m z) = _
    rw [m.s.change_self m.pos];rfl
  have i (b : Pair) : m.sys.inj m.s b = ((0, b.1), 0, b.2) := m.s.change_self m.pos _
  rw [RegSys.put, RegSys.rest, p, i, i]
  vector

lemma q_eq (m : Model) (t : Split) (z : Pt 2) :
    m.sys.q t z = (m.s.changeQ t m.m z.1).2 := by
  change (m.s.change t m.m z).1.2 = _
  rw [m.s.change_apply]

namespace Fine

variable {m : Model} {e s : ℝ} {x : Scene} (h : Fine m e s x)
include h

lemma einv : e⁻¹ ≠ 0 := inv_ne_zero h.epos.ne'

lemma elem : Kepler.Elem 1 (elt e x).energy (elt e x).axis (elt e x).twist :=
  ((Elem.valid_dil h.einv _).mpr h.elliptic.valid).kepler

lemma valid : (point e x).Valid := h.elem.valid_point _

lemma pair_eq :
    ((point e x).q, (point e x).p) =
      ((encode e x).1.2, (encode e x).2.2) := by
  rw [point, h.elem.q_point, h.elem.p_point]
  change (elt e x).pair (arg e x) = _
  rw [elt, arg, Elem.pair_dil h.einv, inv_pow, inv_inv]
  rfl

lemma domain : m.sys.JoinDom m.s (base e x) (point e x) := by
  refine ⟨h.valid, trivial, fun t ht => ?_⟩
  have eq : (point e x).q = (encode e x).1.2 := congrArg Prod.fst h.pair_eq
  rw [put_eq, q_eq, eq]
  exact Model.apart (X := x.1) (Y := pair x.2) h.epos h.exterior t ht

lemma radius :
    (point e x).radius = e⁻¹ ^ 2 * (A (compact x.2) * √x.2.2.2) := by
  rw [point, h.elem.radius_point, ← h.elliptic.rad_eq]
  exact Elem.rad_dil h.einv ..

lemma glueOrd (ho : Ordinary x) : glue m e x = m.sys.ofOrd (encode e x) := by
  have pos : 0 < (point e x).radius := by
    rw [h.radius]
    exact mul_pos (sq_pos_of_ne_zero h.einv) (mul_pos ho h.elliptic.sqrt)
  rw [glue, m.sys.join_eq_ofOrd _ _ pos, h.pair_eq, put_eq]
  rfl

lemma glueZero (ho : ¬ Ordinary x) :
    m.sys.Good (1 / 2) (glue m e x) ∧ ¬ (glue m e x).Ordinary := by
  have z : A (compact x.2) = 0 := le_antisymm (not_lt.mp ho) h.elliptic.nonneg
  have r : (point e x).radius = 0 := by rw [h.radius, z, zero_mul, mul_zero]
  rw [glue, h.domain.good_join_iff m.valid, h.domain.ordinary_join_iff m.valid, r]
  refine ⟨?_, lt_irrefl _⟩
  have k : (point e x).K (m.sys.k m.s) (elt e x).energy = 0 := by
    rw [show m.sys.k m.s = 1 from m.unit]
    exact h.elem.K_point _
  simpa only [RegSys.Kjoin, Kepler.Point.K, r, mul_zero] using k

lemma glueCont : ContinuousAt (glue m e) x := by
  have b : AnalyticAt ℝ (base e) x := by unfold base; cd
  have d : AnalyticAt ℝ (elt e) x := by unfold elt Elem.dil; cd
  have a : AnalyticAt ℝ (arg e) x := by unfold arg; cd [h.elliptic.cd_universal]
  have p : AnalyticAt ℝ (point e) x :=
    Kepler.analyticAt_point analyticAt_const (by cd [Elem.cd_energy, d]) (by cd [Elem.cd_axis, d])
      (by cd [Elem.cd_twist, d]) a one_pos h.elem.gamma_pos
  exact (m.valid.analyticAt_join b p h.domain (h.eventually.mono fun _ k => k.valid)).continuousAt

end Fine

lemma constant_half {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (df : ∀ u, 0 ≤ u → HasDerivAt f 0 u) {a : ℝ} (ha : 0 ≤ a) :
    f a = f 0 := by
  have h : (∫ _ in (0 : ℝ)..a, (0 : E)) = f a - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by rw [uIcc_of_le ha]; exact fun u hu => df _ hu.1) intervalIntegrable_const
  exact sub_eq_zero.mp (h.symm.trans (by simp))

/-! ### A physical run -/

structure Run (m : Model) (d : TailData) (g : Paths Block) (x : ℝ → Scene)
    (P : Paths Probe) : Prop extends Solution m d g x P where
  scale : 0 < d.1
  cos : Real.cos d.2.2.1 < 1
  sent : m.Feasible (send d)

namespace Run

variable {m : Model} {d : TailData} {g : Paths Block} {x : ℝ → Scene} {P : Paths Probe}
variable (h : Run m d g x P) {a : ℝ}
include h

lemma fine (ha : 0 ≤ a) : Fine m d.1 (weight a) (x a) :=
  ⟨h.probe_eq ha ▸ h.stable _, h.scale, weight_pos a⟩

lemma encode_zero : encode d.1 (x 0) = send d := by
  have k := (h.fine le_rfl).elliptic
  rw [h.init] at k ⊢
  rw [launch_eq d k]
  rfl

lemma ord (ha : 0 ≤ a) (hc : Real.cos (d.2.2.1 + a) < 1) : Ordinary (x a) :=
  (h.fine ha).elliptic.pos_of_cos (by rwa [h.anomaly])

lemma ord_zero : Ordinary (x 0) :=
  h.ord le_rfl (by rw [add_zero]; exact h.cos)

lemma conserved (ha : 0 ≤ a) : value m d.1 (x a) = 1 / 2 := by
  have i (u) (hu : 0 ≤ u) : HasDerivAt (fun s => value m d.1 (x s)) 0 u := by
    cd [h.deriv hu, (h.fine hu).cd_value]
    rw [one_smul, (h.fine hu).conserved]
  rw [constant_half i ha, ← (h.fine le_rfl).H_eq h.ord_zero, h.encode_zero]
  exact h.sent.2

lemma feasible (ha : 0 ≤ a) (ho : Ordinary (x a)) : m.Feasible (encode d.1 (x a)) :=
  ⟨(h.fine ha).mem ho, ((h.fine ha).H_eq ho).trans (h.conserved ha)⟩

/-! ### Time and its lower bound -/

def speed (_h : Run m d g x P) (u : ℝ) := rate m (P (incl u)) / d.1 ^ 3
def time (u : ℝ) := ∫ s in (0 : ℝ)..u, h.speed s

lemma cube : 0 < d.1 ^ 3 := pow_pos h.scale _

lemma dtime (u) : HasDerivAt h.time (h.speed u) u := by
  refine deriv_integral (continuous_iff_continuousAt.mpr (fun v => ?_)) u
  exact (((h.stable _).cd_rate.continuousAt.comp P.continuous.continuousAt).comp
    continuous_incl.continuousAt).div_const _

lemma time_zero : h.time 0 = 0 := by simp [time]

lemma slack : MonotoneOn (fun u => h.time u - radial (d.2.2.1 + u) / (4 * d.1 ^ 3)) (Ici 0) := by
  have dt (u) : HasDerivAt (fun s => h.time s - radial (d.2.2.1 + s) / (4 * d.1 ^ 3))
      (h.speed u - (1 - Real.cos (d.2.2.1 + u)) / (4 * d.1 ^ 3)) u :=
    (h.dtime u).sub (((radial_deriv _).comp_const_add _ _).div_const _)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun u _ => (dt u).continuousAt.continuousWithinAt)
    (fun u _ => (dt u).hasDerivWithinAt) (fun u hu => ?_)
  have g : 0 ≤ u := interior_subset hu
  rw [← h.anomaly, speed, h.probe_eq g]
  est [h.cube, (h.fine g).rate_lower]

lemma mono : StrictMonoOn h.time (Ici 0) := by
  intro u hu v hv l
  est [h.slack hu hv l.le, radial_mono (add_lt_add_right l d.2.2.1), h.cube]

lemma top : Tendsto h.time atTop atTop := by
  have a : Tendsto (fun u => radial (d.2.2.1 + u) / (4 * d.1 ^ 3)) atTop atTop :=
    (radial_top.comp (tendsto_atTop_add_const_left _ _ tendsto_id)).atTop_div_const
      (mul_pos (by norm_num) h.cube)
  let s := h.time 0 - radial (d.2.2.1 + 0) / (4 * d.1 ^ 3)
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ s a)
  filter_upwards [eventually_ge_atTop 0] with u hu
  exact le_sub_iff_add_le.mp (h.slack self_mem_Ici hu hu)

lemma pass (ha : 0 ≤ a) (ho : Ordinary (x a)) :
    m.s.Pass m.m (h.time a) (send d) (encode d.1 (x a)) := by
  rw [← h.encode_zero, show h.time a = h.time a - h.time 0 by rw [h.time_zero, sub_zero]]
  refine Model.pass (f := fun u => encode d.1 (x u)) (g := fun u => glue m d.1 (x u))
    (reg := fun u => Ordinary (x u)) ordConnected_Ici
    (fun u _ => (h.dtime u).continuousAt.continuousWithinAt) h.mono.injOn ?_
    (fun _ hu k => ⟨h.feasible hu k, (h.fine hu).glueOrd k⟩)
    (fun _ hu k => (h.fine hu).glueZero k) ?_ ?_ self_mem_Ici h.ord_zero ha ho
  · exact fun _ hu => ((h.fine hu).glueCont.comp (h.deriv hu).continuousAt).continuousWithinAt
  · intro u hu
    filter_upwards [self_mem_nhdsWithin, (cos_punctured d.2.2.1 u).filter_mono nhdsWithin_le_nhds]
      with v hv cv
    exact fun n => h.ord hv (cv n)
  · intro u hu k
    refine ⟨_, ?_, (h.dtime u).hasDerivWithinAt, HasDerivAt.hasDerivWithinAt ?_⟩
    · rw [speed, h.probe_eq hu]
      exact (div_pos ((h.fine hu).rate_pos k) h.cube).ne'
    cd [h.deriv hu, (h.fine hu).cd_encode k]
    rw [one_smul, (h.fine hu).reconstruction k, speed, h.probe_eq hu]

/-! ### Limits -/

lemma grav_limit :
    Tendsto (fun a => weight a * grav m (P (incl a))) atTop (𝓝 0) := by
  let r : Paths ℝ := ⟨grav m ∘ P, continuous_iff_continuousAt.mpr fun y =>
    (h.stable y).cd_grav.continuousAt.comp P.continuous.continuousAt⟩
  exact tends_weight.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (.of_forall fun a => r.norm_coe_le_norm (incl a)))

lemma binding_limit :
    Tendsto (fun a => binding (block (x a))) atTop (𝓝 (1 + d.1 ^ 3 * binding (total g))) := by
  have i : Tendsto (fun a => block (x a)) atTop (𝓝 (startB d + d.1 ^ 3 • total g)) := by
    simp only [h.integral]
    exact tendsto_const_nhds.add (tendsto_const_nhds.smul (tends_total g))
  have t := binding.continuous.continuousAt.tendsto.comp i
  rw [map_add, map_smul] at t
  exact t

lemma limit :
    Tendsto (fun a => ‖(encode d.1 (x a)).2.1‖ ^ 2) atTop
      (𝓝 (1 + d.1 ^ 2 * (1 + d.1 ^ 3 * binding (total g)))) := by
  have t := ((h.binding_limit.const_mul (d.1 ^ 2)).const_add 1).add
    (h.grav_limit.const_mul (2 * d.1 ^ 3))
  rw [mul_zero, add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with a ha
  have v := h.conserved ha
  simp only [value_aux _ _ (weight_pos a), ← h.probe_eq ha, real_inner_self_eq_norm_sq] at v
  change 1 + d.1 ^ 2 * (x a).2.2.2 + _ = ‖(x a).1.2‖ ^ 2
  vector [v]

lemma detect :
    Detect m.s m.m (send d) (d.1 ^ 2 * (1 + d.1 ^ 3 * binding (total g))) := by
  let u (n : ℕ) : ℝ := n * (2 * Real.pi)
  have t : Tendsto u atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  refine ⟨_, _, ?_, h.top.comp t, h.limit.comp t⟩
  intro n
  have pos : 0 ≤ u n := by unfold u; positivity
  exact h.pass pos (h.ord pos (by unfold u; rw [Real.cos_add_nat_mul_two_pi]; exact h.cos))

end Run

theorem Solution.detect {m : Model} {d : TailData} {g : Paths Block}
    {x : ℝ → Scene} {P : Paths Probe} (h : Solution m d g x P)
    (he : 0 < d.1) (ht : d.2.2.1 ∈ Ioo 0 1) (hf : m.Feasible (send d)) :
    Detect m.s m.m (send d) (d.1 ^ 2 * (1 + d.1 ^ 3 * binding (total g))) :=
  (Run.mk h he (cos_small ht.1 ht.2) hf).detect

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Tail

/-!
## The Melnikov contribution

At zero scale, the solution of the tail problem gives the quadrupole
work integral. We can differentiate under the integral via our smooth
map into bounded paths. All of this applies for any fixed positive lower
anomaly in (0, 1); analysis of the resulting *explicit integral* as
that lower cutoff goes to zero is a separate task.

Here we also assemble the full tail result.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
open Triple

namespace Tail

/-! ### Quadrupole -/

def factor (m : Model) := m.m m.s.c * √(m.s.xMode.red m.m) ^ 3

lemma factor_pos (m : Model) : 0 < factor m :=
  mul_pos (m.pos _) (pow_pos (Real.sqrt_pos.2 (m.s.xMode_red_pos m.pos)) _)

def quad (X Y : V 2) := 3 * ⟪X, Y⟫ ^ 2 * (‖X‖ ^ 5)⁻¹ - ⟪Y, Y⟫ * (‖X‖ ^ 3)⁻¹

def work (X Y Z : V 2) := 6 * ⟪X, Y⟫ * ⟪X, Z⟫ / ‖X‖ ^ 5 - 2 * ⟪Y, Z⟫ / ‖X‖ ^ 3

lemma tidal_zero (m : Model) {s : ℝ} (hs : 0 < s) (X : V 2) (p : PE) :
    s ^ 3 * tidal m (0, s • X, p) = (factor m / 2) * quad X (Y p) := by
  simp only [tidal, Model.tide, m.s.outerRem_zero m.pos,
    norm_smul, Real.norm_of_nonneg hs.le, factor, quad, real_inner_self_eq_norm_sq]
  vector [hs]

lemma deriv_quad {y : ℝ → V 2} {v a} (dy : HasDerivAt y v a) (X : V 2) :
    HasDerivAt (fun u => quad X (y u)) (work X (y a) v) a := by
  unfold quad work
  cd [dy]; vector

def dY (p : FP.Param) (a : ℝ) :=
  Real.sin a • (initial p).axis - Real.cos a • (initial p).twist

lemma Y_initial (p : FP.Param) (a : ℝ) :
    Y (compact (a, initial p)) =
      ((initial p).ecc - Real.cos a) • (initial p).axis - Real.sin a • (initial p).twist := by
  simp [Y, compact, pulse, initial]

lemma deriv_Y (p : FP.Param) (a : ℝ) :
    HasDerivAt (fun u => Y (compact (u, initial p))) (dY p a) a := by
  simp only [Y_initial, dY]
  cd
  vector

lemma K_zero {m : Model} {s : ℝ} (hs : 0 < s) {X : V 2} {p : FP.Param} {a : ℝ}
    (h : Clear m (0, s • X, compact (a, initial p))) :
    s ^ 3 * K m (0, s • X, compact (a, initial p)) (1, 0) =
      (factor m / 2) * work X (Y (compact (a, initial p))) (dY p a) := by
  have d : HasDerivAt (fun u => tidal m (0, s • X, compact (u, initial p)))
      (K m (0, s • X, compact (a, initial p)) (1, 0)) a := by
    cd [cd_compact, h.cd_tidal]
    rw [compact_deriv]
    rfl
  have ds := d.const_mul (s ^ 3)
  simp only [tidal_zero m hs] at ds
  exact ds.unique ((deriv_quad (deriv_Y p a) X).const_mul _)

def plane (v : ℝ × ℝ) := v.1 • dir 0 + v.2 • tans 0

lemma dot_eq (u v : ℝ × ℝ) : FP.dot u v = ⟪plane u, plane v⟫ := by
  unfold plane FP.dot
  vector [inner_dir 0, inner_tans 0, inner_dir_tans 0]

lemma rot_eq (θ : ℝ) (v : ℝ × ℝ) :
    plane (FP.rot θ v) = v.1 • dir θ + v.2 • tans θ := by
  rw [plane, dir_zero, tans_zero, dir_eq, tans_eq]
  unfold FP.rot
  dsimp only
  vector

lemma work_eq (p : FP.Param) (a : ℝ) :
    work (track a p) (Y (compact (a, initial p))) (dY p a) = FP.work a p := by
  rw [Y_initial, track, clock_initial]
  simp only [work, FP.work, dot_eq, rot_eq, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), dY, Elem.axis, Elem.twist, Elem.ecc, initial, one_mul]
  unfold plane
  simp only [sub_eq_add_neg, neg_mul, neg_smul, smul_smul,
    mul_comm p.1.2 (Real.sin a), mul_comm p.1.2 (Real.cos a)]

lemma rhs_zero {m : Model} {s : ℝ} (hs : 0 < s) {p : FP.Param} {a : ℝ}
    (h : Clear m (0, s • track a p, compact (a, initial p))) :
    s ^ 2 * binding (rhsB m s (0, s • track a p, compact (a, initial p))) =
      -factor m * FP.work a p := by
  let z : Probe := (0, s • track a p, compact (a, initial p))
  change s ^ 2 * (s * (-2 * K m z (1, 0) / den m z)) = _
  unfold z
  rw [den_zero, ← work_eq]
  vector [K_zero hs h]

/-! ### Solution on the limiting face -/

namespace Solution

variable {m : Model} {t : ℝ} {p : FP.Param} {g : Paths Block} {x : ℝ → Scene} {P : Paths Probe}
variable (h : Solution m (0, 1, t, p) g x P)
include h

lemma fixed (u : ℝ) : block (x u) = (dir 0, initial p) := by
  simp [h.integral, startB, startU]

lemma ell (u : ℝ) : (x u).2 = (t + u, initial p) :=
  Prod.ext (h.anomaly u) (by have k := congrArg Prod.snd (h.fixed u); exact k)

lemma outer {a} (ha : 0 ≤ a) : (x a).1.1 = track (t + a) p := by
  have d (u) (hu : 0 ≤ u) : HasDerivAt (fun v => (x v).1.1 - track (t + v) p) 0 u := by
    have eq : (x u).1.2 = dir 0 := congrArg Prod.fst (h.fixed u)
    have du : HasDerivAt (fun v => (x v).1.1) (A (compact (t + u, initial p)) • dir 0) u := by
      cd [h.deriv hu]
      rw [one_smul]
      simp only [velocity, rate, probe, zero_mul, den_zero, div_one, eq, h.ell]
    simpa only [sub_self] using! du.sub (deriv_track t u p)
  apply sub_eq_zero.mp
  rw [constant_half d ha, h.init]
  simp [start, startX_track]

lemma coefficient {a} (ha : 0 ≤ a) :
    weight a ^ 2 * binding (g (incl a)) = -factor m * FP.work (t + a) p := by
  have c := (h.stable (incl a)).toClear
  rw [h.rhs ha]
  simp only [h.probe_eq ha, probe, h.outer ha, h.ell, zero_mul] at c ⊢
  exact rhs_zero (weight_pos _) c

end Solution

/-! ### Passing derivatives through the integral -/

lemma order_test (i : FP.Test) :
    (∃ u, ∀ f, i.diff f = fderiv ℝ f 0 u) ∨
      ∃ u v, ∀ f, i.diff f = fderiv ℝ (fderiv ℝ f) 0 u v := by
  cases i
  case τ => exact .inl ⟨_, fun _ => rfl⟩
  all_goals exact .inr ⟨_, _, fun _ => rfl⟩

lemma lift_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : FP.Param → E} (d : ContDiffAt ℝ 2 g 0) (i : FP.Test) :
    ∃ z : E, ∀ (L : E →L[ℝ] ℝ) (f : FP.Param → ℝ), f =ᶠ[𝓝 0] L ∘ g →
      i.diff f = L z := by
  rcases order_test i with ⟨u, hu⟩ | ⟨u, v, hu⟩
  · refine ⟨fderiv ℝ g 0 u, fun L f eq => ?_⟩
    rw [hu, eq.fderiv_eq, fderiv_comp _ L.differentiableAt (d.differentiableAt (by decide)), L.fderiv]
    rfl
  · refine ⟨fderiv ℝ (fderiv ℝ g) 0 u v, fun L f eq => ?_⟩
    rw [hu, eq.fderiv.fderiv_eq, hessian_post L d]

lemma cutoff_eq (i : FP.Test) (t : ℝ) :
    i.cutoff t = ∫ a in Ioi (0 : ℝ), i.diff (FP.work (t + a)) := by
  have pre : (fun x => t + x) ⁻¹' Ioi t = Ioi 0 := by ext; simp
  rw [FP.Test.cutoff, ← (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft t).measurableEmbedding, pre]

lemma test_integral {g : FP.Param → Paths Block} (d : ContDiffAt ℝ 2 g 0)
    {t B : ℝ} (hB : B ≠ 0)
    (h : ∀ᶠ p in 𝓝 0, ∀ a, 0 ≤ a →
      weight a ^ 2 * binding (g p (incl a)) = B * FP.work (t + a) p)
    (i : FP.Test) :
    i.diff (fun p => binding (total (g p))) = B * i.cutoff t := by
  obtain ⟨z, hz⟩ := lift_test d i
  have f : i.diff (fun p => binding (total (g p))) = binding (total z) :=
    hz (binding.comp total) _ .rfl
  rw [f, total_eq, ← binding.integral_comp_comm (acc_integrable z),
    cutoff_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
  let L := (weight a ^ 2 / B) • binding.comp (ContinuousMap.evalCLM ℝ (incl a))
  have le (v : Paths Block) : L v = (weight a ^ 2 / B) * binding (v (incl a)) := rfl
  have w := hz L (FP.work (t + a)) (by
    filter_upwards [h] with p hp
    rw [Function.comp_apply, le]
    vector [hp a (le_of_lt ha), hB])
  rw [map_smul, w, le]
  vector [hB]

end Tail

open Tail in
public theorem late (m : Model) : Tail m := by
  have b := neg_ne_zero.mpr (factor_pos m).ne'
  refine ⟨_, b, fun t ht hs => ?_⟩
  obtain ⟨g, d, h⟩ := solve m ht
  change ContDiffAt ℝ ω g (0, 1, t, 0) at d
  refine ⟨fun a => binding (total (g a)), by cd [d], ?_, ?_⟩
  · refine test_integral (g := fun p => g (0, 1, t, p)) (by cd [d]) b ?_
    have c : Tendsto (fun p => (0, 1, t, p)) (𝓝 0) (𝓝 (center t)) := by
      unfold Tail.center
      exact (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
        continuous_id'))).tendsto _
    filter_upwards [c.eventually h] with p hp
    obtain ⟨x, P, k⟩ := hp
    exact fun _ ha => k.coefficient ha
  · filter_upwards [h, continuous_snd.snd.fst.continuousAt.eventually (Ioo_mem_nhds ht hs)]
      with a ha ka
    obtain ⟨x, P, k⟩ := ha
    exact fun he => k.detect he ka

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
