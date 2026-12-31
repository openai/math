module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open Stabilization

/-!
# Emitter and receiver for a pole test

The border consists of smooth actuator pulses `emit` (columns), and
sensor pulses `recv` (rows). We accumulate actuator pulses with twist
weights. Reading a solution uses the unfolded sensor directly, which
is compactly supported in time.

See in particular IV.Hm5. For convenience we use smooth sensors
(e.g. mollify finitely many point readings).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching

open EAlg Set
open scoped Cx

local notation "Fields" => Ground (Ten ℝ)

/-- One template per column. `eps` is the size of obstruction
variation we're aiming to realize by the gain matrix. -/
structure Emitter (d : ℕ) where
  eps : ℝ
  emit : Fin d → Fields
  width : ℝ
  deriving Inhabited

/-- One template per row. -/
structure Receiver (d : ℕ) where
  recv : Fin d → Fields
  deriving Inhabited

variable {d : ℕ}

structure Emitter.Good (a : Emitter d) : Prop where
  smooth (i : Fin d) : Ha.Profile ⊤ (a.emit i)
  duration (i : Fin d) (t : ℝ) (ht : a.width < |t|) : a.emit i t = 0
  eps_pos : 0 < a.eps
  eps_small : a.eps < 1 / (10000 * ((d:ℝ)+1))

structure Receiver.Good (a : Receiver d) : Prop where
  smooth (i : Fin d) : Ha.Profile ⊤ (a.recv i)
  duration : ∃ R, ∀ (i : Fin d) (t : ℝ), R < |t| → a.recv i t = 0

namespace Emitter

/-- Indices that can contribute at time t. -/
def times (a : Emitter d) (P t : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(t-a.width)/P⌉ ⌊(t+a.width)/P⌋

/-- Twisted accumulation of actuator pulses in shrinking time.
Each probe evaluation at time t is a genuinely finite sum. -/
def send (a : Emitter d) (P : ℝ) (z : ℂ) :
    Cx (V d) →ₗ[ℂ] Cx Fields where
  toFun c := Cx.ofLinear {
    toFun w t := ∑ n ∈ a.times P t, ∑ i, c (w * z^n) i • a.emit i (t - n*P)
    map_add' w u := by funext t; simp [add_mul, add_smul, Finset.sum_add_distrib]
    map_smul' r w := by
      funext t
      simp only [smul_mul_assoc, map_smul, Pi.smul_apply, RingHom.id_apply, smul_assoc,
        Finset.smul_sum] }
  map_add' _ _ := Cx.ext fun _ => by
    funext t; simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := Cx.ext fun _ => by
    funext t; simp [mul_right_comm]

theorem send_apply (a : Emitter d) (P : ℝ) (z : ℂ) (c : Cx (V d)) (w : ℂ) (t : ℝ) :
    a.send P z c w t =
      ∑ n ∈ a.times P t, ∑ i, c (w * z^n) i • a.emit i (t - n*P) := rfl

end Emitter

namespace Receiver

/-- Ordinary reading before totalization. -/
def integral (a : Receiver d) (u : Fields) : V d :=
  fun i => ∫ t, ∫ x in Ha.cube, a.recv i t x ⬝ᵥ u t x

open MeasureTheory

/-- The nested integral can be taken literally. -/
def Reads (a : Receiver d) (u : Fields) : Prop :=
  ∀ i, (∀ t, Integrable (fun x => a.recv i t x ⬝ᵥ u t x) (volume.restrict Ha.cube)) ∧
    Integrable (fun t => ∫ x in Ha.cube, a.recv i t x ⬝ᵥ u t x)

/-- Readings as linear operator (arbitrarily totalized). -/
def read (a : Receiver d) : Fields →ₗ[ℝ] V d :=
  letI : Nonempty (Fields →ₗ[ℝ] V d) := ⟨0⟩
  Classical.epsilon fun L => ∀ u, a.Reads u → L u = a.integral u

end Receiver

/-- Ideal obstruction response for the i-th reading. -/
def ideal (P ε : ℝ) (z : ℂ) (x : Mat d) (i : Fin d) : Cx (V d) :=
  (z / sun P - 1) • Cx.single (Pi.single i 1) + ε • Cx.single (fun j => x j i)

/-! ## API for pole actuators and sensors -/

open Stabilization.Branching.Ha
open scoped Topology ContDiff

namespace Emitter

variable {a : Emitter d} {P : ℝ}

theorem mem_times (hP : 0 < P) {t : ℝ} {n : ℤ} :
    n ∈ a.times P t ↔ |t - n*P| ≤ a.width := by
  rw [times, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hP, le_div_iff₀ hP, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem send_twist (a : Emitter d) (hP : 0 < P) {z : ℂ} (hz : z ≠ 0)
    (c : Cx (V d)) : Cx.Twist P z (a.send P z c) := by
  intro w t
  rw [send_apply, send_apply]
  have shift (n : ℤ) : t + P - ↑(1+n) * P = t - ↑n * P := by push_cast; ring
  symm
  refine Finset.sum_bij' (fun n _ => 1+n) (fun n _ => n-1) ?_ ?_
    (by intros; omega) (by intros; omega) ?_
  · intro n hn
    rw [mem_times hP, shift]
    exact (mem_times hP).mp hn
  · intro n hn
    rw [mem_times hP, ← shift, add_sub_cancel]
    exact (mem_times hP).mp hn
  · intro n _
    rw [shift, zpow_add₀ hz, zpow_one, mul_assoc]

def Short (a : Emitter d) :=
  ∀ i t, a.width < |t| → a.emit i t = 0

theorem Good.short (ha : a.Good) : a.Short := ha.duration

/-- Local sum formula; use e.g. with a fixed range `[-N,N]` on bounded
time windows. -/
theorem Short.send_eq (ha : a.Short) (hP : 0 < P) (z : ℂ) (c : Cx (V d)) (w : ℂ) (t : ℝ)
    (s : Finset ℤ) (hs : ∀ n : ℤ, |t - n * P| ≤ a.width → n ∈ s) :
    a.send P z c w t = ∑ n ∈ s, ∑ i, c (w * z^n) i • a.emit i (t - n*P) := by
  rw [send_apply]
  refine Finset.sum_subset (fun n hn => hs n ((mem_times hP).mp hn)) ?_
  intro n _ hn
  rw [mem_times hP, not_le] at hn
  simp [ha _ _ hn]

theorem Good.send_eq (ha : a.Good) (hP : 0 < P) (z : ℂ) (c : Cx (V d)) (w : ℂ) (t : ℝ)
    (s : Finset ℤ) (hs : ∀ n : ℤ, |t - n * P| ≤ a.width → n ∈ s) :
    a.send P z c w t = ∑ n ∈ s, ∑ i, c (w * z^n) i • a.emit i (t - n*P) :=
  ha.short.send_eq hP z c w t s hs

/-- One range of indices, for the time slab of radius R. -/
theorem window (hP : 0 < P) (R W : ℝ) :
    ∃ s : Finset ℤ, ∀ t : ℝ, |t| ≤ R → ∀ n : ℤ, |t - n * P| ≤ W → n ∈ s := by
  refine ⟨Finset.Icc ⌈(-R-W)/P⌉ ⌊(R+W)/P⌋, ?_⟩
  intro t ht n hn
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hP, le_div_iff₀ hP]
  rw [abs_le] at ht hn
  constructor <;> linarith

theorem indices (a : Emitter d) (hP : 0 < P) (R : ℝ) :
    ∃ s : Finset ℤ, ∀ t : ℝ, |t| ≤ R → ∀ n : ℤ, |t - n * P| ≤ a.width → n ∈ s :=
  window hP R _

theorem Short.germ (ha : a.Short) (hP : 0 < P) {R} {p : V 4} (hp : |p 0| < R)
    {s : Finset ℤ} (hs : ∀ t : ℝ, |t| ≤ R → ∀ n : ℤ, |t - n * P| ≤ a.width → n ∈ s)
    (z : ℂ) (c : Cx (V d)) (w : ℂ) :
    (a.send P z c w).uncurry =ᶠ[𝓝 p] fun x =>
      ∑ n ∈ s, ∑ i, c (w * z^n) i • (a.emit i).uncurry (-tx (n*P) 0 + x) := by
  filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds hp)] with x hx
  rw [Ground.uncurry, ha.send_eq hP z c w _ s (hs _ (le_of_lt hx))]
  have hs (y z : V 4) : sp (-y+z) = -sp y + sp z := rfl
  simp [Ground.uncurry, hs, sub_eq_neg_add]

theorem send_per (h : ∀ i t, Micro.TPer (a.emit i t))
    (P : ℝ) (z : ℂ) (c : Cx (V d)) (w : ℂ) (t : ℝ) :
    Micro.TPer (a.send P z c w t) := by
  intro x k
  rw [send_apply]
  simp [h _ _ x k]

theorem Short.send_profile (ha : a.Short) {k : ℕ∞} (h : ∀ i, Profile k (a.emit i))
    (hP : 0 < P) (z : ℂ) (c : Cx (V d)) (w : ℂ) :
    Profile k (a.send P z c w) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_, send_per (fun i => (h i).per) P z c w⟩
  obtain ⟨s, hs⟩ := a.indices hP (|p 0|+1)
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (ha.germ hP (lt_add_of_pos_right _ zero_lt_one) hs z c w)
  exact (ContDiff.sum fun _ _ => .sum fun i _ =>
    ((h i).cd.comp (contDiff_const.add contDiff_id)).const_smul _).contDiffAt

theorem Good.send_profile (ha : a.Good) (hP : 0 < P) (z : ℂ) (c : Cx (V d)) (w : ℂ) :
    Profile ⊤ (a.send P z c w) :=
  ha.short.send_profile ha.smooth hP z c w

/-- Real forcing template for a real multiplier. -/
def sendReal (a : Emitter d) (P z : ℝ) : V d →ₗ[ℝ] Fields where
  toFun c := a.send P z (Cx.single c) 1
  map_add' := by intros; rw [map_add, map_add]; rfl
  map_smul' := by intros; rw [map_smul, LinearMap.map_smul_of_tower]; rfl

theorem send_real (a : Emitter d) (P z : ℝ) (c : Cx (V d)) (w : ℂ) :
    a.send P z c w = a.sendReal P z (c w) := by
  change _ = a.send _ _ _ 1
  have e (x : ℝ) : w * (x:ℂ) = x • w := by rw [mul_comm, Complex.real_smul]
  funext t
  simp only [send_apply, ← Complex.ofReal_zpow, e, map_smul, Cx.single_apply, one_mul,
    Complex.ofReal_re]

end Emitter

namespace Receiver
open SmoothBranching.Extensions

open MeasureTheory

private theorem extendIntegral {α : Type} [MeasurableSpace α] (μ : Measure α) :
    ∃ L : (α → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f μ → L f = ∫ x, f x ∂μ := by
  let D : Submodule ℝ (α → ℝ) := {
    carrier := {f | Integrable f μ}
    zero_mem' := integrable_zero _ _ _
    add_mem' := Integrable.add
    smul_mem' := fun c _ hf => Integrable.smul c hf }
  let i : D →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f.val x ∂μ
    map_add' := fun f g => integral_add f.2 g.2
    map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨L, h⟩ := i.exists_extend
  exact ⟨L, fun f hf => DFunLike.congr_fun h ⟨f, hf⟩⟩

theorem read_eq (a : Receiver d) {u : Fields} (hu : a.Reads u) :
    a.read u = a.integral u := by
  obtain ⟨L, hL⟩ := extendIntegral (α := ℝ) volume
  obtain ⟨J, hJ⟩ := extendIntegral (volume.restrict cube)
  let F : Fields →ₗ[ℝ] V d := {
    toFun := fun v i => L (fun t => J (fun x => a.recv i t x ⬝ᵥ v t x))
    map_add' := by
      intro v w
      funext i
      rw [Pi.add_apply, ← map_add]
      congr 1; funext t
      simp only [Pi.add_apply]
      rw [← map_add]
      congr 1; funext x; exact dotProduct_add _ _ _
    map_smul' := by
      intro c v
      funext i
      rw [RingHom.id_apply, Pi.smul_apply, ← map_smul]
      congr 1; funext t
      simp only [Pi.smul_apply]
      rw [← map_smul]
      congr 1; funext x; exact dotProduct_smul _ _ _ }
  have h : ∃ F : Fields →ₗ[ℝ] V d, ∀ v, a.Reads v → F v = a.integral v := by
    refine ⟨F, fun v hv => funext fun i => ?_⟩
    change L _ = _
    rw [integral, ← hL _ (hv i).2]
    exact congrArg L (funext fun t => hJ _ ((hv i).1 t))
  exact Classical.epsilon_spec h u hu

variable {a : Receiver d}

theorem Good.reads (ha : a.Good) {u : Fields} (hu : Continuous u.uncurry) :
    a.Reads u := by
  intro i
  have hK : IsCompact cube := isCompact_closedBall _ _
  let f := fun t x => a.recv i t x ⬝ᵥ u t x
  have hf : Continuous (Function.uncurry f) := by
    simpa [Function.comp_def, Ground.uncurry] using!
      ((ha.smooth i).cd.continuous.dotProduct hu).comp
        (continuous_fst.tx continuous_snd)
  constructor
  · intro t
    have ct : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
    exact ct.continuousOn.integrableOn_compact hK
  · apply (continuous_parametric_integral_of_continuous hf hK).integrable_of_hasCompactSupport
    obtain ⟨R, hR⟩ := ha.duration
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc
    intro t ht
    apply abs_le.mp
    by_contra! h
    exact ht (by simp [f, hR i t h])

theorem Good.read_eq (ha : a.Good) {u : Fields} (hu : Continuous u.uncurry) :
    a.read u = a.integral u := a.read_eq (ha.reads hu)

/-!
## Support and boundedness of a reading

Even the totalized linear map is supported on the sensor support,
since a field vanishing there has well-defined (zero) integral.
-/

/-- No regularity needed. -/
theorem read_congr {u v : Fields}
    (h : ∀ i t, ∀ x ∈ cube, a.recv i t x ≠ 0 → u t x = v t x) :
    a.read u = a.read v := by
  have hz (i : Fin d) (t : ℝ) :
      (fun x => a.recv i t x ⬝ᵥ (u - v) t x) =ᵐ[volume.restrict cube] fun _ => 0 := by
    have hk : IsCompact cube := isCompact_closedBall _ _
    apply (ae_restrict_mem hk.measurableSet).mono
    intro x hx
    change a.recv i t x ⬝ᵥ (u t x - v t x) = 0
    by_cases he : a.recv i t x = 0
    · rw [he, zero_dotProduct]
    · rw [h i t x hx he, sub_self, dotProduct_zero]
  have ht (i : Fin d) (t : ℝ) : ∫ x in cube, a.recv i t x ⬝ᵥ (u - v) t x = 0 := by
    rw [integral_congr_ae (hz i t), integral_zero]
  have hr : a.Reads (u - v) := fun i =>
    ⟨fun t => (integrable_zero _ _ _).congr (hz i t).symm,
      by simp only [ht]; exact integrable_zero _ _ _⟩
  rw [← sub_eq_zero, ← map_sub, a.read_eq hr]
  funext i
  rw [integral, Pi.zero_apply]
  simp only [ht, integral_zero]

theorem Good.read_bound (ha : a.Good) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fields) (M : ℝ), Continuous u.uncurry → 0 ≤ M →
      (∀ i t, ∀ x ∈ cube, a.recv i t x ≠ 0 → ‖u t x‖ ≤ M) → ‖a.read u‖ ≤ C * M := by
  obtain ⟨R, hR⟩ := ha.duration
  let T := Icc (-R) R
  have ht : IsCompact T := isCompact_Icc
  have hk : IsCompact cube := isCompact_closedBall _ _
  have hc : Continuous fun p : ℝ × V 3 => fun i => a.recv i p.1 p.2 := by
    refine continuous_pi fun i => ?_
    simpa [Function.comp_def, Ground.uncurry] using!
      (ha.smooth i).cd.continuous.comp (continuous_fst.tx continuous_snd)
  obtain ⟨B, hB⟩ := (ht.prod hk).exists_bound_of_continuousOn hc.continuousOn
  let L := (Fintype.card SymIx : ℝ) * |B|
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  let C := L * volume.real cube * volume.real T
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg hL measureReal_nonneg) measureReal_nonneg
  refine ⟨C, hC, fun u M hu hm hb => (pi_norm_le_iff_of_nonneg (mul_nonneg hC hm)).mpr ?_⟩
  intro i
  have hz (t) (h : t ∉ T) : ∫ x in cube, a.recv i t x ⬝ᵥ u t x = 0 := by
    rw [hR i t (lt_of_not_ge fun g => h (abs_le.mp g))]
    simp only [Pi.zero_apply, zero_dotProduct, integral_zero]
  rw [ha.read_eq hu, integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  dsimp only [C]
  rw [mul_right_comm _ _ M, mul_right_comm L _ M]
  refine norm_setIntegral_le_of_norm_le_const ht.measure_lt_top (fun t h =>
    norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (fun x hx => ?_))
  by_cases he : a.recv i t x = 0
  · rw [he, zero_dotProduct, norm_zero]; exact mul_nonneg hL hm
  have hs := (pi_norm_le_iff_of_nonneg (abs_nonneg B)).mp
    ((hB (t, x) ⟨h, hx⟩).trans (le_abs_self _)) i
  have eq : L * M = ∑ _ : SymIx, |B| * M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [eq]
  apply norm_sum_le_of_le
  intro j _
  rw [norm_mul]
  exact mul_le_mul ((norm_le_pi_norm _ j).trans hs)
    ((norm_le_pi_norm _ j).trans (hb i t x hx he)) (norm_nonneg _) (abs_nonneg _)

end Receiver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
