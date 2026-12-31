module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Chip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvGronwall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Solution engine for the analog system (I5–6)

Solve a linear ODE in Banach space season by season and bootstrap
regularity conditionally on zero-order bounds. Then obtain those bounds
by a normalization argument comparing to the collapsed system. We abstract away the
realization of the integral operators via kernels.

Main parameters: the ordinary `Chip` (seam state space `U`,
node index `I`); the ordinary `Engine` with memory space `Q`; the
internal device law `L` with pulse durations `δ`. Main unknowns:
seam state `x n`, memory `Z n i t`; seasons indexed by ℕ. The
incoming signal, calculated by applying `read`, is an *angular test
function* (`Test`) at each time and node. `Mixer` abstracts this
reading operation; we'll also use it to read with different input /
output types.

Entrypoints:

* `Engine.run`: exists seam state and memory;
* `Engine.Regular.bootstrap` + `Mixer.Regular.read`: symbol estimates
  given order-zero control;
* `Engine.stable`: order-zero control, via pulse analysis
  (`Engine.Normalized.pulse`, then `.tracking` for the collapsed net).

These are applied in `Solve` at a scale of memory spaces: roughly
the duals of spaces of more and more regular test functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.DeviceSolve

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology

-- Normalize operator-space instances for these proofs heavy on nested duals.

namespace OperatorCache
@[expose] public section

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

@[reducible] scoped instance (priority := 2000) : NormedAddCommGroup (A →L[ℝ] B) :=
  inferInstance

@[reducible] scoped instance (priority := 2000) : NormedSpace ℝ (A →L[ℝ] B) :=
  inferInstance

@[reducible] scoped instance (priority := 2000) : Module ℝ (A →L[ℝ] B) :=
  NormedSpace.toModule

end
end OperatorCache

open scoped OperatorCache

variable {U I Q : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : Chip U I}
variable {X S ι : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S]

@[expose] public section

/-! ### Circuit abstraction -/

abbrev Trace (I X S : Type) := ℕ → I → X → S

/-- Banach memory trajectory, restarted each season. -/
abbrev Memory (I Q : Type) := Trace I ℝ Q

abbrev Input (I : Type) := Trace I ℝ Test

/-- Operators to read incoming signal from seam state and
Banach memory. Used at `X` = time, `S` = angular test space for the
evolution; also `X` = label, `S` = scalars to produce final signal. -/
structure Mixer (U I Q X S : Type)
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup S] [NormedSpace ℝ S] where
  hear : I → X → U →L[ℝ] S
  wire : ℕ → I → I → X → Q →L[ℝ] S

/-- End-of-season memory. -/
def finalMem (b : Chip U I) (Z : Memory I Q) (n : ℕ) (i : I) : Q := Z n i b.period

namespace Mixer

variable (M : Mixer U I Q X S)

section
variable [Fintype I]

/-- Signal from previous seasons, based on their final memories `z`. -/
def prior (z : ℕ → I → Q) (n : ℕ) (i : I) (t : X) : S :=
  ∑ m ∈ Finset.range n, ∑ j, M.wire (n-m) i j t (z m j)

/-- Read memory while in flight. -/
def read (b : Chip U I) (τ : X → ℝ) (w : Trace I X S) (x : ℕ → U) (Z : Memory I Q)
    (n : ℕ) (i : I) (t : X) : S :=
  M.hear i t (x n) + (∑ j, M.wire 0 i j t (Z n j (τ t))) +
    M.prior (finalMem b Z) n i t + w n i t

end

structure Regular [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι] : Prop where
  hear (i) : Smooth ordinary (M.hear i) 1
  decay : ∃ a : ℝ, 0 < a ∧ ∀ (lag : ℋ ℕ) i j,
    Smooth ordinary (M.wire lag i j) (boost (-a) lag)

end Mixer

/-- Device realization in Banach memory `Q`. -/
structure Engine (b : Chip U I) (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  mix : Mixer U I Q ℝ Test
  feed : ℝ → (Test →L[ℝ] ℝ) →L[ℝ] Q
  send : I → Q →L[ℝ] U

namespace Engine

variable (E : Engine b Q)

/-- Uniform estimates of the realization up to order k. -/
structure Regular (k : ℕ) : Prop where
  mix : E.mix.Regular
  feed (t : ℋ ℝ) : ordinary.Sym k E.feed t 1 1

variable [Fintype I]

def read : Input I → (ℕ → U) → Memory I Q → Input I := E.mix.read b id

/-- Continuous within-season flow. -/
structure Flow (L : Program I) (w : Input I) (x : ℕ → U) (Z : Memory I Q) : Prop where
  init (n i) : Z n i 0 = 0
  ode (n i t) : HasDerivAt (Z n i) (E.feed t (L i t (E.read w x Z n i t))) t

/-- The seam condition. -/
structure Seams (dx x : ℕ → U) (Z : Memory I Q) : Prop where
  start : x 0 = 0
  step (n) : x (n+1) = b.clock (x n + ∑ i, E.send i (finalMem b Z n i)) + dx n

/-- Rank-one pulse direction, the unit of effective emission. -/
def σ (i : I) : Q := E.feed (b.time i) (b.sensor i)

/-- Compatibility with the detector responses of the kernels. -/
structure Resonant : Prop where
  send (j) : E.send j (E.σ j) = b.test j (b.send j)
  hear (i) (x) : b.sensor i (E.mix.hear i (b.time i) x) = b.test i (b.hear i) x
  wire (lag i j) : b.sensor i (E.mix.wire lag i j (b.time i) (E.σ j)) = b.link lag i j
  causal {i j} : b.time i < b.time j → E.mix.wire 0 i j = 0

end Engine
end

/-! ### Symbol helpers -/

open Gauge
variable {G : Gauge}

section
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
  {k : ℕ∞} {x : ℋ X} {r : ℋ ℝ}

lemma ap {f : ℋ (X → Q →L[ℝ] S)} {g : ℋ (X → Q)} (hf : G.Sym k f x 1 r)
    (hg : G.Sym k g x 1 1) :
    G.Sym k (fun t => f t (g t)) x 1 r := by
  simpa only [mul_one] using hf.eval hg

public lemma pre {κ : Type} [Axes Q κ] [Fintype κ]
    (L : X →L[ℝ] Q) {f : ℋ (Q → S)} (hf : G.Sym k f (L x) 1 r) :
    G.Sym k (fun t => f (L t)) x 1 r :=
  hf.comp (.of_linear L fun _ _ => .const _)

lemma sym_const {f : X → S} {t : X} (h : CAt k f t) :
    ordinary.Sym k f t 1 1 :=
  .of_one_cost (fun _ hn => Ev.all (h.lower hn)) (fun _ _ _ => .const _)

lemma series {n : ℋ ℕ} {f : ℋ (ℕ → X → S)} {a : ℝ}
    (ha : a < 0)
    (h : ∀ m : ℋ ℕ, Ev (m < n) → G.Sym k (f m) x 1 (boost a (n-m))) :
    G.Sym k (fun t => ∑ m ∈ Finset.range n, f m t) x 1 1 := by
  refine (Sym.hsum (b := fun m => boost a (n-m))
    (fun m hm => h m (hm.mono Finset.mem_range.mp))).mono ?_
  refine (Dom.const (∑' m, boost a m)).mono_left (Ev.all ?_)
  refine le_trans ?_ (le_trans (boost_sum (k := n) ha le_rfl) (le_abs_self _))
  exact norm_sum_le_of_le _ fun _ _ => by simp [abs_of_pos (boost_pos ..)]

end

lemma sym_primitive {f g : ℋ (ℝ → Q)} {x : ℋ ℝ} {k : ℕ}
    (h : Ev (∀ t, HasDerivAt f (g t) t))
    (h0 : G.Dom (f x) 1) (hg : G.Sym k g x 1 1) :
    G.Sym (k+1 : ℕ) f x 1 1 := by
  rw [Nat.cast_succ]
  refine (Drift.of_pd_succ (UCAt.of_ev ?_) ?_).sym h0
  · evt [h, hg.uc k le_rfl] with hd c
    exact CAt.succ_of_pd (Eventually.of_forall fun t => (hd t).differentiableAt)
      (fun _ => c.congr (Eventually.of_forall fun t => (hd t).deriv))
  · intro _
    simp only [Pi.one_apply, mul_one]
    exact hg.congr (h.mono fun d =>
      Eventually.of_forall fun t => (d t).deriv)

/-! ### Symbol estimates -/

namespace Mixer.Regular

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
  {M : Mixer U I Q X S}

public lemma wire_unit (h : M.Regular) (lag : ℋ ℕ) (i j : I) :
    Smooth ordinary (M.wire lag i j) 1 := by
  obtain ⟨a, ha, hd⟩ := h.decay
  exact ⟨(hd lag i j).reg, fun t =>
    ((hd lag i j).sym t).mono (boost_bound (neg_nonpos.mpr ha.le) lag)⟩

variable [Fintype I]

/-- Exponentially decaying history tails can be summed without
loss, including after differentiation in the listener variable. -/
lemma prior (h : M.Regular) {z : ℋ (ℕ → I → Q)} {n : ℋ ℕ}
    (hz : ∀ m : ℋ ℕ, Ev (m < n) → ∀ j : I, G.Dom (z m j) 1)
    (i : I) (t : ℋ X) :
    G.Sym ⊤ (M.prior z n i) t 1 1 := by
  obtain ⟨_, ha, hd⟩ := h.decay
  exact series (neg_neg_of_pos ha) fun m hm => Sym.sum _ fun j _ =>
    ap ((hd (n-m) i j).sym t).of_ordinary (.const (hz m hm j))

/-- Symbol estimate for mixer output. -/
public lemma read (h : M.Regular) (τ : X →L[ℝ] ℝ) {k : ℕ∞} {w : ℋ (Trace I X S)}
    {x : ℋ (ℕ → U)} {Z : ℋ (Memory I Q)} {n : ℋ ℕ} {i : I} {t : ℋ X}
    (hw : G.Sym k (w n i) t 1 1) (hx : G.Dom (x n) 1)
    (hz : ∀ j : I, G.Sym k (Z n j) (τ t) 1 1)
    (hp : ∀ m : ℋ ℕ, Ev (m < n) → ∀ j : I, G.Dom (finalMem b Z m j) 1) :
    G.Sym k (M.read b τ w x Z n i) t 1 1 := by
  refine .add (.add (.add ?_ ?_) ((h.prior hp i t).lower le_top)) hw
  · exact ap (((h.hear i).sym t).of_ordinary.lower le_top) (.const hx)
  · exact .sum _ fun j _ =>
      ap (((h.wire_unit 0 i j).sym t).of_ordinary.lower le_top) (pre τ (hz j))

end Mixer.Regular

namespace Engine

variable {E : Engine b Q} [Fintype I]

lemma Flow.cont {L : Program I} {w : Input I} {x : ℕ → U} {Z : Memory I Q}
    (h : E.Flow L w x Z) (n i) : Continuous (Z n i) :=
  continuous_iff_continuousAt.mpr fun t => (h.ode n i t).continuousAt

/-- Bootstrap using the Banach ODE. The estimates are local:
they need zero-order bounds at the given time, and on end
values from all previous seasons. -/
public lemma Regular.bootstrap {k : ℕ}
    (h : E.Regular k)
    {L : ℋ (Program I)} {w : ℋ (Input I)} {x : ℋ (ℕ → U)} {Z : ℋ (Memory I Q)}
    (hf : Ev (E.Flow L w x Z))
    {n : ℋ ℕ} {t : ℋ ℝ}
    (hL : ∀ i : I, G.Sym ⊤ (L i) t 1 1) (hw : ∀ i : I, G.Sym ⊤ (w n i) t 1 1)
    (hx : G.Dom (x n) 1) (hz : ∀ i : I, G.Dom (Z n i t) 1)
    (hp : ∀ m : ℋ ℕ, Ev (m < n) → ∀ j : I, G.Dom (finalMem b Z m j) 1) :
    ∀ i : I, G.Sym k (Z n i) t 1 1 := by
  induction k with
  | zero =>
    intro i
    rw [Nat.cast_zero]
    refine (Drift.build0 ?_).sym (hz i)
    exact UCAt.of_ev (hf.mono fun h => (contDiff_zero.mpr (h.cont n i)).contDiffAt)
  | succ k ih =>
    have hk : E.Regular k := ⟨h.mix, fun s => (h.feed s).lower (by simp)⟩
    intro i
    exact sym_primitive (hf.mono fun h => h.ode n i) (hz i)
      (ap (hk.feed t).of_ordinary (ap ((hL i).lower le_top)
        (h.mix.read (.id ℝ ℝ) ((hw i).lower le_top) hx (ih hk) hp)))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]

/-- Apply the same estimates to obtain ordinary regularity. -/
public lemma Regular.signal {M : Mixer U I Q X S} {k : ℕ}
    (h : E.Regular k) (hM : M.Regular) (τ : X →L[ℝ] ℝ)
    {L : Program I} {w : Input I} {x : ℕ → U} {Z : Memory I Q} {v : Trace I X S}
    (hf : E.Flow L w x Z)
    (hL : ∀ i, COn ⊤ (L i) univ) (hw : ∀ n i, COn ⊤ (w n i) univ)
    (hv : ∀ n i, COn ⊤ (v n i) univ)
    (n : ℕ) (i : I) :
    COn k (M.read b τ v x Z n i) univ := by
  intro t _
  have hp (m : ℋ ℕ) (hm : Ev (m < n)) (j : I) : Bound (finalMem b Z m j) := by
    obtain ⟨r, _, e⟩ := Ev.exists_mem_const (finite_Iio n) hm
    exact (Bound.const (finalMem b Z r j)).congr
      (e.mono fun e => congrArg (finalMem b Z · j) e.symm)
  have hz := h.bootstrap (Ev.all hf)
    (fun j => sym_const (hL j (τ t) trivial)) (fun j => sym_const (hw n j (τ t) trivial))
    (.const _) (fun j => .const _) hp
  have hs := hM.read τ ((sym_const (hv n i t trivial)).lower le_top) (.const (x n)) hz hp
  exact Ev.const_iff.mp (hs.uc k le_rfl)

end Engine

/-! ### Constructing the flow -/

lemma affine [CompleteSpace Q]
    {A : ℝ → Q →L[ℝ] Q} {g : ℝ → Q} (ha : Continuous A) (hg : Continuous g) :
    ∃ f, f 0 = 0 ∧ ∀ t, HasDerivAt f (A t (f t) + g t) t := by
  refine ⟨fun t => Ode.flow (fun r y => A r y + g r) 0 t 0, by simp, fun t => ?_⟩
  have h : Ode.Coeff A 0 t := fun _ _ => (contDiff_zero.mpr ha).contDiffAt
  exact (h.flows_affine (fun _ _ => (contDiff_zero.mpr hg).contDiffAt) 0).hasDerivAt

namespace Engine

lemma Regular.cont {E : Engine b Q} {k} (h : E.Regular k) :
    Continuous E.feed :=
  continuous_iff_continuousAt.mpr fun t =>
    (Ev.const_iff.mp ((h.feed t).uc k le_rfl)).continuousAt

lemma continuous_of_smooth [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
    {f : X → S} (h : Smooth ordinary f 1) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (Ev.const_iff.mp h.reg t trivial).continuousAt

variable [Fintype I] [CompleteSpace Q]
  {E : Engine b Q} {k : ℕ} {L : Program I} {w : Input I}

lemma season (h : E.Regular k)
    (hL : ∀ i, Continuous (L i)) (hw : ∀ n i, Continuous (w n i))
    (n : ℕ) (x : U) (z : ℕ → I → Q) :
    ∃ Z : I → ℝ → Q, (∀ i, Z i 0 = 0) ∧
      ∀ i t, HasDerivAt (Z i) (E.feed t (L i t (
        E.mix.hear i t x +
        (∑ j, E.mix.wire 0 i j t (Z j t)) +
        E.mix.prior z n i t + w n i t))) t := by
  let P i t := (E.feed t).comp (L i t)
  let u i t := E.mix.hear i t x + E.mix.prior z n i t + w n i t
  let B i t : (I → Q) →L[ℝ] Q := (P i t).comp
    (∑ j, (E.mix.wire 0 i j t).comp (.proj j))
  let A t := ContinuousLinearMap.pi (fun i => B i t)
  let g t i := P i t (u i t)
  have hP i : Continuous (P i) := h.cont.clm_comp (hL i)
  have c (m : ℕ) (i j : I) : Continuous (E.mix.wire m i j) :=
    continuous_of_smooth (h.mix.wire_unit m i j)
  have ha : Continuous A := (ContinuousLinearMap.piEquivL ..).continuous.comp
    (continuous_pi fun i => (hP i).clm_comp
      (continuous_finsetSum _ fun j _ => (c 0 i j).clm_comp continuous_const))
  have hg : Continuous g := by
    refine continuous_pi fun i => (hP i).clm_apply ((Continuous.add ?_ ?_).add (hw n i))
    · exact (continuous_of_smooth (h.mix.hear i)).clm_apply continuous_const
    · exact continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun j _ =>
        (c (n-m) i j).clm_apply continuous_const
  obtain ⟨f, h0, hf⟩ := affine ha hg
  refine ⟨fun i t => f t i, fun i => congrFun h0 i, fun i t => ?_⟩
  let π : (I → Q) →L[ℝ] Q := .proj i
  refine (π.hasFDerivAt.comp_hasDerivAt t (hf t)).congr_deriv ?_
  change B i t (f t) + P i t _ = P i t _
  unfold B u
  rw [ContinuousLinearMap.comp_apply, sum_apply, ← map_add]
  apply congrArg (P i t)
  rw [← add_assoc, ← add_assoc, add_comm _ (E.mix.hear i t x)]
  rfl

/-- Existence on all seasons, without estimates. -/
public theorem run (h : E.Regular k)
    (hL : ∀ i, Continuous (L i)) (hw : ∀ n i, Continuous (w n i)) (dx : ℕ → U) :
    ∃ x Z, E.Flow L w x Z ∧ E.Seams dx x Z := by
  choose f ini ode using season h hL hw
  let fin n x z i := f n x z i b.period
  let step (n : ℕ) (p : U × (ℕ → I → Q)) :=
    (b.clock (p.1 + ∑ i, E.send i (fin n p.1 p.2 i)) + dx n,
      fun m => if m = n then fin n p.1 p.2 else p.2 m)
  let seq : ℕ → U × (ℕ → I → Q) := Nat.rec 0 step
  let x n := (seq n).1
  let z n := (seq n).2
  let Z n := f n (x n) (z n)
  have hz n m (hm : m < n) : finalMem b Z m = z n m := by
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero m hm)
    | succ n ih =>
      change _ = if m = n then fin n (x n) (z n) else z n m
      rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl | hm
      · exact (ite_eq_left rfl).symm
      · exact (ih hm).trans (ite_eq_right hm.ne).symm
  refine ⟨x, Z, ⟨fun n => ini n _ _, ?_⟩, ⟨rfl, fun n => rfl⟩⟩
  intro n i t
  have eq : E.mix.prior (finalMem b Z) n i t = E.mix.prior (z n) n i t :=
    Finset.sum_congr rfl fun m hm => by rw [hz n m (Finset.mem_range.mp hm)]
  unfold read Mixer.read
  rw [eq]
  exact ode n (x n) (z n) i t

end Engine

/-! ### Pulses at unit scale -/

open Quartic (duty)

namespace Pulse

omit [NormedSpace ℝ Q] in
lemma tiny {x : ℋ Q} (h : ∀ ε : ℝ, 0 < ε → Ev (‖x‖ < ε)) : Tiny x :=
  Metric.tendsto_nhds.mpr fun ε hε =>
    (h ε hε).mono fun h => by rw [dist_zero_right]; exact h

def mass (t : ℝ) := ∫ r in (-2 : ℝ)..t, duty r

lemma mass_two : mass 2 = 1 := by
  rw [mass, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero,
    Quartic.integral_duty]
  exact fun t ht => Quartic.duty_zero t <| lt_of_not_ge fun h =>
    ht ⟨lt_of_lt_of_le (by norm_num) (abs_le.mp h).1, (abs_le.mp h).2.trans (by norm_num)⟩

lemma mass_deriv (t) : HasDerivAt mass (duty t) t :=
  have c := Quartic.duty_smooth.continuous
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt

/-- Approximate solution for rank-one feedback through a pulse. -/
lemma solve (g : ℝ) (F : Q →L[ℝ] ℝ) (σ : Q)
    (p : ℋ ℝ) {f f' : ℋ (ℝ → Q)}
    (hd : Ev (∀ t, HasDerivAt f (f' t) t)) (ha : Ev (f (-2) = 0))
    (h : ∀ v : ℋ ℝ, Ev (v ∈ Icc (-2) 2) →
      Close (f' v) ((g * duty v * (p + F (f v))) • σ))
    {v : ℋ ℝ} (hv : Ev (v ∈ Icc (-2) 2)) :
    Close (f v) ((gain (F σ) (g * mass v) * p) • σ) := by
  let y : ℋ (ℝ → Q) := fun t => (gain (F σ) (g * mass t) * p) • σ
  let y' : ℋ (ℝ → Q) := fun t => (g * duty t * (p + F (y t))) • σ
  let A t := (g * duty t) • F.smulRight σ
  have hc : Continuous A := (continuous_const.mul Quartic.duty_smooth.continuous).smul
    continuous_const
  have dy [Cur] (t) : HasDerivAt y (y' t) t := by
    refine ((((gain_deriv ..).comp t ((mass_deriv t).const_mul g)).mul_const p).smul_const σ)
      |>.congr_deriv ?_
    unfold y' y
    rw [map_smul, smul_eq_mul]
    apply congrArg (· • σ : ℝ → Q)
    ring
  refine (cv_gronwall_linear (F := fun t => f t - y t) (f' := fun t => f' t - y' t)
    hv ?_ A hc ?_).1
  · refine tendsto_const_nhds.congr' ?_
    evt [ha]
    simp only [ha, y, mass, intervalIntegral.integral_same, mul_zero, gain_zero, zero_mul,
      zero_smul, sub_self]
  · intro t ht
    refine ⟨hd.mono (fun d => (d t).sub (dy t)), ?_⟩
    refine ((h t ht).sub (Close.refl (x := y' t))).trans (.of_eq ?_)
    evt []
    change _ = (g * duty t) • F (f t - y t) • σ
    unfold y'
    rw [map_sub, smul_smul, ← sub_smul, ← mul_sub, add_sub_add_left_eq_sub]

end Pulse

/-! ### Pulse windows -/

/-- Season time in the pulse of node i, in terms of unit time v. -/
@[expose] public def stretch (b : Chip U I) (δ : I → ℝ) (i : I) (v : ℝ) :=
  b.time i + δ i * v

/-- Disjointness of the slightly extended pulse slots (unit time [-2,2]),
within-season, plus drive support (unit time [-1,1]). -/
public structure Windows (b : Chip U I) (δ : I → ℝ) (L : Program I) : Prop where
  pos (i) : 0 < δ i
  early (i) : 0 < stretch b δ i (-2)
  late (i) : stretch b δ i 2 < b.period
  apart (i j) : b.time j < b.time i → stretch b δ j 2 < stretch b δ i (-2)
  off (i t) : δ i < |t - b.time i| → L i t = 0

variable [Fintype I]

section
variable {K : Scale} {δ : ℋ (I → ℝ)} {L : ℋ (Program I)}

omit [Fintype I] in
lemma stretch_cv (h : b.Plays K δ L) (i : I) {v : ℋ ℝ} (hv : Bound v) :
    Cv (stretch b δ i v) (b.time i) := by
  have tiny : Tiny (δ i) := by
    refine Pulse.tiny fun ε hε => ?_
    evt [h.positive i, h.short i ε hε] with p s
    rwa [Real.norm_eq_abs, abs_of_pos p]
  have cv : Cv (stretch b δ i v) (b.time i + 0) :=
    (cv_const (a := b.time i)).add (tiny.mul hv).cv
  rwa [add_zero] at cv

public lemma windows (hb : b.Safe) (h : b.Plays K δ L) : Ev (Windows b δ L) := by
  have hp : Ev (∀ i, 0 < δ i) := eventually_all.mpr h.positive
  have he : Ev (∀ i, 0 < stretch b δ i (-2)) := eventually_all.mpr fun i =>
    (tendsto_order.mp (stretch_cv h i (.const _))).1 _ (hb.stamp i).1
  have hl : Ev (∀ i, stretch b δ i 2 < b.period) := eventually_all.mpr fun i =>
    (tendsto_order.mp (stretch_cv h i (.const _))).2 _ (hb.stamp i).2
  have ha : Ev (∀ i j, b.time j < b.time i → stretch b δ j 2 < stretch b δ i (-2)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact Ev.imp_iff.mpr fun hji =>
      (stretch_cv h j (.const _)).eventually_lt (stretch_cv h i (.const _)) (Ev.const_iff.mp hji)
  have ho : Ev (∀ i t, δ i < |t - b.time i| → L i t = 0) := eventually_all.mpr h.duration
  evt [hp, he, hl, ha, ho] with p e l a o
  exact ⟨p, e, l, a, o⟩
end

namespace Windows

variable {δ : I → ℝ} {L : Program I}
variable (h : Windows b δ L)
include h

omit [Fintype I] in
lemma outside (i : I) (t : ℝ)
    (ht : t ≤ stretch b δ i (-2) ∨ stretch b δ i 2 ≤ t) :
    L i t = 0 := by
  apply h.off
  unfold stretch at ht
  rcases ht with ht | ht
  · exact lt_of_lt_of_le (by linarith only [ht, h.pos i]) (neg_le_abs _)
  · exact lt_of_lt_of_le (by linarith only [ht, h.pos i]) (le_abs_self _)

omit [Fintype I] in
public lemma supported (i : I) (t : ℝ) (ht : t ∉ Icc 0 b.period) : L i t = 0 := by
  by_cases h0 : 0 ≤ t
  · exact h.outside i t (.inr ((h.late i).le.trans (le_of_not_ge fun ht' => ht ⟨h0, ht'⟩)))
  · exact h.outside i t (.inl ((le_of_not_ge h0).trans (h.early i).le))

variable {E : Engine b Q} {w : Input I} {x : ℕ → U} {Z : Memory I Q}
variable (f : E.Flow L w x Z)
include f

lemma constant (n : ℕ) (i : I) {s : Set ℝ} (hs : Convex ℝ s)
    (ho : ∀ t ∈ s, t ≤ stretch b δ i (-2) ∨ stretch b δ i 2 ≤ t)
    {t u} (ht : t ∈ s) (hu : u ∈ s) :
    Z n i t = Z n i u := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have d t (ht : t ∈ s) : HasDerivAt (Z n i) 0 t := by
    simpa [h.outside i t (ho t ht)] using f.ode n i t
  exact (hs.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (d t ht).differentiableAt)
    (fun t ht => by rw [(d t ht).deriv, norm_zero]) hu ht).trans_eq (zero_mul _)

lemma front (n : ℕ) (i : I) {t : ℝ} (ht : t ≤ stretch b δ i (-2)) :
    Z n i t = 0 :=
  (h.constant f n i (convex_Iic _) (fun _ => Or.inl) ht (h.early i).le).trans (f.init n i)

lemma back (n : ℕ) (i : I) {t : ℝ} (ht : stretch b δ i 2 ≤ t) :
    Z n i t = finalMem b Z n i :=
  h.constant f n i (convex_Ici _) (fun _ => Or.inr) ht (h.late i).le

lemma repr (n : ℕ) (i : I) (t : ℝ) :
    ∃ v ∈ Icc (-2) 2, Z n i t = Z n i (stretch b δ i v) := by
  rcases le_total t (stretch b δ i (-2)) with ht | hl
  · exact ⟨-2, left_mem_Icc.mpr (by norm_num),
      (h.front f n i ht).trans (h.front f n i le_rfl).symm⟩
  rcases le_total (stretch b δ i 2) t with ht | hr
  · exact ⟨2, right_mem_Icc.mpr (by norm_num),
      (h.back f n i ht).trans (h.back f n i le_rfl).symm⟩
  have c : Continuous (stretch b δ i) :=
    continuous_const.add (continuous_const.mul continuous_id)
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
    c.continuousOn ⟨hl, hr⟩
  exact ⟨v, hv, congrArg _ e.symm⟩

end Windows

/-! ### Resonance and frozen pressure -/

namespace Engine

variable (E : Engine b Q)

def loop (i : I) : Q →L[ℝ] ℝ :=
  (b.sensor i).comp (E.mix.wire 0 i i (b.time i))

open Classical

/-- Unloaded scalar reading, excluding own current emission and offsets,
based on all seasons' end memories. -/
def inlet (x : ℕ → U) (z : ℕ → I → Q) (n : ℕ) (i : I) (t : ℝ) : ℝ :=
  b.sensor i (E.mix.hear i t (x n) +
    (∑ j ∈ Finset.univ.erase i, E.mix.wire 0 i j t (z n j)) +
    E.mix.prior z n i t)

/-- Pressure from all other inputs, frozen at stamp time. -/
def pressure (x : ℕ → U) (Z : Memory I Q) (n : ℕ) (i : I) : ℝ :=
  E.inlet x (finalMem b Z) n i (b.time i)

variable {E}

namespace Resonant
variable (h : E.Resonant)
include h

lemma current (i : I) (u : Vec I) :
    b.sensor i (∑ j ∈ Finset.univ.erase i,
      E.mix.wire 0 i j (b.time i) (u j • E.σ j)) =
    b.collapsed.transfer 0 u i := by
  simp only [map_sum, map_smul, h.wire, Chip.collapsed, cols_apply, Finset.sum_apply,
    Pi.smul_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left ⟨trivial, rfl⟩, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (fun e => (Finset.mem_erase.mp hj).1 e.2.symm)]

lemma inlet_net (x : ℕ → U) (u : ℕ → Vec I) (n : ℕ) (i : I) :
    E.inlet x (fun m j => u m j • E.σ j) n i (b.time i) =
      b.collapsed.output (fun m => (x m, u m)) n i := by
  rw [inlet, map_add, map_add, h.hear, h.current, Net.output, Pi.add_apply, Pi.add_apply,
    Mixer.prior, map_sum, Finset.sum_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m hm => ?_)
  have hne := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hm)
  simp [map_smul, h.wire, Chip.collapsed, cols_apply, Finset.sum_apply, hne]

/-- Isolate the local loop during its pulse: all other visible
same-season memories may already be evaluated at final time. -/
lemma isolate (hb : b.Safe) {L : Program I} {δ : I → ℝ}
    {w : Input I} {x : ℕ → U} {Z : Memory I Q}
    (win : Windows b δ L) (hf : E.Flow L w x Z)
    (n : ℕ) (i : I) (t : ℝ) (ht : stretch b δ i (-2) ≤ t) :
    b.sensor i (E.read w x Z n i t) =
      E.inlet x (finalMem b Z) n i t +
      b.sensor i (E.mix.wire 0 i i t (Z n i t)) +
      b.sensor i (w n i t) := by
  have step (j : I) (hj : j ∈ Finset.univ.erase i) :
      E.mix.wire 0 i j t (Z n j t) = E.mix.wire 0 i j t (finalMem b Z n j) := by
    rcases (hb.separate.ne (Finset.mem_erase.mp hj).1).lt_or_gt with e | e
    · rw [win.back hf n j ((win.apart i j e).le.trans ht)]
    · rw [h.causal e]
      rfl
  rw [read, Mixer.read, id_eq, inlet,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_congr rfl step]
  simp only [← map_add]
  ac_rfl

end Resonant

section

variable (h : E.Regular 0)
include h

omit [Fintype I] in
lemma wire_close (lag : ℕ) (i j : I) {t : ℋ ℝ} {s : ℝ} (ht : Cv t s) :
    Close (E.mix.wire lag i j t) (E.mix.wire lag i j s) :=
  Close.of_cv <| ht.post (continuous_of_smooth (h.mix.wire_unit lag i j)).continuousAt

/-- Stability of the frozen inlet pressure. In the prior sum,
pass close inputs through each operator, freezing time; only
fixed lags matter due to exponential tails. -/
lemma inlet_close {x y : ℋ (ℕ → U)} {z w : ℋ (ℕ → I → Q)}
    {t : ℋ ℝ} {s : ℝ} {n : ℋ ℕ} (i : I)
    (ht : Cv t s) (hx : Bound (x n)) (hxy : Close (x n) (y n))
    (hz : ∀ m : ℋ ℕ, Ev (m ≤ n) → ∀ j : I, Bound (z m j))
    (hzw : ∀ m : ℋ ℕ, Ev (m ≤ n) → ∀ j : I, Close (z m j) (w m j)) :
    Close (E.inlet x z n i t) (E.inlet y w n i s) := by
  have step (m : ℋ ℕ) (hm : Ev (m ≤ n)) (k : ℕ) (j : I) :
      Close (E.mix.wire k i j t (z m j)) (E.mix.wire k i j s (w m j)) :=
    ((wire_close h k i j ht).ap (hz m hm j)).trans ((Bound.const _).apClose (hzw m hm j))
  refine Close.map (.add (.add ?_ (.sum fun j _ => step n (Ev.all le_rfl) 0 j)) ?_) (b.sensor i)
  · have e := Close.of_cv (ht.post (continuous_of_smooth (h.mix.hear i)).continuousAt)
    exact (e.ap hx).trans ((Bound.const _).apClose hxy)
  · obtain ⟨a, ha, hd⟩ := h.mix.decay
    have bd (r : ℋ ℝ) (k : ℋ ℕ) {u : ℋ (I → Q)} (hu : ∀ j : I, Bound (u j)) :
        Bound (boost a k • ∑ j, E.mix.wire k i j r (u j)) := by
      refine (Bound.sum ?_).congr (Ev.all (Finset.smul_sum ..).symm)
      intro j _
      have hw := (hd k i j).sym r
      have scaled : Bound (boost a k • E.mix.wire k i j r) := by
        simpa only [Bound, boost_mul, add_neg_cancel, boost_zero] using
          (Dom.refl (a := boost a k)).smul hw.val
      exact scaled.ap (hu j)
    refine Close.series ha (k := n) (Ev.all le_rfl)
      (fun m hm => bd t _ (hz m (hm.mono le_of_lt))) ?_ ?_
    · intro m hm
      have hi := hm.mono le_of_lt
      exact bd s _ fun j => (hzw m hi j).symm.bound (hz m hi j)
    · intro m hm k hk
      refine (Close.of_eq ?_).trans
        ((Close.sum (s := Finset.univ) fun j _ => step m (hm.mono le_of_lt) k j).trans (.of_eq ?_))
      · evt [hk] with hk; rw [hk]
      · evt [hk] with hk; rw [hk]

lemma reading_bound {x : ℋ (ℕ → U)} {Z : ℋ (Memory I Q)} {w : ℋ (Input I)}
    {n : ℋ ℕ} {i : I} {t : ℋ ℝ}
    (hx : Bound (x n))
    (hz : ∀ m : ℋ ℕ, Ev (m ≤ n) → ∀ (j : I) (r : ℋ ℝ), Bound (Z m j r))
    (hw : Bound (w n i t)) :
    Bound (E.read w x Z n i t) := by
  have hp := h.mix.prior (G := ordinary) (n := n) (z := finalMem b Z)
    (fun m hm j => (hz m (hm.mono le_of_lt) j _).dom) i t
  exact .add (.add
    (.add (Bound.ap ((h.mix.hear i).sym t).val hx)
      (.sum fun j _ => Bound.ap ((h.mix.wire_unit 0 i j).sym t).val
        (hz n (Ev.all le_rfl) j t)))
    hp.val) hw

end

variable {K : Scale} {δ : ℋ (I → ℝ)} {L : ℋ (Program I)}

omit [Fintype I] in
/-- The feed acting on a bounded incoming signal is, in stretched
time, a rank-one pulse up to infinitesimals. -/
lemma force (h : E.Regular 0) (hL : b.Plays K δ L)
    (i : I) {v : ℋ ℝ} (hv : Bound v)
    {y : ℋ Test} (hy : Bound y) {q : ℋ ℝ} (hq : Close (b.sensor i y) q) :
    Close
      (δ i • E.feed (stretch b δ i v) (L i (stretch b δ i v) y))
      ((b.strength i * duty v * q) • E.σ i) := by
  let t : ℋ ℝ := stretch b δ i v
  let c : ℋ ℝ := b.strength i * duty v
  let D := b.sensor i
  obtain ⟨_, vc⟩ := hv.dom.exists_cv
  have cb : Bound c := .of_cv (tendsto_const_nhds.mul
    (vc.post Quartic.duty_smooth.continuous.continuousAt))
  have e : Close (δ i • L i t) (c • D.smulRight D) := by
    refine Pulse.tiny fun ε hε => ?_
    evt [hL.positive i, hL.close i t ε hε] with hp hh
    rwa [show (t - b.time i) / δ i = v by
      unfold t stretch
      rw [add_sub_cancel_left, div_eq_iff hp.ne', mul_comm v]] at hh
  have fc : Close (E.feed t) (E.feed (b.time i)) :=
    Close.of_cv ((stretch_cv hL i hv).post h.cont.continuousAt)
  -- Hence feed applied to the scaled emission can be calculated, up to
  -- infinitesimals, at the stamp with input (c * D y) • D.
  have m := fc.apBoth (e.ap hy) (.const _) ((cb.smul (.const _)).ap hy)
  have r : Close ((c * D y) • E.σ i) ((c * q) • E.σ i) :=
    (cb.smul_close hq).map (ContinuousLinearMap.toSpanSingleton ℝ (E.σ i))
  refine (Close.of_eq ?_).trans (m.trans ((Close.of_eq ?_).trans r))
  · exact Ev.all (map_smul (E.feed t) _ _).symm
  · evt []
    change E.feed _ (c • D y • D) = _
    rw [smul_smul, map_smul]
    rfl

/-! ### Collapse estimate at bounded normalization -/

/-- Effective scalar emission. -/
def shot (E : Engine b Q) (x : ℕ → U) (Z : Memory I Q) (n : ℕ) (i : I) :=
  b.effective i * E.pressure x Z n i

/-- Setup for comparison with collapsed system.
Work on a finite (possibly nonstandard) window of seasons `n < N`,
with seam state and Banach memory bounded, offsets infinitesimal. -/
structure Normalized (E : Engine b Q) (K : Scale) (δ : ℋ (I → ℝ))
    (L : ℋ (Program I)) (w : ℋ (Input I)) (dx x : ℋ (ℕ → U))
    (Z : ℋ (Memory I Q)) (N : ℋ ℕ) : Prop where
  safe : b.Safe
  reg : E.Regular 0
  resonant : E.Resonant
  plays : b.Plays K δ L
  flow : Ev (E.Flow L w x Z)
  seams : Ev (E.Seams dx x Z)
  offset (n : ℋ ℕ) (i : I) (t : ℋ ℝ) : Tiny (w n i t)
  drift (n : ℋ ℕ) : Tiny (dx n)
  xb (n : ℋ ℕ) (hn : Ev (n < N)) : Bound (x n)
  zb (n : ℋ ℕ) (hn : Ev (n < N)) (i : I) (t : ℋ ℝ) : Bound (Z n i t)

variable {w : ℋ (Input I)} {dx x : ℋ (ℕ → U)}
  {Z : ℋ (Memory I Q)} {N n : ℋ ℕ}

namespace Normalized

variable (h : E.Normalized K δ L w dx x Z N) (hn : Ev (n < N))
include h

lemma win : Ev (Windows b δ L) := windows h.safe h.plays

include hn

lemma memory (m : ℋ ℕ) (hm : Ev (m ≤ n)) (j : I) (t : ℋ ℝ) :
    Bound (Z m j t) :=
  h.zb m ((hm.and hn).mono fun p => lt_of_le_of_lt p.1 p.2) j t

lemma endBound (m : ℋ ℕ) (hm : Ev (m ≤ n)) (j : I) : Bound (finalMem b Z m j) :=
  h.memory hn m hm j _

/-- During its pulse the device hears the frozen pressure plus its
own loop, up to infinitesimals. -/
lemma loopback (i : I) {t : ℋ ℝ}
    (ht : Cv t (b.time i)) (hl : Ev (stretch b δ i (-2) ≤ t)) :
    Close (b.sensor i (E.read w x Z n i t))
      (E.pressure x Z n i + E.loop i (Z n i t)) := by
  have freeze := inlet_close h.reg i ht (h.xb n hn) .refl (h.endBound hn) (fun _ _ _ => .refl)
  have fb := ((wire_close h.reg 0 i i ht).ap (h.zb n hn i t)).map (b.sensor i)
  have err := ((h.offset n i t).map (b.sensor i)).close
  refine (Close.of_eq ?_).trans (((freeze.add fb).add err).trans (.of_eq (Ev.all (add_zero _))))
  evt [h.win, h.flow, hl] with win f hl
  exact h.resonant.isolate h.safe win f n i t hl

/-- Pulse law, tracking the entire profile. -/
lemma pulse (i : I) {v : ℋ ℝ} (hv : Ev (v ∈ Icc (-2) 2)) :
    Close (Z n i (stretch b δ i v))
      ((gain (b.link 0 i i) (b.strength i * Pulse.mass v) * E.pressure x Z n i) • E.σ i) := by
  have link : E.loop i (E.σ i) = b.link 0 i i := h.resonant.wire 0 i i
  let τ : ℋ (ℝ → ℝ) := stretch b δ i
  let f' : ℋ (ℝ → Q) := fun r =>
    δ i • E.feed (τ r) (L i (τ r) (E.read w x Z n i (τ r)))
  rw [← link]
  refine Pulse.solve (f := fun r => Z n i (τ r)) (f' := f') _ _ _ _ ?_ ?_ ?_ hv
  · evt [h.flow] with hf
    intro r
    have d : HasDerivAt τ (δ i) r := by
      exact (((hasDerivAt_id' r).const_mul (δ i)).const_add (b.time i)).congr_deriv
        (mul_one _)
    exact (hf.ode n i (τ r)).scomp r d
  · evt [h.win, h.flow] with win f
    exact win.front f n i le_rfl
  · intro r hr
    obtain ⟨_, _, hc⟩ := exists_cv_mem isCompact_Icc hr
    have rb := Bound.of_cv hc
    exact force h.reg h.plays i rb
      (reading_bound h.reg (h.xb n hn) (h.memory hn) (h.offset n i _).bound)
      (h.loopback hn i (stretch_cv h.plays i rb) (by
        evt [h.plays.positive i, hr] with hp hr
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.1 hp.le)))

lemma fired (i : I) :
    Close (finalMem b Z n i) (E.shot x Z n i • E.σ i) := by
  have e := h.pulse hn i (v := 2) (Ev.all ⟨by norm_num, le_rfl⟩)
  simp only [Pulse.mass_two, mul_one] at e
  refine (Close.of_eq ?_).trans e
  evt [h.win, h.flow] with win f
  exact (win.back f n i le_rfl).symm

lemma heard (i : I) :
    Close (E.pressure x Z n i)
      (b.collapsed.output (fun m => (x m, E.shot x Z m)) n i) := by
  refine Close.trans ?_ (.of_eq (Ev.all (h.resonant.inlet_net ..)))
  exact inlet_close h.reg i cv_const (h.xb n hn) .refl (h.endBound hn)
    (fun m hm j => h.fired ((hm.and hn).mono fun p => lt_of_le_of_lt p.1 p.2) j)

lemma sent :
    Close (∑ i, E.send i (finalMem b Z n i)) (b.collapsed.send (E.shot x Z n)) := by
  refine (Close.sum fun i _ => (h.fired hn i).map (E.send i)).trans (.of_eq ?_)
  evt []
  simp only [map_smul, h.resonant.send, Chip.collapsed, cols_apply]

omit hn

/-- Mod out infinitesimals. Then `(x,shot)` obeys exactly
the collapsed seam recurrence and scalar feedback law. -/
lemma tracking :
    Net.Tracking b.collapsed (diagonal b.effective) N
      (fun n => (x n, E.shot x Z n)) := by
  constructor
  · refine Net.StateOK.make (fun _ => Tiny.of_eq (h.seams.mono fun g => g.start)) ?_
    intro m hm
    have c := ((Close.refl (x := x m)).add (h.sent (hm.mono Nat.lt_of_succ_lt))).map b.clock
    exact (Close.of_eq (h.seams.mono fun g => g.step m)).trans <|
      (c.add (h.drift m).close).trans (.of_eq (Ev.all (add_zero _)))
  · intro m hm
    refine Close.pi fun i => ?_
    exact ((Bound.const (b.effective i)).smul_close (h.heard hm i)).trans
      (.of_eq (Ev.all (diagonal_apply ..).symm))

include hn

lemma quiet : Tiny (x n, E.shot x Z n) :=
  h.safe.success.quiet h.tracking n hn

lemma endTiny (i : I) : Tiny (finalMem b Z n i) :=
  (h.fired hn i).tiny (((h.quiet hn).snd.at_ i).smul (.const _))

lemma soft (i : I) : Tiny (E.pressure x Z n i) := by
  refine (inlet_close h.reg (y := 0) (w := fun _ _ => 0) i cv_const
    (h.xb n hn) (h.quiet hn).fst.close (h.endBound hn)
    (fun m hm j => (h.endTiny ((hm.and hn).mono fun p => lt_of_le_of_lt p.1 p.2) j).close)).tiny ?_
  exact Tiny.of_eq (Ev.all (by simp [inlet, Mixer.prior]))

lemma silent (i : I) (t : ℋ ℝ) : Tiny (Z n i t) := by
  obtain ⟨v, hv, e⟩ := Ev.exists_and.mp <|
    (h.win.and h.flow).mono fun p => p.1.repr p.2 n i t
  refine (Close.of_eq e).tiny ((h.pulse hn i hv).tiny (Tiny.smul ?_ (.const _)))
  obtain ⟨_, _, hc⟩ := exists_cv_mem isCompact_Icc hv
  exact (Bound.of_cv (cv_gain cv_const
    (cv_const.mul (hc.post (Pulse.mass_deriv _).continuousAt)))).mul_tiny (h.soft hn i)

end Normalized

/-! ### Applying the collapse estimate -/

def total (x : ℕ → U) (Z : Memory I Q) (n : ℕ) (t : ℝ) : U × (I → Q) :=
  (x n, fun i => Z n i t)

section

variable {δ : I → ℝ} {L : Program I} {w : Input I} {dx x : ℕ → U} {Z : Memory I Q}

lemma Flow.scale (h : E.Flow L w x Z) (a : ℝ) :
    E.Flow L (a • w) (a • x) (a • Z) := by
  refine ⟨fun n i => ?_, fun n i t => ?_⟩
  · simp only [Pi.smul_apply, h.init, smul_zero]
  · refine ((h.ode n i t).const_smul a).congr_deriv ?_
    simp only [read, Mixer.read, Mixer.prior, finalMem, Pi.smul_apply, map_smul,
      ← Finset.smul_sum, ← smul_add]

lemma Seams.scale (h : E.Seams dx x Z) (a : ℝ) :
    E.Seams (a • dx) (a • x) (a • Z) := by
  refine ⟨?_, fun n => ?_⟩
  · simp only [Pi.smul_apply, h.start, smul_zero]
  · simp only [Pi.smul_apply, h.step, finalMem, map_smul, ← Finset.smul_sum, ← smul_add]

lemma Flow.peak (h : E.Flow L w x Z) (win : Windows b δ L) (hp : 0 < b.period)
    (N : ℕ) (hn : 0 < N) :
    ∃ k t, k < N ∧ ∀ n < N, ∀ s, ‖total x Z n s‖ ≤ ‖total x Z k t‖ := by
  have ex n : ∃ t, ∀ s, ‖total x Z n s‖ ≤ ‖total x Z n t‖ := by
    have c : Continuous (total x Z n) :=
      continuous_const.prodMk (continuous_pi (h.cont n))
    obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.le) c.norm.continuousOn
    refine ⟨t, fun s => ?_⟩
    rcases le_total s 0 with hs | hl
    · have e : total x Z n s = total x Z n 0 :=
        Prod.ext rfl (funext fun i =>
          (win.front h n i (hs.trans (win.early i).le)).trans (h.init n i).symm)
      rw [e]
      exact ht ⟨le_rfl, hp.le⟩
    rcases le_total b.period s with hs | hr
    · have e : total x Z n s = total x Z n b.period :=
        Prod.ext rfl (funext fun i => win.back h n i ((win.late i).le.trans hs))
      rw [e]
      exact ht ⟨hp.le, le_rfl⟩
    exact ht ⟨hl, hr⟩
  choose t ht using ex
  obtain ⟨k, hk, high⟩ := prefix_max (fun n => total x Z n (t n)) hn
  exact ⟨k, t k, hk, fun n hn s => (ht n s).trans (high n hn)⟩

end

lemma tiny_of_big {c : ℋ ℝ} (hc : ¬ G.Dom c 1) (hp : Ev (0 < c))
    {x : ℋ Q} (hx : G.Dom x 1) :
    Tiny (c⁻¹ • x) := by
  refine cv_zero_iff.mpr fun h => hc ?_
  refine (((h.of_ordinary.mul_left c).congr (Ev.all (mul_one _))).congr_right ?_).trans hx.norm
  evt [hp] with p
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), mul_inv_cancel_left₀ p.ne']

/-- Uniform zero-order estimates on the infinite history, deduced
from success on finite windows. If an estimate fails, take a
window through the failure and normalize its peak to one, putting
us in the setting of `Normalized`. -/
public theorem stable (hb : b.Safe) (h : E.Regular 0) (r : E.Resonant)
    (hL : b.Plays K δ L)
    (hf : Ev (E.Flow L w x Z)) (hs : Ev (E.Seams dx x Z))
    (hw : ∀ (n : ℋ ℕ) (i : I) (t : ℋ ℝ), G.Dom (w n i t) 1)
    (hd : ∀ n : ℋ ℕ, G.Dom (dx n) 1) (n : ℋ ℕ) :
    G.Dom (x n) 1 ∧ ∀ (i : I) (t : ℋ ℝ), G.Dom (Z n i t) 1 := by
  let N : ℋ ℕ := n + 1
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp <| (hf.and (windows hb hL)).mono fun p =>
    p.1.peak p.2 hb.period_pos N (Nat.succ_pos n)
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp hk
  let c : ℋ ℝ := ‖total x Z k t‖
  suffices hc : G.Dom c 1 by
    have d (s : ℋ ℝ) : G.Dom (total x Z n s) 1 :=
      hc.mono_left (ht.mono fun p => (p.2 n (Nat.lt_succ_self n) s).trans (le_abs_self _))
    exact ⟨(d t).clm (.fst ..), fun i s => ((d s).clm (.snd ..)).clm (.proj i)⟩
  by_contra big
  have hp : Ev (0 < c) := by
    by_contra h
    refine big (.of_le ?_)
    evt [Ev.not_iff.mpr h] with h
    rw [le_antisymm (le_of_not_gt h) (norm_nonneg _), norm_zero]
    exact abs_nonneg _
  have bd (m : ℋ ℕ) (hm : Ev (m < N)) (s : ℋ ℝ) :
      Bound (c⁻¹ • total x Z m s) := by
    refine (Bound.const (1 : ℝ)).of_le ?_
    evt [hm, hp, ht] with hm p ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p, mul_one]
    exact ht.2 m hm s
  have addr : E.Normalized K δ L (c⁻¹ • w) (c⁻¹ • dx) (c⁻¹ • x) (c⁻¹ • Z) N :=
    ⟨hb, h, r, hL, hf.mono (fun f => f.scale _), hs.mono (fun g => g.scale _),
      fun m i s => tiny_of_big big hp (hw m i s), fun m => tiny_of_big big hp (hd m),
      fun m hm => (bd m hm t).fst, fun m hm i s => (bd m hm s).snd.at_ i⟩
  have kn := ht.mono And.left
  have a : Tiny (c⁻¹ • total x Z k t) :=
    (addr.quiet kn).fst.pair (.pi fun i => addr.silent kn i t)
  refine Ev.const_iff.mp ?_
  evt [a.lt zero_lt_one, hp] with lt p
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_lt_iff₀ p, mul_one] at lt
  exact lt_irrefl c lt

end Engine

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.DeviceSolve
