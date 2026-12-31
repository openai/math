module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Reader
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathSignalFanTest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Playing a certified cabinet, with physical band

Proof of `ReaderAPI`. Cf. PRS IV.C,
in particular "Realizing the border on spacetime".

1. Cabinet solve (`Charged.solve`). Put in phase offsets; solve and read emission
   densities in real channels. Loop bootstrap gives budget bounds on all jets of these
   densities. No chamber physics yet; column profiles and observation are still those
   of the cabinet.
2. Microphone and column (`Measure`). Construct physical border and verify measurement
   and reading laws, support precautions and cost bounds.
3. Combine for `Armed`, using the warrants on-site.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section

open Stab.Port.Control Stab.Port.Control.Loop Replay Ultra
open MeasureTheory Filter
open scoped ContDiff FastInstances

namespace Cabinet

/-! ## Listening on real channels -/

/-- Channel probe as linear map. -/
def mic : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

lemma mic_probe (c : Bool) (z : ℂ) : mic c z = (probe c * z).re := by
  cases c <;> simp [probe, mic]

lemma mic_mix (c : Bool) (z u : ℂ) :
    mic c (z * u) = ∑ b : Bool, (probe c * osc b * z).re * mic b u := by
  rw [mic_probe, ← mul_assoc, Fintype.sum_bool, osc, osc, mul_one,
    mul_right_comm _ Complex.I]
  simp only [mic, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

structure Solid (Y : Strip) : Prop where
  cont : Continuous Y
  compact : HasCompactSupport Y

section

variable {Y : Strip} (s : Solid Y)

lemma push_factor (Y : Strip) (T : Set ℝ) (z : ℂ) (K : Strip) :
    pushOn T (fun l => z * K l) Y = z * pushOn T K Y := by
  simp only [pushOn, mul_assoc, integral_const_mul]

include s

lemma integrable_mul {K : Strip} (h : Continuous K)
    (μ : Measure Desk) [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun l => K l * Y l) μ :=
  (h.mul s.cont).integrable_of_hasCompactSupport s.compact.mul_left

lemma push_integral {K : Strip} (h : Continuous K) (T : Set ℝ) :
    pushOn T K Y = ∫ l, K l * Y l ∂((volume.restrict T).prod volume) :=
  (integral_prod _ (integrable_mul s h _)).symm

lemma mic_push {K : Desk → ℝ} (h : Continuous K) (T : Set ℝ) (c : Bool) :
    mic c (pushOn T (fun l => K l) Y) =
      ∫ l, K l * mic c (Y l) ∂((volume.restrict T).prod volume) := by
  have hK : Continuous (fun l => (K l : ℂ)) := Complex.continuous_ofReal.comp h
  rw [push_integral s hK T, ← (mic c).integral_comp_comm (integrable_mul s hK _)]
  apply integral_congr_ae
  exact .of_forall fun l => (mic c).map_smul (K l) (Y l)

lemma mic_push_mix {K : Desk → ℝ} (h : Continuous K)
    (T : Set ℝ) (c : Bool) (z : ℂ) :
    mic c (z * pushOn T (fun l => K l) Y) =
      ∑ b : Bool, (probe c * osc b * z).re *
        ∫ t in T, ∫ p, K (t, p) * mic b (Y (t, p)) := by
  rw [mic_mix]
  apply Finset.sum_congr rfl
  intro b _
  rw [mic_push s h, integral_prod]
  have hc : Continuous (fun l => K l * mic b (Y l)) :=
    h.mul ((mic b).continuous.comp s.cont)
  exact hc.integrable_of_hasCompactSupport (s.compact.comp_left ((mic b).map_zero)).mul_left

lemma push_sum {u : Finset ℕ} {F : ℕ → Strip}
    (h : ∀ e ∈ u, Continuous (F e)) (T : Set ℝ) :
    pushOn T (fun l => ∑ e ∈ u, F e l) Y = ∑ e ∈ u, pushOn T (F e) Y := by
  rw [push_integral s (continuous_finsetSum u h)]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum u (fun e he => integrable_mul s (h e he) _)]
  exact Finset.sum_congr rfl fun e he => (push_integral s (h e he) T).symm

end

def mask (j i : UnitID) (e : ℕ) (l : Desk) : Set ℝ :=
  if j = i ∧ e = 0 then Set.Iio l.1 else Set.univ

section

variable {p : Cabinet UnitID} {k : Kernels UnitID} {N : ℕ}

lemma packet_sum {Y : Strip} (s : Solid Y) (z : ℂ) (hN : 0 < N)
    {j i : UnitID} (hc : ∀ e, Continuous (k j i e)) (l : Desk) :
    sent (crossKernel k z N j i) Y l +
        (if j = i then early (earlyKernel k i) Y l else 0) =
      ∑ e ∈ Finset.range N, (z ^ e)⁻¹ *
        pushOn (mask j i e l) (fun m => k j i e (l, m)) Y := by
  let f (e : ℕ) (m : Desk) := (z ^ e)⁻¹ * k j i e (l, m)
  let v (e : ℕ) := (z ^ e)⁻¹ * pushOn (mask j i e l) (fun m => k j i e (l, m)) Y
  have hsent : sent (crossKernel k z N j i) Y l = ∑ e ∈ crossRange N j i, v e := by
    have eq : (fun m => crossKernel k z N j i (l, m)) =
        (fun m => ∑ e ∈ crossRange N j i, f e m) :=
      funext fun m => Finset.sum_apply ..
    have hf (e : ℕ) (_ : e ∈ crossRange N j i) : Continuous (f e) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((hc e).comp (continuous_const.prodMk continuous_id)))
    rw [sent, eq, push, push_sum s hf]
    apply Finset.sum_congr rfl
    intro e he
    dsimp only [v]
    rw [mask, ite_eq_right (mem_crossRange.mp he).2]
    exact push_factor ..
  rw [hsent]
  change _ = ∑ e ∈ Finset.range N, v e
  by_cases he : j = i
  · subst j
    have h0 : v 0 = early (earlyKernel k i) Y l := by
      dsimp only [v]
      rw [mask, ite_eq_left ⟨rfl, rfl⟩, pow_zero, inv_one, one_mul]
      rfl
    have hu : crossRange N i i = (Finset.range N).erase 0 := by
      ext e; simp only [mem_crossRange, true_and, Finset.mem_erase, Finset.mem_range, and_comm]
    rw [ite_eq_left rfl, ← h0, hu]
    exact Finset.sum_erase_add _ _ (Finset.mem_range.mpr hN)
  · have hu : crossRange N j i = Finset.range N := by
      ext e
      rw [mem_crossRange, Finset.mem_range, and_iff_left (mt And.left he)]
    rw [ite_eq_right he, add_zero, hu]

lemma heard {Y : UnitID → Strip} (s : ∀ i ∈ p.active, Solid (Y i))
    (z : ℂ) (hN : 0 < N) {j : UnitID} (hj : j ∈ p.active)
    (hc : ∀ i ∈ p.active, ∀ e, Continuous (k j i e)) (l : Desk) (c : Bool) :
    mic c ((∑ i ∈ p.active, sent (crossKernel k z N j i) (Y i) l)
        + early (earlyKernel k j) (Y j) l) =
      ∑ i ∈ p.active, ∑ b : Bool, ∑ e ∈ Finset.range N,
        (probe c * osc b * (z ^ e)⁻¹).re *
          ∫ t in mask j i e l, ∫ u, k j i e (l, (t, u)) * mic b (Y i (t, u)) := by
  have hself :
      (∑ i ∈ p.active, if j = i then early (earlyKernel k i) (Y i) l else 0) =
        early (earlyKernel k j) (Y j) l := by simp [hj]
  rw [← hself, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [packet_sum (s _ hi) z hN (hc i hi), map_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => mic_push_mix (s _ hi)
    ((hc i hi e).comp (continuous_const.prodMk continuous_id)) _ c _

lemma pushE_marked {i : UnitID} (hi : p.pin = some i) {Y : Strip} (s : Solid Y)
    (k : Kernels UnitID) (z : ℂ) (N : ℕ) (b : Bool) :
    mic b (push ((p.board k z N).E () i) Y) =
      -((p.gain i)⁻¹ * ∫ l, stamp l * mic b (Y l)) := by
  have e : (p.board k z N).E () i =
      fun l => -(p.gain i : ℂ)⁻¹ * stamp l := by
    funext l
    change _ * (p.col i l : ℂ) = _
    rw [col, ite_eq_left hi]
  have hz (u : ℂ) :
      mic b (-(p.gain i : ℂ)⁻¹ * u) = -((p.gain i)⁻¹ * mic b u) := by
    rw [neg_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_neg, map_smul, smul_eq_mul]
  rw [e, push, push_factor, hz, mic_push s stamp_cd.continuous, Measure.restrict_univ]
  rfl

lemma pushE_zero {i : UnitID} (hi : p.pin ≠ some i)
    (Y : Strip) (k : Kernels UnitID) (z : ℂ) (N : ℕ) :
    push ((p.board k z N).E () i) Y = 0 := by
  have e : (p.board k z N).E () i = 0 := by
    funext l
    change _ * (p.col i l : ℂ) = 0
    rw [col, ite_eq_right hi, Pi.zero_apply, Complex.ofReal_zero, mul_zero]
  simp only [e, push, pushOn, Pi.zero_apply, zero_mul, integral_zero]

/-! ## From a board play -/

def pair (a : Script) (i : UnitID) (l : Desk) : ℂ :=
  (a i false l : ℂ) + Complex.I * a i true l

/-- The feed is cut off just to ensure it is bounded; the original offset data
is still used in the demand formula. -/
def feed (p : Cabinet UnitID) (a : Script) (i : UnitID) : Strip :=
  if i ∈ p.active then (fun l => clip l * pair a i l) else 0

lemma small_duty {δ : ℝ} (h : δ ≤ 1) {l : Desk} (hl : l ∈ duty δ δ) :
    ‖l‖ ≤ 1 := (max_le hl.1 hl.2).trans h

lemma feed_read {a : Script} {i : UnitID} (hi : i ∈ p.active)
    {l : Desk} (hl : ‖l‖ ≤ 1) (b : Bool) :
    mic b (p.feed a i l) = a i b l := by
  rw [feed, ite_eq_left hi, clip_one hl, Complex.ofReal_one, one_mul]
  cases b <;> simp [mic, pair]

lemma feed_zero {a : Script} (h : ∀ i ∈ p.active, ∀ b, a i b = 0) :
    p.feed a = 0 := by
  funext i l
  unfold feed
  split
  · next hi => simp only [pair, h i hi, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
  · rfl

/-- Exact cabinet channel law. -/
structure Concert (p : Cabinet UnitID) (k : Kernels UnitID) (N : ℕ) (z q : ℂ)
    (a Z : Script) (v : ℂ) (M : ℂ → Prop) : Prop where
  cd (i : UnitID) : i ∈ p.active → ∀ b, ContDiff ℝ ∞ (Z i b)
  support (i : UnitID) : i ∈ p.active → ∀ b,
    Function.support (Z i b) ⊆ duty (p.width i) (p.width i)
  demand (i : UnitID) : i ∈ p.active → ∀ b,
    (p.device i).Demands (p.h i) (p.width i) (p.width i) (Z i b)
      (sound p.active N k p.col z q a Z i b)
  observation (b : Bool) : p.obs (fun i => Z i b) = (probe b * v).re
  blank : p.pin = none → q = 0
  margin : (∀ i ∈ p.active, ∀ b, a i b = 0) → v = 1 → M q

def project (Y : UnitID → Strip) : Script :=
  fun i b l => mic b (Y i l)

lemma require_channel (u : Jack) {f : Strip} (hu : 0 < u.δ)
    (hf : ContDiff ℝ ∞ f) (b : Bool) :
    u.L.Demands u.h u.δ u.r (fun l => mic b (u.emit f l)) (fun l => mic b (f l)) := by
  cases b
  · exact u.demand_re hu hf
  · exact u.demand_im hu hf

lemma play_concert {z v : ℂ} {a : Script} {M : ℂ → Prop} {j : ℕ} {C : ℝ}
    (cert : p.Cert k z N j C M)
    (hc : ∀ i ∈ p.active, ∀ s ∈ p.active, ∀ e, Continuous (k i s e))
    (hN : 0 < N) (hv : p.pin = none → v = 0)
    {y : UnitID → Strip} {q : Unit → ℂ}
    (play : (p.board k z N).Plays (p.feed a) (fun _ => v) y q)
    (hY : ∀ i ∈ p.active, ContDiff ℝ ∞ ((p.board k z N).emits y i)) :
    p.Concert k N z (q ()) a (project ((p.board k z N).emits y)) v M := by
  let B := p.board k z N
  let Y := B.emits y
  have ready (i : UnitID) (hi : i ∈ p.active) := cert.ready.jack i hi
  have support (i : UnitID) (hi : i ∈ p.active) :
      Function.support (Y i) ⊆ duty (p.width i) (p.width i) :=
    (ready i hi).support (play.cd i hi)
  have s (i : UnitID) (hi : i ∈ p.active) : Solid (Y i) :=
    ⟨(hY i hi).continuous, HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Desk) 1) (fun _ hl =>
        mem_closedBall_zero_iff.mpr
          (small_duty (ready i hi).width (support i hi hl)))⟩
  have hedge : B.D () () * q () - (∑ i ∈ p.active, push (B.E () i) (Y i)) = v := by
    have e := play.edge ()
    rwa [Board.row, Fintype.sum_unique] at e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi b => (mic b).contDiff.comp (hY i hi)
  · intro i hi b l hl
    change mic b (Y i l) ≠ 0 at hl
    apply support i hi
    exact fun he => hl (by rw [he, map_zero])
  · intro i hi b
    refine (require_channel (B.jack i) (ready i hi).pos (play.cd i hi) b).congr ?_
    intro l hl
    change mic b (y i l) = _
    have loop := congrFun (play.loop i hi) l
    rw [Fintype.sum_unique, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, add_assoc] at loop
    have col :
        mic b (q () * (p.col i l : ℂ)) = (probe b * q ()).re * p.col i l := by
      rw [mic_probe, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    rw [loop, map_add, map_add, feed_read hi (small_duty (ready i hi).width hl)]
    exact congrArg₂ (· + ·) (congrArg (_ + ·) col) (heard s z hN hi (hc i hi) l b)
  · intro b
    rw [← mic_probe, obs]
    cases hp : p.pin with
    | none => rw [hv hp, map_zero]
    | some i =>
      have hi := (cert.pin hp).1
      have hd : B.D () () = 0 := by simp only [B, board, hp]
      rw [hd, zero_mul, zero_sub, Finset.sum_eq_single_of_mem i hi] at hedge
      · rw [← hedge, map_neg]
        exact (neg_eq_iff_eq_neg.mpr (pushE_marked hp (s i hi) k z N b)).symm
      · intro t _ ht
        exact pushE_zero (fun he => ht (Option.some.inj (he.symm.trans hp))) _ _ _ _
  · intro hp
    have hd : B.D () () = 1 := by simp only [B, board, hp]
    rw [hv hp, hd, one_mul, Finset.sum_eq_zero, sub_zero] at hedge
    · exact hedge
    · intro i _
      exact pushE_zero (by rw [hp]; simp) _ _ _ _
  · intro ha hone
    have hn : p.pin ≠ none := fun he => one_ne_zero (hone.symm.trans (hv he))
    rw [feed_zero ha, hone] at play
    exact cert.margin hn _ _ play

end

/-! ## Tameness -/

variable {β : Budget}

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma tame_congr {f g : Hy (E → F)} (hf : Tame β f) (he : Ev (g = f)) : Tame β g := by
  refine ⟨?_, fun x => (hf.jets x).congr ?_⟩
  · filter_upwards [hf.cd, he] with _ hc he
    rwa [he]
  · filter_upwards [he] with _ he
    rw [he]

lemma tame_compact {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Tame β f := by
  refine ⟨ev_const.mpr hf, fun x => ?_⟩
  by_cases hx : Ev (x ∈ tsupport f)
  · exact AllJetAt.of_compact hc (fun _ _ => hf.contDiffAt) hx
  · exact AllJetAt.zero.congr ((ev_not.mpr hx).mono fun hn =>
      notMem_tsupport_iff_eventuallyEq.mp hn)

lemma tame_zero : Tame β (fun _ : E => (0 : F)) :=
  ⟨.of_forall contDiff_const, fun _ => AllJetAt.zero⟩

lemma tame_map {f : Hy (E → F)} (hf : Tame β f) (L : F →L[ℝ] G) :
    Tame β (fun x => L (f x)) :=
  ⟨hf.cd.mono fun hc => L.contDiff.comp hc, fun x => (hf.jets x).map L⟩

lemma tame_add {f g : Hy (E → F)} (hf : Tame β f) (hg : Tame β g) :
    Tame β (fun x => f x + g x) :=
  ⟨(hf.cd.and hg.cd).mono fun h => h.1.add h.2, fun x => (hf.jets x).add (hg.jets x)⟩

lemma tame_mul {f g : Hy (E → ℂ)} (hf : Tame β f) (hg : Tame β g) :
    Tame β (fun x => f x * g x) :=
  ⟨(hf.cd.and hg.cd).mono fun h => h.1.mul h.2, fun x =>
    ((hf.jets x).mul (hg.jets x)).mono (.of_ev_eq (.of_forall (one_mul _)))⟩

lemma tame_cost {f : Hy (E → F)} {C : Hy ℝ} {j : Hy ℕ} (hC : C ≲[β] 1)
    (hj : Near atTop j) (hf : Ev (ContDiff ℝ ∞ f))
    (hb : Ev (∀ x, jnorm j f x ≤ C)) : Tame β f := by
  refine ⟨hf, fun x m => JetAt.of_bound hC ?_⟩
  have hm : Ev (m ≤ j) := hj.tendsto.eventually (eventually_ge_atTop m)
  filter_upwards [hf, hb, hm] with _ hc h hm
  exact ⟨hc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
    (jnorm_mono hm).trans (h _)⟩

end

variable {p : Hy (Cabinet UnitID)}

lemma tame_column (p : Hy (Cabinet UnitID)) (i : Hy UnitID) :
    Tame β (p.col i) := by
  by_cases hi : Ev (p.pin = some i)
  · exact tame_congr (tame_compact stamp_cd stamp_compact) (hi.mono fun h => ite_eq_left h)
  · exact tame_congr tame_zero ((ev_not.mpr hi).mono fun h => ite_eq_right h)

lemma tame_feed {a : Hy Script} {i : Hy UnitID}
    (hi : Ev (i ∈ p.active)) (ha : ∀ b : Bool, Tame β (a i b)) :
    Tame β (p.feed a i) ∧ Ev (SmoothB (p.feed a i)) := by
  have tI : Tame β (fun _ : Desk => Complex.I) :=
    ⟨.of_forall contDiff_const, fun _ => AllJetAt.const (.const _)⟩
  have tp : Tame β (pair a i) := tame_add (tame_map (ha false) Complex.ofRealCLM)
    (tame_mul tI (tame_map (ha true) Complex.ofRealCLM))
  have tf : Tame β (p.feed a i) :=
    tame_congr (tame_mul
        (tame_map (tame_compact clip_cd clip_compact) Complex.ofRealCLM) tp)
      (hi.mono fun h => ite_eq_left h)
  refine ⟨tf, ?_⟩
  filter_upwards [tf.cd, hi] with _ cd h
  refine SmoothB.of_compact cd ?_
  rw [feed, ite_eq_left h]
  exact (clip_compact.comp_left Complex.ofReal_zero).mul_right

/-- A certified loop with all costs now in budget. The extra hypotheses
on devices apply to arbitrary test inputs and will come directly from
the narrow device design (and the bounds on inverse widths). -/
structure Charged (β : Budget) (p : Hy (Cabinet UnitID)) (k : Hy (Kernels UnitID))
    (z : Hy ℂ) (N j : Hy ℕ) (C : Hy ℝ) (M : Hy (ℂ → Prop)) : Prop where
  cert : Ev (p.Cert k z N j C M)
  length : Ev (0 < N)
  order : Near atTop j
  cost : C ≲[β] 1
  kernels : Ev (∀ i ∈ p.active, ∀ s ∈ p.active, ∀ e, Continuous (k i s e))
  width (i : Hy UnitID) : Ev (i ∈ p.active) → (p.width i)⁻¹ ≲[β] 1
  device (i : Hy UnitID) : Ev (i ∈ p.active) → ∀ {y : Hy (Desk → ℝ)},
    Tame β y → Tame β (p.device i y)

namespace Charged

variable {k : Hy (Kernels UnitID)} {z : Hy ℂ} {N j : Hy ℕ} {C : Hy ℝ}
  {M : Hy (ℂ → Prop)} (h : Charged β p k z N j C M)
include h

lemma of_cost {x : Hy ℝ} (hb : Ev (|x| ≤ C)) : x ≲[β] 1 :=
  .trans (.of_abs_le (hb.mono fun he => he.trans (le_abs_self _))) h.cost

lemma tamed : Board.Tamed β (p.board k z N) where
  card :=
    .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (h.cert.mono fun hc => hc.card)) h.cost
  jack i hi := by
    have hr : Ev ((p.jack k i).Ready C 1) :=
      (h.cert.and hi).mono fun he => he.1.ready.jack _ he.2
    exact {
      ready := hr.mono fun he => ⟨_, he⟩
      gain := h.of_cost (hr.mono fun he => he.gain)
      strength := h.of_cost ((h.cert.and hi).mono fun he => he.1.h _ he.2)
      inv := h.width i hi
      S := tame_cost h.cost h.order (hr.mono fun he => he.regular.cd)
        ((h.cert.and hi).mono fun he => he.1.early _ he.2)
      device := h.device i hi }
  K i s hi hs := by
    apply tame_cost h.cost h.order
    · filter_upwards [h.cert, hi, hs] with _ hc hi hs
      exact (hc.ready.K _ hi _ hs).cd
    · filter_upwards [h.cert, hi, hs] with _ hc hi hs
      exact hc.cross _ hi _ hs
  C i _ _ := tame_map (tame_column p i) Complex.ofRealCLM

omit h in
lemma unit_cost {v : Hy ℂ} (hv : ‖v‖ ≲[β] 1) :
    ‖(fun _ : Unit => v)‖ ≲[β] 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl))) hv

/-- Solve with arbitrary in-budget offsets and observation goal. -/
theorem solve [Loop.API] {a : Hy Script} {v : Hy ℂ}
    (ha : ∀ i : Hy UnitID, Ev (i ∈ p.active) → ∀ b : Bool, Tame β (a i b))
    (hv : ‖v‖ ≲[β] 1) (hblank : Ev (p.pin = none → v = 0)) :
    ∃ (q : Hy ℂ) (Z : Hy Script), (‖q‖ ≲[β] 1) ∧
      Ev (p.Concert k N z q a Z v M) ∧
      ∀ i : Hy UnitID, Ev (i ∈ p.active) → ∀ b : Bool,
        Emits β (p.width i) (p.width i) (Z i b) := by
  have ex : Ev (∃ B, |B| ≤ C ∧ ∃ η, (p.board k z N).Good B η) :=
    h.cert.mono fun hc => hc.good
  obtain ⟨B, hB⟩ := ev_exists.mp ex
  have hf : Ev ((p.board k z N).Data (p.feed a)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (tame_feed hi (ha i hi)).2
  obtain ⟨y, q, play, hq, hy⟩ := Loop.API.solve h.tamed hB.right (h.of_cost hB.left) hf
    (fun i hi => (tame_feed hi (ha i hi)).1) (unit_cost hv)
  let Y : Hy (UnitID → Strip) := (p.board k z N).emits y
  have hY : Ev (∀ i ∈ p.active, ContDiff ℝ ∞ (Y i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (hy i hi).2.cd
  have hc : Ev (p.Concert k N z (q ()) a (project Y) v M) := by
    filter_upwards [h.cert, h.kernels, h.length, hblank, play, hY]
    exact fun _ hc hk hn hb he => play_concert hc hk hn hb he
  refine ⟨q (), project Y, ?_, hc, fun i hi b => ?_⟩
  · exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..))) hq
  · exact ⟨tame_map (hy i hi).2 (mic b),
      (hc.and hi).mono fun he => he.1.support _ he.2 b⟩

end Charged
end Cabinet
end

/-!
# Microphone and column

Two smooth patches to realize device voltage injection and measurement. On a short patch of
lanes just before the vertex diamond, lay a metric perturbation whose phase reading supplies
the defect column. On an outgoing patch, lay an adjoint test pairing with the emitted density
to give the device observation. Normalize with coordinate volume and contract everywhere with
dualizing tensors, possible straight from the receive/emit laws.
-/

section
namespace Measure
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Stab.Port Stab.Laser.Ray EAlg Replay Ultra MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Algebra at the metric -/

section
open scoped SmoothAt
open EAlg.Reduced Matrix

def button (g : Mat 4 4) : Ten ℝ :=
  let u := encode g
  let e : V 4 := Pi.single 0 1
  (-2 / Real.exp (2 * size u)) • ((lift u)⁻¹ *ᵥ ten (vecMulVec e e))

def foil (g : Mat 4 4) : Ten ℝ :=
  let u := encode g
  let a := g⁻¹ 0
  (den u / 2) • ((lift u)ᵀ *ᵥ dualTen (vecMulVec a a))

theorem dual_pair (v w : V 4) :
    dualTen (vecMulVec v v) ⬝ᵥ ten (vecMulVec w w) = (v ⬝ᵥ w) ^ 2 := by
  rw [dualTen_dot]
  simp only [ten_ix, vecMulVec_apply, pow_two, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem button_reads (g : Bichar.Met) (z : Sky) (h : z.nullVec g 0 ≠ 0) :
    Signal.receive g z ⬝ᵥ button (g z.1) = z.nullVec g 0 := by
  simp only [Signal.receive, button]
  rw [neg_dotProduct, smul_dotProduct, dotProduct_smul, ← dot_mv, mv_inv (lift_det _),
    Sky.src, smul_dotProduct, dual_pair, dotProduct_single, mul_one]
  simp only [smul_eq_mul]
  field_simp

theorem foil_senses {g : Mat 4 4} (hg : Sliced g) (k : V 4) :
    foil g ⬝ᵥ emit (encode g) k = (-(g⁻¹ *ᵥ k) 0) ^ 2 := by
  have h := good_encode hg
  simp only [foil, emit]
  rw [smul_dotProduct, dotProduct_smul, ← dot_mv, mv_inv (lift_det _), dual_pair,
    smul_eq_mul, smul_eq_mul, neg_sq]
  change _ = (g⁻¹ 0 ⬝ᵥ k) ^ 2
  field_simp [h.den_pos.ne']

theorem button_cd {g : Mat 4 4} (hg : Sliced g) : ContDiffAt ℝ ω button g := by
  have he : ContDiffAt ℝ ω encode g := encode_cd contDiffAt_id (sliced_entry hg).ne'
  unfold button
  smooth_at [lift_cd, size_cd]
  · exact Real.exp_ne_zero _
  · exact lift_det _

theorem foil_cd {g : Mat 4 4} (hg : Sliced g) : ContDiffAt ℝ ω foil g := by
  have he : ContDiffAt ℝ ω encode g := encode_cd contDiffAt_id (sliced_entry hg).ne'
  unfold foil
  smooth_at [den_cd, lift_cd]
  · exact good_encode hg
  · unfold vecMulVec
    smooth_at
    exact hg.det_ne

end

/-! ## A pair of patches

False: column wave for injection. True: sensor for observation.
In both cases we use an arbitrary profile `s` of physical labels
and a unit pulse along-ray in chamber time, short on the zoom scale.

* Column, on incoming lanes: `button` has pairing V with the receiving row,
  for V the zeroth component of the physical null vector. So `button`/V
  times pulse times profile injects exactly that profile.
* Sensor, on outgoing lanes: `foil` has pairing V² with the outgoing emitter.
  For testing the equation source with coordinate volume, we can thus
  use `foil`/V times pulse times profile, with an extra factor of metric
  volume and conformal exponential: with the flux defined in `Way`,
  all other factors cancel (`pulse_emit`). Pairing with the emission
  wave therefore measures the pairing of the profile with the label
  density (`senses`).

We'll only ask this for intrinsic data with `Way.Good`; in particular
we have room for both patches. We check smoothness when proving the cost
bounds.
-/

def target : Bool → ℝ
  | false => -0.2
  | true => 0.2

def smear (b : Bool) : ContDiffBump (target b) :=
  ⟨0.01, 0.04, by norm_num, by norm_num⟩

section
variable (W : Way) (i : UnitID)

def window (b : Bool) : Set ℝ :=
  W.zoomTime i ⁻¹' Icc (target b - 0.04) (target b + 0.04)

def pulse (b : Bool) (t : ℝ) : ℝ :=
  (smear b).normed volume (W.zoomTime i t) * (W.span i)⁻¹

theorem pulse_support (b : Bool) : Function.support (pulse W i b) ⊆ window W i b := by
  intro t ht
  change _ * _ ≠ 0 at ht
  have h : W.zoomTime i t ∈ Function.support ((smear b).normed volume) :=
    left_ne_zero_of_mul ht
  rw [ContDiffBump.support_normed_eq, Real.ball_eq_Ioo] at h
  exact ⟨h.1.le, h.2.le⟩

theorem pulse_int (b : Bool) (h : 0 < W.span i) : ∫ t, pulse W i b t = 1 := by
  simp only [pulse, Way.zoomTime, sub_eq_add_neg]
  rw [integral_mul_const, integral_add_right_eq_self
    (fun t => (smear b).normed volume (t / W.span i)), MeasureTheory.Measure.integral_comp_div,
    ContDiffBump.integral_normed, abs_of_pos h, smul_eq_mul, mul_one, mul_inv_cancel₀ h.ne']

theorem window_compact (b : Bool) (h : 0 < W.span i) : IsCompact (window W i b) := by
  have e : window W i b = Icc ((target b - 0.04) * W.span i + W.time i)
      ((target b + 0.04) * W.span i + W.time i) := by
    ext t
    simp only [window, mem_preimage, mem_Icc, Way.zoomTime, le_div_iff₀ h, div_le_iff₀ h,
      le_sub_iff_add_le, sub_le_iff_le_add]
  rw [e]; exact isCompact_Icc

def body (b : Bool) (x : V 4) : Ten ℝ :=
  let g := W.met i.origin x
  if b then
    (W.vol i.origin x * Real.exp (-(2 * (W.clock i (W.proper i.origin x) - x 0)))) • foil g
  else button g

def raw (b : Bool) (s : Label → ℝ) : Wave := fun x =>
  ((pulse W i b (x 0) * s (W.label i.origin x)) * (W.nullVec i.origin x 0)⁻¹) •
    body W i b x

open scoped Classical in
def patch (b : Bool) (s : Label → ℝ) : Wave := fun x =>
  if W.On i.origin i (W.label i.origin x) x then raw W i b s x else 0

structure Scene : Prop where
  good : W.Good
  has : W.has i

structure Shape (s : Label → ℝ) : Prop where
  compact : HasCompactSupport s
  small : tsupport s ⊆ W.labels i

namespace Scene

variable {W i} (G : Scene W i)
variable {b : Bool} {s : Label → ℝ} {x : V 4} {l : Label}

def box (W : Way) (i : UnitID) (b : Bool) (s : Label → ℝ) : Set (V 4) :=
  {y | Label.unpack y ∈ tsupport s ∧ y 0 ∈ window W i b}

theorem support_image : Function.support (patch W i b s) ⊆
    W.map i.origin i '' box W i b s := by
  intro x hx
  rw [Function.mem_support, patch] at hx
  split at hx
  case isFalse => exact (hx rfl).elim
  case isTrue h =>
    rw [raw] at hx
    have hd : pulse W i b (x 0) * s (W.label i.origin x) ≠ 0 :=
      fun e => hx (by rw [e, zero_mul, zero_smul])
    refine ⟨(W.label i.origin x).pack (x 0), ⟨?_, pulse_support W i b (left_ne_zero_of_mul hd)⟩,
      (W.map_pack ..).trans h.eq⟩
    rw [Label.unpack_pack]
    exact subset_tsupport s (right_ne_zero_of_mul hd)

include G
variable {t : ℝ}

omit G in
theorem zoom_gap (ht : t ∈ window W i b) : 0.1 ≤ |W.zoomTime i t| ∧ |W.zoomTime i t| ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := ht
  cases b
  · unfold target at hhi hlo
    exact ⟨(le_abs.mpr (.inr (by linarith only [hhi]))),
      abs_le.mpr ⟨le_trans (by norm_num) hlo, hhi.trans (by norm_num)⟩⟩
  · unfold target at hhi hlo
    exact ⟨(le_abs.mpr (.inl (le_trans (by norm_num) hlo))),
      abs_le.mpr ⟨le_trans (by norm_num) hlo, hhi.trans (by norm_num)⟩⟩

omit G in
theorem separate (ht : t ∈ window W i true) : t ∉ window W i false :=
  fun hf => (not_le.mpr (by norm_num [target])) (ht.1.trans hf.2)

theorem sleeve_before (hl : l ∈ W.labels i) (ht : t ∈ window W i b)
    {r} (hr : r ∈ Way.sleeve) :
    W.reach i.origin i l r < t := by
  refine (G.good.reach_early G.has hl hr).trans_le ?_
  rw [← (G.good.zoomTime_mono G.has).le_iff_le, G.good.zoom_blowTime G.has]
  exact (abs_le.mp (zoom_gap ht).2).1

theorem kick_before (ht : t ∈ window W i b) : W.kick i.origin i < t :=
  G.sleeve_before (W.zero_label i) ht (Way.sleeve_mem (by norm_num) (by norm_num))

theorem start_before (hl : l ∈ W.labels i) (ht : t ∈ window W i b) :
    W.start i.origin i l < t :=
  (G.good.start_kick _ G.has hl).trans (G.kick_before ht)

theorem early (ht : t ∈ window W i false) : t < W.seam i .back := by
  rw [← (G.good.zoomTime_mono G.has).lt_iff_lt]
  exact ht.2.trans_lt (lt_trans (by norm_num [target, Way.L])
    (abs_lt.mp (G.good.seam_zoom G.has _)).1)

theorem late (ht : t ∈ window W i true) : W.seam i .out < t := by
  rw [← (G.good.zoomTime_mono G.has).lt_iff_lt]
  exact (abs_lt.mp (G.good.seam_zoom G.has _)).2.trans
    (lt_of_lt_of_le (by norm_num [target, Way.L]) ht.1)

theorem incoming (hl : l ∈ W.labels i) (ht : t ∈ window W i false) :
    t < W.clock i l.1 :=
  (G.early ht).trans (G.good.seams G.has hl).1

theorem outgoing (hl : l ∈ W.labels i) (ht : t ∈ window W i true) :
    W.clock i l.1 < t :=
  (G.good.seams G.has hl).2.trans (G.late ht)

theorem pass (hl : l ∈ W.labels i) (ht : t ∈ window W i b) :
    W.Pass i.origin i l t :=
  ⟨G.has, hl, G.start_before hl ht, fun _ => by
    cases b
    · exact (G.incoming hl ht).ne
    · exact (G.outgoing hl ht).ne'⟩

theorem localize (h : W.On i.origin i l x) (ht : x 0 ∈ window W i b) :
    rad (sp x) < 0.12 ∧ x ∈ W.exterior i.origin := by
  have hr : (0.12 : ℝ) ∈ Way.sleeve := Way.sleeve_mem (by norm_num) (by norm_num)
  refine ⟨(G.good.on_reach h hr).2.mp (G.sleeve_before h.small ht hr), ?_⟩
  rw [← h.eq]
  cases b
  · exact (G.good.back_stretch G.has h.small h.after (G.early ht).le).2
  · exact (G.good.out_stretch G.has h.small (G.late ht).le).2

theorem span : 0 < W.span i := G.good.span_pos G.has

theorem pos (h : W.On i.origin i l x) : 0 < W.nullVec i.origin x 0 := by
  simpa [Way.orientation] using G.good.null_pos h

theorem null (h : W.On i.origin i l x) :
    (W.sky i.origin i l (x 0)).nullVec (W.met i.origin) = W.nullVec i.origin x := by
  rw [Sky.nullVec, W.sky_place, h.eq, Way.nullVec, G.good.k_sky h,
    Way.orientation, ite_eq_left rfl, one_smul]

theorem sliced (h : W.On i.origin i l x) : Sliced (W.met i.origin x) :=
  G.good.sliced _ ((show rad (sp x) < 0.138 from G.good.on_field h).le.trans (by norm_num))

theorem map (h : W.On i.origin i l x) :
    DifferentiableAt ℝ (W.map i.origin i) (l.pack (x 0)) := by
  let y := l.pack (x 0)
  have hp : ContDiffAt ℝ ∞ (Function.uncurry (W.place i.origin i))
      (Label.unpack y, y 0) := by
    unfold y
    rw [Label.unpack_pack]
    exact G.good.place_cd G.has h.small h.after.le
  have hc : ContDiffAt ℝ ∞ (W.map i.origin i) y :=
    hp.comp y (Label.cd_unpack.contDiffAt.prodMk (contDiffAt_apply ..))
  exact hc.differentiableAt (by decide)

theorem jac (h : W.On i.origin i l x) :
    (jacmat (W.map i.origin i) (l.pack (x 0))).det ≠ 0 :=
  G.good.jac_ne G.has (Way.size_le h.small) h.after h.off

theorem compact_box (hs : Shape W i s) : IsCompact (box W i b s) := by
  have e : box W i b s = (fun p : Label × ℝ => p.1.pack p.2) '' (tsupport s ×ˢ window W i b) := by
    ext y
    constructor
    · exact fun hy => ⟨(Label.unpack y, y 0), hy, Label.pack_unpack y⟩
    · rintro ⟨⟨l, t⟩, ⟨hl, ht⟩, rfl⟩
      exact ⟨by rw [Label.unpack_pack]; exact hl, ht⟩
  rw [e]
  exact (hs.compact.prod (window_compact W i b G.span)).image
    (Label.cd_pack (m := ∞)).continuous

theorem boxOn (hs : Shape W i s) {y} (hy : y ∈ box W i b s) :
    W.On i.origin i (Label.unpack y) (W.map i.origin i y) :=
  (G.pass (hs.small hy.1) hy.2).on

theorem boxInv (hs : Shape W i s) :
    LeftInvOn (W.inv i.origin) (W.map i.origin i) (box W i b s) := by
  intro y hy
  rw [Way.inv, G.good.label_eq (G.boxOn hs hy)]
  exact Label.pack_unpack y

theorem boxDiff (hs : Shape W i s) {y} (hy : y ∈ box W i b s) :
    DifferentiableAt ℝ (W.map i.origin i) y := by
  rw [← Label.pack_unpack y]
  exact G.map (x := W.map i.origin i y) (G.boxOn hs hy)

theorem footprint (hs : Shape W i s) (hx : x ∈ tsupport (patch W i b s)) :
    W.On i.origin i (W.label i.origin x) x ∧ x 0 ∈ window W i b ∧
      W.label i.origin x ∈ tsupport s := by
  have hc : ContinuousOn (W.map i.origin i) (box W i b s) :=
    fun _ hy => (G.boxDiff hs hy).continuousAt.continuousWithinAt
  obtain ⟨y, hy, rfl⟩ :=
    closure_minimal support_image ((G.compact_box hs).image_of_continuousOn hc).isClosed hx
  rw [G.good.label_eq (G.boxOn hs hy)]
  exact ⟨G.boxOn hs hy, hy.2, hy.1⟩

theorem pulse_read (h : W.On i.origin i l x) :
    Signal.receive (W.met i.origin) (W.sky i.origin i l (x 0)) ⬝ᵥ patch W i false s x =
      pulse W i false (x 0) * s l := by
  have hon : W.On i.origin i (W.label i.origin x) x := G.good.label_eq h ▸ h
  rw [patch, ite_eq_left hon, raw, dotProduct_smul, G.good.label_eq h]
  have hr := button_reads (W.met i.origin) (W.sky i.origin i l (x 0))
    (by rw [G.null h]; exact (G.pos h).ne')
  rw [G.null h, W.sky_place, h.eq] at hr
  change _ * (_ ⬝ᵥ button _) = _
  rw [hr, inv_mul_cancel_right₀ (G.pos h).ne']

theorem pulse_emit (Z : Label → ℝ)
    (h : W.On i.origin i l x) (hout : W.clock i l.1 < x 0) :
    |(jacmat (W.map i.origin i) (l.pack (x 0))).det| *
      (patch W i true s x ⬝ᵥ W.emission i Z x) = pulse W i true (x 0) * (s l * Z l) := by
  have hf : foil (W.met i.origin x) ⬝ᵥ Reduced.emit (W.base i.origin x) (W.k i.origin x) =
      (W.nullVec i.origin x 0) ^ 2 := foil_senses (G.sliced h) _
  simp only [patch, Way.emission]
  rw [G.good.label_eq h, ite_eq_left h, ite_eq_left (And.intro h hout)]
  simp only [raw, body, ↓reduceIte, smul_dotProduct, dotProduct_smul, hf, smul_eq_mul,
    Way.flux, G.good.index_eq h, Way.inv, G.good.label_eq h, abs_of_pos (G.pos h), Real.exp_neg]
  have hv : W.vol i.origin x ≠ 0 :=
    (Real.sqrt_pos.2 (abs_pos.2 (G.sliced h).det_ne)).ne'
  field_simp [hv, (G.pos h).ne', G.jac h]

omit G in
theorem pack_integral (f : ℝ → ℝ) (g : Label → ℝ) :
    ∫ y : V 4, f (y 0) * g (Label.unpack y) = (∫ t, f t) * ∫ l, g l := by
  rw [integral_tx (n := 3)]
  simp only [Label.unpack, sp_tx]
  refine (integral_prod_mul (μ := volume) (ν := volume) f (fun x : V 3 => g (x 0, sp x))).trans ?_
  rw [integral_tx (n := 2)]
  simp only [sp_tx]
  rfl

/-- The sensing identity, with spacetime coordinate volume and physical label volume. -/
theorem senses (hs : Shape W i s) (Z : Label → ℝ) :
    ∫ x, patch W i true s x ⬝ᵥ W.emission i Z x = ∫ l, s l * Z l := by
  have hm := (G.compact_box (b := true) hs).measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
     (s := W.map i.origin i '' box W i true s)]
  swap
  · intro x hx
    rw [show patch W i true s x = 0 from by_contra fun h => hx (support_image h),
      zero_dotProduct]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun _ hy => (G.boxDiff hs hy).hasFDerivAt.hasFDerivWithinAt) (G.boxInv hs).injOn]
  trans ∫ y in box W i true s, pulse W i true (y 0) * (s (Label.unpack y) * Z (Label.unpack y))
  · refine setIntegral_congr_fun hm fun y hy => ?_
    have h := G.boxOn hs hy
    have d := G.pulse_emit (s := s) Z h (G.outgoing h.small hy.2)
    have det : (jacmat (W.map i.origin i) y).det = (fderiv ℝ (W.map i.origin i) y).det :=
      LinearMap.det_toMatrix' _
    rw [show W.map i.origin i y 0 = y 0 from rfl, Label.pack_unpack, det] at d
    exact d
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, pack_integral _ (fun l => s l * Z l),
    pulse_int _ _ _ G.span, one_mul]
  intro y hy
  by_contra h
  exact hy ⟨subset_tsupport s (left_ne_zero_of_mul (right_ne_zero_of_mul h)),
    pulse_support _ _ _ (left_ne_zero_of_mul h)⟩

/-! ### Support precautions -/

theorem avoids (ht : x 0 ∈ window W i b) {j : UnitID} (hj : W.has j)
    (he : i.origin = j.origin) : x ∉ W.diamond j (15 * Way.L) := by
  intro hx
  have h : |W.zoomTime j (x 0)| < 0.1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : |y 0| < 0.02 := (dia_time hy).trans (by norm_num [Way.L])
    have hm := G.good.stamp_err hj (s := y 0) (hy'.le.trans (by norm_num))
    rw [W.chart_time]
    linarith only [abs_sub_abs_le_abs_sub (W.zoomTime j (W.stamp j (y 0))) (y 0), hm, hy']
  have e := G.good.separated G.has hj he _ (zoom_gap ht).2 (h.le.trans (by norm_num))
  subst j
  exact h.not_ge (zoom_gap ht).1

theorem slot (ht : t ∈ window W i b) :
    i.age t ∈ Ioo 0.11 (Real.log 2 - 0.11) :=
  G.good.time_slot G.has _ (zoom_gap ht).2

omit G in
theorem age_unit {r : ℝ} (h : r ∈ Ioo 0.11 (Real.log 2 - 0.11)) :
    r ∈ Icc 0 1 :=
  ⟨le_trans (by norm_num) h.1.le,
    h.2.le.trans (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])⟩

open Cyl (shift)

omit G in
theorem shift_mono : Monotone shift :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Int.cast_le.mpr h)
    (Real.log_pos (by norm_num)).le

theorem slot_bounds (ht : t ∈ window W i b) :
    shift i.slot + 0.01 < t ∧ t < shift (i.slot + 1) := by
  obtain ⟨hlo, hhi⟩ := G.slot ht
  unfold UnitID.age at hlo hhi
  rw [Cyl.shift_add, show shift 1 = Real.log 2 by simp [Cyl.shift]]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem period (home : i.Home W.ticks) (ht : t ∈ window W i b) : t ∈ Ioo 0 W.period := by
  have h := shift_mono home.1
  rw [Cyl.shift_zero] at h
  obtain ⟨hlo, hhi⟩ := G.slot_bounds ht
  exact ⟨by linarith only [h, hlo], hhi.trans_le (shift_mono (Int.add_one_le_of_lt home.2))⟩

theorem off_stripe (ht : t ∈ window W i b) : ¬Stripe t := by
  rintro ⟨k, hlo, hhi⟩
  rcases le_or_gt k i.slot with h | h
  · exact (G.slot_bounds ht).1.not_ge (hhi.trans (add_le_add_left (shift_mono h) _))
  · exact (G.slot_bounds ht).2.not_ge ((shift_mono (Int.add_one_le_of_lt h)).trans hlo)

theorem taper (ht : t ∈ window W i b) {m : ℕ} (hm : 1 ≤ m) : veil (i.slot + m) t = 1 :=
  veil_one ((G.slot_bounds ht).2.le.trans (shift_mono (by omega)))

/-! ### Reading -/

variable {j : UnitID}

theorem read_here (hl : l ∈ W.labels i) :
    W.long i (patch W i false s) l = s l := by
  let J := Ioo (W.kick i.origin i) (W.clock i l.1)
  have hlo := (G.good.kick_seam G.has).trans (G.good.seams G.has hl).1
  unfold Way.long Way.read
  rw [intervalIntegral.integral_of_le hlo.le, integral_Ioc_eq_integral_Ioo]
  trans ∫ t in J, pulse W i false t * s l
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hp : W.Pass i.origin i l t :=
      ⟨G.has, hl, (G.good.start_kick _ G.has hl).trans ht.1, fun _ => ht.2.ne⟩
    simp only [Way.rate, W.sky_place]
    have m := G.pulse_read (s := s) hp.on
    rw [W.place_time] at m
    exact m
  rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero,
    pulse_int _ _ _ G.span, one_mul]
  intro t ht
  by_contra h
  have hw := pulse_support _ _ _ h
  exact ht ⟨G.kick_before hw, G.incoming hl hw⟩

omit G in
theorem wide (hl : l ∈ W.labels i) (ht : W.start i.origin i l ≤ t) :
    putAt i.origin (W.place i.origin i l t) ∈ W.footprint i :=
  .inr ⟨_, _, _, (Way.size_le hl).trans (by norm_num), ht, rfl⟩

theorem apart (hj : W.has j) (he : i.origin = j.origin) (hne : i ≠ j)
    (hl : l ∈ W.labels j) (ht : W.start j.origin j l ≤ t) :
    patch W i b s (W.place j.origin j l t) = 0 := by
  refine ite_eq_right fun hon => ?_
  have h := wide hon.small hon.after.le
  rw [hon.eq, he] at h
  exact disjoint_left.mp (G.good.clearance G.has hj hne) h (wide hl ht)

theorem read_apart (hj : W.has j) (he : i.origin = j.origin) (hne : i ≠ j)
    (hl : l ∈ W.labels j) :
    W.long j (patch W i false s) l = 0 := by
  unfold Way.long Way.read
  have hlo := (G.good.kick_seam hj).trans (G.good.seams hj hl).1
  rw [intervalIntegral.integral_of_le hlo.le]
  refine (setIntegral_congr_fun measurableSet_Ioc ?_).trans (integral_zero ..)
  intro t ht
  simp only [Way.rate, W.sky_place,
    G.apart hj he hne hl ((G.good.start_kick _ hj hl).trans ht.1).le, dotProduct_zero]

theorem silent (home : i.Home W.ticks) (hj : W.has j) (hj' : j.Home W.ticks)
    (he : i.origin = j.origin) (hl : l ∈ W.labels j)
    (ht : W.kick j.origin j ≤ t) {e : ℤ} (hne : e ≠ 0) :
    patch W i false s ((W.sky j.origin j l t).1 + tx (e * W.period) 0) = 0 := by
  have ht' := (G.good.start_kick _ hj hl).le.trans ht
  have R := G.good.repeat_echo e
  have hp : 0 < W.ticks := lt_of_lt_of_le (by decide) G.good.ticks_two
  rw [W.sky_place, Way.period, ← Cyl.shift_mul, ← R.place hj (Way.size_le hl) ht']
  apply G.apart ((R.has j).mpr hj) he
  · rintro rfl
    apply hne
    have h := Tag.epoch_eq_zero home
    rwa [UnitID.epoch_shift_mul _ _ hp, Tag.epoch_eq_zero hj', zero_add] at h
  · rwa [R.labels hj]
  · rw [R.start hj (Way.size_le hl)]
    exact add_le_add_left ht' _

end Scene
end

/-! ## Patch cost -/

open Stab.Port.Control

section
open SmoothBranching.Extensions
variable {B : Budget}

theorem jet_compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hb : Budget.level 1 ≤ B) {S : Hy (Set E)} (hS : Std 1 S)
    (hc : Ev (IsCompact S)) (h : Ev (∀ x ∈ S, ContDiffAt ℝ ∞ f x)) {x : Hy E}
    (hx : Ev (x ∈ S)) : SmoothJetAt B 1 f x := by
  have hcd : Ev (ContDiffAt ℝ ∞ f x) := by
    filter_upwards [h, hx] with _ hh he using hh x he
  refine ⟨fun j => ⟨hcd.mono (fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩, fun _ => hcd⟩
  have st : Std 1 (fun C : ℝ => ∀ y ∈ S, ‖jnorm j f y‖ ≤ C) := by ustd [hS]
  have hh : Ev (∃ C, ∀ y ∈ S, ‖jnorm j f y‖ ≤ C) := by
    filter_upwards [hc, h] with _ hc h
    exact hc.exists_bound_of_continuousOn <| fun y hy =>
      ((h y hy).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm.continuousWithinAt
  obtain ⟨C, hC, hbound⟩ := st.ev_exists.mp hh
  refine .trans (.of_abs_le ?_) (hC.level_bound.mono hb)
  filter_upwards [hbound, hx] with _ h hx using (h x hx).trans (le_abs_self _)

structure Fees (B : Budget) (W : Hy Way) (i : Hy UnitID) (x : Hy (V 4)) : Prop where
  span : (W.span i)⁻¹ ≲[B] 1
  zoom : SmoothJetAt B 1 (fun y => W.zoomTime i (y 0)) x
  label : SmoothJetAt B 1 (W.label i.origin) x
  met : SmoothJetAt B 1 (W.met i.origin) x
  sliced : ∃ S : Hy (Set (Mat 4 4)), Std 1 S ∧
    Ev (IsCompact S ∧ (∀ g ∈ S, Sliced g) ∧ W.met i.origin x ∈ S)
  vol : SmoothJetAt B 1 (W.vol i.origin) x
  age : SmoothJetAt B 1 (fun y => W.clock i (W.proper i.origin y) - y 0) x
  short : Ev (|W.clock i (W.proper i.origin x) - x 0| ≤ 1)
  null : SmoothJetAt B 1 (fun y => (W.nullVec i.origin y 0)⁻¹) x

variable {W : Hy Way} {i : Hy UnitID} {x : Hy (V 4)} {s : Hy (Label → ℝ)}

theorem Fees.bodyJet (hb : Budget.level 1 ≤ B)
    (h : Fees B W i x) (b : Bool) : SmoothJetAt B 1 (body W i b) x := by
  obtain ⟨S, hS, hplus⟩ := h.sliced
  unfold body
  cases b
  · exact h.met.comp_left (jet_compact hb hS (hplus.mono fun h => h.1)
      (hplus.mono fun h g hg => (button_cd (h.2.1 g hg)).of_le le_top)
      (hplus.mono fun h => h.2.2))
  have hf : SmoothJetAt B 1 (fun y => foil (W.met i.origin y)) x :=
    h.met.comp_left (jet_compact hb hS (hplus.mono fun h => h.1)
      (hplus.mono fun h g hg => (foil_cd (h.2.1 g hg)).of_le le_top)
      (hplus.mono fun h => h.2.2))
  have he := h.age.comp_left (g := fun t => Real.exp (-(2 * t))) (A := 1)
    (.of_compact isCompact_Icc (fun _ _ => (contDiffAt_const.mul contDiffAt_id).neg.exp)
      (h.short.mono fun h => abs_le.mp h))
  exact ((h.vol.mul he).smul hf).mono (by ugrow [])

theorem Fees.rawJet (hb : Budget.level 1 ≤ B)
    (h : Fees B W i x) (b : Bool) (ht : Ev (x 0 ∈ window W i b))
    (hs : SmoothJetAt B 1 s (W.label i.origin x)) :
    SmoothJetAt B 1 (raw W i b s) x := by
  have hp := h.zoom.comp_left (A := 1) (g := (smear b).normed volume)
    (.of_compact isCompact_Icc (fun _ _ => (smear b).contDiff_normed.contDiffAt) ht)
  have hspan : SmoothJetAt B 1 (fun _ => (W.span i)⁻¹) x := .const (by ugrow [h.span])
  exact (((((hp.mul hspan).mul (h.label.comp_left hs)).mul h.null).smul
    (h.bodyJet hb b))).mono (by ugrow [])

theorem tame_of_jets {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)}
    (h : ∀ x : Hy E, SmoothJetAt B 1 f x) : Tame B f := by
  refine ⟨?_, fun x => (h x).jet⟩
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => (h x).sm

theorem centered {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Hy E) :
    SmoothJetAt B 1 (fun y => y - x) x := by
  have h : SmoothJetAt B 1 (fun y => -x + y) x :=
    JAt.comp_add_left (f := fun y => y) (-x) (.id (by simp only [neg_add_cancel]; ugrow []))
  exact h.congr (.of_forall (.of_forall (fun y => sub_eq_neg_add ..)))

variable {H : Hy (UnitID → ℝ)} {K : Hy ℝ}

theorem fees (hb : Budget.level 1 ≤ B) (r : Way.Rig W K H) {b : Bool}
    (ho : Ev (W.On i.origin i (W.label i.origin x) x)) (ht : Ev (x 0 ∈ window W i b)) :
    Fees B W i x := by
  let τ := Budget.level 1
  have hi := ho.mono fun h => h.has
  have hl := ho.mono fun h => h.small
  have hG : Ev (Scene W i) := (r.good.and hi).mono fun h => ⟨h.1, h.2⟩
  have he : Ev (x ∈ W.exterior i.origin) := by
    filter_upwards [ho, hG, ht] with _ ho G ht using (G.localize ho ht).2
  have ha : Ev (i.age (x 0) ∈ Icc 0 1) :=
    (hG.and ht).mono fun h => Scene.age_unit (h.1.slot h.2)
  have age : i.age (x 0) ≲[τ] 1 := .of_le ha.left ha.right
  have p := r.lane_short ho (r.far ho he) age
  have m := r.met_field (he.mono fun h => h.1) i.origin
  have f := r.fare hi
  have hc : SmoothJetAt τ 1 (fun y => y 0 - x 0) x := (centered x).apply 0
  refine {
    span := .mono (by ugrow [f.span]) hb
    zoom := ((f.zoomTime age).comp_centered (x := x) (f := fun y : V 4 => y 0) hc).mono_budget hb
    label := p.label.mono_budget hb
    met := m.met.mono_budget hb
    sliced := ?_
    vol := m.vol.mono_budget hb
    age := JAt.mono_budget ?_ hb
    short := ?_
    null := JAt.mono_budget ?_ hb }
  · obtain ⟨S, hS, h⟩ := r.cabinet
    refine ⟨S, hS, ?_⟩
    filter_upwards [h, he] with _ h he
    have hm : rad (sp x) < 0.138 := he.1
    exact ⟨h.1, fun _ hx => h.2.1 hx, h.2.2 _ _ (hm.le.trans (by norm_num))⟩
  · have a : SmoothJetAt τ 1 (fun _ => i.age (x 0)) x := .const (by ugrow [age])
    refine ((p.proper.comp_left (f.clock hl)).sub (hc.add a)).congr ?_
    exact .of_forall (.of_forall fun y => by simp only [UnitID.age]; ring)
  · filter_upwards [hG, ha, hl] with _ G ha hl
    have h : i.age (W.clock i (W.proper i.origin x)) ∈ Icc 0 1 :=
      Scene.age_unit (G.good.clock_in_slot G.has hl)
    unfold UnitID.age at h ha
    exact abs_le.mpr ⟨by linarith only [ha.2, h.1], by linarith only [ha.1, h.2]⟩
  · have hn : Ev (‖W.nullVec i.origin x 0‖ ≠ 0) :=
      (hG.and ho).mono fun h => norm_ne_zero_iff.mpr (h.1.pos h.2).ne'
    exact ((p.null.apply 0).inv hn (by ugrow [p.null_order])).mono (by ugrow [])

theorem patch_tame (hb : Budget.level 1 ≤ B)
    (hG : Ev (Scene W i)) (b : Bool) (hs : Ev (Shape W i s)) (ht : Tame B s)
    (r : Way.Rig W K H) :
    Tame B (patch W i b s) := by
  refine tame_of_jets fun x => ?_
  by_cases hx : Ev (x ∈ tsupport (patch W i b s))
  · have fp : Ev (W.On i.origin i (W.label i.origin x) x ∧ x 0 ∈ window W i b ∧
        W.label i.origin x ∈ tsupport s) := by
      filter_upwards [hG, hs, hx] with _ G hs hx using G.footprint hs hx
    have hwindow := fp.mono fun h => h.2.1
    have hf := fees hb r (fp.mono fun h => h.1) hwindow
    refine (hf.rawJet (s := s) hb b hwindow
      ⟨ht.jets _, fun _ => ht.cd.mono fun h => h.contDiffAt⟩).congr ?_
    filter_upwards [hG, fp] with _ G h using (G.good.near_on h.1).mono fun _ hon =>
      ite_eq_left hon.1
  · exact JAt.zero.congr ((ev_not.mpr hx).mono fun h => notMem_tsupport_iff_eventuallyEq.mp h)

open Shard WJ

abbrev Press := V 4 → LC SymIx ℝ

theorem tame_pt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} (h : Tame B f) (y : Hy E) :
    SmoothJetAt B 1 f y := ⟨h.jets y, fun _ => h.cd.mono fun h => h.contDiffAt⟩

theorem j2_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Hy (V 4 → E)}
    (h : SmoothJetAt B 1 u x) : SmoothJetAt B 1 (j2 u) x := by
  unfold j2 j1
  refine .prodMk (.prodMk h (.pi ?_)) (.pi ?_)
  · exact fun a => h.pd a
  · exact fun a => .pi fun b => (h.pd b).pd a

theorem adj_tame {p : Hy Press} (hp : Tame B p) : Tame B (adj p) :=
  tame_of_jets fun x => (j2_jet (tame_pt hp x)).map (adjCoeffsL SymIx ℝ)

theorem act_tame {p : Hy Press} {w : Hy Wave} (hp : Tame B p) (hw : Tame B w) :
    Tame B (act p w) :=
  tame_of_jets fun x =>
    ((tame_pt hp x).bilinear (LC.residL SymIx ℝ) (j2_jet (tame_pt hw x))).mono (by ugrow [])
end

/-! ## Duty profiles -/

def profile (r c : ℝ) (l : Desk) : ℝ := c * stamp l * clip (r⁻¹ • l)

/-- Room for a cutoff one on the duty. -/
structure Room (W : Way) (i : UnitID) (r : ℝ) : Prop where
  pos : 0 < r
  small (l : Label) : ‖l‖ ≤ 2 * r → l ∈ W.labels i

theorem duty_norm {r} {l : Desk} (hl : l ∈ duty r r) : ‖l‖ ≤ r := by
  rw [Prod.norm_def]
  exact max_le hl.1 hl.2

theorem profile_duty {r} (hr : 0 < r) (c) {l} (hl : l ∈ duty r r) :
    profile r c l = c * stamp l := by
  rw [profile, clip_one, mul_one]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
  exact duty_norm hl

section
variable {W : Way} {i : UnitID} {r : ℝ}

theorem Room.label (h : Room W i r) {l} (hl : l ∈ duty r r) : l ∈ W.labels i :=
  h.small _ ((duty_norm hl).trans (by linarith only [h.pos]))

theorem Room.shape (h : Room W i r) (c) : Shape W i (profile r c) := by
  have hs : tsupport (profile r c) ⊆ Metric.closedBall 0 (2 * r) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro l hl
    change c * stamp l * clip (r⁻¹ • l) ≠ 0 at hl
    have p := mem_closedBall_zero_iff.mp (clip_support (right_ne_zero_of_mul hl))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.pos.le, inv_mul_le_iff₀ h.pos,
      mul_comm] at p
    exact mem_closedBall_zero_iff.mpr p
  exact ⟨(isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs,
    fun _ hl => h.small _ (mem_closedBall_zero_iff.mp (hs hl))⟩
end

theorem profile_tame {B : Budget} {r c : Hy ℝ} (hr : r⁻¹ ≲[B] 1) (hc : c ≲[B] 1) :
    Tame B (profile r c) := by
  refine tame_of_jets fun x => ?_
  have hs := tame_pt (B := B) (Cabinet.tame_compact stamp_cd stamp_compact) x
  have hl := tame_pt (B := B) (Cabinet.tame_compact clip_cd clip_compact) (r⁻¹ • x)
  have hr' : SmoothJetAt B 1 (fun _ => r⁻¹) x := .const (by ugrow [hr])
  have hc' : SmoothJetAt B 1 (fun _ => c) x := .const (by ugrow [hc])
  have hclip : SmoothJetAt B 1 (fun y => clip (r⁻¹ • y)) x := by
    refine hl.comp_centered (x := x) (f := fun y => r⁻¹ • y) ?_
    simp only [← smul_sub]
    exact (hr'.smul (centered x)).mono (by ugrow [])
  exact ((hc'.mul hs).mul hclip).mono (by ugrow [])

/-! ## Putting up a band -/

open Shard

section
variable (F : Form) (p : Cabinet UnitID)

def patchHere (b : Bool) (i : UnitID) : Wave :=
  patch F.way i b (profile (F.r i) (if b then (p.gain i)⁻¹ else 1))

def swatch (b : Bool) : Wave :=
  match p.pin with
  | none => 0
  | some i => patchHere F p b i

/-- Force by the wave operator on the column, observe by the adjoint on the sensor. -/
def band : Band where
  active := p.pin.isSome
  column := act F.P (swatch F p false)
  sense := act (adj F.P) (swatch F p true)

structure SetUp : Prop where
  way : F.way.Good
  funds : F.Funds
  pin {i} : p.pin = some i → i ∈ F.fund
  room {i} : i ∈ F.fund → Room F.way i (F.r i)
  wait {i} : i ∈ F.fund → 1 ≤ F.wait i

structure Live : Prop extends SetUp F p where
  press : ContDiff ℝ ∞ F.P
  cd (b : Bool) : ContDiff ℝ ∞ (swatch F p b)

namespace SetUp

variable {F p} {i : UnitID} (h : SetUp F p)
include h

theorem scene (hi : i ∈ F.fund) : Scene F.way i :=
  ⟨h.way, ((h.funds i).mp hi).1⟩

theorem home (hi : i ∈ F.fund) : i.Home F.way.ticks :=
  ((h.funds i).mp hi).2.1

theorem side (hi : i ∈ F.fund) : F.side = i.origin :=
  ((h.funds i).mp hi).2.2

variable {x : V 4} {b : Bool}

theorem footprint (hx : x ∈ tsupport (swatch F p b)) :
    ∃ i, p.pin = some i ∧
      F.way.On i.origin i (F.way.label i.origin x) x ∧ x 0 ∈ window F.way i b := by
  unfold swatch at hx
  cases he : p.pin with
  | none => simp [he] at hx
  | some i =>
    rw [he] at hx
    have hi := h.pin he
    have fp := (h.scene hi).footprint ((h.room hi).shape _) hx
    exact ⟨i, rfl, fp.1, fp.2.1⟩

theorem patch_of {w : Wave} (hw : ContDiff ℝ ∞ w)
    (hs : tsupport w ⊆ tsupport (swatch F p b)) : Band.Patch F.d w where
  cd := hw
  support x hx := by
    obtain ⟨_, he, ho, ht⟩ := h.footprint (hs (subset_tsupport _ hx))
    exact ((h.scene (h.pin he)).localize ho ht).1.le
  span x hx := by
    obtain ⟨_, he, _, ht⟩ := h.footprint (hs (subset_tsupport _ hx))
    exact (h.scene (h.pin he)).period (h.home (h.pin he)) ht

theorem avoids (hx : x ∈ tsupport (swatch F p b)) (hi : F.way.has i)
    (hor : F.side = i.origin) : x ∉ F.way.diamond i (15 * Way.L) := by
  obtain ⟨_, he, _, ht⟩ := h.footprint hx
  have hm := h.pin he
  exact (h.scene hm).avoids ht hi ((h.side hm).symm.trans hor)

theorem read (i) (hi : i ∈ F.fund) :
    EqOn (F.way.long i (swatch F p false)) (p.col i) (duty (F.r i) (F.r i)) := by
  intro l hl
  have lab := (h.room hi).label hl
  unfold swatch Cabinet.col
  cases he : p.pin with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, Pi.zero_apply, Way.long, Way.read, Way.rate_zero,
      intervalIntegral.integral_zero]
  | some m =>
    have hm := h.pin he
    by_cases e : m = i
    · subst m
      simp only [patchHere, Bool.false_eq_true, ↓reduceIte]
      rw [(h.scene hi).read_here lab, profile_duty (h.room hi).pos _ hl, one_mul]
    · rw [ite_eq_right (fun eq => e (Option.some.inj eq))]
      exact (h.scene hm).read_apart (h.scene hi).has
        ((h.side hm).symm.trans (h.side hi)) e lab

theorem silent (i : UnitID) (l : Desk) (t : ℝ) (e : ℤ) (hi : i ∈ F.fund)
    (hl : l ∈ duty (F.r i) (F.r i))
    (ht : t ∈ Icc (F.way.kick i.origin i) (F.way.clock i l.1)) (he : e ≠ 0) :
    swatch F p false ((F.way.sky i.origin i l t).1 + tx (e * F.d) 0) = 0 := by
  unfold swatch
  cases eq : p.pin with
  | none => rfl
  | some m =>
    have hm := h.pin eq
    exact (h.scene hm).silent (h.home hm) (h.scene hi).has (h.home hi)
      ((h.side hm).symm.trans (h.side hi)) ((h.room hi).label hl) ht.1 he

theorem column_off (hx : x ∈ tsupport (swatch F p true)) :
    (band F p).column x = 0 := by
  by_contra e
  obtain ⟨_, he, _, ht⟩ := h.footprint hx
  obtain ⟨_, he', _, ht'⟩ := h.footprint
    (tsupport_act F.P (swatch F p false) (subset_tsupport _ e))
  cases Option.some.inj (he.symm.trans he')
  exact Scene.separate ht ht'

/-- Sensor measurement of a wave source when that source matches the emissions in
safe outgoing regions. -/
theorem detect {Z : UnitID → Desk → ℝ}
    (hZ : ∀ i ∈ F.fund, Function.support (Z i) ⊆ duty (F.r i) (F.r i)) (g : Wave)
    (hg : ∀ x ∈ F.way.exterior F.side, x 0 ∈ Ioo 0 F.d → ¬Stripe (x 0) →
      (band F p).column x = 0 →
      ∀ i l, i ∈ F.fund → F.way.On F.side i l x → F.way.Out F.side i l (x 0) →
        g x = (F.taper i (x 0)) ^ 2 • F.way.emission i (Z i) x) :
    ∫ x, swatch F p true x ⬝ᵥ g x = p.obs Z := by
  cases e : p.pin with
  | none =>
    simp only [swatch, e, Pi.zero_apply, zero_dotProduct, integral_zero, Cabinet.obs]
  | some i =>
    have hi := h.pin e
    have G := h.scene hi
    trans ∫ x, swatch F p true x ⬝ᵥ F.way.emission i (Z i) x
    · refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      by_cases hz : swatch F p true x = 0
      · rw [hz, zero_dotProduct, zero_dotProduct]
      have hx := subset_tsupport _ hz
      obtain ⟨j, ej, ho, ht⟩ := h.footprint hx
      have eq : i = j := Option.some.inj (e.symm.trans ej)
      subst j
      rw [h.side hi] at hg
      rw [hg x (G.localize ho ht).2 (G.period (h.home hi) ht) (G.off_stripe ht)
        (h.column_off hx) _ _ hi ho ⟨rfl, G.outgoing ho.small ht⟩]
      rw [Form.taper, G.taper ht (h.wait hi), one_pow, one_smul]
    simp only [swatch, Cabinet.obs, e, patchHere, ↓reduceIte]
    rw [G.senses ((h.room hi).shape _), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun l => ?_)
    dsimp only
    by_cases hz : Z i l = 0
    · rw [hz, mul_zero, mul_zero, mul_zero]
    rw [profile_duty (h.room hi).pos _ (hZ i hi hz), mul_assoc]

end SetUp

variable {F p}

theorem blank : (band F p).active = false ↔ p.pin = none := by
  simp [band]

theorem swatch_blank (he : (band F p).active = false) (b : Bool) :
    swatch F p b = 0 := by
  rw [swatch, blank.mp he]

theorem act_sound {P : Press} {w : Wave}
    (hp : ContDiff ℝ ∞ P) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (act P w) :=
  contDiff_iff_contDiffAt.mpr fun _ => act_cd hp.contDiffAt hw.contDiffAt (by decide)

namespace Live
variable (h : Live F p)
include h

theorem swatch_patch (b) : Band.Patch F.d (swatch F p b) :=
  h.patch_of (h.cd b) .rfl

theorem guardBand : (band F p).Guard F where
  blank he := by
    simp only [band, blank.mp he, swatch, act_zero]
    rfl
  column := h.patch_of (act_sound h.press (h.cd false)) (tsupport_act ..)
  sense := by
    have ha : ContDiff ℝ ∞ (adj F.P) :=
      contDiff_iff_contDiffAt.mpr fun _ => adj_cd h.press.contDiffAt (by decide)
    exact h.patch_of (act_sound ha (h.cd true)) (tsupport_act ..)
  avoids _ hi hor _ hx :=
    ⟨fun e => h.avoids (tsupport_act F.P (swatch F p false) e) hi hor hx,
     fun e => h.avoids (tsupport_act (adj F.P) (swatch F p true) e) hi hor hx⟩

/-- Sensor probe identity, subtracting a smooth part. -/
theorem probe {w f : Wave} (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    (band F p).peek w - (∫ x, swatch F p true x ⬝ᵥ f x) =
      ∫ x, swatch F p true x ⬝ᵥ (act F.P w x - f x) := by
  have hs := h.swatch_patch true
  simp only [dotProduct_sub]
  rw [integral_sub
    (integrable_dot hs.cd.continuous hs.compact
      (fun _ _ => (act_sound h.press hw).continuous.continuousAt))
    (integrable_dot hs.cd.continuous hs.compact (fun _ _ => hf.continuous.continuousAt))]
  rw [Band.peek_eq _ (h.guardBand.integrable (fun _ _ => hw.continuous.continuousAt))]
  refine congrArg (· - _) ?_
  have l : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have m := ibp (fun _ _ => h.press.contDiffAt.of_le l) (fun _ _ => hw.contDiffAt.of_le l)
    (hs.cd.of_le l) hs.compact
  trans ∫ x, w x ⬝ᵥ act (adj F.P) (swatch F p true) x
  · exact integral_congr_ae (.of_forall fun _ => dotProduct_comm ..)
  rw [← m]
  exact integral_congr_ae (.of_forall fun _ => dotProduct_comm ..)

end Live
end

/-! ## Reader -/

def supply : Supply := ⟨Flint.device, Flint.duty⟩

theorem supply_good [Flint.API] : supply.Good where
  clock := Flint.API.sound.duty_ok
  spec _ hp hu := ⟨Flint.API.sound.nice hp hu, Flint.API.sound.test hp hu⟩

/-- Parameters for a reader application. -/
structure Post where
  s : Site
  d : Bool → ℝ
  side : Bool
  border : Bool
  n : ℕ
  t : unitInterval
  j : ℕ
  D : ℝ
  C : ℝ

namespace Post

section
variable (a : Post)

def p : Cabinet UnitID := install supply a.s a.n a.d a.side a.border

def F : Form := a.s.form a.d a.side

def kit (N : ℕ) (R : ℝ) (k : Kernels UnitID) : Kit where
  N := N
  K := k
  r := R
  col := a.p.col
  obs := a.p.obs
  band := band a.F a.p
  w := swatch a.F a.p false
  ψ := swatch a.F a.p true

theorem band_active : (band a.F a.p).active = a.border := by
  simp only [band, p, install]
  cases a.border <;> rfl

def M : ℂ → ℂ → Prop := Margin a.s.ticks a.D

structure Loaded (N : ℕ) (R : ℝ) (k : Kernels UnitID) (z : ℂ) : Prop where
  cert : a.p.Cert k z N a.j a.C (a.M z)
  sends : Sends a.F.P a.s a.side R k
  length : 0 < N

variable {a} {N : ℕ} {R : ℝ} {k : Kernels UnitID} {z : ℂ}

theorem load [Flint.API] (badge : Badge a.n a.t a.j a.D a.C a.s)
    (ht : Test a.n a.s.ticks a.t a.D a.s.height a.d a.border z) (hN : 2 ≤ N) :
    ∃ R k, a.Loaded N R k z := by
  obtain ⟨R, k, hs, h⟩ := badge a.d a.side a.border z ht
  exact ⟨R, k, h supply supply_good N hN, hs, by omega⟩

theorem works (h : Live a.F a.p) (hl : a.Loaded N R k z) : Working a.F (a.kit N R k) where
  aperture := hl.sends.aperture
  sends j i e hj hi _ := hl.sends.sends j i e hj hi
  secure := h.guardBand
  patch := h.swatch_patch false
  act := rfl
  read := h.read
  silent := h.silent
  sensor := h.swatch_patch true
  sensor_blank he := swatch_blank he true
  peek {w f Z} hw hf hZ he := by
    rw [← sub_eq_iff_eq_add']
    refine (h.probe hw hf).trans (h.detect hZ _ ?_)
    intro x hx ht hs hz i l hi ho hout
    exact sub_eq_iff_eq_add'.mpr (he x hx ht hs hz i l hi ho hout)

theorem takes {q v : ℂ} {f Z : Script} (R : ℝ)
    (h : a.p.Concert k N z q f Z v (a.M z)) :
    ScriptLaw a.F (a.kit N R k) z q f Z v (a.M z) where
  cd i b hi := h.cd i hi b
  support i b hi := h.support i hi b
  demands i b hi := h.demand i hi b
  obs := h.observation
  blank he := h.blank (blank.mp he)
  margin := h.margin

end

open Stab.Laser (Scale)

structure Ready (Ω : Scale) (a : Hy Post) : Prop where
  tier : Budget.level 1 ≤ Ω.sub
  rig : Way.Rig a.F.way a.s.K a.s.H
  gear : Ev (∀ i ∈ a.F.fund, Room a.F.way i (a.F.r i) ∧ a.F.r i ≤ 1 ∧ 1 ≤ a.F.wait i)
  width (i : Hy UnitID) : Ev (i ∈ a.F.fund) → (a.F.r i)⁻¹ ≲[Ω.sub] 1
  press : Tame Ω.sub a.F.P
  badge : Ev (Badge a.n a.t a.j a.D a.C a.s)
  order : Near atTop a.j
  cost : a.C ≲[Ω.sub] 1

namespace Ready

variable {Ω : Scale} {a : Hy Post} (h : Ready Ω a)
include h

section
variable {N : Hy ℕ} {R : Hy ℝ} {k : Hy (Kernels UnitID)} {z : Hy ℂ}
  (hl : Ev (a.Loaded N R k z))
include hl

theorem charged [Flint.API] : Cabinet.Charged Ω.sub a.p k z N a.j a.C (a.M z) where
  cert := hl.mono Loaded.cert
  length := hl.mono Loaded.length
  order := h.order
  cost := h.cost
  kernels := hl.mono fun g j hj i hi e => (g.sends.sends j i e hj hi).smooth.continuous
  width := h.width
  device i hi := by
    have hr : Ev (0 < a.F.r i ∧ a.F.r i ≤ 1) := by
      filter_upwards [h.gear, hi] with _ hg hi using ⟨(hg _ hi).1.pos, (hg _ hi).2.1⟩
    intro y
    exact Flint.API.sound.tame (y := y) hr (h.width i hi)

theorem setup : Ev (SetUp a.F a.p) := by
  filter_upwards [h.rig.good, hl, h.gear] with _ G g t
  exact {
    way := G
    funds := fun _ => Site.mem_fund
    pin := fun e => (g.cert.pin e).1
    room := fun hi => (t _ hi).1
    wait := fun hi => (t _ hi).2.2 }

theorem tame (b : Bool) : Tame Ω.sub (swatch a.F a.p b) := by
  by_cases he : Ev (a.p.pin = none)
  · refine Cabinet.tame_congr Cabinet.tame_zero ?_
    filter_upwards [he] with _ e
    exact swatch_blank (blank.mpr e) _
  obtain ⟨i, ei⟩ : ∃ i : Hy UnitID, Ev (a.p.pin = some i) :=
    ev_exists.mp (show Ev (∃ i, a.p.pin = some i) from
      (ev_not.mpr he).mono fun ne => by
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists.mp ne
        exact ⟨i, hi.symm⟩)
  have hi : Ev (i ∈ a.F.fund) :=
    ((h.setup hl).and ei).mono fun g => g.1.pin g.2
  have scene : Ev (Scene a.F.way i) :=
    ((h.setup hl).and hi).mono fun g => g.1.scene g.2
  let c : Hy ℝ := if b then (a.p.gain i)⁻¹ else 1
  have hc : c ≲[Ω.sub] 1 := by
    cases b
    · exact .rfl
    · refine .trans (.of_abs_le ?_) h.cost
      filter_upwards [hl, ei] with _ g e using (g.cert.pin e).2.2.trans (le_abs_self _)
  have shape : Ev (Shape a.F.way i (profile (a.F.r i) c)) :=
    ((h.setup hl).and hi).mono fun g => (g.1.room g.2).shape _
  refine Cabinet.tame_congr
    (patch_tame h.tier scene b shape (profile_tame (h.width i hi) hc) h.rig) ?_
  filter_upwards [ei] with _ e
  rw [swatch, e]; rfl

theorem armed [Flint.API] [Loop.API] :
    Armed Ω a.F (a.kit N R k) z (a.M z) where
  works := by
    filter_upwards [hl, h.setup hl, h.press.cd, (h.tame hl false).cd, (h.tame hl true).cd]
      with _ g hg hP h0 h1
    exact works ⟨hg, hP, fun | false => h0 | true => h1⟩ g
  tame_w := h.tame hl false
  tame_column := act_tame h.press (h.tame hl false)
  tame_sense := act_tame (adj_tame h.press) (h.tame hl true)
  tame_ψ := h.tame hl true
  solve f v hf hv he := by
    have hp : Ev (a.p.pin = none → v = 0) :=
      he.mono fun e hn => e (blank.mpr hn)
    obtain ⟨q, Z, hq, hz, emit⟩ := (h.charged hl).solve (a := f) hf hv hp
    exact ⟨q, Z, hq, hz.mono (fun g => takes _ g), fun i b hi => emit i hi b⟩

end

/-- Reading solver, fixed band across test multipliers. -/
theorem read [Flint.API] [Loop.API] :
    ∃ b : Hy Band, Ev (b.active = a.border) ∧
      ∀ z : Hy ℂ, Ev (Test a.n a.s.ticks a.t a.D a.s.height a.d a.border z) →
      ∀ N : Hy ℕ, Ev (2 ≤ N) →
        ∃ k : Hy Kit, Ev (k.N = N ∧ k.band = b) ∧ Armed Ω a.F k z (a.M z) := by
  refine ⟨band a.F a.p, .of_forall a.band_active, fun z hz N hN => ?_⟩
  have ex : Ev (∃ R k, a.Loaded N R k z) := by
    filter_upwards [h.badge, hz, hN] with _ badge hz hN using load badge hz hN
  obtain ⟨R, hR⟩ := ev_exists.mp ex
  obtain ⟨k, hl⟩ := ev_exists.mp hR
  exact ⟨a.kit N R k, .of_forall ⟨rfl, rfl⟩, h.armed hl⟩

end Ready
end Post

lemma room_of_width (W : Way) (i) (r : ℝ) (hr : 0 < r) (hw : 0 < W.w i)
    (ht : 2 * r ≤ Way.tw * W.w i ^ 2)
    (hs : Real.sqrt 2 * (2 * r) ≤ W.w i) :
    Room W i r where
  pos := hr
  small l h := by
    rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
    have ht' : |l.1 / W.ζ i / Way.tw| ≤ 1 := by
      have hp : 0 < W.ζ i := pow_pos hw _
      rw [abs_div, abs_div, abs_of_pos hp, abs_of_pos Way.tw_pos, div_le_one Way.tw_pos,
        div_le_iff₀ hp]
      exact h.1.trans ht
    have hs' : |rad l.2 / W.w i| ≤ 1 := by
      rw [abs_div, abs_of_pos hw, abs_of_nonneg (rad_nonneg _), div_le_one hw]
      have hr := rad_le l.2
      norm_num at hr
      exact hr.trans ((mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)).trans hs)
    have sq {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg x) h 2
    exact (add_le_add (sq ht') (sq hs')).trans_lt (by norm_num : (1 : ℝ) + 1 < 16)

lemma gear {l : Loc} (f : l.Fair) {i : Hy UnitID} (hi : Ev (l.site.has i)) :
    Ev (Room l.site.way i (l.site.width i) ∧ l.site.width i ≤ 1 ∧ 1 ≤ l.site.wait i) := by
  obtain ⟨hw, hw1, -⟩ := f.w i hi
  obtain ⟨hr, hr1, -⟩ := f.width i hi
  have hu : l.site.width i ≺ 1 := by ugrow [hw1, hr1]
  have ht : 2 * l.site.width i ≺ Way.tw * l.site.w i ^ 2 := by ugrow [hr1, Way.tw_pos]
  have hs : Real.sqrt 2 * (2 * l.site.width i) ≺ l.site.w i := by ugrow [hw1, hr1]
  filter_upwards [hw, hr, hu.lt, ht.lt, hs.lt, (f.H_huge hi).pos] with _ hw hr hu ht hs hp
  rw [abs_one] at hu
  rw [abs_of_pos (mul_pos Way.tw_pos (pow_pos hw 2))] at ht
  rw [abs_of_pos hw] at hs
  refine ⟨room_of_width _ _ _ hr hw ((le_abs_self _).trans ht.le)
    ((le_abs_self _).trans hs.le), (le_abs_self _).trans hu.le, ?_⟩
  exact Nat.pos_of_ne_zero fun e => by simp [Site.H, e] at hp

public theorem vendor [Flint.API] [Loop.API] : ReaderAPI where
  reader w d side border n t j D C hw hp hb hj hc := by
    let a : Hy Post := ⟨w.site, d, side, border, n, t, j, D, C⟩
    refine Post.Ready.read (a := a) ⟨w.level_le_sub, hw.climate.rig, ?_, ?_, hp, hb, hj, hc⟩
    · exact ev_forall.mpr fun _ => ev_imp.mpr fun hi =>
        gear hw.climate.toFair (hi.mono fun hm => (Site.mem_fund.mp hm).1)
    · intro i hi
      obtain ⟨-, -, hr⟩ := hw.climate.width i (hi.mono fun hm => (Site.mem_fund.mp hm).1)
      change (w.site.width i)⁻¹ ≲[w.scale.sub] 1
      apply Budget.Bound.mono _ w.level_le_sub
      ugrow [hr]

end Measure
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Circuit.Measure.vendor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit
