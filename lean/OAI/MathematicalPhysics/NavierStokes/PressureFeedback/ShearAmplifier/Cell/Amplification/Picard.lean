module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.Action
public import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Ratio
import OAI.Analysis.AsymptoticField.KSet


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell.Amplification

open Analysis.AsymptoticField Set
open scoped FastCol Estimates Costs

variable [Scale]

/-! ## Iterated contractions -/

section Base

open Filter Function
open scoped Topology

/-- Abstract solver hypotheses for a map on time-angle arrays of scalars.
Estimate on differences won't require bounds on the individual inputs. -/
structure Iterates (I : Set 𝓡) (F : Cloth 𝓒 → Cloth 𝓒) (C r : ℝ) : Prop where
  ratio : r ∈ Ioo 0 1
  wrap : MapsTo F {v | Wrap I v} {v | Wrap I v}
  power : ∀ {v u M}, Wrap I v → Wrap I u → Within I (v - u) M →
    ∀ n, Within I (F^[n] v - F^[n] u) (C * M * r ^ n)

/-- Limit of iterates from zero, at each time and angle. -/
def finish (F : Cloth 𝓒 → Cloth 𝓒) (t y : 𝓡) := limUnder atTop (fun n => F^[n] 0 t y)

variable {I : Set 𝓡} {F : Cloth 𝓒 → Cloth 𝓒} {C r M : ℝ} {t : 𝓡} {v u : Cloth 𝓒}

lemma wrap_zero : Wrap I (0 : Cloth 𝓒) := .const _

namespace Iterates
variable (h : Iterates I F C r)
include h

lemma closed (hv : Wrap I v) (n : ℕ) : Wrap I (F^[n] v) := by
  exact h.wrap.iterate n hv

lemma congr (hv : Wrap I v) (hu : Wrap I u) (he : EqOn v u I) :
    EqOn (F v) (F u) I := by
  intro t ht
  have z : Within I (v - u) 0 := fun t ht y => by
    simp [Pi.sub_apply, he ht]
  funext y
  simpa [Pi.sub_apply, sub_eq_zero] using h.power hv hu z 1 t ht y

lemma error_fixed (hv : Wrap I v) (he : EqOn v (F v) I) (hb : Within I v M) (n) :
    Within I (v - F^[n] 0) (C * M * r ^ n) := by
  have e : EqOn v (F^[n] v) I := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact he.trans (h.congr hv (h.closed hv n) ih)
  intro t ht y
  rw [Pi.sub_apply, e ht]
  exact h.power hv wrap_zero (by rwa [sub_zero]) n t ht y

variable (h₀ : Within I (F 0) M)
include h₀

lemma increment (n) : Within I (F^[n + 1] 0 - F^[n] 0) (C * M * r ^ n) :=
  h.power (h.wrap wrap_zero) wrap_zero (by rwa [sub_zero]) n

omit h h₀ [Scale] in
lemma decay (hr : r ∈ Ioo 0 1) (B : ℝ) : Tendsto (fun n : ℕ => B * r ^ n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul B

lemma tail (n) : Within I (finish F - F^[n] 0) (C * M * r ^ n) := by
  intro t ht y
  have pos : 0 ≤ C * M := by simpa using within_nonneg (h.increment h₀ 0) ht
  exact (um_limit (u := fun n => F^[n] 0 t y)
    (fun _ _ e => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h.ratio.1.le h.ratio.2.le e) pos)
    (decay h.ratio _) (fun k => h.increment h₀ k t ht y)).2 n

lemma tendsto (ht : t ∈ I) (y) : Tendsto (fun n => F^[n] 0 t y) atTop (𝓝 (finish F t y)) :=
  squeeze_norm_sub (decay h.ratio _) (fun n => h.tail h₀ n t ht y)

lemma bound : Within I (finish F) (C * M) := by
  simpa using h.tail h₀ 0

lemma periodic (ht : t ∈ I) : Periodic (finish F t) 1 :=
  fun y => tendsto_nhds_unique (h.tendsto h₀ ht (y + 1))
    ((h.tendsto h₀ ht y).congr fun n =>
      ((h.closed wrap_zero n).periodic t ht y).symm)

lemma fixed (hw : Wrap I (finish F)) :
    EqOn (finish F) (F (finish F)) I := by
  intro t ht; funext y
  refine tendsto_nhds_unique ((h.tendsto h₀ ht y).comp (tendsto_add_atTop_nat 1)) ?_
  have z := ((decay h.ratio (C * M)).const_mul C).mul_const (r ^ 1)
  rw [mul_zero, zero_mul] at z
  refine squeeze_norm_sub z fun n => ?_
  simp only [comp_apply, iterate_succ_apply']
  exact h.power hw (h.closed wrap_zero n) (h.tail h₀ n) 1 t ht y

omit h₀ in
lemma tendsto_fixed (hv : Wrap I v) (he : EqOn v (F v) I) (hb : Bdd I v)
    (ht : t ∈ I) (y) : Tendsto (fun n => F^[n] 0 t y) atTop (𝓝 (v t y)) := by
  obtain ⟨B, hB⟩ := hb
  exact squeeze_norm_sub (decay h.ratio (C * B)) (fun n => h.error_fixed hv he hB n t ht y)

lemma bound_fixed (hv : Wrap I v) (he : EqOn v (F v) I) (hb : Bdd I v) :
    Within I v (C * M) := by
  intro t ht y
  rw [tendsto_nhds_unique (h.tendsto_fixed hv he hb ht y) (h.tendsto h₀ ht y)]
  exact h.bound h₀ _ ht y

end Iterates

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {F : X → Cloth 𝓒 → Cloth 𝓒}

/-- Existence by iteration, for families over a parameter set $U$. -/
lemma picard (hr : r ∈ Ioo 0 1)
    (h : ∀ x ∈ U, Iterates I (F x) C r) (h₀ : ∀ x ∈ U, Within I (F x 0) M)
    (hj : ∀ v, Joint U I v → Joint U I (fun x => F x (v x))) :
    ∃ v, Bundle U I v ∧ ∀ x ∈ U, EqOn (v x) (F x (v x)) I := by
  have it n : Joint U I (fun x => (F x)^[n] 0) := by
    induction n with
    | zero => exact NearlyInternalOn.const 0
    | succ n ih =>
      simpa only [iterate_succ_apply'] using hj _ ih
  have j : Joint U I (fun x => finish (F x)) := by
    refine niOn_of_tendstoUniformlyOn it (squeeze_uniformlyOn (Iterates.decay hr (C * M)) ?_)
    rintro n ⟨x, t, y⟩ ⟨hx, ht, -⟩
    exact (h x hx).tail (h₀ x hx) n t ht y
  have w x (hx : x ∈ U) : Wrap I (finish (F x)) :=
    ⟨NearlyInternalOn.holdLeft j hx,
      fun _ ht => (h x hx).periodic (h₀ x hx) ht⟩
  exact ⟨_, ⟨j, w, C * M, fun x hx => (h x hx).bound (h₀ x hx)⟩,
    fun x hx => (h x hx).fixed (h₀ x hx) (w x hx)⟩
end

/-! ## Differential form of the trajectory

Includes optional scalar damping, needed just for the a priori strike
estimate. -/

/-- The time evolution: generator $K$, with optional damping $d$ and source $g$.
Includes near-internality and periodicity ("wrap"); thus the differential form
can safely replace the integral form of the equation. -/
structure Ray (c : Channel) (q : Pitch) (d : 𝓡 → 𝓡) (I : Set 𝓡)
    (g v : Cloth 𝓒) : Prop where
  source : Wrap I g
  wrap : Wrap I v
  deriv : ∀ t ∈ I, ∀ y, HasDerivWithinAt (fun u => v u y)
    (-(d t) • v t y + (c.drive q v t y + g t y)) I t

variable {c : Channel} {q : Pitch} {d : 𝓡 → 𝓡} {g : Cloth 𝓒}
    {f : Row} {a : 𝓡}

lemma Line.drive_eq (v : Cloth 𝓒) : c.drive q v t = K c.toBed (c.s t) q (v t) := rfl

lemma Line.rhsNI (hc : Line c q I) (hg : Wrap I g) (hv : Wrap I v) (y) :
    NearlyInternalOn (fun u => c.drive q v u y + g u y) I :=
  ((hc.drive hv).add hg).time y

lemma Line.deriv_step (hc : Line c q I) (ha : a ∈ I)
    (hg : Wrap I g) (hv : Wrap I v) (f : Row) (ht : t ∈ I) (y) :
    HasDerivWithinAt (fun u => step c q a f g v u y)
      (c.drive q v t y + g t y) I t :=
  (hasDerivWithinAt_intervalIntegral hc.ord (hc.rhsNI hg hv y) ha ht).const_add _

lemma step_start : step c q a f g v a = f := by funext y; simp [step]

lemma Line.ray_of_fixed (hc : Line c q I) (ha : a ∈ I)
    (hg : Wrap I g) (hv : Wrap I v) (he : EqOn v (step c q a f g v) I) :
    Ray c q 0 I g v ∧ v a = f := by
  refine ⟨⟨hg, hv, fun t ht y => ?_⟩, (he ha).trans step_start⟩
  simp only [Pi.zero_apply, neg_zero, zero_smul, zero_add]
  exact (hc.deriv_step ha hg hv f ht y).congr (fun _ hu => congrFun (he hu) y)
    (congrFun (he ht) y)

namespace Ray

lemma mono (hv : Ray c q d I g v) {J} (sub : J ⊆ I) : Ray c q d J g v :=
  ⟨hv.source.mono sub, hv.wrap.mono sub, fun t ht y => (hv.deriv t (sub ht) y).mono sub⟩

lemma plain (hv : Ray c q 0 I g v) (ht : t ∈ I) (y) :
    HasDerivWithinAt (fun u => v u y) (c.drive q v t y + g t y) I t := by
  simpa only [Pi.zero_apply, neg_zero, zero_smul, zero_add] using hv.deriv t ht y

lemma seg (hv : Ray c q 0 I g v) (hi : I.OrdConnected) :
    ∀ a ∈ I, ∀ t ∈ I, ∀ y, v t y = v a y + intervalIntegral a t
      (fun u => c.drive q v u y + g u y) := by
  intro a ha t ht y
  have sub := hi.uIcc_subset ha ht
  rw [intervalIntegral_eq_sub ((hv.wrap.time y).mono sub)
    (fun _ hu => (hv.plain (sub hu) y).mono sub), add_sub_cancel]

lemma fixed (hv : Ray c q 0 I g v) (hi : I.OrdConnected) (ha : a ∈ I) :
    EqOn v (step c q a (v a) g v) I :=
  fun _ ht => funext (hv.seg hi _ ha _ ht)

variable {k : Cloth 𝓒}

lemma congr (hv : Ray c q d I g v) (source : EqOn k g I) (solution : EqOn u v I) :
    Ray c q d I k u := by
  refine ⟨hv.source.congr source, hv.wrap.congr solution, fun t ht y => ?_⟩
  rw [source ht, Line.drive_eq, solution ht]
  exact (hv.deriv t ht y).congr (fun _ ha => congrFun (solution ha) y) (congrFun (solution ht) y)

lemma add (hc : Line c q I) (hv : Ray c q d I g v) (hu : Ray c q d I k u) :
    Ray c q d I (g + k) (v + u) := by
  refine ⟨hv.source.add hu.source, hv.wrap.add hu.wrap, fun t ht y => ?_⟩
  refine ((hv.deriv t ht y).add (hu.deriv t ht y)).congr_deriv ?_
  simp only [Line.drive_eq, Pi.add_apply, smul_add,
    (hc.at_time ht).add (hv.wrap.loop ht) (hu.wrap.loop ht)]
  abel

lemma smul (hc : Line c q I) (hv : Ray c q d I g v) (x : 𝓒) :
    Ray c q d I (x • g) (x • v) := by
  refine ⟨(Wrap.const x).mul hv.source, (Wrap.const x).mul hv.wrap, fun t ht y => ?_⟩
  refine ((hv.deriv t ht y).const_mul x).congr_deriv ?_
  simp only [Line.drive_eq, Pi.smul_apply, (hc.at_time ht).smul (hv.wrap.loop ht),
    smul_eq_mul, mul_add]
  rw [mul_smul_comm]

lemma sub (hc : Line c q I) (hv : Ray c q d I g v) (hu : Ray c q d I k u) :
    Ray c q d I (g - k) (v - u) := by
  simpa [sub_eq_add_neg] using add hc hv (smul hc hu (-1))
end Ray

namespace Line

variable (hc : Line c q I) (ha : a ∈ I)
include hc ha

lemma step_decomp (hg : Wrap I g) (hv : Wrap I v) (f)
    (ht : t ∈ I) (y) :
    step c q a f g v t y =
      (f y + intervalIntegral a t (fun u => g u y)) + L c q 1 a v t y := by
  have sub := hc.ord.uIcc_subset ha ht
  rw [step, L, one_smul, intervalIntegral_add
    (((hc.drive hv).time y).mono sub) ((hg.time y).mono sub)]
  abel

lemma step_sub (hg : Wrap I g) (hv : Wrap I v) (hu : Wrap I u) (f) :
    EqOn (step c q a f g v - step c q a f g u) (L c q 1 a (v - u)) I := by
  intro t ht
  funext y
  rw [Pi.sub_apply, Pi.sub_apply, hc.step_decomp ha hg hv f ht, hc.step_decomp ha hg hu f ht,
    add_sub_add_left_eq_sub]
  exact congrFun (hc.l_sub ha hv hu 1 ht).symm y

end Line

lemma Line.step_zero (hc : Line c q I) (ha : a ∈ I) (hg : Wrap I g) (ht : t ∈ I)
    (hl : ‖t - a‖ ≤ 1) (hb : Within I g M) (hf : ∀ y, ‖f y‖ ≤ M) (y) :
    ‖step c q a f g 0 t y‖ ≤ M := by
  have sub := hc.ord.uIcc_subset ha ht
  have est := norm_intervalIntegral_le_short ((hg.time y).mono sub) hl (fun u hu => hb u (sub hu) y)
  rw [hc.step_decomp ha hg wrap_zero f ht]
  have z : L c q 1 a 0 t = 0 := by
    simpa using hc.l_sub ha wrap_zero wrap_zero 1 ht
  rw [z, Pi.zero_apply, add_zero]
  exact um_add (hf y) est

lemma bdd_closed (hv : Wrap (uIcc a t) v) : Bdd (uIcc a t) v := by
  have h : KSet (uIcc a t ×ˢ uIcc (0 : 𝓡) (0 + 1)) := kSet_uIcc.prod kSet_uIcc
  obtain ⟨x, -, hh⟩ := h.exists_max_norm (nonempty_uIcc.prod nonempty_uIcc)
    (hv.ni.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨‖uncurry v x‖, fun s hs y => ?_⟩
  obtain ⟨z, hz, e⟩ := (hv.loop hs).base 0 y
  rw [e]
  exact hh (s, z) ⟨hs, hz⟩

end Base

/-!
## Frequency package; direct iteration in the early season

Here we bring in the specific geometry of a `Run`. Before the late
gate there is little axial height ($D$); this gives a contraction in
spite of possible anisotropy (handled by the Haul weights).

-/

/-- The inputs to amplification between trajectory cuts. -/
structure Program where
  d : Pulse
  s : Path
  /-- Probing frequency and twist. -/
  q : Pitch
  /-- Reference harmonic number. -/
  m : 𝓡

variable [p : Params]

def Program.c (b : Program) : Channel := ⟨b.d.bed, b.s⟩
def Program.T (b : Program) : Tone := b.d.tone b.q b.m
def Program.Z (b : Program) : Row → Edge := b.d.Z b.q.ρ

/-- Standard probe in a full pulse. -/
def probeAt (f : Focus) (s : Path) (n : ℕ) : Program :=
  ⟨full f, s, harmonic n, n⟩

/-- Geometry hypotheses plus tone hypotheses for center stability. -/
structure Valid (w : Span) (b : Program) : Prop extends Run w b.d b.s where
  tone : b.T.OK

/-- Conditions for a late estimate. -/
structure Late (b : Program) (I : Set 𝓡) : Prop extends Line b.c b.q I where
  pulse : b.d.OK
  tone : b.T.OK
  focus : Focused b.T.f b.s I
  short : ∀ t ∈ I, ∀ r ∈ I, |r - t| ≤ 10000

/-- Unshifted and with no need for fog. -/
structure Clear (b : Program) : Prop where
  shift : b.q.ρ = 0
  fog : b.T.Fog 0

variable {w : Span} {b : Program} {I : Set 𝓡}

lemma Late.ready (h : Late b I) {fog a t} (hf : b.T.Fog fog) (ha : a ∈ I)
    (ht : t ∈ I) (tr : Tone.Travel fog a t) : b.T.Ready b.s fog a t :=
  ⟨h.tone, h.focus.mono (h.ord.uIcc_subset ha ht), h.short a ha t ht, hf, tr⟩

omit [Params] in
lemma nat_carrier {n : ℕ} (hn : 1 ≤ n) : (n : 𝓡) = 1 ∨ (2 : 𝓡) ≤ n := by
  exact_mod_cast (show n = 1 ∨ 2 ≤ n by omega)

omit [Params] in
lemma nat_cap (n : ℕ) : ‖(n : 𝓡)‖ ≤ 1 := by trop []

lemma probe_clear (f s n) : Clear (probeAt f s n) :=
  ⟨rfl, .clear (nat_cap n)⟩

variable [Separated p]

lemma valid_swift {d s m ρ} (hr : Run w d s) (hm : m = 1 ∨ 2 ≤ m)
    (hc : ‖m‖ ≤ ‖sp 1.4‖) (hρ : ‖ρ‖ ≤ cap 796.75) :
    Valid w ⟨d, s, swift m ρ, m⟩ := by
  refine ⟨hr, hr.focus.focus, hm, hc, ?_, hr.pulse.pair⟩
  change ‖(m * mu + ρ * α₂) / mu - m‖ ≤ _
  rw [add_div, mul_div_cancel_right₀ _ mu_pos.ne', add_sub_cancel_left]
  trop [hρ]

lemma valid_probe {f s n} (hr : Run w (full f) s) (hn : 1 ≤ n) :
    Valid w (probeAt f s n) := by
  rw [probeAt, show harmonic n = swift n 0 by simp [harmonic, swift]]
  exact valid_swift hr (nat_carrier hn) (by trop [nat_cap n]) (by trop [])

namespace Valid
variable (h : Valid w b)
include h

lemma pitch : 0 < b.q.ν :=
  (div_pos_iff_of_pos_right mu_pos).mp h.tone.eff_pos

lemma frequency : ‖b.q.ν‖ ∈ Icc (cap 800.01)⁻¹ (cap 800.01) := by
  have e : ‖b.q.ν / mu‖ = ‖b.T.eff‖ := rfl
  constructor <;> trop [e, h.tone.norm_freq]

lemma line : Line b.c b.q w.I :=
  ⟨⟨b.d.bed_ok, h.path, h.pos⟩, h.pitch, h.span.ord⟩

lemma late (ord : I.OrdConnected) (sub : I ⊆ w.late) : Late b I :=
  ⟨h.line.mono (sub.trans inter_subset_left) ord, h.pulse, h.tone,
    h.focus.mono sub, fun t ht r hr => h.span.short t (sub ht).1 r (sub hr).1⟩

lemma late_all : Late b w.late :=
  h.late (h.span.ord.inter ordConnected_Ici) .rfl

end Valid

/-- A common contraction ratio. -/
abbrev ratio := (cap 699)⁻¹
omit [Scale] in
lemma ratio_ok : ratio ∈ Ioo 0 1 := by
  unfold ratio; constructor <;> trop []

/-- Hypotheses on the early interval in a run. -/
structure Early (b : Program) (I : Set 𝓡) : Prop extends Line b.c b.q I where
  short : ∀ a ∈ I, ∀ t ∈ I, ‖t - a‖ ≤ 1
  picard : ∀ a ∈ I, ∃ v, Short b.c b.q I 1 a v
    (cap 811.63) (cap 811.67) ratio (cap 741) ‖J b.d.f‖

private lemma crude (h : Valid w b) (u) (hu : u ∈ w.I) :
    ‖(b.c.s u).D‖ / ‖b.q.k (b.c.s u)‖ ≤ cap 811.665 := by
  let s := b.s u
  have hb : ‖(s, s.Q⁻¹, s.D⁻¹)‖ ≤ cap 811.66 := h.bounds u hu
  have hD : ‖s.D‖ ≤ ‖s‖ := by unfold State.D PlaneKinematics.Shape.D; trop []
  change ‖s.D‖ / ‖b.q.ν * s.r‖ ≤ _
  have hp : 0 < ‖s.Q‖ := norm_pos_iff.mpr (h.pos u hu).1.ne'
  trop [hb, hD, hp, h.frequency.1]

/-- The haul ratio pays the cost of changing good norms, as $D$ is small. -/
lemma Valid.direct (h : Valid w b) (ord : I.OrdConnected) (sub : I ⊆ w.early) :
    Early b I := by
  have line := h.line.mono (sub.trans inter_subset_left) ord
  have sh : ∀ a ∈ I, ∀ t ∈ I, ‖t - a‖ ≤ 1 :=
    fun a ha t ht => short_norm (h.span.short a (sub ha).1 t (sub ht).1)
  refine ⟨line, sh, fun a ha => ?_⟩
  rcases h.early with hi | ⟨v, hv⟩
  · -- Early interval can be trivial (no hauling needed).
    have e x (hx : x ∈ I) : x = w.gate :=
      le_antisymm (sub hx).2 (hi (sub hx).1).2
    refine ⟨fun _ => 1, line, ha, fun _ _ => ⟨le_rfl, by trop []⟩,
      (Real.exp_pos _).le, ratio_ok, h.pulse.norm_edge, h.pulse.norm_W, ?_⟩
    intro t ht u hu
    rw [e u (ord.uIcc_subset ha ht hu), e a ha, e t ht]
    refine ⟨1, ⟨le_rfl, by simp, by intro; simp⟩, ?_, ?_⟩
    · simpa using (Real.exp_pos _).le
    · simpa using ratio_ok.1.le
  let p t u := v (max t u) / v (min t u)
  have cost t u : p t u ∈ Icc 1 (cap 811.63) := by
    unfold p
    constructor <;> trop [(hv.price (min t u)).1, (hv.price (max t u)).2,
      hv.mono (min_le_max (a := t) (b := u))]
  refine ⟨p a, line, ha, fun t _ => cost a t, (Real.exp_pos _).le, ratio_ok,
    h.pulse.norm_edge, h.pulse.norm_W, ?_⟩
  intro t ht u hu
  have ui := ord.uIcc_subset ha ht hu
  have move y := max_le_iff.mp (hv.moves t (sub ht) u (sub ui) y)
  have comp : p t u * p a u = p a t := by
    unfold p
    rw [max_comm t u, min_comm t u]
    exact ratio_chain _ hu (zero_lt_one.trans_le (hv.price u).1).ne'
  refine ⟨‖sp 0.1‖ * p t u, ⟨by trop [(cost t u).1],
    (move 0).1, fun y => (move y).2⟩, ?_, ?_⟩
  · trop [sh a ha u ui, (cost t u).1, (cost t u).2, (cost a t).1,
      crude h u (sub ui).1]
  · have low : ‖(b.c.s u).D‖ ≤ _ := hv.low _ (sub ui)
    unfold ratio
    trop [sh a ha u ui, low, comp, (cost t u).1, (cost a u).1, h.pulse.cost]

lemma Valid.early_all (h : Valid w b) : Early b w.early :=
  h.direct (h.span.ord.inter ordConnected_Iic) .rfl

namespace Early
variable (h : Early b I)
    {a : 𝓡} {g v : Cloth 𝓒} {f : Row} {M : ℝ}
include h

lemma iterates (ha : a ∈ I) (hf : Loop f) (hg : Wrap I g) :
    Iterates I (step b.c b.q a f g) (cap 811.68) ratio := by
  let F := step b.c b.q a f g
  have cl : MapsTo F {v | Wrap I v} {v | Wrap I v} :=
    fun _ hv => h.step_wrap ha hf hg hv
  refine ⟨ratio_ok, cl, ?_⟩
  intro v u M hv hu hb n
  have nn := within_nonneg hb ha
  cases n with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, pow_zero]
    intro t ht y
    exact (hb t ht y).trans (by trop [nn])
  | succ n =>
    obtain ⟨_, hs⟩ := h.picard a ha
    have pw := hs.powers (fun i => F^[i] v - F^[i] u) (hv.sub hu) hb (fun i => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact h.step_sub ha hg (cl.iterate _ hv) (cl.iterate _ hu) _) n
    intro t ht y
    refine (pw t ht y).trans ?_
    rw [pow_succ]; unfold ratio
    trop [nn, pow_pos (inv_pos.mpr (Real.exp_pos (p.B 699))) n]

omit [Separated p] in
lemma initial (ha : a ∈ I) (hg : Wrap I g) (hb : Within I g M)
    (hf : ∀ y, ‖f y‖ ≤ M) :
    Within I (step b.c b.q a f g 0) M :=
  fun t ht => h.step_zero ha hg ht (h.short a ha t ht) hb hf

/-- Direct a priori estimate in an early season. -/
lemma bound (ha : a ∈ I) (hv : Ray b.c b.q 0 I g v) (hb : Within I g M)
    (hf : ∀ y, ‖v a y‖ ≤ M) (bdd : Bdd I v) :
    Within I v (cap 811.68 * M) :=
  (h.iterates ha (hv.wrap.loop ha) hv.source).bound_fixed (h.initial ha hv.source hb hf)
    hv.wrap (hv.fixed h.ord ha) bdd

end Early

end PressureFeedback.ShearAmplifier.Cell.Amplification

end

end OAI.MathematicalPhysics.NavierStokes
