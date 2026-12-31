module

public import OAI.MathematicalPhysics.NewtonianGravity.EndLawDefs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Normalization
import OAI.MathematicalPhysics.NewtonianGravity.Four.Operands
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Alternating
import OAI.MathematicalPhysics.NewtonianGravity.Four.Lifetime
import OAI.MathematicalPhysics.NewtonianGravity.Four.Streams.Construction

set_option backward.isDefEq.respectTransparency false

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open Filter NC OAI.MathematicalPhysics.NewtonianGravity.One One.Rates Set

noncomputable section

variable {α : Type} {C : Ctx α}

/-! ## Robust digit streams -/

open Scheduler

private lemma SpacedBits.margin {x : ℝ} (h : SpacedBits x) :
    ∀ᶠ k : ℕ in atTop, ((2 : ℝ) ^ (2 * k))⁻¹ ≤ Grid.margin x k := by
  refine h.mono fun k hk => ?_
  let i := ⌊x * 2 ^ k⌋
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (show (0 : ℝ) ≤ min _ _ from Grid.nonneg x k)
  refine le_min ?_ ?_
  · exact (hk i).trans_eq (abs_of_nonneg h₁)
  · have hr := hk (i + 1)
    rw [Int.cast_add, Int.cast_one, abs_sub_comm, abs_of_nonneg h₂] at hr
    exact hr

private def stream (m h : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  truncation (fun j => binary x (m * j + h)) k

private lemma stream_eq {x y : ℝ} {m h k p : ℕ}
    (hp : m * k + h < p) (he : |x - y| < Grid.margin x p) :
    stream m h x k = stream m h y k := by
  unfold stream truncation
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by
    have hlt : m * j + h < p :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Finset.mem_range.mp hj).le) _) hp
    simp only [Grid.agree he _ hlt])

private lemma stream_nc {x : α → ℝ} (hx : RunsQ .nc C x) (m h : ℕ)
    {k : α → ℕ} (hk : Runs .nc C k) (hp : C.Poly k) :
    RunsQ .nc C (fun i => stream m h (x i) (k i)) := by
  simp only [stream, truncation, Rat.cast_sum, apply_ite ((↑) : ℚ → ℝ), Rat.cast_pow,
    Rat.cast_inv, Rat.cast_ofNat, Rat.cast_zero, binary]
  apply RunsQ.sum_range hk hp
  intro _ D p e j hj hb
  have hjp : D.Poly j := (e.poly hp).mono (hb.mono fun _ h => h.le)
  nc

private lemma stream_robust {a b : ℚ} {x z : ℝ}
    (hx : x = a * (z - 2) + b) (hs : SpacedBits x)
    (ht : Tendsto C.n C.l atTop) (hz : HasSample C (fun _ => z))
    (m h : ℕ) {k : α → ℕ} (hk : Runs .nc C k) (hp : Polylog C.l C.n k) :
    RunsQ .nc C (fun i => stream m h x (k i)) := by
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 hs.margin
  obtain ⟨q, hq, he⟩ := hz
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |(a : ℝ)| one_lt_two
  let p i := m * k i + h + p₀ + 1
  have hpoly : Polylog C.l C.n (fun i => 2 * p i + n) := by unfold p; nc
  have hx' : RunsQ .nc C (fun i => a * (q i - 2) + b) := by nc
  apply (stream_nc hx' m h hk (Polylog.poly hp)).congr
  refine (he.and (polylog_le_sqrt hpoly ht)).mono ?_
  rintro i ⟨he, hi⟩
  refine (stream_eq (p := p i) (by unfold p; omega) ?_).symm
  refine lt_of_lt_of_le ?_ (hp₀ (p i) (by unfold p; omega))
  have hi' := pow_le_pow_right₀ (one_lt_two (α := ℝ)).le hi
  rw [pow_add] at hi'
  rw [hx, add_sub_add_right_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, abs_mul]
  est [hi', hn, he, (pow_pos zero_lt_two (2 * p i) : (0 : ℝ) < _)]

/-! ## Precision for a slope -/

variable {N : ℕ}

/-- Can read a real to accuracy `δ / 2 ^ j.size`, for every positive constant `δ`,
with only the bandwidth (logarithmic in block number `j`) and measurements
approved by `ChatQ`. The algorithm handles arbitrary ghost tapes; accuracy
is for *faithful* tapes as used in volume certification. -/
private def Readable (M : Mass (Fin N)) (z x : ℝ) : Prop :=
  ∀ δ > 0, ∃ q : Ghost → ℕ → ℝ, ChatQ M {z} (fun _ => q) ∧
    ∀ τ, Echo.Faithful M z τ → ∀ j, |q τ j - x| * 2 ^ j.size ≤ δ

variable {M : Mass (Fin N)} {z x : ℝ}

private lemma Readable.map (hx : Readable M z x) (f : ℝ → ℝ)
    (hf : DifferentiableAt ℝ f x)
    (h : ∀ {α : Type} {C : Ctx α} {x}, RunsQ .nc C x → RunsQ .nc C (fun a => f (x a))) :
    Readable M z (f x) := by
  intro δ hδ
  obtain ⟨L, hL, hLip⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hLip.bound
  obtain ⟨q, ⟨k, hq⟩, he⟩ := hx (min (δ / L) (r / 2)) (by positivity)
  refine ⟨fun τ j => f (q τ j), ⟨k, fun hz hj hk => h (hq hz hj hk)⟩, fun τ ht j => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (he τ ht j)
  have hj : (1 : ℝ) ≤ 2 ^ j.size := one_le_pow₀ (by norm_num)
  have he' : dist (q τ j) x < r := by rw [Real.dist_eq]; est [h₂, hr, hj]
  have h₃ := hr' he'
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h₃
  est [h₁, h₃, hL, hj]

private lemma Readable.inv (hx : Readable M z x) : Readable M z x⁻¹ := by
  by_cases h : x = 0
  · rwa [h, inv_zero, ← h]
  · apply hx.map (fun y => y⁻¹) (by fun_prop (disch := assumption))
    intro α C y hy
    nc

private lemma Readable.slope (hx : Readable M z x) (k : Kind) :
    Readable M z (k.gammaSlope x) := by
  cases k with
  | super =>
    simp only [Kind.gammaSlope, one_div, ← inv_neg]
    apply Readable.inv
    apply hx.map (fun y => -(3 * y - 2)) (by fun_prop)
    intro α C y hy
    nc
  | expl =>
    simp only [Kind.gammaSlope, one_div]
    apply Readable.inv
    apply hx.map (fun y => 3 * y + 2) (by fun_prop)
    intro α C y hy
    nc

private lemma readable_snow : Readable M z (Echo.snow z) := by
  intro δ hδ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (8 / δ) one_lt_two
  refine ⟨fun τ j => Echo.estZ τ (j.size + k), ⟨3 * k, ?_⟩, ?_⟩
  · rintro α C z' τ j _ ⟨hr, hp⟩ ht
    apply Echo.runsQ_estZ ⟨by nc, hp.size.add (.const _)⟩
    simp only [mul_add]
    exact ht
  · intro τ ht j
    have he := (ht (j.size + k)).1
    rw [pow_add] at he
    est [he, hδ, hk, (pow_pos zero_lt_two j.size : 0 < (2 : ℝ) ^ _)]

private lemma readable_input : Readable M z z := by
  have : ∃ a : ℚ, a * Echo.snow z = |Echo.snow z| := by
    rcases le_total 0 (Echo.snow z) with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_nonpos h]⟩
  obtain ⟨a, ha⟩ := this
  nth_rw 2 [← Echo.thaw z]
  rw [← ha]
  apply readable_snow.map (fun y => y / (1 - a * y))
  · fun_prop (disch := rw [ha]; exact (sub_pos.mpr (Echo.abs_snow_lt z)).ne')
  · intro α C y hy
    nc

private lemma readable_stream {a b : ℚ} (hx : x = a * (z - 2) + b) (hs : SpacedBits x)
    (m h : ℕ) : Readable M z (fraction (fun j => binary x (m * j + h))) := by
  intro δ hδ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / δ) one_lt_two
  refine ⟨fun _ j => stream m h x (j.size + k), ⟨0, ?_⟩, ?_⟩
  · rintro α C z' τ j hz ⟨hr, hp⟩ -
    refine stream_robust hx hs hz.tendsto ?_ m h (by nc) (hp.size_polylog.add (.const _))
    obtain ⟨q, hq, he⟩ := hz.invariant
    refine ⟨q, hq, (hz.good.and he).mono ?_⟩
    rintro a ⟨(ha : z' a = z), he⟩
    rwa [← ha]
  · intro τ _ j
    obtain ⟨h₁, h₂⟩ := truncation_fraction (fun j => binary x (m * j + h)) (j.size + k)
    rw [inv_pow, pow_add, add_comm, ← sub_le_iff_le_add] at h₂
    simp only [stream]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁)]
    est [h₂, hδ, hk, (pow_pos zero_lt_two j.size : 0 < (2 : ℝ) ^ _)]

private lemma FromJoint.readable (hx : FromJoint z x) : Readable M z x := by
  obtain ⟨a, b, y, eq, hy, m, h, hh, hs, c, d, rfl⟩ := hx
  refine Readable.map ?_ (fun y => c * y + d) (by fun_prop) ?_
  · rcases hs with rfl | hs
    · obtain rfl : h = 0 := by omega
      simp only [one_mul, add_zero, fraction_binary, Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]
      rw [eq]
      refine readable_input.map (fun y => a * (y - 2) + b) (by fun_prop) ?_
      intro α C u hu
      nc
    · exact readable_stream eq hs m h
  · intro α C u hu
    nc

private lemma Readable.height (hx : Readable M z x) :
    ApproxChat M z (fun j => x * j) := by
  intro δ hδ
  obtain ⟨q, ⟨k, hq⟩, he⟩ := hx δ hδ
  refine ⟨fun τ j => q τ j * j, ⟨k, ?_⟩, ?_⟩
  · intro α C z' τ j hz hj ht
    exact (hq hz hj ht).mul (by have := hj.runs; nc)
  · intro τ ht j
    rw [abs_sub_comm, ← sub_mul, abs_mul, Nat.abs_cast]
    refine le_trans ?_ (he τ ht j)
    gcongr
    exact_mod_cast (Nat.lt_size_self j).le

/-! ## Which joint parameter?

A centered joint in normalized coordinates is relevant if, whenever on
an ambient centered joint, it has the right conserved input. In particular
a relevant joint supplies enough intrinsic oracle information.
-/

variable {d : ℕ} {l : Level d}

private def Relevant (l : Level d) (z : ℝ) : Prop :=
  ∀ E J, l = .joint E J → centeredInput E J = z

private lemma Relevant.readable (hz : Relevant l z) (hx : Conserved l x) : Readable M z x := by
  obtain ⟨E, J, e, hx⟩ := hx
  rw [← hz E J e]
  exact hx.readable

private lemma Relevant.comp (hz : Relevant l z) :
    Comp (ojoin (massOracle M) (realCode z)) (volumeOracle M l) := by
  cases l with
  | joint E J =>
    refine Comp.ojoin_left.join (Comp.realCode_iff'.mpr ?_)
    have : Comp (ojoin (massOracle M) (realCode z)) z :=
      Comp.realCode_iff'.mp Comp.ojoin_right
    rw [show E * ‖J‖ ^ 2 = z - 2 from eq_sub_iff_add_eq.mpr (hz E J rfl)]
    effective
  | _ => exact Comp.ojoin_left

variable {E : ℝ} {J : Biv d}

/-- On the joint the launch oracle can also compute the joint invariant,
even for settings whose `B` doesn't know this `E,J`. -/
private lemma comp_joint {B : Oracle} (h : Comp B M) {x : Phase (Fin N) d}
    (hx : x ∈ M.locus (.joint E J)) : Comp (launchOracle B x) (centeredInput E J) := by
  obtain ⟨hord, -, rfl, rfl, -⟩ := M.mem_locus_joint.mp hx
  have : Comp (launchOracle B x) M := h.mono Comp.launch_base
  have : Comp (launchOracle B x) x := Comp.launch_state
  unfold centeredInput
  effective
  exact fun _ => hord

/-! ## Events

We go via normalized centered launches as well as physical ones;
`Achieves` takes an explicit observation map `f` (the identity
on normalized launches, `A.state` on physical ones).
-/

open MeasureTheory

private def Success (m : Mass (Fin N)) (p : GoalLaw) (B : Oracle) (s : Side)
    (x y : Phase (Fin N) d) : Prop :=
  p.Wants m s x (launchOracle B y) (((m.vf d).life s y).toReal)

private def Achieves (m : Mass (Fin N)) (p : GoalLaw) (W : Set ℝ) (B : Oracle) (s : Side)
    (f : Phase (Fin N) d → Phase (Fin N) d) (x : Phase (Fin N) d) : Prop :=
  Success m p B s x (f x) ∧
  ((m.vf d).life s x ≠ ⊤ → ((m.vf d).life s x).toReal ∈ W) ∧
  (p ≠ .normal → m.HasLine s x)

variable {m : Mass (Fin N)} {p : GoalLaw} {B : Oracle} {s : Side}
  {f : Phase (Fin N) d → Phase (Fin N) d} {W : Set ℝ}

private lemma meas_obs {β : Type} [MeasurableSpace β] {y : β} (hf : Measurable f) :
    Measurable (fun x => (launchOracle B (f x), ((m.vf d).life s (f x)).toReal, y)) :=
  ((measurable_launchOracle B).prodMk
    (((m.vf d).measurable_life s).ennreal_toReal.prodMk measurable_const)).comp hf

/-- The §12 Solovay event, without powers required. -/
public lemma Normalization.measurableSet_explosive_sol (A : Normalization l)
    (m : Mass (Fin N)) (s : Side) (a : ℝ) :
    MeasurableSet {x | m.Explosive s x ∧ Sol (A.X m x) (A.T m s x) a} :=
  (m.measurableSet_explosive s).inter
    (meas_obs (A.measurable_state m) measurableSet_sol)

private lemma meas_success (hf : Measurable f) :
    MeasurableSet {x | Success m p B s x (f x)} := by
  have hp (k : Kind) (u v : EReal) :
      MeasurableSet {x : Phase (Fin N) d | k.Powers u v m s x} :=
    k.measurableSet_has.inter (((m.measurable_lowerPower s) (measurableSet_singleton u)).inter
      ((m.measurable_upperPower s) (measurableSet_singleton v)))
  cases p with
  | normal => exact m.measurableSet_normal s
  | powers => exact hp _ _ _
  | comparable k γ => exact k.measurableSet_has.inter (Law.measurableSet_holds m s _)
  | exp => exact Kind.super.measurableSet_has.inter (Law.measurableSet_holds m s _)
  | sol => exact (hp _ _ _).inter (meas_obs hf measurableSet_sol)
  | degree => exact (hp _ _ _).inter (meas_obs hf measurableSet_deg)

private lemma meas_achieves (hm : Setup m d) (hw : MeasurableSet W) (hf : Measurable f) :
    MeasurableSet {x | Achieves m p W B s f x} := by
  have ht := (m.vf d).measurable_life s
  have hl : MeasurableSet {x : Phase (Fin N) d | m.HasLine s x} := measurableSet_hasLine hm.pos s
  exact (meas_success hf).inter (((ht (measurableSet_singleton ⊤)).compl.imp
    (ht.ennreal_toReal hw)).inter ((MeasurableSet.const _).imp hl))

public lemma window_preimage (hw : Window W) {a : ℝ} (ha : 0 < a) :
    Window ((a * ·) ⁻¹' W) := by
  refine ⟨?_, hw.2.1.preimage (by fun_prop), ?_⟩
  · intro x hx
    exact pos_of_mul_pos_right (hw.1 hx) ha.le
  · rw [Real.volume_preimage_mul_left ha.ne']
    exact ENNReal.mul_pos (by positivity) hw.2.2.ne'

/-! ## Targets on a relevant joint -/

private lemma target_comparable (hd : d = 2 ∨ d = 3) (hz : Relevant l z)
    {k : Kind} {γ : ℝ} (hp : (GoalLaw.comparable k γ).Feasible m l) :
    Target m z (d := d) (fun s x => k.Has m s x ∧ (Law.finite γ γ).Holds m s x) := by
  rcases hp with ⟨hi, h | h⟩
  · cases k
    · exact build_light_expl hd hi h m z
    · exact build_light_super hd hi h m z
  · have hs : Readable m z (k.gammaSlope γ) := h.elim
      (fun h => (hz.readable h).slope k)
      (fun h => hz.readable h)
    cases k
    · exact Target.expl_linear hd hi hs.height.soft
    · exact Target.super_linear hd hi hs.height.soft

open Streams

private lemma target (hm : Setup m d)
    (hz : Relevant l z) (hp : p.Feasible m l) (ht : p ≠ .normal) :
    Target m z (d := d) (fun s x => Comp (launchOracle (volumeOracle m l) x) z →
      Success m p (volumeOracle m l) s x x) := by
  have h : Fixed m d z (volumeOracle m l) := ⟨hm.dim, Comp.volumeOracle_masses .., hz.comp⟩
  cases p with
  | normal => contradiction
  | comparable k γ =>
    exact (target_comparable hm.dim hz hp).mono fun _ _ hx _ => hx
  | exp =>
    exact (build_exp hp hm.dim m z).mono fun _ _ hx _ => hx
  | powers k u v => exact (h.powers hp.1 hp.2).mono fun _ _ hx _ => hx
  | sol => exact (h.sol hp.1 hp.2).mono fun _ _ hx cz => ⟨hx.1, hx.2 cz⟩
  | degree => exact (h.degree hp.1 hp.2.1 hp.2.2).mono fun _ _ hx cz => ⟨hx.1, hx.2 cz⟩

private lemma on_joint (pb : PaletteBlocks)
    (hm : Setup m d) (hn : 5 ≤ N) (hz : Relevant l (centeredInput E J))
    (p : Side → GoalLaw) (W : Side → Set ℝ)
    (hp : ∀ s, (p s).Feasible m l) (hw : ∀ s, Window (W s)) :
    m.vol (.joint E J)
      {x | ∀ s, Achieves m (p s) (W s) (volumeOracle m l) s id x} = ⊤ := by
  let B := volumeOracle m l
  let G (s t : Side) (x : Phase (Fin N) d) :=
    Comp (launchOracle B x) (centeredInput E J) → Success m (p s) B t x x
  have hv := pb.combine hn hm.dim hm.pos hm.total (ε := 1 / 2) (by constructor <;> norm_num)
    E J (fun s => p s ≠ .normal) G (fun s => target hm hz (hp s)) W hw
  refine top_unique (hv.ge.trans (measure_mono_ae ?_))
  refine (m.ae_mem_locus _).mono ?_
  rintro x hx ⟨ij, h⟩ s
  obtain ⟨ht, hn, hw⟩ := h s
  by_cases hp : p s = .normal
  · rw [hp]
    exact ⟨hn (not_not_intro hp), hw, fun h => (h rfl).elim⟩
  · obtain ⟨hg, hr⟩ := ht hp
    exact ⟨hg (comp_joint (Comp.volumeOracle_masses ..) hx), hw, fun _ => hr.line⟩

/-! ## Pulling back from normalized coordinates -/

private lemma wants_pull (A : Normalization l) (x : Phase (Fin N) d) {X T}
    (h : p.Wants m s (A.state m x) X T) :
    p.Wants m s x X T := by
  have r := (A.rescaled_state m s x).symm
  have pow (k : Kind) {u v : EReal} (hk : k.Powers u v m s (A.state m x)) :
      k.Powers u v m s x := (A.powers_state ..).mp hk
  cases p with
  | normal => exact (A.normal_state ..).mp h
  | powers => exact pow _ h
  | comparable k γ =>
    obtain ⟨hk, hl, hu, hr⟩ := h
    obtain ⟨hk, hl, hu⟩ := pow k ⟨hk, hl, hu⟩
    exact ⟨hk, hl, hu, fun _ => r.theta (hr rfl)⟩
  | exp =>
    obtain ⟨hk, hl, hu, hr⟩ := h
    obtain ⟨hk, hl, hu⟩ := pow .super ⟨hk, hl, hu⟩
    exact ⟨hk, hl, hu, r.theta_exp hr⟩
  | sol | degree => exact ⟨pow _ h.1, h.2⟩

private lemma pull (hm : Setup m d) (A : Normalization l) (x : Phase (Fin N) d)
    (h : Achieves m p (((l.factor ^ 3)⁻¹ * ·) ⁻¹' W) (volumeOracle m l) s id (A.state m x)) :
    Attains p W m A s x := by
  obtain ⟨hs, ht, hl⟩ := h
  refine ⟨wants_pull A x hs, fun hx => ?_, fun hp => (A.hasLine_state hm.pos ..).mp (hl hp)⟩
  have hp := pow_pos l.factor_pos 3
  rw [A.life_state] at ht
  specialize ht (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
  rwa [mem_preimage, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
    inv_mul_cancel_left₀ hp.ne'] at ht

private lemma relevant_normal (hd : d = 2 ∨ d = 3)
    (h : ∀ E' J', l.normal = .joint E' J' → E = E' ∧ J = J') :
    Relevant l (centeredInput E J) := by
  rintro E' J' rfl
  obtain ⟨e, j, he, hz⟩ := Level.exists_normal_joint hd E' J'
  obtain ⟨rfl, rfl⟩ := h _ _ he
  rw [centeredInput, centeredInput, hz]

/-- Combine necessity, the production of individual end schedules, and
palette blocks, for the joint feasibility result of §§10–12. -/
public theorem feasibility_of_blocks (pb : PaletteBlocks) : Feasibility := by
  intro N d m hm hn l A
  refine ⟨necessity hm l A, fun _ _ => meas_success (A.measurable_state m),
    fun _ _ _ hw => meas_achieves hm hw (A.measurable_state m), ?_⟩
  intro p W hp hw
  let w (s : Side) := ((l.factor ^ 3)⁻¹ * ·) ⁻¹' (W s)
  have hw' (s) : Window (w s) := window_preimage (hw s)
    (inv_pos.mpr (pow_pos l.factor_pos 3))
  let S := {x : Phase (Fin N) d | ∀ s, Achieves m (p s) (w s) (volumeOracle m l) s id x}
  have hs : MeasurableSet S := by
    unfold S
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun s => meas_achieves hm (hw' s).2.1 measurable_id
  have hv := A.vol_state_top hm hs fun _ _ h =>
    on_joint pb hm hn (relevant_normal hm.dim h) p w hp hw'
  exact top_unique (hv.ge.trans (measure_mono fun x hx s => pull hm A x (hx s)))

/-! ## Specializing to "positive volume iff ..."

To illustrate use of the joint result, here are the positive-volume iff's
from the paper. Use `sufficient` directly for the stronger "if" assertions
about windows etc.
-/

namespace FeasibilityAt

variable {A : Normalization l} (h : FeasibilityAt m l A)

include h

private lemma positive {S : Set Side} (g : Side → GoalLaw)
    (hp : ∀ s ∈ S, (g s).Feasible m l) :
    0 < m.vol l {x | ∀ s ∈ S, (g s).Holds m A s x} := by
  classical
  let f (s) := if s ∈ S then g s else .normal
  have eq {s} (hs : s ∈ S) : f s = g s := ite_eq_left hs
  have hf (s) : (f s).Feasible m l := by
    unfold f
    split
    · exact hp s ‹_›
    · trivial
  have hv := h.sufficient f (fun _ => Ioi 0) hf fun _ =>
    ⟨subset_rfl, measurableSet_Ioi, by simp⟩
  refine (lt_of_lt_of_eq bot_lt_top hv.symm).trans_le (measure_mono ?_)
  intro x hx s hs
  rw [← eq hs]
  exact (hx s).1

/-- §10, atoms, on a set `S` of ends. -/
public theorem powers_iff {S : Set Side}
    {k : Side → Kind} {u v : Side → EReal}
    (hr : ∀ s ∈ S, (k s).Range N d (u s) (v s)) :
    0 < m.vol l {x | ∀ s ∈ S, (k s).Powers (u s) (v s) m s x} ↔
      ∀ s ∈ S, (k s).PowerCuts (volumeOracle m l) (u s) (v s) :=
  ⟨fun hv s hs => h.powers (hv.trans_le (measure_mono fun _ hx => hx s hs)),
    fun hc => h.positive (fun s => .powers (k s) (u s) (v s))
      (fun s hs => ⟨hr s hs, hc s hs⟩)⟩

private lemma single (p : GoalLaw) (hp : p.Feasible m l) :
    0 < m.vol l {x | p.Holds m A s x} :=
  (h.positive (S := {s}) (fun _ => p) (fun _ _ => hp)).trans_le
    (measure_mono fun _ hx => hx s rfl)

/-- §12, Solovay. -/
public theorem sol_iff (hn : 6 ≤ N) (a : ℝ) :
    0 < m.vol l {x | m.Explosive s x ∧ Sol (A.X m x) (A.T m s x) a} ↔
      Comp (volumeOracle m l) (lower a) :=
  ⟨h.sol, fun hc => (h.single (.sol a) ⟨hn, hc⟩).trans_le
    (measure_mono fun _ hx => ⟨hx.1.1, hx.2⟩)⟩

/-- §12, degree. -/
public theorem degree_iff (hn : 6 ≤ N) {u v} (hr : Kind.expl.Range N d u v)
    (C : Oracle) :
    0 < m.vol l {x | Kind.expl.Powers u v m s x ∧ Deg (A.X m x) (A.T m s x) C} ↔
      DegreeCuts (volumeOracle m l) C u v :=
  ⟨h.degree, fun hc => h.single (.degree u v C) ⟨hn, hr, hc⟩⟩

end FeasibilityAt

end

end OAI.MathematicalPhysics.NewtonianGravity.Four
