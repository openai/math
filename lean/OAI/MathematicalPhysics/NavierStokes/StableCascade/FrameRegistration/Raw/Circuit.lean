module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Rest
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Schema
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
import OAI.Analysis.AsymptoticField.LinearLift
import OAI.Analysis.AsymptoticField.ValuationHistory.Retime
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent

/-!
# Circuit

With a registration station on hand, compute a pose in real hardware.

We use the same pointwise rule as in the model (`Schema`). Here we
establish that at the inputs to the rule,

* each real input represents (at associated input and timestamp) the
  corresponding modeled value;
* signals oscillate well under the pair checks (small inputs with zero
  offset, messages held at both times; `Flick`).

We'll propagate that combination (`Signal`) all the way through the
pointwise calculations. This serves two purposes:

* regular through-time hardware behavior for the calendar solver;
* realization of the modeled operation.
-/

open OAI.Analysis.AsymptoticField.ValuationHistory

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Sampling registration data

Registration requires two primitives:

* A primitive of a forcing with integrating factor (depending on current
  time, message and beacon) enters a pointwise rule for velocity.
* A primitive of this velocity itself **must be exact** to yield position.

To realize this with good oscillation control on the actual hardware
we can use continuous representatives of the two pointwise rules,
linear in the data. The beacon read (including an initial position)
can also be taken linear. Motions can use the beacon only once available. Even
for positions at an instant, current-time messages will not be needed.
Thus the integrals here, which may use beacon and may use entire
histories from the input, actually support the required causal
calculations (see `Geometry`).
-/

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration.Raw
open Analysis.AsymptoticField Set
open scoped FastCol FastNormed FastRealJet

/-! ## Primitive devices -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {Y : Type} {W : TestsAt Y}

/-- Integration with variable upper limit: no oscillation hypothesis
needed on the integrand itself. -/
lemma Flick.integral {f : Y → ℝ → X} (hf : ∀ y, IsCad (f y)) (ht : Tight W f)
    {b : Y → ℝ → ℝ} (hb : Flick W b) (a : ℝ) :
    Flick W (fun y t => ∫ s in a..b y t, f y s) := by
  let g y := Cad.mk (f y) (hf y)
  obtain ⟨C, h⟩ := ht.bound
  let K := max 1 C
  have p : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have k (y) (hy : y ∈ W.small) (s t : ℝ) :
      ‖∫ r in s..t, g y r‖ ≤ ‖t - s‖ * K :=
    ((g y).norm_intervalIntegral_le ..).trans (mul_le_mul_of_nonneg_left
      (((g y).norm_le (h y hy)).trans (le_max_right ..)) (by positivity))
  change Flick W (fun y t => ∫ s in a..b y t, g y s)
  constructor
  · exact fun y => (hb.cad y).map
      (intervalIntegral.continuous_primitive (g y).intervalIntegrable a)
  · obtain ⟨D, d⟩ := hb.tight.bound
    exact Tight.of_bound ((D + ‖a‖) * K) fun y hy t =>
      (k y hy a _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le ..).trans (add_le_add_left (d y hy t) _)) p.le)
  · intro ε he
    obtain ⟨c, hc⟩ := hb.osc (ε / K) (by positivity)
    refine ⟨c, fun y hy t u htu hs => ?_⟩
    rw [dist_eq_norm_sub, intervalIntegral.integral_interval_sub_left
      ((g y).intervalIntegrable ..) ((g y).intervalIntegrable ..)]
    exact (k y hy _ _).trans_lt ((lt_div_iff₀ p).mp (hc _ hy _ _ htu hs))

lemma Flick.ii {f : Y → ℝ → X} (hf : Flick W f) (a : ℝ)
    {b : Y → ℝ → ℝ} (hb : Flick W b) :
    Flick W (fun y t => ∫ s in a..b y t, f y s) :=
  integral hf.cad hf.tight hb a

end

/-! ## Basic probes -/

variable [Scale] [pr : Params] {i : ℕ}

def checks (i : ℕ) : TestsAt Input where
  small := {x | x.2.2.2 = 0 ∧ ‖x‖ ≤ 1}
  compare x t u := t ∈ Age.R.life i ∧ u ∈ Age.R.life i ∧ Level i x t u

lemma flick_external {X : Type} [PseudoMetricSpace X] {f : ℝ → X} (hf : IsCad f) :
    Flick (checks i) (fun _ => f) where
  cad _ := hf
  tight := ⟨_, hf.compact, fun _ _ _ => subset_closure (mem_range_self _)⟩
  osc ε he := by
    obtain ⟨c, hc⟩ := Calendar.exists_finite_cuts he
      (fun t => ⟨_, hf.right t⟩) hf.left (isCompact_Icc (a := 0) (b := Age.R.last i))
    refine ⟨c, fun _ _ t u h hs => ?_⟩
    rcases le_total t u with l | l
    · rw [dist_comm]
      exact hc _ (Ico_subset_Icc_self h.1) _ l (fun p hp => by simp [← not_le, hs p hp])
    · exact hc _ (Ico_subset_Icc_self h.2.1) _ l (fun p hp => by simp [← not_le, hs p hp])

lemma flick_k : Flick (checks i) (fun x t => x.1 t) :=
  .exactOn (fun x => x.1.isCad) (.of_bound 1 fun x hx t =>
    (x.1.norm_apply_le t).trans ((norm_fst_le _).trans hx.2)) ∅ fun _ _ _ _ h _ => h.2.2.regular

open Mask View

def dial (i : ℕ) (t : ℝ) := cut 0 (Age.R.last i) t t

lemma flick_dial : Flick (checks i) (fun _ => dial i) :=
  flick_external ((Flick.cut_fixed continuous_id').cad ())

abbrev hearing (i : ℕ) := Ico 0.102 (Age.R.last i)

section
omit pr

lemma dial_eq {t} (ht : t ∈ Age.R.life i) : dial i t = t := ite_eq_left ht

lemma dial_represents {t₀ : RepresentativeSequence ℝ} {t : Tm} (h : Represents t₀ t) :
    Represents (fun i => dial i (t₀ i)) (cut 0 Age.last t t.col) :=
  represents_on h dawn_mark mark_last (represents_age h)

lemma dial_represents_on {t₀ : RepresentativeSequence ℝ}
    {t : Tm} (h : Represents t₀ t) (ht : t ∈ stamp) :
    Represents (fun i => dial i (t₀ i)) t.col := by
  have he : cut 0 Age.last t t.col = t.col := ite_eq_left (stamp_life ht)
  exact he ▸ dial_represents h

lemma hearing_life : hearing i ⊆ Age.R.life i := Ico_subset_Ico (by norm_num) le_rfl

end

section
omit pr

/-- Registration primitives, extended outside seal for convenient
kinematics all through slot life. -/
def pen (i : ℕ) (b : Triple ℝ) (f : ℝ → Triple ℝ) (t : ℝ) :=
  b + ∫ s in 0.102..dial i t, f s

lemma pen_congr {t} (ht : t ∈ hearing i) {b c} (hb : b = c) {f g}
    (e : ∀ r ∈ hearing i, r < t → f r = g r) :
    pen i b f t = pen i c g t := by
  unfold pen
  rw [dial_eq (hearing_life ht)]
  exact congrArg₂ _ hb (intervalIntegral.integral_congr_Ioo_of_le ht.1 fun r hr =>
    e r ⟨hr.1.le, hr.2.trans ht.2⟩ hr.2)

lemma pen_moves {f} (h : IsCad f) (b) :
    HasDerivR (pen i b f) f (Age.R.life i) := by
  let g := Cad.mk f h
  have m := g.continuousOnR.hasDerivR_integral (g.intervalIntegrable 0 (Age.R.last i))
  let c := b + ∫ s in (0.102 : ℝ)..0, g s
  refine (((HasDerivR.const c _).add m).mono Ico_subset_Icc_self).congr ?_
    (by rw [zero_add]; exact fun _ _ => rfl)
  intro t ht
  simp only [pen, dial_eq ht, c, Pi.add_apply, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (g.intervalIntegrable ..) (g.intervalIntegrable ..)]
  rfl

/-- A real signal gets the right readout on the seal. -/
def Matches (f : ℕ → ℝ → Triple ℝ) (g : Tm → AsymptoticVector3) : Prop :=
  ∀ ⦃t₀ t⦄, Represents t₀ t → t ∈ stamp → Represents (fun i => f i (t₀ i)) (g t)

open MCad in
lemma Matches.pen_integral {f g} (cad : ∀ i, IsCad (f i)) (h : Matches f (g : Trail)) {b₀ b}
    (hb : Represents b₀ b) :
    Matches (fun i => pen i (b₀ i) (f i)) (fun t => b + ii 0.102 t.col g) := by
  let m := segment 0.102 Age.last g
  let n i := Cad.segment 0.102 (Age.R.last i) (Cad.mk _ (cad i))
  have hn : Represents n m := MCad.represents_iff.mpr fun t => by
    simp only [m, n, segment_apply, Cad.segment_apply, Cad.mk_apply, mem_Ico]
    exact represents_on rfl mark mark_last (h rfl)
  intro t₀ t ht l
  have e : ii 0.102 t.col g = ii 0.102 t.col m := by
    rw [← seal_rep.col]
    refine ii_congr_hyper (moderate seal_stamp) (moderate l) ?_
    rw [uIoo_of_le l.1]
    intro s hs
    have : s ∈ stamp := ⟨hs.1.le, hs.2.trans l.2⟩
    unfold m; rw [segment_apply, ite_eq_left this]
  beta_reduce
  rw [e]
  refine hb.add ((represents_ii (Represents.ofScientific ..) (dial_represents_on ht l) hn).congr ?_)
  have hh : Ev i, t₀ i ∈ hearing i := by
    obtain rfl : Hyper.mk t₀ = t := ht
    rw [stamp, Age.last_eq, ← Hyper.std_ofScientific] at l
    transfer i [l]
    exact l
  refine hh.mono fun i hi => ?_
  rw [dial_eq (hearing_life hi)]
  refine intervalIntegral.integral_congr_Ioo_of_le hi.1 fun r hr => ?_
  simp only [n, Cad.segment_apply, ite_eq_left (show r ∈ hearing i from ⟨hr.1.le, hr.2.trans hi.2⟩),
    Cad.mk_apply]

lemma Matches.trace {f g} (cad : ∀ i, IsCad (f i)) (h : Matches f (g : Trail)) {b₀ p}
    (hb : Represents b₀ ((p : Trail) 0.102)) (prim : p.PrimOn g stamp) :
    Matches (fun i => pen i (b₀ i) (f i)) p := by
  intro t₀ t ht l
  have e := prim _ seal_stamp _ l
  rw [seal_rep.col] at e
  rw [sub_eq_iff_eq_add'.mp e]
  exact h.pen_integral cad hb ht l

end

/-! ## Registration station

Carries platform constants and operations to implement registration,
with time-dependent coefficients supplied to arithmetic on signal values.
-/

abbrev Antenna := BeatParams ℝ × Triple ℝ
abbrev Panel := ℝ × HighJet × BeatParams ℝ

structure Radio (i : ℕ) where
  receive : Jet →L[ℝ] Antenna
  pre : Panel → Triple ℝ
  post : ℝ × (HighJet × BeatParams ℝ) × Triple ℝ → Triple ℝ
  congr {k j : Jet} : EqOn k j (Iio 0.12) → receive k = receive j
  pre_cont : Continuous pre
  post_cont : Continuous post
  pre_lin (t) : IsLinearMap ℝ (fun p => pre (t, p))
  post_lin (t) : IsLinearMap ℝ (fun p => post (t, p))

namespace Radio

variable (s : Radio i)

def θ (k : Jet) := (s.receive k).1
def launch (k : Jet) := (s.receive k).2

def panel (k : Jet) (t : ℝ) : Panel :=
  (dial i t, k t, s.θ k)

def read (k : Jet) (t : ℝ) := s.pre (s.panel k t)

def speed (k : Jet) (t : ℝ) :=
  s.post ((s.panel k t).1, (s.panel k t).2, pen i (s.launch k) (s.read k) t)

lemma flick_receive : Flick (checks i) (fun x _ => s.receive x.1) :=
  .static (.of_bound ‖s.receive‖ fun _ hx _ =>
    (s.receive.le_opNorm_of_le ((norm_fst_le _).trans hx.2)).trans_eq (mul_one _))

lemma flick_panel : Flick (checks i) (fun x => s.panel x.1) :=
  flick_dial.prod (flick_k.prod s.flick_receive.fst)

lemma flick_read : Flick (checks i) (fun x => s.read x.1) :=
  s.flick_panel.map s.pre_cont

lemma flick_speed : Flick (checks i) (fun x => s.speed x.1) :=
  (s.flick_panel.fst.prod (s.flick_panel.snd.prod
    (s.flick_receive.snd.add (s.flick_read.ii _ flick_dial)))).map s.post_cont

end Radio

variable [Registry]

open Registry

def walkStart (i : ℕ) := reprSeq (Z 0.102) i
def walkRate (i : ℕ) := reprSeq Z' i
def walk (i : ℕ) := pen i (walkStart i) (walkRate i)

lemma walk_moves (i) : HasDerivR (walk i) (walkRate i) (Age.R.life i) :=
  pen_moves (walkRate i).isCad _

lemma flick_walkRate : Flick (checks i) (fun _ t => walkRate i t) :=
  flick_external (walkRate i).isCad

lemma flick_walk : Flick (checks i) (fun _ => walk i) :=
  (Flick.const _).add (flick_walkRate.ii _ flick_dial)

lemma matches_walkRate : Matches (fun i t => walkRate i t) Z' :=
  fun _ _ h _ => Rep.atCad (represents_reprSeq _) h

lemma matches_walk [Anchor] [Beacon] [Score] [Registry.Law] : Matches walk Z :=
  matches_walkRate.trace (fun _ => (walkRate _).isCad) (represents_reprSeq _) Law.Z_prim

namespace Radio

variable (s : Radio i)

def σ (k : Jet) := (s.θ k).2.1.1
def slide (k : Jet) (t : ℝ) := s.speed k t - s.σ k • walkRate i t
def place (k : Jet) :=
  pen i (s.launch k - s.σ k • walkStart i) (s.slide k)

lemma flick_slide : Flick (checks i) (fun x => s.slide x.1) :=
  s.flick_speed.sub (s.flick_receive.fst.snd.fst.fst.smul flick_walkRate)

lemma flick_place : Flick (checks i) (fun x => s.place x.1) :=
  (s.flick_receive.snd.sub
    (s.flick_receive.fst.snd.fst.fst.smul (Flick.const _))).add (s.flick_slide.ii _ flick_dial)

lemma slide_cad (k) : IsCad (s.slide k) :=
  s.flick_slide.cad (k, 0)

lemma moves (k) : HasDerivR (s.place k) (s.slide k) (Age.R.life i) :=
  pen_moves (s.slide_cad k) _

omit [Registry] [Scale] in
lemma θ_congr {k j : Jet} (h : EqOn k j (Iio 0.12)) : s.θ k = s.θ j :=
  congrArg Prod.fst (s.congr h)

lemma through {k j : Jet} {v : ℝ} (hv : 0.12 ≤ v) (h : EqOn k j (Iio v)) :
    (∀ t ∈ hearing i, t < v → s.slide k t = s.slide j t) ∧
    (∀ t ∈ hearing i, t ≤ v → s.place k t = s.place j t) := by
  have hr := s.congr (h.mono (Iio_subset_Iio hv))
  have ha : s.launch k = s.launch j := congrArg Prod.snd hr
  have hb : s.θ k = s.θ j := congrArg Prod.fst hr
  have hp (t) (ht : t < v) : s.panel k t = s.panel j t := by rw [panel, panel, h ht, hb]
  have hd (t) (ht : t ∈ hearing i) (hlt : t < v) : s.slide k t = s.slide j t := by
    have e (r) (_ : r ∈ hearing i) (hr : r < t) : s.read k r = s.read j r :=
      congrArg _ (hp _ (hr.trans hlt))
    rw [slide, slide, speed, speed, σ, σ, hb, hp t hlt, pen_congr ht ha e]
  refine ⟨hd, fun t ht hle => pen_congr ht ?_ fun _ h₁ h₂ => hd _ h₁ (h₂.trans_le hle)⟩
  rw [ha, σ, σ, hb]

end Radio

variable [Beacon]

structure Tunable (s : ∀ i, Radio i) : Prop where
  faithful {k₀} {k : Fields} : Represents k₀ k →
    Represents (fun i => (s i).θ (k₀ i)) (Beacon.beat k) ∧
    Matches (fun i => (s i).slide (k₀ i)) (TF' k) ∧
    Matches (fun i => (s i).place (k₀ i)) (TF k)

open Beacon

private theorem receive_exists [Anchor] [Score] [Registry.Law] [Beacon.Price] :
    ∃ f : ℕ → Jet →L[ℝ] Antenna,
      RepOn (fun i => f i) (fun k => (beat k, T k 0.102)) univ ∧
      (∀ i (k j : Jet), EqOn k j (Iio 0.12) → f i k = f i j) := by
  -- The primitive price gives internally linear readouts.
  have a : (0 : 𝓡) ≤ 0.12 := by norm_num
  have b : (0.12 : 𝓡) ∈ Icc 0.12 Age.C.last :=
    ⟨le_rfl, le_trans (by norm_num) Age.C.good.one_lt_last.le⟩
  obtain ⟨p, hp⟩ := MCad.primitive_lift a beat.toLinearMap Price.ni (fun _ _ h => Price.price h)
  obtain ⟨q, hq⟩ := MCad.primitive_lift a ((MCad.eval 0.102).comp T).toLinearMap
    (NearlyInternalOn.atCad Law.ni_T (.const 0.102)) (fun _ _ h =>
      (Law.pin b h _ seal_stamp (by rw [seal_rep.col]; norm_num)).T)
  -- Enforce exact prefix dependence too.
  let c := Cad.before 0.12 (E := HighJet)
  refine ⟨fun i => ((p i).prod (q i)).comp c, ?_, ?_⟩
  · intro k₀ k _ hk
    let j := MCad.before 0.12 k
    have e : EqOn j k (Iio 0.12) :=
      fun _ ht => by simp only [j, MCad.before_apply, ite_eq_left (mem_Iio.mp ht)]
    have cut : Represents (fun i => c (k₀ i)) j := Rep.before hk mark
    beta_reduce
    rw [← Price.congr (e.mono Ico_subset_Iio_self), ← Law.launch (e.mono Ico_subset_Iio_self)]
    exact (hp trivial cut).prod (hq trivial cut)
  · intro i k j hj
    have : c k = c j := Cad.ext fun t => by
      simp only [c, Cad.before_apply]
      split
      · exact hj ‹_›
      · rfl
    exact congrArg ((p i).prod (q i)) this

theorem tunable_exists [Anchor] [Score] [Beacon.Price] [Registry.Law] :
    ∃ s, Tunable s := by
  obtain ⟨f, hf, hc⟩ := receive_exists
  obtain ⟨pre, post, p⟩ := Law.program
  obtain ⟨g, hg, cg, lg⟩ := p.ni.exists_rep_linear p.pre_lin
  obtain ⟨v, hv, cv, lv⟩ := p.result.exists_rep_linear p.post_lin
  let s i : Radio i := ⟨f i, g i, v i, fun h => hc i _ _ h, cg i, cv i, lg i, lv i⟩
  refine ⟨s, ⟨?_⟩⟩
  intro k₀ k hk
  obtain ⟨u, w₁, w₂⟩ := p.formula k
  have hr := hf trivial hk
  have ha := hr.fst
  have hb := hr.snd
  have hp {t₀ : RepresentativeSequence ℝ} {t} (h : Represents t₀ t) (ht : t ∈ stamp) :
      Represents (fun i => (s i).panel (k₀ i) (t₀ i)) (t.col, k t, beat k) :=
    (dial_represents_on h ht).prod ((Rep.atCad hk h).prod ha)
  have read : Matches (fun i => (s i).read (k₀ i)) u := by
    intro t₀ t h ht
    rw [w₁ _ ht]
    exact hg ⟨on_strip ht, trivial⟩ (hp h ht)
  have speed : Matches (fun i => (s i).speed (k₀ i)) (T' k) := by
    intro t₀ t h ht
    rw [w₂ _ ht]
    exact hv ⟨on_strip ht, trivial⟩ ((hp h ht).fst.prod ((hp h ht).snd.prod
      (read.pen_integral (fun i => (s i).flick_read.cad (k₀ i, 0)) hb h ht)))
  have hc := ha.snd.fst.fst
  have slide : Matches (fun i => (s i).slide (k₀ i)) (TF' k) := by
    intro t₀ t h ht
    rw [TF', MCad.sub_apply, MCad.smul_apply]
    exact (speed h ht).sub (hc.smul (matches_walkRate h ht))
  refine ⟨ha, slide, slide.trace (fun _ => Radio.slide_cad ..) ?_ ?_⟩
  · rw [TF, MCad.sub_apply, MCad.smul_apply]
    exact hb.sub (hc.smul (represents_reprSeq _))
  · exact (Law.T_prim _).sub (Law.Z_prim.smul _)

end StableCascade.FrameRegistration.Raw

namespace StableCascade.FrameRegistration.Raw
open Analysis.AsymptoticField Set Mask
open scoped FastCol FastNormed FastRealJet

variable [Scale]

/-! ## Cavity clock -/

def surge (i : ℕ) (d : Rate) (t : ℝ) :=
  cut 1 (Age.R.last i) t (d (Age.R.up i t))

def delay (i : ℕ) (d : Rate) (t : ℝ) :=
  cut 1 (Age.R.last i) t (∫ r in 1..t, d (Age.R.up i r))

variable {i : ℕ} {d e : Rate}

lemma surge_eq {t} (ht : t ∈ cavity i) : surge i d t = d (Age.R.up i t) := ite_eq_left ht

lemma delay_eq {t} (ht : t ∈ cavity i) :
    delay i d t = ∫ r in 1..t, d (Age.R.up i r) :=
  ite_eq_left ht

lemma delay_one : delay i d 1 = 0 := by simp [delay, cut]

lemma cavity_life : cavity i ⊆ Age.R.life i := Ico_subset_Ico_left zero_le_one

lemma up_before {t v} (h : t < v) : Age.R.up i t ∈ before i v := by
  simpa [before, (Age.R.good i).dn_up]

lemma surge_congr {t v} (he : EqOn d e (before i v)) (h : t < v) :
    surge i d t = surge i e t :=
  congrArg _ (he (up_before h))

lemma delay_congr {t v} (he : EqOn d e (before i v)) (h : t ≤ v) :
    delay i d t = delay i e t := by
  unfold delay cut
  split
  · rename_i ht
    exact intervalIntegral.integral_congr_Ioo_of_le ht.1 fun _ hr =>
      he (up_before (hr.2.trans_le h))
  · rfl

lemma delay_rate : HasDerivR (delay i d) (surge i d) (cavity i) := by
  let g := Cad.mk _ (cad_up i d.isCad)
  have h := g.continuousOnR.hasDerivR_integral (g.intervalIntegrable 1 (Age.R.last i))
  exact (h.mono Ico_subset_Icc_self).congr (fun _ ht => delay_eq ht) (fun _ ht => surge_eq ht)

lemma delay_represents {d : FrameRegistration.Rate.X} {d₀ t₀} {t : Tm}
    (hd : Represents d₀ d) (ht : Represents t₀ t) :
    Represents (fun i => delay i (d₀ i) (t₀ i))
      (cut 1 Age.last t (lag d t)) := by
  refine represents_on ht issue_mark mark_last fun h => ?_
  rw [lag, ite_eq_left h.1]
  have hr := represents_age (mark_up ht) ((Age.good.up_lifespan t).mpr h)
  have hn : Represents Age.R.n HarmonicTransfer.Nscl := represents_cpowN _
  refine ((MCad.represents_ii Represents.zero hr hd).div
    (hn.pow 2) Age.C.good.sq_pos.ne').congr (.of_forall ?_)
  intro i
  simp only [Age.R.up, IV.Age.Clock.up, mul_comm _ (Age.R.n i ^ 2), mul_sub]
  rw [intervalIntegral.integral_comp_mul_sub _ (Age.R.good i).sq_pos.ne', sub_self,
    div_eq_inv_mul, smul_eq_mul]

variable [Params]

lemma flick_delay : Flick (checks i) (fun x => delay i x.2.1) := by
  have tight : Tight (checks i) (fun x t => x.2.1 (Age.R.up i t)) :=
    .of_bound 1 fun x hx t => (x.2.1.norm_apply_le _).trans
      ((norm_fst_le _).trans ((norm_snd_le _).trans hx.2))
  refine ((Flick.integral (fun x => cad_up i x.2.1.isCad) tight flick_dial 1).cut
    (a := 1) (b := Age.R.last i)).congr fun x t => ?_
  unfold delay cut
  split
  · rw [dial_eq (cavity_life ‹_›)]
  · rfl

private lemma flick_child {Y : Type} [NormedAddCommGroup Y] [ProperSpace Y]
    (f : Input → Cad Y) (p : ∀ x, ‖f x‖ ≤ ‖x‖)
    (h : ∀ x t u, Level i x t u → 1 ≤ t → 1 ≤ u → f x (Age.R.up i t) = f x (Age.R.up i u)) :
    Flick (checks i) (fun x t => cut 1 (Age.R.last i) t (f x (Age.R.up i t))) := by
  refine .exactOn (fun x => (Flick.adapt (cad_up i (f x).isCad)).cut.cad ()) ?_ {1} ?_
  · refine .of_bound 1 fun x hx t => ?_
    unfold cut
    split
    · exact ((f x).norm_apply_le _).trans ((p x).trans hx.2)
    · simp
  · intro x _ t u g same
    have e := same 1 (by simp)
    simp only [cut, e, g.1.2, g.2.1.2, and_true]
    split
    · exact h _ _ _ g.2.2 (e.mpr ‹_›) ‹_›
    · rfl

lemma flick_surge : Flick (checks i) (fun x => surge i x.2.1) :=
  flick_child _ (fun _ => (norm_fst_le _).trans (norm_snd_le _)) fun _ _ _ h => h.rate

/-! ## Circuit -/

section
variable [Score]

def cargo (i : ℕ) (x : Input) (t : ℝ) :=
  cut 1 (Age.R.last i) t (Score.rawJ i (Age.R.up i t) + x.2.2.1 (Age.R.up i t))

lemma flick_cargo : Flick (checks i) (cargo i) := by
  have h := flick_child (i := i) (fun x => x.2.2.1) (fun _ =>
    (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le _))) fun _ _ _ h => h.port
  have j := flick_external (i := i) (cad_up i (Score.rawJ i).isCad)
  refine ((j.cut (a := 1) (b := Age.R.last i)).add h).congr fun _ _ => ?_
  unfold cargo cut
  split
  · rfl
  · simp

variable [Registry]

def snap (s : Radio i) (x : Input) (t : ℝ) : Sample ℝ ℝ HighJet where
  t := t
  last := Age.R.last i
  switchWide := wideStart i
  age := dial i t
  rise := cramp.raw
  rise' := rise'
  reorient := reorient (rc i)⁻¹
  resize := resize i
  drift := -boost i
  H := Score.rawH i t
  H' := Score.rawH' i t
  φ := reprSeq Tests.φ i t
  specimen := reprSeq Registry.specimen i t
  Z := cut 0.102 (Age.R.last i) t (walk i t)
  Z' := cut 0.102 (Age.R.last i) t (walkRate i t)
  k := x.1 t
  e := x.2.2.2.1
  offset := x.2.2.2.2 t
  θ := s.θ x.1
  TF := cut 0.102 (Age.R.last i) t (s.place x.1 t)
  TF' := cut 0.102 (Age.R.last i) t (s.slide x.1 t)
  lag := delay i x.2.1 t
  rush := surge i x.2.1 t

def transmit (s : Radio i) (x : Input) (t : ℝ) :=
  (snap s x t).print (cargo i x t)

/-- Expose that we really used this circuit, not just a representative
of the same model operation. -/
class Motor.Transmits [Beacon] [Motor] : Prop where
  circuit : ∃ s, Tunable s ∧ ∀ i x t, Raw.look (Motor.run i x) t = transmit (s i) x t

end

/-! ## Signal properties -/

structure Signal {X E : Type} [Model X (fun _ => E)] [PseudoMetricSpace E]
    (f : ℕ → Input → ℝ → E) (g : FrameRegistration.Input.X → Tm → X) : Prop where
  flick (i : ℕ) : Flick (checks i) (f i)
  rep {x₀ x t₀ t} : Represents x₀ x → Represents t₀ t →
    Represents (fun i => f i (x₀ i) (t₀ i)) (g x t)

namespace Signal

variable {X Y E F : Type} [Model X (fun _ => E)] [Model Y (fun _ => F)]

section
variable [PseudoMetricSpace E] [PseudoMetricSpace F]
  {f₀ : ℕ → Input → ℝ → E} {g₀ : ℕ → Input → ℝ → F}
  {f : FrameRegistration.Input.X → Tm → X} {g : FrameRegistration.Input.X → Tm → Y}

lemma const {x₀} {x : X} (h : Represents x₀ x) :
    Signal (fun i _ _ => x₀ i) (fun _ _ => x) :=
  ⟨fun _ => .const _, fun _ _ => h⟩

lemma pair (h : Signal f₀ f) (k : Signal g₀ g) :
    Signal (fun i x t => (f₀ i x t, g₀ i x t)) (fun x t => (f x t, g x t)) :=
  ⟨fun i => (h.flick i).prod (k.flick i), fun a b => (h.rep a b).prod (k.rep a b)⟩

lemma fst {z₀} {z : FrameRegistration.Input.X → Tm → X × Y} (h : Signal z₀ z) :
    Signal (fun i x t => (z₀ i x t).1) (fun x t => (z x t).1) :=
  ⟨fun i => (h.flick i).fst, fun a b => (h.rep a b).fst⟩

lemma snd {z₀} {z : FrameRegistration.Input.X → Tm → X × Y} (h : Signal z₀ z) :
    Signal (fun i x t => (z₀ i x t).2) (fun x t => (z x t).2) :=
  ⟨fun i => (h.flick i).snd, fun a b => (h.rep a b).snd⟩

lemma map (h : Signal f₀ f) (p : ℕ → E → F) (q : X → Y)
    (c : ∀ i, Continuous (p i))
    (r : ∀ {z₀ z}, Represents z₀ z → Represents (fun i => p i (z₀ i)) (q z)) :
    Signal (fun i x t => p i (f₀ i x t)) (fun x t => q (f x t)) :=
  ⟨fun i => (h.flick i).map (c i), fun a b => r (h.rep a b)⟩

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ => E)]
    {f₀ g₀ : ℕ → Input → ℝ → E} {f g : FrameRegistration.Input.X → Tm → X}

lemma zero : Signal (fun _ _ _ => 0) (fun _ _ => (0 : X)) :=
  const Represents.zero

lemma add (h : Signal f₀ f) (k : Signal g₀ g) :
    Signal (fun i x t => f₀ i x t + g₀ i x t) (fun x t => f x t + g x t) :=
  ⟨fun i => (h.flick i).add (k.flick i), fun a b => (h.rep a b).add (k.rep a b)⟩

lemma sub (h : Signal f₀ f) (k : Signal g₀ g) :
    Signal (fun i x t => f₀ i x t - g₀ i x t) (fun x t => f x t - g x t) :=
  ⟨fun i => (h.flick i).sub (k.flick i), fun a b => (h.rep a b).sub (k.rep a b)⟩

lemma smul {s₀} {s : FrameRegistration.Input.X → Tm → 𝓡} (h : Signal s₀ s) (k : Signal f₀ f) :
    Signal (fun i x t => s₀ i x t • f₀ i x t) (fun x t => s x t • f x t) :=
  ⟨fun i => (h.flick i).smul (k.flick i), fun a b => (h.rep a b).smul (k.rep a b)⟩

variable {a b : Tm} {a₀ b₀ : RepresentativeSequence ℝ}

lemma split (h : Signal f₀ f) (k : Signal g₀ g) (ha : Represents a₀ a) :
    Signal (fun i x t => if a₀ i ≤ t then f₀ i x t else g₀ i x t)
      (fun x t => if a ≤ t then f x t else g x t) :=
  ⟨fun i => (h.flick i).split (k.flick i) _, fun c d =>
    split_represents ha d (fun _ => h.rep c d) (fun _ => k.rep c d)⟩

lemma patching (h : Signal f₀ f) (k : Signal g₀ g) (ha : Represents a₀ a) (hb : Represents b₀ b) :
    Signal (fun i x t => patch (a₀ i) (b₀ i) t (f₀ i x t) (g₀ i x t))
      (fun x t => patch a b t (f x t) (g x t)) := by
  simp only [patch, ite_and, ← not_le, ite_not]
  exact (k.split h hb).split k ha

lemma clip (h : Signal f₀ f) (ha : Represents a₀ a) (hb : Represents b₀ b) :
    Signal (fun i x t => cut (a₀ i) (b₀ i) t (f₀ i x t))
      (fun x t => cut a b t (f x t)) :=
  h.patching zero ha hb

end

section

variable {f₀ g₀ : ℕ → Input → ℝ → ℝ} {f g : FrameRegistration.Input.X → Tm → 𝓡}

lemma one : Signal (fun _ _ _ => 1) (fun _ _ => (1 : 𝓡)) := const Represents.one

lemma mul (h : Signal f₀ f) (k : Signal g₀ g) :
    Signal (fun i x t => f₀ i x t * g₀ i x t) (fun x t => f x t * g x t) :=
  h.smul k

lemma sq (h : Signal f₀ f) :
    Signal (fun i x t => f₀ i x t ^ 2) (fun x t => f x t ^ 2) := by
  simpa only [pow_two] using h.mul h

lemma len (h : Signal f₀ f) :
    Signal (fun i x t => length (f₀ i x t)) (fun x t => length (f x t)) :=
  (one.add h).add h.sq

lemma len_inv (h : Signal f₀ f) :
    Signal (fun i x t => (length (f₀ i x t))⁻¹) (fun x t => (length (f x t))⁻¹) where
  flick i := (h.flick i).map ((show Continuous length by unfold length; fun_prop).inv₀
    fun r => ne_of_gt (lt_of_lt_of_le (by norm_num) (length_ge r)))
  rep hx ht := (h.len.rep hx ht).inv (ne_of_gt (lt_of_lt_of_le (by norm_num) (length_ge _)))

lemma timing (h : Signal f₀ f) :
    Signal (fun i x t => period (f₀ i x t)) (fun x t => period (f x t)) :=
  h.map (fun _ => period) period
    (fun _ => Continuous.inv₀ (by fun_prop) (by intro; positivity))
    fun r => ((Represents.one.add r).max
      (Represents.one.div
        (by simpa using Represents.natCast (𝕜 := ℝ) 2) (by norm_num))).inv (by positivity)

lemma ramp (h : Signal f₀ f) {a w : 𝓡} {a₀ w₀}
    (ha : Represents a₀ a) (hw : Represents w₀ w) (p : w ≠ 0) :
    Signal (fun i x t => (cramp.raw (a₀ i) (w₀ i) (f₀ i x t), rise' (a₀ i) (w₀ i) (f₀ i x t)))
      (fun x t => (cramp a w (f x t), Ramp.rise' a w (f x t))) :=
  h.map (fun i r => (cramp.raw (a₀ i) (w₀ i) r, rise' (a₀ i) (w₀ i) r))
    (fun r => (cramp a w r, Ramp.rise' a w r))
    (fun _ => (cramp.raw_smooth ..).continuous.prodMk (rise'_continuous ..))
    fun r =>
      let h := cramp.sm ha hw p
      (h.repOn trivial r).prod ((h.cd uniqueDiffOn_univ Represents.one).repOn trivial r)

lemma blending {p₀ v₀} {p : FrameRegistration.Input.X → Tm → Sim 𝓡}
    {v : FrameRegistration.Input.X → Tm → AsymptoticVector3}
    (h : Signal f₀ f) (k : Signal g₀ g) (a : Signal p₀ p) (b : Signal v₀ v) :
    Signal (fun i x t => blend (f₀ i x t) (g₀ i x t) (p₀ i x t) (v₀ i x t))
      (fun x t => blend (f x t) (g x t) (p x t) (v x t)) := by
  have o : Signal (fun _ _ _ => origin) (fun _ _ => (origin : Sim 𝓡)) :=
    zero.pair (one.pair zero)
  exact (o.add (h.smul (a.sub o))).pair
    ((k.smul (a.sub o)).add (zero.pair (zero.pair (h.smul b))))

end

open scoped Matrix Matrix.Norms.Operator

lemma turn {p₀ v₀} {p v : FrameRegistration.Input.X → Tm → AsymptoticVector3}
    (h : Signal p₀ p) (k : Signal v₀ v) :
    Signal (fun i x t => cay (p₀ i x t) *ᵥ v₀ i x t) (fun x t => cay (p x t) *ᵥ v x t) :=
  (h.pair k).map (fun _ z => cay z.1 *ᵥ z.2) (fun z => cay z.1 *ᵥ z.2)
    (fun _ => ((contDiff_cay (n := 0)).continuous.comp continuous_fst).matrix_mulVec continuous_snd)
    fun r => (represents_cay r.fst).mulVec r.snd

variable {j₀ : ℕ → Input → ℝ → HighJet} {j : FrameRegistration.Input.X → Tm → FieldsAt}

lemma narrow [HarmColShift] (h : Signal j₀ j) :
    Signal (fun i x t => resize i (j₀ i x t)) (fun x t => FrameRegistration.resize (j x t)) :=
  h.map (fun i => resize i) FrameRegistration.resize
    (fun i => (resize i).continuous) represents_resize

lemma face [HarmColShift] [HarmColAlgebra] {p₀} {p : FrameRegistration.Input.X → Tm → FrameAt 𝓡}
    (h : Signal p₀ p) (k : Signal j₀ j) :
    Signal (fun i x t => reorient (rc i)⁻¹ (p₀ i x t) (j₀ i x t))
      (fun x t => FrameRegistration.reorient HarmonicTransfer.Rc⁻¹ (p x t) (j x t)) :=
  (h.pair k).map (fun i => Function.uncurry (reorient (rc i)⁻¹))
    (Function.uncurry (FrameRegistration.reorient HarmonicTransfer.Rc⁻¹))
      (fun _ => continuous_reorient _)
    fun r => represents_reorient
      ((represents_cpowN HarmonicTransfer.Ex.Rc).inv (cpowN_pos _).ne') r.fst r.snd

end Signal

lemma signal_extra :
    Signal (fun _ x t => (x.2.2.2.1, x.2.2.2.2 t)) (fun x t => (x.2.2.2.1, x.2.2.2.2 t)) where
  rep hx ht := hx.snd.snd.snd.fst.prod (Rep.atCad hx.snd.snd.snd.snd ht)
  flick i := by
    have he (x) (hx : x ∈ (checks i).small) (t) : (x.2.2.2.1, x.2.2.2.2 t) = 0 := by
      rw [hx.1]
      rfl
    exact .exactOn (fun x => (IsCad.const _).prod x.2.2.2.2.isCad)
      ⟨_, isCompact_singleton, fun x hx t => he x hx t⟩ ∅
      (fun x hx _ _ _ _ => (he x hx _).trans (he x hx _).symm)

variable [Score] [Registry] [Beacon] [Anchor] [Registry.Law]
  [HarmColShift] [HarmColAlgebra]
  {s : ∀ i, Radio i}

open Sample Signal

local notation "tracks " f:max =>
  Signal (fun i x t => f (snap (s i) x t)) (fun x t => f (shoot x t))

theorem gear_signal (hs : Tunable s) :
    Signal (fun i x t => (snap (s i) x t).gear (cargo i x t))
      (fun x t => (shoot x t).gear (foreign x t)) := by
  have stage : tracks age := ⟨fun _ => flick_dial, fun _ => dial_represents⟩
  have beat : tracks θ :=
    ⟨fun i => (s i).flick_receive.fst, fun h _ => (hs.faithful h.fst).1⟩
  have pace : tracks Sample.rush :=
    ⟨fun _ => flick_surge, fun h t => represents_cut t issue_mark mark_last
      (Rep.atCad h.snd.fst (mark_up t))⟩
  have slow : tracks Sample.lag := ⟨fun _ => flick_delay, fun h => delay_represents h.snd.fst⟩

  -- clock and slotting
  have lam := beat.fst.fst
  have l : tracks Sample.l := lam.len
  have r := stage.ramp (a := 0.126) (w := 0.002)
    (Represents.ofScientific ..) (Represents.ofScientific ..) (by norm_num)
  have gain := l.sq.sub Signal.one
  have q : tracks Sample.q := (gain.mul stage).add beat.fst.snd
  have span : tracks Sample.warp := (r.fst.mul q).add (l.sq.mul slow)
  have rate : tracks Sample.excess :=
    ((r.fst.mul gain).add (r.snd.mul q)).add (l.sq.mul pace)

  have base : tracks H :=
    ⟨fun _ => flick_external (Score.rawH _).isCad, fun _ => Rep.atCad (represents_reprSeq _)⟩
  have base' : tracks H' :=
    ⟨fun _ => flick_external (Score.rawH' _).isCad, fun _ => Rep.atCad (represents_reprSeq _)⟩
  have input : tracks k := ⟨fun _ => flick_k, fun h => Rep.atCad h.fst⟩
  have reg : tracks Sample.regular := (base.add input).add (span.smul base')
  have slot : tracks slotting := (reg.pair (rate.pair span)).clip dawn_mark mark_last

  -- translations and frames
  have x : tracks TF := ⟨fun i => (s i).flick_place.cut,
    fun h t => represents_on t mark mark_last ((hs.faithful h.fst).2.2 t)⟩
  have x' : tracks TF' := ⟨fun i => (s i).flick_slide.cut,
    fun h t => represents_on t mark mark_last ((hs.faithful h.fst).2.1 t)⟩
  have w : tracks Z :=
    ⟨fun _ => flick_walk.cut, fun _ t => represents_on t mark mark_last (matches_walk t)⟩
  have w' : tracks Z' :=
    ⟨fun _ => flick_walkRate.cut, fun _ t => represents_on t mark mark_last (matches_walkRate t)⟩
  have spin := beat.snd.fst.snd
  have σ := beat.snd.fst.fst
  have late : tracks after := signal_extra.fst.split zero mark
  have jump : tracks similarity := σ.add late
  have z : tracks Sample.z := jump.smul w
  have z' : tracks Sample.z' := jump.smul w'
  have F : tracks Sample.F :=
    spin.pair (l.pair (x.pair ((lam.len_inv.sq.mul pace.timing).smul x')))
  have M : tracks Sample.M :=
    jump.len.pair (z.pair (pace.timing.smul z'))
  have drift : tracks Sample.drift := Signal.const represents_boost.neg
  have C : tracks Cpos := ((stage.sub Signal.one).add slow).smul drift

  -- field feeds
  have phi : tracks φ :=
    ⟨fun _ => flick_external (reprSeq Tests.φ _).isCad, fun _ => Rep.atCad (represents_reprSeq _)⟩
  have spec : tracks specimen :=
    ⟨fun _ => flick_external (reprSeq Registry.specimen _).isCad,
      fun _ => Rep.atCad (represents_reprSeq _)⟩
  have vel : tracks Sample.current := l.smul (F.face reg)
  have wide : tracks Sample.wide :=
    (jump.len_inv.smul ((zero.pair M).face vel)).add ((phi.mul late).smul spec)
  have narrow : tracks Sample.narrow := wide.narrow.add (signal_extra.snd.clip mark mark_right)
  have ship : Signal (fun i => cargo i) foreign :=
    ⟨fun _ => flick_cargo, fun h t => represents_cut t issue_mark mark_last
      ((Rep.atCad (represents_reprSeq _) (mark_up t)).add (Rep.atCad h.snd.snd.fst (mark_up t)))⟩
  have post := σ.add signal_extra.fst

  -- notes
  have one : tracks Sample.one := Signal.one.clip dawn_mark mark_last
  have record : tracks Sample.note :=
    ((vel.pair F).patching (zero.pair (zero.pair (one.pair zero))) mark mark_last).pair
      ((M.patching (one.pair zero) mark mark_last).pair ((C.pair drift).clip issue_mark mark_last))

  -- travel
  have P : tracks Sample.P :=
    spin.pair ((l.mul jump.len).pair (x.add (l.smul (spin.turn z))))
  have P' : tracks Pvel := x'.add (l.smul (spin.turn z'))
  have a := stage.ramp (a := 0.129) (w := 0.001)
    (Represents.ofScientific ..) (Represents.ofScientific ..) (by norm_num)
  have b := stage.ramp (a := 0.35) (w := 0.05) (Represents.ofScientific ..)
    (Represents.ofScientific ..) (by norm_num)
  have land : tracks landing := a.fst.blending a.snd P P'
  have pass : tracks Sample.side := b.fst.blending b.snd (spin.pair (l.pair x)) x'
  have start : tracks Sample.home := zero.pair (one.pair zero)
  have trip : tracks Sample.travel :=
    (land.patching (start.pair zero) mark mark).pair
      ((pass.patching (start.pair zero) mark issue_mark).pair (P.patching start mark mark_last))

  refine (slot.pair ?_).pair (record.pair trip)
  exact ((narrow.clip mark mark_last).pair (wide.clip mark_right mark_last)).pair
    (((pace.clip issue_mark mark_last).pair (σ.len_inv.sq.pair post.len_inv.sq)).pair
      (((C.sub z).clip issue_mark mark_last).pair ((ship.clip issue_mark mark_last).pair post.len)))

set_option synthInstance.maxSize 2000
theorem transmit_signal (hs : Tunable s) :
    Signal (fun i => transmit (s i)) display where
  flick i := ((gear_signal hs).flick i).bundle
  rep hx ht := represents_bundle ht ((gear_signal hs).rep hx ht)

theorem transmit_packs (hs : Tunable s) (i x) :
    ∃ b, ∀ t, look b t = transmit (s i) x t := by
  refine packs _ (((transmit_signal hs).flick i).cad x) (fun _ _ => ?_)
  let σ := (s i).σ x.1
  let e := σ + x.2.2.2.1
  exact ⟨⟨Eq.refl (viscosity σ, viscosity e), Eq.refl (length e)⟩, Eq.refl (viscosity σ)⟩

end StableCascade.FrameRegistration.Raw

end

end OAI.MathematicalPhysics.NavierStokes
