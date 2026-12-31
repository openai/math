module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Amplify
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Model.Crossing

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp

set_option autoImplicit false

open Drive Cyl
open Red hiding T
open Solve Filter Topology
open scoped Accelerate FastAdditive FastGear

/-!
# A launch variation exciting angular response (V C7)

After fixing a smooth cutoff away from grazing rays, we can modulate the launch
on transverse-hit patches, paying just the Sobolev cost of the test mode composed
with a local diffeomorphism (passage to the horizon). Direct gas response
retains this modulation on the horizon. The modulation is the very functional
of the angular test that measures a ray's stress paired with that test, giving
a positive stress test.

* `ping` is p(T) p(target(test)) for an angular test (`Tone`: scalar and tangential
  parts, representing the two stress components). We use a nondegenerate
  Gram form (`energy`) on each section point. No need to explicitly invert:
  we can keep independent tests up to the final surjectivity step.
* `tag` a ray with its (masked) ping from the horizon crossing—unique
  for charged rays; see the `Crossing` file for the cutoff and hitting maps.
  Modulate the initial gas amplitude by this tag (`broadcast`).
* `reception`: the response reads back the tag wherever needed. Pairing
  the stress thus pays us the Gram form (`stress_energy`).
* `sounded`: strict positivity with cutoff threshold 0. Compactness gives
  quantitative positivity with a positive cutoff threshold to actually
  use for broadcast.

See `Amplify` for where this is going. We handle both horizons. The
positivity input is just some radiation at each point (`Model.lit`); charge
separates the two signals.
-/

namespace Model
open Function

variable (a : Model) {δ : ℝ} {s : Side} {n p : X 3} {z : RayPt}

def ping (s : Side) (n p : X 3) : X 4 →L[ℝ] ℝ :=
  let x := point s n
  let π := dot (a.cov x p)
  π (T s x) • π.comp (target s n)

def mask (δ : ℝ) (z : RayPt) :=
  expNegInvGlue (a.quality z - δ) / len z.2 ^ 2

lemma ping_eq (s n p v) :
    a.ping s n p v = (T s (point s n) ⬝ᵥ a.cov (point s n) p) *
      (target s n v ⬝ᵥ a.cov (point s n) p) := rfl

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {n p : E → X 3}

lemma sit_reg (cn : CAt a.q n x) (cp : CAt a.q p x) (hn : n x ≠ 0) (s : Side) :
    CAt a.q (fun y => (point s (n y), p y)) x :=
  (((event_reg s hn).lower le_top).comp x cn).prodMk cp

lemma ping_reg (cn : CAt a.q n x) (cp : CAt a.q p x)
    (hn : n x ≠ 0) (hp : p x ≠ 0) (s : Side) :
    CAt a.q (fun y => a.ping s (n y) (p y)) x := by
  have sit := a.sit_reg cn cp hn s
  have π := dot.contDiff.contDiffAt.comp x ((a.cov_reg (z := (point s (n x), p x))
    ⟨event_ne_zero s Drive.round _, hp⟩).comp x sit)
  have t : CAt a.q (fun y => T s (point s (n y))) x :=
    (contDiffAt_const (c := s.sign)).smul sit.fst
  have u := ((target_reg s hn).lower le_top).comp x cn
  exact (π.clm_apply t).smul (π.clm_comp u)

end

lemma mask_reg {k} (hz : z ∈ rays) : CAt a.q (uncurry a.mask) (k, z) := by
  have q := (a.quality_reg hz).comp (f := Prod.snd) (k, z) contDiffAt_snd
  have m := expNegInvGlue.contDiff.contDiffAt.comp (k, z) (q.sub contDiffAt_fst)
  exact m.div (((contDiffAt_len hz.2).comp (f := fun t => t.2.2) (k, z) contDiffAt_snd.snd).pow 2)
    (pow_ne_zero _ (len_ne_zero.mpr hz.2))

/-! ### Tag a ray by a masked echo of the ping at its crossing. -/

def mic (δ : ℝ) (s : Side) (z : RayPt) :=
  a.mask δ z • a.ping s (ang z.1.tail) z.2

def tagAt (δ : ℝ) (s : Side) (z : RayPt) : Response →ₗ[ℝ] ℝ where
  toFun w := a.mic δ s z (w s (ang z.1.tail))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma tagAt_scale {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (δ s) :
    a.tagAt δ s (scale b c z) = a.tagAt δ s z := by
  have e := a.cov_scale (point s (ang z.1.tail)) z.2 one_pos hc
  rw [one_smul] at e
  ext w
  simp only [tagAt, LinearMap.coe_mk, AddHom.coe_mk, mic, mask, a.quality_scale hb hc,
    smul_apply, ping_eq]
  simp only [scale, X.tail_smul, ang_smul hb, e, dotProduct_smul, smul_eq_mul,
    len_smul, abs_of_pos hc]
  field_simp (disch := exact hc.ne')

open Classical in
def tag (δ : ℝ) (z : RayPt) : Response →ₗ[ℝ] ℝ :=
  if h : a.Hits z then
    a.tagAt δ h.choose (a.run h.choose_spec.choose z)
  else 0

lemma tag_hit {t} (h : a.Crossing z s t) (δ) :
    a.tag δ z = a.tagAt δ s (a.run t z) := by
  rw [tag, dite_eq_left h.hits]
  obtain ⟨e, f⟩ := h.unique h.hits.choose_spec.choose_spec
  exact congrArg₂ (fun s t => a.tagAt δ s (a.run t z)) e.symm f.symm

lemma tag_scale {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (δ) :
    a.tag δ (scale b c z) = a.tag δ z := by
  by_cases k : a.Hits z
  · obtain ⟨s, t, h⟩ := k
    rw [a.tag_hit (h.scale_crossing hb hc), a.tag_hit h, a.scale_run hb hc h.mem]
    exact a.tagAt_scale hb hc δ s
  · simp [tag, a.hits_scale hb hc, k]

lemma tagAt_zero (l : a.quality z ≤ δ) (s) : a.tagAt δ s z = 0 := by
  ext w; simp [tagAt, mic, mask, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr l)]

variable {d : Deck}

lemma tag_miss (hd : start d ∈ rays) (pos : 0 < δ) (k : ¬ a.Hits (start d)) :
    ∀ᶠ y in 𝓝 d, a.tag δ (start y) = 0 := by
  have v (s) := (start_reg 0 d).continuousAt.eventually (a.miss_side pos s hd k)
  filter_upwards [v .inner, v .outer] with y i o
  by_cases h : a.Hits (start y)
  · obtain ⟨s, t, h⟩ := h
    rw [a.tag_hit h]
    apply a.tagAt_zero
    cases s
    · exact (i t rfl h).le
    · exact (o t rfl h).le
  · simp [tag, h]

lemma mic_reg (m : z ∈ rays) (e : z.1.tail ≠ 0) (δ s) : CAt a.q (a.mic δ s) z := by
  have c : CAt a.q (fun z => ang z.1.tail) z := by unfold CAt; fun_prop
  have b := (a.mask_reg (k := δ) m).comp z
    ((contDiffAt_const (c := δ)).prodMk contDiffAt_id)
  exact b.smul (a.ping_reg c contDiffAt_snd (ne_zero_of_mem_shell (ang_mem e)) m.2 s)

/-- Near a crossing, at launch, read the tag from the tone using
the hit map and a smooth coefficient. -/
lemma receives {p q} (h : Passage a s d p q) (δ) :
    ∃ b : Deck → X 4 →L[ℝ] ℝ, CAt a.q b (p d) ∧ (p d).1 ≠ 0 ∧
      ∀ᶠ y in 𝓝 d, ∀ w, Tone w →
        a.tag δ (start y) w = b (p y) (w s (p y).1) := by
  obtain ⟨t, g, e⟩ := h.walks.self_of_nhds
  refine ⟨a.mic δ s ∘ endpt s, ?_, e.symm ▸ g.tail, ?_⟩
  · rw [e]
    apply ContDiffAt.comp _ _ (end_reg g.tail _ _)
    rw [drop_end g.zero]
    exact a.mic_reg (a.runs g.mem t) g.tail _ _
  · filter_upwards [h.walks] with y hy w hw
    obtain ⟨t, k, u⟩ := hy
    rw [a.tag_hit k, u, comp_apply, drop_end k.zero]
    simp [tagAt, drop, (hw.field s).radial]

variable {w : Response}

lemma tag_reg (hd : start d ∈ rays) (pos : 0 < δ) (hw : Tone w) :
    CAt a.q (fun y => a.tag δ (start y) w) d := by
  by_cases k : a.Hits (start d)
  · obtain ⟨s, t, g⟩ := k
    obtain ⟨p, q, h⟩ := g.passage
    obtain ⟨μ, reg, n, e⟩ := a.receives h δ
    have rc := reg.comp d h.reg
    have rw' := ((hw.reg s _ n).lower le_top).comp d h.reg.fst
    exact (rc.clm_apply rw').congr_of_eventuallyEq (e.mono fun _ f => f _ hw)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [a.tag_miss hd pos k] with _ e; simp [e]

lemma tag_cost (hd : start d ∈ rays) (pos : 0 < δ) {m : ℕ} (hm : m ≤ a.q)
    {w : ℋ Response} (hw : Ev (Tone w)) {r : ℋ ℝ}
    (l : ∀ s x, x ≠ 0 → LSqJet m (w s) x r) :
    LSqJet m (fun y => a.tag δ (start y) w) d r := by
  have room : (m : ℕ∞) ≤ a.q := by exact_mod_cast hm
  by_cases k : a.Hits (start d)
  · obtain ⟨s, t, g⟩ := k
    obtain ⟨p, q, h⟩ := g.passage
    obtain ⟨μ, reg, n, e⟩ := a.receives h δ
    have f := (l s _ n).pull (p := Prod.fst) (x := p d) contDiffAt_fst reprobe_fst
    have v := f.post (reg.lower room)
    apply (v.pull (p := p) (x := d) (h.reg.lower room)
      (reprobe_chart p q rfl (h.reg.lower a.room_one) (h.inv.lower a.room_one)
        h.left)).congr
    intro y c
    evt [c.eventually e, hw] with e t
    exact (e w t).symm
  · apply LSqJet.zero.congr
    intro y c
    evt [c.eventually (a.tag_miss hd pos k)] with e; simp [e]

def broadcast (δ : ℝ) : Response →ₗ[ℝ] GasDir where
  toFun w x p := a.u.β x p * a.tag δ (start (x, p)) w
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp; ring

lemma tag_resize (δ x p) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    a.tag δ (start (b • x, c • p)) = a.tag δ (start (x, p)) := by
  rw [← a.tag_scale hb hc (z := start (x, p)) δ]
  have : scale b c (start (x, p)) = start (b • x, c • p) := by
    simp [start, scale, ← X.cons_smul]
  rw [this]

lemma css_broadcast (δ w) : Gear.CSS (a.broadcast δ w) := by
  intro b hb
  ext x p
  have e := a.tag_resize δ x p hb one_pos
  rw [one_smul] at e
  exact congrArg₂ _ (congrFun (congrFun (a.seed.css.fst.snd.fst b hb) x) p)
    (congrArg (· w) e)

lemma βrep : RepGas 2 a.u.β := a.reg.fst.snd.fst.1

lemma rep_broadcast (δ w) : RepGas 2 (a.broadcast δ w) where
  zeroX p := by simp [broadcast, a.βrep.zeroX]
  zeroP x := by simp [broadcast, a.βrep.zeroP]
  hom x p c hc := by
    have e := a.tag_resize δ x p one_pos hc
    rw [one_smul] at e
    simp [broadcast, a.βrep.hom _ _ _ hc, e, mul_assoc]

lemma βreg : Glaze a.q a.u.β :=
  thaws_const.mp a.reg.fst.snd.fst.freeze.dir

lemma reg_broadcast (pos : 0 < δ) (hw : Tone w) : Gear.C a.q (a.broadcast δ w) := by
  have g : Glaze a.q (a.broadcast δ w) := by
    intro x p nx np
    exact (a.βreg x p nx np).mul (a.tag_reg (d := (x, p)) (start_mem nx np) pos hw)
  have r := a.rep_broadcast δ w
  exact ⟨r, (r.glaze.mp g).2⟩

lemma has_broadcast (pos : 0 < δ) (hw : Tone w) : Gear.Has 1 a.q (a.broadcast δ w) :=
  (a.reg_broadcast pos hw).has (a.css_broadcast δ w).periodic

lemma waves (pos : 0 < δ) (hw : Tone w) : a.Direct (a.broadcast δ w) :=
  a.direct (a.has_broadcast pos hw) (a.css_broadcast _ _)

lemma cost_broadcast (pos : 0 < δ) {m : ℕ} (hm : m ≤ a.q)
    {w : ℋ Response} (hw : Ev (Tone w)) {r : ℋ ℝ} (nn : Ev (0 ≤ r))
    (l : ∀ s x, x ≠ 0 → LSqJet m (w s) x r) :
    Gear.O 1 m (a.broadcast δ w) r := by
  have room : (m : ℕ∞) ≤ a.q := by exact_mod_cast hm
  exact Parcel.launch_bound (hw.mono fun t =>
    ⟨(a.reg_broadcast pos t).lower room, a.css_broadcast _ _⟩)
    (fun x p nx np => (a.tag_cost (d := (x, p)) (start_mem nx np) pos hm hw l).smul
      ((a.βreg x p nx np).lower room)) nn

lemma cost_zero (pos : 0 < δ) {w : ℋ Response} (h : Ev (Tone w ∧ power w ≤ 1)) :
    Gear.O 1 0 (a.broadcast δ w) 1 := by
  simpa only [Nat.cast_zero] using
    a.cost_broadcast pos (Nat.zero_le _) (Ev.and_iff.mp h).1 (Ev.all zero_le_one) (tone_base h)

lemma cost_two (pos : 0 < δ) {w : ℋ Response} {m : ℋ ℕ} (h : High m w) :
    Gear.O 1 2 (a.broadcast δ w) ((m:ℝ)^2) := by
  suffices Gear.O 1 (↑(2 : ℕ)) (a.broadcast δ w) ((m:ℝ)^2) by norm_num at this; exact this
  refine a.cost_broadcast pos (le_trans (by decide) a.large) h.tone
    (by evt []; positivity) (fun s x hx => ?_)
  simpa only [mul_one] using
    Pitch.bound 2 (h.pure.mono fun e => e s) (h.high 1) (tone_cost (high_unit h) s) hx

/-! ### Transport

At launch the direct response is twice the brightness times the tag.
-/

def reply (δ : ℝ) (w : Response) := a.response (a.broadcast δ w)

lemma at_start (pos : 0 < δ) (hw : Tone w) (hz : z.1 0 = 0) :
    a.reply δ w z.1 z.2 = 2 * a.u.b z.1 z.2 * a.tag δ z w := by
  rw [← start_drop hz]
  change initial (a.reply δ w) _ _ = 2 * initial a.u.b _ _ * _
  rw [reply, (a.waves pos hw).launch, a.launch]
  simp [broadcast, mul_assoc, start]

lemma reception (pos : 0 < δ) (hw : Tone w) (hz : z ∈ rays)
    (h : gap s z.1 = 0) (hq : a.charge z ≠ 0) :
    a.reply δ w z.1 z.2 = 2 * a.u.b z.1 z.2 * a.tagAt δ s z w := by
  have d := a.waves pos hw
  by_cases deck : ∃ t, (a.run t z).1 0 = 0
  case neg =>
    have b : a.u.b z.1 z.2 = 0 :=
      by_contra fun n => deck (a.room.reaches a.large a.gas a.flowZero _ _ n)
    have r : a.reply δ w z.1 z.2 = 0 :=
      by_contra fun n => deck (a.room.reaches a.large d.gas d.wind _ _ n)
    simp [b, r]
  obtain ⟨t, i⟩ := deck
  let y := a.run t z
  have m := a.runs hz t
  have k : a.Crossing y s (-t) :=
    ⟨m, (a.conserves hz t).trans_ne hq, by rw [a.undo hz]; exact h⟩
  let r := (len y.1/len z.1)^2
  have f : a.reply δ w y.1 y.2 = r * a.reply δ w z.1 z.2 :=
    a.wild.gas_flow d.gas d.wind hz t
  have g : a.u.b y.1 y.2 = r * a.u.b z.1 z.2 :=
    a.wild.gas_flow a.gas a.flowZero hz t
  have rp : 0 < r := pow_pos (div_pos (len_pos.mpr m.1) (len_pos.mpr hz.1)) _
  apply mul_left_cancel₀ rp.ne'
  rw [← f, a.at_start pos hw (z := y) i, g, a.tag_hit k, a.undo hz]
  ring

/-! ### Pointwise power transfer

At each horizon point, the stress test integrates ping² times
nonnegative weights. In particular the formula is pointwise in the
angular test.
-/

open MeasureTheory Red.Angular

def intensity (δ : ℝ) (s : Side) (n : X 3) (v : X 4) (p : X 3) :=
  let x := point s n
  a.factor x * Red.shell p * a.clock x p * (2 * a.u.b x p) *
    a.mask δ (x, p) * (a.ping s n p v)^2
def energy (δ : ℝ) (s : Side) (n : X 3) (v : X 4) :=
  ∫ p in belt, a.intensity δ s n v p

lemma stress_energy (pos : 0 < δ) (hw : Tone w) (hn : n ∈ StableAttractors.shell 3) (s) :
    read w (lower a.u.g (a.stress (a.broadcast δ w))) s n =
      a.energy δ s n (w s n) := by
  have g : Gas 4 (a.reply δ w) := (a.waves pos hw).gas
  rw [(a.waves pos hw).stress]
  unfold read
  change (lower _ (mom _ (a.reply δ w)) _).bil _ _ = _
  rw [a.moment (x := point s n) (event_ne_zero s Drive.round n) g]
  refine setIntegral_congr_fun Angular.compact.measurableSet (fun p hp => ?_)
  unfold intensity
  dsimp only
  rw [ping_eq]
  by_cases h : a.charge (point s n, p) = 0
  · simp [a.signed_charge, h]
  · have e : ang (point s n).tail = n := by
      simp [point, event, Drive.round, ang_smul (by norm_num : (0:ℝ)<0.25), ang_of_mem hn]
    have r := a.reception pos hw (z := (point s n, p))
      ⟨event_ne_zero s Drive.round n, Angular.ne_zero hp⟩
      (gap_point s (ne_zero_of_mem_shell hn)) h
    dsimp only at r
    rw [r]
    simp only [tagAt, LinearMap.coe_mk, AddHom.coe_mk, mic, e, smul_apply, smul_eq_mul, ping_eq]
    ring

lemma intensity_nonneg (δ s n v) (hp : p ≠ 0) :
    0 ≤ a.intensity δ s n v p := by
  have ne : point s n ≠ 0 := event_ne_zero s Drive.round n
  have b := a.room.gas_nonneg a.large a.gas a.flowZero
    (fun x p => by rw [a.launch]; exact mul_self_nonneg _) (point s n) p
  have f := a.factor_pos ne
  have c := a.clock_pos ne hp
  have m : 0 ≤ a.mask δ (point s n, p) := div_nonneg (expNegInvGlue.nonneg _) (sq_nonneg _)
  unfold intensity Red.shell; dsimp only
  positivity

abbrev Listen := ℝ × X 3 × X 4

def waveshape (s : Side) (z : Listen × X 3) :=
  a.intensity z.1.1 s z.1.2.1 z.1.2.2 z.2

lemma waveshape_reg (s) {z : Listen × X 3} (hn : z.1.2.1 ≠ 0) (hp : z.2 ≠ 0) :
    CAt a.q (a.waveshape s) z := by
  have cn : CAt a.q (fun z : Listen × X 3 => z.1.2.1) z := contDiffAt_fst.snd.fst
  have cp : CAt a.q Prod.snd z := contDiffAt_snd
  have v : CAt a.q (fun z : Listen × X 3 => z.1.2.2) z := contDiffAt_fst.snd.snd
  have sit := a.sit_reg cn cp hn s
  have ne : point s z.1.2.1 ≠ 0 := event_ne_zero _ Drive.round _
  have m : (point s z.1.2.1, z.2) ∈ rays := ⟨ne, hp⟩
  have f := (a.factor_reg ne).comp z sit.fst
  have g := ((Angular.shell_reg z.2).lower le_top).comp z cp
  have c := (a.clock_reg m).comp z sit
  have b := (contDiffAt_const (c := (2:ℝ))).mul ((a.breg m).comp z sit)
  have p := (a.ping_reg cn cp hn hp s).clm_apply v
  have e := (a.mask_reg (k := z.1.1) m).comp z (contDiffAt_fst.fst.prodMk sit)
  have w := (((((f.mul g).mul c).mul b).mul e).mul (p.pow 2))
  exact w

lemma energy_cont (s) {z : Listen} (hn : z.2.1 ≠ 0) :
    ContinuousAt (fun z => a.energy z.1 s z.2.1 z.2.2) z := by
  have : IsFiniteMeasure (volume.restrict belt) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Angular.compact.measure_lt_top⟩
  have h := intJet_compact_param (x := z) (f := Function.curry (a.waveshape s))
    (μ := volume.restrict belt) measurable_id.aemeasurable Angular.compact
    (ae_restrict_mem Angular.compact.measurableSet)
    (fun _ hp => a.waveshape_reg s hn (Angular.ne_zero hp))
  exact h.reg.continuousAt

lemma energy_smul (δ s n v) (b : ℝ) :
    a.energy δ s n (b • v) = b^2 * a.energy δ s n v := by
  rw [energy, energy, ← integral_const_mul]
  congr 1; ext p
  simp only [intensity, map_smul, smul_eq_mul]
  ring

lemma energy_pos (δ s v) (hn : n ≠ 0) (h : 0 < a.intensity δ s n v p) :
    0 < a.energy δ s n v := by
  have c q (hq : q ∈ belt) : ContinuousAt (a.intensity δ s n v) q := by
    have w := (a.waveshape_reg s (z := ((δ, n, v), q)) hn (Angular.ne_zero hq)).continuousAt
      |>.comp (f := Prod.mk (δ, n, v)) (x := q) (by fun_prop)
    exact w
  have mem q (ne : a.intensity δ s n v q ≠ 0) : q ∈ belt :=
    by_contra fun l => ne (by simp [intensity, Angular.shell_zero l])
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem Angular.compact.measurableSet).mono
      fun _ h => a.intensity_nonneg _ _ _ _ (Angular.ne_zero h))
    (ContinuousOn.integrableOn_compact Angular.compact
      (fun q h => (c q h).continuousWithinAt))).2
  exact volume.measure_pos_of_mem_nhds
    (((c p (mem p h.ne')).eventually_ne h.ne').mono fun q n => ⟨n, mem q n⟩)

/-! ### Strict positivity for tangent signals -/

lemma lit_shell (s) (hn : n ∈ StableAttractors.shell 3) :
    ∃ p, p ≠ 0 ∧ 0 < a.u.b (point s n) p ∧ 0 < Red.shell p := by
  obtain ⟨p, hp, h⟩ := a.lit s n hn
  obtain ⟨r, g, e⟩ := Red.exists_window
  have rp : 0 < r := by linarith
  refine ⟨_, smul_ne_zero rp.ne' (ne_zero_of_mem_shell hp), ?_, ?_⟩
  · rw [a.gas.hom _ _ _ rp]
    exact mul_pos (by positivity) h
  · rw [Red.shell, len_smul, abs_of_pos rp, show len p = 1 from hp, mul_one]
    exact sq_pos_of_ne_zero e

/-- Moment nondegeneracy: the momenta on any open band don't
lie in a union of two hyperplanes. -/
lemma audible {x : X 4} (hx : x ≠ 0) {u v : X 4} (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : p ≠ 0) :
    ∃ᶠ q in 𝓝 p, u ⬝ᵥ a.cov x q ≠ 0 ∧ v ⬝ᵥ a.cov x q ≠ 0 := by
  by_contra! h
  apply hu
  apply Ray.dot_momenta (by decide) (a.temp _ hx) hp
  filter_upwards [h.eventually_nhds, eventually_ne_nhds hp] with q h nq
  rw [dotProduct_comm]
  change u ⬝ᵥ a.cov x q = 0
  by_contra ne
  apply hv
  apply Ray.dot_momenta (by decide) (a.temp _ hx) nq
  have c : ContinuousAt (a.cov x) q := by
    have w := (a.cov_reg (z := (x, q)) ⟨hx, nq⟩).continuousAt.comp
      (f := Prod.mk x) (x := q) (by fun_prop)
    exact w
  have f : ContinuousAt (fun p => u ⬝ᵥ a.cov x p) q := by fun_prop
  filter_upwards [h, f.eventually_ne ne] with r h n
  rw [dotProduct_comm]
  exact h n

lemma sounded (s) (hn : n ∈ StableAttractors.shell 3) {v : X 4}
    (tan : n ⬝ᵥ v.tail = 0) (hv : v ≠ 0) :
    0 < a.energy 0 s n v := by
  have ne : point s n ≠ 0 := event_ne_zero _ Drive.round _
  obtain ⟨p, hp, b, l⟩ := a.lit_shell s hn
  have h := a.audible ne (t_ne s ne) (target_ne s hn tan hv) hp
  have k : ContinuousAt (a.u.b (point s n)) p := by
    have w := (a.breg (z := (point s n, p)) ⟨ne, hp⟩).continuousAt.comp
      (f := Prod.mk (point s n)) (x := p) (by fun_prop)
    exact w
  obtain ⟨q, ⟨u, y⟩, nq, bq, lq⟩ := (h.and_eventually ((eventually_ne_nhds hp).and
    ((k.eventually (lt_mem_nhds b)).and
      (Angular.shell_cont.continuousAt.eventually (lt_mem_nhds l))))).exists
  apply a.energy_pos (p := q) _ _ _ (ne_zero_of_mem_shell hn)
  simp only [intensity, ping_eq]
  refine mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (a.factor_pos ne) lq)
    (a.clock_pos ne nq)) (mul_pos (by norm_num) bq)) ?_)
      (sq_pos_of_ne_zero (mul_ne_zero u y))
  rw [mask, sub_zero]
  rw [a.signed_charge] at u
  exact div_pos (expNegInvGlue.pos_of_pos ((a.quality_pos ⟨ne, nq⟩).mpr
    ⟨right_ne_zero_of_mul u, bq⟩)) (pow_pos (len_pos.mpr nq) _)

lemma uniform_lower (s : Side) :
    ∀ᶠ δ in 𝓝 0, ∀ n ∈ StableAttractors.shell 3, ∀ v ∈ StableAttractors.shell 4,
      n ⬝ᵥ v.tail = 0 → δ ≤ a.energy δ s n v := by
  apply eventually_all_compact (isCompact_shell 3)
  intro n hn
  apply eventually_all_compact (isCompact_shell 4)
  intro v hv
  by_cases tan : n ⬝ᵥ v.tail = 0
  · have e := (a.energy_cont s (z := (0, n, v)) (ne_zero_of_mem_shell hn)).comp
      (f := fun z => (z.1.1, z.1.2, z.2)) (x := ((0, n), v)) (by fun_prop)
    filter_upwards [continuousAt_fst.fst.eventually_lt e
      (a.sounded s hn tan (ne_zero_of_mem_shell hv))] with _ h _
    exact h.le
  · have g : ContinuousAt (fun z : (ℝ × X 3) × X 4 => z.1.2 ⬝ᵥ z.2.tail) ((0, n), v) := by
      fun_prop
    filter_upwards [g.eventually_ne tan] with _ e h
    exact (e h).elim

lemma strong_lower :
    ∃ δ > (0:ℝ), ∀ s, ∀ n ∈ StableAttractors.shell 3, ∀ v : X 4, n ⬝ᵥ v.tail = 0 →
      δ * len v ^ 2 ≤ a.energy δ s n v := by
  obtain ⟨δ, pos, i, o⟩ := ((frequently_gt_nhds 0).and_eventually
    ((a.uniform_lower .inner).and (a.uniform_lower .outer))).exists
  refine ⟨δ, pos, fun s n hn v tan => ?_⟩
  obtain rfl|ne := eq_or_ne v 0
  · simpa using (a.energy_smul δ s n 0 0).ge
  · have t : n ⬝ᵥ (ang v).tail = 0 := by simp [ang, dotProduct_smul, tan]
    have l : δ ≤ a.energy δ s n (ang v) := by
      cases s
      · exact i n hn _ (ang_mem ne) t
      · exact o n hn _ (ang_mem ne) t
    have h := mul_le_mul_of_nonneg_left l (sq_nonneg (len v))
    rw [← a.energy_smul, ang, smul_inv_smul₀ (len_pos.mpr ne).ne'] at h
    exact (mul_comm ..).trans_le h

end Model

open Model in
public theorem launch (a : Model) : ∃ L, Launch a L := by
  obtain ⟨δ, pos, h⟩ := a.strong_lower
  refine ⟨a.broadcast δ, fun w hw => ⟨a.css_broadcast _ _, a.has_broadcast pos hw⟩,
    ⟨δ, pos, ?_⟩, a.cost_zero pos, a.cost_two pos⟩
  intro w hw eq
  have c := (a.waves pos hw).hstress.c (n := 0) (by norm_num; linarith only [a.a_large])
  have p := a.low_spot (fun x nx => (c.2 x nx).continuousAt)
  apply (show δ = δ * power w by rw [eq, mul_one]).trans_le
  refine pairing_pos hw p (fun s n hn => ?_)
  rw [a.stress_energy pos hw hn]
  exact h s n hn _ ((hw.field s).tan n hn)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp
