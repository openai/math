module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.Mode


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell.Amplification

open Analysis.AsymptoticField Set
open scoped FastCol Estimates Costs

variable [Scale]

open scoped InputCosts

variable [p : Params]

namespace Input
variable (r : Input) (w : Span)

-- As in Rig (but of course no answer is needed to define these).
def bridge := gain • r.c.pair (r.mode false w.stop) (r.mode true w.stop)
def coeff (n : ℕ) (g : Cloth 𝓒) :=
  if n = 1 then
    intervalIntegral w.start w.stop (fun t => r.c.pair (r.mode false t) (g t)) / r.bridge w
  else 0
/-- Multiply back by gain to get the actual launch. -/
def seed (n g) := (-(gain * r.coeff w n g)) • r.mode true w.start
def answer (n g) := solve (r.probe n) w.start (r.seed w n g) g

end Input

def endpoint (w : Span) (i : Bool) := if i then w.start else w.stop

variable [Separated p] {w : Span} {r : Input}

namespace FullRun
variable (h : FullRun w r) {t : 𝓡}
include h

omit [Separated p] in
lemma endpoint_mem (i) : endpoint w i ∈ w.I := by
  cases i
  · exact h.span.stop
  · exact h.span.start

lemma early_rise (ht : t ≤ w.gate) : ‖rise r.x.time t‖ = 1 := by
  rw [r.pre (ht.trans h.span.cuts.1), norm_one]

lemma late_rise (ht : w.stop ≤ t) : ‖rise r.x.time t‖ = ‖gain‖ := by
  rw [r.post (h.span.cuts.2.trans ht)]

lemma ahead (i) {u} (hu : u ∈ uIcc (endpoint w i) t) : r.W i u ≤ r.W i t := by
  cases i
  · change u ∈ uIcc w.stop t at hu
    rw [r.minus, r.minus]
    trop [(monotone_norm_rise r.x.time).mapsTo_uIcc hu |>.1, h.late_rise le_rfl]
  · change u ∈ uIcc w.start t at hu
    rw [r.plus, r.plus]
    trop [(monotone_norm_rise r.x.time).mapsTo_uIcc hu |>.2, h.early_rise h.span.order]

lemma early_cost (ht : t ≤ w.gate) : r.b.T.cost w.start t = 1 := by
  rw [Tone.cost, r.boost, r.boost,
    h.early_rise (max_le h.span.order ht),
    h.early_rise ((min_le_right ..).trans ht), one_div, inv_one]

omit [Separated p] in
lemma first : w.start ∈ w.early := ⟨h.span.start, h.span.order⟩

lemma line : Line r.c (harmonic 1) w.I := h.main.line

lemma loop (i) (ht : t ∈ w.I) : Loop (r.mode i t) := (h.ray i).wrap.loop ht

lemma seed (n g) : Loop (r.seed w n g) := loop_scale (h.loop true h.span.start) _

lemma bridge : ‖r.bridge w‖ = ‖J r.x‖ := by
  rw [Input.bridge, norm_smul, h.cross h.span.stop]
  trop []

lemma bridge_ne : r.bridge w ≠ 0 :=
  norm_pos_iff.mp (h.bridge.symm ▸ h.jpos)

variable {g : Cloth 𝓒} {M : ℝ}

lemma flux (i) (hg : Wrap w.I g) (pg : Within w.I g M)
    {a C} (ha : a ∈ w.I) (ht : t ∈ w.I) (hw : ∀ u ∈ uIcc a t, r.W i u ≤ C) :
    ‖intervalIntegral a t (fun u => r.c.pair (r.mode i u) (g u))‖ ≤ cap 811.701 * M * C := by
  have sub := h.span.ord.uIcc_subset ha ht
  refine norm_intervalIntegral_le_short ((h.line.pair_ni (h.ray i).wrap hg).mono sub)
    (short_norm (h.span.short _ ha _ ht)) (fun u hu => ?_)
  apply (pair_le h.line.bed (h.loop i (sub hu)) (hg.loop (sub hu))
    h.pulse.norm_edge (h.global i (sub hu)) (pg _ (sub hu))).trans
  trop [within_nonneg pg ha, hw u hu]

lemma coeff_price (hg : Wrap w.I g) (pg : Within w.I g M) (n) :
    ‖r.coeff w n g‖ ≤ cap 811.702 * M := by
  have nn := within_nonneg pg h.span.start
  rw [Input.coeff]
  split
  · trop [h.flux false hg pg h.span.start h.span.stop (C := 1) (fun _ _ => by trop []),
      nn, h.bridge, h.cost.1]
  · trop [nn]

/-- Here we don't pay for gain, thanks to forward mode initial size. -/
lemma seed_price (hg : Wrap w.I g) (pg : Within w.I g M) (n y) :
    ‖r.seed w n g y‖ ≤ cap 811.703 * M := by
  rw [Input.seed, Pi.smul_apply]
  trop [within_nonneg pg h.span.start, h.coeff_price hg pg n,
    h.global true h.span.start y, r.plus w.start, h.early_rise h.span.order]

end FullRun

/-! ## Estimating the controlled solution -/

/-- Solution with our launch prescription. -/
structure Response (w : Span) (r : Input) (n : ℕ) (g v : Cloth 𝓒) : Prop
    extends FullRun w r where
  harmonic_pos : 1 ≤ n
  solution_ray : Ray r.c (harmonic n) 0 w.I g v
  launch : v w.start = r.seed w n g

variable
    {g v : Cloth 𝓒} {n : ℕ} {M : ℝ} {t : 𝓡}

lemma FullRun.response (h : FullRun w r) (hn : 1 ≤ n) (hg : Wrap w.I g) (hb : Bdd w.I g) :
    Response w r n g (r.answer w n g) := by
  obtain ⟨yr, e⟩ := (h.valid hn).solution (r.clear _) h.span.start (h.seed n g) hg hb
  exact ⟨h, hn, yr, e⟩

lemma Response.canonical (h : Response w r n g v) : EqOn (r.answer w n g) v w.I :=
  (h.valid h.harmonic_pos).eq_solve (r.clear _) h.span.start h.solution_ray h.launch

namespace Response

/-- Naive bound paying for gain. Enough before crossing or
on higher harmonics. -/
lemma direct (h : Response w r n g v) (pg : Within w.I g M) :
    Price (r.probe n) w.I w.start v (cap 811.704 * M) := by
  have nn := within_nonneg pg h.span.start
  intro t ht y
  exact ((h.valid h.harmonic_pos).plain_price (r.clear _) h.span.ord .rfl h.span.start
    h.solution_ray (G := cap 811.703 * M) (fun u hu y => by trop [pg u hu y, nn])
    (h.launch.symm ▸ h.seed_price h.solution_ray.source pg n) t ht y).trans (by trop [nn])

section
variable (h : Response w r 1 g v)
include h

/-- The discharge condition: exactly what we designed to
prevent exponential blow-up. -/
lemma discharge (i) :
    r.c.pair (r.mode i (endpoint w i)) (v (endpoint w i)) = 0 := by
  have initial j :
      r.c.pair (r.mode j w.start) (v w.start) =
        -(gain * r.coeff w 1 g) * r.c.pair (r.mode j w.start) (r.mode true w.start) := by
    rw [h.launch]
    exact pair_smul h.line.bed (h.loop j h.span.start) (h.loop true h.span.start) _
  cases i
  · change r.c.pair (r.mode false w.stop) (v w.stop) = 0
    rw [h.line.balance (h.ray false) h.solution_ray h.span.start h.span.stop, initial false,
      h.line.conserved (h.ray false) (h.ray true) h.span.stop h.span.start]
    rw [neg_mul, mul_comm _ (r.coeff w 1 g), mul_assoc]
    have b : gain * r.c.pair (r.mode false w.stop) (r.mode true w.stop) = r.bridge w := by
      rw [Input.bridge, Algebra.smul_def]
    rw [b, Input.coeff, ite_eq_left rfl, div_mul_cancel₀ _ h.bridge_ne, neg_add_cancel]
  · exact (initial true).trans (by rw [h.null _ h.span.start, mul_zero])

variable (pg : Within w.I g M)
include pg

/-- Thus both pairings are small relative to mode sizes. -/
lemma small_pair (i) (ht : t ∈ w.I) :
    ‖r.c.pair (r.mode i t) (v t)‖ ≤ cap 811.701 * M * r.W i t := by
  rw [h.line.balance (h.ray i) h.solution_ray (h.endpoint_mem i) ht,
    h.discharge, zero_add]
  exact h.flux i h.solution_ray.source pg (h.endpoint_mem i) ht (fun _ => h.ahead i)

lemma early_price (ht : t ∈ w.early) (y) :
    ‖v t y‖ ≤ cap 811.704 * M := by
  simpa only [h.early_cost ht.2, mul_one] using h.direct pg t ht.1 y

/-- Late, those two measurements pick up the projection. -/
lemma z_feedback (ht : t ∈ w.late) {B} (pv : ∀ y, ‖v t y‖ ≤ B) :
    ‖r.b.Z (v t)‖ ≤ max (cap 811.702 * M) ((cap 719)⁻¹ * B) := by
  have nn := within_nonneg pg ht.1
  refine (h.frame ht).test (by trop [nn, pv 0]) (fun i => ?_)
  trop [h.compare i ht (h.solution_ray.wrap.loop ht.1) pv, h.small_pair pg i ht.1,
    nn, pv 0, h.cost.1]

/-- Bootstrap the solution itself, closing as the measurement errors
are tiny enough. -/
lemma feedback_step {B} (pv : Within w.late v B) :
    Within w.late v (max (cap 811.72 * M) (ratio * B)) := by
  intro t ht y
  have nn := within_nonneg pg ht.1
  have nn' := within_nonneg pv ht
  rw [h.solution_ray.seg h.span.ord _ h.gate.1 t ht.1 y]
  have l := h.main.late_all
  have sub := l.ord.uIcc_subset h.gate ht
  refine um_add ((h.early_price pg (gate_early h.span.gate) y).trans (by trop [nn]))
    (norm_intervalIntegral_le_short ((h.line.rhsNI h.solution_ray.source h.solution_ray.wrap y).mono
      (sub.trans inter_subset_left)) (short_norm (l.short _ h.gate _ ht)) (fun u hu => ?_))
  unfold ratio
  change ‖r.b.c.drive r.b.q v u y + g u y‖ ≤ _
  trop [pg u (sub hu).1 y, l.drive_price (h.solution_ray.wrap.mono inter_subset_left)
      (sub hu) (pv u (sub hu)) y, h.z_feedback pg (sub hu) (pv u (sub hu)), nn, nn']

lemma resolved : Within w.late v (cap 811.72 * M) := by
  have nn := within_nonneg pg h.span.start
  have test : AbsorptionTest (Within w.late v) :=
    .all fun _ => .all fun _ => .bounds _
  exact test.absorb_max (by trop [nn]) ratio_ok.2
    ⟨cap 901 * M, fun t ht y => by trop [nn, h.direct pg t ht.1 y]⟩
    (fun _ _ => h.feedback_step pg)

end

lemma bound (h : Response w r n g v) (pg : Within w.I g M) :
    Within w.I v (cap 811.72 * M) := by
  intro t ht y
  have nn := within_nonneg pg ht
  by_cases hn : n = 1
  · subst n
    rcases seasons ht with e | l
    · exact (h.early_price pg e y).trans (by trop [nn])
    · exact h.resolved pg t l y
  apply (h.direct pg t ht y).trans
  have ne : (r.probe n).T.m ≠ 1 := (Nat.cast_ne_one ..).mpr hn
  rw [Tone.cost_eq_one _ ne]
  trop [nn]

end Response

/-! ## Linearity and locality -/

namespace FullRun
variable (h : FullRun w r) {f k : Cloth 𝓒}
include h

lemma linear_coeff (n) (hg : Wrap w.I g) (hf : Wrap w.I f) (a b : 𝓒)
    (he : EqOn k (a • g + b • f) w.I) :
    r.coeff w n k = a * r.coeff w n g + b * r.coeff w n f := by
  have sub := h.span.ord.uIcc_subset h.span.start h.span.stop
  have i {g} (hg : Wrap w.I g) := ((h.line.pair_ni (h.ray false).wrap hg).mono sub).hasCI
  unfold Input.coeff
  split
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine congrArg (· / _) ?_
    refine ((((i hg).const_mul a).add ((i hf).const_mul b)).congr (fun t ht => ?_)).eq
    have m := h.loop false (sub ht)
    have g := hg.loop (sub ht)
    have f := hf.loop (sub ht)
    have p := h.line.bed
    rw [he (sub ht), Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      pair_add p m (loop_scale g _) (loop_scale f _),
      pair_smul p m g, pair_smul p m f]
  · simp

lemma linear (hn : 1 ≤ n) (hg : Wrap w.I g) (bg : Bdd w.I g)
    (hf : Wrap w.I f) (bf : Bdd w.I f) (a b : 𝓒) (he : EqOn k (a • g + b • f) w.I) :
    r.coeff w n k = a * r.coeff w n g + b * r.coeff w n f ∧
    EqOn (r.answer w n k) (a • r.answer w n g + b • r.answer w n f) w.I := by
  have z := h.linear_coeff n hg hf a b he
  have g := h.response hn hg bg
  have f := h.response hn hf bf
  have l : Line r.c (harmonic n) w.I := (h.valid hn).line
  have y := Ray.add l (Ray.smul l g.solution_ray a) (Ray.smul l f.solution_ray b)
  refine ⟨z, Response.canonical ⟨h, hn, y.congr he (fun _ _ => rfl), ?_⟩⟩
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, g.launch, f.launch]
  simp only [Input.seed, z, smul_smul, ← add_smul]
  congr 1
  ring

lemma congr {s} (k : FullRun w (r.edit s)) (e : EqOn r.s s w.I)
    (hn : 1 ≤ n) (hg : Wrap w.I g) (bg : Bdd w.I g) :
    EqOn (r.answer w n g) ((r.edit s).answer w n g) w.I := by
  have y := k.response hn hg bg
  refine Response.canonical ⟨h, hn, restore e y.solution_ray, y.launch.trans ?_⟩
  have m := h.same k e
  have z : r.bridge w = (r.edit s).bridge w := by
    rw [Input.bridge, m false h.span.stop, m true h.span.stop]
    rfl
  have c : r.coeff w n g = (r.edit s).coeff w n g := by
    unfold Input.coeff
    split
    · rw [z]
      refine congrArg (· / _) ?_
      exact intervalIntegral_congr fun t ht => by
        rw [m false (h.span.ord.uIcc_subset h.span.start h.span.stop ht)]
        rfl
    · rfl
  rw [Input.seed, Input.seed, m true h.span.start, c]

end FullRun

/-! ## Dependence on parameters -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {x : X → Focus} {s : X → Path}
namespace FullFamily
variable (h : FullFamily U w x s)
include h

lemma bridge : NearlyInternalOn (fun a => (inputs x s a).bridge w) U := by
  have cut : Var U w.I (fun _ => w.stop) := ⟨.const _, fun a ha => (h.run a ha).span.stop⟩
  have m i := scan (h.mode i) var_id cut
  exact (NearlyInternalOn.const gain).smul (ni_pair h.sent (m false) (m true))

variable {g : X → Cloth 𝓒} (hg : Bundle U w.I g)
include hg

lemma coeff (n) : NearlyInternalOn (fun a => (inputs x s a).coeff w n (g a)) U := by
  unfold Input.coeff
  by_cases hn : n = 1
  · simp only [ite_eq_left hn]
    refine NearlyInternalOn.div (intervalIntegral_rect (I := w.I)
      ⟨.const _, fun a ha => (h.run a ha).span.start⟩
      ⟨.const _, fun a ha => (h.run a ha).span.stop⟩
      (fun a ha => (h.run a ha).span.ord) ?_) h.bridge (fun a ha => (h.full_run a ha).bridge_ne)
    have m := scan (h.mode false) fst snd
    exact ni_pair (send (x := Prod.fst) h.sent fst)
      m (scan hg.joint fst snd)
  · simp only [ite_eq_right hn]
    exact NearlyInternalOn.const 0

lemma answer (hn : 1 ≤ n) : Joint U w.I (fun a => (inputs x s a).answer w n (g a)) := by
  obtain ⟨_, p⟩ := hg.bdd
  have cut : Var U w.I (fun _ => w.start) := ⟨.const _, fun a ha => (h.run a ha).span.start⟩
  have t := scan (h.mode true) var_id cut
  refine (h.ready hn).solve_ni (f := fun a => (inputs x s a).seed w n (g a))
    (.inl ⟨.const _, fun a ha => (h.full_run a ha).first⟩)
    ⟨?_, fun a ha => (h.full_run a ha).seed _ _, _,
      fun a ha => (h.full_run a ha).seed_price (hg.wrap a ha) (p a ha) n⟩ hg
  exact ((NearlyInternalOn.const _).mul (h.coeff hg n)).neg.liftLeft.mul t

end FullFamily

/-! ## Assembly -/

-- Our answer formula needs only the two dates (not ambient span).
def receiver : Battery where
  mode x s := (Input.mk x s).mode
  answer a b x s := (Input.mk x s).answer ⟨∅, a, a, b⟩

lemma FullRun.plays (h : FullRun w r) (hn : 1 ≤ n) (hg : Wrap w.I g) (bg : Bdd w.I g) :
    (receiver.rig w r.d r.s).Played w.I n g := by
  have y := h.response hn hg bg
  refine ⟨y.solution_ray.wrap, fun t ht z => ?_, fun pg => ⟨?_, y.bound pg⟩⟩
  · have e := y.solution_ray.seg h.span.ord _ h.span.start t ht z
    rw [y.launch] at e
    exact e
  · exact (h.coeff_price hg pg n).trans (by trop [within_nonneg pg h.span.start])

lemma FullRun.primed (h : FullRun w r) : (receiver.rig w r.d r.s).Primed w.I where
  start := h.early_rise h.span.order
  stop := h.late_rise le_rfl
  bridge := h.bridge.symm ▸ h.cost
  clip_ni i := (regular_clip r.x.time i).ni.mono (subset_univ _)
  clip _ _ _ := ⟨clip_small, clip_weight⟩
  wrap i := (h.ray i).wrap
  eqn i _ ht y := sub_eq_iff_eq_add'.mp (h.transport i h.span.start ht y).eq.symm
  bound i t ht y := (h.global i ht y).trans
    (show _ ≤ cap 811.72 * r.W i t by trop [])
  plays := h.plays
  linear a b hn hg bg hf bf he := h.linear hn hg bg hf bf a b he

omit [Separated p] in
lemma full_run {x : Focus} {s} (h : Run w (full x) s) : FullRun w ⟨x, s⟩ := ⟨h⟩

lemma wired : receiver.Wired where
  resilient := armored _
  primed h := (full_run h).primed
  bright i h _ ht := (full_run h).bright i ht
  congr_mode i h k e := (full_run h).same (full_run k) e i
  congr_answer hn h k e hg bg := (full_run h).congr (full_run k) e hn hg bg
  ni_mode i f h := (FullFamily.mk f h).mode i
  ni_answer hn f h g := (FullFamily.mk f h).answer g hn
  launches h i := ((full_run h).solution i).2.trans (spread_real ..)
  cross h := (full_run h).bridge

end PressureFeedback.ShearAmplifier.Cell.Amplification

namespace PressureFeedback.ShearAmplifier.Cell

theorem batteryTheory :
    BatteryTheory where
  exists_wired := ⟨_, Amplification.wired⟩

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
