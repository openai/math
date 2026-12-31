module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Long.Long
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Nonlinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Resid

/-!
# Stability on the calendar: long spans via impulse substitution

Proof of `Long.API`. See Vu2–3.

The strategy is to start in a `Setting` where the desired precision
(exponent d in the plant small parameter) is **higher** than any YY-standard
exponent. In particular any admitted principal perturbation is negligible.
Our ultimate transfer to some YY-standard precision is then by underspill.

* First, calendar estimates; harvesting descent at arbitrary requested
  accuracies from the `Short` theorem; and the final underspill.
* `impulse`: linearizing a calibrated pulse response (finite-differencing
  around the prototype) produces a trajectory of the same cycle recurrence,
  up to small errors per cycle. We need agreement only inside, where the
  calibrated response makes sense. Agreement in the interior disk across a
  reset is also enough; the step estimates already account for cutoff.
* `Steps` is the elementary telescope, applicable even to a long block if
  one has a bound M for the energy gains of homogeneous propagation.
* `Block.key`: use descent on a prefix to inject an arbitrary unit datum as
  a pulse (as seen after that prefix), to high precision. Using `impulse`
  and telescoping, bound the propagated datum at the end by

        response-at-end + small factor * M.

  Only suffix gains enter M. Thus with a sharp M we deduce that it is in
  fact polynomial. And then, on full blocks, the response-at-end term is
  negligible by how far we are from the pulse. Repeating at high enough
  precision we have a contraction, as needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Long

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped FilterAll Ultra.Grow

open PDE Ultra CPU Short
open Param (YY)

local notation "X" => V 4
local notation "Y" => V 3
local notation "Z" => V 10
local notation "M4" => Mat 4 4
local notation "Field" => X → Z
local notation "Datum" => State Z
local notation "Perturbation" => ℕ → X → M4
local notation "β" => Budget.level YY
local notation "Ops" => ℕ → Datum → Datum

/-! ## Basic estimates -/

lemma stdSame {x : Hy ℝ} (hx : Std YY x) (p : Ev (0 < x)) : x ≐[β] 1 := by
  ugrow [hx.level_bound, (hx.map (·⁻¹)).level_bound, p]

lemma extract {α : Type} {p : Hy (α → Prop)}
    (h : Ev (∃ x, p x)) (st : Std YY p) :
    ∃ x : Hy α, Std YY x ∧ Ev (p x) :=
  st.ev_exists.mp h

section
variable [Scale] (ok : Scale.Ok)
include ok

lemma near_zero : NearAt YY (𝓝[>] 0) hh := by
  have e : NearAt YY (𝓝 0) hh :=
    (nearAt_real_iff (.const 0)).mpr (by ugrow [ok.strict, level_le_sub])
  intro s hs hp
  have : Ev (0 < hh → hh ∈ s) := by
    apply e.ev (p := fun x => 0 < x → x ∈ s) (by ustd [hs])
    exact hp.mono fun h => eventually_nhdsWithin_iff.mp h
  exact ok.pos.mp this

lemma powPos (n : Hy ℕ) : Ev (0 < hh^n) :=
  ok.pos.mono fun h => pow_pos h _

lemma powSame {n : Hy ℕ} (hn : Std YY n) : hh^n ≐[powb] 1 := by
  simpa only [Real.rpow_natCast] using ok.powb_rpow (hn.map Nat.cast)

lemma powStrict {m n : Hy ℕ} (hn : Std YY n) (e : Ev (m < n)) :
    hh^n ≺[sub] hh^m := by
  have hm := hn.of_le (e.mono fun w => w.le)
  simpa only [Real.rpow_natCast] using
    (ok.rpow_lt_rpow (hn.map Nat.cast) (hm.map Nat.cast)).mpr
      (e.mono fun w => Nat.cast_lt.mpr w)

omit ok in
lemma powAdd (m n : Hy ℕ) : Ev (hh^(m+n) = hh^m * hh^n) :=
  .of_forall (pow_add hh m n)

end

lemma powNegligible [Clock] [Scale] {t : Hy ℝ} {d : Hy ℕ} (h : Alive t)
    (hd : ¬Std YY d) (hp : Ev (0 < hc t)) :
    hc t ^ d ≺[powb] 1 := by
  refine h.ok.negl_iff.mpr fun a ha => ?_
  let n : Hy ℕ := ⌈a⌉₊
  have hn : Std YY n := ha.map _
  have lt : Ev (hc t ≤ 1) := by ugrow [h.same, h.ok.strict, level_le_sub]
  have e : Ev (0 ≤ hc t ^ d ∧ hc t ^ d ≤ hc t ^ (n : ℝ)) := by
    filter_upwards [lt, hp, not_std_iff.mp hd n hn] with _ h₁ h₂ h₃
    rw [Real.rpow_natCast]
    exact ⟨(pow_pos h₂ _).le, pow_le_pow_of_le_one h₂.le h₁ h₃.le⟩
  have eq := h.same.rpow (Budget.level_powers _) (hn.map Nat.cast) hp h.ok.pos
  ugrow [e, eq, h.ok.rpow_le (a := Nat.cast n) (b := a) (.of_forall (Nat.le_ceil _)),
    level_le_sub]

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## Installing the precision -/

section

variable (H : Hardware P) (p : Program P) (χ : Y → ℝ) (j : ℕ) (ε : ℕ → ℝ)

local notation "init" => H.plant p 0 0 0
local notation "adj" => H.plant p χ j ε

private lemma coeff_change (f : Short.Frame P) (i : ℕ) (h : ℝ) (M : ℕ)
    (c : Coeff init f i h M) : Coeff adj f i h M :=
  ⟨c.regular, ⟨c.low.compact, c.low.low⟩, c.high,
    ⟨c.push.regular, c.push.add, c.push.smul, c.push.tail⟩, c.cost, c.cost_more⟩

private lemma sensor_change (r C : ℝ) (i k : ℕ) (v : Field) (A : (Field) → Field)
    (c : (init).ParamRegular r i ∧ (init).ReadingEst r k C i ∧ Agrees init i v A r) :
    (adj).ParamRegular r i ∧ (adj).ReadingEst r k C i ∧ Agrees adj i v A r := by
  have shift {d l w} (h : (adj).Small d l w) : (init).Small d l w := ⟨h.reg, h.jet, h.lam⟩
  exact ⟨⟨fun h => c.1.param (shift h), c.1.push⟩,
    ⟨fun h g => c.2.1.delay (shift h) (shift g), fun hd h => c.2.1.quadratic hd (shift h)⟩,
    fun _ _ h => c.2.2 _ _ (shift h)⟩

end

variable [Clock]

public lemma install {H : Hy (Hardware P)} {p : Hy (Program P)} {f : Hy (Short.Frame P)}
    {v : Hy Field} {A : Hy ((Field) → Field)}
    (e : Tests (H.plant p 0 0 0) f v A) (χ : Hy (Y → ℝ)) (j d : Hy ℕ) :
    Tests (installed H p χ j d) f v A := by
  refine ⟨e.hardware, e.frame, e.valid, ?_, e.seam, e.residual, ?_, e.geometry⟩
  · intro _ i hi M hM
    filter_upwards [e.coeff i hi M hM] with _ c
    exact coeff_change _ _ _ _ _ _ _ _ _ c
  · intro i hi k hk
    obtain ⟨r, C, hr, hC, a⟩ := e.sensor i hi k hk
    exact ⟨r, C, hr, hC, a.mono fun c =>
      ⟨c.1, c.2.1, sensor_change _ _ _ _ _ _ _ _ _ _ _ c.2.2⟩⟩

/-- Setting: hardware and low bounds seen as fixed, precision exponent
higher than any standard exponent. -/
public structure Setting (s : Hy (Plant P)) where
  f : Hy (Short.Frame P)
  u : Hy Field
  v : Hy Field
  A : Hy ((Field) → Field)
  d : Hy ℕ
  tests : Tests s f v A
  close : Close u v
  drive : Drivable u A
  -- To use the late-cycle tests we only need to reach a late year
  -- with enough history on the log scale. We permit clocks that
  -- thereafter stay there (no `Ends`; the single-order one-cycle
  -- and block bounds are available but not necessarily `Higher`).
  reach : Ev (∀ᶠ b : ℕ in atTop, Param.Y ≤ yr (b*s.T) ∧
    2 * (span (hc (b*s.T)))^5 ≤ (b : ℝ))
  effective : Ev (Effective f s.toHardware s.χ s.j)
  cutoff : Ev (Cutoff s.χ)
  order : Ev (10 ≤ s.j)
  stCut : Std YY s.χ
  stJ : Std YY s.j
  high : ¬ Std YY d
  prec : Ev (∀ i, s.ε i = hc (i*s.T)^d)

variable {s : Hy (Plant P)}

namespace Setting
variable (S : Setting s)
include S

lemma pos_o : Ev (0 < s.o) := S.tests.valid.mono fun w => w.margin
lemma period : Ev (4*s.o < s.T) := S.tests.valid.mono fun w => w.period
lemma pos_T : Ev (0 < s.T) := S.tests.valid.mono fun w =>
  lt_trans (mul_pos (by norm_num) w.margin) w.period

lemma range : Ev (Range s.I s.J) := by
  filter_upwards [S.pos_o, S.period] with _ p q
  exact s.range p q

lemma stT : Std YY s.T := S.tests.hardware.map Hardware.T
lemma same_T : s.T ≐[β] 1 := stdSame S.stT S.pos_T

lemma pos_eps [ClockOK] (i : Hy ℕ) : Ev (0 < s.ε i) := by
  filter_upwards [hc_pos (i*s.T), S.prec] with _ p h
  rw [h]
  exact pow_pos p _

lemma negl_eps [ClockOK] [Scale] (i : Hy ℕ) (hi : Alive (i*s.T)) :
    s.ε i ≺[powb] 1 := by
  ugrow [S.prec.all i, powNegligible hi S.high (hc_pos _)]

end Setting

/-! ## Calendar spans -/

@[expose] public def look (s : Hy (Plant P)) : Hy (ℕ → ℕ) :=
  fun b => back b (hc (b*s.T))

lemma look_le : Ev (∀ b, look s b ≤ b) := .of_forall fun _ => Nat.sub_le ..

/-- A late end-cycle, seen in its own scale. -/
structure End [Scale] (_ : Setting s) (b : Hy ℕ) : Prop where
  year : Ev (Param.Y ≤ yr (b*s.T))
  scale : Ev (hh = hc (b*s.T))
  alive : Alive (b*s.T)
  room : Ev (2*L^5 ≤ (b : ℝ))

variable [ClockOK]

lemma Setting.tail (S : Setting s) {p : Hy (ℕ → Prop)}
    (h : ∀ [Scale] (b : Hy ℕ), End S b → Ev (p b)) :
    Ev (∀ᶠ b : ℕ in atTop, p b) := by
  have v : Ev (∀ b : ℕ, Param.Y ≤ yr (b*s.T) ∧
      2 * (span (hc (b*s.T)))^5 ≤ (b : ℝ) → p b) := by
    rw [ev_forall]
    intro b
    rw [ev_imp]
    intro e
    let : Scale := ⟨hc (b*s.T)⟩
    exact h b ⟨e.left, .of_forall rfl, Late.alive (Param.late_Y.mono e.left), e.right⟩
  filter_upwards [v, S.reach] with _ v gt
  exact gt.mono v

lemma Ends.reach (ends : Ends) {T : Hy ℝ} (st : Std YY T) (pos : Ev (0 < T)) :
    Ev (∀ᶠ b : ℕ in atTop, Param.Y ≤ yr (b*T) ∧
      2 * (span (hc (b*T)))^5 ≤ (b : ℝ)) := by
  have v : Ev (∀ b : ℕ, Param.Y ≤ yr (b*T) → Param.Y ≤ yr (b*T) ∧
      2 * (span (hc (b*T)))^5 ≤ (b : ℝ)) := by
    refine ev_forall.mpr fun b => ev_imp.mpr fun e => ev_and.mpr ⟨e, ?_⟩
    let : Scale := ⟨hc (b*T)⟩
    have alive : Alive (b*T) := Late.alive (Param.late_Y.mono e)
    have huge : 1 ≺[powb] Nat.cast b := by
      intro h
      have d : 0 - b*T ≲[powb] 1 := by ugrow [h, stdSame st pos, level_le_powb]
      exact ends.early (alive.shift d).late
    have bp : Ev (0 ≤ (b : ℝ)) := .of_forall (Nat.cast_nonneg _)
    change Ev (2 * L^5 ≤ (b : ℝ))
    ugrow [bp, huge, alive.ok.L_sub, sub_le_powb]
  obtain ⟨t, ht⟩ := ends.late
  filter_upwards [v, ht, ClockOK.mono_yr, pos] with _ v gt m ps
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ps).eventually
    (eventually_ge_atTop t)] with b hb using v b (gt.trans (m hb))

namespace End

variable [Scale] {S : Setting s} {b : Hy ℕ} (e : End S b)
include e

omit [ClockOK] in
lemma ok : Scale.Ok := e.alive.ok

omit [ClockOK] in
lemma gap :
    Ev (b ≤ 2 * look s b ∧
      L^5 / 2 ≤ ((b - look s b : ℕ) : ℝ) ∧ ((b - look s b : ℕ) : ℝ) ≤ L^5) := by
  have v : Ev (2 ≤ L^5 ∧ 2*L^5 ≤ (b : ℝ)) := by
    ugrow [e.room, e.ok.L_pos, e.ok.one_strict_L]
  filter_upwards [e.scale, v] with _ sc v
  have eq : look s b = b - ⌊L^5⌋₊ := by
    change back b (hc (b*s.T)) = _
    rw [← sc]
    rfl
  have lo := Nat.floor_le (show 0 ≤ L^5 from (by norm_num : (0:ℝ) ≤ 2).trans v.1)
  have hi := Nat.lt_floor_add_one (L^5)
  have : 2 * ⌊L^5⌋₊ ≤ b := by
    have : 2 * (⌊L^5⌋₊ : ℝ) ≤ b := by linarith only [lo, v.2]
    exact_mod_cast this
  refine ⟨by omega, ?_⟩
  rw [show b - look s b = ⌊L^5⌋₊ from by omega]
  exact ⟨by linarith only [hi, v.1], lo⟩

omit [ClockOK] in
lemma length (i : Hy ℕ) (hi : Ev (i ∈ Icc (look s b) (b+1))) :
    Nat.cast (b+1-i) ≲[sub] 1 := by
  have v : Ev (0 ≤ ((b+1-i : ℕ) : ℝ) ∧ ((b+1-i : ℕ) : ℝ) ≤ L^5 + 1) := by
    filter_upwards [e.gap, hi] with _ g h
    refine ⟨Nat.cast_nonneg _, le_trans ?_ (add_le_add_left g.2.2 1)⟩
    exact_mod_cast (show b+1-i ≤ (b-look s b)+1 by have := h.1; omega)
  ugrow [v, e.ok.L_sub]

omit [ClockOK] in
lemma shift (i : Hy ℕ) (hi : Ev (i ∈ Icc (look s b) (b+1))) :
    i*s.T - b*s.T ≲[powb] 1 := by
  have v : Ev (i*s.T - b*s.T = s.T * (1 - ((b+1-i : ℕ) : ℝ))) := by
    filter_upwards [hi] with _ h
    rw [Nat.cast_sub h.2, Nat.cast_add, Nat.cast_one]
    ring
  ugrow [v, e.length i hi, S.same_T, level_le_powb, sub_le_powb]

lemma slow (i : Hy ℕ) (hi : Ev (i ∈ Icc (look s b) (b+1))) :
    Ev (|hc (i*s.T) / hc (b*s.T) - 1| ≤ hc (b*s.T)) := by
  have p : hh ≐[powb] 1 := by simpa using powSame e.ok (.const 1)
  ugrow [p, e.alive.shift_hc (e.shift i hi), e.scale, e.ok.pos]

end End

namespace Setting

variable (S : Setting s)
include S

lemma late : Ev (Tendsto (look s) atTop atTop) := by
  have : Ev (∀ᶠ b : ℕ in atTop, b ≤ 2 * look s b) :=
    S.tail fun _ e => e.gap.mono fun g => g.1
  refine this.mono fun h => tendsto_atTop.2 fun n => ?_
  filter_upwards [h, eventually_ge_atTop (2*n)] with _ _ _ using by omega

variable (ends : Ends)
include ends

omit [ClockOK] in
lemma scale : Ev (Tendsto (fun i : ℕ => hc (i*s.T)) atTop (𝓝 0)) :=
  filter_all _ => (¡ends.tends).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const ¡S.pos_T)

lemma schedule : Ev (s.Schedule (look s)) := by
  have slow : Ev (∀ᶠ b : ℕ in atTop, ∀ i ∈ Icc (look s b) (b+1),
      |hc (i*s.T) / hc (b*s.T) - 1| ≤ hc (b*s.T)) :=
    S.tail fun _ e => ev_forall.mpr fun _ => ev_imp.mpr fun h => e.slow _ h
  filter_upwards [S.late, S.scale ends, S.prec, look_le (s := s), slow] with _ l sc p le lo
  refine ⟨l, .of_forall le, fun δ hδ => ?_⟩
  have c : ContinuousAt (fun x : ℝ => x ^ S.d) 1 := continuousAt_id.pow _
  obtain ⟨r, hr, m⟩ := Metric.continuousAt_iff.mp c δ hδ
  simp only [one_pow, Real.dist_eq] at m
  filter_upwards [lo, sc.eventually (gt_mem_nhds hr)] with b f h i hi
  rw [p, p, ← div_pow]
  exact (m ((f i hi).trans_lt h)).le

lemma longRange {η : Hy ℝ} (st : Std YY η) (he : Ev (η ∈ Ioc 0 1)) :
    ∃ Q : Hy ℝ, Ev (0 < Q ∧ LongRange s S.f η Q (fun i => hc (i*s.T)) (look s)) := by
  obtain ⟨Q, _, hQ, g⟩ := S.tests.geometry η st he
  have geo : Ev (∀ᶠ b : ℕ in atTop, Geometry s S.f (look s b) b (hc (b*s.T)) η Q) :=
    S.tail fun b e => g _ b e.year
      ((look_le (s := s)).mono fun h => ⟨le_rfl, h _⟩)
  have low : Ev (∀ᶠ b : ℕ in atTop, LowBase s S.f b) :=
    S.tail fun b e => (S.tests.coeff b e.alive 0 (.const _)).mono fun w => w.low
  have reach : Ev (∀ᶠ b : ℕ in atTop, span (hc (b*s.T))^2 ≤ ((b-look s b : ℕ) : ℝ)) := by
    refine S.tail ?_
    intro _ b e
    have : Ev (L^2 ≤ L^5 / 2) := by ugrow [e.ok.one_strict_L, e.ok.L_pos]
    filter_upwards [e.gap, e.scale, this] with _ w sc l
    rw [← sc]
    exact l.trans w.2.1
  have slow : Ev (∀ᶠ b : ℕ in atTop, ∀ i ∈ Icc (look s b) b, hc (i*s.T) ≤ 2 * hc (b*s.T)) := by
    refine S.tail ?_
    intro _ b e
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    have z := e.slow i (hi.mono fun w => ⟨w.1, w.2.trans (Nat.le_succ _)⟩)
    filter_upwards [z, e.scale, e.ok.lt_one, hc_pos (b*s.T)] with _ z sc lt hp
    apply (div_le_iff₀ hp).mp
    linarith only [(abs_le.mp z).2, sc, lt]
  refine ⟨Q, filter_all _ => ⟨¡hQ, tendsto_nhdsWithin_iff.mpr
    ⟨¡(S.scale ends), .of_forall fun i => (¡ClockOK.hc_positive) _⟩,
    .of_forall fun i => (¡ends.anti) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ i)) (¡S.pos_T).le),
    ⟨_, ¡(not_std_iff.mp S.high 0 (.const _)), .of_forall ¡S.prec⟩,
    ¡S.late, ¡reach, ¡slow, ¡low, ¡geo⟩⟩

lemma higher : Ev (s.Sound → s.Higher) := by
  obtain ⟨η, st, h⟩ := extract (S.effective.mono fun w => w.high)
    (by ustd [S.tests.hardware, S.tests.frame, S.stCut, S.stJ])
  obtain ⟨Q, q⟩ := S.longRange ends st (ev_and.mp h).1
  filter_upwards [q, h] with _ q h ok
  exact h.2 Q q.1 s ⟨rfl, rfl, rfl⟩ ok _ _ q.2

end Setting

/-! ## Harvesting descent -/

section
variable [Scale]

/-- Local block, including a principal perturbation on each cycle. -/
structure Block (S : Setting s) (p : Hy Perturbation) (a b : Hy ℕ) : Prop where
  last : End S b
  first : Ev (a ∈ Icc (look s b) b)
  pert : Ev (∀ i ∈ Icc a b, Pert s s.j (p i) (s.ε i))
  seam : Ev (∀ i ∈ Ico a b, s.Join (p i) (p (i+1)))

/-- Steps and cost supporting descent at arbitrary requested accuracies K. -/
structure Harvest (s : Hy (Plant P)) (p : Hy Perturbation) (a b : Hy ℕ)
    (step : Hy Ops) (E : Hy ℕ) : Prop where
  cost : Std YY E
  steps : Ev (∀ i ∈ Icc a b, Step s i (p i) (step i) ((hh^E)⁻¹))
  descent (K : Hy ℕ) : Std YY K →
    ∃ m B N : Hy ℕ, Std YY m ∧ Std YY B ∧ ¬Std YY N ∧
      Ev (1 ≤ m ∧ Descent s a b p step hh E K m B N)

namespace Block

variable {S : Setting s} {p : Hy Perturbation} {a b : Hy ℕ}
  (g : Block S p a b)
include g

omit [ClockOK] in
lemma ok : Scale.Ok := g.last.ok

omit [ClockOK] in
lemma ab : Ev (a ≤ b) := g.first.mono fun w => w.2

omit [ClockOK] in
lemma mem {i : Hy ℕ} (hi : Ev (i ∈ Icc a b)) :
    Ev (i ∈ Icc (look s b) (b+1)) :=
  filter_all _ => ⟨(¡g.first).1.trans (¡hi).1, (¡hi).2.trans (Nat.le_succ _)⟩

lemma alive {i : Hy ℕ} (hi : Ev (i ∈ Icc a b)) : Alive (i*s.T) :=
  g.last.alive.shift (g.last.shift i (g.mem hi))

lemma eps_le {i M : Hy ℕ} (hi : Ev (i ∈ Icc a b)) (hM : Std YY M) :
    Ev (s.ε i ≤ hh^M) := by
  ugrow [S.negl_eps i (g.alive hi), powPos g.ok M, powSame g.ok hM]

lemma coeff {i M : Hy ℕ} (hi : Ev (i ∈ Icc a b)) (hM : Std YY M) :
    Ev (Coeff s S.f i hh M) :=
  S.tests.coeff i (g.alive hi) M hM

lemma setup {M : Hy ℕ} (hM : Std YY M) : Ev (SetUp s S.f a b p hh M) := by
  have c : Ev (∀ i ∈ Icc a b, Coeff s S.f i hh M) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => g.coeff h hM
  have j : Ev (∀ i ∈ Ico a b, s.Join (s.base i) (s.base (i+1))) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    have y := S.tests.seam i (g.alive (hi.mono fun w => ⟨w.1, w.2.le⟩)).late
    filter_upwards [y, S.pos_o] with _ z pos v _
    refine z.symm.eventuallyEq_of_mem ?_
    apply (isOpen_slab isOpen_Ioo).mem_nhds
    simpa using pos
  have e : Ev (∀ i ∈ Icc a b, s.ε i ≤ hh^M) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => g.eps_le h hM
  filter_upwards [c, j, e, g.pert, g.seam] with _ c j e v r
  exact ⟨c, j, fun i hi =>
    ⟨(v i hi).regular, (v i hi).symm, (v i hi).small.trans (e i hi)⟩, r⟩

omit [ClockOK] in
lemma geo (η : Hy ℝ) (st : Std YY η) (he : Ev (η ∈ Ioc 0 1)) :
    ∃ Q : Hy ℝ, Std YY Q ∧ Ev (0 < Q) ∧ Ev (Geometry s S.f a b hh η Q) := by
  obtain ⟨Q, hQ, r, q⟩ := S.tests.geometry η st he
  exact ⟨Q, hQ, r, filter_all _ => (¡g.last.scale).symm ▸ ¡(q a b g.last.year g.first)⟩

lemma gather :
    ∃ (step : Hy Ops) (E : Hy ℕ), Harvest s p a b step E ∧
      Ev (Single s b ((hh^E)⁻¹) (s.ε b)) := by
  have H := S.tests.hardware
  have F := S.tests.frame
  have c := S.stCut
  have j := S.stJ
  obtain ⟨E, hE, we⟩ := extract (S.effective.mono fun w => w.short) (by ustd [H, F, c, j])
  obtain ⟨r, hr, wr⟩ := extract we (by ustd [H, F, c, j, hE])
  let step : Hy Ops := fun i => r s i (p i)
  let cycles : Hy Prop := Single s b ((hh^E)⁻¹) (s.ε b) ∧
    ∀ i ∈ Icc a b, Step s i (p i) (step i) ((hh^E)⁻¹)
  have get (K : Hy ℕ) (hK : Std YY K) :
      ∃ m B N : Hy ℕ, Std YY m ∧ Std YY B ∧ ¬Std YY N ∧
        Ev (1 ≤ m ∧ Descent s a b p step hh E K m B N) ∧ Ev cycles := by
    obtain ⟨m, hm, wm⟩ := extract (wr.all K) (by ustd [H, F, c, j, hE, hr, hK])
    obtain ⟨B, hB, wb⟩ := extract (ev_and.mp wm).2 (by ustd [H, F, c, j, hE, hr, hK, hm])
    let want : Hy (ℕ → Prop) := fun N => Descent s a b p step hh E K m B N ∧ cycles
    have small (N : Hy ℕ) (hN : Std YY N) : Ev (want N) := by
      obtain ⟨η, hη, wη⟩ := extract (wb.all N) (by ustd [H, F, c, j, hE, hr, hK, hm, hB, hN])
      obtain ⟨Q, hQ, q, y⟩ := g.geo η hη (ev_and.mp wη).1
      obtain ⟨M, hM, z⟩ := extract (q.mp ((ev_and.mp wη).2.all Q))
        (by ustd [H, F, c, j, hE, hr, hK, hm, hB, hN, hη, hQ])
      have out := (near_zero g.ok).ev
        (by ustd [H, F, c, j, hE, hr, hK, hm, hB, hN, hη, hQ, hM]) z
      have last : Ev (b ∈ Icc a b) := g.ab.mono fun w => ⟨w, le_rfl⟩
      filter_upwards [out, y, g.setup hM, last, g.eps_le last hM] with _ out y setup last eps
      obtain ⟨once, d⟩ := out s ⟨rfl, rfl, rfl⟩ a b p setup y
      exact ⟨d, fun _ hl _ hpert =>
        (once b last).1 _ hl _ ⟨hpert.regular, hpert.symm, hpert.small.trans eps⟩,
        fun _ hi => (once _ hi).2⟩
    obtain ⟨N, _, hN, n⟩ := std_overspill want small
    exact ⟨m, B, N, hm, hB, hN, (ev_and.mp wm).1.and (ev_and.mp n).1, (ev_and.mp n).2⟩
  obtain ⟨_, _, _, _, _, _, _, yes⟩ := get 0 (.const _)
  refine ⟨step, E, ⟨hE, (ev_and.mp yes).2, fun K hK => ?_⟩, (ev_and.mp yes).1⟩
  obtain ⟨m, B, N, hm, hB, hN, d, _⟩ := get K hK
  exact ⟨m, B, N, hm, hB, hN, d⟩

end Block

end

public lemma Setting.short (S : Setting s) : Ev s.OneCycle := by
  unfold Plant.OneCycle
  refine S.tail ?_
  intro _ b e
  have g : Block S (fun _ => 0) b b := by
    refine ⟨e, (look_le (s := s)).mono fun h => ⟨h b, le_rfl⟩, ?_,
      .of_forall fun _ _ _ _ => EventuallyEq.refl _ _⟩
    refine ev_forall.mpr fun i => ?_
    exact (S.pos_eps i).mono fun v _ =>
      ⟨.zero, fun _ _ => Matrix.isSymm_zero, (full_zero ..).le.trans v.le⟩
  obtain ⟨_, E, tr, c⟩ := g.gather
  have le := g.eps_le (show Ev (b ∈ Icc b b) from .of_forall ⟨le_rfl, le_rfl⟩) tr.cost
  filter_upwards [c, le, powPos g.ok E] with _ once le pos
  intro m hm p w hp hw small symm
  exact (mul_le_mul_of_nonneg_right le (full_nonneg ..)).trans <|
    (le_inv_mul_iff₀ pos).mp (once m hm p ⟨hp, symm, small⟩ w hw)

end

/-! ## Final extraction, given the block argument -/

public lemma underspill (p : Hy (ℕ → Prop)) (all : ∀ d : Hy ℕ, ¬Std YY d → Ev (p d)) :
    ∃ d : Hy ℕ, Std YY d ∧ Ev (p d) := by
  by_contra! h
  obtain ⟨d, _, hd, n⟩ := std_overspill (fun d => ¬p d)
    (fun d hd => ev_not.mpr (h d hd))
  exact ev_not.mp n (all d hd)

lemma byBlocks [Short.API] (blocks :
    ∀ [Clock] [ClockOK] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [FiniteDimensional ℝ P] {s : Hy (Plant P)}, Setting s → Ev (s.Blocks (look s))) :
    API := by
  constructor
  intro _ _ ends P _ _ _ H p f u v A close drive tests m hm
  have st : Std YY H := tests.hardware
  have w : Ev (∃ χ, Cutoff χ ∧ ∃ j : ℕ, m ≤ j ∧ 10 ≤ j ∧ Effective f H χ j) := by
    filter_upwards [tests.valid] with _ valid
    obtain ⟨χ, c, e⟩ := Short.API.choose H f valid
    obtain ⟨j, ok, hj, h⟩ :=
      (e.and ((eventually_ge_atTop m).and (eventually_ge_atTop 10))).exists
    exact ⟨χ, c, j, hj, h, ok⟩
  obtain ⟨χ, hχ, w⟩ := extract w (by ustd [st, tests.frame, hm])
  obtain ⟨j, hj, z⟩ := extract (ev_and.mp w).2 (by ustd [st, tests.frame, hm, hχ])
  have cut := (ev_and.mp w).1
  refine ⟨χ, j, hχ, hj, cut.and (ev_and.mp z).1, fun k hk => ?_⟩
  let want : Hy (ℕ → Prop) := fun d =>
    let s := H.plant p χ j fun i => hc (i*H.T)^d
    k ≤ d ∧ (s.Sound → s.Stable)
  have far (d : Hy ℕ) (high : ¬Std YY d) : Ev (want d) := by
    let s : Hy (Plant P) := installed H p χ j d
    have pos : Ev (0 < H.T) := tests.valid.mono fun w =>
      lt_trans (mul_pos (by norm_num) w.margin) w.period
    let S : Setting s := ⟨f, u, v, A, d, install tests χ j d, close, drive,
      ends.reach (st.map Hardware.T) pos,
      z.mono fun w => w.2.2, cut, z.mono fun w => w.2.1, hχ, hj, high, .of_forall fun _ => rfl⟩
    exact filter_all _ => ⟨(¡(not_std_iff.mp high k hk)).le,
      fun ok => ⟨¡S.short, ⟨_, ¡(S.schedule ends), ¡(blocks S)⟩, (¡(S.higher ends)) ok⟩⟩
  obtain ⟨d, hd, y⟩ := underspill want far
  exact ⟨d, hd, (ev_and.mp y).1, (ev_and.mp y).2⟩

/-! ## Linearization of a pulse response -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open Nonlinear MeasureTheory

section
open SmoothBranching.Extensions

variable {s : Plant P} {i : ℕ} {w : Field}

def pc (k : ℕ) : ℝ := 16 * 2^k

lemma pcPos (k : ℕ) : 0 < pc k := by unfold pc; positivity

lemma principal {k : ℕ} {x : X} {p : X → M4}
    (hp : ContDiffAt ℝ k p x) (hw : ContDiffAt ℝ ∞ w x) :
    jnorm k (fun y => wavePrincipal (p y) w y) x ≤
      pc k * jnorm k p x * jnorm (k+2) w x := by
  have hp' : ContDiffAt ℝ k (fun y i j => p y i j) x := hp
  have h₁ i := contDiffAt_pi.mp hp' i
  have h₂ i j := contDiffAt_pi.mp (h₁ i) j
  have cd j : ContDiffAt ℝ ∞ (pd j w) x := hw.pd _ le_rfl
  have cd' i j := (cd j).pd i (toInftySucc (m := k))
  have eq : (fun y => wavePrincipal (p y) w y) =
      ∑ z : Fin 4 × Fin 4, (fun y => p y z.1 z.2) • pd z.1 (pd z.2 w) :=
    funext fun _ => by rw [Finset.sum_apply, Fintype.sum_prod_type]; rfl
  rw [eq]
  refine (jnorm_sum fun z _ => (h₂ z.1 z.2).smul (cd' z.1 z.2)).trans ?_
  have hess i j : jnorm k (pd i (pd j w)) x ≤ jnorm (k+2) w x :=
    (jnorm_pd ((cd j).of_le toInftySucc) i).trans (jnorm_pd (hw.of_le toInftySucc) j)
  have z : pc k * jnorm k p x * jnorm (k+2) w x =
      ∑ _z : Fin 4 × Fin 4, 2^k * jnorm k p x * jnorm (k+2) w x := by
    simp [pc, mul_assoc]
  rw [z]
  refine Finset.sum_le_sum fun ⟨i, j⟩ _ => ?_
  exact (jnorm_smul (h₂ i j) (cd' i j)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ((jnorm_apply (h₁ i) j).trans (jnorm_apply hp' i))
      (by positivity))
    (hess i j) (jnorm_nonneg ..) (mul_nonneg (by positivity) (jnorm_nonneg ..)))

lemma L_smul (push : PushRegular s i) (hw : Regular s.I w) (p : X → M4) (c : ℝ) :
    EqOn (s.L i p (c • w)) (c • s.L i p w) (slab s.I) := by
  intro x hx
  simp only [Plant.L, Plant.lin, push.smul hw c hx, Pi.smul_apply]
  rw [show c • w = fun x => c • w x from rfl, wavePrincipal_const_smul _ c w x, grad_const_smul c w x, smul_sub, ← map_smul]
  rfl

lemma L_add (p q : X → M4) :
    s.L i (p+q) w = s.L i p w + fun x => wavePrincipal (q x) w x := by
  funext x
  simp only [Plant.L, Pi.add_apply]
  rw [sub_add_eq_add_sub, ← add_assoc]
  simp only [wavePrincipal, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

def rootVolume (s : Plant P) : ℝ := Real.sqrt (volume.real s.J)

lemma region_properties (s : Plant P) (ho : 0 < s.o) :
    MeasurableSet (region s) ∧ region s ⊆ slabReps s.J := by
  have cl : IsClosed (region s) :=
    (isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)
  exact ⟨cl.measurableSet, fun x hx =>
    ⟨⟨(neg_nonpos.mpr ho.le).trans hx.1.1,
      hx.1.2.trans (le_add_of_nonneg_right ho.le)⟩,
      (norm_le_rad _).trans (hx.2.trans (by norm_num))⟩⟩

lemma constant_cost (s : Plant P) {c : ℝ} (nonneg : 0 ≤ c) :
    Gauge.L2 (volume.restrict (slabReps s.J)) (fun _ => c) (rootVolume s * c) := by
  have : IsFiniteMeasure (volume.restrict (slabReps s.J)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_slabReps s.J_compact).measure_lt_top⟩
  unfold rootVolume
  rw [← real_reps s.J_compact]
  exact Gauge.ball.lbound nonneg (.of_forall (fun _ => (Real.norm_of_nonneg nonneg).le))

/-- Defect estimate on a cycle. The nonlinear difference w is bounded by d;
sc is the (even smaller) scale of the forcing experiment. -/
lemma linearize {f : Short.Frame P} {h d sc r C ρ A B : ℝ}
    (valid : Short.Valid s.toHardware f) (hj : 10 ≤ s.j)
    (cf : Coeff s f i h s.j)
    (base : ∀ x ∈ slab s.I, (1 + jnorm (s.j-1) (s.base i) x)^s.j ≤ B)
    (defect : ∀ x ∈ slab s.I, jnorm (s.j-1) (s.defect i) x ≤ d^2)
    (reg : s.ParamRegular r i)
    (read : s.ReadingEst r (s.j-1) C i)
    (taylor : Taylor s.W f.compact s.j C ρ A) (a : 0 < A) (b : 0 < B)
    (hd : 0 < d) (hr : d ≤ r) (small : d ≤ ρ) (hsc : 0 < sc)
    (hw : Regular s.I w) (lo : ∀ x ∈ slab s.I, jnorm (s.j+1) w x ≤ d)
    {g : Field} (hg : ContDiff ℝ ∞ g)
    (err : s.Small r 0 w → ∀ x ∈ region s,
      jnorm (s.j-1) (s.W.resid (s.param i 0 w) w - sc • g) x ≤ d^2)
    {p : X → M4} (hp : Regular s.I p) (low : full s.J (s.j-1) p ≤ d) :
    Gauge.L2 (volume.restrict (region s))
      (jnorm (s.j-1) (s.L i p (sc⁻¹ • w) - g))
      (sc⁻¹ * (rootVolume s * ((2+2*A*B) + pc (s.j-1) * (1+2*A*B)) * d^2)) := by
  let k := s.j - 1
  have J := s.range valid.margin valid.period
  have sm : s.Small r 0 w :=
    ⟨hw, fun _ hx => (jnorm_mono (by omega : 1 ≤ s.j+1)).trans
      ((lo _ (J.slab hx)).trans hr), by simpa using hd.le.trans hr⟩
  have lo' (x : X) (hx : x ∈ slab s.I) : jnorm (s.j-3) w x ≤ d :=
    (jnorm_mono (by omega : s.j-3 ≤ s.j+1)).trans (lo x hx)
  have est (x : X) (hx : x ∈ slab s.I) :=
    taylor (s := s) valid.margin valid.period rfl reg read hd hr small
      (l := 0) (by simpa using sq_nonneg d) hw (fun _ hy => lo' _ (J.slab hy))
      hx (lo' _ hx) (cf.low.compact hx) (base _ hx)
  have dom0 := fun x hx => valid.dom _ (cf.low.compact (x := x) hx)
  have dom := fun x hx => (est x hx).1
  have prm := reg.param sm
  let p' := pert s i 0 w
  have hp' : Regular s.I p' := (pert_reg cf.regular dom0 hw prm dom).1
  have q := hp.sub hp'
  have top : full s.J k (p-p') ≤ (1+2*A*B)*d := by
    rw [add_mul, one_mul]
    refine (hp.full_sub hp' J k).trans (add_le_add low (full_le_bound J.ne ?_))
    intro x hx
    apply ((est x (J.slab hx)).2.1).trans
    have xl : jnorm (s.j-1) w x ≤ d :=
      (jnorm_mono (by omega : s.j-1 ≤ s.j+1)).trans (lo x (J.slab hx))
    exact (mul_le_mul_of_nonneg_left (add_le_add_right xl d)
      (show 0 ≤ A*B by positivity)).trans_eq (by ring)
  have bn : bulk s.J k (p-p') ≤ rootVolume s * ((1+2*A*B)*d) :=
    (q.bulk_le J k).trans (mul_le_mul_of_nonneg_left top (Real.sqrt_nonneg _))
  have pos := pcPos k
  obtain ⟨meas, sub⟩ := region_properties s valid.margin
  rw [show rootVolume s * (2+2*A*B + pc k * (1+2*A*B)) * d^2 =
      rootVolume s * ((2+2*A*B)*d^2) + pc k*d * (rootVolume s * ((1+2*A*B)*d)) by ring]
  refine (((constant_cost s (by positivity)).ladd
    (((q.bulk_ball J k).lmono bn).lcmul (by positivity))).lsubset sub
    |>.lcmul (by positivity)).ldom_ae_real ?_
  filter_upwards [ae_restrict_mem meas] with x hx
  refine ⟨jnorm_nonneg .., ?_⟩
  have hi := J.slab (sub hx).1

  let res := s.W.resid (s.param i 0 w) w - sc • g
  let rem := remainder s i 0 w
  let op (y : X) := wavePrincipal ((p-p') y) w y
  have eq : s.L i p (sc⁻¹ • w) - g =ᶠ[𝓝 x]
      sc⁻¹ • (res + s.defect i + rem + op) := by
    have l : s.L i p w - sc • g = res + s.defect i + rem + op := by
      have lp : s.L i p' w = _ := L_with_pert (l := 0)
      have ll : s.L i p w = s.L i p' w + op := by
        simpa only [add_sub_cancel] using
          L_add (s := s) (i := i) (w := w) p' (p-p')
      rw [ll, lp]
      unfold res rem; abel
    rw [← l, smul_sub, inv_smul_smul₀ hsc.ne']
    exact ((L_smul cf.push hw p sc⁻¹).eventuallyEq_of_mem
      ((isOpen_slab s.isOpen_I).mem_nhds hi)).sub (EventuallyEq.refl ..)
  have cw := hw.cdAt s.isOpen_I hi
  have cr : ContDiffAt ℝ k res x :=
    ((s.W.contDiffAt_resid (n:=∞) le_rfl (prm.cdAt s.isOpen_I hi) cw (dom x hi)).sub
      (hg.contDiffAt.const_smul sc)).of_le toInfty
  have cd : ContDiffAt ℝ k (s.defect i) x :=
    (defect_regular cf.regular dom0).cd s.isOpen_I hi
  have cm : ContDiffAt ℝ k rem x :=
    (remainder_regular cf.regular dom0 hw prm (reg.push hw) dom).cd s.isOpen_I hi
  have co : ContDiffAt ℝ k op x :=
    ((q.cdAt s.isOpen_I hi).wavePrincipal cw le_rfl).of_le toInfty

  rw [jnorm_congr eq, jnorm_const_smul (f := res + s.defect i + rem + op) _
      (((cr.add cd).add cm).add co),
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsc)]
  refine mul_le_mul_of_nonneg_left ((jnorm_add ((cr.add cd).add cm) co).trans
    (add_le_add ?_ ?_)) (inv_nonneg.mpr hsc.le)
  · rw [add_mul, two_mul (d^2)]
    refine (jnorm_add (cr.add cd) cm).trans (add_le_add
      ((jnorm_add cr cd).trans (add_le_add (err sm x hx) (defect x hi))) ?_)
    apply (est x hi).2.2.trans
    have xl : jnorm s.j w x ≤ d :=
      (jnorm_mono (Nat.le_succ s.j)).trans (lo x hi)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right xl d)
      (show 0 ≤ A*B by positivity)) hd.le).trans_eq (by ring)
  · rw [mul_right_comm]
    apply (principal (q.cd s.isOpen_I hi) cw).trans
    exact mul_le_mul_of_nonneg_left ((jnorm_mono (by omega : k+2 ≤ s.j+1)).trans (lo x hi))
      (mul_nonneg pos.le (jnorm_nonneg ..))

end

/-! ## Restricting responses to an auxiliary torus -/

section

def clip (x : X) : X := tx (x 0) (clipRad 0.1312 0.132 (sp x))

lemma clip_eq {x : X} (hx : rad (sp x) ≤ 0.1312) : clip x = x := by
  rw [clip, clipRad_eq (by norm_num) (by norm_num) (by norm_num) hx, tx_sp]

lemma clip_smooth : ContDiff ℝ ∞ clip :=
  (txCLE _).contDiff.comp ((txCLE 3).symm.contDiff.fst.prodMk
    ((contDiff_clipRad (by norm_num) (by norm_num) (by norm_num)).comp
      (txCLE 3).symm.contDiff.snd))

lemma clip_per (I : Set ℝ) : PerOn I clip :=
  fun t _ y n => by
    simp only [slice, clip, tx_zero, sp_tx]
    rw [isPeriodic_clipRad _ _ y n]

def pull (T : ℝ) (i : ℕ) (f : Field) : Field :=
  (fun x => f (x + tx (i*T) 0)) ∘ clip

lemma pull_per (T : ℝ) (i : ℕ) (f : Field) (I : Set ℝ) : PerOn I (pull T i f) :=
  (clip_per I).comp (fun x => f (x + tx (i*T) 0))

lemma pull_smooth {T : ℝ} {i : ℕ} {f : Field} {x : X}
    (hx : ContDiffAt ℝ ∞ f (clip x + tx (i*T) 0)) :
    ContDiffAt ℝ ∞ (pull T i f) x :=
  (hx.comp (clip x) (contDiffAt_id.add contDiffAt_const)).comp x clip_smooth.contDiffAt

lemma pull_state (T : ℝ) (f : Field) (i : ℕ) :
    state (pull T (i+1) f) 0 = state (pull T i f) T := by
  have eq : pull T (i+1) f = fun x => pull T i f (x + tx T 0) := by
    funext x
    simp only [pull, Function.comp_apply, clip, ← tx_add, Pi.add_apply, tx_zero, sp_add,
      sp_tx, add_zero, Nat.cast_add, Nat.cast_one]
    rw [show x 0 + (↑i+1)*T = x 0 + T + i*T by ring]
  rw [eq]
  apply Prod.ext <;> funext y <;>
    simp only [state, slice, pd, fderiv_comp_add_right, ← tx_add, add_zero, zero_add]

lemma pull_bound (k : ℕ) (a b : ℝ) :
    ∃ C : ℝ, ∀ T (i : ℕ) (f : Field), ∀ x ∈ slab (Ioo a b), ContDiffAt ℝ ∞ f (clip x + tx (i*T) 0) →
      jnorm k (pull T i f) x ≤ C * jnorm k f (clip x + tx (i*T) 0) := by
  by_cases hab : a ≤ b
  · have rg : Range univ (Icc a b) := ⟨isOpen_univ, isCompact_Icc, nonempty_Icc.mpr hab,
      subset_univ _⟩
    have c : Regular univ clip := ⟨clip_per _, clip_smooth.contDiffOn⟩
    obtain ⟨D, d⟩ := c.bound rg k
    refine ⟨k.factorial * max 1 D ^ k, fun T i f x hx cd => ?_⟩
    have cd' : ContDiffAt ℝ k (fun x => f (x + tx (i*T) 0)) (clip x) :=
      (cd.of_le toInfty).comp (clip x) (contDiffAt_id.add contDiffAt_const)
    refine (jnorm_comp cd' ((clip_smooth.of_le toInfty).contDiffAt)).trans ?_
    rw [jnorm_comp_add_right, mul_right_comm _ (max 1 D ^ k)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (max_le_max le_rfl (d _ (show x 0 ∈ Icc a b from Ioo_subset_Icc_self hx))) _)
      (mul_nonneg (by positivity) (jnorm_nonneg ..))
  · exact ⟨0, fun _ _ _ _ hx => False.elim (hab (hx.1.trans hx.2).le)⟩

end

/-! ## Impulse substitution -/

section

/-- Absolute *negative* pulse. -/
def kick (t : ℝ) (g : Field) : Field :=
  -(fun x => g (x + -tx t 0))

/-- Input at a particular cycle. -/
def onCycle (g : Field) (r i : ℕ) : Field :=
  if i = r then g else 0

lemma smooth_onCycle (g : Field) (r i : ℕ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (onCycle g r i) := by
  unfold onCycle
  split
  · exact hg
  · exact contDiff_const

lemma cost_kick (t : ℝ) (g : Field) (k : ℕ) (x : X) :
    jnorm k (kick t g) x = jnorm k g (x + -tx t 0) := by
  rw [kick, jnorm_neg, jnorm_comp_add_right]

lemma kick_at {s : Plant P} {g : Field} (ho : 0 < s.o) (hT : 4*s.o < s.T)
    (hp : Pulse s g) (r i : ℕ) {x : X} (hx : x 0 ∈ Icc 0 s.T) :
    onCycle g r i =ᶠ[𝓝 x] fun y => -(kick (r*s.T) g (y + tx (i*s.T) 0)) := by
  simp only [kick, Pi.neg_apply, neg_neg, onCycle]
  split
  · rename_i e
    simp only [e, add_neg_cancel_right]; exact EventuallyEq.refl ..
  rename_i ne
  let t (y : X) := y 0 + i*s.T + -(r*s.T)
  have c : Continuous t := ((continuous_apply _).add continuous_const).add continuous_const
  have pos : 0 < s.T := by linarith only [ho, hT]
  have v : x ∉ t ⁻¹' Icc (s.o/8) (s.o/2) := by
    rintro ⟨h₁, h₂⟩
    dsimp only [t] at h₁ h₂
    rcases lt_or_gt_of_ne ne with e | e
    · have : (i:ℝ) + 1 ≤ r := by exact_mod_cast e
      linarith only [mul_le_mul_of_nonneg_right this pos.le, hx.2, h₁, ho]
    · have : (r:ℝ) + 1 ≤ i := by exact_mod_cast e
      linarith only [mul_le_mul_of_nonneg_right this pos.le, hx.1, h₂, hT, ho]
  filter_upwards [(isClosed_Icc.preimage c).isOpen_compl.mem_nhds v] with y hy
  symm
  by_contra nz
  apply hy
  simpa only [Pi.add_apply, Pi.neg_apply, tx_zero, mem_preimage, t] using hp.supp _ nz

variable [Clock] [Scale] {s : Hy (Plant P)} {S : Setting s}

def Far (x : Hy ℝ) : Prop :=
  ∃ c : Hy ℝ, Std YY c ∧ Ev (0 < c) ∧ Ev (x ≤ -c*L ∨ L^4 ≤ x)

/-- Pulse experiment at a chosen accuracy target. -/
structure Experiment (S : Setting s) (g : Hy Field) (r K : Hy ℕ) where
  n : Hy ℕ
  v : Hy Field
  alive : Alive (r*s.T)
  std : Std YY n
  target : Std YY K
  size : Ev (K + (s.j+1)*s.j + 3 ≤ n)
  pulse : Ev (Pulse s g)
  result (x : Hy X) : x 0 - r*s.T ≲[powb] 1 → Ev (rad (sp x) ≤ 0.132) →
    Ev (ContDiffAt ℝ ∞ v x ∧ ContDiffAt ℝ ∞ (v-S.v) x) ∧
    jnorm (s.j+1) (v-S.v) x ≲[sub] hh^(3*n) ∧
    jnorm (s.j-1) (S.A v - hh^(4*n) • kick (r*s.T) g) x ≺[powb] 1 ∧
    (Far (x 0 - r*s.T) → jnorm (s.j+1) (v-S.v) x ≺[powb] 1)

variable {g : Hy Field} {r K : Hy ℕ}

lemma experiment [ClockOK] (hy : Alive (r*s.T)) (hp : Ev (Pulse s g)) {B N : Hy ℕ}
    (bd : Ev (PulseBound hh g B N)) (hB : Std YY B) (hN : ¬Std YY N)
    (hK : Std YY K) :
    Nonempty (Experiment S g r K) := by
  have sm : Ev (ContDiff ℝ ∞ (kick (r*s.T) g)) :=
    hp.mono fun w => (w.smooth.comp (contDiff_id.add contDiff_const)).neg
  have l : Ev (s.T ≤ Real.sqrt L) := by ugrow [S.same_T, hy.ok.one_strict_L, hy.ok.L_pos]
  have supp : Ev (∀ x, kick (r*s.T) g x ≠ 0 → |x 0 - r*s.T| ≤ Real.sqrt L) := by
    filter_upwards [l, hp, S.pos_o, S.period] with _ l hp o t x hx
    simp only [kick, Pi.neg_apply, ne_eq, neg_eq_zero] at hx
    obtain ⟨h₁, h₂⟩ := hp.supp _ hx
    simp only [Pi.add_apply, Pi.neg_apply, tx_zero] at h₁ h₂
    rw [abs_le]; constructor <;> linarith only [o, t, l, h₁, h₂]
  have cost (k : Hy ℕ) (hk : Std YY k) :
      Ev (∀ x, jnorm k (kick (r*s.T) g) x ≤ (hh^(B+k))⁻¹) := by
    filter_upwards [bd, not_std_iff.mp hN k hk] with _ w e x
    rw [cost_kick]
    exact w k e.le _
  have hj : Std YY (s.j+1) := by ustd [S.stJ]
  obtain ⟨n, st, sz, v, z⟩ := S.drive _ hy _ sm supp ⟨B, hB, cost⟩ (s.j+1) (K + (s.j+1)*s.j + 3)
    hj (by ustd [S.stJ, hK])
  refine ⟨⟨n, v, hy, st, hK, sz, hp, fun x sh sp => ?_⟩⟩
  obtain ⟨a, b, c⟩ := z x sh sp
  obtain ⟨d, e⟩ := S.close x (hy.shift sh) sp
  have tri : Ev (0 ≤ jnorm (s.j+1) (v-S.v) x ∧ jnorm (s.j+1) (v-S.v) x ≤
      jnorm (s.j+1) (v-S.u) x + jnorm (s.j+1) (S.u-S.v) x) := by
    filter_upwards [a, d] with _ a d
    rw [← sub_add_sub_cancel v S.u S.v]
    exact ⟨jnorm_nonneg .., jnorm_add ((a.1.sub d.1).of_le toInfty) ((d.1.sub d.2).of_le toInfty)⟩
  refine ⟨filter_all _ => ⟨(¡a).1, (¡a).1.sub (¡d).2⟩, ?_, ?_, ?_⟩
  · have st' : Std YY (3*n) := by ustd [st]
    have bd' := (ev_and.mp a).2
    -- add the tiny error
    ugrow [tri, bd', e _ hj, powSame hy.ok st', sub_le_powb]
  · refine fun ge => b (ge.trans ?_)
    exact powb.of_bound (.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (jnorm_mono (by omega))))
  · rintro ⟨w, hw, p, f⟩
    ugrow [tri, c w hw p f, e _ hj]

namespace Experiment
variable (e : Experiment S g r K)

def raw : Hy (ℕ → Field) := fun i => pull s.T i (e.v-S.v)
def sc : Hy ℝ := hh^(4*e.n)
def d : Hy ℝ := hh^(3*e.n) / hh
def solution : Hy (ℕ → Field) := fun i => e.sc⁻¹ • e.raw i

include e in
lemma ok : Scale.Ok := e.alive.ok

lemma scPos : Ev (0 < e.sc) := powPos e.ok _
lemma scSame : e.sc ≐[powb] 1 := powSame e.ok (by ustd [e.std])
lemma dPos : Ev (0 < e.d) := filter_all _ => div_pos ¡(powPos e.ok (3*e.n)) ¡e.ok.pos
lemma dSame : e.d ≐[powb] 1 := by
  unfold d
  have st : Std YY (3*e.n) := by ustd [e.std]
  have h : hh ≐[powb] 1 := by simpa using powSame e.ok (.const 1)
  ugrow [powSame e.ok st, h]
lemma dSmall : e.d ≺[sub] 1 := by
  have st : Std YY (3*e.n) := by ustd [e.std]
  have lt := powStrict (m := 1) e.ok st (e.size.mono fun h => by omega)
  unfold d; ugrow [lt]

variable {i : Hy ℕ} (hi : i*s.T - r*s.T ≲[powb] 1)

include hi

lemma shift (S : Setting s) {y : Hy X} (hy : Ev (y ∈ slab s.I)) :
    (y + tx (i*s.T) 0 : X) 0 - r*s.T ≲[powb] 1 := by
  have b : Ev (|y 0| ≤ 2*s.T) := by
    filter_upwards [hy, S.pos_o, S.period] with _ w o t
    obtain ⟨l, u⟩ := w
    rw [abs_le]; constructor <;> linarith only [o, t, l, u]
  simp only [Pi.add_apply, tx_zero, add_sub_assoc]
  ugrow [b, S.same_T, hi, level_le_powb]

lemma pulled (x : Hy X) (hx : Ev (x ∈ slab s.I)) :
    Ev (ContDiffAt ℝ ∞ (e.raw i) x ∧ jnorm (s.j+1) (e.raw i) x ≤ e.d) ∧
    (Ev (x 0 = 0) → Far (i*s.T - r*s.T) → jnorm (s.j+1) (e.raw i) x ≺[powb] 1) := by
  have c : Ev (clip x ∈ slab s.I) := by
    filter_upwards [hx] with _ h
    rwa [clip, show ∀ y, tx (x 0) y ∈ slab s.I ↔ x ∈ slab s.I from fun _ => Iff.rfl]
  have sp : Ev (rad (sp (clip x + tx (i*s.T) 0)) ≤ 0.132) := by
    apply Ev.of_forall; intro _
    rw [clip, sp_add, sp_tx, sp_tx, add_zero]
    exact (clipRad_lt (by norm_num) (by norm_num) _).le
  obtain ⟨a, b, _, n⟩ := e.result _ (shift hi S c) sp
  obtain ⟨C, st, z⟩ := extract (.of_forall
    (pull_bound (s.j+1) (-2*s.o) (s.T+2*s.o))) (by ustd [S.tests.hardware, S.stJ])
  have le : Ev (0 ≤ jnorm (s.j+1) (e.raw i) x ∧ jnorm (s.j+1) (e.raw i) x ≤
      C * jnorm (s.j+1) (e.v-S.v) (clip x + tx (i*s.T) 0)) :=
    filter_all _ => ⟨jnorm_nonneg .., (¡z) _ _ _ _ ¡hx (¡a).2⟩
  constructor
  · refine (a.mono fun w => pull_smooth w.2).and ?_
    unfold d
    ugrow [le, b, e.ok.strict, e.ok.pos, powPos e.ok (3*e.n), st.level_bound, level_le_sub]
  · rintro ht ⟨v, hv, p, q⟩
    have far : Far ((clip x + tx (i*s.T) 0 : X) 0 - r*s.T) := by
      refine ⟨v, hv, p, ?_⟩
      filter_upwards [ht, q] with _ ht q
      rwa [Pi.add_apply, tx_zero, clip, tx_zero, ht, zero_add]
    ugrow [le, n far, st.level_bound, level_le_powb]

lemma field :
    Ev (Regular s.I (e.raw i) ∧ ∀ x ∈ slab s.I, jnorm (s.j+1) (e.raw i) x ≤ e.d) := by
  have z : Ev (∀ x ∈ slab s.I,
      ContDiffAt ℝ ∞ (e.raw i) x ∧ jnorm (s.j+1) (e.raw i) x ≤ e.d) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => (e.pulled hi _ h).1
  exact z.mono fun w => ⟨⟨pull_per _ _ _ _, fun x h => (w x h).1.contDiffWithinAt⟩,
    fun x h => (w x h).2⟩

lemma regular : Ev (Regular s.I (e.solution i)) :=
  (e.field hi).mono fun w => w.1.const_smul _

lemma err {rad0 : Hy ℝ} (ag : Ev (Agrees s i S.v S.A rad0)) :
    Ev (s.Small rad0 0 (e.raw i) → ∀ x ∈ region s,
      jnorm (s.j-1) (s.W.resid (s.param i 0 (e.raw i)) (e.raw i) -
        e.sc • onCycle g r i) x ≤ e.d^2) := by
  have agree : Ev (∀ x : X, x 0 ∈ s.I ∧ rad (sp x) < 0.1312 →
      ContDiffAt ℝ ∞ e.v (x + tx (i*s.T) 0) ∧
      e.raw i x = (e.v-S.v) (x + tx (i*s.T) 0)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have z := e.result _ (shift hi S (ev_and.mp hx).1) (by
      filter_upwards [hx] with _ w
      rw [sp_add, sp_tx, add_zero]; exact w.2.le.trans (by norm_num))
    filter_upwards [z.1, hx] with _ z w
    exact ⟨z.1, congrArg (fun y => (e.v-S.v) (y + tx (i*s.T) 0)) (clip_eq w.2.le)⟩
  refine ev_imp.mpr fun sm => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hi' : Ev (x ∈ slab s.I) :=
    filter_all _ => (¡S.range).slab ((region_properties s ¡S.pos_o).2 ¡hx).1
  have negl := (e.result _ (shift hi S hi') (by
    filter_upwards [hx] with _ w
    rw [sp_add, sp_tx, add_zero]; exact w.2.trans (by norm_num))).2.2.1
  have le : Ev (jnorm (s.j-1) (S.A e.v - hh^(4*e.n) • kick (r*s.T) g)
      (x + tx (i*s.T) 0) ≤ e.d^2) := by ugrow [negl, e.dSame]
  filter_upwards [le, ag, agree, sm, hx, hi', e.pulse, S.pos_o, S.period] with _ l a w sm hx hi p o t
  have eq : s.W.resid (s.param i 0 (e.raw i)) (e.raw i) - e.sc • onCycle g r i =ᶠ[𝓝 x]
      -(fun y => (S.A e.v - e.sc • kick (r*s.T) g) (y + tx (i*s.T) 0)) := by
    have sp : ∀ᶠ y in 𝓝 x, rad (SmoothBranching.sp y) < 0.1312 :=
      ((continuous_rad.comp continuous_sp).continuousAt).eventually
        (gt_mem_nhds (hx.2.trans_lt (by norm_num)))
    filter_upwards [kick_at o t p r i hx.1, (isOpen_slab s.isOpen_I).mem_nhds hi, sp]
      with y h hy v
    simp only [Pi.sub_apply, Pi.smul_apply, h, smul_neg, Pi.neg_apply, a _ _ sm w _ ⟨hy, v⟩]
    abel
  rw [jnorm_congr eq, jnorm_neg, jnorm_comp_add_right]; exact l

omit hi

/-- Scaling pays for all losses. -/
lemma paid {A : Hy ℝ} (st : Std YY A) :
    Ev (let B := (hh ^ ((s.j+1)*s.j))⁻¹
        e.sc⁻¹ * (rootVolume s * ((2+2*A*B) + pc (s.j-1) * (1+2*A*B)) * e.d^2) ≤ hh^K) := by
  have vl : Std YY (rootVolume s) := by
    unfold rootVolume Plant.J; ustd [S.tests.hardware]
  have p : Std YY (pc (s.j-1)) := by ustd [S.stJ]
  let f : Hy ℕ := (s.j+1)*s.j
  have top : 1 ≲[sub] (hh^f)⁻¹ := by
    have l : Ev (hh^f ≤ 1) := filter_all _ =>
      pow_le_one₀ (¡e.ok.pos).le (¡e.ok.lt_one).le
    ugrow [l, powPos e.ok f]
  have coeff : rootVolume s *
      ((2+2*A*((hh^f)⁻¹)) + pc (s.j-1)*(1+2*A*((hh^f)⁻¹))) ≲[sub] (hh^f)⁻¹ := by
    ugrow [vl.level_bound, p.level_bound, st.level_bound, level_le_sub, top]
  have gain : e.sc⁻¹ * (hh^f)⁻¹ * e.d^2 ≺[sub] hh^K := by
    unfold sc d
    have lt : Ev (K + 4*e.n + f + 2 < 3*e.n*2) := by
      unfold f; exact e.size.mono fun h => by omega
    have gap := powStrict e.ok (by ustd [e.std]) lt
    have exp : Ev ((hh^(3*e.n))^2 = hh^(3*e.n*2) ∧ hh^K * hh^(4*e.n) * hh^f * hh^2 =
        hh^(K + 4*e.n + f + 2)) :=
      .of_forall ⟨(pow_mul ..).symm, by simp only [pow_add]⟩
    ugrow [gap, exp]
  change Ev (e.sc⁻¹ * (rootVolume s *
    ((2+2*A*((hh^f)⁻¹)) + pc (s.j-1)*(1+2*A*((hh^f)⁻¹))) * e.d^2) ≤ hh^K)
  ugrow [gain, coeff, powPos e.ok K]

include hi

lemma residual [ClockOK] [FiniteDimensional ℝ P] {p : Hy (X → M4)}
    (hp : Ev (Pert s s.j p (s.ε i))) :
    Ev (Gauge.L2 (volume.restrict (region s))
      (jnorm (s.j-1) (s.L i p (e.solution i) - onCycle g r i)) (hh^K)) := by
  have ai := e.alive.shift hi
  have ep : Ev (s.ε i ≤ e.d) := by ugrow [S.negl_eps i ai, e.dSame, e.dPos]
  have cf := S.tests.coeff i ai s.j S.stJ
  have st : Std YY (s.j-1) := by ustd [S.stJ]
  obtain ⟨q, C, sq, sC, c⟩ := S.tests.sensor i ai.late _ st
  have t : Ev (∃ ρ > 0, ∃ A > 0, Taylor s.W S.f.compact s.j C ρ A) :=
    filter_all _ => taylor s.W (¡S.tests.valid).compact (¡S.tests.valid).dom ¡S.order (¡c).2.1
  obtain ⟨ρ, sρ, t⟩ := extract t (by ustd [S.tests.hardware, S.tests.frame, S.stJ, sC])
  obtain ⟨A, sA, a⟩ := extract (ev_and.mp t).2 (by ustd [S.tests.hardware, S.tests.frame, S.stJ, sC, sρ])
  have small : Ev (e.d ≤ q ∧ e.d ≤ ρ) := by
    have pq := (ev_and.mp c).1
    have pt := (ev_and.mp t).1
    ugrow [pq, pt, stdSame sq pq, stdSame sρ pt, e.dSmall, level_le_sub]
  have defect : Ev (∀ x ∈ slab s.I, jnorm (s.j-1) (s.defect i) x ≤ e.d^2) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    ugrow [S.tests.residual i ai _ st x hx, e.dSame]
  have err := e.err hi (c.mono fun w => w.2.2.2.2)
  have half : Ev (2*hh ≤ 1) := by ugrow [e.ok.strict]
  filter_upwards [S.tests.valid, S.order, cf, c, a, small, defect, e.dPos, e.scPos, e.field hi,
    err, e.pulse, hp, ep, e.paid sA, half, e.ok.pos, e.ok.lt_one] with
    _ valid j cf c a small defect pd psc w err pulse hp ep cost half pos lt
  refine (linearize valid j cf ?_ defect c.2.2.1 c.2.2.2.1 a.2 a.1 ?_
    pd small.1 small.2 psc w.1 w.2 (smooth_onCycle _ r i pulse.smooth) err
    hp.regular (hp.small.trans ep)).lmono cost
  · intro x hx
    have bound := (jnorm_mono (Nat.sub_le _ 1)).trans
      (cf.high s.j ⟨by omega, le_rfl⟩ x hx)
    rw [pow_mul, ← inv_pow]
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (jnorm_nonneg ..))
    have one : 1 ≤ (hh^s.j)⁻¹ := (one_le_inv₀ (pow_pos pos _)).mpr (pow_le_one₀ pos.le lt.le)
    refine (add_le_add one bound).trans ?_
    rw [pow_succ, mul_inv, ← mul_two]
    exact mul_le_mul_of_nonneg_left ((le_inv_comm₀ (by norm_num) pos).mpr
      (by rw [← one_div]; exact (le_div_iff₀ (by norm_num)).mpr (by rwa [mul_comm]))) (by positivity)
  · positivity

def seam : Hy (ℕ → Datum) := fun i => cut s.χ (state (e.solution i) 0)

omit hi

lemma seam_next : Ev (∀ i, e.seam (i+1) = s.reset (e.solution i)) := by
  apply Ev.of_forall
  intro _ i
  unfold seam Plant.reset solution raw
  rw [state_const_smul, state_const_smul, pull_state]

lemma agrees : Ev (∀ i, Agree (state (e.solution i) 0) (e.seam i)) := by
  filter_upwards [S.cutoff] with _ c i y hy
  have h (w : Z) : w = s.χ y • w := by rw [c.2.2 y hy, one_smul]
  exact ⟨h _, h _⟩

end Experiment

omit [Scale] in
lemma Setting.reg (S : Setting s) : Ev (Reg s.χ) :=
  S.cutoff.mono fun c => ⟨c.2.1, c.1⟩

omit [Scale] in
lemma Setting.zero (S : Setting s) : Ev ((0 : ℝ) ∈ s.I) :=
  filter_all _ => (¡S.range).subset (s.zero_mem_J ¡S.pos_o ¡S.period)

omit [Scale] in
lemma Setting.final (S : Setting s) : Ev (s.T ∈ s.I) :=
  filter_all _ => (¡S.range).subset (s.T_mem_J ¡S.pos_o ¡S.period)

omit [Clock] [Scale] in
lemma atWitness (m : ℕ) (w : Field) :
    ∃ y, atNorm m w 0 ≤ 2 * jnorm (m+1) w (tx 0 y) := by
  by_contra! h
  have : atNorm m w 0 ≤ atNorm m w 0 / 2 :=
    atNorm_le_bound fun y => (jnorm_mono (Nat.le_succ _)).trans (by linarith only [h y])
  linarith only [this, h 0, jnorm_nonneg (m+1) w (tx 0 0)]

namespace Experiment
variable (e : Experiment S g r K) {i : Hy ℕ} (hi : i*s.T - r*s.T ≲[powb] 1)
include hi

lemma good : Ev (GoodState (e.seam i)) :=
  filter_all _ => ((¡(e.regular hi)).state s.isOpen_I ¡S.zero).cut ¡S.reg

lemma endpoint :
    energy s.j (e.seam i) ≲[powb] 1 ∧
    (Far (i*s.T - r*s.T) → energy s.j (e.seam i) ≺[powb] 1) := by
  obtain ⟨y, w⟩ := ev_exists.mp (.of_forall (atWitness s.j (e.raw i)))
  obtain ⟨C, st, c⟩ := extract (S.reg.mono fun w => w.bound s.j)
    (by ustd [S.stCut, S.stJ])
  have hx : Ev (tx 0 y ∈ slab s.I) := S.zero
  have le : Ev (0 ≤ energy s.j (e.seam i) ∧ energy s.j (e.seam i) ≤
      2^s.j * C * (e.sc⁻¹ * (2 * (2 * jnorm (s.j+1) (e.raw i) (tx 0 y))))) := by
    filter_upwards [S.zero, S.reg, S.order, e.regular hi, e.scPos, e.field hi, c, w]
      with _ z χ j u sc h c w
    refine ⟨energy_nonneg .., ((u.state s.isOpen_I z).energy_cut χ c).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity)
        ((jnorm_nonneg ..).trans (c 0))))⟩
    unfold solution
    rw [state_const_smul, (h.1.state s.isOpen_I z).energy_smul, abs_of_pos (inv_pos.mpr sc)]
    exact mul_le_mul_of_nonneg_left ((h.1.energy_le s.isOpen_I z (by omega)).trans
      (mul_le_mul_of_nonneg_left w (by norm_num))) (inv_nonneg.mpr sc.le)
  obtain ⟨jet, f⟩ := e.pulled hi _ hx
  have b : Std YY ((2:ℝ)^s.j) := by ustd [S.stJ]
  constructor
  · ugrow [le, (ev_and.mp jet).2, e.dSame, e.scSame, b.level_bound, st.level_bound, level_le_powb,
      show Ev (0 ≤ jnorm (s.j+1) (e.raw i) (tx 0 y)) from .of_forall (jnorm_nonneg ..)]
  · intro far
    ugrow [le, f (.of_forall rfl) far, e.scSame, b.level_bound, st.level_bound, level_le_powb]

end Experiment

variable [ClockOK] {a b : Hy ℕ} {p : Hy Perturbation}

omit [ClockOK] in
lemma Block.bigger {S : Setting s} (h : Block S p a b)
    {r i : Hy ℕ} (hr : Ev (r ∈ Icc a b)) (hi : Ev (i ∈ Icc a (b+1))) :
    i*s.T - r*s.T ≲[powb] 1 := by
  have v := h.last.shift i (filter_all _ => ⟨(¡h.first).1.trans (¡hi).1, (¡hi).2⟩)
  have w := h.last.shift r (h.mem hr)
  simpa only [sub_sub_sub_cancel_right] using
    (show (i*s.T - b*s.T) - (r*s.T - b*s.T) ≲[powb] 1 from by ugrow [v, w])

/-- Realization of an injection q by a single trajectory of seam states z.
Costs polynomial now, negligible far away. -/
lemma impulse [FiniteDimensional ℝ P] (h : Block S p a b)
    {step : Hy Ops} {E B N : Hy ℕ} (har : Harvest s p a b step E)
    (hr : Ev (r ∈ Icc a b)) (hK : Std YY K)
    (hp : Ev (Pulse s g)) (bd : Ev (PulseBound hh g B N)) (hB : Std YY B) (hN : ¬ Std YY N)
    {q : Hy Datum}
    (inj : Ev (Injects s r (p r) (step r) ((hh^E)⁻¹) (hh^K) g q)) :
    ∃ z : Hy (ℕ → Datum),
      Ev (∀ i ∈ Icc a (b+1), GoodState (z i)) ∧
      Ev (∀ i ∈ Icc a b,
        energy s.j (z (i+1) - step i (z i) - if i = r then q else 0) ≤ 2*hh^K) ∧
      ∀ i : Hy ℕ, Ev (i ∈ Icc a (b+1)) →
        energy s.j (z i) ≲[powb] 1 ∧
        (Far (i*s.T - r*s.T) → energy s.j (z i) ≺[powb] 1) := by
  obtain ⟨e⟩ := experiment (S := S) (h.alive hr) hp bd hB hN
    (show Std YY (E+K) from by ustd [har.cost, hK])
  refine ⟨e.seam, ev_forall.mpr fun _ => ev_imp.mpr fun hi => e.good (h.bigger hr hi),
    ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_, fun _ hi => e.endpoint (h.bigger hr hi)⟩
  have sh := h.bigger hr (hi.mono fun x => ⟨x.1, x.2.trans (Nat.le_succ _)⟩)
  have cost := e.residual sh (hi.mp (h.pert.all i))
  filter_upwards [cost, e.seam_next, e.regular sh, e.agrees, e.good sh,
    hi.mp (har.steps.all i), inj, h.ok.pos] with _ c sn reg agr good stepI j pos
  have y : (hh^E)⁻¹ * hh^(E+K) = hh^K := by
    rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_pos pos _).ne', one_mul]
  rw [sn, two_mul]
  unfold onCycle at c
  split at c
  · rename_i eq
    rw [ite_eq_left eq]
    rw [← eq] at j
    exact (j _ _ _ reg good (agr i) c).trans (by rw [y])
  · rename_i ne
    rw [ite_eq_right ne]
    exact (stepI.interior _ _ _ reg good (agr i) c).trans
      (by rw [y]; exact add_le_add_right (pow_pos pos _).le _)

end

/-! ## Recurrence estimates

Only homogeneous gains on suffixes are needed. We first give elementary
finite-block estimates: telescoping errors measured with a bound on suffix
gains, and near-sharpness of some such bound.
-/

section

variable {s : Plant P} {a b : ℕ} {p : Perturbation}
  {step : Ops} {C : ℝ}

/-- A system of steps. -/
def Steps (s : Plant P) (p : Perturbation) (step : Ops) (a b : ℕ) (C : ℝ) :=
  ∀ i ∈ Icc a b, Step s i (p i) (step i) C

def Gain (j : ℕ) (step : Ops) (i k : ℕ) (m : ℝ) :=
  ∀ d, GoodState d → energy j d ≤ 1 → energy j (orbit step i d k) ≤ m

def Control (j : ℕ) (step : Ops) (a b : ℕ) (m : ℝ) :=
  1 ≤ m ∧ ∀ i ∈ Icc a b, Gain j step i (b+1) m

lemma orbit_self (step : Ops) (i : ℕ) (d : Datum) : orbit step i d i = d := by
  cases i with
  | zero => rw [orbit]
  | succ _ => rw [orbit, ite_eq_right (by omega)]

lemma orbit_next {i k : ℕ} (h : i ≤ k) (d : Datum) :
    orbit step i d (k+1) = step k (orbit step i d k) := by rw [orbit, ite_eq_left h]

lemma orbit_later {i k : ℕ} (h : i+1 ≤ k) (d : Datum) :
    orbit step i d k = orbit step (i+1) (step i d) k := by
  induction k, h using Nat.le_induction with
  | base => rw [orbit_next le_rfl, orbit_self, orbit_self]
  | succ k hk ih => rw [orbit_next (by omega), ih, orbit_next hk]

namespace Steps
variable (st : Steps s p step a b C) {i k : ℕ}
  (ai : a ≤ i) (ik : i ≤ k) (kb : k ≤ b+1) {d d' : Datum} (hd : GoodState d)
include st ai ik kb hd

lemma good : GoodState (orbit step i d k) := by
  induction k, ik using Nat.le_induction with
  | base => rwa [orbit_self]
  | succ k ik ih =>
    rw [orbit_next ik]
    exact (st k ⟨ai.trans ik, by omega⟩).good (ih (by omega))

lemma smul (c : ℝ) :
    orbit step i (c • d) k = c • orbit step i d k := by
  induction k, ik using Nat.le_induction with
  | base => rw [orbit_self, orbit_self]
  | succ k ik ih =>
    rw [orbit_next ik, orbit_next ik, ih (by omega)]
    exact (st k ⟨ai.trans ik, by omega⟩).smul (st.good ai ik (by omega) hd) c

lemma sub (hd' : GoodState d') :
    orbit step i (d-d') k = orbit step i d k - orbit step i d' k := by
  induction k, ik using Nat.le_induction with
  | base => rw [orbit_self, orbit_self, orbit_self]
  | succ k ik ih =>
    rw [orbit_next ik, orbit_next ik, orbit_next ik, ih (by omega)]
    exact (st k ⟨ai.trans ik, by omega⟩).sub
      (st.good ai ik (by omega) hd) (st.good ai ik (by omega) hd')

lemma bound {m : ℝ} (h : Gain s.j step i k m) :
    energy s.j (orbit step i d k) ≤ m * energy s.j d := by
  rcases (energy_nonneg s.j d).eq_or_lt with z|pos
  · have ez := hd.eq_zero z.symm.le
    have l := st.smul ai ik kb hd 0
    rw [zero_smul, zero_smul] at l
    rw [ez, l, energy_zero, mul_zero]
  have l := h _ (hd.smul (energy s.j d)⁻¹) (by
    rw [hd.energy_smul, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne'])
  rw [st.smul ai ik kb hd, (st.good ai ik kb hd).energy_smul,
    abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos, mul_comm] at l
  exact l

lemma end_bound {m : ℝ} (h : Control s.j step a b m) (endpt : k = b+1) :
    energy s.j (orbit step i d k) ≤ m * energy s.j d := by
  rcases ik.eq_or_lt with rfl|lt
  · rw [orbit_self]; exact le_mul_of_one_le_left (energy_nonneg ..) h.1
  · subst k; exact st.bound ai ik kb hd (h.2 _ ⟨ai, by omega⟩)

omit ai ik kb hd

lemma sharp {G : ℝ} (g : 1 ≤ G)
    (one : ∀ i ∈ Icc a b, Gain s.j step i (i+1) G) :
    ∃ m, Control s.j step a b m ∧ ¬Control s.j step a b (m/2) := by
  have growth {i k : ℕ} (ai : a ≤ i) (ik : i ≤ k) (kb : k ≤ b+1) :
      Gain s.j step i k (G^(k-i)) := by
    intro d hd w
    induction k, ik using Nat.le_induction with
    | base => simpa [orbit_self]
    | succ k ik ih =>
      have l := st.bound (ai.trans ik) (Nat.le_succ _) kb
        (st.good ai ik (by omega) hd) (one _ ⟨ai.trans ik, by omega⟩)
      rw [orbit_next le_rfl, orbit_self] at l
      rw [orbit_next ik, Nat.succ_sub ik, pow_succ']
      exact l.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (zero_le_one.trans g))
  let A : Set ℝ := {m | Control s.j step a b m}
  have ne : A.Nonempty :=
    ⟨G^(b+1), one_le_pow₀ g, fun i hi d hd w =>
      (growth hi.1 (hi.2.trans (Nat.le_succ _)) le_rfl d hd w).trans
        (pow_le_pow_right₀ g (Nat.sub_le ..))⟩
  have lo : 1 ∈ lowerBounds A := fun _ h => h.1
  have pos := zero_lt_one.trans_le (le_csInf ne lo)
  obtain ⟨m, hm, l⟩ := exists_lt_of_csInf_lt ne (show sInf A < sInf A * 2 by linarith only [pos])
  exact ⟨m, hm, fun h => ((div_lt_iff₀ (by norm_num)).mpr l).not_ge (csInf_le ⟨1, lo⟩ h)⟩

variable {m : ℝ} (h : Control s.j step a b m)
include h

lemma telescope (ai : a ≤ i) (ib : i ≤ b+1) (z : ℕ → Datum)
    (good : ∀ l ∈ Icc i (b+1), GoodState (z l)) {D : ℝ}
    (err : ∀ l ∈ Icc i b, energy s.j (z (l+1) - step l (z l)) ≤ D) :
    energy s.j (z (b+1)) ≤ energy s.j (orbit step i (z i) (b+1)) + ↑(b+1-i) * (m*D) := by
  have t {k : ℕ} (ik : i ≤ k) (kb : k ≤ b+1) :
      energy s.j (orbit step k (z k) (b+1)) ≤
        energy s.j (orbit step i (z i) (b+1)) + ↑(k-i) * (m*D) := by
    induction k, ik using Nat.le_induction with
    | base => simp
    | succ k ik ih =>
      have ak := ai.trans ik
      have an := ak.trans (Nat.le_succ _)
      have ge := (st k ⟨ak, by omega⟩).good (good k ⟨ik, by omega⟩)
      have gn := good (k+1) ⟨by omega, kb⟩
      apply ((st.good an kb le_rfl gn).energy_tri (st.good an kb le_rfl ge) _).trans
      rw [← st.sub an kb le_rfl gn ge, ← orbit_later kb, Nat.succ_sub ik, Nat.cast_succ,
        add_mul, one_mul, ← add_assoc]
      exact add_le_add (ih (by omega))
        ((st.end_bound an kb le_rfl (gn.sub ge) h rfl).trans (mul_le_mul_of_nonneg_left
          (err k ⟨ik, by omega⟩) (zero_le_one.trans h.1)))
  simpa only [orbit_self] using t ib le_rfl

include ai hd

lemma inject {r : ℕ} (ir : i ≤ r) (rb : r ≤ b) (z : ℕ → Datum)
    (good : ∀ l ∈ Icc a (b+1), GoodState (z l)) {D : ℝ}
    (err : ∀ l ∈ Icc a b, energy s.j (z (l+1) - step l (z l) -
      if l = r then orbit step i d (r+1) else 0) ≤ D) :
    energy s.j (orbit step i d (b+1)) ≤ energy s.j (z (b+1)) +
      (m * energy s.j (z i) + ↑(b+1-i) * (m*D)) := by
  let y (l : ℕ) := if l ≤ r then z l else z l - orbit step i d l
  have ib : i ≤ b+1 := by omega
  have gy : ∀ l ∈ Icc i (b+1), GoodState (y l) := by
    intro l hl
    have g := good l ⟨ai.trans hl.1, hl.2⟩
    unfold y
    split
    · exact g
    · exact g.sub (st.good ai hl.1 hl.2 hd)
  have defy : ∀ l ∈ Icc i b, energy s.j (y (l+1) - step l (y l)) ≤ D := by
    rintro l ⟨il, lb⟩
    have e := err l ⟨ai.trans il, lb⟩
    unfold y
    rcases lt_trichotomy l r with lt|rfl|gt
    · rw [ite_eq_left (show l+1 ≤ r from lt), ite_eq_left lt.le]; rwa [ite_eq_right lt.ne, sub_zero] at e
    · rw [ite_eq_right (by omega), ite_eq_left le_rfl, sub_right_comm]; rwa [ite_eq_left rfl] at e
    · rw [ite_eq_right (by omega), ite_eq_right gt.not_ge, (st l ⟨ai.trans il, lb⟩).sub
        (good l ⟨ai.trans il, by omega⟩) (st.good ai il (by omega) hd),
        orbit_next il, sub_sub_sub_cancel_right]
      rwa [ite_eq_right gt.ne', sub_zero] at e
  have hy := st.telescope h ai ib y gy defy
  apply ((st.good ai ib le_rfl hd).energy_tri (good _ ⟨ai.trans ib, le_rfl⟩) _).trans
  unfold y at hy
  rw [ite_eq_left ir, ite_eq_right (show ¬ b+1 ≤ r by omega)] at hy
  rw [energy_sub_comm]
  exact add_le_add le_rfl (hy.trans (add_le_add
    (st.end_bound ai ib le_rfl (good _ ⟨ai, ib⟩) h rfl) le_rfl))

omit ai hd

lemma block (ab : a ≤ b) (z : ℕ → Field) {R factor G : ℝ} (cost : 0 ≤ C)
    (zero : (0:ℝ) ∈ s.I) (final : s.T ∈ s.I) (χ : Reg s.χ)
    (err : ∀ i ∈ Icc a b, Regular s.I (z i) ∧ s.err i s.j (p i) (z i) ≤ R)
    (reset : s.Resets (Icc a b) z)
    (gain : Gain s.j step a (b+1) G)
    (pos : 0 < s.ε b) (factor_ok : s.ε b * G ≤ factor)
    (force_ok : s.ε b * (↑(b+1-a) * (m*C)) ≤ 1) :
    s.ε b * energy s.j (s.reset (z b)) ≤ factor * energy s.j (state (z a) 0) + R := by
  let y (i : ℕ) := if i ≤ b then state (z i) 0 else s.reset (z b)
  have gy : ∀ i ∈ Icc a (b+1), GoodState (y i) := by
    intro i hi; unfold y; split
    · rename_i l
      exact (err i ⟨hi.1, l⟩).1.state s.isOpen_I zero
    · exact (err b ⟨ab, le_rfl⟩).1.reset final χ
  have defy : ∀ i ∈ Icc a b, energy s.j (y (i+1) - step i (y i)) ≤ C*R := by
    intro i hi
    have eq : y (i+1) = s.reset (z i) := by
      unfold y; split
      · exact reset i hi ⟨hi.1.trans (Nat.le_succ _), by assumption⟩
      · rw [show i=b by have := hi.2; omega]
    rw [eq, show y i = state (z i) 0 from ite_eq_left hi.2]
    exact ((st i hi).residual (err i hi).1).trans
      (mul_le_mul_of_nonneg_left (err i hi).2 cost)
  have e := err a ⟨le_rfl, ab⟩
  have ab' := ab.trans (Nat.le_succ _)
  have l := st.telescope h le_rfl ab' y gy defy
  unfold y at l
  rw [ite_eq_left ab, ite_eq_right (show ¬ b+1 ≤ b by omega)] at l
  apply (mul_le_mul_of_nonneg_left l pos.le).trans
  rw [mul_add]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (st.bound le_rfl ab' le_rfl
      (e.1.state s.isOpen_I zero) gain) pos.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right factor_ok (energy_nonneg ..)
  · rw [← mul_assoc m, ← mul_assoc (↑(b+1-a) : ℝ), ← mul_assoc]
    exact mul_le_of_le_one_left ((full_nonneg ..).trans e.2) force_ok

end Steps
end

/-! ## Long spans -/

namespace Block
variable [Clock] [ClockOK] [Scale] {s : Hy (Plant P)} {S : Setting s} {p : Hy Perturbation}
  {a b : Hy ℕ} (h : Block S p a b)
include h

omit [ClockOK] in
/-- Room on full intervals. -/
lemma room (i start : Hy ℕ) (st : Std YY start) (full : Ev (i = look s b)) :
    Ev ((↑start + 1)*L + L^4/s.T < ((b-i:ℕ) : ℝ)) := by
  have c : Nat.cast start + 1 ≲[β] 1 := (st.map (fun x => (x:ℝ)+1)).level_bound
  have v : Ev ((↑start + 1)*L + L^4/s.T < L^5/2) := by
    ugrow [c, h.ok.one_strict_L, h.ok.L_pos, S.same_T]
  filter_upwards [v, h.last.gap, full] with _ v g f
  rw [f]; exact v.trans_le g.2.1

variable {step : Hy Ops} {E : Hy ℕ} (har : Harvest s p a b step E) {m : Hy ℝ}
include har

omit [ClockOK] in
lemma chooseSharp :
    ∃ m : Hy ℝ, Ev (Control s.j step a b m ∧ ¬Control s.j step a b (m/2)) := by
  obtain ⟨n, B, N, _, _, _, des⟩ := har.descent 0 (.const _)
  suffices Ev (∃ m, Control s.j step a b m ∧ ¬Control s.j step a b (m/2)) from ev_exists.mp this
  filter_upwards [des, har.steps, h.ok.pos, h.ok.lt_one, h.ok.L_pos] with _ d st pos lt l
  have v : 1 ≤ (hh^B)⁻¹ := (one_le_inv₀ (pow_pos pos _)).mpr (pow_le_one₀ pos.le lt.le)
  exact Steps.sharp st v fun i hi z good w =>
    (d.2 i hi i ⟨hi.1, le_rfl⟩ z good w (by simp; positivity)).1

variable [FiniteDimensional ℝ P]

lemma key (hm : Ev (Control s.j step a b m))
    {i : Hy ℕ} (hi : Ev (i ∈ Icc a b)) {d : Hy Datum}
    (good : Ev (GoodState d)) (unit : Ev (energy s.j d ≤ 1))
    (K : Hy ℕ) (hK : Std YY K) :
    ∃ A err : Hy ℝ,
      A ≲[powb] 1 ∧ (Ev (i = look s b) → A ≺[powb] 1) ∧
      err ≲[sub] hh^K ∧
      Ev (energy s.j (orbit step i d (b+1)) ≤ A + m*err) := by
  obtain ⟨n, B, N, st, hB, hN, des⟩ := har.descent K hK
  by_cases small : Ev (((b-i : ℕ) : ℝ) ≤ (↑n+1)*L)
  · refine ⟨(hh^B)⁻¹, 0, by ugrow [powSame h.ok hB], fun full => ?_, by ugrow [], ?_⟩
    · exfalso
      apply ev_const.mp
      filter_upwards [h.room i n st full, small, S.pos_T] with _ v w t
      exact (w.trans (le_add_of_nonneg_right (by positivity))).not_gt v
    · filter_upwards [des, h.ab, hi, good, unit, small] with _ w ab hi g u v
      rw [mul_zero, add_zero]
      exact (w.2 b ⟨ab, le_rfl⟩ i hi d g u v).1

  -- Place a ramp.
  have one : Ev (1 ≤ L) := by ugrow [h.ok.one_strict_L, h.ok.L_pos]
  let r : Hy ℕ := i + ⌈(n : ℝ)*L⌉₊
  have place : Ev (i ≤ r ∧ r ∈ Icc a b ∧ ((r-i:ℕ) : ℝ) ∈ Icc (n*L) ((n+1)*L)) := by
    filter_upwards [one, ev_not.mpr small, hi, h.ok.L_pos] with _ l lt hi lp
    have eq : r-i = ⌈(n : ℝ)*L⌉₊ := Nat.add_sub_cancel_left ..
    have le : ((r-i:ℕ) : ℝ) ≤ (n+1)*L := by
      rw [eq, add_mul, one_mul]
      exact (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_right l _)
    have lt' := Nat.cast_lt.mp (le.trans_lt (not_le.mp lt))
    have ir : i ≤ r := Nat.le_add_right ..
    exact ⟨ir, ⟨hi.1.trans ir, by omega⟩, by rw [eq]; exact Nat.le_ceil _, le⟩
  have call : Ev (∃ g, Pulse s g ∧ PulseBound hh g B N ∧
      Injects s r (p r) (step r) ((hh^E)⁻¹) (hh^K) g (orbit step i d (r+1))) := by
    filter_upwards [des, place, hi, good, unit] with _ w y hi g u
    exact (w.2 _ y.2.1 _ ⟨hi.1, y.1⟩ _ g u y.2.2.2).2 y.2.2.1
  rw [ev_exists] at call
  obtain ⟨g, call⟩ := call
  rw [ev_and, ev_and] at call
  obtain ⟨z, gz, ez, endpoint⟩ := impulse h har (r := r) (place.mono fun w => w.2.1)
    hK call.1 call.2.1 hB hN call.2.2

  have first : energy s.j (z i) ≺[powb] 1 := by
    apply (endpoint i (hi.mono fun w => ⟨w.1, w.2.trans (Nat.le_succ _)⟩)).2
    refine ⟨s.T, S.stT, S.pos_T, ?_⟩
    filter_upwards [place, des, h.ok.L_pos, S.pos_T] with _ y des l t
    left
    have v := (le_mul_of_one_le_left l.le (Nat.one_le_cast.mpr des.1)).trans y.2.2.1
    rw [Nat.cast_sub y.1] at v
    linarith only [mul_le_mul_of_nonneg_right v t.le]
  have last := endpoint (b+1) (h.ab.mono fun ab => ⟨ab.trans (Nat.le_succ _), le_rfl⟩)
  refine ⟨energy s.j (z (b+1)), energy s.j (z i) + ↑(b+1-i) * (2*hh^K), last.1,
    fun full => last.2 ?_, ?_, ?_⟩
  · refine ⟨1, .const _, .of_forall one_pos, ?_⟩
    filter_upwards [place, hi, h.room i n st full, S.pos_T] with _ y hi room t
    right
    have v := y.2.2.2
    rw [Nat.cast_sub y.1] at v
    rw [Nat.cast_sub hi.2] at room
    rw [← sub_mul, ← div_le_iff₀ t, Nat.cast_add, Nat.cast_one]
    linarith only [v, room]
  · ugrow [first, powSame h.ok hK, sub_le_powb, h.last.length i (h.mem hi)]
  · filter_upwards [gz, ez, hm, har.steps, hi, good, place] with _ gz ez hm st hi good y
    rw [mul_add, mul_left_comm m (↑(b+1-i) : ℝ)]
    exact Steps.inject st hi.1 good hm y.1 y.2.1.2 z gz ez

lemma polynomial :
    ∃ m : Hy ℝ, Ev (Control s.j step a b m) ∧ m ≲[powb] 1 := by
  obtain ⟨m, w⟩ := h.chooseSharp har
  rw [ev_and, ev_not] at w
  refine ⟨m, w.1, ?_⟩
  by_contra large
  have pos := w.1.mono fun w => w.1
  apply w.2
  refine ev_and.mpr ⟨by ugrow [pos, large], ?_⟩
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_forall.mpr fun d =>
    ev_imp.mpr fun good => ev_imp.mpr fun unit => ?_
  obtain ⟨A, err, p, _, q, z⟩ := h.key har w.1 hi good unit 1 (.const _)
  ugrow [p, q, z, pos, large, h.ok.strict]

lemma contract (hm : Ev (Control s.j step a b m)) (poly : m ≲[powb] 1)
    (full : Ev (a = look s b)) :
    Ev (Gain s.j step a (b+1) (1/4)) := by
  obtain ⟨x, sx, u⟩ := h.ok.moderate_iff.mp poly
  let K : Hy ℕ := ⌈1 - x⌉₊
  have sK : Std YY K := sx.map fun y => ⌈1 - y⌉₊
  have gap : hh^((K:ℝ)+x) ≺[sub] 1 := by
    refine h.ok.strict_rpow (by ustd [sK, sx]) ?_
    exact .of_forall (one_pos.trans_le (sub_le_iff_le_add.mp (Nat.le_ceil _)))
  have real : Ev (hh^K = hh^(K:ℝ)) := .of_forall (Real.rpow_natCast ..).symm
  refine ev_forall.mpr fun d => ev_imp.mpr fun good => ev_imp.mpr fun unit => ?_
  obtain ⟨A, err, _, f, q, z⟩ := h.key har hm (show Ev (a ∈ Icc a b) from
    h.ab.mono fun w => ⟨le_rfl, w⟩) good unit K sK
  have paid : m*err ≺[sub] 1 := by ugrow [q, real, u, gap, h.ok.pos]
  ugrow [paid, f full, z]

omit har

lemma finish {z : Hy (ℕ → Field)} {R : Hy ℝ}
    (err : Ev (∀ i ∈ Icc a b, Regular s.I (z i) ∧ s.err i s.j (p i) (z i) ≤ R))
    (reset : Ev (s.Resets (Icc a b) z)) :
    Ev (s.ε b * energy s.j (s.reset (z b)) ≤
      (if a = look s b then s.ε b / 4 else 1) * energy s.j (state (z a) 0) + R) := by
  obtain ⟨step, E, har, _⟩ := h.gather
  obtain ⟨m, hm, poly⟩ := h.polynomial har
  have gain : Ev (∃ G, Gain s.j step a (b+1) G ∧
      s.ε b * G ≤ if a = look s b then s.ε b/4 else 1) := by
    by_cases full : Ev (a = look s b)
    · filter_upwards [full, h.contract har hm poly full] with _ y g
      rw [ite_eq_left y]
      exact ⟨1/4, g, le_of_eq (by ring)⟩
    · have cost : Ev (s.ε b * m ≤ 1) := by ugrow [S.negl_eps _ h.last.alive, poly]
      filter_upwards [ev_not.mpr full, hm, h.ab, cost] with _ y g ab v
      rw [ite_eq_right y]
      exact ⟨m, g.2 a ⟨le_rfl, ab⟩, v⟩
  have force : Ev (s.ε b * (↑(b+1-a) * (m*(hh^E)⁻¹)) ≤ 1) := by
    have len := h.last.length a (h.mem (h.ab.mono fun ab => ⟨le_rfl, ab⟩))
    ugrow [len, S.negl_eps _ h.last.alive, poly, powSame h.ok har.cost, sub_le_powb]
  exact filter_all _ => by
    obtain ⟨G, g, v⟩ := ¡gain
    exact Steps.block ¡har.steps ¡hm ¡h.ab z (inv_nonneg.mpr (¡(powPos h.ok E)).le)
      ¡S.zero ¡S.final ¡S.reg ¡err ¡reset g ¡(S.pos_eps b) v ¡force

end Block

public theorem Setting.blocks [Clock] [ClockOK] [FiniteDimensional ℝ P]
    {s : Hy (Plant P)} (S : Setting s) : Ev (s.Blocks (look s)) := by
  unfold Plant.Blocks
  refine S.tail ?_
  intro _ b e
  refine ev_forall.mpr fun a => ev_imp.mpr fun ha =>
    ev_forall.mpr fun p => ev_forall.mpr fun z => ev_forall.mpr fun R =>
      ev_imp.mpr fun data => ev_imp.mpr fun reset => ev_imp.mpr fun seam => ?_
  have h : Block S p a b := by
    refine ⟨e, ha, data.mono fun d i hi => ?_, seam⟩
    obtain ⟨hp, _, sym, n, _⟩ := d i hi
    exact ⟨hp, sym, n⟩
  exact h.finish (data.mono fun d i hi => ⟨(d i hi).2.1, (d i hi).2.2.2.2⟩) reset

public theorem stability [Short.API] : API := by
  apply byBlocks
  intro _ _ P _ _ _ s S
  exact S.blocks

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.Long.stability

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Long
