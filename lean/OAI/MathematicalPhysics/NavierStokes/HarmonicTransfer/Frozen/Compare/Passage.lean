module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Billing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.ClosingFrozenApproximation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Frozen.Compare

open Analysis.AsymptoticField
open Set hiding center
open Packet Compact
open scoped FastCol FastPack

variable [Scale]

/-! ## Legs and travel estimates -/

section Legs
open HarmonicTransfer.Frame

/-- Which leg: through the precore (`past`) or the core (`center`). -/
inductive Leg where
  | past
  | center

namespace Leg

abbrev edge := Real.exp Ex.b
abbrev band (x : Coord) := ‖x.2 - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖

/-- Door to the left at `-length`, and we budget a leg of this length. -/
def length : Leg → 𝓡
  | past => Bc
  | center => cpowN (1.5 * Ex.b)

def reach : Leg → 𝓡 → Prop
  | past, a => ZLeft edge a
  | center, a => ¬ ZRight edge a

/-- The region of estimates: K speeds, within the length budget, through the target. -/
def range (l : Leg) : Set Coord :=
  {x | ‖z x‖ ≤ ‖l.length‖ ∧ l.reach (z x) ∧ band x}

def door (l : Leg) : Set Coord :=
  {x | z x = -l.length ∧ band x}

variable {l : Leg} {x : Coord} {a b : 𝓡}

lemma short (l : Leg) : ‖l.length‖ ≤ ‖Bc‖ := by cases l <;> tfast

lemma of_le (h : l.reach a) (hle : b ≤ a) : l.reach b := by
  cases l
  · exact ZLeft.of_le h hle
  · exact fun h' => h (h'.of_le hle)

lemma near (h : l.reach a) (hn : ZNear .narrow a b) : l.reach b := by
  cases l
  · exact (hn.left_iff (by tfast)).mpr h
  · exact mt (hn.right_iff (by tfast)).mp h

lemma patch (hx : x ∈ l.range) :
    QPatch (z x) x.2 ⊆ l.range := by
  intro y hy
  obtain ⟨hz, hq⟩ := mem_qPatch.mp hy
  have hr : Width.narrow.zMax⁻¹ ≤ ‖l.length‖ := by cases l <;> tfast
  exact ⟨hz.norm_le hr hx.1, near hx.2.1 hz, hq.shift (by tfast) hx.2.2⟩

lemma enter (l : Leg) : ZLeft edge (-l.length) :=
  ⟨by rw [norm_neg]; cases l <;> tfast, neg_lt_zero.mpr (by cases l <;> exact cpowN_pos _)⟩

lemma enter_reach (l : Leg) : l.reach (-l.length) := by
  cases l
  · exact past.enter
  · exact fun hn => center.enter.2.not_ge hn.2.le

lemma overlap : center.door ⊆ past.range := by
  intro x hx
  refine ⟨?_, hx.1.symm ▸ center.enter, hx.2⟩
  rw [hx.1, norm_neg]
  tfast

lemma reach_end (h : l.reach a) : a < 0 ∨ ‖a‖ ≤ edge := by
  cases l
  · exact .inl h.2
  rcases z_trichotomy (show 0 ≤ edge by tfast) a with h' | h' | h'
  · exact .inl h'.2
  · exact .inr h'
  · exact (h h').elim

lemma not_right (h : l.reach a) {r} (hr : edge ≤ r) : ¬ ZRight r a := by
  intro h'
  exact ((reach_end h).resolve_left h'.2.not_gt).not_gt (hr.trans_lt h'.1)

lemma weight (hx : x ∈ l.range) : pWeight x = rampWeight (t x) := by
  rw [pWeight, beamWeight_other (not_right hx.2.1 (by tfast))]
  apply rampWeight_eq
  rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  exact (hx.1.trans l.short).trans_lt (by tfast)

lemma door_subset (l : Leg) : l.door ⊆ l.range := by
  intro x hx
  exact ⟨by rw [hx.1, norm_neg], hx.1.symm ▸ l.enter_reach, hx.2⟩

lemma small_shift {w : Width} (h : ‖b - a‖ < w.zMax⁻¹) : ZNear .narrow a b := by
  apply ZNear.narrow (w := w)
  exact h.le.trans ((inv_le_inv₀ w.zMax_pos (zRate_pos ..)).mpr (zRate_le ..))

lemma range_open (l : Leg) : IsOpen l.range := by
  refine Metric.isOpen_iff.mpr fun x hx => ⟨‖B‖⁻¹, by tfast, fun y hy => patch hx ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hz : ‖z y - z x‖ ≤ ‖y - x‖ :=
    ((norm_snd_le (y - x).1.1).trans (norm_fst_le (y - x).1)).trans (norm_fst_le (y - x))
  exact ⟨small_shift (w := .wide) ((hz.trans_lt hy).trans (by tfast)),
    (norm_snd_le _).trans_lt hy⟩

lemma interval (h : ‖a‖ ≤ ‖l.length‖) (hr : l.reach a)
    (hb : b ∈ uIcc (-l.length) a) : ‖b‖ ≤ ‖l.length‖ ∧ l.reach b := by
  refine ⟨um_stay (norm_neg l.length).le ?_, ?_⟩
  · exact (norm_le_norm_of_abs_le_abs <| abs_sub_le_of_uIcc_subset_uIcc
      (uIcc_subset_uIcc_left hb)).trans (um_sub h (norm_neg _).le)
  · rcases mem_uIcc.mp hb with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact of_le hr h'
    · exact of_le l.enter_reach h'

end Leg

open Leg

/-! ### Costs -/

/-- Amplitude throughout a leg. -/
abbrev Pays (l : Leg) (f : Qpkt) (c : Cost) := WOver f pWeight l.range c

abbrev Entrance (l : Leg) (f : Qpkt) (c : Cost) := WOver f pWeight l.door c

/-- For estimates restricted to a slot (e.g. a detuning regime). -/
abbrev Single (l : Leg) (f : Qpkt) (q : 𝓡) (i : Label) (r : ℝ) :=
  ∀ x ∈ qSlab.dom, x ∈ l.range → x.2 = q →
    ‖f i x‖ ≤ (pWeight x).eval i * r

variable {l : Leg} {f g : Qpkt} {c d : Cost} {w : Width}

lemma via {R} (h : Agree R f g) (hg : WOver g pWeight R c) : WOver f pWeight R c := by
  intro x hx hr i
  rw [h i x hx hr]
  exact hg x hx hr i

lemma Pays.single (hf : Pays l f c) (q i) : Single l f q i (c.eval i) :=
  fun x hx hr _ => hf x hx hr i

lemma Pays.axial (hf : Pays l f c) (hs : CompactSym w f) :
    Pays l (dz f) (zCost.had c) :=
  fun x hx hr => ((hf.restrict (patch hr)).bill hs).dz x hx (mem_qPatch_self x)

/-- Time envelope derivative of an actual packet on the leg. -/
lemma Pays.time (hf : Pays l f c) (hs : CompactSym w f) :
    Pays l (travel f - stream f) (‖Om‖ • c) := by
  intro x hx hr i
  rw [travel_apply, stream_def, add_sub_assoc, sub_sub_cancel, Cost.eval_smul, mul_left_comm]
  exact ((hf.restrict (patch hr)).dt_add hs.t hx (mem_qPatch_self x) i).trans
    (mul_le_mul_of_nonneg_right (by cases w <;> tfast)
      ((norm_nonneg _).trans (hf x hx hr i)))

lemma Pays.frozen (hf : Pays l f c) (hs : CompactSym w f)
    (ht : Pays l (travel f) d) :
    Pays l (stream f) (d ⊔ (‖Om‖ • c)) :=
  sub_sub_cancel (travel f) (stream f) ▸ ht.sub (hf.time hs)

variable {q : 𝓡} {i : Label} {r r' : ℝ}

lemma Single.le (hf : Single l f q i r) (h : r ≤ r') : Single l f q i r' :=
  fun x hx hr e => (hf x hx hr e).trans
    (mul_le_mul_of_nonneg_left h ((pWeight x).nonneg_eval _))

/-- Propagate from the door on a single slot. -/
lemma Entrance.advance_slot (hf : Entrance l f c)
    (ht : Single l (stream f) q i r) :
    Single l f q i (max (c.eval i) (‖l.length‖ * r)) := by
  rintro x hx hr rfl
  rw [mul_max_of_nonneg _ _ ((pWeight x).nonneg_eval _), mul_left_comm _ ‖l.length‖]
  have ha : ‖z x - -l.length‖ ≤ ‖l.length‖ := by
    exact um_sub hr.1 (norm_neg _).le
  have ht' := hx.1.1.1
  have hy := hx.1.2
  let y (s : 𝓡) : Coord := (((x.1.1.1, s), x.1.2), x.2)
  have dom (s) : y s ∈ qSlab.dom := ⟨⟨⟨ht', trivial⟩, hy⟩, hx.2⟩
  have hw {s} (h : y s ∈ l.range) : pWeight (y s) = pWeight x := by
    rw [weight h, weight hr]; rfl
  have hc : y (-l.length) ∈ l.door := ⟨rfl, hr.2.2⟩
  have hb := hf _ (dom _) hc i
  rw [hw (l.door_subset hc)] at hb
  have hd := propagation ht' hy hx.2 0 (a := -l.length) (b := x.1.1.2)
    (f := f) (i := i) (M := (pWeight x).eval i * r) (by
      intro s hs
      obtain ⟨bn, br⟩ := interval hr.1 hr.2.1 hs
      have hm : y s ∈ l.range := ⟨bn, br, hr.2.2⟩
      have g := ht _ (dom _) hm rfl
      rw [hw hm, stream_at _ _ (dom s)] at g
      exact g)
  have hon := ht x hx hr rfl
  exact (norm_dechirp 0 f i x.1.1.1 x.1.2 x.2 x.1.1.2).symm.trans_le <|
    um_transfer (le_max_of_le_left ((norm_dechirp ..).trans_le hb)) hd
      (le_max_of_le_right (mul_le_mul_of_nonneg_right ha ((norm_nonneg _).trans hon)))

lemma Entrance.advance (hf : Entrance l f c) (ht : Pays l (stream f) d) :
    Pays l f (c ⊔ ‖l.length‖ • d) := by
  intro x hx hr i
  rw [Cost.eval_sup, Cost.eval_smul]
  exact hf.advance_slot (ht.single _ _) x hx hr rfl

/-! ### Detuning -/

/-- Detuning with respect to these carriers has norm at most one. -/
def Tuned (w : Width) (q : 𝓡) (i : Label) : Prop := ‖w.κ i * q - Label.ω i‖ ≤ 1

lemma Tuned.sub {j} (hi : Tuned w q i) (hj : Tuned w q j) : Tuned w q (i - j) := by
  rw [Tuned, map_sub, map_sub, sub_mul, sub_sub_sub_comm]
  exact um_sub hi hj

lemma one_le_gap (hq : ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖) : 1 ≤ ‖q - 2‖ :=
  separate_one_two (hq.trans_lt (by tfast))

lemma plate_off (w) (hq : q ∈ qBand.dom) (hr : ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖) (hi : i.isD) :
    ¬ Tuned w q i := by
  intro ht
  refine (one_le_gap hr).not_gt (hi.norm_sub_two_lt ?_)
  apply w.detuning_lt (by tfast) (norm_of_mem_qBand hq).le
  exact ht.trans_lt (by tfast)

/-- On a slot of large detuning we need not pay for length. -/
lemma off (hs : CompactSym w f) (ht : Single l (stream f) q i r)
    (h : ¬ Tuned w q i) : Single l f q i r := by
  rintro x hx hr rfl
  replace h := lt_of_not_ge h
  refine (le_mul_of_one_le_left (norm_nonneg _) h.le).trans
    (hs.frozen_gain hx (w.zMax_le.trans_lt h) ?_)
  intro y hy
  have g : setZ x y ∈ l.range := patch hr <| by
    rw [mem_qPatch, z_setZ, setZ_prod]
    exact ⟨small_shift hy, .refl _⟩
  have e : (setZ x y).2 = x.2 := by rw [setZ_prod]
  have a := ht _ (Panel.setZ_dom hx) g e
  rw [stream_at _ _ (Panel.setZ_dom hx), e, weight g, t_setZ, ← weight hr] at a
  exact a

/-- Derive a single cost by length on low, detuning on plate labels,
and a separate given estimate on K. -/
lemma past_split {cap} (hs : CompactSym w f) (hf : Pays past f cap)
    (he : Entrance past f c) (ht : Pays past (stream f) d) :
    Pays past f ⟨(c ⊔ ‖Bc‖ • d).lo, d.d, cap.k⟩ := by
  intro x hx hr i
  rcases Label.cases i with h | h | h
  · simpa only [Cost.eval_k _ h] using hf x hx hr i
  · simpa only [Cost.eval_d _ h] using
      off hs (ht.single _ i) (plate_off w hx.2 hr.2.2 h) x hx hr rfl
  · simpa only [Cost.eval_low _ h, length] using he.advance ht x hx hr i

end Legs

open Leg

/-!
## Past

In the precore the pressure estimate is particularly useful at low labels.
Obtain velocity estimates by using nonresonance for plate labels,
just the length for low labels; repeat to sharpen. Then we estimate
density phase, an essential gain here coming from detuning of the
flux interaction between K gratings and plate velocities.

We allow tiny rather than zero for upstream velocity at K labels;
that way we only need the quantitative estimates.
-/

section Past

/-! ### Comparison data -/

/-- One active bank: pressure and gratings; velocities and densities.
Here `dm` is density change relative to input (background plus injection).
`p` is the K-part model for the pressure at this engine state. -/
structure Scene where
  b : Bank
  w : Width
  p : Qpkt
  /-- Injection. -/
  g : Qpkt
  /-- Frozen grating. -/
  F : Qpkt
  -- Velocity perturbations (u,v); angular momentum (s)
  u : Qpkt
  v : Qpkt
  s : Qpkt
  dm : Qpkt

namespace Scene

/-- Observed deviation from free density. -/
def obs (x : Scene) := x.g + x.dm

/-- Particle density (just in our comparison region). -/
def m [KPop] (x : Scene) := pop x.b + x.obs

def adv (x : Scene) (f : Qpkt) := x.u * dz f + x.v * da f

/-- Error in the travel equation with model pressure gradient component `p'`. -/
def error (x : Scene) (f p' : Qpkt) := travel f + (x.adv f + p')

end Scene

abbrev ka := ‖K‖ * ‖A‖
abbrev peak := Real.exp (-0.28)
abbrev gain := Real.exp (-0.287)
/-- Bookkeeping for D-power losses. -/
abbrev loss (n : ℕ) := ‖D‖ ^ (n * 1000)
abbrev tiny := Real.exp (-1)

/-- `r` is the unit of velocity; required accuracy on K at the comparison gain scale. -/
abbrev errorCost (r : ℝ) := loss 3 • Cost.mk (‖A‖ / ‖K‖ ^ 2) ‖A‖ (r * gain)

abbrev motion := ka * loss 1
abbrev motionPast := Cost.kr tiny motion
abbrev density := ‖A‖ * loss 1

structure Runs (w : Width) (f : Qpkt) : Prop where
  compact : CompactSym w f
  cost : Pays center f (.const motion)
  pre : Pays past f motionPast

/-- Inputs to the comparison. The last three are equations: motion with small
residuals, and exact continuity. Others are rough bounds and structure. -/
structure Setting [KPop] (x : Scene) : Prop where
  p_left : Left x.p
  p_cost : Clocked x.p inputSize
  p_compact : CompactSym x.w x.p
  g_compact : CompactSym x.w x.g
  F_compact : CompactSym x.w x.F
  F_cost : Clocked x.F density
  frost : Pays center (x.g - x.F) (.const (density * gain))
  injection (l) : Pays l x.g (.const density)
  detune (i) {y} (hy : y ∈ qSlab.dom) : x.g i y ≠ 0 → Tuned x.w y.2 i
  du : Runs x.w x.u
  ds : Runs x.w x.s
  dv : Runs x.w x.v
  gap (l) : Pays l (x.v - x.s) (.const (‖A‖ * ‖eps‖))
  dm_compact : CompactSym x.w x.dm
  mass (l) : Pays l x.dm (.const density)
  u_in : Entrance past x.u (.const tiny)
  s_in : Entrance past x.s (.const tiny)
  dm_in : Entrance past x.dm (.const tiny)
  axial (l) : Pays l (x.error x.u (dz x.p)) (errorCost ka)
  angular (l) : Pays l (x.error x.s (da x.p)) (errorCost ‖A‖)
  cont (l : Leg) :
    Agree l.range (travel x.dm) (-(dz (x.m * x.u) + da (x.m * x.v)))

/-! ### Motion -/

lemma adv_cost {x : Scene} {f : Qpkt} {l} {c d e}
    (hf : Pays l f c) (hs : CompactSym x.w f)
    (hu : Pays l x.u d) (hv : Pays l x.v e) :
    Pays l (x.adv f) (d * zCost.had c ⊔ e * c) :=
  (hu.mul (hf.axial hs)).add (hv.mul hf.da)

lemma left_agree {p : Qpkt} (hp : Left p) : Agree past.range p 0 :=
  fun i _ hx hr => hp i _ hx hr.2.1.2 hr.2.1.1

lemma upstream_error {x : Scene} {f p' : Qpkt} {c} (hl : Left p')
    (h : Pays past (x.error f p') c) :
    Pays past (travel f + x.adv f) c := by
  apply via _ h
  simpa only [Scene.error, add_zero] using
    ((Agree.refl past.range (travel f)).add ((Agree.refl _ (x.adv f)).add (left_agree hl))).symm

lemma pays_left {l} {f g : Qpkt} {c d}
    (h : Pays l (f + g) c) (hg : Pays l g d) : Pays l f (c ⊔ d) := by
  simpa only [add_sub_cancel_right] using h.sub hg

abbrev preMedium := Cost.kr tiny (‖A‖ * loss 4)
abbrev preBest : Cost :=
  ⟨‖A‖ / ‖K‖ * loss 5, ‖A‖ * loss 5, tiny⟩

namespace Setting

variable [KPop] {x : Scene} (hx : Setting x)
include hx

private lemma sharpen {f : Qpkt} (run : Runs x.w f)
    (hi : Entrance past f (.const tiny))
    (h : Pays past (travel f + x.adv f) (errorCost ka)) :
    Pays past f preBest := by
  have step {c} (hf : Pays past f c) :=
    past_split run.compact run.pre hi (hf.frozen run.compact
      (pays_left h (adv_cost hf run.compact hx.du.pre hx.dv.pre)))
  have m : Pays past f preMedium := (step run.pre).mono (by cost_le)
  exact (step m).mono (by cost_le)

lemma u_pre : Pays past x.u preBest :=
  hx.sharpen hx.du hx.u_in (upstream_error hx.p_left.dz (hx.axial past))

lemma s_pre : Pays past x.s preBest :=
  hx.sharpen hx.ds hx.s_in
    (upstream_error hx.p_left.da ((hx.angular past).mono (by cost_le)))

lemma v_pre : Pays past x.v preBest := by
  have h := (hx.gap past).add hx.s_pre
  rw [sub_add_cancel] at h
  exact (h.inf hx.dv.pre).mono (by cost_le)

end Setting

/-! ### The exceptional flux -/

/-- The exceptional interaction, cheap only on tuned outputs. -/
def Scene.badFlux (x : Scene) := x.g * x.u.part Label.isD

lemma strip {l} {f : Qpkt} {c} (hf : Pays l f c) :
    Pays l (f - f.part Label.isD) ⟨c.lo, 0, c.k⟩ := by
  intro y hy hr i
  have h := hf y hy hr i
  rw [Pack.sub_apply]
  rcases Label.cases i with hi | hi | hi
  · rw [Pack.part_neg _ _ hi.not_isD, sub_zero]
    simpa only [Cost.eval_k _ hi] using h
  · rw [Pack.part_pos _ _ hi, sub_self, TrigonometricField.zero_apply, norm_zero, Cost.eval_d _ hi]
    exact (mul_zero _).ge
  · rw [Pack.part_neg _ _ hi.not_isD, sub_zero]
    simpa only [Cost.eval_low _ hi] using h

variable [KPop] {x : Scene}

lemma Setting.bad_zero (hx : Setting x) {i} {y} (hy : y ∈ qSlab.dom)
    (hr : band y) (hi : Tuned x.w y.2 i) :
    x.badFlux i y = 0 := by
  apply mul_at_zero
  rintro j k rfl
  by_cases hg : x.g j y = 0
  · rw [hg, zero_mul]
  have ht := hi.sub (hx.detune j hy hg)
  rw [add_sub_cancel_left] at ht
  have hn : ¬ k.isD := fun hk => plate_off x.w hy.2 hr hk ht
  rw [Pack.part_neg _ _ hn, TrigonometricField.zero_apply, mul_zero]

lemma Setting.bad_compact (hx : Setting x) :
    CompactSym x.w x.badFlux :=
  hx.g_compact.mul (hx.du.compact.part _)

lemma Setting.dz_bad (hx : Setting x) {i} {y}
    (hy : y ∈ qSlab.dom) (hr : y ∈ past.range) (hi : Tuned x.w y.2 i) :
    dz x.badFlux i y = 0 := by
  have h : (fun z => x.badFlux i (((y.1.1.1, z), y.1.2), y.2)) = fun _ => 0 :=
    funext fun _ => hx.bad_zero ⟨⟨⟨hy.1.1.1, trivial⟩, hy.1.2⟩, hy.2⟩ hr.2.2 hi
  have g := (cdat_ray hy.1.1.1 hy.1.2 hy.2 x.badFlux i y.1.1.2).eqn
  rwa [h, dirDerivWithin_const, eq_comm] at g

/-! ### Incoming density -/

lemma equilibrium [KPopBounds] (l) (b) : Pays l (pop b) (.onlyLow peak) := by
  apply WOver.embed (u := popFld b)
  intro y hy _
  rw [popFld_apply b hy, norm_algebraMap']
  exact ((KPopBounds.properties b).norm_le _).trans (by tfast)

lemma Setting.observation (hx : Setting x) (l) :
    Pays l x.obs (.const density) :=
  (hx.injection l).add_same (hx.mass l)

variable [KPopBounds]

lemma Setting.m_compact (hx : Setting x) : CompactSym x.w x.m :=
  (CompactSym.pop _).add (hx.g_compact.add hx.dm_compact)

abbrev massDrive :=
  loss 8 • Cost.kr (‖A‖ * ‖Om‖) (peak * ‖A‖)
abbrev massFirst := ‖A‖ / ‖K‖ * loss 9
abbrev massTuned :=
  loss 15 • Cost.kr (‖A‖ * ‖Om‖ / ‖K‖) (peak * ‖A‖)
abbrev massPre :=
  loss 16 • Cost.kr (‖A‖ * ‖Om‖) (‖A‖ / ‖K‖)

namespace Setting

variable (hx : Setting x)
include hx

lemma dm_drive : Pays past (stream x.dm) massDrive := by
  have hm : Pays past x.m _ := (equilibrium past x.b).add (hx.observation past)
  exact ((hx.mass past).frozen hx.dm_compact (via (hx.cont past)
    (((Pays.axial (hm.mul hx.u_pre) (hx.m_compact.mul hx.du.compact)).add
      (hm.mul hx.v_pre).da).neg))).mono (by cost_le)

lemma dm_first : Pays past x.dm (.const massFirst) :=
  (hx.dm_in.advance hx.dm_drive).mono (by cost_le)

lemma cheap_flux :
    Pays past (x.m * x.u - x.badFlux)
      (loss 14 • Cost.kr (‖A‖ ^ 2 / ‖K‖) (peak * ‖A‖)) := by
  have h := (hx.injection past).mul (strip hx.u_pre)
  have f := ((equilibrium past x.b).add hx.dm_first).mul hx.u_pre
  rw [Scene.badFlux, Scene.m, Scene.obs, add_comm x.g, ← add_assoc, add_mul,
    add_sub_assoc, ← mul_sub]
  exact (f.add h).mono (by cost_le)

lemma dm_tuned {q i} (hi : Tuned x.w q i) :
    Single past (stream x.dm) q i (massTuned.eval i) := by
  have hm : Pays past x.m _ := (equilibrium past x.b).add (hx.observation past)
  have h : Pays past (-(dz (x.m * x.u - x.badFlux) + da (x.m * x.v)) -
      (travel x.dm - stream x.dm)) massTuned :=
    (((hx.cheap_flux.axial ((hx.m_compact.mul hx.du.compact).sub hx.bad_compact)).add
      (hm.mul hx.v_pre).da).neg.sub (hx.dm_first.time hx.dm_compact)).mono (by cost_le)
  rintro y hy hr rfl
  have e : (-(dz (x.m * x.u - x.badFlux) + da (x.m * x.v))) i y = travel x.dm i y := by
    rw [hx.cont past i y hy hr, ContinuousLinearMap.map_sub]
    simp only [Pack.neg_apply, Pack.add_apply, Pack.sub_apply,
      TrigonometricField.neg_apply, TrigonometricField.add_apply,
        TrigonometricField.sub_apply, hx.dz_bad hy hr hi, sub_zero]
  simpa only [Pack.sub_apply, TrigonometricField.sub_apply, e, sub_sub_cancel] using h y hy hr i

/-- Incoming density: length suffices on tuned outputs (no exceptional interaction),
large detuning on the rest (with exceptional interaction). -/
lemma dm_pre : Pays past x.dm massPre := by
  intro y hy hr i
  by_cases ht : Tuned x.w y.2 i
  · refine (hx.dm_in.advance_slot (hx.dm_tuned ht)).le ?_ y hy hr rfl
    rw [← Cost.eval_smul, ← Cost.eval_sup]
    exact Cost.monotone_eval (by cost_le) i
  exact (off hx.dm_compact (hx.dm_drive.single _ _) ht).le
    (Cost.monotone_eval (by cost_le) i) y hy hr rfl

end Setting
end Past

/-!
## Center

Here we compare through two orders, integrating on the (much shorter)
center leg. The calculations are local and at K-band speeds, but require
keeping track of interactions with particles of non-K *labels* at these
speeds as well.
-/

open ContinuousLinearMap renaming map_add → ladd, map_sub → lsub, map_smul → lsmul

variable {w : Width} {f g : Qpkt} {r : ℝ} {c d : Cost}

/-! ### Integration -/

abbrev Holds (f : Qpkt) (c : Cost) := Pays center f c

lemma center_zone : center.range ⊆ zone := fun _ hx => reach_end hx.2.1

lemma holds (h : Clocked f r) : Holds f (.const r) :=
  h.toP.restrict (subset_univ _)

/-- Cost of comparing a packet to a frozen response. -/
abbrev bridge (c d e : Cost) :=
  c ⊔ ‖center.length‖ • (d ⊔ (‖Om‖ • e))

lemma comparison (hi : Pays past f c)
    (hl : Left g) (hf : CompactSym w f) {e} (hb : Holds f e)
    (h : Holds (travel f - stream g) d) :
    Holds (f - g) (bridge c d e) := by
  have h0 : Pays past (f - g) c := by
    apply via _ hi
    simpa only [sub_zero] using (Agree.refl past.range f).sub (left_agree hl)
  apply Entrance.advance (h0.restrict overlap)
  simpa only [lsub, sub_sub_sub_cancel_left] using h.sub (hb.time hf)

/-! ### Linear motion -/

/-- Driving term when comparing a velocity to its linear response. -/
lemma linear {x : Scene} {p'}
    (hs : Agree zone (stream g) (-p'))
    (he : Holds (x.error f p') c) (ha : Holds (x.adv f) d) :
    Holds (travel f - stream g) (c ⊔ d) := by
  apply via ((Agree.refl center.range (travel f)).sub (hs.mono center_zone))
  rw [Scene.error, add_comm _ p', ← add_assoc] at he
  rw [sub_neg_eq_add]
  exact pays_left he ha

abbrev uFirst := loss 6 • Cost.kr (ka * ‖eps‖) ‖A‖
abbrev slow := ‖A‖ * loss 6
abbrev sFirst := loss 8 • Cost.kr (‖A‖ * ‖eps‖) ‖A‖

variable {x : Scene}

namespace Setting

variable [KPop] (hx : Setting x)
include hx

lemma u_linear : Holds (x.u - vel x.p) uFirst := by
  have ha := adv_cost hx.du.cost hx.du.compact hx.du.cost hx.dv.cost
  exact (comparison hx.u_pre hx.p_left.vel hx.du.compact hx.du.cost
    (linear (stream_vel hx.p_left) (hx.axial center) ha)).mono (by cost_le)

lemma s_slow : Holds x.s (.const slow) := by
  have ha := adv_cost hx.ds.cost hx.ds.compact hx.du.cost hx.dv.cost
  have h := comparison hx.s_pre hx.p_left.turn hx.ds.compact hx.ds.cost
    (linear (stream_turn hx.p_left) (hx.angular center) ha)
  rw [← sub_add_cancel x.s (turn x.p)]
  exact (h.add (holds hx.p_cost.turn)).mono (by cost_le)

lemma v_slow : Holds x.v (.const slow) := by
  rw [← sub_add_cancel x.v x.s]
  exact ((hx.gap center).add hx.s_slow).mono (by cost_le)

lemma s_linear : Holds (x.s - turn x.p) sFirst := by
  have ha := adv_cost hx.s_slow hx.ds.compact hx.du.cost hx.dv.cost
  exact (comparison hx.s_pre hx.p_left.turn hx.ds.compact hx.s_slow
    (linear (stream_turn hx.p_left) (hx.angular center) ha)).mono (by cost_le)

end Setting

/-! ### Quadratic motion -/

/-- Driving term for comparison through two orders. -/
lemma quadratic {p' f₀} {e}
    (hs : Agree zone (stream g) (-(p' + vel x.p * dz f₀)))
    (he : Holds (x.error f p') c)
    (hu : Holds ((x.u - vel x.p) * dz f + vel x.p * dz (f - f₀)) d)
    (hv : Holds (x.v * da f) e) :
    Holds (travel f - stream g) (c ⊔ (d ⊔ e)) := by
  apply via ((Agree.refl center.range (travel f)).sub (hs.mono center_zone))
  rw [lsub, mul_sub, sub_mul, sub_add_sub_cancel] at hu
  have aux {G : Type} [AddCommGroup G] (t p a b s : G) :
      t - -(p + s) = t + (a + b + p) - (a - s + b) := by abel
  rw [aux _ _ (x.u * dz f) (x.v * da f)]
  exact (he.sub (hu.add hv))

/-- Add the quadratic potential to efficiently write the predictions. -/
def Scene.press (x : Scene) := x.p + kick x.p x.p
def Scene.vel (x : Scene) := Frozen.vel x.press
def Scene.turn (x : Scene) := Frozen.turn x.press

lemma half (f g : Qpkt) : (2 : 𝓒)⁻¹ • (g * f + f * g) = f * g := by
  rw [mul_comm g, ← two_smul 𝓒, inv_smul_smul₀ (by norm_num : (2 : 𝓒) ≠ 0)]

abbrev second (r : ℝ) := loss 20 • Cost.kr (r * gain) ‖A‖

namespace Setting

variable [KPop] (hx : Setting x)
include hx

lemma press_left : Left x.press := hx.p_left.add (hx.p_left.kick _)

lemma stream_velocity :
    Agree zone (stream x.vel) (-(dz x.p + vel x.p * dz (vel x.p))) := by
  have h := stream_vel hx.press_left
  rw [Scene.press, ladd dz, kick, lsmul dz, pd_mul, half] at h
  exact h

lemma stream_spin :
    Agree zone (stream x.turn) (-(da x.p + vel x.p * dz (turn x.p))) := by
  refine (stream_turn hx.press_left).trans ?_
  rw [Scene.press, ladd, kick, lsmul, da_mul, half]
  exact ((Agree.refl _ _).add ((da_vel hx.p_left).mul_left _)).neg

lemma press_compact : CompactSym x.w x.press :=
  hx.p_compact.add (hx.p_compact.kick hx.p_compact)

lemma velocity : Holds (x.u - x.vel) (second ka) := by
  have hd := quadratic hx.stream_velocity (hx.axial center)
    ((hx.u_linear.mul (hx.du.cost.axial hx.du.compact)).add
      ((holds hx.p_cost.vel).mul
        (hx.u_linear.axial (hx.du.compact.sub hx.p_compact.vel))))
    (hx.dv.cost.mul hx.du.cost.da)
  exact (comparison hx.u_pre hx.press_left.vel hx.du.compact hx.du.cost hd).mono (by cost_le)

/-- Spin through two orders; as for the axial velocity, cancel the bad advection
with the quadratic potential. -/
lemma spin : Holds (x.s - x.turn) (second ‖A‖) := by
  have hd := quadratic hx.stream_spin (hx.angular center)
    ((hx.u_linear.mul (hx.s_slow.axial hx.ds.compact)).add
      ((holds hx.p_cost.vel).mul
        (hx.s_linear.axial (hx.ds.compact.sub hx.p_compact.turn))))
    (hx.dv.cost.mul hx.s_slow.da)
  exact (comparison hx.s_pre hx.press_left.turn hx.ds.compact hx.s_slow hd).mono (by cost_le)

end Setting

/-! ### Density -/

variable [KPop]

/-- Density perturbation of first order (includes grating). -/
def Scene.incident (x : Scene) := den x.b x.p + x.F

/-- Approximation to `dm`, both orders (excludes grating). -/
def Scene.fields (x : Scene) :=
  den x.b x.press + Frozen.vel (x.incident * Frozen.vel x.p)

/-- Axial flux discrepancy. -/
def Scene.flux (x : Scene) :=
  x.m * x.u - (pop x.b * x.vel + x.incident * Frozen.vel x.p)

/-- Angular flux discrepancy (easier). -/
def Scene.swim (x : Scene) :=
  x.m * x.v - pop x.b * x.turn

lemma flux_short (x : Scene) :
    x.flux = pop x.b * (x.u - x.vel) + (x.obs * x.u - x.incident * vel x.p) := by
  rw [Scene.flux, Scene.m, add_mul, add_sub_add_comm, ← mul_sub]

lemma flux_expand (x : Scene) :
    x.flux = pop x.b * (x.u - x.vel) +
      (x.obs * (x.u - vel x.p) + (x.obs - x.incident) * vel x.p) := by
  rw [flux_short, sub_mul, mul_sub x.obs, sub_add_sub_cancel]

variable [KPopBounds]

lemma density_cost (h : Clocked f r) (b) : Clocked (den b f) (Real.exp (6 * Ex.b) * r) :=
  Clocked.via_fiber fun _ _ => (h.along _ _).den _

abbrev waveSize := ‖A‖ * loss 2

namespace Setting

variable (hx : Setting x)
include hx

lemma incident : Clocked x.incident density :=
  ((density_cost hx.p_cost x.b).weaken (by tfast)).add_same hx.F_cost

lemma beats :
    Clocked (x.fields + x.F - x.incident) (waveSize * ‖eps‖) := by
  rw [Scene.incident, add_sub_add_right_eq_sub, Scene.fields, Scene.press, ladd,
    add_assoc, add_sub_cancel_left]
  exact ((density_cost (hx.p_cost.kick hx.p_cost) x.b).weaken (by tfast)).add_same
    ((Clocked.vel (hx.incident.cmul hx.p_cost.vel)).weaken (by tfast))

section

omit [KPopBounds]

lemma interaction_left : Left (x.incident * vel x.p) := by
  rw [mul_comm]
  exact hx.p_left.vel.mul _

lemma fields_left : Left x.fields :=
  (hx.press_left.den _).add hx.interaction_left.vel

lemma stream_fields :
    Agree zone (stream x.fields)
      (-(dz (pop x.b * x.vel + x.incident * vel x.p) + da (pop x.b * x.turn))) := by
  rw [Scene.fields, ladd]
  refine ((stream_den hx.press_left _).add (stream_vel hx.interaction_left)).trans ?_
  have da_pop : da (pop x.b) = 0 := (speedPkt_sole _).da_eq
  simp only [ladd, pd_mul _ (pop _), dz_pop, da_mul, da_pop, zero_mul, zero_add]
  rw [mul_neg, ← neg_add, mul_add, add_right_comm]
  exact .refl _ _

lemma stream_density :
    Agree center.range (travel x.dm - stream x.fields) (-(dz x.flux + da x.swim)) := by
  rw [Scene.flux, Scene.swim, lsub, lsub, sub_add_sub_comm, neg_sub']
  exact (hx.cont center).sub (hx.stream_fields.mono center_zone)

end

lemma interaction_compact : CompactSym x.w (x.incident * vel x.p) :=
  ((hx.p_compact.den _).add hx.F_compact).mul hx.p_compact.vel

lemma flux_compact : CompactSym x.w x.flux :=
  (hx.m_compact.mul hx.du.compact).sub
    (((CompactSym.pop _).mul hx.press_compact.vel).add hx.interaction_compact)

lemma density_from (hz : Holds x.flux c) (ha : Holds x.swim d) :
    Holds (x.dm - x.fields) (bridge massPre (zCost.had c ⊔ d) (.const density)) :=
  comparison hx.dm_pre hx.fields_left hx.dm_compact (hx.mass _)
    (via hx.stream_density (((hz.axial hx.flux_compact).add ha.da).neg))

lemma swim :
    Holds x.swim (loss 21 • Cost.kr (‖A‖ * gain) (peak * ‖A‖)) := by
  rw [Scene.swim, Scene.m, add_mul, add_sub_right_comm, ← mul_sub,
    ← sub_add_sub_cancel x.v x.s]
  exact (((equilibrium center x.b).mul ((hx.gap center).add hx.spin)).add
    ((hx.observation center).mul hx.v_slow)).mono (by cost_le)

lemma first :
    Holds (x.dm - x.fields) (.const (‖A‖ / ‖K‖ * loss 22)) := by
  have h : Holds x.flux (.const (peak * ‖A‖ * loss 21)) := by
    rw [flux_short]
    exact (((equilibrium center x.b).mul hx.velocity).add
      (((hx.observation center).mul hx.du.cost).sub
       ((holds hx.incident).mul (holds hx.p_cost.vel)))).mono (by cost_le)
  exact (hx.density_from h hx.swim).mono (by cost_le)

lemma one_order :
    Holds (x.obs - x.incident) (.const (‖A‖ / ‖K‖ * loss 22)) := by
  rw [Scene.obs, ← sub_add_sub_cancel _ (x.fields + x.F), add_comm x.g,
    add_sub_add_comm]
  exact ((hx.first.add hx.frost).add (holds hx.beats)).mono (by cost_le)

lemma flux :
    Holds x.flux (loss 24 • Cost.kr (‖A‖ * gain / ‖K‖) (peak * ‖A‖)) := by
  rw [flux_expand]
  exact (((equilibrium center x.b).mul hx.velocity).add
    (((hx.observation center).mul hx.u_linear).add
     (hx.one_order.mul (holds hx.p_cost.vel)))).mono (by cost_le)

/-- Density through two orders. -/
lemma two_orders :
    Holds (x.obs - (x.F + x.fields)) (loss 25 • Cost.kr (‖A‖ * gain) (‖A‖ / ‖K‖)) := by
  rw [Scene.obs, add_sub_add_comm]
  exact (hx.frost.add (hx.density_from hx.flux hx.swim)).mono (by cost_le)

end Setting
end HarmonicTransfer.Frozen.Compare

end

end OAI.MathematicalPhysics.NavierStokes
