module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Killing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Binomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform

/-!
# Bond coupling at general levels from ground

For the allowed resonant triple of plane waves the real part of
the coupling is the same as at ground level, times a binomial
amplitude (likewise, if needed, for imaginary part). Here we take
the level walk all the way to ground with one recurrence;
no intermediate relative oscillator basis is needed. The central
condition prevents the amplitude going too small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice

open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

def amp (s : Stage) (q : K) : K := (K.sqrt |2 * q * s.τ|)⁻¹

namespace StageWave

variable [ModeTheory] (hs : s.Valid) {r : Reed} (hr : s.TestReed r)
include hs hr

theorem play : Playing s s.ideal (s.baseNote r) :=
  (ModeTheory.ensemble hs).ideal.playing hr

theorem ideal : IdealLaw s r :=
  (ModeTheory.ensemble hs).ideal_law hr

theorem opp : s.TestReed r.opp :=
  ((ModeTheory.ensemble hs).ideal.calibration hr).opp

theorem amp_eq : s.ideal.r₀ r = amp s r.q := by
  rw [Keyboard.r₀, (ideal hs hr).slope]; rfl

theorem X :
    s.ideal.X (s.baseNote r) = (amp s r.q : KC) • W s.toPlane r := by
  rw [(ideal hs hr).X, amp_eq hs hr]
  exact (algebraMap_smul KC _ _).symm

theorem amp_ne : (amp s r.q : KC) ≠ 0 := by
  simpa [← amp_eq hs hr] using ((ModeTheory.ensemble hs).ideal.calibration hr).pos.ne'

theorem low_amp : Low s.bandN (amp s r.q) := by
  have h : Price (-s.bandN) r.q := hr.audible.top
  have n : K.sqrt |2 * r.q * s.τ| ≠0 := by simpa [amp] using amp_ne hs hr
  unfold amp
  have ht : Price _ s.τ := hs.frame.drift.τ_price
  rw [← neg_neg s.bandN]
  have a : Price 0 (2 : K) := by dprice []
  exact Price.inv ((((a.mul h).mul ht).abs.sqrt).mono (by eprice [s.weight_pos])) n

theorem W_opp : W s.toPlane r.opp = bar (W s.toPlane r) := by
  have a : amp s r.opp.q = amp s r.q := by
    simp [amp, show r.opp.q = -r.q from rfl]
  have e := (play hs hr).X_opp
  rw [← Plane.baseNote_opp, X hs (opp hs hr), X hs hr, a, bar_smul, KC.conj_ofK] at e
  exact smul_right_injective _ (amp_ne hs hr) e

theorem reduce :
    W s.toPlane r = (amp s r.q : KC)⁻¹ • s.ideal.X (s.baseNote r) := by
  rw [X hs hr, inv_smul_smul₀ (amp_ne hs hr)]

theorem support (X : K4) (e : W s.toPlane r X ≠ 0) : Price (-s.pitchR) (X 2) := by
  rw [reduce hs hr, Pi.smul_apply] at e
  exact (play hs hr).supported _ (.inr (right_ne_zero_of_smul e))

theorem unif [ElemTheory] : UniformZ (s.pitchR + s.bandR) (W s.toPlane r) := by
  rw [reduce hs hr]
  have le : s.bandR ≤ s.pitchR + s.bandR := by eprice [s.weight_pos]
  exact (UniformZ.const (amp s r.q : KC)⁻¹).smul ((play hs hr).X_wide.uniform le le
    ((Frequency.b_price hr.audible).mono (by eprice [s.weight_pos]))
    (hr.audible.top.mono (by eprice [s.weight_pos])))

end StageWave

theorem at_level {r : Reed} (hr : s.TestReed r) {h} (hh : h ∈ Bin.row r.level) :
    s.TestReed (level r h) := by
  refine ⟨⟨hr.valid.spin, hh.1.1, hh.1.2⟩, ⟨hr.audible.top, hr.audible.low, hr.audible.pitch⟩, ?_, ?_⟩
  · refine hr.level.of_abs_le ?_
    change |h| ≤ |r.level|
    rw [abs_of_nonneg hh.1.2]
    exact hh.2.trans (le_abs_self _)
  · rw [Plane.Λ_baseNote]
    exact .zero

theorem level_lifts [ModeTheory] (hs : s.Valid) {r : Reed} (hr : s.TestReed r) :
    LiftsOn (fun z : K × K4 => W s.toPlane (level r z.1) z.2) (Bin.row r.level ×ˢ Set.univ) := by
  have n : Lifts (fun h => s.baseNote (level r h)) :=
    LiftsOn.pair (.const r.1) (.pair (.const r.spin) (.pair .id
      (.neg (.add (.const (s.c * r.B ^ 2 / r.q + r.spin * s.Ω))
        (.mul (.const (|r.q| / r.q * s.Φ)) (.add .id (.const _)))))))
  have l := (ModeTheory.ensemble hs).ideal.liftable.X
  refine ((LiftsOn.const (amp s r.q : KC)⁻¹).smul
    (l.comp (.pair (LiftsOn.id.fst.post n) (.snd .id)) (fun _ hz => at_level hr hz.1))).congr ?_
  exact fun z hz => congrFun (StageWave.reduce hs (at_level hr hz.1)).symm z.2

omit [Request] [Design] [Forecast] in
private theorem lift_family {A R : Type} [Reps A R] {D : Set A} {f : A → K}
    {u : K → MF} {T : Set K} (hu : LiftsOn (fun z : K × K4 => u z.1 z.2) (T ×ˢ Set.univ))
    (hf : LiftsOn f D) (mem : ∀ a ∈ D, f a ∈ T) :
    LiftsOn (Function.uncurry fun a => u (f a)) (D ×ˢ Set.univ) :=
  hu.comp (.pair (hf.comp (.fst .id) (fun _ h => h.1)) (.snd .id))
    (fun _ hz => ⟨mem _ hz.1, trivial⟩)

theorem at_lifts [ModeTheory] (hs : s.Valid) {r : Reed} (hr : s.TestReed r)
    {A R : Type} [Reps A R] {D : Set A} {f : A → K} (hf : LiftsOn f D)
    (mem : ∀ a ∈ D, f a ∈ Bin.row r.level) :
    LiftsOn (Function.uncurry fun a => W s.toPlane (level r (f a))) (D ×ˢ Set.univ) :=
  lift_family (u := fun x => W s.toPlane (level r x)) (level_lifts hs hr) hf mem

/-- Real coupling. -/
def hit (s : Stage) (u v w : Reed) : K :=
  (s.rest.trio (W s.toPlane u) (W s.toPlane v) (W s.toPlane w)).re

def cell (s : Stage) (u v w : Reed) (x y : K) :=
  hit s (level u (x + y)) (level v y) (level w x)

structure Match (s : Stage) (u v w : Reed) : Prop where
  hu : s.TestReed u
  hv : s.TestReed v
  hw : s.TestReed w
  neg : u.q < 0
  pos : 0 < v.q
  pos' : 0 < w.q
  join : w.level + v.level = u.level
  charges : w.q + v.q = -u.q
  labels : ℒ s.toPlane u + ℒ s.toPlane v + ℒ s.toPlane w = 0

namespace Match

variable {u v w : Reed} (m : Match s u v w)
include m

theorem sum {x y} (hx : x ∈ Bin.row w.level) (hy : y ∈ Bin.row v.level) :
    x + y ∈ Bin.row u.level :=
  ⟨⟨hx.1.1.add hy.1.1, add_nonneg hx.1.2 hy.1.2⟩, (add_le_add hx.2 hy.2).trans_eq m.join⟩

theorem balance (x y : K) :
    let L := ℒ s.toPlane
    L (level w x) + (L (level u (x + y - 1)) + L (level v y)) + mute s.Φ = 0 := by
  dsimp only
  let a := s.Φ * (w.level - x)
  let b := s.Φ * (v.level - y)
  let c := -s.Φ * (u.level - (x + y - 1))
  rw [level_lab, level_lab, level_lab, abs_of_pos m.pos', abs_of_neg m.neg, abs_of_pos m.pos,
    neg_div, div_self m.pos.ne', div_self m.neg.ne, div_self m.pos'.ne', one_mul, neg_one_mul]
  have e : mute a + mute b + mute c + mute s.Φ = 0 := by
    simp [mute, a, b, c, ← m.join]; ring
  calc
    _ = (ℒ s.toPlane u + ℒ s.toPlane v + ℒ s.toPlane w) +
        (mute a + mute b + mute c + mute s.Φ) := by unfold a b c; abel
    _ = 0 := by rw [m.labels, e, zero_add]

theorem left : 0 < w.q / -u.q := div_pos m.pos' (neg_pos.mpr m.neg)
theorem right : 0 < 1 - w.q / -u.q := by
  rw [sub_pos, div_lt_one (neg_pos.mpr m.neg), ← m.charges]
  exact lt_add_of_pos_right _ m.pos

theorem reduce {x y a b c : K}
    (e : -K.sqrt (-u.q * (2 * (x + y))) * a + K.sqrt (v.q * (2 * y)) * b + K.sqrt (w.q * (2 * x)) * c = 0) :
    K.sqrt (x + y) * a = K.sqrt (w.q / -u.q * x) * c + K.sqrt ((1 - w.q / -u.q) * y) * b := by
  have d : 0 < -u.q * 2 := mul_pos (neg_pos.mpr m.neg) (by norm_num)
  apply mul_left_cancel₀ (K.sqrt_pos.mpr d).ne'
  rw [mul_add, ← mul_assoc, ← mul_assoc _ _ c, ← mul_assoc _ _ b,
    ← K.sqrt_mul d.le, ← K.sqrt_mul d.le, ← K.sqrt_mul d.le]
  have nu := m.neg.ne
  rw [mul_assoc, show -u.q * 2 * (w.q / -u.q * x) = w.q * (2 * x) by field_simp,
    show -u.q * 2 * ((1 - w.q / -u.q) * y) = v.q * (2 * y) by
      rw [show v.q = -u.q - w.q by rw [← m.charges]; ring]
      field_simp; ring]
  linear_combination -e

variable [PlaneTheory] [LightTheory] [ProfileTheory] [GaugeTheory]
  [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] (hs : s.Valid)
include hs

theorem walk : Bin.Step (w.q / -u.q) (cell s u v w) w.level v.level := by
  intro x hx y hy h
  have a := m.sum hx hy
  have hu := at_level m.hu (h := x + y - 1)
    ⟨⟨a.1.1.sub .one, sub_nonneg.mpr (by simpa using IntK.zero.add_one_le a.1.1 h)⟩,
      (sub_le_self _ zero_le_one).trans a.2⟩
  have e := congrArg KC.re (step hs hu (at_level m.hv hy) (at_level m.hw hx)
    m.neg m.pos m.pos' (m.balance x y))
  simp only [KC.add_re, KC.neg_re, KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul,
    sub_zero, KC.neg_im, neg_zero, KC.zero_re] at e
  rw [show (level u (x + y - 1)).level = x + y - 1 from rfl, sub_add_cancel] at e
  apply m.reduce
  unfold cell
  rw [show x - 1 + y = x + y - 1 by ring, show x + (y - 1) = x + y - 1 by ring]
  exact e

theorem from_ground [ModeTheory] :
    hit s u v w = Bin.weight (w.q / -u.q) w.level v.level *
      hit s (level u 0) (level v 0) (level w 0) := by
  have g := Bin.solve (a := w.level) (b := v.level) m.left m.right ⟨m.hw.valid.int, m.hw.valid.nonneg⟩
    ⟨m.hv.valid.int, m.hv.valid.nonneg⟩ ?_ (m.walk hs)
  · rw [cell, m.join, cell, zero_add] at g
    exact g
  · apply LiftsOn.re
    refine lift_trio (r := -s.pitchR) ((PlaneTheory.geometry hs.frame.plane).valid) ?_ ?_ ?_ ?_
    · exact lift_jet
        (at_lifts hs m.hu (.add (.fst .id) (.snd .id)) (fun _ h => m.sum h.1 h.2))
        (fun _ hz => StageWave.unif hs (at_level m.hu (m.sum hz.1 hz.2)))
    · exact lift_jet (at_lifts hs m.hv (.snd .id) (fun _ h => h.2))
        (fun _ hz => StageWave.unif hs (at_level m.hv hz.2))
    · exact at_lifts hs m.hw (.fst .id) (fun _ h => h.1)
    · exact fun _ hz => StageWave.support hs (at_level m.hw hz.1)

end Match

/-! ## Apply the central condition -/

abbrev first (s : Stage) (z : Bond) := (z.center s).1
abbrev second (s : Stage) (z : Bond) := (z.center s).2
abbrev diff (s : Stage) (z : Bond) := (z.center s).diff

namespace Resonance

variable {t E : ℝ} {z : Bond} (h : z.Valid s t E)
include h

theorem central_limit (pos : 0 < z.2.level) :
    let p := z.1.q / z.2.q
    Limited ((z.1.level - z.2.level * p) ^ 2 / (z.2.level * p * (1 - p))) := by
  dsimp only
  have e : 1 - z.1.q / z.2.q = z.δ / z.2.q := by
    rw [Bond.δ, sub_div, div_self h.pos₂.ne']
  rw [e]
  have := h.pos; have := h.pos₂; have := h.δ_pos
  rcases h.central with ⟨same, hm⟩|⟨_, D, _, a, b⟩
  · rw [← same, ← mul_one_sub, e]
    convert hm.mul h.ratio₂ using 1
    field_simp
  · have n : 0 < s.n := mon_pos _
    have v := (b.pow 2).mul ((a.mul h.ratio₂).mul (h.window₂.ceiling.mul D))
    rw [div_pow, K.sq_sqrt n.le, mul_div_assoc z.2.level] at v
    convert v using 1
    field_simp

theorem central_weight :
    Low s.bandN (Bin.weight (z.1.q / z.2.q) z.1.level (z.2.level - z.1.level)) := by
  have p := div_pos h.pos h.pos₂
  have q := sub_pos.mpr ((div_lt_one h.pos₂).mpr h.lt)
  rcases h.snd.nonneg.eq_or_lt with e|pos
  · rw [le_antisymm (h.le_level.trans_eq e.symm) h.fst.nonneg, ← e, sub_zero, Bin.weight_zero p q]
    dprice s.weight_pos []
  have a : Level z.1.level := ⟨h.fst.int, h.fst.nonneg⟩
  have b : Level (z.2.level - z.1.level) := ⟨h.diff_valid.int, h.diff_valid.nonneg⟩
  have le := Bin.lower p q a b (by simpa)
  rw [add_sub_cancel] at le
  obtain ⟨_, sh⟩ := central_limit h pos
  -- exp on K truncated but positive at limited arguments.
  have nn := sh.neg.exp.pos (Real.exp_pos _)
  have low := (sh.neg.exp.low (Real.exp_ne_zero _)).of_abs_le
    ((abs_of_nonneg nn.le).le.trans (le.trans (le_abs_self _)))
  have pr := h.window₂.level_price.add (Price.one.mono (by eprice [s.weight_pos]))
  have ne : z.2.level + 1 ≠ 0 := by positivity
  have low' := low.div pr ne
  rw [mul_div_cancel_left₀ _ ne] at low'
  exact (low'.sqrt (Bin.nonneg p q a b)).mono (by eprice [s.weight_pos])

variable [ModeTheory] [PlaneTheory] (hs : s.Valid)
include hs

theorem matched : Match s (second s z).opp (diff s z) (first s z) := by
  obtain ⟨a, b, c⟩ := h.centered hs
  exact {
    hu := StageWave.opp hs b.test
    hv := c.test
    hw := a.test
    neg := neg_neg_of_pos h.pos₂
    pos := h.δ_pos
    pos' := h.pos
    join := add_sub_cancel ..
    charges := (add_sub_cancel ..).trans (neg_neg _).symm
    labels := by
      unfold ℒ diff
      rw [Plane.baseNote_opp, ← h.model_d hs]
      let a := ℒ s.toPlane (first s z)
      let b := ℒ s.toPlane (second s z)
      change -b + (b - a) + a = 0
      abel
  }

variable [LightTheory] [ProfileTheory] [CombatTheory]

omit h [ModeTheory] [PlaneTheory] [ProfileTheory] [CombatTheory] in
theorem onShell {r : Reed} (hr : s.TestReed r) :
    OnShell s.toPlane (ℒ s.toPlane r) (W s.toPlane r) :=
  shell hs.frame.plane hr.valid hr.audible.low.ne_zero

theorem read :
    let u := (second s z).opp
    let v := diff s z
    let w := first s z
    (z.c₀ s).re = amp s w.q * amp s u.q * amp s v.q * hit s u v w := by
  intro u v w
  have m : Match s u v w := matched h hs
  have valid : s.rest.Valid := (PlaneTheory.geometry hs.frame.plane).valid
  have wu := onShell hs (r := u) m.hu
  have wv := onShell hs (r := v) m.hv
  have ww := onShell hs (r := w) m.hw
  let Y := fun r => s.ideal.X (s.baseNote r)
  have e : conj (z.c₀ s) = s.rest.trio (Y w) (Y u) (Y v) := by
    rw [Bond.c₀, Hand.c, h.model_d hs]
    change conj (s.rest.trio
      (s.ideal.X (s.baseNote w).opp) (s.ideal.X (s.baseNote (second s z)))
      (s.ideal.X (s.baseNote v).opp)) = _
    rw [show s.baseNote (second s z) = (s.baseNote u).opp by
      dsimp only [u]; rw [Plane.baseNote_opp, Note.opp_opp]]
    rw [(StageWave.play hs m.hw).X_opp, (StageWave.play hs m.hu).X_opp,
      (StageWave.play hs m.hv).X_opp]
    unfold Rest.trio
    rw [conj_couple, valid.field.D2_bar (StageWave.play hs m.hw).X_wide.reg
      (StageWave.play hs m.hu).X_wide.reg, bar_bar, bar_bar]
  have n : Neutral (ℒ s.toPlane w + ℒ s.toPlane u + ℒ s.toPlane v) := by
    rw [add_assoc, add_comm, m.labels]
    exact ⟨rfl, .zero⟩
  unfold Y at e
  rw [← KC.conj_re (z.c₀ s), e,
    StageWave.X hs m.hw, StageWave.X hs m.hu, StageWave.X hs m.hv,
    trio_scale valid ww.prof.reg wu.prof.reg,
    CombatTheory.trio valid ww.wear wu.wear wv.wear n (.inl ww.prof.short),
    ← KC.ofK_mul, ← KC.ofK_mul, KC.mul_re, KC.ofK_im, zero_mul, sub_zero]
  rw [KC.ofK_re]; rfl

/-- Real coupling of the resonant triple at ground level. -/
def ground (s : Stage) (z : Bond) :=
  (s.rest.trio
    (bar (W s.toPlane (level (second s z) 0)))
    (W s.toPlane (level (diff s z) 0))
    (W s.toPlane (level (first s z) 0))).re

omit [LightTheory] [ProfileTheory] [CombatTheory] in
theorem ground_eq :
    ground s z = hit s (level (second s z).opp 0) (level (diff s z) 0)
      (level (first s z) 0) := by
  have t := (h.centered hs).2.1.test
  have t' := at_level (r := second s z) t (h := 0) ⟨⟨.zero, le_rfl⟩, t.valid.nonneg⟩
  rw [ground, ← StageWave.W_opp hs t']; rfl

theorem scale [GaugeTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericTheory]
    (low : Low (s.ny 100) (ground s z)) : Low (s.ny (s.v 230.11)) (z.c₀ s) := by
  have m := matched h hs
  have g := ((StageWave.low_amp hs m.hw).mul (StageWave.low_amp hs m.hu)).mul (StageWave.low_amp hs m.hv)
  have b := (central_weight h).mul low
  intro high
  have e := high.re
  rw [read h hs, m.from_ground hs, ← ground_eq h hs,
    show -(second s z).opp.q = z.2.q from neg_neg _] at e
  exact (g.mul b) (e.mono (by eprice [s.weight_pos]))

end Resonance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance
