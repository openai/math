module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.ResetStep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistDetune
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetControl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Iterating localization blocks; first variation through a reset

The cubic selected wire is semilinear modulo negligible errors,
complex-linear after each block. After recentering on a seed
trajectory we thus iterate the profile gain on **transverse**
errors without demanding the axial coefficient itself be
transmitted accurately.

This gives all the reset laws in `resetOK`.

For a prepared detector-head (`Primed`), the sensor is based on
the first variation `reply` from `Response`. It is linear (in powers) in LF
and has synchronization and analyticity properties. Assuming
`Selective` (to be proved separately), this frozen-trace variation
can be used to compute the first variation of detector readout. See
`Selective.response` and `Selective.tiny` for this reduction on
the profile before readout, and the precise tiny-signal estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option linter.unusedSectionVars false -- uniform standing hypotheses

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price

open scoped Accelerate FastAdditive
open Ep (K χ q qbar)

local notation "top" => (0.051 - Ep.a)

variable [Epoch] [Ladder] [Standing]
open scoped Standing

/-! ### Wire algebra

Full-cap rapid profiles (`Air` with cost, `Airy` without), movies
through these (`Film`: plots satisfying uniform bounds), semilinear
transports (`Loom`). -/

abbrev Air (c : ℝ) (v : ℋ Profile) := K.Rapid top c v
def Airy (v : ℋ Profile) : Prop := ∃ c : ℝ, Air c v

variable {v w : ℋ Profile} {c : ℝ}

lemma airy (hv : Air c v) : Airy v := ⟨_, hv⟩

lemma Airy.zero : Airy 0 := ⟨0, .zero⟩

lemma Airy.add (hv : Airy v) (hw : Airy w) : Airy (v+w) :=
  let ⟨_, a⟩ := hv; let ⟨_, b⟩ := hw
  airy ((a.mono le_rfl (min_le_left _ _)).add (b.mono le_rfl (min_le_right _ _)))

lemma Airy.sub (hv : Airy v) (hw : Airy w) : Airy (v-w) :=
  let ⟨_, a⟩ := hv; let ⟨_, b⟩ := hw
  airy ((a.mono le_rfl (min_le_left _ _)).sub (b.mono le_rfl (min_le_right _ _)))

lemma Airy.smul (hv : Airy v) {z : ℋ ℂ} (hz : K.Modt z) : Airy (z • v) :=
  let ⟨_, a⟩ := hv; let ⟨_, b⟩ := hz
  airy (a.smul b)

lemma Airy.scale (hv : Airy v) {z : ℋ ℝ} (hz : K.Modt z) : Airy (z • v) :=
  let ⟨_, a⟩ := hv; let ⟨_, b⟩ := hz
  airy (a.smul b)

structure Film (k : PlotKind) (c : ℝ) (u : ℋ (ℝ → Profile)) : Prop where
  air (t : ℋ ℝ) : K.PlotDom k t → Air c (u t)
  plots : K.Plots k u

def bar (s : Bool) (z : ℂ) : ℂ := if s then star z else z

lemma mod_bar {z : ℋ ℂ} (hz : K.Modt z) (s : Bool) : K.Modt (bar s z) := by
  cases s
  · exact hz
  · exact (Echo.refl hz).star.right

abbrev Op := Profile → Profile

/-- Fixed-geometry wire; `s` true means antilinear. `d` upper bounds cost loss. -/
structure Loom (s : Bool) (d : ℝ) (F : ℋ Op) : Prop where
  air {v : ℋ Profile} {c : ℝ} (hv : Air c v) : Air (c-d) (F v)
  add {v w : ℋ Profile} (hv : Airy v) (hw : Airy w) :
    K.Similar (F (v+w)) (F v + F w)
  smul {v : ℋ Profile} {z : ℋ ℂ} (hv : Airy v) (hz : K.Modt z) :
    K.Similar (F (z • v)) (bar s z • F v)
  similar {v w : ℋ Profile} (hv : Airy v) (hw : Airy w)
    (h : K.Similar v w) : K.Similar (F v) (F w)
  plots {k : PlotKind} {u : ℋ (ℝ → Profile)} {c : ℝ} (hu : Film k c u) :
    K.Plots k (fun t => F (u t))

namespace Loom

variable {F G : ℋ Op} {s t : Bool} {d e : ℝ}

lemma id (hd : 0 ≤ d) : Loom false d id :=
  ⟨fun hv => hv.mono le_rfl (by price), fun _ _ => .refl, fun _ _ => .refl,
    fun _ _ he => he, fun hu => hu.plots⟩

lemma airy (h : Loom s d F) (hv : Airy v) : Airy (F v) :=
  let ⟨_, a⟩ := hv
  Bus.airy (h.air a)

lemma film (h : Loom s d F) {k : PlotKind} {u : ℋ (ℝ → Profile)} (hu : Film k c u) :
    Film k (c-d) (fun t => F (u t)) :=
  ⟨fun t ht => h.air (hu.air t ht), h.plots hu⟩

lemma comp (h : Loom s d F) (g : Loom t e G) :
    Loom (xor s t) (e+d) (fun v => F (G v)) where
  air hv := (h.air (g.air hv)).mono le_rfl (by price)
  add hv hw :=
    (h.similar (g.airy (hv.add hw)) ((g.airy hv).add (g.airy hw)) (g.add hv hw)).trans
      (h.add (g.airy hv) (g.airy hw))
  smul hv hz :=
    ((h.similar (g.airy (hv.smul hz)) ((g.airy hv).smul (mod_bar hz t)) (g.smul hv hz)).trans
      (h.smul (g.airy hv) (mod_bar hz t))).congr (Ev.all rfl)
        (by cases s <;> cases t <;> simp [bar])
  similar hv hw he := h.similar (g.airy hv) (g.airy hw) (g.similar hv hw he)
  plots hu := h.plots (g.film hu)

lemma reprice (h : Loom s d F)
    (h' : ∀ {v : ℋ Profile} {c}, Air c v → Air (c-e) (F v)) : Loom s e F :=
  { h with air := h' }

lemma smul_real (h : Loom s d F) (hv : Airy v) {z : ℋ ℝ} (hz : K.Modt z) :
    K.Similar (F (z • v)) (z • F v) := by
  have h' : K.Modt (Complex.ofReal z) := by dominance only [hz]
  cases s <;> simpa [bar, Complex.coe_smul] using h.smul hv h'

lemma sub (h : Loom s d F) (hv : Airy v) (hw : Airy w) :
    K.Similar (F (v-w)) (F v - F w) := by
  refine ((h.add (hv.sub hw) hw).symm.sub (Scale.Similar.refl (f := F w))).congr ?_ ?_
  · simp
  · simp

lemma zero (h : Loom s d F) : K.Vanish (F 0) :=
  (h.sub .zero .zero).vanish.congr (by simp)

lemma vanish (h : Loom s d F) (hv : Airy v) (h0 : K.Vanish v) : K.Vanish (F v) :=
  h.zero.of_similar (h.similar .zero hv (Scale.Similar.symm (by
    intro y; simpa using h0 y)))

end Loom

lemma Beat.Load.loom {g : ℋ Beat} {screen : Bool} {d : ℝ} {P : ℋ Payload}
    (h : Beat.Load g (some 2) d c P) (hg : Beat.Good g (some 2) screen)
    {f : ℋ LF} (hf : Ep.LFGood (4*q) 1.008 f) (i : ℋ ℤ) :
    Loom true 6 (g.single f i P) := by
  have l := h.runLaw hg
  exact {
    air := h.rough hg hf i
    add := fun ⟨_, a⟩ ⟨_, b⟩ => l.add hf i a b
    smul := fun ⟨_, a⟩ hz => l.smul hf i hz a
    similar := fun ⟨_, a⟩ ⟨_, b⟩ => l.congr hf i a b
    plots := fun hu => l.plots (fun _ _ => hf) (plotLF hf) i hu.air hu.plots
  }

namespace Reset

variable {r : ℋ Reset} {n : ℕ}

lemma Leg.loom (h : Leg r n false) : Loom true 6 (r.beat n).wide :=
  h.good.unit.loom h.good .zero 0

lemma Brush.loom (h : Brush r n) : Loom true 18 (r.brush n) := by
  rw [show (18 : ℝ) = 6+6+6 by norm_num]
  exact h.c.loom.comp (h.b.loom.comp h.a.loom)

lemma Block.loom (h : Block r n) : Loom false 24 (r.block n) := by
  rw [show (24 : ℝ) = 6+18 by norm_num]
  exact h.brush.loom.comp (h.load.loom h.leg.good .zero 0)

lemma Brush.vanish (h : Brush r n) (hv : Ep.Muted v) : K.Vanish (r.brush n v) := by
  suffices Airy v ∧ K.Vanish (r.brush n v) from this.2
  change Ep.Muted @v at hv
  induction hv with
  | signal hf hv hw ht => exact ⟨airy hf, h.quench hf hv hw ht⟩
  | add _ _ a b =>
    exact ⟨a.1.add b.1, (a.2.add b.2).of_similar (h.loom.add a.1 b.1).symm⟩
  | similar _ hg he a => exact ⟨airy hg, a.2.of_similar (h.loom.similar a.1 (airy hg) he)⟩

/-! ### Trajectories -/

open Ep (resetCount)

def ix (k : ℕ) := 4 + 4*k

lemma count_pos : 0 < resetCount := Epoch.num_pos _

lemma Good.block_ix (h : Good r) {k : ℕ} (hk : k < resetCount) : Block r (ix k) :=
  h.block (by unfold last ix; omega) (by unfold ix; omega)

lemma Good.stepLaw (h : Good r) (hn : 4 ≤ n ∧ n < last) :
    Beat.Allowed (r.beat n) (some 2) (r.pay n) ∧
    Loom true 6 ((r.beat n).single 0 0 (r.pay n)) := by
  by_cases e : n%4 = 0
  · have hb : Block r n := h.block (by unfold last at *; omega) e
    simp only [pay, ite_eq_left e]
    exact ⟨hb.load.allows, hb.load.loom hb.leg.good .zero 0⟩
  · simp only [pay, ite_eq_right e]
    have hg := h.good n hn
    exact ⟨hg.unit.allows, hg.unit.loom hg .zero 0⟩

def run [Cur] (r : Reset) (k : ℕ) : Op := fun v => r.via v (ix k)

lemma via_zero [Cur] (r : Reset) (v : Profile) (n : ℕ) (hn : n ≤ 4) :
    r.via v n = v := by
  cases n with
  | zero => rfl
  | succ _ => rw [via, ite_eq_left (by omega)]

lemma via_step [Cur] (r : Reset) (v : Profile) {n : ℕ} (hn : 4 ≤ n) :
    r.via v (n+1) = (r.beat n).single 0 0 (r.pay n) (r.via v n) := by
  rw [via, ite_eq_right (by omega)]

lemma run_zero [Cur] (r : Reset) : r.run 0 = id :=
  funext (fun v => via_zero r v _ le_rfl)

lemma run_succ [Cur] (r : Reset) (k : ℕ) :
    r.run (k+1) = fun v => r.block (ix k) (r.run k v) := by
  funext v
  change r.via v (ix k+4) = _
  have h : 4 ≤ ix k := by unfold ix; omega
  have e : ix k%4 = 0 := by unfold ix; omega
  rw [via_step _ _ (by omega), via_step _ _ (by omega),
    via_step _ _ (by omega), via_step _ _ h]
  rw [pay, ite_eq_right (by omega), pay, ite_eq_right (by omega), pay, ite_eq_right (by omega), pay, ite_eq_left e]
  rfl

variable {k : ℕ}

lemma Good.run_rough (h : Good r) (hv : Air c v)
    (hk : k ≤ resetCount) (hk' : 0 < k) :
    Tight (r.slot (ix k)) 0 (c-30) (r.run k v) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [run_succ]
    have b := h.block_ix hk
    by_cases ht : 0 < k
    · exact b.tight (ih (by omega) ht)
    · have : k = 0 := by omega
      subst k
      simp only [run_zero]
      exact b.rough hv

lemma Good.run_loom (h : Good r) (hk : k ≤ resetCount) : Loom false 32 (r.run k) := by
  induction k with
  | zero =>
    simp only [run_zero]
    exact .id (by price)
  | succ k ih =>
    have g : Loom false (32+24) (r.run (k+1)) := by
      simp only [run_succ]
      exact (h.block_ix hk).loom.comp (ih (by omega))
    exact g.reprice fun hv => (h.run_rough hv hk (by omega)).rapid.mono (by price) (by price)

lemma Good.run_tight (h : Good r) (hv : Tight (r.slot 4) 0 c v)
    (hk : k ≤ resetCount) : Tight (r.slot (ix k)) 0 c (r.run k v) := by
  induction k with
  | zero => simp only [run_zero]; exact hv
  | succ k ih => simp only [run_succ]; exact (h.block_ix hk).tight (ih (by omega))

lemma Good.run_tip (h : Good r) (hv : Tip (r.slot 4) v)
    (hk : k ≤ resetCount) : Tip (r.slot (ix k)) (r.run k v) := by
  induction k with
  | zero => simp only [run_zero]; exact hv
  | succ k ih => simp only [run_succ]; exact (h.block_ix hk).tip (ih (by omega))

lemma Good.via_rough (h : Good r) (hv : Air c v) (hn : n ≤ last) :
    Air (c-500) (r.via v n) := by
  by_cases ht : n ≤ 4
  · exact (hv.mono le_rfl (by price)).congr (Ev.all (via_zero r v n ht).symm)
  obtain ⟨k, j, hk, hj, rfl⟩ :
      ∃ k j, k ≤ resetCount ∧ j < 4 ∧ n = ix k + j :=
    ⟨(n-4)/4, (n-4)%4, by unfold last at hn; omega, by omega, by unfold ix; omega⟩
  suffices Air (c-32-j*6) (r.via v (ix k+j)) from this.mono le_rfl (by price)
  clear ht
  induction j with
  | zero => simp only [Nat.cast_zero, zero_mul, sub_zero]; exact (h.run_loom hk).air hv
  | succ j ih =>
    have hi : 4 ≤ ix k+j := by unfold ix; omega
    exact (((h.stepLaw ⟨hi, by omega⟩).2.air (ih (by omega) (by omega))).mono
      le_rfl (by price)).congr (Ev.all (via_step r v hi).symm)

lemma Good.loom (h : Good r) : Loom false 32 r.send := h.run_loom le_rfl

end Reset

/-! ### Recentering

`recess` removes the axial component along a good solution.
Modulo axial profiles, our evolution has a gain (`Block.transverse`);
we use exact linearity in powers to cancel the axial component
(its own coefficient isn't getting this iterative improvement). -/

variable {s : ℋ Socket}

lemma tight_airy (hv : Tight s 0 c v) : Airy v :=
  airy (hv.rapid.mono (by price) le_rfl)

lemma tight_similar (hv : Tight s 0 c v) (hw : Airy w) (h : K.Similar v w) :
    Tight s 0 c w :=
  let ⟨_, a⟩ := hw
  Fit.of_split (hv.toSplit.of_similar h) (by price) (hv.rapid.of_similar a h)

lemma Loom.row {d : ℝ} {F : ℋ Op} (h : Loom false d F)
    (hv : Airy v) (hw : Airy w) {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (F (v - z • w)) (F v - z • F w) :=
  (h.sub hv (hw.smul hz)).trans (Scale.Similar.refl.sub (h.smul hw hz))

/-- Remove the component along `w`, to achieve zero central value. -/
def recess [Cur] (s : Socket) (w v : Profile) :=
  v - (s.pos v 0 / s.pos w 0) • w

lemma Tip.dot (h : Tip s w) : K.Mag 0 (s.pos w 0) :=
  ⟨by simpa using h.tight.pos 0, h.unit⟩

lemma Tip.mul (h : Tip s w) {z : ℋ ℂ} (hz : K.Bd (-c) z) :
    Tight s 0 c (z • w) :=
  (h.tight.smul hz).mono le_rfl (by simp)

lemma Tip.recenter (h : Tip s w) (hv : Tight s 0 c v) :
    Tight s 0 c (recess s w v) :=
  hv.sub (h.mul (by dominance only [hv.pos 0, h.dot]))

lemma Tip.zero (h : Tip s w) (v : ℋ Profile) :
    Ev (s.pos (recess s w v) 0 = 0) := by
  evt [h.unit.ne_zero] with h
  simp [recess, h]

lemma Tip.recenter_any (h : Tip s w) {z : ℋ ℂ} (hv : Tight s 0 c (v - z • w)) :
    Tight s 0 c (recess s w v) := by
  refine (h.recenter hv).congr ?_
  evt [h.unit.ne_zero] with h
  simp [recess, sub_div, h, sub_smul]

lemma Tip.normalized (h : Tip s w) : Tip s ((s.pos w 0)⁻¹ • w) := by
  refine ⟨h.mul (by dominance only [h.unit]), ?_⟩
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  dominance only [h.dot]

lemma rapid_window {n : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    K.Rapid d 0 (K.window (n := n) d) := by
  have supp (x : ℋ (X n)) (hx : ¬ K.Bd 0 x) : Ev (K.window d x = 0) := by
    by_contra he
    have : Ev (‖x‖ < K.val ^ (-d)) := (Ev.not_iff.mpr he).mono K.window_supp
    exact hx (by dominance only [this, hd])
  refine Scale.rapid_of_compact (View.Band.of_sym ?_) (fun x hx => ?_)
    (fun x hx => supp x (fun h => hx h.modt))
  · intro y _
    change K.g.Sym _ _ _ _ (1 * _)
    simp only [one_mul, neg_zero]
    exact K.sym_window d y
  · exact Scale.Negl.zero.congr ((supp x hx).mono Eq.symm)

lemma seed_dot [Cur] (s : Socket) : s.pos (seed s) 0 = 1 := by
  rw [seed, Socket.pos_liftPos, K.window_one (by norm_num), Complex.ofReal_one]

lemma seed_tip (s : ℋ Socket) : Tip s (seed s) := by
  refine ⟨((rapid_window le_rfl).clm Complex.ofRealCLM).fit_liftPos s, ?_⟩
  simp only [seed_dot]; dominance

namespace Reset

open Ep (resetCount)

variable {r : ℋ Reset} {k n : ℕ}

lemma Block.transverse (h : Block r n) (hw : Tip (r.slot n) w)
    {d : ℝ} (hv : Tight (r.slot n) 0 d v)
    (he : Tight (r.slot n) 0 c (recess (r.slot n) w v)) :
    Tight (r.slot (n+4)) 0 (c+χ/4) (recess (r.slot (n+4)) (r.block n w) (r.block n v)) := by
  have g := h.improve he le_rfl (Scale.Bd.zero.congr ((hw.zero v).mono Eq.symm))
  let z : ℋ ℂ := (r.slot n).pos v 0 / (r.slot n).pos w 0
  have hz : K.Modt z := ⟨_, (hv.pos 0).div hw.unit⟩
  have si := h.loom.row (tight_airy hv) (tight_airy hw.tight) hz
  exact (h.tip hw).recenter_any (tight_similar g
    ((tight_airy (h.tight hv)).sub ((tight_airy (h.tight hw.tight)).smul hz)) si)

lemma Good.transverse (h : Good r) (hw : Tip (r.slot 4) w) (hv : Air c v)
    (hk : k ≤ resetCount) (hk' : 0 < k) :
    Tight (r.slot (ix k)) 0 (c-30+(k-1 : ℝ)*(χ/4))
      (recess (r.slot (ix k)) (r.run k w) (r.run k v)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases ht : 0 < k
    · simp only [run_succ]
      exact ((h.block_ix hk).transverse (h.run_tip hw (by omega))
        (h.run_rough hv (by omega) ht) (ih (by omega) ht)).mono le_rfl
          (by push_cast; apply le_of_eq; ring)
    · exact ((h.run_tip hw hk).recenter (h.run_rough hv hk hk')).mono le_rfl
        (by rw [show k = 0 by omega]; simp)

lemma Good.rank (h : Good r) (hv : Air c v) :
    Tight (r.slot last) 0 (c+1000000000) (r.send v - r.read v • r.tpl) := by
  refine ((h.transverse (seed_tip _) hv le_rfl count_pos).mono le_rfl ?_).congr (Ev.all ?_)
  · unfold Ep.resetCount; price
  · intro
    rw [recess, div_eq_mul_inv, mul_smul]
    rfl

lemma Good.read_mag (h : Good r) : K.Mag 0 (r.read (seed (r.slot 4))) :=
  (h.run_tip (seed_tip _) le_rfl).dot

lemma Good.run_dot (h : Good r) (hv : Tight (r.slot 4) 0 c v)
    {D : ℝ} (hD : D ≤ c+χ/4) (hx : K.Bd (-D) (r.dot 4 v)) (hk : k ≤ resetCount) :
    K.Bd (-D) (r.dot (ix k) (r.run k v)) := by
  induction k with
  | zero => simp only [run_zero]; exact hx
  | succ k ih =>
    simp only [run_succ]
    exact ((h.block_ix hk).improve (h.run_tight hv (by omega)) hD (ih (by omega))).pos 0

lemma Good.read_fx (h : Good r) (hv : Tight (r.slot 4) 0 c v)
    {D : ℝ} (hc : c ≤ D) (hD : D ≤ c+χ/4) {z : ℋ ℂ}
    (he : K.Fx (-D) (r.dot 4 v) z) :
    K.Fx (-D) (r.read v) (r.read (seed (r.slot 4)) * z) := by
  have hz := (he.symm.mono (neg_le_neg hc)).bound (hv.pos 0)
  have t := seed_tip (r.slot 4)
  have k := h.run_dot (hv.sub (t.mul hz)) hD (by
    simpa only [dot, pos, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
      seed_dot, smul_eq_mul, mul_one] using he.bd) le_rfl
  have s := (h.loom.row (tight_airy hv) (tight_airy t.tight) hz.modt).pos (r.slot last) 0
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at s
  refine Scale.Fx.rew ?_ (Ev.all (mul_comm z _))
  exact Scale.Fx.bound (Scale.Fx.symm (s _)) k

lemma Good.read_bd (h : Good r) (hv : Air c v) :
    K.Bd (30-c) (r.read v) :=
  ((h.run_rough hv le_rfl count_pos).pos 0).mono (by price)

lemma Good.read_diff (h : Good r)
    (hv : Airy v) (hw : Airy w) (he : Air c (v-w)) :
    K.Fx (30-c) (r.read v) (r.read w) := by
  have g := (h.loom.sub hv hw).pos (r.slot last) 0
  simp only [map_sub, Pi.sub_apply] at g
  exact Scale.Fx.bound (Scale.Fx.symm (g _)) (h.read_bd he)

lemma Good.law (h : Good r) : Ep.ResetLaw r where
  pay _ hn := (h.stepLaw hn).1
  rough hv _ hn := h.via_rough hv hn
  sends hv := (h.run_rough hv le_rfl count_pos).mono le_rfl (by price)
  tight hv := h.run_tight hv le_rfl
  tip hv := h.run_tip hv le_rfl
  tpl := (h.run_tip (seed_tip _) le_rfl).normalized
  rank hv := h.rank hv
  add hv hw := h.loom.add (airy hv) (airy hw)
  smul hz := fun hv => h.loom.smul (airy hv) hz
  plots hv hp := h.loom.plots ⟨hv, hp⟩

end Reset

lemma resetOK : Ep.ResetOK where
  reset := Reset.Good.law
  tip _ hg := hg.tip 0
  tight _ hg := fun hv => (hg.clean_unit 0 le_rfl (by price) hv).tight

/-! ### Wire calculus for LF response

The linear coefficient (`flick`) of an arc of profiles commutes with
our wires and sees the diagonal as sum of coordinate variations, in powers.
Thus without affecting `flick` we can peel off any number of parameters
whose axis-only variation gives negligible output (`flick_peel_family`). -/

def flick [Cur] (u : ℝ → Profile) := K.pcoeff .arc u 1

variable {u : ℋ (ℝ → Profile)}

lemma Film.flick (h : Film .arc c u) : Air c (Bus.flick u) :=
  Scale.Rapid.pcoeff h.air 1

lemma Film.linear (h : Film .arc c u) {b : ℝ} {t : ℋ ℝ} (ht : K.Bd b t) (hb : b ≤ 0) :
    Air (c-2*b) (u t - u 0 - t • Bus.flick u) := by
  have g := ht.mono hb
  refine (((h.air t g).sub (h.air 0 Scale.Bd.zero)).sub (h.flick.smul_zero g)).renew ?_
  intro x
  simp only [Pi.sub_apply, Pi.smul_apply, Bus.flick, Scale.pcoeff_apply]
  exact ((h.plots x).linear (fun t h' => (h.air t h').pays x) ht hb).mono (by price)

lemma flick_scale (h : K.Plots .arc u) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    K.Similar (flick (fun s => u (t*s))) (t • flick u) := by
  intro x
  simpa only [zpow_one, flick, Pi.sub_apply, Pi.smul_apply, Scale.pcoeff_apply] using
    (h x).pcoeff_comp_mul ht 1

lemma flick_vanish (h : ∀ t : ℋ ℝ, K.Bd 0 t → K.Vanish (u t)) :
    K.Vanish (flick u) := Scale.Vanish.pcoeff (m := .arc) h 1

lemma Loom.flick_map {s : Bool} {d : ℝ} {F : ℋ Op}
    (h : Loom s d F) (hu : Film .arc c u) :
    K.Similar (flick (fun t => F (u t))) (F (flick u)) := by
  intro x
  simp only [Pi.sub_apply]
  simp only [flick, Scale.pcoeff_apply]
  refine ((h.plots hu) x).pcoeff_one_of_linear 0 (d-c) (fun r hr => ?_)
  let t : ℋ ℝ := K.val ^ r
  have ht : K.Bd r t := (K.pow_mag r).bd
  have a := Bus.airy (hu.air t (ht.mono hr))
  have b := Bus.airy (hu.air 0 Scale.Bd.zero)
  have v := Bus.airy hu.flick
  have si := (h.sub (a.sub b) (v.scale ht.modt)).trans ((h.sub a b).sub (h.smul_real v ht.modt))
  exact ((h.air (hu.linear ht hr)).pays.of_similar si x).mono (by price)

lemma flick_diag {f : ℋ (ℝ → ℝ → Profile)}
    (hx : ∀ y : ℋ ℝ, K.Bd 0 y → K.Plots .arc (fun x => f x y))
    (hy : ∀ x : ℋ ℝ, K.Bd 0 x → K.Plots .arc (f x))
    (hd : K.Plots .arc (fun t => f t t)) :
    K.Similar (flick (fun t => f t t))
      (flick (fun t => f t 0) + flick (f 0)) := by
  intro z
  simp only [flick, Pi.sub_apply, Pi.add_apply, Scale.pcoeff_apply]
  exact Scale.pcoeff_diag (f := fun x y => f x y z) (fun y a => hx y a z)
    (fun x a => hy x a z) (hd z)

structure Wick (a : ℋ (ℝ → ℝ)) : Prop where
  bd {t : ℋ ℝ} : K.Bd 0 t → K.Bd 0 (a t)
  plot : K.Plot .arc a

lemma Wick.id : Wick (fun t => t) := ⟨fun h => h, K.plot_id _⟩

lemma Wick.const {z : ℋ ℝ} (hz : K.Bd 0 z) : Wick (fun _ => z) :=
  ⟨fun _ => hz, .const_bd hz⟩

lemma flick_peel (f : ℋ (ℝ → ℝ → Profile))
    (hp : ∀ a b : ℋ (ℝ → ℝ), Wick a → Wick b → K.Plots .arc (fun t => f (a t) (b t)))
    (hz : ∀ t : ℋ ℝ, K.Bd 0 t → K.Vanish (f 0 t)) :
    K.Similar (flick (fun t => f t t)) (flick (fun t => f t 0)) := by
  refine (flick_diag (f := f) (fun y h => hp _ _ .id (.const h))
    (fun x h => hp _ _ (.const h) .id) (hp _ _ .id .id)).trans ?_
  have he := flick_vanish hz
  intro x
  simpa using he x

lemma flick_peel_family {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ℋ (ℝ → (ι → ℝ) → Profile))
    (hp : ∀ (a : ℋ (ℝ → ℝ)) (b : ℋ (ℝ → ι → ℝ)), Wick a →
      (∀ i : ι, Wick (fun t => b t i)) → K.Plots .arc (fun t => f (a t) (b t)))
    (hz : ∀ (i : ι) (t : ℋ ℝ), K.Bd 0 t → K.Vanish (f 0 (fun j => if j = i then t else 0))) :
    K.Similar (flick (fun t => f t (fun _ => t))) (flick (fun t => f t (fun _ => 0))) := by
  suffices h : ∀ s : Finset ι,
      K.Similar (flick (fun t => f t (fun j => if j ∈ s then t else 0)))
        (flick (fun t => f t (fun _ => 0))) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Scale.Similar.refl (K := K) (f := flick (fun t => f t (fun _ => 0))))
  | @insert i s hi ih =>
    refine Scale.Similar.trans ?_ ih
    refine (flick_peel (fun x y => f x (fun j => if j = i then y else if j ∈ s then x else 0))
      (fun _ _ ha hb => hp _ _ ha ?_) ?_).congr (Ev.all ?_) (Ev.all ?_)
    · intro j
      split_ifs
      · exact hb
      · exact ha
      · exact .const .zero
    · intro t ht
      simpa using hz i t ht
    · intro
      simp [ite_or]
    · intro
      refine congrArg _ (funext fun t => congrArg _ (funext fun j => ?_))
      by_cases h : j = i <;> simp [h, hi]

/-! ### Tracing Detector variations through the head -/

lemma Film.congr {k : PlotKind} {v : ℋ (ℝ → Profile)}
    (h : Film k c u) (he : Ev (u = v)) : Film k c v := by
  have he' (t : ℋ ℝ) : Ev (u t = v t) := he.mono (fun e => congrFun e _)
  exact ⟨fun t ht => (h.air t ht).congr (he' _),
    h.plots.of_similar (fun _ _ => .of_eq (he' _))⟩

lemma Film.const {k : PlotKind} (h : Air c v) : Film k c (fun _ => v) :=
  ⟨fun _ _ => h, .const h.pays⟩

open Ep (LFGood)

abbrev LowLF := LFGood (4*q) 1.008
abbrev Room := LFGood 0.051 1.001

structure LFPath (k : PlotKind) (d c : ℝ) (u : ℋ (ℝ → LF)) : Prop where
  good (t : ℋ ℝ) : K.PlotDom k t → LFGood d c (u t)
  plot : Ep.lfView.Plot k u

abbrev LowPath (k : PlotKind) := LFPath k (4*q) 1.008
abbrev RoomPath (k : PlotKind) := LFPath k 0.051 1.001

variable {k : PlotKind} {f g : ℋ LF}

lemma room (h : LowLF f) : Room f := h.mono le_rfl (by price) (by price)

variable {a b : ℋ (ℝ → LF)}

lemma lf_scale {d : ℝ} (hf : LFGood d c f) {z : ℋ ℝ} (hz : K.Bd 0 z) :
    LFGood d c (z • f) :=
  (hf.const_smul hz).mono le_rfl le_rfl (by simp)

lemma LFPath.scale {d : ℝ} (ha : LFPath k d c a) {z : ℋ ℝ} (hz : K.Bd 0 z) :
    LFPath k d c (fun t => z • a t) :=
  ⟨fun t ht => lf_scale (ha.good t ht) hz, fun x hx =>
    (Scale.Plot.const_bd hz).smul (ha.plot x hx)⟩

lemma LFPath.add {d : ℝ} (ha : LFPath k d c a) (hb : LFPath k d c b) :
    LFPath k d c (fun t => a t + b t) :=
  ⟨fun t ht => (ha.good t ht).add (hb.good t ht),
    fun x hx => (ha.plot x hx).add (hb.plot x hx)⟩

lemma Wick.ray {d : ℝ} {a : ℋ (ℝ → ℝ)} (ha : Wick a) (h : LFGood d c f) :
    LFPath .arc d c (fun t => a t • f) :=
  ⟨fun _ ht => lf_scale h (ha.bd ht), fun x hx => ha.plot.smul (plotLF h x hx)⟩

lemma LFPath.room (ha : LowPath k a) : RoomPath k a :=
  ⟨fun t ht => Bus.room (ha.good t ht), ha.plot⟩

namespace Beat

/-- Three supplies read from possibly separate LF inputs. -/
def varied [Cur] (g : Beat) (i : ℤ) (P : Payload) (B : Fin 3 → LF)
    (j : Addr) := g.inputs (Function.extend g.leaf B (fun _ => B 0) j) i P j

lemma varied_const [Cur] (g : Beat) (i : ℤ) (P : Payload) (f : LF) :
    g.varied i P (fun _ => f) = g.inputs f i P := by
  funext j
  simp [varied, Function.extend]

lemma varied_leaf [Cur] (g : Beat) (i : ℤ) (P : Payload) (B : Fin 3 → LF) (j : Fin 3) :
    g.varied i P B (g.leaf j) = g.inputs (B j) i P (g.leaf j) := by
  rw [varied, g.leaf_inj.extend_apply]

variable {d : ℝ} {m : ℋ Beat} {P : ℋ Payload} {screen : Bool}

def Stocked (g : ℋ Beat) (s : ℋ (Addr → Profile)) :=
  ∀ j : Fin 3, Air (-2) (s (g.leaf j))

lemma Stocked.ok {s : ℋ (Addr → Profile)} (h : Stocked m s) :
    Ep.LeafOK m.gate m.key top s := leafOK_of (fun j => ⟨_, h j⟩)

lemma Good.stock_air (hm : Good m none screen) {s : ℋ (Addr → Profile)} (h : Stocked m s)
    (hf : Room f) (i : ℋ ℤ) : Air (-8) (m.bare f i s) :=
  (hm.bare_rough hf i (row_rapid (fun _ => -2) h)).mono le_rfl (by norm_num)

lemma Good.bare_film (hm : Good m none screen) (ha : RoomPath k a) (i : ℋ ℤ)
    {s : ℋ (ℝ → Addr → Profile)}
    (hs : ∀ j : Fin 3, Film k (-2) (fun t => s t (m.leaf j))) :
    Film k (-8) (fun t => m.bare (a t) i (s t)) := by
  refine ⟨fun t ht => hm.stock_air (fun j => (hs j).air t ht) (ha.good t ht) i, ?_⟩
  have hs' (j : ℋ Addr) (hj : Ev (j ∈ m.row.inputs)) :
      Film k (-2) (fun t => s t j) := by
    obtain ⟨l, e⟩ := leaf_cases hj
    exact (hs l).congr (by evt [e]; rw [e])
  exact (hm.law.bare.plots ha.good i (fun t ht j hj => (hs' j hj).air t ht)
    ha.plot (fun j hj => (hs' j hj).plots)).smul (.const_bd hm.gainBd)

lemma Load.stock (h : Load m none d c P) (hm : Good m none screen)
    (hf : LowLF f) (i : ℋ ℤ) : Stocked m (m.inputs f i P) :=
  fun j => h.input_top hm hf i (by simp)

lemma Load.leaf_film (h : Load m none d c P) (hm : Good m none screen)
    (ha : LowPath k a) (i : ℋ ℤ) (j : Fin 3) :
    Film k (-2) (fun t => m.inputs (a t) i P (m.leaf j)) := by
  have hj : some j ≠ none := by simp
  have p := h.target hj
  exact ⟨fun t ht => h.stock hm (ha.good t ht) i j,
    (hm.active hj).linear.plot (v := 4*q) ⟨by price, by price⟩
      (fun t ht => (ha.good t ht).mono le_rfl (by price) le_rfl) ha.plot i
        (fun _ _ => p.mono h.band le_rfl) (.const p.pays)⟩

lemma Load.detect_air (h : Load m none d c P) (hm : Good m none screen)
    (hf : LowLF f) (i : ℋ ℤ) : Air (-8) (m.detect f i P) :=
  hm.stock_air (h.stock hm hf i) (room hf) i

/-- Transfer from a single-row payload (`Reset.initial`) to the same
payload filled out with data for other rows. -/
def Match (m : ℋ Beat) (P Q : ℋ Payload) : Prop :=
  ∀ j : Fin 3, Ev (P (m.leaf j) = Q (m.leaf j))

lemma Load.matchPay (h : Load m none d c P) {Q : ℋ Payload}
    (he : Match m P Q) : Load m none d c Q :=
  { h with
    target := fun hj => (h.target hj).congr (he _)
    small := fun hj x hx => (h.small hj x hx).congr ((he _).mono (fun e => congrFun e _)) }

lemma Load.detect_match (h : Load m none d c P) (hm : Good m none screen)
    (hf : LowLF f) (i : ℋ ℤ) {Q : ℋ Payload} (he : Match m P Q) :
    K.Similar (m.detect f i P) (m.detect f i Q) := by
  refine (hm.law.bare.congr (room hf) i (h.stock hm hf i).ok
    ((h.matchPay he).stock hm hf i).ok ?_).smul hm.gainBd.modt
  intro x hx
  obtain ⟨j, e⟩ := leaf_cases (b := m) hx
  refine .of_eq ?_
  evt [e, he j] with e hj
  rw [← e, inputs, inputs, hj]

end Beat

namespace Reset

/-- Running beats 1–3 on detector head, LF and epoch actual. -/
def after [Cur] (r : Reset) (f : LF) (i : ℤ) : Op :=
  let next (n : ℕ) := (r.beat n).single f (i+n*Ep.beatShift) (r.pay n)
  fun v => next 3 (next 2 (next 1 v))

variable {r : ℋ Reset} {n : ℕ}

lemma HeadGood.brush (h : HeadGood r) : Brush r 1 :=
  h.first.brush (by decide) rfl

lemma Leg.after (h : Leg r n false) (hf : LowLF f) (i : ℋ ℤ) :
    Loom true 6 ((r.beat n).single f i (r.beat n).unitPay) :=
  h.good.unit.loom h.good hf i

lemma HeadGood.after (h : HeadGood r) (hf : LowLF f) (i : ℋ ℤ) :
    Loom true 18 (r.after f i) := by
  rw [show (18 : ℝ) = 6+6+6 by norm_num]
  exact (h.brush.c.after hf _).comp ((h.brush.b.after hf _).comp (h.brush.a.after hf _))

lemma Leg.after_film (h : Leg r n false) (ha : LowPath k a) (i : ℋ ℤ)
    (hu : Film k c u) :
    Film k (c-6) (fun t => (r.beat n).single (a t) i (r.beat n).unitPay (u t)) :=
  ⟨fun t ht => (h.after (ha.good t ht) i).air (hu.air t ht),
    (h.good.unit.runLaw h.good).plots ha.good ha.plot i hu.air hu.plots⟩

lemma HeadGood.after_film (h : HeadGood r) (ha : LowPath k a) (i : ℋ ℤ)
    (hu : Film k c u) :
    Film k (c-18) (fun t => r.after (a t) i (u t)) := by
  rw [show c-18 = c-6-6-6 by ring]
  exact h.brush.c.after_film ha _ (h.brush.b.after_film ha _ (h.brush.a.after_film ha _ hu))

private def Nom (v w : ℋ Profile) : Prop :=
  Airy v ∧ Airy w ∧ K.Similar v w

private lemma Leg.nom (h : Leg r n false) (i : ℋ ℤ) (h' : Nom v w) :
    Nom ((r.beat n).single 0 i (r.beat n).unitPay v) ((r.beat n).wide w) := by
  refine ⟨(h.after .zero i).airy h'.1, h.loom.airy h'.2.1,
    Scale.Similar.trans ?_ (h.loom.similar h'.1 h'.2.1 h'.2.2)⟩
  exact (h.good.unit.runLaw h.good).nominal i h'.1.choose_spec

lemma HeadGood.nominal (h : HeadGood r) (i : ℋ ℤ) (hv : Airy v) :
    K.Similar (r.after 0 i v) (r.brush 1 v) :=
  (h.brush.c.nom _ (h.brush.b.nom _ (h.brush.a.nom _ ⟨hv, hv, .refl⟩))).2.2

abbrev first (r : Reset) := r.beat 0

/-- Head prepared at probing frequency. Further selectivity
properties will use how the payloads are made. -/
structure Primed (r : ℋ Reset) (ω : ℋ ℝ) : Prop extends HeadGood r where
  freq : K.Mag qbar ω
  load : Beat.Load r.first none (1.5*q) (-20*q) (r.initial ω)

variable {ω : ℋ ℝ} {P : ℋ Payload}

lemma legFactor_mag {ω : ℋ ℝ} (h : K.Mag qbar ω) : K.Mag (1-qbar) (legFactor ω) := by
  unfold legFactor
  dominance

namespace Primed

variable (h : Primed r ω)
include h

lemma ratio : K.Mag (1-qbar) (r.ratio ω) := by
  have f : K.Mag (1-qbar) ((r.beat 0).factor * legFactor ω) := by
    dominance only [h.detector.factor, legFactor_mag h.freq]
  unfold Reset.ratio
  dominance only [mag_star f, h.brush.factor, h.reset.read_mag]

lemma source_air (hp : Beat.Match r.first (r.initial ω) P) (hf : LowLF f) (i : ℋ ℤ) :
    Air (-8-18) (r.source f i P) :=
  (h.after hf i).air ((h.load.matchPay hp).detect_air h.detector hf i)

lemma source_sim (hp : Beat.Match r.first (r.initial ω) P) (hf : LowLF f) (i : ℋ ℤ) :
    K.Similar (r.source f i (r.initial ω)) (r.source f i P) :=
  (h.after hf i).similar (airy (h.load.detect_air h.detector hf i))
    (airy ((h.load.matchPay hp).detect_air h.detector hf i))
    (h.load.detect_match h.detector hf i hp)

lemma source_film (ha : LowPath k a) (i : ℋ ℤ) :
    Film k (-8-18) (fun t => r.source (a t) i (r.initial ω)) :=
  h.after_film ha i (h.detector.bare_film ha.room i (h.load.leaf_film h.detector ha i))

lemma scan_film (ha : RoomPath k a) (i : ℋ ℤ) :
    Film k (-8) (fun t => r.scan i ω (a t)) :=
  h.detector.bare_film ha i (fun j => .const (h.load.stock h.detector .zero i j))

lemma scan_air (hf : Room f) (i : ℋ ℤ) :
    Air (-8) (r.scan i ω f) :=
  h.detector.stock_air (h.load.stock h.detector .zero i) hf i

lemma coef_air (hf : Room f) (i : ℋ ℤ) : Air (-8) (r.coef i ω f) :=
  (h.scan_film (Wick.id.ray hf) i).flick

lemma coef_film (ha : RoomPath k a) (i : ℋ ℤ) : Film k (-8) (fun t => r.coef i ω (a t)) :=
  ⟨fun t ht => h.coef_air (ha.good t ht) i,
    .pcoeff (K := K) (w := fun t s => r.scan i ω (s • a t)) (l := .arc)
      (fun _ hs => (h.scan_film (ha.scale hs) i).plots) 1⟩

lemma coef_scale (hf : Room f) (i : ℋ ℤ) {z : ℋ ℝ} (hz : K.Bd 0 z) :
    K.Similar (r.coef i ω (z • f)) (z • r.coef i ω f) := by
  refine (flick_scale (h.scan_film (Wick.id.ray hf) i).plots hz).congr (Ev.all ?_) (Ev.all rfl)
  intro
  simp only [flick, Reset.coef, smul_smul, mul_comm z]

lemma coef_add (hf : Room f) (hg : Room g) (i : ℋ ℤ) :
    K.Similar (r.coef i ω (f + g)) (r.coef i ω f + r.coef i ω g) := by
  refine (flick_diag (f := fun x y => r.scan i ω (x • f + y • g)) ?_ ?_ ?_).congr ?_ ?_
  · exact fun y hy => (h.scan_film ((Wick.id.ray hf).add ((Wick.const hy).ray hg)) i).plots
  · exact fun x hx => (h.scan_film (((Wick.const hx).ray hf).add (Wick.id.ray hg)) i).plots
  · exact (h.scan_film ((Wick.id.ray hf).add (Wick.id.ray hg)) i).plots
  · simp [flick, Reset.coef, smul_add]
  · simp [flick, Reset.coef]

end Primed

abbrev fixed [Cur] (r : Reset) (i : ℤ) (ω : ℝ) := r.first.inputs 0 i (r.initial ω)

/-- Darkness at the nominal detector and rejection of any
single-slot replacement. -/
structure Selective (r : ℋ Reset) (ω : ℋ ℝ) : Prop extends Primed r ω where
  dark (i : ℋ ℤ) : K.Vanish (r.scan i ω 0)
  rejects (i : ℋ ℤ) {s : ℋ (Addr → Profile)}
    (hs : Beat.Stocked r.first s)
    (j : Fin 3)
    (he : ∀ l : Fin 3, l ≠ j → Ev (s (r.first.leaf l) = r.fixed i ω (r.first.leaf l))) :
    Ep.Muted (r.first.bare 0 i s)

namespace Selective

variable (h : Selective r ω)
include h

lemma nominal (i : ℋ ℤ) : K.Vanish (r.source 0 i (r.initial ω)) :=
  (h.after .zero i).vanish (airy (h.scan_air .zero i)) (h.dark i)

/-- Remove downstream LF variation (also downstream epochs). -/
lemma freeze (hf : LowLF f) (i : ℋ ℤ) :
    K.Similar (flick (fun t => r.source (t • f) i (r.initial ω)))
      (flick (fun t => r.brush 1 (r.first.detect (t • f) i (r.initial ω)))) := by
  let p : ℋ (ℝ → ℝ → Profile) :=
    fun x y => r.after (y • f) i (r.first.detect (x • f) i (r.initial ω))
  refine (flick_peel p ?_ ?_).trans ?_
  · intro a b ha hb
    have af := ha.ray hf
    exact (h.after_film (hb.ray hf) i (h.detector.bare_film af.room i
      (h.load.leaf_film h.detector af i))).plots
  · intro t ht
    simp only [p, zero_smul]
    exact (h.after (lf_scale hf ht) i).vanish (airy (h.scan_air .zero i)) (h.dark i)
  · simp only [p, zero_smul]
    apply Scale.Similar.pcoeff
    exact fun t ht => h.toHeadGood.nominal i
      (airy (h.load.detect_air h.detector (lf_scale hf ht) i))

/-- Remove the variations of all three token deliveries. -/
lemma isolate (hf : LowLF f) (i : ℋ ℤ) :
    K.Similar (flick (fun t => r.brush 1 (r.first.detect (t • f) i (r.initial ω))))
      (flick (fun t => r.brush 1 (r.scan i ω (t • f)))) := by
  let leaf : ℋ ((Fin 3 → ℝ) → Addr → Profile) :=
    fun u => r.first.varied i (r.initial ω) (fun j => u j • f)
  refine (flick_peel_family (fun t u => r.brush 1 (r.first.bare (t • f) i (leaf u)))
    ?_ ?_).congr (Ev.all ?_) (Ev.all ?_)
  · intro a b ha hb
    refine h.brush.loom.plots (h.detector.bare_film (ha.ray (room hf)) i ?_)
    intro j
    simp only [leaf, Beat.varied_leaf]
    exact h.load.leaf_film h.detector ((hb j).ray hf) i j
  · intro j t ht
    simp only [zero_smul]
    refine h.brush.vanish (h.rejects i ?_ j ?_)
    · intro l
      simp only [leaf, Beat.varied_leaf]
      split
      · exact h.load.stock h.detector (lf_scale hf ht) i l
      · simp only [zero_smul]
        exact h.load.stock h.detector .zero i l
    · intro l hl
      simp only [leaf, Beat.varied_leaf, ite_eq_right hl, zero_smul]
      exact Ev.all trivial
  · intro
    simp only [leaf, Beat.varied_const]
    rfl
  · intro
    simp only [leaf, zero_smul, Beat.varied_const]
    rfl

/-- Identification of the response based on frozen-token variation. -/
lemma response (hf : LowLF f) (i : ℋ ℤ) :
    K.Similar (flick (fun t => r.source (t • f) i (r.initial ω)))
      (r.brush 1 (r.coef i ω f)) :=
  ((h.freeze hf i).trans (h.isolate hf i)).trans
    (h.brush.loom.flick_map (h.scan_film (Wick.id.ray (room hf)) i))

/-- Quadratic remainder at detector source; rescale into a macroscopic
plot and use `response`. -/
lemma tiny {d : ℝ} (hd : Ep.b ≤ d) (hf : LFGood (4*q) d f) (i : ℋ ℤ)
    (hp : Beat.Match r.first (r.initial ω) P) :
    Air (d-30) (r.source f i P) ∧
    Air (2*d-30) (r.source f i P - r.brush 1 (r.coef i ω f)) := by
  let t : ℋ ℝ := K.val ^ (2-d)
  have ht : K.Mag (2-d) t := K.pow_mag _
  let g : ℋ LF := t⁻¹ • f
  have hg : LowLF g := (hf.const_smul ht.inv.bd).mono le_rfl le_rfl (by price)
  have e : Ev (t • g = f) := ht.lo.ne_zero.mono fun h => smul_inv_smul₀ h _
  let u : ℋ (ℝ → Profile) := fun s => r.source (s • g) i (r.initial ω)
  have hu : Film .arc (-8-18) u := h.source_film (Wick.id.ray hg) i
  have H : LowLF f := hf.mono le_rfl le_rfl (by price)
  have hc : K.Similar (t • flick u) (r.brush 1 (r.coef i ω f)) := by
    refine (flick_scale hu.plots (ht.bd.mono (by price))).symm.trans ?_
    refine (h.response H i).congr ?_ (Ev.all rfl)
    evt [e]
    simp only [u, mul_comm t, mul_smul, e]
  have ha := (h.brush.loom.air (h.coef_air (room H) i))
  have hc' : Air (d-30) (r.brush 1 (r.coef i ω f)) :=
    ((hu.flick.smul ht.bd).of_similar ha hc).mono le_rfl (by price)
  have hu' : K.Similar (u t - u 0) (r.source f i P) := by
    refine Scale.Similar.trans ?_ (h.source_sim hp H i)
    intro y
    refine ((h.nominal i y).neg).congr ?_
    evt [e]
    simp [u, e]
  have diff : Air (2*d-30) (r.source f i P - r.brush 1 (r.coef i ω f)) :=
    ((hu.linear ht.bd (by price)).of_similar ((h.source_air hp H i).sub ha)
      (hu'.sub hc)).mono le_rfl (by price)
  exact ⟨((diff.mono le_rfl (by price)).add hc').congr (by simp), diff⟩

end Selective

namespace Primed

variable (h : Primed r ω)
include h

lemma scan_sync (hf : Room f) (hg : Room g) (i j : ℋ ℤ)
    (he : ∀ x : ℋ (X 4), K.Negl (f x - g (x + X.cons (Ep.mark j) 0))) :
    K.Similar (r.scan i ω f) (r.scan (i+j) ω g) := by
  let τ : Ep.RefTime := ⟨false, j⟩
  have ht (s) : τ.has s := by intro hc; cases hc
  refine (h.detector.law.bare.sync hf hg i
    (h.load.stock h.detector .zero _).ok (h.load.stock h.detector .zero _).ok
    (ht _) (fun x _ _ => he x) ?_).smul h.detector.gainBd.modt
  have ha : τ.Agrees Ep.lfView (0 : ℋ LF) 0 := by
    intro x _ _
    simp only [Pi.zero_apply, sub_self]
    exact .zero
  intro x hx
  obtain ⟨l, e⟩ := Beat.leaf_cases (b := r.first) hx
  have hl : some l ≠ none := by simp
  refine ((h.detector.active hl).linear.sync (v := 4*q) ⟨by price, by price⟩ .zero .zero
    ha i (ht _) ((h.load.target hl).mono h.load.band le_rfl)).congr ?_ ?_
  · evt [e]; rw [← e]; rfl
  · evt [e]; rw [← e]; rfl

lemma reply_bd (hf : Room f) (i : ℋ ℤ) : K.Bd 56 (r.reply i ω f) :=
  (h.reset.read_bd (h.brush.loom.air (h.coef_air hf i))).mono (by price)

lemma reply_sync (hf : Room f) (hg : Room g) (i j : ℋ ℤ)
    (he : ∀ x : ℋ (X 4), K.Negl (f x - g (x + X.cons (Ep.mark j) 0))) :
    K.Negl (r.reply i ω f - r.reply (i+j) ω g) := by
  refine ((h.reset.loom.comp h.brush.loom).similar
    (airy (h.coef_air hf i)) (airy (h.coef_air hg _)) ?_).pos (r.slot last) 0
  apply Scale.Similar.pcoeff
  intro t ht
  change K.Bd 0 t at ht
  refine h.scan_sync (lf_scale hf ht) (lf_scale hg ht) i j ?_
  intro x
  simp only [Pi.smul_apply, ← smul_sub]
  dominance only [he x, ht]

lemma reply_plot (ha : RoomPath k a) (i : ℋ ℤ) :
    K.Plot k (fun t => r.reply i ω (a t)) :=
  ((h.reset.loom.comp h.brush.loom).plots (h.coef_film ha i)).pos (r.slot last) 0

lemma reply_add (hf : Room f) (hg : Room g) (i : ℋ ℤ) :
    K.Negl (r.reply i ω (f + g) - (r.reply i ω f + r.reply i ω g)) := by
  have af := airy (h.coef_air hf i)
  have ag := airy (h.coef_air hg i)
  have l := h.reset.loom.comp h.brush.loom
  have e := ((l.similar (airy (h.coef_air (hf.add hg) i)) (af.add ag) (h.coef_add hf hg i)).trans
    (l.add af ag)).pos (r.slot last) 0
  simp only [map_add] at e
  exact e

lemma reply_scale (hf : Room f) (i : ℋ ℤ) {z : ℋ ℝ} (hz : K.Bd 0 z) :
    K.Negl (r.reply i ω (z • f) - z • r.reply i ω f) := by
  have af := airy (h.coef_air hf i)
  have l := h.reset.loom.comp h.brush.loom
  have e := ((l.similar (airy (h.coef_air (lf_scale hf hz) i)) (af.scale hz.modt)
    (h.coef_scale hf i hz)).trans (l.smul_real af hz.modt)).pos (r.slot last) 0
  refine e.congr (Ev.all ?_)
  intro
  dsimp only
  rw [Pi.sub_apply, ← Complex.coe_smul z (r.send _), map_smul, Pi.smul_apply, Complex.coe_smul]
  rfl

lemma reply_zero (hf : Room f) (i : ℋ ℤ)
    (hz : K.Vanish (r.brush 1 (r.coef i ω f))) :
    K.Negl (r.reply i ω f) :=
  (h.reset.loom.vanish (airy (h.brush.loom.air (h.coef_air hf i))) hz).pos (r.slot last) 0

end Primed
end Reset

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
