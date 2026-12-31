module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Candles

/-!
# Polarized Jacobi polynomial

Start with an empty-background wave and the periodic and secular
coefficients of its vacuum series (through third order). Linearize
in an arbitrary direction. This gives a finite expansion for each of
the base metric and a Jacobi field about it. The Jacobi field solves
its linearized equation through order two, even if we add a constant
to the time variable in the secular term.

This is done here for real wave data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Filter Ultra WGeo Years
open scoped Real Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped FastInstances.Euclidean
sb_fix_matrix

namespace Trine

open Ward
open Tune

/-! ### Two polarization identities -/

section
variable {X Y : Type} [Add X] [AddCommGroup Y] [Module ℝ Y]

lemma bil (f : X → X → Y)
    (ha : ∀ x y z, f (x+y) z = f x z + f y z)
    (hs : ∀ x y, f x y = f y x) (x y) :
    f x y = (1/2:ℝ) • (f (x+y) (x+y) - f x x - f y y) := by
  rw [ha, hs x (x+y), hs y (x+y), ha, ha, hs y x]
  module

lemma tri (f : X → X → X → Y)
    (ha : ∀ x y z w, f (x+y) z w = f x z w + f y z w)
    (hs : ∀ x y z, f x y z = f y z x) (x y) :
    f y x x =
      (1/6:ℝ) • (f (x+x+y) (x+x+y) (x+x+y) - (2:ℝ) • f (x+y) (x+y) (x+y) -
        (6:ℝ) • f x x x + f y y y) := by
  have hb a b c d : f a (b+c) d = f a b d + f a c d := by
    rw [hs, ha, ← hs a b, ← hs a c]
  have hc a b c d : f a b (c+d) = f a b c + f a b d := by
    rw [hs, hb, ← hs a b c, ← hs a b d]
  simp only [ha, hb, hc]
  rw [hs x x y, hs x y x, hs y y x, hs y x y]
  module

end

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Quill.Ink.sub [Collar.Theory]
    {p} {b h j} (hh : Quill.Ink b h p) (hj : Quill.Ink b j p) : Quill.Ink b (h-j) p := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ j]
  exact hh.add (hj.scale _)

lemma ReT_add (a b) : ReT (a+b) = ReT a + ReT b := by
  ext
  simp [ReT]

lemma ReT_mul (r : ℝ) (a) : ReT ((r : ℂ) • a) = r • ReT a := by
  ext
  simp [ReT, -Complex.coe_smul]

/-! ### Coefficient maps -/

section
variable [Request] [Design] [Moment]

/-- Real oscillator datum. -/
def core (v : Tune) : GravPair := Tune.data (re v)

lemma apo_core (v : Tune) : apo (core v).1 = core v :=
  (real_re v).apo_eq

lemma flip_core (v : Tune) : (core v).flip = core v := by
  rw [← apo_core, GravPair.flip, apo]
  simp

lemma core_eq {v : Tune} (hv : real v) : core v = Tune.data v := by rw [core, hv.re]

lemma core_state [OscAPI] (v : Tune) : (core v).State := data_state _

lemma core_add (v x) : core (v+x) = core v + core x := by simp [core]

lemma core_mul (r : ℝ) (v) : core (r • v) = (r : ℂ) • core v := by
  rw [core, map_smul, ← Complex.coe_smul, map_smul, core]

variable [SecMetric]

/-- Free field. -/
def solo (v : Tune) : Rep := ReT (med1 (core v))

/-- Second coefficient, bilinear convention. -/
def duet (v x : Tune) : Rep := ReT (med2 (core v) (core x))

/-- Third coefficient, periodic part. -/
def trio (v x y : Tune) : Rep := ReT (med3 (core v) (core x) (core y))

/-- Secular slope data. -/
def climb (v x y : Tune) : GravPair := sec3 (core v) (core x) (core y)

/-- Slope of the third coefficient. -/
def high (v x y : Tune) : Rep := ReT (med1 (climb v x y))

/-- Full third coefficient, allowing for time centering. -/
def crest (s : ℝ) (v x y : Tune) : Rep :=
  fun p => trio v x y p + ((p 0 + s) / (2*π)) • high v x y p

lemma solo_eq (v) : solo v = rl1 (core v).1 := by rw [rl1, apo_core, solo]

lemma duet_eq (v) : duet v v = rl2 (core v).1 := by rw [rl2, apo_core, duet]

lemma trio_eq (v) : trio v v v = rl3 (core v).1 := by rw [rl3, apo_core, trio]

variable [SecNorm] [MetricTheory] [OscAPI]
open Ward.MetricTheory

lemma climb_state (v x y) : (climb v x y).State :=
  state4 (core_state _) (core_state _) (core_state _)

lemma climb_flip (v x y) : (climb v x y).flip = climb v x y := by
  rw [climb, ← flip4 (core_state _) (core_state _) (core_state _)]
  simp only [flip_core]

lemma apo_climb (v x y) : apo (climb v x y).1 = climb v x y :=
  have h := congrArg Prod.snd (climb_flip v x y)
  Prod.ext rfl h

lemma high_eq (v x y) : high v x y = rl1 (climb v x y).1 := by rw [rl1, apo_climb, high]

lemma crest_eq (v) : crest 0 v v v = rtilde (core v).1 := by
  funext p
  rw [crest, rtilde, affineR, add_zero, trio_eq, high_eq, rl4, apo_core, climb]

section
variable (s : ℝ)

lemma solo_add (u v) : solo (u+v) = solo u + solo v := by
  unfold solo
  rw [core_add,
    add1 (core_state _) (core_state _), ReT_add]

lemma solo_mul (r : ℝ) (v) : solo (r • v) = r • solo v := by
  unfold solo
  rw [core_mul, smul1 _ (core_state _), ReT_mul]

lemma duet_add (u v x) : duet (u+v) x = duet u x + duet v x := by
  unfold duet
  rw [core_add,
    add2 (core_state _) (core_state _) (core_state _), ReT_add]

lemma duet_mul (r : ℝ) (v x) : duet (r • v) x = r • duet v x := by
  unfold duet
  rw [core_mul, smul2 _ (core_state _) (core_state _), ReT_mul]

lemma duet_swap (v x) : duet v x = duet x v := by
  unfold duet
  rw [swap2 (core_state _) (core_state _)]

lemma trio_add (u v x y) : trio (u+v) x y = trio u x y + trio v x y := by
  unfold trio
  rw [core_add,
    add3 (core_state _) (core_state _) (core_state _) (core_state _), ReT_add]

lemma trio_mul (r : ℝ) (v x y) : trio (r • v) x y = r • trio v x y := by
  unfold trio
  rw [core_mul, smul3 _ (core_state _) (core_state _) (core_state _), ReT_mul]

lemma trio_cycle (v x y) : trio v x y = trio x y v := by
  unfold trio
  rw [cycle3 (core_state _) (core_state _) (core_state _)]

lemma climb_add (u v x y) : climb (u+v) x y = climb u x y + climb v x y := by
  unfold climb
  rw [core_add,
    add4 (core_state _) (core_state _) (core_state _) (core_state _)]

lemma climb_mul (r : ℝ) (v x y) : climb (r • v) x y = (r : ℂ) • climb v x y := by
  unfold climb
  rw [core_mul, smul4 _ (core_state _) (core_state _) (core_state _)]

lemma climb_cycle (v x y) : climb v x y = climb x y v := by
  unfold climb
  rw [cycle4 (core_state _) (core_state _) (core_state _)]

lemma high_add (u v x y) : high (u+v) x y = high u x y + high v x y := by
  unfold high
  rw [climb_add, add1 (climb_state ..) (climb_state ..), ReT_add]

lemma high_mul (r : ℝ) (v x y) : high (r • v) x y = r • high v x y := by
  unfold high
  rw [climb_mul, smul1 _ (climb_state ..), ReT_mul]

lemma high_cycle (v x y) : high v x y = high x y v := by unfold high; rw [climb_cycle]

lemma crest_add (u v x y) : crest s (u+v) x y = crest s u x y + crest s v x y := by
  funext p
  simp only [crest, trio_add, high_add, Pi.add_apply, smul_add]
  abel

lemma crest_mul (r : ℝ) (v x y) : crest s (r • v) x y = r • crest s v x y := by
  funext p
  simp only [crest, trio_mul, high_mul, Pi.smul_apply, smul_add]
  rw [smul_comm r ((p 0 + s) / _)]

lemma crest_cycle (v x y) : crest s v x y = crest s x y v := by
  funext p
  rw [crest, crest, trio_cycle, high_cycle]
end

/-! ### Wall -/
open Quill
open ADS.Cal FG

variable [Collar.Theory]
variable (p : V 4)

lemma solo_ink (v) : Ink bg (solo v) p := by
  rw [solo_eq]
  exact real_ink (real_cubic (core_state _).pos).exact1 p

lemma high_ink (v x y) : Ink bg (high v x y) p := by
  rw [high_eq]
  exact real_ink (real_cubic (climb_state ..).pos).exact1 p

lemma duet_ink (v x) : Ink bg (duet v x) p := by
  have d u : Ink bg (duet u u) p := by
    rw [duet_eq]
    exact real_ink (real_cubic (core_state _).pos).exact2 p
  rw [bil duet duet_add duet_swap]
  exact (((d _).sub (d _)).sub (d _)).scale _

lemma trio_ink (v x y) : Ink bg (trio v x y) p := by
  have d u : Ink bg (trio u u u) p := by
    rw [trio_eq]
    exact real_ink (real_cubic (core_state _).pos).exact3 p
  have g u : Ink bg (trio v u u) p := by
    rw [tri trio trio_add trio_cycle]
    exact ((((d _).sub ((d _).scale _)).sub ((d _).scale _)).add (d _)).scale _
  rw [bil (trio v) (?_) (?_)]
  · exact (((g _).sub (g _)).sub (g _)).scale _
  · intro a b c
    rw [trio_cycle, trio_add, ←trio_cycle v a, ←trio_cycle v b]
  · intro a b
    rw [trio_cycle v a, trio_cycle v b]
    unfold trio
    rw [swap3 (core_state _) (core_state _) (core_state _)]

lemma crest_ink (s v x y) : Ink bg (crest s v x y) p :=
  (trio_ink p v x y).add ((high_ink p v x y).smul (by
    simp only [div_eq_mul_inv]
    exact ((nice_proj 0).add (nice_const s)).mul (nice_const _)))

/-! ### Polarized equation -/

open WAction

local notation "U" => dN defZ bg
local notation "V₂" => d2N defZ bg
local notation "W₃" => d3N defZ bg

variable {p} (hp : 0 ≤ defZ p)

include hp
section
omit [Collar.Theory]

lemma vac_solo (v) : U (solo v) p = 0 := by
  rw [solo_eq]
  exact (real_cubic (core_state _).pos).vac1 p (tube_of_z hp)

lemma vac_high (v x y) : U (high v x y) p = 0 := by
  rw [high_eq]
  exact (real_cubic (climb_state ..).pos).vac1 p (tube_of_z hp)
end

lemma vac_pair (v x) : U (duet v x) p + V₂ (solo v) (solo x) p = 0 := by
  let m a b := U (duet a b) p + V₂ (solo a) (solo b) p
  have d a : m a a = 0 := by
    unfold m
    rw [duet_eq, solo_eq]
    exact (real_cubic (core_state _).pos).vac2 p (tube_of_z hp)
  change m v x = 0
  rw [bil m ?_ ?_]
  · simp only [d, sub_self, smul_zero]
  · intro a b c
    unfold m
    have s v := (solo_ink p v).side.nice
    have t v := (duet_ink p v c).side.nice
    rw [duet_add, solo_add, (dN_slot defZ bg p).add (t a) (t b),
      (d2N_slot1 defZ bg p _).add (s a) (s b), add_add_add_comm]
  · intro a b
    have e : V₂ (solo a) (solo b) = V₂ (solo b) (solo a) := d2T_comm .ric defZ 0 bg _ _
    unfold m
    rw [duet_swap, e]

private lemma vac_diag (s v) :
    U (crest s v v v) p + W₃ (solo v) (solo v) (solo v) p +
      (3:ℝ) • V₂ (solo v) (duet v v) p = 0 := by
  have e : crest s v v v = crest 0 v v v + (s / (2*π)) • high v v v := by
    funext q
    simp only [crest, Pi.add_apply, Pi.smul_apply, add_zero, add_div, add_smul, add_assoc]
  have k := high_ink p v v v
  rw [e, (dN_slot defZ bg p).add (crest_ink p 0 v v v).side.nice (k.scale _).side.nice,
    (dN_slot defZ bg p).smul _ k.side.nice, vac_high hp, smul_zero, add_zero, crest_eq,
    solo_eq, duet_eq]
  exact (real_cubic (core_state _).pos).vac3 p (tube_of_z hp)

lemma vac_three (s v x) :
    (W₃ (solo v) (solo v) (solo x) p +
      V₂ (duet v v) (solo x) p + V₂ (solo v) (duet x v) p) +
    (V₂ (solo v) (duet x v) p + U (crest s x v v) p) = 0 := by
  let m a b c :=
    (W₃ (solo b) (solo c) (solo a) p +
      V₂ (solo a) (duet b c) p + V₂ (solo b) (duet c a) p) +
    (V₂ (solo c) (duet a b) p + U (crest s a b c) p)
  have d a : m a a a = 0 := by
    unfold m
    rw [← vac_diag hp s a, show (3:ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul]
    abel
  suffices m x v v = 0 by
    unfold m at this
    rw [duet_swap v x] at this
    have e : V₂ (duet v v) (solo x) = V₂ (solo x) (duet v v) :=
      d2T_comm .ric defZ 0 bg _ _
    rwa [e]
  rw [tri m ?_ ?_]
  · simp [d]
  · intro a b c d
    have n u := (solo_ink p u).side.nice
    have l u v := (duet_ink p u v).side.nice
    have k u := (crest_ink p s u c d).side.nice
    have e : duet d (a+b) = duet d a + duet d b := by
      rw [duet_swap, duet_add, duet_swap a, duet_swap b]
    unfold m
    rw [e, duet_add, solo_add, crest_add, (d3N_slot3 defZ bg p _ _).add (n a) (n b),
      (d2N_slot1 defZ bg p _).add (n a) (n b),
      (d2N_slot2 defZ bg p _).add (l d a) (l d b), (d2N_slot2 defZ bg p _).add (l a c) (l b c),
      (dN_slot defZ bg p).add (k a) (k b)]
    abel
  · intro a b c
    have e (x y z : Rep) : W₃ x y z = W₃ y z x :=
      (d3T_comm12 .ric defZ 0 bg _ _ _).trans (d3T_comm23 ..)
    unfold m
    rw [crest_cycle, e (solo b)]
    abel

end

/-! ### Evaluate the equation through second order -/

open Quill WAction FG ADS.Cal

def jet (A B C : Rep) (t : ℝ) : Rep := A + t • B + (t^2/2) • C

section

variable (A B C : Rep)

lemma jet_zero : jet A B C 0 = A := by simp [jet]

lemma vel_jet : WAction.vel (jet A B C) = fun t => B + t • C := by
  funext t p
  let f (r : ℝ) := A p + r • B p + (r^2/2) • C p
  have s : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      (((contDiff_id.pow 2).div_const 2).smul contDiff_const)
  change dotM f t = _
  rw [dotM_real (niceAtM_real.mpr (.of_contDiff s))]
  have d : HasDerivAt (fun r : ℝ => r^2/2) t t := by
    convert! (hasDerivAt_pow 2 t).div_const 2 using 1
    ring
  simpa only [one_smul] using! ((((hasDerivAt_id' t).smul_const (B p)).const_add (A p)).add
    (d.smul_const (C p))).deriv

lemma first_jet : WAction.vel (jet A B C) 0 = B := by rw [vel_jet]; simp

lemma second_jet : WAction.vel (WAction.vel (jet A B C)) 0 = C := by
  rw [vel_jet]
  exact stylo_vel

lemma nice_jet {p} (hA : niceM A p) (hB : niceM B p) (hC : niceM C p) :
    niceJointM (jet A B C) 0 p := by
  apply niceJointM_real.mpr
  have s : SmoothNear Prod.snd ((0:ℝ), p) := .of_contDiff contDiff_snd
  filter_upwards [(niceM_real.mp hA).comp s, (niceM_real.mp hB).comp s, (niceM_real.mp hC).comp s]
    with q h j k
  exact (h.add (contDiffAt_fst.smul j)).add (((contDiffAt_fst.pow 2).div_const 2).smul k)

end

section
variable [Collar.Theory]
variable {p} {g h : ℝ → Rep} {t}
  (hg : niceJointM g t p) (hd : (g t p).det ≠ 0) (hh : niceJointM h t p)
include hg hd hh
local notation "D" => WAction.vel

private lemma near_dN : niceAtM (fun s => dN defZ (g s) (h s) p) t :=
  (niceJoint_dT .ric (Collar.nice_z _) (niceJoint.const 0) hg hd hh).time

lemma deriv_dN :
    deriv (fun s => dN defZ (g s) (h s) p) t =
    d2N defZ (g t) (D g t) (h t) p + dN defZ (g t) (D h t) p := by
  rw [← dotM_real (near_dN hg hd hh), dotM_dN _ hg hd hh]

lemma second_dN :
    iteratedDeriv 2 (fun s => dN defZ (g s) (h s) p) t =
    (d3N defZ (g t) (D g t) (D g t) (h t) p +
      d2N defZ (g t) (D (D g) t) (h t) p + d2N defZ (g t) (D g t) (D h t) p) +
    (d2N defZ (g t) (D g t) (D h t) p + dN defZ (g t) (D (D h) t) p) := by
  have e : deriv (fun s => dN defZ (g s) (h s) p) =ᶠ[𝓝 t]
      fun s => d2N defZ (g s) (D g s) (h s) p + dN defZ (g s) (D h s) p := by
    rw [← hoodAt_real]
    filter_upwards [hoodJoint_time.eventually hg.eventually, hoodJoint_time.eventually hh.eventually,
      hg.time.det.eventually_ne hd] with s hg hh hd
    exact deriv_dN hg hd hh
  have dg : niceJointM (D g) t p := hg.diffTime
  have dh : niceJointM (D h) t p := hh.diffTime
  have a : niceAtM (fun s => d2N defZ (g s) (D g s) (h s) p) t :=
    (niceJoint_d2T .ric (Collar.nice_z _) (niceJoint.const 0) hg hd dg hh).time
  have b := near_dN hg hd dh
  rw [iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq, ← dotM_real (a.add b), dotM_add a b,
    dotM_d2N _ hg hd dg hh, dotM_dN _ hg hd dh]

end

variable [Request] [Design] [Moment] [SecMetric]

def stage (v : Tune) : ℝ → Rep :=
  jet bg (solo v) (duet v v)

def field (s : ℝ) (v x : Tune) : ℝ → Rep :=
  jet (solo x) (duet x v) (crest s x v v)

section
variable [Collar.Theory] [SecNorm] [MetricTheory] [OscAPI]

lemma field_ink (s v x a p) : Ink bg (field s v x a) p :=
  ((solo_ink ..).add ((duet_ink ..).scale _)).add ((crest_ink ..).scale _)

lemma stage_sym (v a p) : SymSide (stage v a) p :=
  side_add (side_add bg_metric.toSymSide ((solo_ink ..).scale _).side)
    ((duet_ink ..).scale _).side

theorem vacuum (s v x) {p} (hp : 0 ≤ defZ p) (n : ℕ) (hn : n ≤ 2) :
    iteratedDeriv n (fun a => dN defZ (stage v a) (field s v x a) p) 0 = 0 := by
  have g := nice_jet _ _ _ bg_metric.nice (solo_ink p v).side.nice (duet_ink p v v).side.nice
  have h := nice_jet _ _ _ (solo_ink p x).side.nice (duet_ink p x v).side.nice
    (crest_ink p s x v v).side.nice
  unfold stage field
  interval_cases n
  · rw [iteratedDeriv_zero, jet_zero, jet_zero, vac_solo hp]
  · rw [iteratedDeriv_one, deriv_dN g _ h, jet_zero, jet_zero, first_jet, first_jet,
      duet_swap x, add_comm, vac_pair hp]
    rw [jet_zero]; exact bg_metric.det_ne
  · rw [second_dN g _ h]
    · simp only [jet_zero, second_jet, first_jet, vac_three hp]
    · rw [jet_zero]; exact bg_metric.det_ne
end

/-! ### Identities -/

omit [SecMetric] in
lemma core_bleached (x) : bleached (Tune.data x) = (core x).1 := by
  unfold bleached core
  have e : re x = (2 : ℂ)⁻¹ • (x + rev x) := by
    change (2 : ℝ)⁻¹ • (x + rev x) = _
    rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [e, map_smul, map_add, rev_data]

lemma field_re (s v x a) : field s v (re x) a = field s v x a := by
  unfold field solo duet crest trio high climb core
  rw [(real_re x).re]

lemma field_shift (s t v x a) :
    field s v x a - field t v x a =
      (a^2 * (s-t)/(4*π)) • high x v v := by
  funext p
  simp only [field, jet, crest, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  module

variable [SecNorm] [MetricTheory] [OscAPI]

lemma solo_data (x) : solo x = ReT (med1 (Tune.data x)) := by
  rw [solo_eq, ← core_bleached, rl1_bleached (data_state _)]

lemma hue_xray (x : Tune) (c : ℂ) :
    castHue c (xray x) = Canvas.rev (solo (c • x)) := by
  rw [xray_eq_revTime, hue_revTime, solo_data, map_smul, MetricTheory.smul1 _ (data_state _)]
  rfl

lemma field_add (s v x y a) : field s v (x+y) a = field s v x a + field s v y a := by
  simp only [field, jet, solo_add, duet_add, crest_add, smul_add]
  abel

lemma field_mul (s v) (r : ℝ) (x a) : field s v (r • x) a = r • field s v x a := by
  rw [field, field, jet, jet, solo_mul, duet_mul, crest_mul,
    smul_comm a, smul_comm (a^2/2), ← smul_add, ← smul_add]

open Ward.MetricTheory

lemma solo_periodic (v p) : solo v (p + tx (2*π) 0) = solo v p := by
  have e := congrFun (exact1 (core_state v)).per p
  rw [RSec.shiftT, show tx (p 0 + 2*π) (sp p) = p + tx (2*π) 0 by
    simpa using (tx_add (p 0) (2*π) (sp p) 0)] at e
  rw [solo, ReT, ReT, e]

lemma duet_periodic (v x p) : duet v x (p + tx (2*π) 0) = duet v x p := by
  have e := congrFun (exact2 (core_state v) (core_state x)).per p
  rw [RSec.shiftT, show tx (p 0 + 2*π) (sp p) = p + tx (2*π) 0 by
    simpa using (tx_add (p 0) (2*π) (sp p) 0)] at e
  rw [duet, ReT, ReT, e]

end Trine

/-! ### Inversion symmetry -/

open RSec Ward

def reflector : Rep →ₗ[ℝ] Rep where
  toFun h := fun p => pull (h (Yard.flip p)) (-eta 4)
  map_add' _ _ := by funext p; simp only [pull, mul_add, add_mul, Pi.add_apply]
  map_smul' _ _ := by funext p; simp [pull]

lemma reflector_apply (h p) : reflector h p = pull (h (Yard.flip p)) (-eta 4) := rfl

lemma reflector_ReT (h) : reflector (ReT h) = ReT (invert h) := by
  funext p
  rw [reflector_apply, ReT, ReT, invert_apply, re_pullBoth]

namespace Trine

open Tune Ward.MetricTheory

variable [Request] [Design] [Moment] [SchAPI] [OscAPI] [TT.Theory]

lemma core_stepI (v) : StepI (core v) (core (inv v)) := by
  rw [core, core, ← Reality.re (by intro w; exact rev_inv w)]
  exact stepI_data _

variable [SecMetric] [SecNorm] [MetricTheory]

lemma inv_solo (v) : reflector (solo v) = solo (inv v) := by
  unfold solo
  rw [reflector_ReT, invert1 (core_state v)
    (core_state _) (core_stepI v)]

lemma inv_duet (v x) : reflector (duet v x) = duet (inv v) (inv x) := by
  unfold duet
  rw [reflector_ReT, invert2 (core_state v) (core_state x)
    (core_state _) (core_state _) (core_stepI v) (core_stepI x)]

lemma inv_trio (v x y) : reflector (trio v x y) = trio (inv v) (inv x) (inv y) := by
  unfold trio
  rw [reflector_ReT, invert3 (core_state v) (core_state x) (core_state y)
    (core_state _) (core_state _) (core_state _) (core_stepI v) (core_stepI x) (core_stepI y)]

lemma climb_stepI (v x y) : StepI (climb v x y) (climb (inv v) (inv x) (inv y)) :=
  invert4 (core_state _) (core_state _) (core_state _) (core_state _) (core_state _)
    (core_state _) (core_stepI _) (core_stepI _) (core_stepI _)

lemma inv_high (v x y) : reflector (high v x y) = high (inv v) (inv x) (inv y) := by
  unfold high
  rw [reflector_ReT, invert1 (climb_state ..) (climb_state ..) (climb_stepI v x y)]

lemma inv_crest (s v x y) :
    reflector (crest s v x y) = crest s (inv v) (inv x) (inv y) := by
  funext p
  rw [reflector_apply, crest, crest, ← inv_trio, ← inv_high, reflector_apply, reflector_apply,
    show Yard.flip p 0 = p 0 from rfl]
  simp only [pull, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma inv_field (s v x a) : reflector (field s v x a) = field s (inv v) (inv x) a := by
  simp only [field, jet, map_add, map_smul, inv_solo, inv_duet, inv_crest]

end Trine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
