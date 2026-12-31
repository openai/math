module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Dial

import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Short
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.FlatRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Pair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Short
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGeneratorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Velocity

/-!
# Energy for a tile burst

Smooth waves as Fourier curves; calculation of the derivative
of a transported energy test in the exact (not row-clipped)
Riccati variables.
The principal perturbation contributes a term with small primitive,
using the thin-pairing lemma after a factorization through first
derivatives. `Hot.evolution` summarizes the estimate.

Interface:

* A burst is tile propagation through one seam interval. `Hot` = hypotheses for
  one such, including unit-norm tile input. For each sign we have the evolving
  `page` and `film` (Rapid and tile Rapid respectively).
* A tunable test B is a high-frequency time-dependent symbol.
  Energy (`work` at B) uses the exact sign; `Hot.work` allows computing it
  with `page` to negligible error.
* Then rate of change is `work` at the `drift` symbol, modulo any requested
  accuracy in the integrated error (the rougher the perturbation, the more
  delicate this calculation).
* The drift symbol need not be small: that is where `Broadcast` will use the
  transport equation on B.

Internals:

* Exact sign evolution: `psi_pulse`.
* Energy formula: `energy` (drift + low-frequency and rough contributions).
* Low-frequency forcing suppressed by high test symbol: `error`.
* Primitive control of rough contribution: `debt`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false
open scoped Accelerate FastAdditive Wave.FastMat

open scoped Matrix.Norms.Elementwise
open StableAttractors StableAttractors.Torus StableAttractors.PDO Filter Topology
open StableAttractors.Fourth.Ultra
open StableAttractors.Wave (LinearEq State)
open StableAttractors.Wave.HF (Der rpair)
open StableAttractors.Wave.Semi

open scoped StableAttractors.Dominance StableAttractors.Price

open TopologicalSpace
variable {ι : Type} [Fintype ι] {k : Scale}
local notation "K[" x "]" => (k.val ^ (x : ℝ))
local notation "H" => (LTwo ι)
local notation "D" => (FourS ι k.val)
local notation "Yw" => (Wave.Y ι)

section
variable {m n c d : ℝ}

/-! ## Pairing -/

@[expose] public def dot (x y : TVec ι) := ((H).pair x y).re

public lemma dot_swap (x y : TVec ι) : dot x y = dot y x :=
  (Complex.conj_re _).symm.trans (congrArg Complex.re ((H).pair_conj y x))

section
variable {x y z : TVec ι} (hx : (LTwo ι).Has 0 x) (hy : (LTwo ι).Has 0 y) (hz : (LTwo ι).Has 0 z)
include hx hy

lemma rpair_dot : rpair x y = dot x y :=
  Wave.HF.rpair_eq hx hy (by norm_num)

include hz

lemma dot_add₁ : dot (x+y) z = dot x z + dot y z :=
  congrArg Complex.re (hx.pair_add_left hy (by simpa only [neg_zero] using hz))

lemma dot_add₂ : dot x (y+z) = dot x y + dot x z := by
  rw [dot_swap, dot_add₁ hy hz hx, dot_swap y, dot_swap z]

lemma dot_sub₁ : dot (x-y) z = dot x z - dot y z := by
  rw [eq_sub_iff_add_eq, ← dot_add₁ (hx.sub hy) hy hz, sub_add_cancel]

lemma dot_sub₂ : dot x (y-z) = dot x y - dot x z := by
  rw [dot_swap, dot_sub₁ hy hz hx, dot_swap y, dot_swap z]

end

variable {x y z w : ℋ (TVec ι)}

lemma dot_bound (hx : k.BdH H m c x) (hy : k.BdH H n d y) (mn : 0 ≤ m+n) :
    k.Bd (c+d) (dot x y) := by
  have hz := hy.lower (show -m ≤ n by price only [mn])
  intro b hb
  evt [hx.has, hz.has, (hx.norm.mul hz.norm) b hb] with hx hy le
  exact (Complex.abs_re_le_norm _).trans ((hx.pair_norm_le hy).trans
    ((le_abs_self _).trans le))

lemma dot_bd (hx : k.BdH D 0 c x) (hy : k.BdH D 0 d y) :
    k.Bd (c+d) (dot x y) :=
  dot_bound (Port.bdH (four_port _) hx) (Port.bdH (four_port _) hy) (by norm_num)

lemma dot_negl (hx : k.ModtH D 0 x) (hy : k.NeglH D 0 y) :
    k.Negl (dot x y) := by
  obtain ⟨c, hx⟩ := hx
  exact fun b => (dot_bd hx (hy (b-c))).mono (by price)

lemma dot_blur (xz : Fuzzy k D 0 x z) (yw : Fuzzy k D 0 y w)
    (hx : k.ModtH D 0 x) (hy : k.ModtH D 0 y) :
    Blur k (dot x y) (dot z w) := by
  have hz := xz.symm.modt hx
  have hw := yw.symm.modt hy
  apply ((dot_negl hx yw).add (dot_negl hw xz)).congr
  have g {u : ℋ (TVec ι)} (hu : k.ModtH D 0 u) := modt_has (Port.modtH (four_port _) hu)
  evt [g hx, g hy, g hz, g hw] with hx hy hz hw
  rw [dot_swap w, dot_sub₁ hx hz hw, dot_sub₂ hx hy hw, sub_add_sub_cancel]

namespace Ready
variable (hx : Ready x) (hy : Ready y) (hz : Ready z)
include hx hy hz

lemma add₁ : Ev (dot (x+y) z = dot x z + dot y z) := by
  evt [hx 0, hy 0, hz 0] with a b c; exact dot_add₁ a b c

lemma add₂ : Ev (dot x (y+z) = dot x y + dot x z) := by
  evt [hx 0, hy 0, hz 0] with a b c; exact dot_add₂ a b c

lemma sub₁ : Ev (dot (x-y) z = dot x z - dot y z) := by
  evt [hx 0, hy 0, hz 0] with a b c; exact dot_sub₁ a b c

lemma sub₂ : Ev (dot x (y-z) = dot x y - dot x z) := by
  evt [hx 0, hy 0, hz 0] with a b c; exact dot_sub₂ a b c

end Ready

lemma Charge.dot {a : ℋ (SymbM ι)} (h : Charge k m c a) (hx : Ready x) (hy : Ready y) :
    Ev (dot (act a x) y = dot x (act (Star.star a) y)) := by
  evt [h.sy.opM_pair (1/2) (hx.deck k m) (hy.deck k 0) (by price)] with g
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at g
  rw [dot_swap, dot_swap x]
  exact congrArg Complex.re g

/-! ## Curves -/

abbrev Waveform (ι : Type) := ℝ → TVec ι
variable {u v u' v' : ℋ (Waveform ι)} {I : ℋ (Set ℝ)} {t : ℋ ℝ}

def Hums (I : ℋ (Set ℝ)) (u : ℋ (Waveform ι)) :=
  ∀ l, Ev ((H).ContOn l u I)

/-- Coefficientwise derivative, both curves continuous in all fixed levels. -/
structure Pulse (I : ℋ (Set ℝ)) (u u' : ℋ (Waveform ι)) : Prop where
  hum : Hums I u
  hum' : Hums I u'
  der : Ev (Der I u u')

variable {a : ℋ (ℝ → SymbM ι)} {T : Clock} {s r : ℋ ℝ}

namespace Hums

lemma ready (h : Hums I u) (ht : Ev (t ∈ I)) : Ready (u t) := by
  intro l
  evt [h l, ht] with g ht
  exact g.has ht

lemma congr (h : Hums I u) (e : Ev (Set.EqOn u v I)) : Hums I v :=
  fun l => ((h l).and e).mono fun p => p.1.congr p.2.symm

lemma add (h : Hums I u) (g : Hums I v) : Hums I (u+v) :=
  fun l => ((h l).and (g l)).mono fun p => p.1.add p.2

lemma sub (h : Hums I u) (g : Hums I v) : Hums I (u-v) :=
  fun l => ((h l).and (g l)).mono fun p => p.1.sub p.2

lemma lift (h : Hums I u) (k : Scale) (j) :
    Hums I (fun t => lift k.val j (u t)) :=
  fun _ => (h _).mono fun g => (Wave.HF.contOn_liftR ..).mpr g

lemma action (h : Hums I u) (ha : (plan k).TStrong T r ⊤ ⊤ m s a)
    (hi : Ev (I ⊆ T.dom)) : Hums I (fun t => act (a t) (u t)) := by
  intro l
  simpa only [add_sub_cancel_right] using! ha.ts.opM_contOn (1/2) hi (h (l+m))

lemma continuous (h : Hums I u) (g : Hums I v) :
    Ev (ContinuousOn (fun t => rpair (u t) (v t)) I) := by
  evt [h 0, g 0] with a b
  exact Wave.HF.continuousOn_rpair a b (by norm_num)

end Hums

namespace Pulse

lemma congr (h : Pulse I u u') (e : Ev (Set.EqOn u' v' I)) : Pulse I u v' :=
  ⟨h.hum, h.hum'.congr e, (h.der.and e).mono fun p => p.1.congr (fun _ _ => rfl) p.2⟩

lemma sub (h : Pulse I u u') (g : Pulse I v v') : Pulse I (u-v) (u'-v') :=
  ⟨h.hum.sub g.hum, h.hum'.sub g.hum', (h.der.and g.der).mono fun p => p.1.sub p.2⟩

lemma lift (h : Pulse I u u') (k : Scale) (j) :
    Pulse I (fun t => lift k.val j (u t)) (fun t => lift k.val j (u' t)) :=
  ⟨h.hum.lift k j, h.hum'.lift k j, h.der.mono fun p => p.liftR _ _⟩

lemma action (h : Pulse I u u') (ha : (plan k).TStrong T r ⊤ ⊤ m s a)
    (hi : Ev (I ⊆ T.dom)) (conn : Ev I.OrdConnected) :
    Pulse I (fun t => act (a t) (u t))
      (fun t => act (dt a t) (u t) + act (a t) (u' t)) :=
  ⟨h.hum.action ha hi,
    (h.hum.action (ha.dt le_top) hi).add (h.hum'.action ha hi),
    ha.ts.opM_der le_top _ hi conn h.der (h.hum 0) (h.hum' 0)⟩

lemma energy (h : Pulse I u u') (g : Pulse I v v')
    (conn : Ev I.OrdConnected) (ht : Ev (t ∈ I)) :
    Ev (HasDerivWithinAt (fun t => dot (u t) (v t))
      (dot (u' t) (v t) + dot (u t) (v' t)) I t) := by
  evt [conn, ht, h.der, g.der, h.hum 0, h.hum' 0, g.hum 0, g.hum' 0] with conn ht f g x x' y y'
  have z : (0:ℝ) ≤ 0+0 := by norm_num
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (f.pair g conn x x' y y' z z z t ht)

end Pulse

end

/-! ## Energy derivative -/

/-- Weyl energy observable. -/
@[expose] public def meter (a : SymbM ι) (x) := dot x (act a x)

/-- Weyl drift formula at generator P. -/
@[expose] public def slip (B P B' : SymbM ι) :=
  (B ⋆w P) + (star P ⋆w B) + B'

section
variable {x y z : ℋ (TVec ι)} {a b : ℋ (SymbM ι)} {c : ℝ}

lemma Charge.self_dot (h : Charge k 0 c a) (hm : Ev (Star.star a = a))
    (hx : Ready x) (hy : Ready y) :
    Ev (Tiles.dot x (act a y) = Tiles.dot y (act a x)) := by
  evt [hm, h.dot hx hy] with hm e
  rw [hm] at e
  rw [← e, dot_swap]

lemma meter_add {m n d} (h : Charge k m c a) (g : Charge k n d b)
    (hx : Ready x) :
    Ev (meter (a+b) x = meter a x + meter b x) := by
  evt [h.add_act g hx, hx.add₂ (h.ready hx) (g.ready hx)] with i j'
  rw [meter, i, j']; rfl

lemma slip_meter {d f} {P : ℋ (SymbM ι)}
    (h : Charge k 0 c a) (s : Charge k 1 d P) (g : Charge k 0 f b)
    (hm : Ev (star a = a)) (hx : Ready x) :
    Ev (meter (slip a P b) x = meter b x + 2 * dot (act P x) (act a x)) := by
  have l := h.join s
  have r := (s.star.join h).mono (n := 0+1) (d := c+d) (by price) (by price)
  evt [meter_add (l.add r) g hx, meter_add l r hx, h.act_join s hx,
    s.star.act_join h hx, s.dot hx (h.ready hx), h.self_dot hm hx (s.ready hx)]
    with e i j' k' u v
  rw [slip, e, i, meter, j', v, meter, k', ← u]
  ring

/-- A live high-frequency energy test on I. -/
public structure Tunable (k : Scale) (I : ℋ (Set ℝ)) (Ω : ℋ (Opens ℝ))
    (B : ℋ (ℝ → SymbM ι)) : Prop where
  live : Live k Ω 0 203 B
  dom : Ev (I ⊆ Ω)
  self : Ev (∀ t ∈ I, star (B t) = B t)
  low {t : ℋ ℝ} (ht : Ev (t ∈ I)) (z : ℋ Phase)
    (hz : Ev (Ray.freq z ≤ 3 * base k.val)) : (plan k).Flat (B t) z

variable {I : ℋ (Set ℝ)} {Ω : ℋ (Opens ℝ)} {B : ℋ (ℝ → SymbM ι)} {t : ℋ ℝ}

namespace Tunable
variable (h : Tunable k I Ω B) (ht : Ev (t ∈ I))
include h ht

lemma time : Ev (t ∈ Ω) := (h.dom.and ht).mono fun p => p.1 p.2
lemma sym : Ev (star (B t) = B t) := (h.self.and ht).mono fun p => p.1 _ p.2
public lemma charge : Charge k 0 203 (B t) := h.live.charge t (h.time ht)
lemma deriv : Charge k 0 2003 (dt B t) := by
  have g := (h.live.dt (q' := ⊤) le_top).eval t (h.time ht)
  have c := Charge.of_strong (c := 2003) g Gauge.Dom.refl
    (by dsimp only [timer]; dominance only)
  exact c.mono (by change (0:ℝ)+0 ≤ _; norm_num) le_rfl

lemma energy {u u' : ℋ (Waveform ι)}
    (pulse : Pulse I u u') (conn : Ev I.OrdConnected) :
    Ev (HasDerivWithinAt (fun t => meter (B t) (u t))
      (meter (dt B t) (u t) + 2 * dot (u' t) (act (B t) (u t))) I t) := by
  have x := pulse.hum.ready ht
  have y := pulse.hum'.ready ht
  have c := h.charge ht
  evt [pulse.energy (pulse.action h.live h.dom conn) conn ht,
    x.add₂ ((h.deriv ht).ready x) (c.ready y),
    c.self_dot (h.sym ht) x y] with g i v
  rw [i, v] at g
  rw [two_mul, add_left_comm]
  exact g

end Tunable
end

/-! ## States -/

section
variable {l : ℝ}

lemma mk_bound {x y : TVec ι} {c d}
    (hx : (H).Bd l x c) (hy : (H).Bd (l-1) y d) :
    (Yw).Bd l (x, y) (c+d) :=
  hx.prod (show ((H).shift (-1)).Bd l y d from HScale.shift_bd.mpr hy)

open Set

lemma state_der {a b : ℝ} {x y : ℝ → State ι}
    (prim : (Yw).Prim x y (Icc a b)) (cont : (Yw).ContOn l y (Icc a b)) :
    Der (Icc a b) (fun t => (x t).1) (fun t => (y t).1) ∧
    Der (Icc a b) (fun t => (x t).2) (fun t => (y t).2) := by
  obtain ⟨d, e⟩ := Wave.Y.prim_iff.mp prim
  obtain ⟨p, q⟩ := Wave.Y.contOn_iff.mp cont
  exact ⟨fun i => (d i).deriv_read (p i) ordConnected_Icc,
    fun i => (e i).deriv_read (q i) ordConnected_Icc⟩

/-! ## Smooth wave paths -/

abbrev eqOf (G : Medium ι) : LinearEq ι := G

def spec (p : Datum ι) : State ι :=
  (fun i => fc (fun x => p.1 x i), fun i => fc (fun x => p.2 x i))

abbrev accel (G : Medium ι) (t : ℝ) (x : State ι) := ((eqOf G).gen .raw t x).2

def SmoothState (I : Set ℝ) (x : ℝ → State ι) :=
  ∀ l, (Yw).ContOn l x I

variable {G : Medium ι} {a b : ℝ} {x : ℝ → State ι}

lemma spec_cont (ab : a < b) (u : Fld ι) :
    SmoothState (Icc a b) (fun t => spec (data t u)) := by
  intro l
  obtain ⟨n, hn⟩ := exists_nat_gt (max l 1)
  have one : 1 ≤ n := by exact_mod_cast (le_max_right l 1).trans hn.le
  have p := Wave.yPath_ydata (u := u) ab one (fun _ _ => u.cat) (fun t _ => (Slab.slice t u).per)
  exact (p.state one).lower ((le_max_left _ _).trans hn.le)

lemma SmoothState.gen (h : SmoothState (Icc a b) x) (ab : a < b) (wave : IsWave G) :
    SmoothState (Icc a b) (fun t => (eqOf G).gen .raw t (x t)) := by
  intro l
  obtain ⟨m, hm⟩ := exists_nat_gt (max l 5)
  have five : 5 ≤ m := by exact_mod_cast (le_max_right l 5).trans hm.le

  have v : (eqOf G).Valid .raw (Icc a b) (m+1) :=
    LinearEq.valid_of_COn ordConnected_Icc isCompact_Icc
      ⟨a, left_mem_Icc.mpr ab.le, b, right_mem_Icc.mpr ab.le, ab.ne⟩
      five (fun _ _ => G.cat) (fun t _ => (Slab.slice t G).per) (fun x _ => wave x)
      (by price) (by price)
  exact (v.cont_gen (h _)).lower (by
    rw [add_sub_cancel_right]
    exact (le_max_left _ _).trans hm.le)

lemma spec_prim (ab : a < b) {u : Fld ι} (hom : Fourth.Ultra.op G u = 0) :
    (Yw).Prim (fun t => spec (data t u)) (fun t => (eqOf G).gen .raw t (spec (data t u)))
      (Icc a b) := by
  have d := LinearEq.solves_of_classical (A := eqOf G) (u := u) (f := fun _ => 0) ab
    G.smooth.continuous.continuousOn (fun t _ => (Slab.slice t G).per)
    (fun _ _ => u.cat) (fun t _ => (Slab.slice t u).per)
    (fun x _ => sub_eq_iff_eq_add'.mp (congrFun hom x))
  have e (t : ℝ) : Wave.ofFields (0 : X 3 → ι → ℂ) (Wave.slice (fun _ => 0) t) = 0 :=
    Prod.ext (funext fun _ => fc_zero) (funext fun _ => fc_zero)
  unfold LinearEq.Solves at d
  simp only [e, add_zero] at d
  exact d

section
variable {I : ℋ (Set ℝ)} {x : ℋ (ℝ → State ι)}

lemma hum_fst (h : Ev (SmoothState I x)) :
    Hums I (fun t => (x t).1) :=
  fun _ => h.mono fun g => (Wave.Y.fst_op _).contOn (g _)

lemma hum_snd (h : Ev (SmoothState I x)) :
    Hums I (fun t => (x t).2) :=
  fun l => h.mono fun g => by
    simpa only [add_sub_cancel_right] using! (Wave.Y.snd_op _).contOn (g (l+1))

end
end

/-! ## A tile burst -/

/-- One short burst from tile input to tile output; see `output` below. -/
public structure Burst (ι : Type) [Fintype ι] (v : ℝ) (n : ℕ) where
  s : Setup ι
  G : Medium ι
  r : Studio ι v n
  a : ℝ
  b : ℝ
  input : Score ι v

open StableAttractors.Wave.Ric (mSmooth nSmooth res mass)
variable [DecidableEq ι] {v : ℝ} {n : ℕ}
local notation "j" => (shiftLevel n)

omit [Fintype ι] in
def weight (v : ℝ) : SymbM ι :=
  fun z => mass (base v) z.2 • 1

namespace Burst

variable (p : Burst ι v n)

public abbrev I := Set.Icc p.a p.b
public abbrev box := p.r.radio
@[expose] public def seed := p.box.tune n p.s p.a p.input
@[expose] public def wave := carry p.G p.a p.seed
@[expose] public def actual (t) := data t p.wave
@[expose] public def output := p.box.send n p.s p.b (p.actual p.b)

public lemma out_only : Only (keep v p.s p.b) p.output := p.box.sent _ _ _ _

def state (t) := spec (p.actual t)
abbrev u (t) := (p.state t).1
abbrev vdot (t) := (p.state t).2

def sheet (t) := view v n (p.actual t)
/-- Sign reading in rapid sequences. See also `psi`. -/
public def page (e t) := Rapid.part e (p.r.split t (p.sheet t))
@[expose] public def film (e t) := record (p.page e t)

public lemma out (e) :
    Rapid.part e p.output = select (keep v p.s p.b) (p.film e p.b) := by
  rw [output, Radio.send_eq, Radio.emit, LinearMap.comp_apply, part_mask, box,
    Studio.encode, part_stereo]
  rfl

lemma sheet_f (t) : (Rapid.part false (p.sheet t)).raw = lift v n (p.u t) := by
  exact part_raw _ _ _ false

lemma sheet_t (hn : 0 < n) (t) : (Rapid.part true (p.sheet t)).raw = lift v j (p.vdot t) := by
  rw [← level_true hn]
  exact part_raw _ _ _ true

/-- Unclipped sign reading. -/
def psi (e t) := lift v j (p.vdot t - act (p.r.A (!e) t) (p.u t))

/-- Perturbation source (difference acceleration). -/
def disturbance (t) (x) := accel p.G t x - accel p.s.base t x

abbrev second := mSmooth (base v) (eqn p.s)
public abbrev first := nSmooth (eqn p.s)

def defect (e t) := res p.second p.first (p.r.A (!e)) t

/-- Smoothing residual and mass offset. -/
def offset (e t) := weight v - p.defect e t

@[expose] public def gen (e t) := Wave.HF.shiftM (base v) j (p.first t - p.r.A (!e) t)

def echo (e t) := lift v j (act (p.offset e t) (p.u t))

def noise (t) := lift v j (p.disturbance t (p.state t))

/-- Sign equation RHS: generated + mass/residual (echo) + perturbation (noise). -/
def psi' (e t) := act (p.gen e t) (p.psi e t) + (p.echo e t + p.noise t)

variable (B : ℝ → SymbM ι) (e : Bool)

/-- Exact sign energy for an arbitrary symbol. -/
public def work (a : SymbM ι) (t) := meter a (p.psi e t)

@[expose] public def drift (t) := slip (B t) (p.gen e t) (dt B t)
def sense (t) := act (B t) (p.psi e t)
def error (t) := dot (p.echo e t) (p.sense B e t)
def rough (t) := dot (p.noise t) (p.sense B e t)

end Burst

lemma act_weight (u : TVec ι) :
    act (weight v) u = fun i k => mass (base v) (lat k) • u i k := by
  unfold act weight
  rw [opM_freq _ (fun ξ => mass (base v) ξ • (1 : Mtrx ι))]
  funext i k
  simp [Matrix.one_apply]

lemma charge_weight (k : Scale) : Charge k 2 0 (weight (ι := ι) k.val) :=
  (Charge.smul (Charge.of_strong (c := 0) (Wave.Ric.strong_mass (plan k))
    (by dominance only) (by dominance only)) Charge.one).mono (by norm_num) (by norm_num)

lemma flat_weight {k : Scale} {z : ℋ Phase} (hi : Ev (3*base k.val < Ray.freq z)) :
    (plan k).Flat (weight (ι := ι) k.val) z := by
  apply Plan.Flat.of_zero
  evt [hi]
  have c : Continuous (fun z : Phase => len z.2) := by simp only [len_eq]; fun_prop
  have b : 0 < base k.val := Real.rpow_pos_of_pos k.pos _
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds hi)] with x hx
  have e : 2 - len x.2 / base k.val ≤ 0 := by price only [b, hx]
  rw [weight, mass, Real.smoothTransition.zero_of_nonpos e, mul_zero, zero_smul]
  rfl

/-- Burst hypotheses; A sets target accuracy. -/
public structure Hot (k : Scale) {n : ℕ} (A : ℝ) (p : ℋ (Burst ι k.val n)) : Prop where
  start : Prepared k p.s n p.r
  nn : 0 ≤ A
  admitted : Admissible k n 10 (guardCost n + A) p.s.base p.I p.G
  dur : Ev (p.b-p.a ∈ Set.Icc (1/k.val) (2/k.val))
  only : Ev (Only (keep k.val p.s p.a) p.input)
  normed : Ev (‖p.input‖ = 1)

/-- Convenient cost for global moderation of waveforms. -/
@[expose] public def wageCost (n : ℕ) := 11000000 * (n+1 : ℝ)

local notation "wage" => (wageCost n)

namespace Hot
variable {A : ℝ} {p : ℋ (Burst ι k.val n)} {t : ℋ ℝ}
variable (h : Hot k A p)
include h

lemma ab : Ev (p.a < p.b) := by
  evt [h.dur] with e; price only [e.1, k.pos]

public lemma left : Ev (p.a ∈ p.I) := h.ab.mono fun g => ⟨le_rfl, g.le⟩
public lemma right : Ev (p.b ∈ p.I) := h.ab.mono fun g => ⟨g.le, le_rfl⟩

lemma dur_t (ht : Ev (t ∈ p.I)) : Ev (t-p.a ∈ Set.Icc 0 (10/k.val)) := by
  evt [ht, h.dur] with ht d
  exact ⟨sub_nonneg.mpr ht.1, by price only [ht.2, d.2, k.pos]⟩

lemma unit (ht : Ev (t ∈ p.I)) : Ev (|t-p.a| ≤ 1) := by
  evt [h.dur_t ht, k.large 10] with s l
  price only [s.1, s.2, l]

public lemma input : k.Bd 0 p.input :=
  Scale.Bd.of_le (by simpa only [Real.rpow_zero] using h.normed.mono fun e => e.le)

lemma seed : k.Bd 11 (Y n p.seed) := by
  apply bd_of_cast h.start.pos
  change k.Bd 11 (view k.val n (p.box.tune n p.s p.a p.input))
  simp only [Radio.view_tune]
  exact ((h.start.sound.receive p.a).bd h.input).mono (by norm_num)

lemma sheet (ht : Ev (t ∈ p.I)) : k.Bd wage (p.sheet t) := by
  have bound : k.Bd (n+1+11) (Y n (U p.G p.a t p.seed)) := by
    apply Scale.Bd.of_dom
    apply (short_energy h.start.pos (h.start.mild.mono (by unfold δ; norm_num))
      (h.admitted.mono le_rfl (by unfold guardCost; price only [h.nn]))
      (h.dur_t ht) (ht.mono fun g => Set.Icc_subset_Icc le_rfl g.2) p.seed).trans
    dominance only [h.seed]
  exact (cast_bd h.start.pos bound).mono (by unfold wageCost; price only)

lemma part (ht : Ev (t ∈ p.I)) (e) :
    k.BdH D 0 wage (Rapid.part e (p.sheet t)).raw :=
  (Port.raw_bd (Port.refl D)).mp (((part_fee e).bd (h.sheet ht)).mono (by price))

lemma u (ht : Ev (t ∈ p.I)) : k.BdH D n wage (p.u t) := by
  simpa only [Burst.sheet_f, lift_bd, zero_add] using h.part ht false

lemma vdot (ht : Ev (t ∈ p.I)) : k.BdH D j wage (p.vdot t) := by
  simpa only [Burst.sheet_t _ h.start.pos, lift_bd, zero_add] using h.part ht true

public lemma page (ht : Ev (t ∈ p.I)) (e) : k.Bd (wage+1) (p.page e t) :=
  ((part_fee e).bd ((h.start.split_fee t).bd (h.sheet ht))).mono (by price)

public lemma film (ht : Ev (t ∈ p.I)) (e) : k.Bd (wage+1) (p.film e t) :=
  (record_fee.bd (h.page ht e)).mono (by price)

lemma clipped (ht : Ev (t ∈ p.I)) (e) :
    Fuzzy k D 0 (p.page e t).raw (p.psi e t) := by
  simpa only [Burst.page, Burst.psi, Burst.sheet_t _ h.start.pos, Burst.sheet_f,
    lift_sub, neg_lift] using! h.start.split_near t (h.sheet ht).modt e

lemma psi (ht : Ev (t ∈ p.I)) (e) : k.BdH D 0 (wage+1) (p.psi e t) :=
  (h.clipped ht e).symm.bd ((Port.raw_bd (Port.refl D)).mp (h.page ht e))

/-- Work agrees modulo negligible with the meter for the rapid sign page.
We also allow changing the first argument in that pairing (for the initial
cross term in Broadcast). -/
public lemma work (ht : Ev (t ∈ p.I)) (e) {a : ℋ (SymbM ι)} {c : ℝ}
    (g : Charge k 0 c a) {x : ℋ (Four ι k.val)}
    (ee : Blur k (p.page e t) x) :
    Blur k (p.work e a t) (dot x.raw (act a (p.page e t).raw)) :=
  have u := (h.psi ht e).modt
  have v := (h.clipped ht e).symm
  have op := g.op (by norm_num : (0:ℝ)+0 ≤ 0)
  dot_blur (v.trans ((Port.raw_blur (Port.refl D)).mp ee))
    (v.map (modt_has u) op) u (modt_map u op)

lemma initial_sheet : Ev (p.sheet p.a = p.box.receive n p.s p.a p.input) := by
  evt [h.admitted.wave] with g
  rw [Burst.sheet, Burst.actual, Burst.wave, (carry_spec g _ _).1, Burst.seed, Radio.view_tune]

/-- Page at burst start agrees with Gabor synthesis of input. -/
public lemma initial (e) : Blur k (p.page e p.a)
    (play (Rapid.part e p.input)) := by
  have g := (Blur.of_ev (k := k) h.initial_sheet).trans
    (h.start.sound.inside p.a p.input h.input.modt h.only).symm
  have f := ((h.start.split_fee p.a).close g).trans (h.start.recover p.a h.input.modt)
  simpa only [part_stereo] using! blur_parts.mp f e

lemma cont : Ev (SmoothState p.I p.state) :=
  h.ab.mono fun ab => spec_cont ab p.wave

lemma u_hum : Hums p.I p.u := hum_fst h.cont
lemma v_hum : Hums p.I p.vdot := hum_snd h.cont

lemma both : Pulse p.I p.u p.vdot ∧
    Pulse p.I p.vdot (fun t => accel p.G t (p.state t)) := by
  have g : Ev (SmoothState p.I (fun t => (eqOf p.G).gen .raw t (p.state t))) := by
    evt [h.cont, h.ab, h.admitted.wave] with c d w; exact c.gen d w
  have deriv : Ev (Der p.I p.u p.vdot ∧ Der p.I p.vdot (fun t => accel p.G t (p.state t))) := by
    evt [g, h.ab, h.admitted.wave] with c d w
    exact state_der (spec_prim d (carry_spec w p.a p.seed).2) (c 0)
  exact ⟨⟨h.u_hum, h.v_hum, deriv.mono fun d => d.1⟩,
    h.v_hum, hum_snd g, deriv.mono fun d => d.2⟩

lemma u_pulse : Pulse p.I p.u p.vdot := h.both.1
lemma v_pulse : Pulse p.I p.vdot (fun t => accel p.G t (p.state t)) := h.both.2

/-! ## Half-wave equation -/

public lemma quiet : Wave.Semi.Quiet k (eqn p.s) := backdrop h.start.mild

variable (t)

lemma second : Charge k 2 1 (p.second t) :=
  Charge.of_semi h.quiet.m_strong t (by unfold cost; dominance only)

lemma first : Charge k 1 1 (p.first t) :=
  Charge.of_semi h.quiet.n_strong t (by unfold cost; dominance only)

lemma slope (e) : Charge k 1 1 (p.r.A e t) := h.start.charge_A t e

lemma dt_slope (e) : Charge k 1 1 (dt (p.r.A e) t) := by
  have a := Charge.of_semi (c := 1) ((h.start.graphs.strong e).dt le_top) t
    (by dsimp only [clock]; unfold cost; dominance only)
  exact a.mono (by change (1:ℝ)+0 ≤ _; norm_num) le_rfl

public lemma gen (e) : Charge k 1 1 (p.gen e t) :=
  ((h.first t).sub (h.slope t (!e))).shiftM j

lemma defect (e) : Charge k 2 0 (p.defect e t) :=
  Charge.of_semi (h.start.graphs.residual (!e) 2) t (by dominance only)

lemma offset (e) : Charge k 2 0 (p.offset e t) :=
  (charge_weight k).sub (h.defect t e)

lemma offset_flat (e) {z : ℋ Phase} (hi : Ev (3*base k.val < Ray.freq z)) :
    (plan k).Flat (p.offset e t) z :=
  (flat_weight hi).sub ((Plan.flat_all_iff (h.defect t e).sy.per).mpr
    (Silent.of_semi (h.start.graphs.residual (!e)) t) z)

variable {t}

lemma raw_eq (ht : Ev (t ∈ p.I)) :
    Ev (accel p.s.base t (p.state t) =
      act (p.second t) (p.u t) + act (p.first t) (p.vdot t) + act (weight k.val) (p.u t)) := by
  evt [ht, h.quiet.reg, h.cont] with ht reg cont
  rw [act_weight]
  exact Wave.Ric.gen_raw_eq reg (Real.rpow_pos_of_pos k.pos _) t ((cont 0).has ht)

lemma psi'_eq (ht : Ev (t ∈ p.I)) (e) :
    Ev (lift k.val j (accel p.G t (p.state t)
      - (act (dt (p.r.A (!e)) t) (p.u t) + act (p.r.A (!e) t) (p.vdot t)))
        = p.psi' e t) := by
  have u := h.u_hum.ready ht
  have v := h.v_hum.ready ht
  have a := h.slope t (!e)
  have f := h.first t
  have y := v.sub (a.ready u)
  have heqn := Wave.Velocity.equation t (h.second t).sy f.sy a.sy (h.dt_slope t (!e)).sy
    (plan_dom (by dominance only)) (u.deck k 0) (v.deck k 0)
  evt [(f.sub a).shift_act j y, heqn, h.raw_eq ht,
    (charge_weight k).sub_act (h.defect t e) u] with shift heqn raw sub
  rw [Burst.psi', Burst.psi, Burst.gen, shift,
    Burst.echo, Burst.offset, sub, Burst.defect, Burst.noise, Burst.disturbance, raw,
    ← lift_add, ← lift_add]
  unfold act
  rw [heqn]
  exact congrArg _ (by abel)

lemma psi_pulse (e) : Pulse p.I (p.psi e) (p.psi' e) := by
  have v := h.v_pulse
  have au := h.u_pulse.action (h.start.graphs.strong (!e)) (Ev.all (fun _ => trivial))
    (Ev.all Set.ordConnected_Icc)
  refine ((v.sub au).lift k j).congr ?_
  exact Ev.forall_imp.mpr fun _ ht => h.psi'_eq ht e

lemma psi_ready (ht : Ev (t ∈ p.I)) (e) : Ready (p.psi e t) :=
  (h.psi_pulse e).hum.ready ht

lemma echo (ht : Ev (t ∈ p.I)) (e) : Ready (p.echo e t) :=
  ((h.offset t e).ready (h.u_hum.ready ht)).lift k j

lemma waves : Ev (IsWave p.s.base ∧ IsWave p.G) :=
  h.start.mild.hyper.wave.and h.admitted.wave

lemma disturbed {x : ℋ (ℝ → State ι)} (cont : Ev (SmoothState p.I x)) :
    Hums p.I (fun t => p.disturbance t (x t)) := by
  unfold Burst.disturbance
  refine Hums.sub (hum_snd (x := fun t => (eqOf p.G).gen .raw t (x t)) ?_)
    (hum_snd (x := fun t => (eqOf p.s.base).gen .raw t (x t)) ?_)
  · evt [cont, h.ab, h.waves] with c d w; exact c.gen d w.2
  · evt [cont, h.ab, h.waves] with c d w; exact c.gen d w.1

lemma noise (ht : Ev (t ∈ p.I)) : Ready (p.noise t) :=
  ((h.disturbed h.cont).lift k j).ready ht

variable {Ω : ℋ (Opens ℝ)} {B : ℋ (ℝ → SymbM ι)}
variable (b : Tunable k p.I Ω B)
include b

/-! ### Energy derivative for the burst -/

lemma sense (ht : Ev (t ∈ p.I)) (e) : Ready (p.sense B e t) :=
  (b.charge ht).ready (h.psi_ready ht e)

lemma sense_bd (ht : Ev (t ∈ p.I)) (e) : k.BdH D 0 (wage+204) (p.sense B e t) :=
  ((b.charge ht).apply_bd (h.psi ht e) (by norm_num)).mono (by price)

lemma energy (ht : Ev (t ∈ p.I)) (e) :
    Ev (HasDerivWithinAt (fun t => p.work e (B t) t)
      (meter (p.drift B e t) (p.psi e t) + 2*p.error B e t + 2*p.rough B e t) p.I t) := by
  have x := h.psi_ready ht e
  have y := h.echo ht e
  have z := h.noise ht
  have gen := h.gen t e
  have c := b.charge ht
  have s := c.ready x
  evt [b.energy ht (h.psi_pulse e) (Ev.all Set.ordConnected_Icc),
    slip_meter c gen (b.deriv ht) (b.sym ht) x,
    (gen.ready x).add₁ (y.add z) s, y.add₁ z s] with g d i l
  rw [Burst.drift, d, Burst.error, Burst.rough, Burst.sense,
    add_assoc, ← mul_add, add_assoc, ← mul_add, ← l, ← i]
  exact g

lemma error (ht : Ev (t ∈ p.I)) (e) : k.Negl (p.error B e t) := by
  have c := b.charge ht
  have r := Charge.raise (ι := ι) (k := k) j
  have o := h.offset t e
  have s : Silent k (B t ⋆w raiseM (base k.val) j ⋆w p.offset e t) := by
    apply (c.join (r.join o)).silent
    intro z
    by_cases lo : Ev (Ray.freq z ≤ 3 * base k.val)
    · exact c.flat_left (r.join o) (b.low ht z lo)
    exact c.flat_right (r.join o) (r.flat_right o (h.offset_flat t e
      ((Ev.not_iff.mpr lo).mono fun g => lt_of_not_ge g)))
  apply (dot_negl (h.psi ht e).modt (s.act_negl (h.u ht).modt 0)).congr
  have u := h.u_hum.ready ht
  evt [c.act_join (r.join o) u, r.act_join o u,
    c.self_dot (b.sym ht) (h.psi_ready ht e) (h.echo ht e)] with i l g
  rw [i, l, raise_act]
  exact g

end Hot

/-! ## Principal perturbation

Lift the state by the power j and split the lifted perturbation
as a harmless commutator plus the corresponding perturbation of
this raised state. Pair against the sensed sign, which through principal
order tests first derivatives of the raised state via Hermitian operators.

Recipe:
* `main` = perturbation of raised state; differs from the noise by a commutator.
* `choir` = sum of spacetime jet tests, matching sense through principal order.
* `tick` = corresponding quadratic contributions; have small integrals.
* Thus rough (pairing noise with sense) has small primitive up to small residual (`Debt`).

This ultimately lets us run mean value on the work without including rough in the derivative.
-/

namespace Burst
variable (p : Burst ι v n)

abbrev delta := p.G - p.s.base
abbrev raised (t : ℝ) : State ι := (lift v j (p.u t), lift v j (p.vdot t))
def main (t) := accel p.delta t (p.raised t)

end Burst

omit [DecidableEq ι] in
lemma delta_accel (p : Burst ι v n) (t) {x} (hx : (Yw).Has 1 x) :
    accel p.delta t x = p.disturbance t x :=
  Wave.Mode.sub_acc (m := .raw)
    ((Slab.slice t p.G).has 2) ((Slab.slice t p.s.base).has 2)
    hx (by norm_num)

omit [DecidableEq ι] in
lemma fromDeck {k : Scale} {l c : ℝ} {x : ℋ (TVec ι)} (hl : 0 ≤ l)
    (h : k.BdH (FourS ι k.val) l c x) : k.BdH H l c x := by
  refine Scale.BdH.of_bd ?_ h.norm
  evt [h.has] with g
  have op := (Wave.HF.op_of_torR (base k.val) l).bd g.bd
  rwa [max_eq_right (neg_nonpos.mpr hl), Real.rpow_zero, one_mul] at op

omit [DecidableEq ι] in
lemma y_bd {k : Scale} {l c : ℝ} {x : ℋ (State ι)} (hl : 1 ≤ l)
    (hx : k.BdH (FourS ι k.val) l c x.1)
    (hy : k.BdH (FourS ι k.val) (l-1) c x.2) :
    k.BdH Yw l c x := by
  have a := fromDeck (by price) hx
  have b := fromDeck (by price) hy
  refine Scale.BdH.of_bd ?_ (a.norm.add b.norm)
  evt [a.has, b.has] with f g
  exact mk_bound f.bd g.bd

/-- Multiplier used in lifting; check its Lipschitz costs to use the commutator lemma. -/
def riser (r l : ℝ) : Torus.D 3 := fun i => ((wtR r i ^ l : ℝ) : ℂ)

lemma wtR_lip (r : ℝ) (i l : Z 3) : |wtR r i - wtR r l| ≤ wt (i-l) := by
  have g := brR_add_le (max 1 r) (lat l) (lat (i-l))
  have f := brR_add_le (max 1 r) (lat i) (-(lat (i-l)))
  rw [← lat_add, add_sub_cancel] at g
  rw [← sub_eq_add_neg, ← lat_sub, sub_sub_cancel, len_neg] at f
  change |brR (max 1 r) (lat i) - brR (max 1 r) (lat l)| ≤ br (lat (i-l))
  price only [f, g, len_le_br (lat (i-l))]

lemma rise_mult {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) :
    MultBd m (riser r m) (m * (2*r) ^ (m:ℝ)) := by
  have n : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have g (i : Z 3) : wtR r i ≤ r * wt i := by simpa only [max_eq_right hr] using wtR_le r i
  constructor
  · intro i
    rw [riser, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (wtR_pos ..).le _)]
    have w := Real.rpow_le_rpow (wtR_pos r i).le (g i) (zero_le_one.trans n)
    rw [Real.mul_rpow (zero_le_one.trans hr) (wt_pos i).le] at w
    apply w.trans (mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (wt_pos i).le _))
    exact (Real.rpow_le_rpow (zero_le_one.trans hr) (by price : r ≤ 2*r) (zero_le_one.trans n)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by price) _) n)

  intro i l near
  rw [riser, riser, ← Complex.ofReal_sub, Complex.norm_real, Real.rpow_natCast, Real.rpow_natCast]
  apply le_trans (abs_pow_sub_pow_le ..)
  have h := wtR_lip r i l
  have a : max |wtR r i| |wtR r l| ≤ 2*r * wt l := by
    price only [h, near, g l, hr, wt_pos l, wtR_pos r l]
  have pos : 0 < max |wtR r i| |wtR r l| := by price only [wtR_pos r l]
  rw [← Real.rpow_natCast, Nat.cast_sub hm, Nat.cast_one]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h (zero_le_one.trans n))
    (Real.rpow_le_rpow pos.le a (sub_nonneg.mpr n)) (Real.rpow_nonneg pos.le _)
    (mul_nonneg (wt_pos _).le (zero_le_one.trans n))) ?_
  price +logs only [n, hr, wt_pos l, wt_pos (i-l)]

/-! ### Factoring the sensed sign through first derivatives

Spatial component multiplier for the test: B times ξᵢ p₋ / λ².
See `Wave.Velocity.choir`.
-/

open StableAttractors.Wave.HF (skew)
open StableAttractors.Wave.Velocity (quad)

namespace Burst
variable (p : Burst ι v n) (B : ℝ → SymbM ι) (e : Bool)

def root (t) := Wave.Ric.p (base v) (eqn p.s) (!e) t

def swing (t) := Wave.HF.shiftM (base v) j (p.r.A (!e) t)

def voice (i : Fin 4) (t) := Wave.Velocity.voice (base v) (p.root e t) (B t) i
def note (i t) := act (p.voice B e i t) ((p.raised t).jet (some i))

def choir (t) := quad (fun i => p.note B e i t)

def tick (i t) := rpair (p.main t) (p.note B e i t)
def pay (i t) := ∫ s in p.a..t, p.tick B e i s
end Burst

omit [DecidableEq ι] in
lemma dot_quad {x : ℋ (TVec ι)} {f : ℋ (Fin 4 → TVec ι)}
    (hx : Ready x) (h : ∀ i, Ready (f i)) :
    Ev (dot x (quad f) = quad fun i => rpair x (f i)) := by
  evt [hx 0, h 0 0, h 1 0, h 2 0, h 3 0] with x w u v z
  change dot _ (f 0 + (f 1 + f 2 + f 3)) = _
  rw [dot_add₂ x w ((u.add v).add z), dot_add₂ x (u.add v) z, dot_add₂ x u v,
    ← rpair_dot x w, ← rpair_dot x u, ← rpair_dot x v, ← rpair_dot x z]
  rfl

/-- An error with small primitive, modulo small values (small at target accuracy). -/
def Debt (k : Scale) (I : ℋ (Set ℝ)) (d : ℝ) (w : ℋ (ℝ → ℝ)) :=
  ∃ q q' : ℋ (ℝ → ℝ), ∀ t : ℋ ℝ, Ev (t ∈ I) →
    Ev (HasDerivWithinAt q (q' t) I t) ∧ k.Bd d (q t) ∧ k.Bd d (w t - q' t)

namespace Hot
open StableAttractors.Extensions
variable {A : ℝ} {p : ℋ (Burst ι k.val n)} {t : ℋ ℝ}
variable (h : Hot k A p)
include h

/-! ### Commute lift with perturbation: the raised state captures noise -/

local notation "cut" => (- (guardCost n + A) + 1)
local notation "thin" => (K[cut])
local notation "cap0" => (K[wage + 1])

lemma state_bd (ht : Ev (t ∈ p.I)) : k.BdH Yw n wage (p.state t) :=
  y_bd (by exact_mod_cast h.start.pos) (h.u ht) (h.vdot ht)

lemma raised_fst (ht : Ev (t ∈ p.I)) : k.BdH D 1 wage (p.raised t).1 := by
  refine (lift_bd _).mpr ?_
  rw [shiftLevel, add_sub_cancel]
  exact h.u ht

lemma raised_bd (ht : Ev (t ∈ p.I)) : k.BdH Yw 1 wage (p.raised t) := by
  refine y_bd le_rfl (h.raised_fst ht) ((lift_bd _).mpr ?_)
  rw [sub_self, zero_add]
  exact h.vdot ht

lemma rise : Ev (MultBd j (riser (base k.val) j) (j * (2*base k.val) ^ j)) := by
  have cast : j = ↑(n-1 : ℕ) := (level_true h.start.pos).symm
  rw [cast]
  exact Ev.all (rise_mult (Real.one_le_rpow k.one_lt.le (by norm_num))
    (Nat.le_sub_one_of_lt h.start.level))

lemma raised_cont : Ev (SmoothState p.I p.raised) := by
  evt [h.cont, h.rise] with g r
  exact fun _ => (Wave.Y.op_mult ι r le_rfl).contOn (g _)

lemma paired : Ev (Robust.PairData p.I p.raised cap0) := by
  have f : Ev (∀ t ∈ p.I, (Yw).Bd 1 (p.raised t) cap0) :=
    Ev.forall_imp.mpr fun _ ht => (h.raised_bd ht).ev (by price)
  evt [f, h.raised_cont, (h.u_pulse.lift k j).der] with f c d
  exact ⟨c 2, fun t ht i l => d i l t ht, f⟩

lemma main_hum : Hums p.I p.main := by
  apply (h.disturbed h.raised_cont).congr
  evt [h.raised_cont] with c
  intro t ht
  exact (delta_accel p t ((c 1).has ht)).symm

lemma delta_slice (ht : Ev (t ∈ p.I)) {m : ℕ} (hm : m ≤ n-1) :
    Ev (Torus.Bd m (Wave.slice (eqOf p.delta) t) thin) := by
  obtain ⟨c, g⟩ := Slab.hnorm_le_H (E := Wave.Coeff ι) m
  have b : k.Bd (-(guardCost n + A)) (Slab.H m (Slab.slice t p.delta)) :=
    bd_nn (h.admitted.high t ht) (Ev.all ⟨Slab.H_nonneg .., Slab.H_mono hm (Slab.slice t p.delta)⟩)
  evt [((show k.Bd 0 c by dominance only).mul b) cut (by price)] with b
  exact ⟨(Slab.slice t p.delta).has _, (g (Slab.slice t p.delta)).trans ((le_abs_self _).trans b)⟩

section
variable (hn : 10 ≤ n)
include hn

lemma thin_ev : Ev (Robust.Thin p.I (eqOf p.delta) thin) := by
  let L : Wave.Coeff ι →L[ℝ] Wave.WP := .fst ..
  have d : Ev (∀ x : X 4, x 0 ∈ p.I → ‖pd 0 (fun y => L (p.delta y)) x‖ ≤ thin) := by
    refine Ev.forall_imp.mpr fun x ht => ?_
    evt [h.admitted.low [0] x (by decide) ht cut (by price)] with f
    rw [pd_clm 0 L (p.delta.diffAt _)]
    exact (norm_fst_le _).trans f
  have g : Ev (∀ t ∈ p.I, Torus.Bd (↑(5:ℕ)) (Wave.slice (eqOf p.delta) t) thin) :=
    Ev.forall_imp.mpr fun _ ht => h.delta_slice ht (by omega)
  norm_num only [Nat.cast_ofNat] at g
  evt [d, g]
  exact ⟨fun _ _ => (Slab.SM.compL L p.delta).cat, d, g⟩

lemma main_bd (ht : Ev (t ∈ p.I)) :
    k.BdH H (-1) (cut + wage+2) (p.main t) := by
  obtain ⟨c, -, g⟩ := Robust.thin_small ι
  refine Scale.BdH.of_bd (M := c*thin*cap0) ?_ (by dominance only)
  evt [ht, h.thin_ev hn, h.paired] with ht d f
  exact g d (f.bound t ht) t ht

/-- Wave's commutator estimate. Roughness of delta through n−1 derivatives suffices. -/
lemma com (ht : Ev (t ∈ p.I)) :
    k.BdH H 0 (cut + 3*wage) (p.noise t - p.main t) := by
  have high : 5 ≤ j := by
    have : (10:ℝ) ≤ n := by exact_mod_cast hn
    unfold shiftLevel; price only [this]
  have cast : j = ↑(n-1 : ℕ) := (level_true h.start.pos).symm
  have hi : Ev (Torus.Bd j (Wave.slice (eqOf p.delta) t) thin) := by
    rw [cast]
    exact h.delta_slice ht le_rfl
  have st : Ev ((Yw).Bd (j+1) (p.state t) cap0) := by
    rw [shiftLevel, sub_add_cancel]
    exact (h.state_bd ht).ev (by price)
  obtain ⟨c, -, g⟩ := LinearEq.op_comm_gen_raw ι j high
  refine Scale.BdH.of_bd (M := c * thin * (j * (2*base k.val) ^ j) * cap0) ?_ ?_
  · evt [ht, hi, st, h.cont, h.rise] with ht hi st cont o
    have d := Wave.Y.snd_bd ((g hi o).bd st)
    rw [sub_self] at d
    rw [Burst.noise, ← delta_accel p t ((cont 1).has ht)]
    exact d
  · have le : 10000000*j + 1 ≤ 2*wage := by unfold shiftLevel wageCost; price only
    unfold base
    dominance only [le]

end

/-! ### The space-time jet tests capture sense -/

lemma psi_raised (ht : Ev (t ∈ p.I)) (e) :
    Ev (p.psi e t = (p.raised t).2 - act (p.swing e t) (p.raised t).1) := by
  evt [(h.slope t (!e)).shift_act j (h.u_hum.ready ht)] with g
  rw [Burst.psi, lift_sub, ← g]
  rfl

lemma root_live (Ω : ℋ (Opens ℝ)) (e) : Live k Ω 1 1 (p.root e) := by
  have l := h.quiet.p_strong (!e)
  refine (((l.clock (Ev.all (fun _ => trivial)) ?_).cost
    (plan_dom (by unfold cost; dominance only))).amp
      (plan_dom (by unfold cost; dominance only)))
  intro ξ
  apply plan_dom
  simp only [clock, timer, Real.rpow_zero, mul_one]
  unfold cost
  dominance only

lemma jet_hum (i : Fin 4) : Hums p.I (fun t => (p.raised t).jet (some i)) := by
  intro l
  evt [h.raised_cont] with g
  simpa only [add_sub_cancel_right] using! (Wave.Y.op_jet_all _ (some i)).contOn (g (l+1))

variable {Ω : ℋ (Opens ℝ)} {B : ℋ (ℝ → SymbM ι)}
variable (b : Tunable k p.I Ω B)
include b

lemma voice (e i) : Live k Ω 0 204 (p.voice B e i) :=
  (Wave.Velocity.voice_strong (h.root_live Ω e) b.live (plan_dom (by dominance only))
    (plan_dom (by dominance only)) i).amp (plan_dom (by dominance only))

omit h [DecidableEq ι] in
lemma voice_sym (e i) :
    Ev (∀ t ∈ p.I, ∀ z, (p.voice B e i t z).conjTranspose = p.voice B e i t z) := by
  evt [b.self] with g
  exact fun t ht z => Wave.Velocity.voice_herm _ _ _ _ _ (congrFun (g t ht) z)

lemma note_hum (e i) : Hums p.I (p.note B e i) :=
  (h.jet_hum i).action (h.voice b e i) b.dom

lemma choir_ready (ht : Ev (t ∈ p.I)) (e) : Ready (p.choir B e t) :=
  have g i := (h.note_hum b e i).ready ht
  (g 0).add (((g 1).add (g 2)).add (g 3))

lemma choir_error (ht : Ev (t ∈ p.I)) (e) :
    k.BdH H 1 (21000000+wage) (p.choir B e t - p.sense B e t) := by
  have low : Charge k 0 1 (p.swing e t - skew (p.root e t)) :=
    Charge.of_semi (h.start.graphs.shift (!e) j) t (by dominance only)
  obtain ⟨err, small, heqn⟩ := Wave.Velocity.choir
    ((h.root_live Ω e).charge t (b.time ht)).strong low.strong (b.charge ht).strong
    (plan_dom (by dominance only)) (plan_dom (by dominance only))
    (l := ⊤) le_top (γ := K[21000000]) (plan_dom (by dominance only))
    (plan_dom (by change k.g.Dom (base k.val^2 * _) _; unfold base; dominance only))
    (p.raised t) (h.raised_fst ht).has (((hum_snd h.raised_cont).ready ht).deck k 0)
  have c : Charge k 0 21000000 err := small
  apply fromDeck (k := k) zero_le_one
  apply bd_congr (c.apply_bd (h.raised_fst ht) (by norm_num))
  evt [heqn, h.psi_raised ht e] with heqn psi
  rw [Burst.sense, psi]
  exact heqn

/-! ### Small primitive -/

local notation "amt" => (-A - 10000)

lemma tick (ht : Ev (t ∈ p.I)) (e) :
    Ev (dot (p.main t) (p.choir B e t) = quad fun i => p.tick B e i t) :=
  dot_quad (f := fun i => p.note B e i t) (h.main_hum.ready ht)
    (fun i => (h.note_hum b e i).ready ht)

lemma rough (hn : 10 ≤ n) (ht : Ev (t ∈ p.I)) (e) :
    k.Bd amt (p.rough B e t - quad fun i => p.tick B e i t) := by
  have f := (dot_bound (h.com hn ht) (fromDeck le_rfl (h.sense_bd b ht e)) (by price)).mono
    (b := amt) (by unfold guardCost wageCost; price only)
  have g := (dot_bound (h.main_bd hn ht) (h.choir_error b ht e) (by price)).mono
    (b := amt) (by unfold guardCost wageCost; price only)
  apply (f.sub g).congr
  have m := h.main_hum.ready ht
  have s := h.sense b ht e
  evt [h.tick b ht e, (h.noise ht).sub₁ m s, m.sub₂ (h.choir_ready b ht e) s] with a d r
  rw [d, r, a, sub_sub_sub_cancel_right]
  rfl

lemma pay_der (ht : Ev (t ∈ p.I)) (e i) :
    Ev (HasDerivWithinAt (p.pay B e i) (p.tick B e i t) p.I t) := by
  evt [ht, h.left, h.main_hum.continuous (h.note_hum b e i)] with ht l c
  exact c.integral_hasDerivWithinAt Set.ordConnected_Icc l ht

lemma pay (hn : 10 ≤ n) (ht : Ev (t ∈ p.I)) (e i) :
    k.Bd amt (p.pay B e i t) := by
  have dom : Ev (Set.uIcc p.a t ⊆ p.I) := by
    evt [ht, h.left] with ht l; exact Set.ordConnected_Icc.uIcc_subset l ht
  have est := Robust.thin_pair (h.thin_ev hn) h.paired (by exact le_rfl) le_top le_top
    (h.voice b e i) b.dom (voice_sym b e i) dom i

  apply Scale.Bd.of_dom
  apply est.trans
  apply plan_dom
  dsimp only [timer, guardCost, wageCost]
  dominance only [h.unit ht]

lemma debt (e) : Debt k p.I amt (p.rough B e) := by
  rcases h.admitted.level with hn|eq
  · refine ⟨fun t => quad (fun i => p.pay B e i t),
      fun t => quad (fun i => p.tick B e i t), ?_⟩
    intro t ht
    have g := h.pay b hn ht e
    refine ⟨?_, (g 0).add (((g 1).add (g 2)).add (g 3)), h.rough b hn ht e⟩
    have d := h.pay_der b ht e
    evt [d 0, d 1, d 2, d 3] with f g j' l
    exact f.add ((g.add j').add l)
  refine ⟨fun _ => 0, fun _ => 0, fun t _ =>
    ⟨Ev.all (hasDerivWithinAt_const ..), .zero, Scale.Bd.zero.congr ?_⟩⟩
  evt [eq]
  rw [sub_zero, Burst.rough, Burst.noise, Burst.disturbance, eq, lift_sub, sub_self, dot,
    HScale.pair_zero_left]
  rfl

/-! ## Conclusion by mean value -/

/-- If the drift work is small, then energy changes little, with the
same precision (even through principal perturbations). -/
public theorem evolution (ht : Ev (t ∈ p.I)) (e) {c : ℝ} (hc : amt ≤ c)
    (small : ∀ s : ℋ ℝ, Ev (s ∈ p.I) → k.Bd c (p.work e (p.drift B e s) s)) :
    k.Bd c (p.work e (B t) t - p.work e (B p.a) p.a) := by
  obtain ⟨q, q', d⟩ := h.debt b e
  let f : ℋ (ℝ → ℝ) := fun s => p.work e (B s) s - 2*q s
  let r : ℋ (ℝ → ℝ) := fun s =>
    p.work e (p.drift B e s) s + 2*p.error B e s + 2*(p.rough B e s - q' s)

  have g : Ev (∀ s ∈ p.I, HasDerivWithinAt f (r s) p.I s) := by
    refine Ev.forall_imp.mpr fun s hs => ?_
    evt [h.energy b hs e, (d s hs).1] with i l
    unfold f r
    rw [mul_sub, ← add_sub_assoc]
    exact i.sub (l.const_mul 2)
  have rb (s : ℋ ℝ) (hs : Ev (s ∈ p.I)) : k.Bd c (r s) := by
    unfold r
    dominance only [small s hs, h.error b hs e, (d s hs).2.2, hc]
  have a : k.Bd c (f t - f p.a) := by
    intro C hC
    evt [h.left, ht, h.unit ht, g, Scale.Bd.uniform rb C hC] with l t u g m
    exact ((convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le g m l t).trans
      (mul_le_of_le_one_right (Real.rpow_nonneg k.pos.le _) u)
  have qcost : k.Bd c (2*q t - 2*q p.a) := by
    dominance only [(d t ht).2.1, (d _ h.left).2.1, hc]
  exact (a.add qcost).congr (Ev.all (by intro; unfold f; abel))

end Hot

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
