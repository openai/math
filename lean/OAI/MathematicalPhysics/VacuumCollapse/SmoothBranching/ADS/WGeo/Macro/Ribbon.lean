module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro.Relay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Optical probes on arcs

Here we prove `Coverage`, the exterior Price estimates needed in building
the blue-shift weight, from packet data. Cf. ADS `hgeo` proof of the
blue-shift bound; we need control of the *first* derivatives of the
Hamiltonian, in all the phase-space directions. We test the derivative
by very short chords, via `Scenes.coverage`. We put these chords on arcs,
which lets us harvest some first derivative bounds from zeroth order bounds
and analyticity.

* For the primary pair, in the inner region we have AF comparison, and
  in the outer region the far-Lipschitz estimate suffices.
* For all other pairs we have global Lipschitz estimates. To get a gain
  for a *difference* from the axis we use analyticity and rotation.
* `Airway` packages under-the-hood spin geometry.
* Main lemmas: `Instrument.coverage` and `harmony`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Matrix Topology

open ZoomCalc

section

variable [Zoom]

/-- Priced arc. -/
structure Ribbon {A : Type} [Arcs A] [Prices A] (p : ℝ) (f : K → A) : Prop where
  arc : Arc f
  price (t : K) (ht : t ∈ delta) : Price p (f t)

namespace Ribbon

variable {A : Type} [Arcs A] [Prices A] {p q : ℝ} {f g : K → A}

lemma mono (h : Ribbon p f) (e : q ≤ p) : Ribbon q f :=
  ⟨h.arc, fun t ht => (h.price t ht).mono e⟩

lemma const {x : A} (h : Price p x) : Ribbon p (fun _ => x) :=
  ⟨.const _, fun _ _ => h⟩

lemma congr (h : Ribbon p f) (e : EqOn f g delta) : Ribbon p g :=
  ⟨h.arc.congr e, fun _ ht => e ht ▸ h.price _ ht⟩

lemma head (h : Ribbon p f) : Price p (f 0) := h.price _ zero_mem_delta

lemma pair {B : Type} [Arcs B] [Prices B] {g : K → B}
    (h : Ribbon p f) (k : Ribbon p g) : Ribbon p (fun t => (f t, g t)) :=
  ⟨h.arc.pair k.arc, fun t ht => (h.price t ht).pair (k.price t ht)⟩

lemma re {f : K → KC} (h : Ribbon p f) : Ribbon p (fun t => (f t).re) :=
  ⟨h.arc.re, fun t ht => (h.price t ht).re⟩

variable [AddCommGroup A] [Module K A] [Cart A]

lemma add (h : Ribbon p f) (k : Ribbon p g) : Ribbon p (fun t => f t + g t) :=
  ⟨h.arc.add k.arc, fun t ht => (h.price t ht).add (k.price t ht)⟩

lemma sub (h : Ribbon p f) (k : Ribbon p g) : Ribbon p (fun t => f t - g t) :=
  ⟨h.arc.sub k.arc, fun t ht => (h.price t ht).sub (k.price t ht)⟩

lemma smul {a : K → K} (k : Ribbon p a) (h : Ribbon q f) :
    Ribbon (p+q) (fun t => a t • f t) :=
  ⟨k.arc.smul h.arc, fun t ht => (k.price t ht).smul (h.price t ht)⟩

lemma mul {a b : K → K} (h : Ribbon p a) (g : Ribbon q b) :
    Ribbon (p+q) (fun t => a t * b t) := h.smul g

lemma line {x v : A} (h : Price p x) (g : Price p v) :
    Ribbon p (fun t => x + t • v) :=
  Ribbon.add (.const h)
    (by
      have i : Ribbon 0 (fun t => t) := ⟨.id, fun _ ht => (mem_delta.mp ht).price⟩
      simpa only [zero_add] using i.smul (.const g))

variable [ArcTheory] {t : K}

lemma exactPrice (h : Ribbon p f) (hh : ExactPrice p (f 0))
    (t : K) (ht : t ∈ delta) : ExactPrice p (f t) := by
  simpa only [add_sub_cancel] using hh.add (h.arc.high_sub h.price ht zero_mem_delta)

lemma bell (h : Ribbon p f) (ht : t ∈ delta) (pt : Price q t) :
    Bell q p (f 0) (f t) :=
  ⟨h.head, h.price _ ht, by
    rw [add_comm]; exact h.arc.price_sub h.price ht zero_mem_delta (by simpa)⟩

end Ribbon

/-- A trail of test points; unit-momentum at the center. -/
structure Trail (R : ℝ) (x : K → Deck) : Prop where
  sit : Ribbon (-R) (fun t => (x t).1)
  rod : Ribbon 0 (fun t => (x t).2)
  unit : krad (x 0).2 = 1

namespace Trail

variable {R : ℝ} {x : K → Deck}

section
variable [ArcTheory]

lemma exactPrice (h : Trail R x) (t : K) (ht : t ∈ delta) : ExactPrice 0 (x t).2 :=
  h.rod.exactPrice (exactPrice_krad_iff.mp (h.unit.symm ▸ ExactPrice.one)) t ht

lemma dir [KGeom] (h : Trail R x) :
    Arc (fun t => KSph.toSph (x t).2) :=
  h.rod.arc.toSph h.exactPrice

lemma energy [KGeom] (h : Trail R x) :
    Ribbon 0 (fun t => krad (x t).2) :=
  ⟨h.rod.arc.krad h.exactPrice, fun t ht => (h.rod.price t ht).krad⟩

end

variable {u v : Deck}

lemma line (pu : Price (-R) u.1) (hu : krad u.2 = 1)
    (hv : Price (-R) v.1) (pv : Price 0 v.2) :
    Trail R (fun t => u + t • v) :=
  ⟨Ribbon.line pu hv, Ribbon.line (price_krad_iff.mp (by rw [hu]; exact Price.one)) pv,
    by simpa only [zero_smul, add_zero]⟩

lemma of_tilt {δ} (h : Tilt δ R u v) :
    ∃ x : K → Deck, Trail R x ∧ x 0 = u ∧ x (mon δ) = v := by
  have m := ExactPrice.mon δ
  refine ⟨fun t => u + t • (mon δ)⁻¹ • (v - u),
    line h.sit.left h.test ((m.inv.price.smul h.sit.step).mono (by linarith))
      ((m.inv.price.smul h.rod.step).mono (by linarith)), by simp, ?_⟩
  beta_reduce
  rw [smul_inv_smul₀ m.ne_zero, add_sub_cancel]

variable [ArcTheory] {F : Deck → K}

lemma hasDif {a : K} (ha : a ≠ 0)
    (h : Arc (fun t => F (u + (a*t) • v))) : HasDifZ F u v (difZ F u v) := by
  have g : Arc (fun t => F (u + t • a • v)) := by simpa only [mul_comm a, mul_smul] using h
  have d := (hasDifZ_line_iff.mp (g.hasDifZ zero_mem_delta 1)).dir_smul a⁻¹
  rw [inv_smul_smul₀ ha] at d
  exact hasDifZ_of_exists ⟨_, d⟩

lemma proper {a : K} (ha : a ≠ 0)
    (h : ∀ {x : K → Deck}, Trail R x → Arc (fun t => F (x (a*t))))
    (hR : 0 ≤ R) (hu : krad u.2 = 1) (pu : Price (-R) u.1) :
    Proper F u :=
  ⟨fun i => hasDif ha (h (line pu hu ((price_single i).mono (neg_nonpos.mpr hR)) Price.zero)),
   fun i => hasDif ha (h (line pu hu Price.zero (price_single i)))⟩

end Trail

/-! ## Rescaling into small shoulders -/

lemma into (p : ℝ) (hp : 0 ≤ p) : MapsTo (fun t => mon p*t) delta delta := by
  intro t ht
  apply mem_delta.mpr
  exact ((Price.mon _).mul_high (mem_delta.mp ht)).mono (by linarith)

lemma arc_into (p : ℝ) : Arc (fun t => mon p*t) :=
  (Arc.const _).mul Arc.id

omit [Zoom] in
lemma Bell.pay {A : Type} [Sub A] [Prices A] {δ δ' p q : ℝ} {x y : A}
    (h : Bell δ p x y) (h₁ : q ≤ p) (h₂ : δ' + q ≤ δ + p) :
    Bell δ' q x y :=
  ⟨h.left.mono h₁, h.right.mono h₁, h.step.mono h₂⟩

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [ArcTheory] {p q δ : ℝ} {f : K → A}

lemma Ribbon.into_arc (h : Ribbon p f) (hq : 0 ≤ q) :
    Arc (fun t => f (mon q*t)) :=
  h.arc.comp (arc_into q) (into q hq)

lemma Ribbon.into_high (h : Ribbon p f) (hq : 0 ≤ q)
    (t : K) (ht : t ∈ delta) :
    High (q+p) (f (mon q*t) - f (mon q*0)) := by
  obtain ⟨a, ha, pa⟩ := mem_delta.mp ht
  rw [mul_zero]
  exact (h.bell (into _ hq ht) ((Price.mon _).mul pa)).step.high (by linarith)

omit [ArcTheory] in
lemma mon_delta (h : 0 < δ) : mon δ ∈ delta := mem_delta.mpr ((Price.mon _).high h)

lemma Ribbon.bell_mon (h : Ribbon p f) (hd : 0 < δ) :
    Bell δ p (f 0) (f (mon δ)) :=
  h.bell (mon_delta hd) (.mon _)

lemma bell_into (h : Ribbon p (fun t => f (mon q*t))) (hq : 0 ≤ q) (hd : q < δ) :
    Bell δ (p-q) (f 0) (f (mon δ)) := by
  have b := h.bell_mon (sub_pos.mpr hd)
  rw [mul_zero, ← mon_add, add_sub_cancel] at b
  exact b.pay (by linarith) (by linarith)

end

/-! ## Geometry data

We use an arc of probes and the probe with displacement set to zero
(the axis). These are phase-adjusted to retain arc behavior. The
"undoing" rotation is a slowly varying rotation that brings the axis
back to a fixed probe.
-/

open Pack

def aimAt (x : Deck) : Pack.Zond :=
  needle (KSph.toSph x.2) x.1

def axis (x : Deck) : Pack.Zond :=
  aimAt (0, x.2)

def undo (r : KS3) (Z : Zond) : Zond :=
  twWall (twSpin r (twCenter Z))

structure Cord (R : ℝ) (k : K) (actual Z : K → Zond) : Prop where
  ribbon : Ribbon (-R) Z
  low (t : K) (ht : t ∈ delta) : Low 0 (Z t).1
  wall : Ribbon 0 (fun t => twLoc 0 k (Z t))
  phase (t : K) (ht : t ∈ delta) :
    ∃ θ : K, Z t = twPhase θ (actual t) ∧
      twLoc 0 k (Z t) = twPhase θ (twLoc 0 k (actual t))

structure Flight (R U : ℝ) (k : K) (x : K → Deck) where
  test : Trail R x
  Z : K → Zond
  A : K → Zond
  cord : Cord R k (fun t => aimAt (x t)) Z
  axial : Cord R k (fun t => axis (x t)) A
  agree (t : K) (ht : t ∈ delta) : (Z t).1 = (A t).1
  rotor : K → KS3
  spins : Ribbon 0 (fun t => (rotor t).1)
  base : Zond
  cost : Price 0 base
  fixed (t : K) (ht : t ∈ delta) : undo (rotor t) (twLoc 0 k (A t)) = base
  error : Ribbon (U-R) (fun t => undo (rotor t) (twLoc 0 k (Z t)) - base)
  clear {r : ℝ} : r ≤ U → ¬Price (-r) (x 0).1 →
    Low (U-r) (twUnmove 0 (twLoc 0 k (Z 0))).1 ∧
      Low (U-r) (twUnmove 0 (twLoc 0 k (Z 0))).2

def Airway : Prop :=
  ∀ {R U : ℝ} {k : K} {x : K → Deck}, 0 ≤ R → R ≤ U → ExactPrice U k →
    Trail R x → Nonempty (Flight R U k x)

namespace Cord

variable [OpticTheory]
variable {R : ℝ} {k : K} {Z₀ Z : K → Zond} (h : Cord R k Z₀ Z)
include h

lemma flat {a b : Rad} (ha : SoftZ a) (hb : SoftZ b) (L : K) {t : K} (ht : t ∈ delta) :
    afOpt L a b (Z t) = afOpt L a b (Z₀ t) :=
  let ⟨θ, e, _⟩ := h.phase t ht
  e.symm ▸ afOpt_twPhase ha hb L θ (Z₀ t)

lemma round {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) {t : K} (ht : t ∈ delta) :
    optic a b (twLoc 0 k (Z t)) = optic a b (twLoc 0 k (Z₀ t)) :=
  let ⟨θ, _, e⟩ := h.phase t ht
  e.symm ▸ optic_twPhase ha hb θ _

end Cord

end

/-! ## Pricing the primary pair -/

open Pack Wave
variable [Request] [Design]

abbrev core : ℝ := c 68
abbrev stretch : ℝ := c 69
abbrev budget : ℝ := c 65
abbrev pitch : ℝ := Bb + Jj
abbrev precision : ℝ := c 70

lemma core_pos : 0 < core := by price []
lemma stretch_pos : 0 < stretch := by price []
lemma budget_pos : 0 < budget := by price []
lemma pitch_pos : 0 < pitch := by price []
lemma core_pitch : core ≤ pitch := by price []

variable [Block]

/-- Ideal primary probe difference (unweighted). -/
def note (a : Rad) (x : Deck) : K :=
  ((afOpt 0 a a (aimAt x)).re - (afOpt 0 a a (axis x)).re)

/-- Actual primary probe value (unweighted), still a complex expression
so we can align with the optical estimates. -/
def strike (k : K) (a : Rad) (Z : Zond) : KC :=
  k • optic (inst 0 k a) (inst 0 k a) (twLoc 0 k Z)

def tune (k : K) (a : Rad) (x : Deck) : K :=
  (strike k a (aimAt x)).re

structure Temper (k : K) (a b : Rad) : Prop where
  width : Narrow Vv pitch k
  real : RadSmall budget a
  flip : rflip a = a
  ideal : RadSmall budget b
  near : Price precision (a-b)

namespace Temper

variable {k : K} {a b : Rad} (h : Temper k a b)
include h

lemma cell : Narrow (10^17*core) pitch k :=
  h.width.mono (by price [])

lemma open_a : RadSmall core a := h.real.mono (by price [])
lemma open_b : RadSmall core b := h.ideal.mono (by price [])

variable [OpticTheory]

lemma af_near {Z : Zond} (hz : Price (-core) Z) :
    Price (precision/2) (afOpt 0 a a Z - afOpt 0 b b Z) := by
  have A := h.open_a
  have B := h.open_b
  have d := price_afOpt core_pos (A.band.sub B.band) A.band
    h.near A.price Price.zero hz
  have e := price_afOpt core_pos B.band (A.band.sub B.band)
    B.price h.near Price.zero hz
  rw [show afOpt 0 (fun x => a x - b x) a Z = afOpt 0 a a Z - afOpt 0 b a Z from
    (afOpt_lin A.band.softZ _ _).sub A.band.softZ B.band.softZ] at d
  rw [show afOpt 0 b (fun x => a x - b x) Z = afOpt 0 b a Z - afOpt 0 b b Z from
    (afOpt_anti B.band.softZ _ _).sub A.band.softZ B.band.softZ] at e
  exact (d.mono (by price [])).sub_trans (e.mono (by price []))

lemma point {Z : Zond} (hz : Price (-core) Z) (low : Low 0 Z.1) :
    Price (precision/2)
      (strike k a Z - afOpt 0 b b Z -
        (-K.log k * erg Z.1) • kip2 a (mADens 1 a)) := by
  have o := optic_self_af core_pos h.cell h.open_a h.open_a hz (low.mono core_pos.le) 0
  have f := afOpt_addL_even h.real.band.softZ h.real.band.softZ h.flip h.flip 0 (-K.log k) Z
  rw [zero_add] at f
  rw [f, ← sub_sub, sub_right_comm] at o
  rw [sub_right_comm]
  exact (o.mono (by price [])).sub_trans (h.af_near hz)

variable [ArcTheory]
variable {actual Z : K → Zond}

local notation "sl" => mon stretch

lemma af_cord (c : Cord core k actual Z) :
    Ribbon (-stretch) (fun t => afOpt 0 b b (actual (sl*t))) := by
  have B := h.open_b
  have d : sl*0 ∈ delta := into _ stretch_pos.le zero_mem_delta
  have g : Arc (fun t => afOpt 0 b b (Z (sl*t))) :=
    arc_afOpt_probe core_pos
      (fun _ _ => B.band) (fun _ _ => B.band)
      (.const b) (.const b) (.const 0)
      (c.ribbon.into_arc stretch_pos.le)
      (c.ribbon.price _ d) ((c.low _ d).mono core_pos.le)
      (fun t ht => (c.ribbon.into_high stretch_pos.le t ht).mono (by price []))
  have p : Ribbon (-stretch) (fun t => afOpt 0 b b (Z (sl*t))) :=
    ⟨g, fun t ht => (price_afOpt core_pos B.band B.band B.price B.price Price.zero
      (c.ribbon.price _ (into _ stretch_pos.le ht))).mono (by price [])⟩
  exact p.congr (fun _ ht => c.flat B.band.softZ B.band.softZ _ (into _ stretch_pos.le ht))

lemma note_ribbon {x : K → Deck} (f : Flight core pitch k x) :
    Ribbon (-stretch) (fun t => note b (x (sl*t))) :=
  (h.af_cord f.cord).re.sub (h.af_cord f.axial).re

variable [InstallTheory]

omit [ArcTheory] in
lemma strike_eq {R : ℝ} (c : Cord R k actual Z) {t} (ht : t ∈ delta) :
    strike k a (Z t) = strike k a (actual t) :=
  let s := (install 0 h.width.pos).soft h.real.band.softZ
  congrArg (k • ·) (c.round s s ht)

lemma strike_arc (c : Cord core k actual Z) :
    Arc (fun t => strike k a (actual (sl*t))) := by
  have A := h.open_a
  have d : sl * 0 ∈ delta := into _ stretch_pos.le zero_mem_delta
  have g : Arc (fun t => strike k a (Z (sl*t))) :=
    (Arc.const k).smul (arc_optic_self core_pos h.cell
      (fun _ _ => A.band) (fun _ _ => A.band) (.const a) (.const a)
      (c.ribbon.into_arc stretch_pos.le)
      (c.ribbon.price _ d) ((c.low _ d).mono core_pos.le)
      (fun t ht => (c.ribbon.into_high stretch_pos.le t ht).mono (by price []))
      0)
  exact g.congr (fun _ ht => h.strike_eq c (into _ stretch_pos.le ht))

omit [ArcTheory] in
lemma strike_point (c : Cord core k actual Z) {t} (ht : t ∈ delta) :
    Price (precision/2)
      (strike k a (actual t) - afOpt 0 b b (actual t) -
        (-K.log k * erg (Z t).1) • kip2 a (mADens 1 a)) := by
  rw [← h.strike_eq c ht, ← c.flat h.ideal.band.softZ h.ideal.band.softZ _ ht]
  exact h.point (c.ribbon.price _ ht) (c.low _ ht)

variable {x : K → Deck}

def residue (k : K) (a b : Rad) (y : Deck) : K :=
  tune k a y - tune k a (0, y.2) - note b y

lemma difference (f : Flight core pitch k x) :
    Ribbon (precision/2) (fun t => residue k a b (x (sl*t))) := by
  refine ⟨((h.strike_arc f.cord).re.sub (h.strike_arc f.axial).re).sub
    (h.note_ribbon f).arc, ?_⟩
  intro t ht
  have d := into _ stretch_pos.le ht
  have p := (h.strike_point f.cord d).sub (h.strike_point f.axial d)
  rw [f.agree _ d, sub_sub_sub_cancel_right, sub_sub_sub_comm] at p
  simpa only [KC.sub_re] using! p.re

lemma ring_inner (f : Flight core pitch k x) {δ : ℝ} (hd : stretch < δ) :
    Bell δ 1 (residue k a b (x 0)) (residue k a b (x (mon δ))) :=
  (bell_into (f := fun t => residue k a b (x t)) (h.difference f)
    stretch_pos.le hd).mono (by price [])

lemma ring_outer (f : Flight pitch pitch k x) (far : ¬Price (-core) (x 0).1)
    {δ : ℝ} (hd : 0 < δ) :
    Bell δ (1-pitch) (tune k a (x 0)) (tune k a (x (mon δ))) := by
  have B := f.cord.wall.bell_mon hd
  have l := B.left.mono (neg_nonpos.mpr budget_pos.le)
  have r := B.right.mono (neg_nonpos.mpr budget_pos.le)
  have narrow : Narrow (10^17*budget) pitch k := h.width.mono (by price [])
  unfold tune
  rw [← h.strike_eq f.cord zero_mem_delta, ← h.strike_eq f.cord (mon_delta hd)]
  apply Bell.of_step _ hd.le
  · have low := f.clear core_pitch far
    have p := lip_optic_self_far budget_pos narrow h.real h.real l r B.step.sub_symm
      (sub_nonneg.mpr core_pitch) low.1 low.2
    rw [smul_sub] at p
    have no := p.sub_symm.re
    rw [KC.sub_re] at no
    exact no.mono (by price [])
  · exact (price_optic_self budget_pos narrow h.real h.real l 0).re.mono (by price [])

end Temper

/-! ## Add the speed terms -/

namespace Ribbon
variable {p q : ℝ} {f g : K → Blade}

lemma coord (h : Ribbon p f) (i : Fin 3) : Ribbon p (fun t => f t i) :=
  ⟨h.arc.apply i, fun t ht => (h.price t ht).apply _⟩

lemma dot (h : Ribbon p f) (k : Ribbon q g) : Ribbon (p+q) (fun t => f t ⬝ᵥ g t) := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((h.coord _).mul (k.coord _)).add ((h.coord _).mul (k.coord _))).add
    ((h.coord _).mul (k.coord _))

lemma cross (h : Ribbon p f) (k : Ribbon q g) :
    Ribbon (p+q) (fun t => cross3 (f t) (g t)) := by
  refine ⟨?_, fun t ht => (h.price t ht).kcross3 (k.price t ht)⟩
  intro i
  have a (u v : Fin 3) :
      Arc (fun t => f t u * g t v - f t v * g t u) :=
    ((h.arc.apply u).mul (k.arc.apply v)).sub
      ((h.arc.apply v).mul (k.arc.apply u))
  fin_cases i
  · exact a 1 2
  · exact a 2 0
  · exact a 0 1
end Ribbon

def glance (k : K) (w : WallOsc) (x : Deck) : K :=
  (optic w w (twLoc 0 k (aimAt x))).re

def detune (k d : K) (Ω : Blade) (x : Deck) : K :=
  let r := k • x.1
  Ω ⬝ᵥ cross3 r x.2 - d * krad x.2 * (4⁻¹ * (r ⬝ᵥ r))

/-- Chamber Hamiltonian. The normalization s will be the reciprocal
of the design factor in the weight proof. -/
def chamber (s k d : K) (Ω : Blade) (w : WallOsc) (x : Deck) : K :=
  s * (krad x.2 * (glance k w x - d) + detune k d Ω x)

lemma detune_axis (k d : K) (Ω p : Blade) : detune k d Ω (0, p) = 0 := by
  simp [detune, zero_kcross3]

lemma chamber_axis (s k d : K) (Ω : Blade) (w : WallOsc) (p : Blade) :
    chamber s k d Ω w (0, p) = s * (krad p * (glance k w (0, p)-d)) := by
  rw [chamber, detune_axis, add_zero]

section
variable [ArcTheory] [KGeom] {k d : K} {Ω : Blade} {x : K → Deck}

lemma Trail.detune_cost {R : ℝ} (h : Trail R x)
    (pk : Price pitch k) (hd : Price (-2*Vv) d) (hw : Price (-2*Vv) Ω) (hr : R ≤ pitch) :
    Ribbon (pitch - R - 2*Vv) (fun t => detune k d Ω (x t)) := by
  have r := (Ribbon.const pk).smul h.sit
  have p : Price 0 (4⁻¹ : K) := by
    simpa only [map_inv₀, map_ofNat] using Price.real 4⁻¹
  exact (((Ribbon.const hw).dot (r.cross h.rod)).mono (by linarith)).sub
    ((((Ribbon.const hd).mul h.energy).mul ((Ribbon.const p).mul (r.dot r))).mono (by linarith))

/-- Required bounds on a residual probe function (all pairs but primary),
tested at arbitrary `Flight`s. -/
structure Harmony (k : K) (g : Deck → K) : Prop where
  outer {x : K → Deck} (_ : Flight pitch pitch k x) {δ : ℝ} (hd : stretch < δ) :
    Bell δ (1-pitch) (g (x 0)) (g (x (mon δ)))
  inner {x : K → Deck} (_ : Flight core pitch k x) {δ : ℝ} (hd : stretch < δ) :
    Bell δ 1 (g (x 0)-g (0, (x 0).2)) (g (x (mon δ))-g (0, (x (mon δ)).2))

variable [Book] [Loom] [Prime]

structure Instrument (k d : K) (Ω : Blade) (w : WallOsc) (a : Rad) (φ : Word) : Prop where
  temper : Temper k a (Dash.choir φ)
  drift : Price (-2*Vv) d
  spin : Price (-2*Vv) Ω
  rest : Harmony k (fun x => glance k w x - tune k a x)

def normalization : K := (K.real book.factor)⁻¹

omit [ArcTheory] [KGeom] [Loom] [Prime] in
lemma normalization_price : Price 0 normalization := by
  simpa only [normalization, map_inv₀] using Price.real book.factor⁻¹

omit [ArcTheory] [KGeom] in
lemma note_eq (φ : Word) (y : Deck) :
    Dash.f φ y = normalization * (krad y.2 * note (Dash.choir φ) y) := by
  unfold Dash.f; dsimp only
  rw [div_eq_mul_inv, mul_comm _ (K.real _)⁻¹, mul_assoc]
  rfl

namespace Instrument

variable {w : WallOsc} {a : Rad} {φ : Word}
  (h : Instrument k d Ω w a φ)
include h

local notation "sl" => mon stretch
local notation "H" => chamber normalization k d Ω w

variable [OpticTheory]

lemma dash (f : Flight core pitch k x) :
    Ribbon (-stretch) (fun t => Dash.f φ (x (sl*t))) := by
  have en : Ribbon 0 (fun t => krad (x (sl*t)).2) :=
    ⟨f.test.energy.into_arc stretch_pos.le, fun _ ht => f.test.energy.price _ (into _ stretch_pos.le ht)⟩
  simp_rw [note_eq]
  simpa only [zero_add] using (Ribbon.const normalization_price).mul
    (en.mul (h.temper.note_ribbon f))

variable [InstallTheory] {δ : ℝ}

lemma outer (f : Flight pitch pitch k x) (far : ¬Price (-core) (x 0).1)
    (hd : stretch < δ) : Bell δ (1-pitch) (H (x 0)) (H (x (mon δ))) := by
  have ht := stretch_pos.trans hd
  have u := (h.rest.outer f hd).add (h.temper.ring_outer f far ht)
  simp only [sub_add_cancel] at u
  have v := (f.test.energy.bell_mon ht).mul (u.sub (.same (h.drift.mono (by price []))))
  have z := (f.test.detune_cost h.temper.width.exactPrice.price h.drift h.spin le_rfl).bell_mon ht
  simpa only [zero_add] using! (Bell.same normalization_price).mul (v.add (z.mono (by price [])))

omit h [ArcTheory] [KGeom] [OpticTheory] [InstallTheory] in
lemma gap_eq (y : Deck) :
    gap φ H y =
      normalization * (krad y.2 *
        (glance k w y - glance k w (0, y.2) - note (Dash.choir φ) y) +
        detune k d Ω y) := by
  rw [gap, chamber_axis, chamber, note_eq]
  ring

lemma inner (f : Flight core pitch k x) (hd : stretch < δ) :
    Bell δ 1 (gap φ H (x 0)) (gap φ H (x (mon δ))) := by
  have u := h.rest.inner f hd
  rw [sub_sub_sub_comm, sub_sub_sub_comm (glance k w (x (mon δ)))] at u
  have v := u.add (h.temper.ring_inner f hd)
  simp only [Temper.residue, sub_add_sub_cancel] at v
  have ht := stretch_pos.trans hd
  have g := (f.test.energy.bell_mon ht).mul v
  have z := (f.test.detune_cost h.temper.width.exactPrice.price h.drift h.spin core_pitch).bell_mon ht
  simp only [gap_eq]
  simpa only [zero_add] using (Bell.same normalization_price).mul (g.add (z.mono (by price [])))

theorem scenes (air : Airway) : Scenes stretch pitch φ H where
  outer _ far _ hd _ tilt := by
    obtain ⟨x, xt, rfl, rfl⟩ := Trail.of_tilt tilt
    exact h.outer (air pitch_pos.le le_rfl h.temper.width.exactPrice xt).some far hd
  inner hd _ tilt := by
    obtain ⟨x, xt, rfl, rfl⟩ := Trail.of_tilt tilt
    exact h.inner (air core_pos.le core_pitch h.temper.width.exactPrice xt).some hd
  dash hd _ tilt := by
    obtain ⟨x, xt, rfl, rfl⟩ := Trail.of_tilt tilt
    have g := h.dash (air core_pos.le core_pitch h.temper.width.exactPrice xt).some
    exact (bell_into (f := fun t => Dash.f φ (x t)) g stretch_pos.le hd).mono (by price [])
  proper := Trail.proper (a := sl) (ExactPrice.mon _).ne_zero
    (fun t => (h.dash (air core_pos.le core_pitch h.temper.width.exactPrice t).some).arc)
    core_pos.le

theorem coverage (air : Airway) : Coverage k φ H :=
  (h.scenes air).coverage pitch_pos h.temper.width.exactPrice

end Instrument

end

/-! ## The ordinary pairs

For the pair estimates, work with a generic pair which is either
a self-term at an ordinary site (width exponent much less than
that of the primary site), or a cross interaction.

In both cases there is a not-too-large global Lipschitz cost on
bounded probes. Thus the probe value and its axial value (in a
primary chart) are close, in the inner region. To also show the
difference varies slowly, we undo the varying spin frame of the
probe, rotating both packets instead. In this frame we can split
the change into two parts:
* the change due to packet rotation with the probe now held fixed,
  which we can price by arc analyticity (we only need analyticity
  with the probes fixed);
* the change due to small residual probe motion, handled directly
  by the Lipschitz bound.
-/

abbrev spread : ℝ := c 81
abbrev expense : ℝ := 0.65*pitch
abbrev saved : ℝ := 0.2*pitch

omit [Block] in
lemma spread_pos : 0 < spread := by price []

structure Voice where
  q : K
  u : K
  a : Rad
  U : ℝ
  width : Narrow Vv U u
  card : RadSmall budget a
  size : U ≤ pitch

namespace Voice

def tone (v : Voice) : WallOsc := inst v.q v.u v.a

def echo (v w : Voice) (Z : Zond) : K :=
  (v.u.sqrt * w.u.sqrt) * (optic v.tone w.tone Z).re

def Phrase (v w : Voice) : Prop :=
  (w = v ∧ v.U ≤ Vv + 2*Jj) ∨
    (Across spread v.q w.q ∧ w.U ≤ v.U)

section

variable (v w : Voice)

lemma spread_width : Narrow (10^17*spread) v.U v.u :=
  v.width.mono (by price [])

lemma lower : 0 ≤ v.U :=
  le_trans (by price []) v.width.width

lemma range : RadSmall spread v.a := v.card.mono (by price [])

lemma solo (Z : Zond) :
    v.echo v Z = (v.u • optic v.tone v.tone Z).re := by
  rw [echo, ← sq, K.sq_sqrt v.width.pos.le, KC.smul_re]

lemma soft [InstallTheory] : SoftZ v.tone :=
  (install v.q v.width.pos).soft v.card.band.softZ

lemma band [InstallTheory] : Band pitch v.tone := by
  have h : budget + |v.U|/2 ≤ pitch := by
    rw [abs_of_nonneg v.lower]
    linarith only [v.size, show budget ≤ pitch/2 by price []]
  exact ((install v.q v.width.pos).band budget_pos.le
    v.width.exactPrice v.card.band).mono h h

variable [OpticTheory] [InstallTheory]

lemma echo_comm (Z : Zond) : v.echo w Z = w.echo v Z := by
  rw [echo, echo, mul_comm v.u.sqrt, ← optic_conj v.soft w.soft, KC.conj_re]

lemma echo_zero : v.echo w 0 = 0 := by
  have h := optic_hom v.soft w.soft 0 0
  rw [zero_smul, zero_pow (by decide), zero_smul] at h
  rw [echo, h, KC.zero_re, mul_zero]

end

section

variable [OpticTheory] {v w : Voice}

lemma Phrase.lip (h : Phrase v w)
    {d : ℝ} {Z Z' : Zond} (hp : Price 0 Z) (hp' : Price 0 Z') (hz : Price d (Z-Z')) :
    Price (d-expense) (v.echo w Z - v.echo w Z') := by
  have p := hp.mono (neg_nonpos.mpr spread_pos.le)
  have p' := hp'.mono (neg_nonpos.mpr spread_pos.le)
  rcases h with ⟨rfl, h⟩ | ⟨hq, hw⟩
  · have s := lip_optic_self spread_pos w.spread_width w.range w.range p p' hz w.q
    rw [solo, solo, ← KC.sub_re, ← smul_sub]
    refine s.re.mono ?_
    linarith only [h, show Vv + 2*Jj + 10^7*spread ≤ expense by price []]
  · have s := lip_optic_cross spread_pos v.spread_width w.spread_width
      v.range w.range hq hw p p' hz
    have r := v.width.exactPrice.inv.price.smul s
    rw [inv_smul_smul₀ v.width.pos.ne'] at r
    rw [echo, echo, ← mul_sub, ← KC.sub_re]
    refine ((v.width.exactPrice.price.sqrt.mul w.width.exactPrice.price.sqrt).mul r.re).mono ?_
    linarith only [w.lower, v.size, show pitch/2 + 10^7*spread ≤ expense by price []]

variable [InstallTheory]

lemma Phrase.bound (h : Phrase v w) {Z : Zond} (pz : Price 0 Z) :
    Price (-expense) (v.echo w Z) := by
  have b := h.lip pz Price.zero (pz.sub Price.zero)
  rwa [zero_sub, echo_zero, sub_zero] at b

lemma cord (v w : Voice)
    {R : ℝ} {k : K} {actual Z : K → Zond}
    (c : Cord R k actual Z) {t : K} (ht : t ∈ delta) :
    v.echo w (twLoc 0 k (Z t)) = v.echo w (twLoc 0 k (actual t)) := by
  rw [echo, echo, c.round v.soft w.soft ht]

end

variable [TubeTheory]

def turn (v : Voice) (r : KS3) : Voice :=
  { v with
    a := rspin r v.a
    card := ⟨(rspin_laws r).rad budget_pos.le v.card.toRadBand,
      (rspin_laws r).price v.card.price⟩ }

lemma Phrase.turn {v w : Voice} (h : Phrase v w) (r : KS3) :
    Phrase (v.turn r) (w.turn r) := by
  rcases h with ⟨rfl, h⟩ | h
  · exact .inl ⟨rfl, h⟩
  · exact .inr h

variable [InstallTheory]

lemma turn_tone (v : Voice) (r : KS3) :
    (v.turn r).tone = wspin r v.tone :=
  (install v.q v.width.pos).inst_rspin v.card.band.softZ _

lemma turn_echo [OpticTheory] (v w : Voice) (r : KS3) (Z : Zond) :
    (v.turn r).echo (w.turn r) (undo r Z) = v.echo w Z := by
  rw [echo, echo, turn_tone, turn_tone, undo, optic_wspin v.soft w.soft]
  rfl

variable [ArcTheory]

local notation "sl" => mon stretch

lemma arc_turn (v : Voice) {r : K → KS3}
    (hr : Ribbon 0 (fun t => (r t).1)) :
    Arc (fun t => (v.turn (r (sl*t))).tone) := by
  have a : Arc (fun t => (v.turn (r (sl*t))).a) :=
    arc_rspin (r := fun t => r (sl*t)) (fun _ _ => v.card.band)
      (fun t ht => (hr.into_high stretch_pos.le t ht).mono (by price []))
      (hr.into_arc stretch_pos.le) (.const v.a)
  exact arc_inst (u := fun _ => v.u) (q := fun _ => v.q)
    budget_pos.le v.width.pos v.width.exactPrice
    (fun _ _ => by rw [div_self v.width.pos.ne', sub_self]; exact High.zero)
    (fun _ _ => by rw [sub_self]; exact High.zero)
    (fun _ _ => (v.turn _).card.band)
    (.const _) (.const _) a

lemma arc_echo [OpticTheory] (v w : Voice) {r : K → KS3}
    (hr : Ribbon 0 (fun t => (r t).1)) (Z : Zond) :
    Arc (fun t => (v.turn (r (sl*t))).echo (w.turn (r (sl*t))) Z) :=
  (Arc.const (v.u.sqrt * w.u.sqrt)).mul
    (arc_optic (fun _ _ => (v.turn _).band) (fun _ _ => (w.turn _).band)
      (v.arc_turn hr) (w.arc_turn hr) Z).re

end Voice

/-- Like `Harmony`, with room for the two site sums. -/
structure Rhythm (k : K) (g : Deck → K) : Prop where
  outer {x : K → Deck} (_ : Flight pitch pitch k x) {δ : ℝ} (hd : stretch < δ) :
    Bell δ (-expense) (g (x 0)) (g (x (mon δ)))
  inner {x : K → Deck} (_ : Flight core pitch k x) {δ : ℝ} (hd : stretch < δ) :
    Bell δ saved (g (x 0)-g (0, (x 0).2)) (g (x (mon δ))-g (0, (x (mon δ)).2))

namespace Voice

def channel (v w : Voice) (k : K) (y : Deck) : K :=
  v.echo w (twLoc 0 k (aimAt y))

def diff (v w : Voice) (k : K) (y : Deck) : K :=
  channel v w k y - channel v w k (0, y.2)

variable {k : K} {x : K → Deck}

def turned (f : Flight core pitch k x) (t : K) : Zond :=
  undo (f.rotor t) (twLoc 0 k (f.Z t))

lemma turned_price (f : Flight core pitch k x) {t} (ht : t ∈ delta) :
    Price 0 (turned f t) :=
  by simpa only [sub_add_cancel] using!
    ((f.error.price t ht).mono (by price [])).add f.cost

section

variable [TubeTheory]

def frozen (v w : Voice) (f : Flight core pitch k x) (t : K) : K :=
  (v.turn (f.rotor t)).echo (w.turn (f.rotor t)) (turned f 0) -
  (v.turn (f.rotor t)).echo (w.turn (f.rotor t)) f.base

variable [OpticTheory] [InstallTheory]

lemma diff_frozen (v w : Voice) (f : Flight core pitch k x) {t} (ht : t ∈ delta) :
    diff v w k (x t) - frozen v w f t =
      (v.turn (f.rotor t)).echo (w.turn (f.rotor t)) (turned f t) -
      (v.turn (f.rotor t)).echo (w.turn (f.rotor t)) (turned f 0) := by
  have ep : v.channel w k (x t) =
      (v.turn (f.rotor t)).echo (w.turn (f.rotor t)) (turned f t) := by
    rw [turned, turn_echo, cord v w f.cord ht, channel]
  have eq : v.channel w k (0, (x t).2) =
      (v.turn (f.rotor t)).echo (w.turn (f.rotor t)) f.base := by
    rw [← f.fixed t ht, turn_echo, cord v w f.axial ht]
    rfl
  rw [diff, ep, eq, frozen, sub_sub_sub_cancel_right]

variable [ArcTheory] {v w : Voice}

lemma Phrase.frozen_bell (h : Phrase v w) (f : Flight core pitch k x)
    {δ : ℝ} (hd : stretch < δ) :
    Bell δ saved (frozen v w f 0) (frozen v w f (mon δ)) := by
  have g : Ribbon (pitch-core-expense) (fun t => frozen v w f (mon stretch*t)) :=
    ⟨(v.arc_echo w f.spins _).sub (v.arc_echo w f.spins _),
      fun _ _ => (h.turn _).lip (turned_price f zero_mem_delta) f.cost f.error.head⟩
  exact (bell_into (f := frozen v w f) g stretch_pos.le hd).mono (by price [])

theorem Phrase.rhythm (h : Phrase v w) (k : K) : Rhythm k (v.channel w k) where
  outer f _ hd := by
    have d := stretch_pos.trans hd
    have b := f.cord.wall.bell_mon d
    rw [channel, channel, ← cord v w f.cord zero_mem_delta, ← cord v w f.cord (mon_delta d)]
    exact Bell.of_step (h.bound b.left) d.le
      ((h.lip b.right b.left b.step).mono (by linarith))
  inner {x} f δ hd := by
    have d := stretch_pos.trans hd
    have b := h.frozen_bell f hd
    have p := (f.error.bell_mon d).step
    rw [sub_sub_sub_cancel_right] at p
    have e := diff_frozen v w f zero_mem_delta
    rw [sub_self, sub_eq_zero] at e
    change Bell _ _ (diff v w k (x 0)) (diff v w k (x (mon δ)))
    rw [e]
    refine Bell.of_step b.left d.le (Price.sub_trans ?_ b.step)
    rw [diff_frozen v w f (mon_delta d)]
    refine ((h.turn _).lip (turned_price f (mon_delta d)) (turned_price f zero_mem_delta) p).mono ?_
    linarith only [show saved ≤ pitch-core-expense by price []]

theorem cross (hl : Across spread v.q w.q) (hr : Across spread w.q v.q)
    (k : K) : Rhythm k (v.channel w k) := by
  rcases le_total w.U v.U with le|le
  · exact Phrase.rhythm (Or.inr ⟨hl, le⟩) k
  · rw [show v.channel w k = w.channel v k from funext fun _ => echo_comm v w _]
    exact Phrase.rhythm (Or.inr ⟨hr, le⟩) k

end
end Voice

/-! ## Summation over sites -/

variable [Loom]

namespace Chord

def off (f : Site × Site → K) : K :=
  (∫ᶻ i, (∫ᶻ j, f (i, j) ∂siteZ) ∂siteZ) - f (0, 0)

lemma off_sub (f g : Site × Site → K) :
    off f - off g = off (fun i => f i - g i) := by
  simp only [off, integralZ_sub]
  exact sub_sub_sub_comm ..

lemma lift_spike (x : K) : Lifts (fun i : Site => if i = 0 then x else 0) :=
  ⟨fun i => if round i = round (rep (0 : Site)) then rep x else 0,
    fun _ _ _ hx => reads_ite (Site.eq_ev hx (.rep _)) (.rep _) .zero⟩

variable [SiteTheory]

lemma pay {f : Site → K} (hf : Lifts f) {p : ℝ} (c : K)
    (h0 : Price p (f 0 - c)) (h : ∀ i ≠ 0, Price p (f i)) :
    Price (p-Jj) (integralZ siteZ f - c) := by
  rw [← siteZ_spike 0 c, ← integralZ_sub]
  refine price_siteZ (LiftsOn.sub hf (lift_spike c)) ?_
  intro i
  split
  · subst i; exact h0
  · rw [sub_zero]; exact h i ‹_›

lemma price_off {f : Site × Site → K} (hf : Lifts f) {p : ℝ}
    (h : ∀ i j : Site, (i, j) ≠ (0, 0) → Price p (f (i, j))) :
    Price (p-Jj-Jj) (off f) := by
  have l (i : Site) : Lifts (fun j => f (i, j)) :=
    let ⟨g, hg⟩ := hf
    ⟨fun x => g (rep i, x),
      fun _ _ _ hx => hg (mem_univ _) ((Reads.rep i).pair hx)⟩
  refine pay (liftsOn_siteZ (f := fun i j => f (i, j)) hf) _ ?_ ?_
  · exact pay (l 0) _ (by rw [sub_self]; exact Price.zero) (fun j hj => h 0 j (by simp [hj]))
  · intro i hi
    exact price_siteZ (l i) (fun j => h i j (by simp [hi]))

lemma bell {f g : Site × Site → K} (hf : Lifts f) (hg : Lifts g) {p δ : ℝ}
    (h : ∀ i j : Site, (i, j) ≠ (0, 0) → Bell δ p (f (i, j)) (g (i, j))) :
    Bell δ (p-Jj-Jj) (off f) (off g) :=
  ⟨price_off hf (fun i j hij => (h i j hij).left),
    price_off hg (fun i j hij => (h i j hij).right), by
      rw [off_sub, ← add_sub_assoc, ← add_sub_assoc]
      exact price_off (LiftsOn.sub hg hf) (fun i j hij => (h i j hij).step)⟩

lemma harmony {k : K} {f : Deck → Site × Site → K}
    (lifts : ∀ x, Lifts (f x))
    (rhythm : ∀ i j : Site, (i, j) ≠ (0, 0) → Rhythm k (fun x => f x (i, j))) :
    Harmony k (fun x => off (f x)) where
  outer e _ hd := (bell (lifts _) (lifts _)
    (fun i j hij => (rhythm i j hij).outer e hd)).mono (by price [])
  inner e _ hd := by
    rw [off_sub, off_sub]
    exact (bell (LiftsOn.sub (lifts _) (lifts _)) (LiftsOn.sub (lifts _) (lifts _))
      (fun i j hij => (rhythm i j hij).inner e hd)).mono (by price [])

end Chord

/-- Pair matrix. We leave both square root factors explicit. -/
def matrix (q u : Site → K) (a : Site → Rad) (Z : Zond) (ij : Site × Site) : K :=
  (K.sqrt (u ij.1) * K.sqrt (u ij.2)) *
    (optic (inst (q ij.1) (u ij.1) (a ij.1)) (inst (q ij.2) (u ij.2) (a ij.2)) Z).re

variable [SiteTheory] [OpticTheory] [InstallTheory] [ArcTheory] [TubeTheory]

theorem harmony {q u : Site → K} {a : Site → Rad} {w : WallOsc}
    (north : q 0 = 0) (main : Narrow Vv pitch (u 0))
    (ordinary : ∀ {i}, i ≠ 0 → ∃ U ≤ Vv + 2*Jj, Narrow Vv U (u i))
    (span : ∀ {i j}, i ≠ j → Across spread (q i) (q j))
    (card : ∀ i, RadSmall budget (a i))
    (lifts : ∀ Z, Lifts (matrix q u a Z))
    (sum : ∀ Z, (optic w w Z).re =
      ∫ᶻ i, (∫ᶻ j, matrix q u a Z (i, j) ∂siteZ) ∂siteZ) :
    Harmony (u 0) (fun y => glance (u 0) w y - tune (u 0) (a 0) y) := by
  have ex (i) : ∃ U ≤ pitch, (i ≠ 0 → U ≤ Vv + 2*Jj) ∧ Narrow Vv U (u i) := by
    by_cases h : i = 0
    · subst i; exact ⟨_, le_rfl, by simp, main⟩
    obtain ⟨U, e, f⟩ := ordinary h
    exact ⟨U, e.trans (by price []), fun _ => e, f⟩
  choose U size small width using ex
  have eq (y : Deck) : glance (u 0) w y - tune (u 0) (a 0) y =
      Chord.off (matrix q u a (twLoc 0 (u 0) (aimAt y))) := by
    rw [Chord.off, glance, sum]
    congr 1
    rw [tune, strike, matrix, north, KC.smul_re, ← sq, K.sq_sqrt main.pos.le]
  simp_rw [eq]
  refine Chord.harmony (fun _ => lifts _) ?_
  let v (i) : Voice := ⟨q i, u i, a i, U i, width i, card i, size i⟩
  intro i j hij
  change Rhythm _ ((v i).channel (v j) (u 0))
  by_cases e : i = j
  · subst j
    have s := small i (fun e => hij (by rw [e]))
    exact Voice.Phrase.rhythm (.inl ⟨rfl, s⟩) _
  · exact Voice.cross (span e) (span (Ne.symm e)) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro
