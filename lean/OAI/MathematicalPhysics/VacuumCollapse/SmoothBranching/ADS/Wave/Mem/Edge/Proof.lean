module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Density at disruption

At a root (simple crossing or persistent), replace the mixer density
by a pushforward from quadrature densities. This is for nondegenerate
disruption coordinates. We use transverse bandwidth of the tiles
(`Cross`) to remove a mixer cutoff, then full-width costs for the final
estimates.

* The density is explicit (`relief`); the pushforward identity is
exact for all liftable tests. The log pairing in the persistent case
is precisely expressed by traps.
* Fourier transformation recovers the characteristic function, which
vanishes past a transverse band. Thus we can replace the mixer density
with controlled error and no cutoff.

# Kernel estimates on chords

Combine the three logarithmic scrolls and the root calculation.

* Pointwise law with inverse-distance losses, including twice-suppressed
  helicity dependence.
* Sharp angular harmonic estimates: the high-mode edge term at a simple
  crossing; additional suppression at parallel or persistent crossings.
  Also the low-mode cusp law for quiet chords.

This completes the edge kernel calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
@[expose] public section
open scoped RealArith

section

open ZoomCalc Pack Set
open scoped ComplexConjugate

-- For speed in Cartesian domains

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom] {r m n p q : ℝ} {ℓ s : K} {c : Chord}

namespace Tight
variable {A RA : Type} [Prices A] [Reps A RA]
variable {B RB : Type} [Prices B] [Reps B RB]
variable {C RC : Type} [Prices C] [Reps C RC]
variable {D RD : Type} [Prices D] [Reps D RD]

variable {f : A × B → KC}

theorem pull (h : Tight p f) {g : C → A × B} (hl : Lifts g)
    (hi : ∀ x, Price (-p) (g x) → Price (-p) x) :
    Tight p (fun x => f (g x)) :=
  ⟨hl.post h.lifts, fun x hx => hi x (h.support _ hx)⟩

theorem flip (h : Tight p f) : Tight p (fun z : B × A => f (z.2,z.1)) :=
  h.pull (.pair LiftsOn.id.snd LiftsOn.id.fst) (fun _ hx => ⟨hx.2,hx.1⟩)

theorem slice (h : Tight p f) (a : A) : Tight p (fun b => f (a,b)) :=
  h.pull (.pair (.const a) .id) (fun _ hx => hx.2)

theorem left {f : A × (B × C) → KC} (h : Tight p f) :
    Tight p (fun z : (A × B) × C => f (z.1.1,(z.1.2,z.2))) :=
  h.pull (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd LiftsOn.id.snd))
    (fun _ hx => ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩)

variable [AddCommGroup B] [Module K B] [Arcs B] [Cart B]
variable [AddCommGroup RB] [Module ℝ RB] [RepsCart B RB]
variable [IntegrationTheory] [GenericTheory]

theorem reduce (h : Tight p f) : Tight p (fun a => ∫ᶻ b, f (a,b)) where
  lifts := lifts_vol (h.lifts.restrict _) (fun _ _ _ h' => (h.support _ h').2)
  support a hn := by
    by_contra hx
    exact hn ((integralZ_congr (fun b _ => by
      show f (a,b) = 0
      by_contra he
      exact hx (h.support _ he).1)).trans (integralZ_zero _))

variable [AddCommGroup A] [Module K A] [Arcs A] [Cart A]
variable [AddCommGroup RA] [Module ℝ RA] [RepsCart A RA]

theorem swap (h : Tight p f) : ∫ᶻ a, ∫ᶻ b, f (a,b) = ∫ᶻ b, ∫ᶻ a, f (a,b) := by
  refine integralZ_swap (h.lifts.restrict _) ?_
  rw [volumeZ_set, volumeZ_set, univ_prod_univ]
  exact (show BoundSupportZ f from ⟨_, h.support⟩).hasCompactSupport

variable [AddCommGroup C] [Module K C] [Arcs C] [Cart C]
variable [AddCommGroup RC] [Module ℝ RC] [RepsCart C RC]
variable [AddCommGroup D] [Module K D] [Arcs D] [Cart D]
variable [AddCommGroup RD] [Module ℝ RD] [RepsCart D RD]

variable {g : (A × B) × (C × D) → KC}

theorem split22 (h : Tight p g) :
    ∫ᶻ x, ∫ᶻ y, g (x,y) = ∫ᶻ a, ∫ᶻ b, ∫ᶻ c, ∫ᶻ d, g ((a,b),(c,d)) :=
  (volumeZ_prod h.reduce.integrable).trans (integralZ_congr (fun a _ =>
    integralZ_congr (fun b _ => volumeZ_prod (h.slice (a,b)).integrable)))

theorem rev22 (h : Tight p g) :
    ∫ᶻ x, ∫ᶻ y, g (x,y) = ∫ᶻ c, ∫ᶻ d, ∫ᶻ a, ∫ᶻ b, g ((a,b),(c,d)) :=
  h.swap.trans h.flip.split22

variable [Mem.PolarTheory] {ψ : A × Y → KC}

omit [IntegrationTheory] [GenericTheory] [AddCommGroup A] [Module K A] [Arcs A] [Cart A]
  [AddCommGroup RA] [Module ℝ RA] [RepsCart A RA] in
theorem reduceLog (h : Tight p ψ) : Tight p (fun a => logPair (fun y => ψ (a,y))) where
  lifts := liftsOn_logPair (h.lifts.restrict _) (fun _ _ _ hn => (h.support _ hn).2)
  support a hn := by
    by_contra hx
    have e : (fun y => ψ (a,y)) = 0 :=
      funext (fun _ => by_contra fun hh => hx (h.support _ hh).1)
    rw [e, logPair_zero] at hn
    exact hn rfl

omit [GenericTheory] in
theorem logSwap (h : Tight p ψ) :
    ∫ᶻ a, logPair (fun y => ψ (a,y)) = logPair (fun y => ∫ᶻ a, ψ (a,y)) := by
  refine integralZ_logPair (h.lifts.restrict _) ?_
  rw [volumeZ_set, univ_prod_univ]
  exact (show BoundSupportZ ψ from ⟨_, h.support⟩).hasCompactSupport

end Tight

/-! ## Nondegenerate quadratures -/

namespace Dyad

structure Mark (m n : ℝ) (d : Dyad) (a b : K) : Prop extends Good d m n, Cross d m where
  scale : 0 ≤ m
  width : 8*m ≤ n
  upper : Price (-(2*m)) (a,b)
  lower : Low (2*m) (a,b)

def point (d : Dyad) (a b : K) (t : K) (z : Y) : KC :=
  qDens a b (fun y => d.u (t,y)) (fun y => d.v (t,y)) z

namespace Mark
variable [QuadTheory] {d : Dyad} {a b : K} (h : Mark m n d a b)
include h

theorem band (t : K) : Band (m + 2*m) (d.point a b t) :=
  band_qDens (h.cross_u t) (h.cross_v t) h.scale h.upper h.lower

theorem tight : Tight n (fun z : K × Y => d.point a b z.1 z.2) where
  lifts := by
    have l := liftsOn_qDens (.const a) (.const b)
      (u := Function.curry d.u) (v := Function.curry d.v)
      (h.band_u.lifts.restrict (univ ×ˢ univ)) (h.band_v.lifts.restrict _)
      (fun t _ => h.cross_u t) (fun t _ => h.cross_v t) (fun _ _ => h.lower.ne_zero)
    rw [univ_prod_univ] at l
    exact l
  support z hn := by
    refine ⟨?_, ((h.band _).support _ hn).mono (by rarith [h.scale,h.width])⟩
    by_contra hp
    have e : (fun y => d.u (z.1,y)) = 0 :=
      funext (fun y => by_contra fun hh => hp (h.band_u.support _ hh).1)
    apply hn
    rw [point, e, ← qDensLinear_apply, map_zero]
    rfl

theorem moment (k : K) (v : Y) :
    d.moment a b k v = ∫ᶻ t, KC.phase (k*t) *
      ∫ᶻ z, KC.phase (pairZ v z) * d.point a b t z := by
  refine integralZ_congr (fun t _ => congrArg (_ * ·) ?_)
  exact (integralZ_mul_qDens (h.cross_u t).softZ (h.cross_v t).softZ
    ((LiftsOn.const v).pairZ .id).phase h.lower.ne_zero).symm

theorem support [FourierTheory] (k : K) (v : Y) (hn : d.moment a b k v ≠ 0) :
    Price (-(m + 2*m)) v := by
  by_contra hp
  apply hn
  rw [h.moment]
  refine Eq.trans (integralZ_congr (fun t _ => ?_)) (integralZ_zero _)
  refine mul_eq_zero_of_right _ ?_
  have e : fourierZ (d.point a b t) (-v) = 0 :=
    by_contra (fun hh => hp (by simpa only [neg_neg] using
      ((h.band t).fourierZ.support _ hh).neg))
  rw [fourierZ_apply] at e
  simp only [pairZ_neg_left, neg_neg, smul_eq_mul] at e
  exact (smul_eq_zero.mp e).resolve_left (ExactPrice.fourierScale Y).ne_zero

end Mark
end Dyad

namespace Chord

structure Impact (m n : ℝ) (c : Chord) : Prop where
  x : Dyad.Mark m n c.x c.posX c.freqX
  y : Dyad.Mark m n c.y c.posY c.freqY
  slope : Price 0 c.slope

def turn (a : K) (y : Y) : Y := arr2 (a * y 0) (y 1)
def turnsX (c : Chord) : Y → Y := turn c.x.p.L.σ
def turnsY (c : Chord) : Y → Y := turn (-c.y.p.L.σ)

theorem sq_sign {L : Line} (h : L.Valid) : L.σ^2 = 1 := by
  rw [Line.σ, div_pow, sq_abs, div_self (pow_ne_zero _ h.radius.ne_zero)]

theorem orth_turn {a : K} (ha : a^2 = 1) : KOrth (turn a) := by
  intro z w
  rw [pairZ_y, pairZ_y]
  congr 1
  change a*_*(a*_) = _
  linear_combination z 0 * w 0 * ha

theorem turn_turn {a : K} (ha : a^2 = 1) (y : Y) : turn a (turn a y) = y := by
  funext i; fin_cases i
  · change a*(a*y 0) = y 0
    rw [← mul_assoc, ← sq, ha, one_mul]
  · rfl

variable (c : Chord)

def rise (d : K × K) : K := c.slope/2 * (d.1-d.2)

def forward (d : K × K) (z w : Y) : Y :=
  pole (c.rise d) + c.turnsX z + c.turnsY w

def back (d : K × K) (z y : Y) : Y :=
  c.turnsY (y - (pole (c.rise d) + c.turnsX z))

def couple (d : K × K) (z w : Y) : KC :=
  c.x.point c.posX c.freqX d.1 z * c.y.point c.posY c.freqY d.2 w

def spiral (d : K × K) (y z : Y) : KC :=
  c.couple d z (c.back d z y)

/-- Disruption density. -/
def relief (y : Y) : KC :=
  c.wt • ∫ᶻ d, ∫ᶻ z, c.spiral d y z

theorem forward_eq (d : K × K) (z w : Y) :
    c.forward d z w = arr2 (c.rise d + c.hor z w) (z 1 + w 1) := by
  funext i; fin_cases i
  · change c.rise d * 1 + _ * z 0 + -_ * w 0 = _ + (_ * z 0 - _ * w 0)
    ring
  · change _ * 0 + z 1 + w 1 = z 1 + w 1
    rw [mul_zero, zero_add]

theorem ar0 (x y : K) : arr2 x y 0 = x := rfl
theorem ar1 (x y : K) : arr2 x y 1 = y := rfl

theorem forward_pair (v : Y) (d : K × K) (z w : Y) :
    pairZ v (c.forward d z w) =
      v 0 * c.slope / 2 * d.1 + -(v 0 * c.slope / 2) * d.2 +
        pairZ (c.turnsX v) z + pairZ (c.turnsY v) w := by
  rw [forward_eq, pairZ_y, pairZ_y, pairZ_y]
  simp only [turnsX, turnsY, turn, hor, rise, ar0, ar1]
  ring

namespace Impact

variable {c} (h : Impact m n c)
include h

theorem orthX : KOrth c.turnsX := orth_turn (sq_sign h.x.mild.valid)
theorem orthY : KOrth c.turnsY := orth_turn ((neg_sq _).trans (sq_sign h.y.mild.valid))

theorem forward_back (d : K × K) (z y : Y) :
    c.forward d z (c.back d z y) = y := by
  rw [forward, back, turnsY, turn_turn ((neg_sq _).trans (sq_sign h.y.mild.valid)),
    add_sub_cancel]

theorem forward_price {d : K × K} (hd : Price p d)
    {z w : Y} (hz : Price p z) (hw : Price p w) : Price p (c.forward d z w) := by
  refine (Price.add ?_ (h.orthX.price_iff.mpr hz)).add (h.orthY.price_iff.mpr hw)
  rw [← price_knorm_iff, pole_norm]
  exact ((h.slope.div lowTwo).mul (hd.1.sub hd.2)).abs.mono (by rarith)

section
variable {A R : Type} [Reps A R] {d : A → K × K} {z w : A → Y}

theorem headL (ld : Lifts d) (lz : Lifts z) :
    Lifts (fun x => pole (c.rise (d x)) + c.turnsX (z x)) :=
  (((LiftsOn.const _).mul (ld.fst.sub ld.snd)).smul (.const _)).add
    (lz.linear h.orthX.equiv.toLinearMap)

theorem forwardL (ld : Lifts d) (lz : Lifts z) (lw : Lifts w) :
    Lifts (fun x => c.forward (d x) (z x) (w x)) :=
  (h.headL ld lz).add (lw.linear h.orthY.equiv.toLinearMap)

end

variable [QuadTheory]

theorem coupleT :
    Tight n (fun x : (K × K) × Y × Y => c.couple x.1 x.2.1 x.2.2) where
  lifts := ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd.fst).post h.x.tight.lifts).mul
    ((LiftsOn.id.fst.snd.pair LiftsOn.id.snd.snd).post h.y.tight.lifts)
  support x hn :=
    let h1 := h.x.tight.support (x.1.1,x.2.1) (left_ne_zero_of_mul hn)
    let h2 := h.y.tight.support (x.1.2,x.2.2) (right_ne_zero_of_mul hn)
    ⟨⟨h1.1,h2.1⟩,h1.2,h2.2⟩

theorem spiralT :
    Tight n (fun x : (K × K) × Y × Y => c.spiral x.1 x.2.1 x.2.2) := by
  refine h.coupleT.pull
    (g := fun x : (K × K) × Y × Y => (x.1,x.2.2,c.back x.1 x.2.2 x.2.1)) ?_ ?_
  · exact LiftsOn.id.fst.pair (LiftsOn.id.snd.snd.pair
      ((LiftsOn.id.snd.fst.sub (h.headL LiftsOn.id.fst LiftsOn.id.snd.snd)).linear
        h.orthY.equiv.toLinearMap))
  · intro x hx
    have e := h.forward_price hx.1 hx.2.1 hx.2.2
    rw [h.forward_back] at e
    exact ⟨hx.1,e,hx.2.1⟩

variable [IntegrationTheory] [GenericTheory]

theorem reliefT : Tight n c.relief :=
  h.spiralT.left.reduce.flip.reduce.smul (.const _)

open ZoomCalc.Characteristic
variable {g : Y → KC}

omit [IntegrationTheory] [GenericTheory] in
theorem testT (gl : Lifts g) :
    Tight n (fun x : (K × K) × Y × Y =>
      g (c.forward x.1 x.2.1 x.2.2) * c.couple x.1 x.2.1 x.2.2) :=
  h.coupleT.mul ((h.forwardL LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd).post gl)

variable [LinChangeTheory]

omit [QuadTheory] [GenericTheory] in
theorem back_int (t : Tight p g) (d : K × K) (z : Y) :
    ∫ᶻ y, g (c.back d z y) = ∫ᶻ w, g w :=
  let h' : Tight p (fun w => g (c.turnsY w)) :=
    ⟨(LiftsOn.id.linear h.orthY.equiv.toLinearMap).post t.lifts,
     fun _ hn => h.orthY.price_iff.mp (t.support _ hn)⟩
  by
    simp only [back, sub_eq_add_neg]
    exact (volumeZ_translate _ h'.integrable).trans (h.orthY.integralZ_comp t.integrable)

theorem test (gl : Lifts g) :
    ∫ᶻ y, g y * c.relief y = c.wt • ∫ᶻ d, ∫ᶻ z : Y × Y,
      g (c.forward d z.1 z.2) * c.couple d z.1 z.2 := by
  have t := h.spiralT.mul (LiftsOn.id.snd.fst.post gl)
  simp only [relief, mul_smul_comm, integralZ_smul, ← integral_cmul]
  refine congrArg (_ • ·) (t.left.reduce.swap.symm.trans ?_)
  refine integralZ_congr (fun d _ =>
    (t.slice d).swap.trans (Eq.trans ?_ (volumeZ_prod ((h.testT gl).slice d).integrable).symm))
  refine integralZ_congr (fun z _ => Eq.trans ?_ (h.back_int (((h.testT gl).slice d).slice z)
    d z))
  refine integralZ_congr (fun y _ => ?_)
  rw [spiral, h.forward_back]

theorem relief_cf (v : Y) : cf c.relief v = c.disruptCF v := by
  have gl : Lifts (ph v) := ((LiftsOn.const _).pairZ .id).phase
  have e := (h.testT gl).split22
  change (∫ᶻ y, c.relief y * ph v y) = _
  simp only [mul_comm _ (ph v _)]
  rw [h.test gl, e, disruptCF, h.x.moment, h.y.moment]
  simp only [ph, forward_pair, KC.phase_add, couple]
  congr 1
  rw [← integral_mulc]
  refine integralZ_congr (fun a _ => ?_)
  rw [← integral_cmul]
  refine integralZ_congr (fun b _ => ?_)
  rw [mul_mul_mul_comm, ← integral_mulc, ← integral_cmul]
  refine integralZ_congr (fun z _ => ?_)
  rw [← integral_cmul, ← integral_cmul]
  refine integralZ_congr (fun w _ => ?_)
  rw [mul_assoc (_ * _) (KC.phase (pairZ _ z)), mul_assoc (_ * _)]
  exact congrArg (_ * ·) (mul_mul_mul_comm ..)

theorem probe (gl : Lifts g) (f : K → K → KC) (k : K)
    (hg : ∀ d x y, g (arr2 (c.rise d + x) y) =
      KC.phase (k*d.1) * KC.phase (-k*d.2) * f x y) :
    ∫ᶻ y, g y * c.relief y = c.probe k f := by
  rw [h.test gl, (h.testT gl).rev22, Chord.probe]
  refine congrArg (_ • ·) (integralZ_congr (fun z _ => integralZ_congr (fun w _ => ?_)))
  rw [mul_assoc, Dyad.traceDensity, Dyad.traceDensity, ← integral_mulc, ← integral_cmul]
  refine integralZ_congr (fun a _ => ?_)
  rw [← integral_cmul, ← integral_cmul]
  refine integralZ_congr (fun b _ => ?_)
  rw [forward_eq, hg, couple, Dyad.point, Dyad.point]
  rw [mul_comm _ (f _ _), mul_assoc, mul_mul_mul_comm (KC.phase _) (KC.phase _)]

omit [IntegrationTheory] [GenericTheory] [LinChangeTheory] in
theorem disrupt_support [FourierTheory] (v : Y) (hn : c.disruptCF v ≠ 0) :
    Price (-(m + 2*m)) v := by
  apply h.orthX.price_iff.mp
  exact h.x.support _ _ (left_ne_zero_of_mul (right_ne_zero_of_smul hn))

variable [ElemTheory] [FourierTheory]

theorem disrupt_band : Band n c.disruptCF := by
  have e : c.disruptCF = cf c.relief := (funext h.relief_cf).symm
  rw [e]
  refine band_cf_push h.reliefT.lifts ⟨_,h.reliefT.support⟩ .id
    (fun v hn => (h.disrupt_support v ?_).mono (by rarith [h.x.scale,h.x.width]))
    h.reliefT.support
  rw [e]; exact hn

theorem relief_density : c.relief = density c.disruptCF := by
  have hd := h.disrupt_band
  exact fourierZ_inj h.reliefT.lifts ⟨_,h.reliefT.support⟩
    (band_density hd).lifts (band_density hd).boundSupportZ (funext fun v => by
      rw [fourier_eq_cf, fourier_eq_cf, cf_density hd.softZ, h.relief_cf])

end Impact

/-! ## Persistent disruption: log against the density -/

namespace Opp

variable {c} (ho : c.Opp)
include ho

theorem slope_zero : c.slope = 0 := by
  rw [slope, ho.1, ho.2]; ring

theorem sep_zero : c.sep = 0 := by
  rw [sep, Bowl.sep, ho.1, ho.2]; ring

theorem radius : c.y.p.L.β = -c.x.p.L.β :=
  (neg_neg _).symm.trans (congrArg Neg.neg ho.2.symm)

theorem sign : -c.y.p.L.σ = c.x.p.L.σ := by
  simp [Line.σ, ho.radius, neg_div]

theorem back_eq (h : Impact m n c) (d : K × K) (y z : Y) :
    c.back d z (c.turnsX y) = y - z := by
  have e : c.turnsY = c.turnsX := by rw [turnsY, turnsX, ho.sign]
  have t : ∀ y, c.turnsX (c.turnsX y) = y := turn_turn (sq_sign h.x.mild.valid)
  rw [back, rise, ho.slope_zero, zero_div, zero_mul, pole_zero, zero_add, e]
  have sub (x y : Y) : c.turnsX (x-y) = c.turnsX x - c.turnsX y :=
    map_sub h.orthX.equiv x y
  rw [sub, t, t]

end Opp

namespace Impact

variable {c} (h : Impact m n c)
variable [QuadTheory]
include h

theorem trap_eq (ho : c.Opp) (t u : K) :
    kip2 (c.x.std c.x.v t)
      (logTrap c.x.width c.y.width (c.x.bowl.sign * c.θ/2)
        (c.y.std c.y.u u) (c.y.std c.y.v u) (c.x.std c.x.u t)) =
    c.ff • ∫ᶻ z, c.x.point c.posX c.freqX t z *
      logPotential (fun w => c.y.point c.posY c.freqY u (-w)) z := by
  rw [mul_div_assoc]
  refine (kip2_logTrap_std (a := c.x.bowl) (b := c.y.bowl) (ψ := t) (φ := u)
    (u := Function.curry c.x.u) (z := Function.curry c.x.v)
    (w := Function.curry c.y.u) (v := Function.curry c.y.v)
    (h.x.cross_u t).softZ (h.x.cross_v t).softZ
    (h.y.cross_u u).softZ (h.y.cross_v u).softZ ho h.x.mild.valid.radius.ne_zero
    h.x.mild.freq.pos h.y.mild.freq.pos _).trans ?_
  have e : (fun w => c.y.point c.posY c.freqY u (-w)) =
      c.y.point (-c.posY) (-c.freqY) u :=
    funext fun _ => (qDens_neg (h.y.cross_u u).softZ (h.y.cross_v u).softZ
      h.y.lower.ne_zero _).symm
  rw [e]
  simp only [posX, posY, ho.slope_zero, ho.radius, zero_div, sub_zero, neg_mul, neg_neg,
    neg_div]
  rfl

variable [IntegrationTheory] [GenericTheory] [Mem.PolarTheory]

theorem log_relief (ho : c.Opp) :
    logPair c.relief = (1 - K.cos c.θ) • c.centerTrap := by
  have t := h.spiralT.left.reduce
  unfold centerTrap
  refine (logPair_smul c.wt _).trans ?_
  rw [← t.logSwap, volumeZ_prod t.reduceLog.integrable]
  simp only [← integralZ_smul]
  refine integralZ_congr fun a _ => integralZ_congr fun b _ => ?_
  rw [h.trap_eq ho, smul_smul, mul_comm _ c.ff]
  have i : Tight n (fun w => c.y.point c.posY c.freqY b (-w)) :=
    ⟨LiftsOn.id.neg.post (h.y.tight.slice b).lifts, fun w hn => by
      simpa only [neg_neg] using ((h.y.tight.slice b).support (-w) hn).neg⟩
  refine congrArg (c.wt • ·) ?_
  rw [integralZ_mul_logPotential (h.x.tight.slice a).integrable i.integrable,
    ← logPair_orth (t.slice (a,b)).integrable h.orthX]
  simp only [spiral, ho.back_eq h, couple, neg_sub]

end Impact
end Chord

/-! ## Geometry for nondegeneracy -/

namespace Chord

theorem Good.slope (hc : c.Good m n) : Price 0 c.slope := by
  have a := hc.x.mild.valid.radius.price.add hc.y.mild.valid.radius.price
  have b := hc.x.mild.valid.time.sub hc.y.mild.valid.time
  exact ((a.mul (.cos _)).add (b.mul (.sin _))).mono (by rarith)

theorem Good.impact (hc : c.Good m n) (h : EdgePitch r m n ℓ s) (hb : c.Cross m)
    (hs : c.Opp ∨ Low m (K.sin (c.θ/2))) : Impact m n c := by
  have rx := hc.x.mild.valid.radius
  have ry := hc.y.mild.valid.radius
  have sl := hc.slope.div lowTwo
  have C := Price.cos (c.θ/2)
  have S := Price.sin (c.θ/2)
  rw [sub_zero] at sl
  have low : Low (2*m) (c.posX,c.freqX) ∧ Low (2*m) (c.posY,c.freqY) := by
    by_cases si : High m (K.sin (c.θ/2))
    · have co : Low m (K.cos (c.θ/2)) := by
        intro e
        apply (ExactPrice.one (A := K)).low
        rw [← K.sin_sq_add_cos_sq (c.θ/2), sq, sq]
        exact ((si.mul si).add (e.mul e)).mono (by epay h)
      have ho := hs.resolve_right (fun hn => hn si)
      simp only [posX, posY, ho.slope_zero, zero_div, sub_zero]
      exact ⟨fun e => (rx.low.mul co) (e.fst.mono (by epay h)),
        fun e => (ry.low.mul co) (e.fst.mono (by epay h))⟩
    · exact ⟨fun e => (Low.div si hc.fx.price hc.fx.pos.ne').neg (e.snd.mono (by rarith)),
        fun e => (Low.div si hc.fy.price hc.fy.pos.ne') (e.snd.mono (by rarith))⟩
  refine ⟨⟨hc.x, hb.1,h.nonneg,by epay h,⟨?_,?_⟩,low.1⟩,
    ⟨hc.y,hb.2,h.nonneg,by epay h,⟨?_,?_⟩,low.2⟩,hc.slope⟩
  · exact (((rx.price.mul C).mono (by rarith)).sub sl).mono (by epay h)
  · exact (S.div hc.fx.low).neg.mono (by epay h)
  · exact (((ry.price.mul C).mono (by rarith)).sub sl).mono (by epay h)
  · exact (S.div hc.fy.low).mono (by epay h)

variable [CLogTheory]

theorem root_sin (c : Chord) :
    K.sin (c.root/2) * c.span = c.x.p.L.τ - c.y.p.L.τ :=
  (Bowl.root_spec c.x.bowl c.y.bowl).2.2

theorem root_cos (c : Chord) :
    K.cos (c.root/2) * c.span = c.x.p.L.β + c.y.p.L.β :=
  (Bowl.root_spec c.x.bowl c.y.bowl).2.1

theorem set_sep (c : Chord) (t : K) :
    (c.set t).sep = c.span * K.sin ((t-c.root)/2) := by
  rw [sep, Bowl.sep_eq, angle_set]; rfl

theorem set_root (c : Chord) : (c.set c.root).sep = 0 := by
  simp [set_sep]

theorem slope_root (c : Chord) : (c.set c.root).slope = c.span := by
  rw [slope, angle_set]
  change (c.x.p.L.β + c.y.p.L.β)*_ + (c.x.p.L.τ - c.y.p.L.τ)*_ = _
  simp only [← root_cos, ← root_sin]
  linear_combination c.span * K.sin_sq_add_cos_sq (c.root/2)

theorem Good.span (hc : c.Good m n) : Price 0 c.span :=
  c.slope_root ▸ (hc.on_set c.root).slope

theorem span_low (hs : Low m (c.x.p.L.τ - c.y.p.L.τ)) : Low m c.span := by
  intro hn
  apply hs; rw [← root_sin]
  exact ((Price.sin _).mul_high hn).mono (by rarith)

theorem Good.crossing (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
    (hb : c.Cross m) (hs : Low m (c.x.p.L.τ - c.y.p.L.τ)) :
    Impact m n (c.set c.root) := by
  refine (hc.on_set _).impact h ⟨⟨hb.1.cross_u,hb.1.cross_v⟩,hb.2⟩ (Or.inr ?_)
  rw [angle_set]
  intro hn
  apply hs; rw [← root_sin, mul_comm]
  exact (hc.span.mul_high hn).mono (by rarith)

end Chord

/-! ## Relief replaces mixer at a root -/

open ZoomCalc.Characteristic

variable [QuadTheory] [IntegrationTheory] [GenericTheory] [LinChangeTheory]

namespace Chord

theorem edge_eq [CLogTheory] (i : Impact m n (c.set c.root))
    (hl : 0 < ℓ) (hs : 0 < c.span) (k : K) :
    c.edge ℓ k = -(KC.phase (-(k*c.root)) *
      (fare k • ∫ᶻ y, crest (2*ℓ/c.span) k y * (c.set c.root).relief y)) := by
  rw [fare, neg_smul, mul_neg, neg_neg, mul_smul_comm, edge]
  congr 2
  symm
  apply i.probe (crest_lifts _ _)
  intro d x y
  rw [crest_formula (by positivity), ar0, ar1, mul_smul_comm, ← KC.phase_add,
    ← KC.phase_add, rise, c.slope_root]
  congr 2
  have e : k * (2*ℓ/c.span) * (c.span/2) = ℓ*k := by
    rw [mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hs.ne',
      mul_div_cancel_left₀ _ two_ne_zero, mul_comm]
  rw [mul_add, ← mul_assoc _ (c.span/2), e, mul_sub, sub_eq_add_neg, neg_mul]

theorem cusp_eq (i : Impact m n (c.set c.root))
    (hv : 0 ≤ 2*ℓ/c.span) (k : K) :
    c.cusp ℓ k = -(KC.phase (-(k*c.root)) *
      ∫ᶻ y, foldLine (2*ℓ/c.span) y * (c.set c.root).relief y) := by
  rw [cusp, neg_smul, ← mul_smul_comm]
  congr 2
  have e := i.probe (g := fun y => KC.ofK |y 1|) ?_ (fun _ y => KC.ofK |y|) 0
    (fun d x y => by simp)
  rw [← e, ← integralZ_smul]
  refine integralZ_congr fun y _ => ?_
  rw [fold_formula hv, show 2*ℓ/c.span/2 = ℓ/c.span by ring, KC.ofK_mul,
    mul_assoc, KC.smul_def]
  exact (LiftsOn.id.apply 1).abs.ofK

end Chord

namespace Ledger

variable [ElemTheory] [FourierTheory]
variable {M : Chord → Y → KC} (g : Ledger r m n ℓ s M)
variable (hc : c.Good m n) (he : c.Matched)
include g hc he

theorem relief_price (i : Chord.Impact m n c) (hr : c.sep = 0) :
    Tight (10^18*n) (mixerCloud M c - c.relief) ∧
    Price (r-10^18*n) (mixerCloud M c - c.relief) := by
  refine ⟨(Tight.band (g.mixer.band hc)).sub (i.reliefT.mono (by epay g.pitch)), ?_⟩
  have le : n ≤ 10^16*n := by epay g.pitch
  rw [i.relief_density, mixerCloud, ← density_sub]
  refine (rate_density (p := r-10^16*n)
    ((g.core.band hc).sub (i.disrupt_band.mono le le)) ?_).mono (by epay g.pitch)
  intro v
  obtain ⟨e,h,hy⟩ := g.core.root hc he hr v
  dsimp only
  by_cases hn : c.disruptCF v = 0
  · rw [hn]; rwa [hn, smul_zero] at hy
  · rwa [h ((i.disrupt_support v hn).mono (by epay g.pitch)), one_smul] at hy

theorem relief_test (i : Chord.Impact m n c) (hr : c.sep = 0)
    {f : Y → KC} (fl : Lifts f) (fp : ∀ y, Price (-(10^18*n)) y → Price p (f y)) :
    Price (p+r-10^19*n)
      ((∫ᶻ y, f y * mixerCloud M c y) - ∫ᶻ y, f y * c.relief y) := by
  obtain ⟨t,h⟩ := g.relief_price hc he i hr
  simp only [← integralZ_sub, ← mul_sub]
  exact ((t.mul fl).priceY (fun y hy => (fp y hy).mul (h y))).mono (by epay g.pitch)

theorem persistent [Mem.PolarTheory] (hb : c.Cross m) (ho : c.Opp) :
    Price (r-10^19*n)
      (c.bend ℓ M - (K.log ℓ • c.detMass ℓ + (1-K.cos c.θ) • c.centerTrap)) := by
  have i := hc.impact g.pitch hb (Or.inl ho)
  obtain ⟨t,h⟩ := g.relief_price hc he i ho.sep_zero
  rw [← i.log_relief ho, Chord.bend, ho.sep_zero, scroll_zero, g.mixer.mass hc,
    add_sub_add_left_eq_sub, ← logPair_sub]
  exact (price_logPair t.lifts t.support h).mono (by epay g.pitch)

end Ledger
end

section

open ZoomCalc Pack Edge.Slot ZoomCalc.Characteristic
open scoped ComplexConjugate

variable [Zoom] {r m n p q : ℝ} {ℓ s : K} {c : Chord} {M : Chord → Y → KC}

/-! ## Pointwise law -/

theorem Dyad.Good.stdMass [QuadTheory] [IntegrationTheory]
    {d : Dyad} (hd : d.Good m n) : d.stdMass = d.p.f • d.mass := by
  have fp := hd.mild.freq.pos
  have D (t : K) : 0 < d.bowl.D t :=
    K.sqrt_pos.mpr (mul_pos (abs_pos.mpr hd.mild.valid.radius.ne_zero) fp)
  have e : d.mass = ∫ᶻ t, kip2 (fun y => d.v (t,y)) (fun y => d.u (t,y)) := by
    simp only [Dyad.mass, kip2, kip_kc]
    exact volumeZ_prod ((Tight.band hd.band_u).mul hd.band_v.lifts.conj).integrable
  rw [e, ← integralZ_smul]
  refine integralZ_congr (fun t _ => ?_)
  have s (f : Y → KC) :
      K.sqrt (d.bowl.f t) • f = KC.ofK (K.sqrt d.p.f) • f := by
    funext y; exact KC.smul_def _ _
  rw [Dyad.std, Dyad.std, Bowl.std, Bowl.std, s, s, kip2_smul_left, kip2_smul_right,
    KC.conj_ofK, ← mul_assoc, ← KC.ofK_mul, ← sq, K.sq_sqrt fp.le,
    kip2_qDil (hd.band_v.softZ.fix_fst t) (hd.band_u.softZ.fix_fst t) (D t).ne',
    KC.smul_def]

def Close (q : ℝ) (W : K) (x y : KC) : Prop := Price q (W⁻¹ • (x-y))

namespace Close

variable {W : K} {x y x' y' : KC}

theorem sub (h : Close q W x y) (h' : Close q W x' y') :
    Close q W (x-x') (y-y') := by
  rw [Close, sub_sub_sub_comm, smul_sub]; exact Price.sub h h'

theorem trans (h : Close q W x y) (h' : Close q W y x') :
    Close q W x x' := by
  rw [Close, ← sub_add_sub_cancel x y x', smul_add]; exact Price.add h h'

theorem smul (h : Close q W x y) {a : K} (ha : Price 0 a) :
    Close q W (a • x) (a • y) := by
  rw [Close, ← smul_sub, smul_comm W⁻¹]
  exact (ha.smul h).mono (zero_add _).ge

theorem of_scaled {u : K} (hu : 0 < u) (hw : u⁻¹ ≤ W)
    (hp : Price q (u • (x-y))) : Close q W x y := by
  have w := (inv_pos.mpr hu).trans_le hw
  have e : Price 0 (W⁻¹ / u) :=
    Price.one.of_le (by positivity) ((div_le_one hu).mpr ((inv_le_comm₀ w hu).mpr hw))
  have h := e.smul hp
  rwa [zero_add, smul_smul, div_mul_cancel₀ _ hu.ne'] at h

theorem of_price (hw : 1 ≤ W) (hp : Price q (x-y)) : Close q W x y :=
  of_scaled one_pos (by rwa [inv_one]) (by rwa [one_smul])

end Close

lemma fee_pos (hl : 0 < ℓ) (a : K) : 0 < ℓ+|a| :=
  add_pos_of_pos_of_nonneg hl (abs_nonneg _)

lemma fee_nonneg (hl : 0 < ℓ) (a : K) : 0 ≤ (ℓ+|a|)⁻¹ :=
  (inv_pos.mpr (fee_pos hl a)).le

lemma fees (hl : 0 < ℓ) (a : K) {b : K} (hb : 0 ≤ b) :
    1 ≤ 1 + (ℓ+|a|)⁻¹ + b ∧
    (ℓ+|a|)⁻¹ ≤ 1 + (ℓ+|a|)⁻¹ + b ∧
    b ≤ 1 + (ℓ+|a|)⁻¹ + b :=
  ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_right (fee_nonneg hl a)) hb,
   le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) hb,
   le_add_of_nonneg_left (add_nonneg zero_le_one (fee_nonneg hl a))⟩

namespace Chord

theorem flatW (c : Chord) (hl : 0 < ℓ) :
    1 ≤ c.flatWeight ℓ ∧
    (ℓ+|K.sin (c.θ/2)|)⁻¹ ≤ c.flatWeight ℓ ∧
    (¬ c.Opp → (ℓ+|c.sep|)⁻¹ ≤ c.flatWeight ℓ) := by
  rw [flatWeight]
  split
  · rename_i ho
    obtain ⟨a,b,_⟩ := fees hl (K.sin (c.θ/2)) le_rfl
    exact ⟨a,b, fun h => (h ho).elim⟩
  · obtain ⟨a,b,d⟩ := fees hl (K.sin (c.θ/2)) (fee_nonneg hl c.sep)
    exact ⟨a,b,fun _ => d⟩

def stake (c : Chord) : KC := (1-K.cos c.θ) • (c.x.stdMass * c.y.stdMass)

end Chord

namespace Ledger

section

variable [QuadTheory] [IntegrationTheory]
  (g : Ledger r m n ℓ s M) (hc : c.Good m n) (he : c.Matched) {W : K}
include g hc he

theorem stake (hw : 1 ≤ W) : Close (r-10^29*n) W (c.detMass ℓ) c.stake := by
  rw [Chord.stake, hc.x.stdMass, hc.y.stdMass, smul_mul_assoc, mul_smul_comm,
    smul_smul c.x.p.f, smul_smul, mul_comm (1-_)]
  exact .of_price hw ((g.lead hc he).mono (by epay g.pitch))

variable [CLogTheory] [Mem.PolarTheory]

theorem page (hw : 1 ≤ W) (i : Slot) (z : K) (e : i.focus c.θ = 2*z)
    (hz : (ℓ+|z|)⁻¹ ≤ W) :
    Close (r-10^29*n) W (c.page ℓ i) (clipL (ℓ^10) (i.focus c.θ) • c.stake) := by
  have hl := g.pitch.pos
  refine Close.trans (Close.of_scaled ?_ ?_ (((g.slot i).center g.pitch hc (i.focus c.θ)).mono
    (by epay g.pitch))) ((g.stake hc he hw).smul (price_clipL _ _))
  · exact fee_pos hl _
  · rw [e]
    refine le_trans ((inv_le_inv₀ (fee_pos hl _) (fee_pos hl _)).mpr ?_) hz
    rw [abs_mul, abs_of_pos (show (0:K)<2 by norm_num), two_mul]
    exact add_le_add le_rfl (le_add_of_nonneg_right (abs_nonneg _))

theorem through_error :
    Close (r-10^29*n) (c.throughWeightLoss ℓ) (c.through ℓ) (c.throughLead ℓ) := by
  have hl := g.pitch.pos
  obtain ⟨hw,a,b⟩ := fees hl (K.sin (c.θ/2)) (fee_nonneg hl (K.cos (c.θ/2)))
  rw [g.through_eq hc, Chord.throughLead, thruReg, mul_comm (1-_), mul_smul,
    ← Chord.stake, sub_smul, sub_smul]
  refine Close.sub (Close.sub (g.page hc he hw det _ rfl a) ?_)
    ((g.stake hc he hw).smul ((Price.one.div lowTwo).mono (by rarith)))
  have e : roundSin (ℓ^10) (c.θ-K.pi) = clipL (ℓ^10) (graze.focus c.θ) := by
    rw [roundSin, sub_div, K.sin_sub, K.cos_pi_div_two, K.sin_pi_div_two,
      mul_zero, mul_one, zero_sub, mul_neg, clipL, neg_sq]
    rfl
  rw [e]
  exact g.page hc he hw graze _ rfl b

variable [ElemTheory] [FourierTheory] [GenericTheory] [LinChangeTheory]

theorem flat_error (hb : c.Opp → c.Cross m) :
    Close (r-10^29*n) (c.flatWeight ℓ) (c.flat ℓ s) (c.flatLead ℓ) := by
  classical
  obtain ⟨hw,hd,ha⟩ := c.flatW g.pitch.pos
  rw [g.flat_eq hc, sub_right_comm, Chord.flatLead, flatReg, mul_comm (1-_),
    mul_smul, ← Chord.stake, sub_smul, sub_smul, one_smul, ← sub_add_eq_sub_sub (_ - c.stake)]
  refine Close.sub ((g.page hc he hw det _ rfl hd).sub (g.stake hc he hw)) ?_
  by_cases ho : c.Opp
  · rw [ite_eq_left (show c.x.bowl.Opp _ from ho), ite_eq_left ho]
    refine Close.trans (.of_price hw ((g.persistent hc he (hb ho) ho).mono
      (by epay g.pitch))) ?_
    rw [Close, add_sub_add_right_eq_sub]
    exact (g.stake hc he hw).smul (Price.log _)
  · rw [ite_eq_right (show ¬ c.x.bowl.Opp _ from ho), ite_eq_right ho, add_zero]
    have hl := g.pitch.pos
    exact Close.trans (.of_scaled (fee_pos hl _) (ha ho)
      ((g.mixer.center g.pitch hc _).mono (by epay g.pitch)))
      ((g.stake hc he hw).smul (price_clipL _ _))

end

section

variable [Mem.PolarTheory] [IntegrationTheory] [FourierTheory]

/-- Symmetrize to use the helicity difference estimate under inversion. -/
theorem even_log {f : Y → KC} (b : Band p f)
    (h : ∀ v, Price q (f v + f (-v))) :
    Price (2*(-p)+(q-2*p)) (logPair (density f)) := by
  let g := fun v => f (-v)
  have r : density g = (fun y => density f (-y)) :=
    funext (density_reflect b.lifts b.boundSupportZ)
  have B : Band p (f + g) := b.add b.reflect
  have d := band_density B
  have e := price_logPair d.lifts d.support (rate_density B h)
  rw [density_add, logPair_add, r, logPair_orth (e := fun y => -y) (band_density b).softZ.integrableZ
    (fun x y => by rw [pairZ_neg_left, pairZ_neg_right, neg_neg])] at e
  have e' := lowTwo.inv.smul e
  rwa [neg_zero, zero_add, ← two_smul K, inv_smul_smul₀ (by norm_num)] at e'

variable [CLogTheory]

theorem flat_centered (g : Ledger r m n ℓ s M) (hc : c.Good m n) (he : c.Matched)
    (hx : c.x.Centered) (hy : c.y.Centered) (i j : Fin 2) :
    Close (2*r-10^29*n) (c.flatWeight ℓ) ((c.switch i j).flat ℓ s) (c.flat ℓ s) := by
  have hs := hc.on_switch i j
  have e : (c.switch i j).sep = c.sep := rfl
  rw [Close, g.flat_eq hs, g.flat_eq hc, page_switch he, g.det_switch hc he,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, Chord.bend, Chord.bend, e,
    ← neg_sub _ (scroll ..), ← scroll_sub, smul_neg]
  apply Price.neg
  have mi : ∫ᶻ y, (mixerCloud M (c.switch i j) - mixerCloud M c) y = 0 := by
    simp only [Pi.sub_apply, integralZ_sub]
    rw [g.mixer.mass hs,g.mixer.mass hc,g.det_switch hc he, sub_self]
  rw [mixerCloud, mixerCloud, ← density_sub] at mi ⊢
  have b : Band (10^16*n) (M (c.switch i j) - M c) := (g.core.band hs).sub (g.core.band hc)
  obtain ⟨hw,_,hw'⟩ := c.flatW g.pitch.pos
  by_cases ho : c.Opp
  · rw [ho.sep_zero, scroll_zero, mi, smul_zero, zero_add]
    have a := even_log b (g.core.centered hc he ho hx hy i j)
    have w : Price 0 (c.flatWeight ℓ)⁻¹ :=
      Price.one.of_le (inv_nonneg.mpr (zero_le_one.trans hw)) (inv_le_one_of_one_le₀ hw)
    exact (w.smul a).mono (by epay g.pitch)
  · have p := g.pitch
    have a := scroll_estimate (a := c.sep) p.pos p.price.price (by epay p)
      p.pos p.price.price (Tight.band (band_density b)) (rate_density b (g.core.change hc he i j))
    rw [mi, smul_zero] at a
    have hl := p.pos
    have e' := Close.of_scaled (fee_pos hl _) (hw' ho) a
    rw [Close, sub_zero] at e'
    exact e'.mono (by epay p)

end
end Ledger

/-! ## Angular modes -/

variable {k : K} {ζ : ℝ}

structure Fast (r n ζ : ℝ) (k : K) : Prop where
  grid : IntK k
  price : ExactPrice (-ζ) k
  room : 10^30*n < ζ
  cap : ζ ≤ r

def turnCloud (ρ : Chord → Y → KC) (c : Chord) (a t : K) : Y → KC :=
  ρ (c.set (t+a))

@[simp] lemma turn_zero (ρ : Chord → Y → KC) (c : Chord) (a : K) :
    turnCloud ρ c a 0 = ρ (c.set a) := by simp [turnCloud]

def Chord.uFun (c : Chord) (ℓ t : K) : KC :=
  (c.set t).detMass ℓ

namespace Cloud

variable {ρ : Chord → Y → KC}
variable (w : Cloud r m n ℓ ρ) (hc : c.Good m n)
include w hc

theorem turn (a : K) : Sheet (10^18*n) (turnCloud ρ c a) where
  band _ := w.band (hc.on_set _)
  lifts := ((LiftsOn.id.fst.add (.const a)).pair LiftsOn.id.snd).post (w.lifts hc)
  price _ := w.price (hc.on_set _)
  support _ := (w.band (hc.on_set _)).support
  hol t _ hg hm := (w.sheet hc).hol (t+a) (hg.add (.const a)) fun _ ht =>
    mem_disc.mpr (by rw [add_sub_add_right_eq_sub]; exact mem_disc.mp (hm ht))

variable {a v : K} (h : EdgePitch r m n ℓ s) (hv : v ≠ 0) (vp : Price (r-n) v)
  (per : PeriodicAngle (pulse v (turnCloud ρ c a)))

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [FourierTheory] [ElemTheory]
  [WGeo.Jensen] [CLogTheory] [LinChangeTheory] [Mem.PolarTheory]

include h hv vp per

section High
variable (f : Fast r n ζ k)
include f

theorem save (ha : K.sin (a/2) = 0) :
    Price (3*ζ-10^20*n) (modeZ (pulse v (turnCloud ρ c a)) k) := by
  have e (t : K) (ht : Price r t) :
      Price (2*r-2*(10^18*n)) (turnCloud ρ c a t) := by
    refine (w.par (hc.on_set _) ?_).mono (by epay h)
    rw [Chord.angle_set, ← sub_zero (K.sin _), ← ha]
    apply Price.sin_sub
    rw [← sub_div, add_sub_cancel_right]
    exact (ht.div lowTwo).mono (by epay h)
  exact ((w.turn hc a).save (by epay h) hv per f.grid f.price
    (by rarith [f.room,h.nn]) (vp.mono (by rarith [f.cap,h.nn]))
    f.cap h.price (e _ .zero) (e _ h.price.price)).mono (by epay h)

theorem fast :
    Price (2*ζ-10^20*n) (modeZ (pulse v (turnCloud ρ c a)) k -
      fare k • ∫ᶻ y, crest v k y * ρ (c.set a) y) := by
  rw [← turn_zero ρ]
  exact ((w.turn hc a).high (by epay h) hv per f.grid f.price
    (by rarith [f.room,h.nn]) (vp.mono (by rarith [f.cap,h.nn]))).mono (by epay h)

end High

theorem slow (he : c.Matched) (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass)
    (hk : IntK k) (kp : Price (-n) k) :
    Price (3*r/2-10^20*n) (modeZ (pulse v (turnCloud ρ c a)) k -
      ∫ᶻ y, foldLine v y * ρ (c.set a) y) := by
  rw [← turn_zero ρ]
  refine ((w.turn hc a).low (r := r) (by epay h) hv per ?_ (by epay h)
    (vp.mono (by epay h)) hk (kp.mono (by epay h))).mono (by epay h)
  intro t
  have z := w.quiet (hc.on_set (t+a)) (he.on_set _) hx hy
  exact ⟨z.mass.mono (by epay h), fun hh => (z.first hh).mono (by epay h)⟩

end Cloud

theorem fold_price {v : K} (hv : 0 ≤ v) (vp : Price (r-n) v) (y : Y)
    (hy : Price (-(10^18*n)) y) (hn : 0 ≤ n) :
    Price (r-10^19*n) (foldLine v y) := by
  rw [fold_formula hv]
  exact ((vp.div lowTwo).mul (hy 1).abs).ofK.mono (by rarith [hn])

/-! ## Exact decomposition -/

def Chord.detWave (c : Chord) (ℓ : K) : K → KC :=
  pulse ℓ (turnCloud (slotCloud ℓ det) c 0)

def Chord.mixWave (c : Chord) (ℓ : K) (M : Chord → Y → KC) : K → KC :=
  pulse (2*ℓ/c.span) (turnCloud (mixerCloud M) c c.root)

def Chord.rent (c : Chord) (ℓ : K) : K :=
  K.log ℓ - K.log (2*ℓ/c.span)

lemma detWave_eq (c : Chord) (ℓ : K) :
    c.detWave ℓ = (fun t => (c.set t).page ℓ det) := by
  funext t
  rw [Chord.detWave, pulse, turnCloud, add_zero, Chord.page, Chord.angle_set]
  rfl

lemma u_per (c : Chord) (ℓ : K) : PeriodicAngle (c.uFun ℓ) := c.periodic_box _ ℓ

lemma EdgePitch.span_props [CLogTheory] (h : EdgePitch r m n ℓ s) (hs : Low m c.span) :
    0 < c.span ∧ 0 < 2*ℓ/c.span ∧ Price (r-n) (2*ℓ/c.span) := by
  have p : 0 < c.span := (Bowl.span_nonneg ..).lt_of_ne hs.ne_zero.symm
  exact ⟨p, div_pos (mul_pos (by norm_num) h.pos) p,
    (((Price.ofNat _).mul h.price.price).div hs).mono (by epay h)⟩

namespace Ledger

variable (g : Ledger r m n ℓ s M) (hc : c.Good m n)
include g hc

theorem det_per : PeriodicAngle (c.detWave ℓ) := detWave_eq .. ▸ g.periodic_det hc

theorem mode_eq :
    flatMode ℓ s c k =
      modeZ (c.detWave ℓ) k -
        modeZ (fun t => (c.set t).bend ℓ M) k - modeZ (c.uFun ℓ) k := by
  rw [← modeZ_sub, ← modeZ_sub, detWave_eq]
  exact congrFun (congrArg modeZ (funext fun t => g.flat_eq (hc.on_set t))) k

section

variable [CLogTheory]

theorem bend_eq (t : K) :
    (c.set t).bend ℓ M = c.mixWave ℓ M (t-c.root) + c.rent ℓ • c.uFun ℓ t := by
  rw [Chord.bend, Chord.mixWave, pulse, turnCloud, sub_add_cancel, scroll, scroll,
    g.mixer.mass (hc.on_set t), c.set_sep, Chord.uFun]
  have e (x : K) : 2*x/(2*ℓ/c.span) = c.span*x/ℓ := by
    rw [div_div_eq_mul_div, mul_assoc, mul_div_mul_left _ _ two_ne_zero, mul_comm]
  rw [e, Chord.rent, sub_smul]
  abel

theorem mix_per : PeriodicAngle (c.mixWave ℓ M) := by
  have e : c.mixWave ℓ M = (fun t => (c.set (t+c.root)).bend ℓ M -
      c.rent ℓ • c.uFun ℓ (t+c.root)) := by
    funext t; rw [g.bend_eq hc, add_sub_cancel_right, add_sub_cancel_right]
  rw [e]
  exact ((g.periodic_bend hc).sub ((PeriodicAngle.const _).smul (u_per c ℓ))).translate _

variable [IntegrationTheory] [GenericTheory] [Mem.PolarTheory]

theorem mode_split (hk : IntK k) :
    flatMode ℓ s c k =
      modeZ (c.detWave ℓ) k -
      KC.phase (-(k*c.root)) * modeZ (c.mixWave ℓ M) k -
      (c.rent ℓ + 1) • modeZ (c.uFun ℓ) k := by
  have e : (fun t => (c.set t).bend ℓ M) =
      (fun t => c.mixWave ℓ M (t+ -c.root)) + KC.ofK (c.rent ℓ) • c.uFun ℓ := by
    funext t; rw [g.bend_eq hc, sub_eq_add_neg, KC.smul_def]; rfl
  rw [g.mode_eq hc, e, modeZ_add,
    modeZ_translate (g.mix_per hc) ((g.mixer.turn hc _).lifts_pulse _) _ hk, mul_neg,
    modeZ_smul, add_smul, one_smul, KC.smul_def, smul_eq_mul]
  abel

end

/-! ## Mode prices for mass and persistent bend -/

variable [IntegrationTheory] [GenericTheory]

theorem u_lifts : Lifts (c.uFun ℓ) := by
  have e : c.uFun ℓ = (fun t => ∫ᶻ y, mixerCloud M (c.set t) y) :=
    funext fun t => (g.mixer.mass (hc.on_set t)).symm
  rw [e]
  exact lifts_vol ((g.mixer.sheet hc).lifts.restrict _)
    (fun t _ => (g.mixer.sheet hc).support t)

variable [FourierTheory]

theorem u_slow (he : c.Matched) (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass) :
    Price (2*r-10^18*n) (modeZ (c.uFun ℓ) k) := by
  apply price_modeZ ((g.u_lifts hc).restrict _)
  intro t _
  rw [Chord.uFun, ← g.mixer.mass (hc.on_set _)]
  exact (g.mixer.quiet (hc.on_set _) (he.on_set _) hx hy).mass

omit g hc [GenericTheory] in
lemma fast_zero (hn : 0 ≤ n) (f : Fast r n ζ k)
    {u : K → KC} (hl : Lifts u) (hp : PeriodicAngle u)
    (ha : ∀ x, Hol u (disc (10^18*n) x)) : modeZ u k = 0 := by
  by_contra h
  exact f.price.low (((hol_iff_modeZ hl hp).mp ha _ f.grid h).high (by rarith [f.room,hn]))

omit g hc [FourierTheory] [GenericTheory] [IntegrationTheory] in
lemma disc_move {u : K → K} {x : K} (hu : Arc u) (hm : Set.MapsTo u delta (disc q x))
    (c : Chord) : Chord.Motion (fun t => c.set (u t)) q :=
  c.motion_set hu (fun _ ht =>
    (mem_disc.mp (hm ht)).sub_trans (mem_disc.mp (hm zero_mem_delta)).sub_symm)

theorem u_fast (f : Fast r n ζ k) : modeZ (c.uFun ℓ) k = 0 :=
  fast_zero g.pitch.nn f (g.u_lifts hc) (u_per c ℓ)
    (fun _ _ hu hm => g.mixer.mass_arc (disc_move hu hm c) (fun _ _ => hc.on_set _))

variable [ArcTheory] [ElemTheory] [Mem.PolarTheory]

theorem bend_fast (f : Fast r n ζ k) (ho : c.Opp) :
    modeZ (fun t => (c.set t).bend ℓ M) k = 0 := by
  have t : (fun t => (c.set t).bend ℓ M) =
      (fun t => scroll ℓ 0 (mixerCloud M (c.set t))) := by
    funext t
    rw [Chord.bend, (show (c.set t).Opp from ho).sep_zero]
  apply fast_zero g.pitch.nn f _ (g.periodic_bend hc)
  · rw [t]
    exact fun _ _ hu hm =>
      g.mixer.fixed_arc g.pitch (disc_move hu hm c) (fun _ _ => hc.on_set _) 0
  · rw [t]
    exact lifts_scroll (.const 0) (fun _ => (Price.zero (p := 0))) _
      (g.mixer.sheet hc).lifts (fun t => Tight.band ((g.mixer.sheet hc).band t))

/-! ## High modes -/

variable [CLogTheory] [WGeo.Jensen] [LinChangeTheory]

omit [ArcTheory] [ElemTheory] [WGeo.Jensen] [LinChangeTheory] in
theorem fast_eq (f : Fast r n ζ k) :
    flatMode ℓ s c k =
      modeZ (c.detWave ℓ) k - KC.phase (-(k*c.root)) * modeZ (c.mixWave ℓ M) k := by
  rw [g.mode_split hc f.grid, g.u_fast hc f, smul_zero, sub_zero]

theorem det_fast (f : Fast r n ζ k) :
    Price (3*ζ-10^20*n) (modeZ (c.detWave ℓ) k) :=
  (g.slot det).save hc g.pitch g.pitch.pos.ne' (g.pitch.price.price.mono (by epay g.pitch))
    (g.det_per hc) f (by simp)

theorem high_same (hs : c.x.p.L = c.y.p.L ∨ c.Opp) (f : Fast r n ζ k) :
    Price (3*ζ-10^29*n) (flatMode ℓ s c k) := by
  refine Price.mono (q := _) (p := 3*ζ-10^20*n) ?_ (by epay g.pitch)
  rcases hs with h|ho
  · have low : Low m c.span := by
      intro hn
      apply (lowTwo.mul hc.x.mild.valid.radius.low)
      rw [two_mul, show c.x.p.L.β + c.x.p.L.β = c.x.p.L.β + c.y.p.L.β by rw [h],
        ← c.root_cos]
      exact ((Price.cos _).mul_high hn).mono (by epay g.pitch)
    obtain ⟨_,vp,v⟩ := g.pitch.span_props low
    rw [g.fast_eq hc f]
    have ha : K.sin (c.root/2) = 0 :=
      (mul_eq_zero.mp (by rw [c.root_sin,h,sub_self])).resolve_right low.ne_zero
    exact (g.det_fast hc f).sub (((Price.phase _).mul (g.mixer.save hc g.pitch vp.ne' v
      (g.mix_per hc) f ha)).mono (by rarith))
  · rw [g.mode_eq hc, g.bend_fast hc f ho, g.u_fast hc f, sub_zero, sub_zero]
    exact g.det_fast hc f

theorem high_cross [QuadTheory] (he : c.Matched)
    (hb : c.Cross m) (hs : Low m (c.x.p.L.τ - c.y.p.L.τ)) (f : Fast r n ζ k) :
    Price (2*ζ-10^29*n) (flatMode ℓ s c k - c.edge ℓ k) := by
  have i := hc.crossing g.pitch hb hs
  obtain ⟨sp,vp,v⟩ := g.pitch.span_props (Chord.span_low hs)
  rw [g.fast_eq hc f, Chord.edge_eq i g.pitch.pos sp,
    ← sub_add_eq_sub_sub (modeZ _ _), ← sub_eq_add_neg, ← mul_sub]
  refine ((g.det_fast hc f).mono (by rarith [f.room,g.pitch.nn])).sub ?_
  have rep := g.relief_test (hc.on_set _) (he.on_set _) i c.set_root
    (crest_lifts (2*ℓ/c.span) k) (fun y _ => crest_price _ _ y)
  have e := g.mixer.fast hc g.pitch vp.ne' v (g.mix_per hc) f
  have d := (fare_price f.price.low).smul rep
  rw [smul_sub] at d
  exact ((Price.phase _).mul (e.sub_trans (d.mono (by rarith [f.cap,g.pitch.nn])))).mono
    (by epay g.pitch)

/-! ## Low modes -/

theorem det_slow (he : c.Matched) (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass)
    (hk : IntK k) (kp : Price (-n) k) :
    Price (3*r/2-10^20*n) (modeZ (c.detWave ℓ) k) := by
  have p := g.pitch
  have v := p.price.price.mono (q := r-n) (by epay p)
  have w := g.slot det
  have d := w.slow hc p p.pos.ne' v (g.det_per hc) he hx hy hk kp
  have par := w.par (hc.on_set 0) (by simp)
  have e := ((Tight.band (w.band (hc.on_set 0))).mul (fold_lifts ℓ)).priceY
    (fun y hy => (fold_price p.pos.le v y hy p.nn).mul (par y))
  have b := d.add (e.mono (by epay p))
  rwa [sub_add_cancel] at b

theorem low_cross [QuadTheory] (he : c.Matched)
    (hb : c.Cross m) (hs : Low m (c.x.p.L.τ - c.y.p.L.τ))
    (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass)
    (hk : IntK k) (kp : Price (-n) k) :
    Price (3*r/2-10^29*n) (flatMode ℓ s c k - c.cusp ℓ k) := by
  have i := hc.crossing g.pitch hb hs
  obtain ⟨_,vp,v⟩ := g.pitch.span_props (Chord.span_low hs)
  rw [g.mode_split hc hk, Chord.cusp_eq i vp.le, sub_right_comm,
    ← sub_add_eq_sub_sub (modeZ _ _), ← sub_eq_add_neg, ← mul_sub]
  have a : Price 0 (c.rent ℓ + 1) := ((Price.log _).sub (Price.log _)).add Price.one
  refine Price.sub ?_ ((a.smul (g.u_slow hc he hx hy)).mono (by epay g.pitch))
  refine ((g.det_slow hc he hx hy hk kp).mono (by epay g.pitch)).sub ?_
  have e := g.mixer.slow hc g.pitch vp.ne' v (g.mix_per hc) he hx hy hk kp
  have rep := g.relief_test (hc.on_set _) (he.on_set _) i c.set_root
    (fold_lifts _) (fun y hy => fold_price vp.le v y hy g.pitch.nn)
  exact ((Price.phase _).mul (e.sub_trans (rep.mono (by epay g.pitch)))).mono
    (by epay g.pitch)

end Ledger

/-! ## Conclusion -/

omit [Zoom] in
theorem makeEdgeTheory
    [RotateTheory] [PhaseTheory] [WarpTheory] [DispatchTheory] [AFTheory]
    [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]
    [FourierTheory] [LinChangeTheory] [PlaneTheory] [Mem.PolarTheory]
    [ThroughBoxTheory] [WarpCore] [CLogTheory] [QuadTheory] [WGeo.Jensen] :
    EdgeTheory where
  law h := by
    obtain ⟨_, g⟩ := h.ledger
    exact {
      flat_price hc := g.flat_price hc
      diag_price hc := g.diag_price hc
      through_price hc := g.through_price hc
      flat_error hc he hb := g.flat_error hc he hb
      through_error hc he := g.through_error hc he
      flat_centered hc he := g.flat_centered hc he
      through_switch hc he := g.through_switch hc he
      flat_mismatch hc hn := g.flat_mismatch hc hn
      through_mismatch hc hn := g.through_mismatch hc hn
      mixPart_arc hm hc ha := g.mixPart_arc hm hc ha
      diag_arc hm hc ha := g.diag_arc hm hc ha
      through_arc hm hc ha := g.through_arc hm hc ha
      low_cross hc he hb hs hx hy _ hk := g.low_cross hc he hb hs hx hy hk
      high_same hc _ hs _ hk _ p a b := g.high_same hc hs ⟨hk,p,a,b⟩
      high_cross hc he hb hs _ hk _ p a b := g.high_cross hc he hb hs ⟨hk,p,a,b⟩
    }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Edge.makeEdgeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge
