module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Reading

/-!
# The packets of a pure sound

At high charge, a packet of a Fourier-Hermite basis element completely
determines (and is determined on) two quantities modulo high prices:

* The characteristic test (equivalently whether the spectral number,
  scaled to top frequency, vanishes);
* The radial energy (both as oscillator energy in phase space and
  scaled level in spectral space).

We prove this by reading the scalar oscillator equation and the conjugated
radial equation on packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Unit-ball residue algebra -/

/-- Two quantities representing the same unit-ball residue. -/
structure Blend (a b : K) : Prop where
  left : Price 0 a
  right : Price 0 b
  gap : High 0 (a-b)

namespace Blend
variable {a b c d : K}

theorem same (h : Price 0 a) : Blend a a := ⟨h, h, by simp⟩

theorem of_gap (h : High 0 (a-b)) (hb : Price 0 b) : Blend a b :=
  ⟨by simpa only [sub_add_cancel] using h.price.add hb, hb, h⟩

theorem symm (h : Blend a b) : Blend b a := ⟨h.right, h.left, h.gap.sub_symm⟩

theorem trans (h : Blend a b) (g : Blend b c) : Blend a c :=
  ⟨h.left, g.right, h.gap.sub_trans g.gap⟩

theorem high (h : Blend a b) (g : High 0 b) : High 0 a := by
  simpa only [sub_add_cancel] using h.gap.add g

theorem high_iff (h : Blend a b) : High 0 a ↔ High 0 b := ⟨h.symm.high, h.high⟩

theorem low (h : Blend a b) (g : Low 0 b) : Low 0 a :=
  fun e => g (h.high_iff.mp e)

theorem one : Blend 1 1 := same .one

theorem add (h : Blend a b) (g : Blend c d) : Blend (a+c) (b+d) := by
  refine ⟨h.left.add g.left, h.right.add g.right, ?_⟩
  rw [add_sub_add_comm]
  exact h.gap.add g.gap

theorem two : Blend 2 2 := by rw [← one_add_one_eq_two]; exact one.add one

theorem sub (h : Blend a b) (g : Blend c d) : Blend (a-c) (b-d) := by
  refine ⟨h.left.sub g.left, h.right.sub g.right, ?_⟩
  rw [sub_sub_sub_comm]
  exact h.gap.sub g.gap

theorem mul (h : Blend a b) (g : Blend c d) : Blend (a*c) (b*d) := by
  apply of_gap _ (by simpa only [add_zero] using h.right.mul g.right)
  rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring]
  simpa only [add_zero] using (h.gap.mul_price g.left).add (h.right.mul_high g.gap)

theorem sq (h : Blend a b) : Blend (a^2) (b^2) := by rw [pow_two, pow_two]; exact h.mul h

theorem inv (h : Blend a b) (hb : Low 0 b) : Blend a⁻¹ b⁻¹ := by
  have ha := h.low hb
  apply of_gap _ (by simpa only [neg_zero] using hb.inv)
  rw [show a⁻¹ - b⁻¹ = (b-a)*a⁻¹*b⁻¹ by
    field_simp [ha.ne_zero, hb.ne_zero]]
  simpa only [neg_zero, add_zero] using (h.symm.gap.mul_price ha.inv).mul_price hb.inv

theorem div (h : Blend a b) (g : Blend c d) (hd : Low 0 d) : Blend (a/c) (b/d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul (g.inv hd)

end Blend

/-! ## Slow coefficients -/

structure Echo (M : ℝ) (X : X4) (f : X4 → K) : Prop where
  reg : UniformZ M f
  freeze {x} (hx : x ∈ disc 0 X) : Blend (f x) (f X)

namespace Echo
variable {M : ℝ} {X : X4} {f g : X4 → K}

theorem price (h : Echo M X f) : Price 0 (f X) := (h.freeze mem_disc_self).left

theorem radial (hx : Price 0 (X 2)) : Echo M X (fun x => x 2) :=
  ⟨.apply .id _, fun hx' => .of_gap ((mem_disc.mp hx').apply 2) hx⟩

theorem const {a} (h : Price 0 a) : Echo M X (fun _ => a) :=
  ⟨.const _, fun _ => .same h⟩

theorem add (h : Echo M X f) (k : Echo M X g) : Echo M X (fun x => f x + g x) :=
  ⟨h.reg.add' k.reg, fun hx => (h.freeze hx).add (k.freeze hx)⟩

theorem sub (h : Echo M X f) (k : Echo M X g) : Echo M X (fun x => f x - g x) :=
  ⟨h.reg.sub' k.reg, fun hx => (h.freeze hx).sub (k.freeze hx)⟩

theorem mul (h : Echo M X f) (k : Echo M X g) : Echo M X (fun x => f x * g x) :=
  ⟨h.reg.mul' k.reg, fun hx => (h.freeze hx).mul (k.freeze hx)⟩

theorem sq (h : Echo M X f) : Echo M X (fun x => f x ^ 2) := by
  simp_rw [pow_two]; exact h.mul h

theorem inv [ArcTheory] (h : Echo M X f) (l : ∀ x, ExactPrice 0 (f x)) :
    Echo M X (fun x => (f x)⁻¹) :=
  ⟨h.reg.inv l, fun hx => (h.freeze hx).inv (l X).low⟩

variable [ArcTheory]

theorem div (h : Echo M X f) (k : Echo M X g) (l : ∀ x, ExactPrice 0 (g x)) :
    Echo M X (fun x => f x / g x) := by
  simp_rw [div_eq_mul_inv]; exact h.mul (k.inv l)

variable [IntegrationTheory]

theorem high_angle {u : K → K} (hu : UniformZ M u) (hd : ∀ x, Price 0 (difZ u x 1))
    {a b : K} (h : High 0 (a-b)) : High 0 (u a - u b) := by
  have H {a b} (l : a < b) (g : High 0 (b-a)) : High 0 (u b-u a) := by
    obtain ⟨x, _, e⟩ := mean_valueZ l (hu.lifts.mono (Set.subset_univ _))
      (fun x _ => (hu.holAt x).hasDifZ 1)
    rw [e]; simpa only [zero_add] using (hd x).mul_high g
  rcases lt_trichotomy a b with l|rfl|l
  · exact (H l h.sub_symm).sub_symm
  · simp
  · exact H l h

theorem angle {u : K → K} (hu : UniformZ M u) (p : ∀ x, Price 0 (u x))
    (hd : ∀ x, Price 0 (difZ u x 1)) : Echo M X (fun x => u (x 3)) :=
  ⟨hu.comp (.apply .id 3) (fun _ _ hx => (mem_disc.mp hx).apply 3),
    fun hx => .of_gap (high_angle hu hd ((mem_disc.mp hx).apply 3)) (p _)⟩

theorem planeAngle {u : K → K} (hu : Plane.Reg u M) (p : Plane.LimitedSix u) :
    Echo M X (fun x => u (x 3)) :=
  angle hu.uniform (fun _ => (p.value _).price) (fun _ => (p.dif _).price)

theorem planeDif [FilterTheory] [TransferTheory]
    {u : K → K} (hu : Plane.Reg u M) (p : Plane.LimitedSix u) :
    Echo M X (fun x => difZ u (x 3) 1) :=
  angle (hu.uniform.difZ_dir _) (fun _ => (p.dif _).price)
    (fun x => (p.iter 2 (by decide) x).price)

end Echo

structure Venue (p : Plane) (M : ℝ) (X : X4) : Prop where
  nonneg : 0 ≤ M
  x : Echo M X (fun x => x 2)
  A : Echo M X (fun x => p.A (x 3))
  B : Echo M X (fun x => p.B (x 3))
  C : Echo M X (fun x => p.C (x 3))
  ρ : Echo M X (fun x => p.ρ (x 3))
  ξ : Echo M X (fun x => p.ξ (x 3))
  A' : Echo M X (fun x => difZ p.A (x 3) 1)
  ρ' : Echo M X (fun x => difZ p.ρ (x 3) 1)
  ξ' : Echo M X (fun x => difZ p.ξ (x 3) 1)
  unitA (x : X4) : ExactPrice 0 (p.A (x 3))
  unitρ (x : X4) : ExactPrice 0 (p.ρ (x 3))
  unitΦ : ExactPrice 0 p.Φ

variable {M N r : ℝ} {X k : X4} {p : Plane}

theorem venue [PlaneTheory] [IntegrationTheory] [ArcTheory] [FilterTheory] [TransferTheory]
    (hp : p.Valid M) (hx : Price 0 (X 2)) : Venue p M X :=
  let b := hp.bounds
  ⟨hp.nonneg, .radial hx,
    .planeAngle hp.A_reg b.A,
    .planeAngle hp.B_reg b.B,
    .planeAngle hp.C_reg b.C,
    .planeAngle hp.ρ_reg b.ρ,
    .planeAngle hp.ξ_reg b.ξ,
    .planeDif hp.A_reg b.A,
    .planeDif hp.ρ_reg b.ρ,
    .planeDif hp.ξ_reg b.ξ,
    fun _ => (b.A_unit _).exactPrice,
    fun _ => (b.ρ_unit _).exactPrice, b.Φ.exactPrice⟩

/-- Clock-rate denominator. -/
def pendulum (p : Plane) (x : X4) := p.Φ * p.ρ (x 3) ^ 2

/-- Potential for reduced wave equation with toric frequencies b and q. -/
def potential (p : Plane) (b q : K) (x : X4) :=
  ((b - p.B (x 3) * x 2 * q) / p.A (x 3)) ^ 2 - p.C (x 3) * x 2 ^ 2 * q ^ 2

def radialSlope (p : Plane) (y : K) (x : X4) :=
  y * difZ p.ξ (x 3) 1 + difZ p.ρ (x 3) 1 * p.xiCoord y x

namespace Venue

theorem pend (v : Venue p M X) : Echo M X (pendulum p) :=
  (Echo.const v.unitΦ.price).mul v.ρ.sq

theorem unitPend (v : Venue p M X) (x) : ExactPrice 0 (pendulum p x) := by
  simpa only [pendulum, mul_zero, add_zero] using v.unitΦ.mul ((v.unitρ x).pow 2)

variable {b q y : K}

theorem potential_gap (v : Venue p M X) {b' q'} (hb : Blend b b') (hq : Blend q q')
    {x} (hx : x ∈ disc 0 X) :
    Blend (potential p b q x) (potential p b' q' X) :=
  let r := v.x.freeze hx
  let num := hb.sub (((v.B.freeze hx).mul r).mul hq)
  (num.div (v.A.freeze hx) (v.unitA X).low).sq.sub
    (((v.C.freeze hx).mul r.sq).mul hq.sq)

variable [ArcTheory]

theorem pot (v : Venue p M X) (hb : Price 0 b) (hq : Price 0 q) :
    Echo M X (potential p b q) :=
  let num := (Echo.const hb).sub ((v.B.mul v.x).mul (.const hq))
  (num.div v.A v.unitA).sq.sub ((v.C.mul v.x.sq).mul (Echo.const hq).sq)

theorem z (v : Venue p M X) (hy : Price 0 y) :
    Echo M X (p.xiCoord y) :=
  (v.x.sub ((Echo.const hy).mul v.ξ)).div v.ρ v.unitρ

theorem slope (v : Venue p M X) (hy : Price 0 y) :
    Echo M X (radialSlope p y) :=
  ((Echo.const hy).mul v.ξ').add (v.ρ'.mul (v.z hy))

end Venue

namespace Pole.Read

variable {P : Pole N X k} {f : X4 → KC} {z : P.Index → KC}

theorem root_real {c : K} {w : P.Index → KC}
    (hf : P.Read r f w) (hz : Low r z) (e : ∀ x, f x = 0)
    (sym : ∀ a, w a = (c : KC) * z a) :
    High 0 c := by
  rw [← high_ofK_iff]
  apply char_root hz
  rw [← funext sym]
  exact hf.annihilate (fun x _ => e x)

theorem real (hf : P.Read r f z) {c : K} (hc : Price 0 c) :
    P.Read r (fun x => c • f x) (fun a => (c : KC) * z a) := by
  simp_rw [Algebra.smul_def]
  exact hf.const_mul hc.ofK

theorem echo [ArcTheory] [FilterTheory] [TransferTheory] [FourierTheory]
    (hf : P.Read r f z) (w : 0 ≤ M ∧ M ≤ N/2)
    {g} (hg : Echo M X g) :
    P.Read r (fun x => g x • f x) (fun a => (g X : KC) * z a) := by
  simp_rw [Algebra.smul_def]
  apply (hf.mul (Screen.of_uniform hg.reg.ofK X) w.1 (w.2.trans_lt P.width.1)
    (fun _ hx => (hg.freeze hx).left.ofK)).congr
  change High r (_ - (g X : KC) • z)
  rw [← sub_smul]
  simpa only [zero_add, KC.ofK_sub] using (hg.freeze P.center).gap.ofK.smul_price hf.value_price

end Pole.Read

/-! ## Spectral soundings -/

structure Loud (N : ℝ) (l : Label) : Prop where
  charge : ExactPrice (-N) l.q
  pitch : Price 0 l.pitch

structure ClearNote (N : ℝ) (n : Note) : Prop extends Loud N n.lab where
  integral : IntK n.level
  nonneg : 0 ≤ n.level
  spin : n.spin = 0
  key : Price (-N) n.key
  level : Price (-N) n.level

def energyOf (n : Note) := (2*n.level+1)/|n.q|

theorem two_unit : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real two_ne_zero

namespace Loud
variable {l : Label}

theorem ne (h : Loud N l) : l.q ≠ 0 := h.charge.ne_zero
theorem Q (h : Loud N l) : ExactPrice 0 (mon N * l.q) := by
  simpa only [add_neg_cancel] using (ExactPrice.mon N).mul h.charge

theorem b (h : Loud N l) : Price (-N) l.b := by
  simpa only [Label.pitch, div_mul_cancel₀ _ h.ne, zero_add] using h.pitch.mul h.charge.price

theorem B (h : Loud N l) : Price 0 (mon N * l.b) := by
  simpa only [add_neg_cancel] using (Price.mon N).mul h.b

theorem offset (h : Loud N l) : Price (-N) (l.b^2/l.q) := by
  rw [pow_two, mul_div_assoc]
  simpa only [Label.pitch, add_zero] using h.b.mul h.pitch

end Loud

variable {n : Note}

theorem energyOf_price (hN : 0 ≤ N)
    (hq : Low (-N) |n.q|) (hl : Price (-N) n.level) : Price 0 (energyOf n) := by
  have h2 : Price (-N) (2*n.level) := by
    simpa only [zero_add] using two_unit.price.mul hl
  simpa only [energyOf, sub_self] using (h2.add (Price.one.mono (neg_nonpos.mpr hN))).div hq

theorem Λ_formula (p : Plane) (n : Note) :
    p.Λ n = p.tune n.lab n.spin + |n.q| / n.q * p.Φ * (n.level + 1/2) := by
  rw [Plane.Λ, Plane.baseKey, Plane.tune]
  simp only [sub_neg_eq_add, add_assoc]; rfl

theorem key_iff [PlaneTheory] (hp : p.Valid M) (hN : 0 ≤ N)
    (h : Loud N n.lab) (spin : Price 0 n.spin) (level : Price (-N) n.level) :
    Price (-N) n.key ↔ Price (-N) (p.Λ n) := by
  have c := hp.bounds.c.price
  have σ := h.charge.abs.div h.charge
  rw [sub_self] at σ
  have d : Price (-N) (1/2 : K) :=
    (Price.one.div two_unit.low).mono (by simpa)
  have a := c.mul h.offset
  have b := (spin.mul hp.bounds.Ω.price).mono (show -N ≤ 0 + 0 by simpa)
  have z := (σ.price.mul hp.bounds.Φ.price).mul (level.add d)
  simp only [zero_add] at a z
  rw [Λ_formula, Plane.tune, mul_div_assoc, add_assoc, add_assoc]
  have iff {x y : K} (hy : Price (-N) y) : Price (-N) x ↔ Price (-N) (x+y) :=
    ⟨fun h => h.add hy, fun g => by simpa using g.sub hy⟩
  exact iff (a.add (b.add z))

theorem ClearNote.priceΛ [PlaneTheory] (hp : p.Valid M) (hN : 0 ≤ N)
    (h : ClearNote N n) : Price (-N) (p.Λ n) :=
  (key_iff hp hN h.toLoud (by simp [h.spin]) h.level).mp h.key

/-! ### Characteristic frequency -/

/-- Normalized wave equation at zero spin. -/
def defect (p : Plane) (n : Note) (N : ℝ) (f : X4 → KC) (x : X4) : KC :=
  let Q := mon N * n.q
  let B := mon N * n.b
  let damp := difZ p.A (x 3) 1 / p.A (x 3)
  pendulum p x •
    (potential p B Q x • f x -
      mon (N+N) • Cal.D 2 (Cal.D 2 f) x -
      Q • (KC.I * ((2 : K) • mon N • Cal.D 3 f x + mon N • damp • f x))) -
  (2 * Q * (mon N * p.Λ n)) • f x

theorem defect_zero {f} (h : p.osc n.lab 0 f = (2*n.q*p.Λ n) • f)
    (N : ℝ) (x : X4) : defect p n N f x = 0 := by
  have pot : potential p (mon N*n.b) (mon N*n.q) x =
      (mon N * mon N) * potential p n.b n.q x := by unfold potential; ring
  rw [defect]
  rw [sub_eq_zero, pot, mon_add,
    show 2 * (mon N*n.q) * (mon N*p.Λ n) = (mon N * mon N)*(2*n.q*p.Λ n) by ring,
    mul_smul (_ * _) (2*n.q*p.Λ n), ← Pi.smul_apply (2*n.q*p.Λ n) f x, ← h, Plane.osc]
  simp only [mul_zero, zero_mul, zero_div, sub_zero, Plane.clockRate, one_div, inv_inv]
  rw [smul_comm (mon N * mon N)]
  refine congrArg (pendulum p x • ·) ?_
  rw [smul_sub, smul_sub, mul_smul (_*_) (potential ..)]
  refine congrArg₂ (· - ·) rfl ?_
  rw [mul_smul, mul_smul, smul_comm (mon N) n.lab.q, smul_comm (2 : K),
    ← smul_add, mul_smul_comm, two_mul, two_smul]
  rfl

def pitchTest (p : Plane) (X k : X4) (b q : K) :=
  potential p b q X + k 2 ^ 2 + 2 * q * k 3

section
variable [ArcTheory] [FilterTheory] [TransferTheory] [FourierTheory]

/-- Principal constraint from the wave equation. -/
theorem dispersion {P : Pole N X k} {f z}
    (v : Venue p M X) (small : M ≤ N/2)
    (loud : Loud N n.lab) (bd : Price (-N) (p.Λ n))
    (h : p.osc n.lab 0 f = (2*n.q*p.Λ n) • f)
    (read : P.Read r f z) (hz : Low r z) :
    High 0 (pendulum p X * pitchTest p X k (mon N*n.b) (mon N*n.q) -
      2 * (mon N*n.q) * (mon N * p.Λ n)) := by
  have Q : Price 0 (mon N*n.q) := loud.Q.price
  have L : Price 0 (2 * (mon N*n.q) * (mon N*p.Λ n)) := by
    simpa using (two_unit.price.mul Q).mul ((Price.mon N).mul bd)
  have w := And.intro v.nonneg small
  have d := (read.echo w (v.A'.div v.A v.unitA)).tiny ((Price.mon _).high P.pos)
  have d := (((read.D 3).real two_unit.price).add d).const_mul Price.I
  have r1 := (read.echo w (v.pot (b := mon N*n.b) loud.B Q)).sub (read.DD 2 2)
  apply ((((r1.sub (d.real Q)).echo w v.pend).sub (read.real L))).root_real hz (defect_zero h N)
  intro a
  simp only [pitchTest, Pi.smul_apply, smul_eq_mul, add_zero]
  push_cast
  rw [← mul_assoc (_*_) (_*_) (z a), mul_mul_mul_comm KC.I _ KC.I, KC.I_mul_I]
  rw [mul_left_comm KC.I 2, ← mul_assoc KC.I (_*_) (z a),
    ← mul_assoc KC.I KC.I, KC.I_mul_I]
  ring

end

theorem Venue.pitch_gap (v : Venue p M X)
    {b b' q q'} (hb : Blend b b') (hq : Blend q q')
    {x} (hx : x ∈ disc 0 X) (hk : Price 0 k) :
    Blend (pitchTest p x k b q) (pitchTest p X k b' q') :=
  ((v.potential_gap hb hq hx).add (Blend.same (hk.apply _)).sq).add
    ((Blend.two.mul hq).mul (.same (hk.apply _)))

theorem char_eq (p : Plane) (X k : X4) : char p X k = pitchTest p X k (k 0) (k 1) := by
  unfold char pitchTest potential
  abel

theorem high_cong {a b : K} (h : High 0 (a-b)) : High 0 a ↔ High 0 b :=
  ⟨fun g => by simpa using h.sub_symm.add g, fun g => by simpa using h.add g⟩

theorem high_unit {a b : K} (h : ExactPrice 0 a) : High 0 (a*b) ↔ High 0 b := by
  constructor
  · intro g
    simpa only [inv_mul_cancel_left₀ h.ne_zero, neg_zero, zero_add] using h.inv.price.mul_high g
  · intro g
    simpa only [zero_add] using h.price.mul_high g

/-! ### Radial equation -/

/-- The radial momentum differential operator; measured at the oscillator
position scale, with symbol i times the velocity. -/
def momentumOp (p : Plane) (n : Note) (f : X4 → KC) (X : X4) : KC :=
  p.ρ (X 3) •
    (n.q⁻¹ • Cal.D 2 f X - KC.I * (radialSlope p n.pitch X • f X))

/-- Coordinate changes along a radial line. -/
def line (X : X4) (t : K) : X4 := X + t • (Pi.single 2 1)

theorem line_zero (X : X4) : line X 0 = X := by simp [line]

theorem line_coord (X : X4) (t) :
    line X t 0 = X 0 ∧ line X t 1 = X 1 ∧
    line X t 2 = X 2 + t ∧ line X t 3 = X 3 := by simp [line]

theorem line_phase (p : Plane) (l : Label) (s) (X : X4) (t) :
    p.phase l s (line X t) = p.phase l s X +
      ((l.q * radialSlope p l.pitch X) * t +
        (l.q * difZ p.ρ (X 3) 1 / (2*p.ρ (X 3))) * (t*t)) := by
  simp only [Plane.phase, Plane.site, Plane.getFour, line_coord, radialSlope, Plane.xiCoord]
  ring

def pointR (p : Plane) (n : Note) (X : X4) :=
  K.sqrt |n.q| * p.xiCoord n.pitch X

def cuff (p : Plane) (n : Note) (s : K) :=
  K.sqrt (K.sqrt |n.q|) / K.sqrt (p.A s * p.ρ s)

def emitR (p : Plane) (n : Note) (a : K) (H : K → K) (X : X4) :=
  (a * cuff p n (X 3) * H (pointR p n X)) • KC.phase (p.phase n.lab n.spin X)

theorem basis_emit (p : Plane) (n : Note) :
    p.basis n = emitR p n 1 (Hermite.H n.level) := by
  funext x
  simp only [Plane.basis, Hermite.scaled, emitR, cuff, pointR, Plane.xiCoord, one_mul]
  rw [mul_div_right_comm]

section
variable [ArcTheory]

omit [ArcTheory] in
theorem d_phase (p : Plane) (l : Label) (s) (X : X4) :
    HasDifZ (fun t => p.phase l s (line X t)) 0 1
      (l.q * radialSlope p l.pitch X) := by
  have f (a b c : K) : HasDifZ (fun t => a + (b*t+c*(t*t))) 0 1 b := by
    have i := HasDifZ.id (x := (0 : K)) (v := 1)
    simpa using (HasDifZ.const a).add
      (((HasDifZ.const b).mul i).add ((HasDifZ.const c).mul (i.mul i)))
  simp_rw [line_phase]; exact f _ _ _

theorem d_h (p : Plane) (n : Note) (X : X4)
    (H : K → K) (h : ∀ x, HolAt H x) (b : K) :
    HasDifZ (fun t => b * H (pointR p n (line X t))) 0 1
      (b * ((K.sqrt |n.q| / p.ρ (X 3)) * difZ H (pointR p n X) 1)) := by
  let c := K.sqrt |n.q| / p.ρ (X 3)
  have d : HasDifZ (fun t => pointR p n (line X t)) 0 1 (c • (1:K)) := by
    have e (t) : pointR p n (line X t) = pointR p n X + c*t := by
      simp only [pointR, Plane.xiCoord, c, line_coord]
      ring
    simp_rw [e]
    simpa using! (HasDifZ.const (pointR p n X)).add ((HasDifZ.const c).mul (HasDifZ.id (x := 0) (v := 1)))
  simpa only [line_zero, (h _).difZ_dir_smul, zero_mul, zero_add] using!
    (HasDifZ.const b).mul (d.comp (h _))

variable [ElemTheory]

theorem momentumOp_emit
    (hr : ∀ s, p.ρ s ≠ 0) (hq : n.q ≠ 0) (a : K)
    (H : K → K) (h : ∀ x, HolAt H x) :
    momentumOp p n (emitR p n a H) =
      emitR p n (a * (n.q⁻¹ * K.sqrt |n.q|)) (fun x => difZ H x 1) := by
  funext x
  rw [momentumOp, Cal.D_zoom, ← difZ_line]
  change _ • (_ • difZ (fun t => emitR p n a H (line x t)) 0 1 - _) = _
  simp only [emitR, line_coord]
  rw [((d_h p n x H h _).smul (d_phase p n.lab n.spin x).phase).difZ, line_zero]
  rw [show n.lab.pitch = n.pitch from rfl, show n.lab.q = n.q from rfl]
  simp only [KC.smul_def]
  push_cast
  have q : (n.q : KC) ≠ 0 := by exact_mod_cast hq
  have r : (p.ρ (x 3) : KC) ≠ 0 := by exact_mod_cast hr _
  field_simp
  ring

theorem oscillator [FilterTheory] [TransferTheory] [ModeTheory]
    (hr : ∀ s, p.ρ s ≠ 0) (hN : 0 ≤ N) (n' : ClearNote N n) (x : X4) :
    momentumOp p n (momentumOp p n (p.basis n)) x =
      (p.xiCoord n.pitch x ^ 2 - energyOf n) • p.basis n x := by
  have q : n.q ≠ 0 := n'.ne
  have ha : |n.q| ≠ 0 := abs_ne_zero.mpr q
  have h := ModeTheory.hermite.regular n'.integral n'.nonneg hN n'.level
  rw [basis_emit, momentumOp_emit hr q _ _ h.holAt,
    momentumOp_emit hr q _ _ (h.difZ_dir _).holAt]
  have fac : (n.q⁻¹ * K.sqrt |n.q|)^2 = |n.q|⁻¹ := by
    rw [mul_pow, K.sq_sqrt (abs_nonneg _), inv_pow, ← sq_abs]
    field_simp
  rw [one_mul, ← sq, fac, emitR, emitR, smul_smul,
    ModeTheory.hermite.eigen n'.integral n'.nonneg]
  congr 1
  rw [show pointR p n x ^ 2 = |n.q| * p.xiCoord n.pitch x ^ 2 by
        rw [pointR, mul_pow, K.sq_sqrt (abs_nonneg _)], energyOf]
  field_simp

end

/-- Velocity and energyOf from phase space, relative to the toric data `l`. -/
def speed (p : Plane) (N : ℝ) (l : Label) (X k : X4) :=
  p.ρ (X 3) * (k 2 / (mon N*l.q) - radialSlope p l.pitch X)

def radius (p : Plane) (N : ℝ) (l : Label) (X k : X4) :=
  p.xiCoord l.pitch X ^ 2 + speed p N l X k ^ 2

section
variable [ArcTheory] [FilterTheory] [TransferTheory] [FourierTheory]
variable {P : Pole N X k}

theorem Pole.Read.momentumOp {f z} (read : P.Read r f z)
    (v : Venue p M X) (small : M ≤ N/2) (loud : Loud N n.lab) :
    P.Read r (momentumOp p n f)
      (fun a => (KC.I * (speed p N n.lab X k : KC)) * z a) := by
  have Q : Price 0 (mon N*n.q)⁻¹ := by
    simpa only [neg_zero, show n.lab.q = n.q from rfl] using loud.Q.inv.price
  have w := And.intro v.nonneg small
  have s := (read.echo w (v.slope (y := n.pitch) loud.pitch)).const_mul Price.I
  have d := (read.D 2).real Q
  simp only [smul_smul,
    show (mon N * n.q)⁻¹ * mon N = n.q⁻¹ by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (ExactPrice.mon N).ne_zero, mul_one]] at d
  convert! ((d.sub s).echo w v.ρ) using 1
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, speed,
    show n.lab.pitch = n.pitch from rfl, show n.lab.q = n.q from rfl]
  push_cast
  ring

theorem radius_basis [ModeTheory] [ElemTheory] {z}
    (v : Venue p M X) (small : M ≤ N/2) (n' : ClearNote N n)
    (hr : ∀ s, p.ρ s ≠ 0)
    (read : P.Read r (p.basis n) z) (hz : Low r z) :
    High 0 (radius p N n.lab X k - energyOf n) := by
  have rr := (read.momentumOp (n := n) v small n'.toLoud).momentumOp
    (n := n) v small n'.toLoud
  have e := energyOf_price (n := n) P.pos.le n'.charge.abs.low n'.level
  have xx := (v.z (y := n.pitch) n'.pitch).sq.sub (.const e)
  apply ((read.echo ⟨v.nonneg, small⟩ xx).sub rr).root_real hz
  · intro x; rw [oscillator hr P.pos.le n', sub_self]
  intro a
  rw [radius, show n.lab.pitch = n.pitch from rfl]
  push_cast
  rw [← mul_assoc (_*_) (_*_) (z a), mul_mul_mul_comm KC.I _ KC.I, KC.I_mul_I]
  ring

variable [ElemTheory] [PlaneTheory] [ModeTheory] [PacketTheory] [IntegrationTheory] [GenericTheory]

/-- Spectral invariants at any packet of a pure oscillator. -/
theorem basis_sound (hp : p.Valid M) (small : M ≤ N/2) (hx : Price 0 (X 2))
    (n' : ClearNote N n)
    (screen : Screen N (p.basis n) X)
    (h : Grab N (p.basis n) X k r) :
    (High 0 (char p X k) ↔ High 0 (mon N*p.Λ n)) ∧
    High 0 (radius p N n.lab X k - energyOf n) := by
  obtain ⟨P, q, _, lead⟩ := Pole.leading h screen
  have read := P.read screen lead.price
  have v := venue hp hx
  refine ⟨?_, radius_basis v small n' (fun s => (hp.ρ_pos s).ne') read lead.low⟩
  have b := (ModeTheory.spectral hp).basis (n := n) n'.ne n'.integral n'.nonneg
  obtain ⟨hb, hq⟩ := h.toric screen b.profile.flo
  have gap := v.pitch_gap (Blend.of_gap hb n'.B) (Blend.of_gap hq n'.Q.price)
    mem_disc_self P.price
  have eq := b.osc
  rw [n'.spin] at eq
  have d := dispersion v small n'.toLoud (n'.priceΛ hp P.pos.le) eq read lead.low
  have Q : ExactPrice 0 (2 * (mon N*n.q)) := by
    simpa only [zero_add, show n.lab.q = n.q from rfl] using two_unit.mul n'.Q
  exact Iff.trans (by rw [char_eq]; exact gap.high_iff)
    ((high_unit (v.unitPend X)).symm.trans ((high_cong d).trans (high_unit Q)))

end

/-! ## Windows and sounding -/

theorem disc_rate {q : K} (h : ExactPrice (-N) q) (x : K) :
    {t | High N (q * (t-x)^2)} = disc N x := by
  ext t
  rw [Set.mem_ofPred, mem_disc]
  constructor
  · intro g
    rw [← not_low_iff]
    intro l
    exact (h.low.mul (l.pow 2)) (g.mono (by push_cast; linarith only))
  · intro g
    exact (h.price.mul_high (g.pow (n := 2) (by decide))).mono (by push_cast; linarith only)

theorem within_rate {q : K} (h : ExactPrice (-N) q) (x : K) :
    Price (-N) (q*x^2) ↔ Price 0 x := by
  constructor
  · intro g
    by_contra f
    obtain ⟨a, ha, l⟩ := not_price_iff.mp f
    exact (h.low.mul (l.pow 2)) (g.high (by push_cast; linarith only [ha]))
  · intro g
    simpa using h.price.mul (g.pow 2)

theorem slice_of_hol {A : Type} [Arcs A] {f : X4 → A}
    (u : ∀ X, Hol f (disc N X)) (x s) :
    Hol (onSlice f) (disc N x ×ˢ disc N s) := by
  refine (u (section4 x s)).comp ?_ ?_
  · exact hol_pi_iff.mpr (Plane.byFour (.const _) (.const _) (.fst .id) (.snd .id))
  rintro y ⟨h, g⟩
  exact high_pi_iff.mpr (Plane.byFour (by simp [section4]) (by simp [section4]) h g)

theorem hol_of_slice {A : Type} [Arcs A] {f : X4 → A}
    (h : ∀ x s, Hol (onSlice f) (disc N x ×ˢ disc N s)) (X) :
    Hol (fun Y : X4 => f (section4 (Y 2) (Y 3))) (disc N X) :=
  (h (X 2) (X 3)).comp (f := fun Y : X4 => (Y 2, Y 3)) ((Hol.id.apply 2).pair (Hol.id.apply 3))
    (fun _ hx => ⟨(mem_disc.mp hx).apply _, (mem_disc.mp hx).apply _⟩)

variable {l : Label}

theorem Tone.wide {A R : Type} [Zero A] [Arcs A] [Reps A R] [SMul KC A] {f : X4 → A}
    (t : Tone N l f) (hq : ExactPrice (-N) l.q) : Wide N l f :=
  ⟨t.toProfile, fun _ hn => (within_rate hq _).mpr (t.support _ hn),
    fun x s => by rw [disc_rate hq]; exact slice_of_hol t.width.hol _ _⟩

section
variable [ElemTheory]

theorem Loud.holPh (loud : Loud N l) (X : X4) :
    Hol (fun Y => ph l (Y 0) (Y 1) 0) (disc N X) := by
  simp only [ph, mul_zero, add_zero]
  refine (UniformZ.phase.hol (l.b*X 0 + l.q*X 1)).comp
    (((Hol.const _).mul (.apply .id 0)).add ((Hol.const _).mul (.apply .id 1))) ?_
  intro Y h
  have d := mem_disc.mp h
  rw [mem_disc, add_sub_add_comm, ← mul_sub, ← mul_sub]
  simpa only [Pi.sub_apply, neg_add_cancel] using
    (loud.b.mul_high (d.apply 0)).add (loud.charge.price.mul_high (d.apply 1))

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
variable {f : X4 → A}

theorem Loud.hol (loud : Loud N l) (flo : Flo l f)
    (h : ∀ x s, Hol (onSlice f) (disc N x ×ˢ disc N s)) (X) : Hol f (disc N X) := by
  rw [funext flo.from_section]
  exact (loud.holPh X).smul' (hol_of_slice h X)

theorem tone_wide [Reps A R] (loud : Loud N l) (w : Wide N l f) : Tone N l f :=
  ⟨w.toProfile,
    ⟨w.reg.lifts, loud.hol w.flo (fun x s => by simpa only [disc_rate loud.charge] using w.hol x s)⟩,
    fun X hn => (within_rate loud.charge _).mp (w.within X hn)⟩

end

theorem Loud.fit (loud : Loud N l) (m : 0 ≤ M) (small : M ≤ N) : FitsWindow M N N l :=
  ⟨small, m.trans small, le_rfl, loud.ne, loud.offset⟩

theorem sector_shift {f} {h₀ h₁ k₀ k₁ : K} {L W L' W'}
    (old : p.Sector l h₀ k₀ L W f) (grow : L ≤ L') (grow' : W ≤ W')
    (a : Price (-L') (h₀-h₁)) (b : Price (-W') (k₀-k₁)) :
    p.Sector l h₁ k₁ L' W' f := by
  intro h k i r j u
  obtain ⟨x, y⟩ := old i r j u
  exact ⟨by simpa using (x.mono (neg_le_neg grow)).add a,
    by simpa using (y.mono (neg_le_neg grow')).add b⟩

theorem basis_tone [ModeTheory] [ElemTheory] (hp : p.Valid M) (small : M ≤ N)
    (hi : IntK n.level) (hn : 0 ≤ n.level)
    (h : Loud N n.lab) (spin : Price 0 n.spin) (level : Price (-N) n.level)
    (key : Price (-N) n.key) : Tone N n.lab (p.basis n) := by
  apply tone_wide h
  have s := ModeTheory.spectral hp
  rw [show Wide N n.lab = Window N N n.lab (A := KC) from rfl,
    s.window_iff (h.fit hp.nonneg small) (s.basis h.ne hi hn).profile]
  exact sector_shift (s.basis_sector h.ne hi hn spin)
    (hp.nonneg.trans small) small (by simpa using level) (by simpa using key)

theorem ClearNote.tone [ModeTheory] [ElemTheory] (hp : p.Valid M) (small : M ≤ N)
    (h : ClearNote N n) : Tone N n.lab (p.basis n) :=
  basis_tone hp small h.integral h.nonneg h.toLoud (by simp [h.spin]) h.level h.key

theorem ClearNote.price [ModeTheory] [PlaneTheory] (hp : p.Valid M)
    (pos : 0 ≤ N) (h : ClearNote N n) :
    Price (-N) (p.basis n) := by
  intro x
  have q : ExactPrice (-N) |n.q| := h.charge.abs
  have root := ((q.sqrt (abs_nonneg _)).sqrt (K.sqrt_nonneg _)).price
  have a := (hp.bounds.A_unit (x 3)).exactPrice
  have b := (hp.bounds.ρ_unit (x 3)).exactPrice
  have denom := (a.mul b).sqrt (mul_pos (hp.A_pos _) (hp.ρ_pos _)).le
  have H := ModeTheory.hermite.crude h.integral h.nonneg pos h.level
  exact (((root.mul (H _)).div denom.low).smul (Price.phase _)).mono (by linarith only [pos])

/-! ### Reading via spectral expansion -/

section
variable [IntegrationTheory]

theorem grid_price {a b : K} (hn : N ≤ 0) (h : Price N (b-a)) :
    Price N (gridBoxZ a b).mass := by
  rw [gridBoxZ_mass_k]
  apply (h.abs.add (Price.one.mono hn)).of_le (le_max_left _ _)
  refine max_le (add_nonneg (abs_nonneg _) zero_le_one) (add_le_add_left ?_ _)
  rw [sub_eq_add_neg]
  exact (add_le_add (K.floor_le _) (K.floor_le _)).trans (le_abs_self _)

theorem grid_price_pair {a b : K × K} (hn : N ≤ 0)
    (h : Price N (b.1-a.1)) (g : Price N (b.2-a.2)) :
    Price (N+N) (gridBoxZ a b).mass := by
  have e := gridBoxZ_prod (a := a) (b := b) (LiftsOn.const (1 : K))
  simp only [integralZ_const, smul_eq_mul, mul_one] at e
  rw [e]
  exact (grid_price hn h).mul (grid_price hn g)

theorem grab_grid [PacketTheory]
    {f : K × K → X4 → KC} (pos : 0 < N)
    (hl : LiftsOn (Function.uncurry f) (gridZ.set ×ˢ Set.univ))
    (c : K)
    (support : ∀ i x, CartInt i → f i x ≠ 0 →
      Price (-N) i.1 ∧ Price (-N) (c+i.2))
    (h : Grab N (fun x => ∫ᶻ i, f i x ∂gridZ) X k r) :
    ∃ i, CartInt i ∧ Grab N (f i) X k (r+4*N) := by
  let R := mon (-2*N)
  let a := (-R, -R-c)
  let b := (R, R-c)
  have price : Price (-2*N) (R - -R) := (Price.mon _).sub (Price.mon _).neg
  have mass := grid_price_pair (a := a) (b := b) (by linarith) price
    (by simpa only [a, b, sub_sub_sub_cancel_right])
  have h' : Grab N (fun x => ∫ᶻ i, f i x ∂gridBoxZ a b) X k r := by
    refine h.congr fun x _ => gridZ_eq_gridBoxZ ?_ ?_
    · exact hl.comp (.pair .id (.const x)) (fun _ hx => ⟨hx, trivial⟩)
    intro i hi ne
    obtain ⟨h₁, h₂⟩ := support i x hi ne
    have lt : -2*N < -N := by linarith
    obtain ⟨l, u⟩ := abs_le.mp (price_mon_all_iff.mp h₁ _ lt).le
    obtain ⟨l', u'⟩ := abs_le.mp (price_mon_all_iff.mp h₂ _ lt).le
    rw [mem_gridBoxZ_set, Cart.le_prod, Cart.le_prod]
    exact ⟨hi, ⟨fun _ => l, fun _ => sub_le_iff_le_add'.mpr l'⟩, fun _ => u, fun _ => le_sub_iff_add_le'.mpr u'⟩
  obtain ⟨i, hi, h⟩ := h'.integral
    (hl.mono fun _ hx => ⟨(mem_gridBoxZ_set.mp hx.1).1, trivial⟩) mass
  exact ⟨i, (mem_gridBoxZ_set.mp hi).1, h.mono (by linarith)⟩

end

structure Chord (l : Label) (n : Note) : Prop where
  syn : n.lab.Syn l
  integral : IntK n.level
  nonneg : 0 ≤ n.level
  spin : n.spin = 0

namespace Chord

theorem fst (h : Chord l n) : n.1 = l.1 := h.syn.1
theorem key (h : Chord l n) : IntK (n.key - l.ell) := h.syn.2

theorem sector {f} {a b L W} (h : Chord l n)
    (s : p.Sector l a b L W f) (ne : p.coeff n f ≠ 0) :
    Price (-L) (n.level-a) ∧ Price (-W) (n.key-b) :=
  s h.integral h.nonneg h.key (by rw [← h.fst, ← h.spin]; exact ne)

theorem clear {f} (h : Chord l n) (loud : Loud N l)
    (s : p.Sector l 0 0 N N f) (ne : p.coeff n f ≠ 0) : ClearNote N n := by
  obtain ⟨x, y⟩ := h.sector s ne
  rw [sub_zero] at x y
  refine ⟨⟨?_, ?_⟩, h.integral, h.nonneg, h.spin, y, x⟩
  · simpa only [Label.q, h.syn.1] using loud.charge
  · simpa only [Label.pitch, Label.q, Label.b, h.syn.1] using loud.pitch

end Chord

theorem level_nonneg {x} (ne : p.basis n x ≠ 0) : 0 ≤ n.level := by
  by_contra! bad
  simp [Plane.basis, Hermite.scaled, Hermite.H, bad] at ne

theorem tone_sector [ModeTheory] (hp : p.Valid M) (small : M ≤ N)
    (loud : Loud N l) {f} (t : Tone N l f) :
    p.Sector l 0 0 N N f :=
  ((ModeTheory.spectral hp).window_iff (loud.fit hp.nonneg small) t.toProfile).mp
    (t.wide loud.charge)

/-- A costly packet requires a costly spectral coefficient whose basis
element has a packet there too. -/
theorem sounded [IntegrationTheory] [PacketTheory] [PlaneTheory] [ElemTheory] [ModeTheory]
    (hp : p.Valid M) (pos : 0 < N) (small : M ≤ N)
    (loud : Loud N l) {f : X4 → KC} (t : Tone N l f)
    (h : Grab N f X k r) :
    ∃ n, Chord l n ∧ ClearNote N n ∧ ¬Price (r+5*N) (p.coeff n f) ∧
      ∃ r', Grab N (p.basis n) X k r' := by
  have s := ModeTheory.spectral hp
  have a := s.analysis loud.ne t.toProfile 0
  let note (i : K × K) : Note := (l.1, 0, i.1, l.ell+i.2)
  let g i x := p.coeff (note i) f * p.basis (note i) x
  have chord (i) (hi : CartInt i) (ne : g i ≠ 0) :
      Chord l (note i) ∧ ClearNote N (note i) := by
    obtain ⟨x, nx⟩ := Function.ne_iff.mp ne
    change _ * _ ≠ 0 at nx
    obtain ⟨c, b⟩ := mul_ne_zero_iff.mp nx
    rw [cartInt_prod, cartInt_k, cartInt_k] at hi
    have syn : (note i).lab.Syn l := by
      refine ⟨rfl, ?_⟩
      change IntK (l.ell+i.2-l.ell)
      simpa using hi.2
    have d : Chord l (note i) := ⟨syn, hi.1, level_nonneg b, rfl⟩
    exact ⟨d, d.clear loud (tone_sector hp small loud t) c⟩
  let S := (gridZ : MeasureZ (K × K)).set ×ˢ (Set.univ : Set X4)
  have lift : LiftsOn (Function.uncurry g) S := by
    have m : LiftsOn (fun z => (z.1.1, l.ell+z.1.2)) S :=
      .pair (.fst (.fst .id)) (.add (.const _) (.snd (.fst .id)))
    have int (z) (hz : z ∈ S) : IntK z.1.1 := cartInt_k.mp (cartInt_prod.mp hz.1).1
    exact (a.lifts_coeff.comp m (fun _ hz => int _ hz)).mul (s.lifts_basis.comp
      (.pair (.pair (.const l.1) (.pair (.const 0) m)) (.snd .id))
      (fun _ hz => ⟨loud.ne, int _ hz⟩))
  obtain ⟨i, hi, hg⟩ := grab_grid pos lift l.ell
    (fun i x hi nx =>
      let cleared := (chord i hi (fun e => nx (congrFun e x))).2
      ⟨cleared.level, cleared.key⟩)
    (h.congr fun x _ => (a.expand x).symm)
  have ne : g i ≠ 0 := by intro e; rw [e] at hg; exact hg.zero
  obtain ⟨d, cleared⟩ := chord i hi ne
  obtain ⟨q, hq⟩ := exists_price (p.coeff (note i) f)
  refine ⟨_, d, cleared, ?_, _, Grab.scalar hg hq⟩
  intro low
  obtain ⟨x, _, bad⟩ := (Grab.scalar hg low).point
    (Screen.of_uniform (cleared.tone hp small).width X)
  exact bad ((cleared.price hp pos.le x).mono (by linarith only))

/-! ## Symmetric probes -/

open scoped Matrix ComplexConjugate

theorem Tone.entry {u : MF} (t : Tone N l u) (i j) :
    Tone N l (fun x => u x i j) :=
  ⟨t.toProfile.entry _ _, t.width.entry _ _,
    fun x h => t.support x (fun e => h (by rw [e]; rfl))⟩

theorem Tone.matrix {u : MF} (t : ∀ i j, Tone N l (fun x => u x i j)) :
    Tone N l u := by
  refine ⟨.matrix (fun i j => (t i j).toProfile), .matrix (fun i j => (t i j).width), ?_⟩
  intro x h
  by_contra no
  apply h
  refine Matrix.ext fun i j => ?_
  by_contra e
  exact no ((t i j).support x e)

theorem Tone.syn {A R : Type} [Zero A] [Arcs A] [Reps A R] [SMul KC A]
    {f : X4 → A} (t : Tone N l f) {l'} (s : l.Syn l') : Tone N l' f :=
  ⟨t.toProfile.syn s, t.width, t.support⟩

def weight (p : Plane) (a s : K) : KC := (a * (p.A s * p.clockRate s) : K)

def tick (i j k l : Fin 4) : K := if k = i ∧ l = j then 1 else 0

def dyad (i j k l : Fin 4) : K := 2⁻¹ * (tick i j k l + tick j i k l)

def probe (p : Plane) (n : Note) (i j : Fin 4) : MF :=
  fun x => Matrix.of fun k l => weight p (dyad i j k l) (x 3) * p.basis n x

theorem dyad_price (i j k l) : Price 0 (dyad i j k l) := by
  have h i j : Price 0 (tick i j k l) := by unfold tick; split; exact .one; exact .zero
  simpa only [neg_zero, zero_add, dyad] using two_unit.inv.price.mul ((h i j).add (h j i))

theorem dyad_sum (i j) (f : KM) (h : f.IsSymm) :
    ∑ k, ∑ l, (dyad i j k l : KC) * f k l = f i j := by
  have hh (i j) : ∑ k, ∑ l, (tick i j k l : KC) * f k l = f i j := by
    have e k l : (tick i j k l : KC) * f k l =
        if l = j then (if k = i then f k l else 0) else 0 := by
      by_cases a : l = j <;> by_cases b : k = i <;> simp [tick, a, b]
    simp [e]
  simp only [dyad, KC.ofK_mul, KC.ofK_add, mul_assoc, add_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, hh]
  rw [h.apply i j]
  push_cast
  ring

theorem sym_probe (p : Plane) (n : Note) (i j) : SymF (probe p n i j) := by
  intro x
  refine Matrix.IsSymm.ext fun k l => ?_
  have e i j : tick i j l k = tick j i k l := by simp only [tick, and_comm]
  simp only [probe, Matrix.of_apply, dyad]
  rw [e, e, add_comm]

theorem listen_probe (p : Plane) (n : Note) (i j)
    {u : MF} (h : SymF u) :
    listen (probe p n i j) u = p.coeff n (fun x => u x i j) := by
  unfold listen couple Plane.coeff
  congr 1
  funext x
  dsimp only
  rw [← dyad_sum _ _ _ (h x), KC.smul_def,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change conj (weight p (dyad i j k l) (x 3) * p.basis n x) * u x k l = _
  rw [map_mul, weight, KC.conj_ofK, KC.ofK_mul]
  ring

section
variable [PlaneTheory]

theorem clock_unit (hp : p.Valid M) (s) :
    ExactPrice 0 (p.Φ * p.ρ s ^ 2) := by
  simpa using hp.bounds.Φ.exactPrice.mul ((hp.bounds.ρ_unit s).exactPrice.pow 2)

theorem weight_price (hp : p.Valid M) {a} (ha : Price 0 a) (s) :
    Price 0 (weight p a s) := by
  have h := (hp.bounds.A_unit s).price.mul
    (Price.one.div (clock_unit hp s).low)
  simpa only [weight, Plane.clockRate, sub_zero, add_zero] using (ha.mul h).ofK

theorem weight_reg [ArcTheory] (hp : p.Valid M) (a) :
    UniformZ M (weight p a) :=
  ((UniformZ.const a).mul' (hp.A_reg.uniform.mul' ((UniformZ.const 1).div
    ((UniformZ.const p.Φ).mul' (hp.ρ_reg.uniform.pow 2)) (clock_unit hp)))).ofK

end

theorem weight_per (hp : p.Valid M) (a s i) (hi : IntK i) :
    weight p a (s + i * (2*K.pi)) = weight p a s := by
  simp only [weight, Plane.clockRate, hp.A_reg.periodic s i hi, hp.ρ_reg.periodic s i hi]

theorem weight_still (hp : p.Valid M) (a) : Still (fun x => weight p a (x 3)) := by
  intro x y u i hi
  rw [shift4, mul_comm _ i]
  exact weight_per hp a (x 3) _ hi

theorem sector_syn {f} {h k' L W} (s : p.Sector l h k' L W f)
    {l'} (syn : l.Syn l') : p.Sector l' h k' L W f := by
  intro x y i r j c
  apply s i r _ (by rw [syn.1]; exact c)
  simpa only [Label.ell, sub_add_sub_cancel] using j.add syn.symm.2

theorem weight_field [PlaneTheory] [ArcTheory] (hp : p.Valid M) (a) :
    UniformZ M (fun x : X4 => weight p a (x 3)) :=
  (weight_reg hp a).comp (.apply .id _) (fun _ _ hx => (mem_disc.mp hx).apply 3)

/-- A probing density for a spectral component. -/
structure Mic (p : Plane) (M N : ℝ) (l : Label) (n : Note) (u : MF) : Prop where
  tone : Tone N l u
  sector : p.MatrixSector l n.level n.key 0 M u
  sym : SymF u
  price : Price (-N) u

theorem ClearNote.mic [PlaneTheory] [ArcTheory] [ModeTheory] [ElemTheory]
    (hp : p.Valid M) (small : M ≤ N)
    (h : ClearNote N n) (syn : n.lab.Syn l) (i j) :
    Mic p M N l n (probe p n i j) := by
  have t := h.tone hp small
  constructor
  · apply Tone.syn _ syn
    apply Tone.matrix
    intro k l'
    have g := weight_field hp (dyad i j k l')
    refine ⟨t.toProfile.still_mul (weight_still hp _) (.of_uniform g),
      (g.mono' small).mul' t.width, fun x hx => t.support x (fun e => hx ?_)⟩
    simp [probe, e]
  · intro k l'
    apply sector_syn _ syn
    have s := ModeTheory.spectral hp
    have reg := s.region h.ne t.toProfile le_rfl le_rfl
      (s.basis_sector h.ne h.integral h.nonneg (by simp [h.spin]))
    exact reg.angle_mul _ (weight_reg hp _) (weight_per hp _)
  · exact sym_probe _ _ _ _
  · intro x k l'
    exact ((weight_price hp (dyad_price _ _ _ _) _).mul
      (h.price hp (hp.nonneg.trans small) x)).mono (by simp)

/-! ## Reading both ways -/

def Null (p : Plane) (X k : X4) : Prop := High 0 (char p X k)

def Quiet (p : Plane) (N : ℝ) (n : Note) : Prop := High 0 (mon N * p.Λ n)

/-- Radius relative to a level. -/
def Round (p : Plane) (N : ℝ) (l : Label) (a : K) (X k : X4) : Prop :=
  High 0 (radius p N l X k - (2*a+1) / |l.q|)

/-- Invariants read on a packet. -/
structure Mark (p : Plane) (N : ℝ) (l : Label) (n : Note) (X k : X4) : Prop where
  null : Null p X k ↔ Quiet p N n
  round : Round p N l n.level X k

structure Stereo (p : Plane) (M N : ℝ) (l : Label) : Prop extends Loud N l where
  plane : p.Valid M
  pos : 0 < N
  width : M ≤ N/2

namespace Stereo

theorem gap (s : Stereo p M N l) : M < N :=
  s.width.trans_lt (half_lt_self s.pos)

variable {u : MF}

section
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]
variable [PacketTheory] [PlaneTheory] [ElemTheory] [ModeTheory] [FourierTheory]

/-- Read off a spectral component at a packet. -/
theorem capture (s : Stereo p M N l)
    (t : Tone N l u) (hx : Price 0 (X 2)) (h : GrabM N u X k r) :
    ∃ n, Chord l n ∧ ClearNote N n ∧ Mark p N l n X k ∧
      ∃ i j, ¬Price (r+5*N) (p.coeff n (fun x => u x i j)) := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨n, c, hc, bad, _, grab⟩ :=
    sounded s.plane s.pos s.gap.le s.toLoud (t.entry i j) h
  obtain ⟨e, d⟩ := basis_sound s.plane s.width hx hc
    (Screen.of_uniform (hc.tone s.plane s.gap.le).width X) grab
  refine ⟨n, c, hc, ⟨e, ?_⟩, i, j, bad⟩
  change High 0 (radius p N n.lab X k - (2*n.level+1)/|n.lab.q|) at d
  simpa only [Round, radius, speed, Label.pitch, Label.b, Label.q, c.syn.1] using d

/-- Probe detecting a component. -/
theorem listen (s : Stereo p M N l)
    (t : Tone N l u) (sym : SymF u) (hx : Price 0 (X 2)) (h : GrabM N u X k r) :
    ∃ n, Chord l n ∧ ClearNote N n ∧ Mark p N l n X k ∧
      ∃ v, Mic p M N l n v ∧ ¬Price (r+5*N) (listen v u) := by
  obtain ⟨n, c, hc, m, i, j, bad⟩ := s.capture t hx h
  exact ⟨n, c, hc, m, _, hc.mic s.plane s.gap.le c.syn i j,
    by rwa [listen_probe _ _ _ _ sym]⟩

end
end Stereo

theorem Round.iff (loud : Loud N l) {a b}
    (h : Round p N l a X k) :
    Round p N l b X k ↔ High (-N) (a-b) := by
  let f (u : K) := (2*u+1)/|l.q|
  have e : f a - f b = 2*(a-b)*|l.q|⁻¹ := by unfold f; ring
  have q := loud.charge.abs
  constructor
  · intro g
    have h : High 0 (f a - f b) := High.sub_trans (High.sub_symm h) g
    rw [e] at h
    have d : High (-N) (2*(a-b)) := by
      simpa only [zero_add, mul_assoc, inv_mul_cancel₀ q.ne_zero, mul_one] using h.mul_price q.price
    simpa using two_unit.inv.price.mul_high d
  · intro g
    have d : High 0 (f a - f b) := by
      rw [e]
      simpa using (two_unit.price.mul_high g).mul_price q.inv.price
    exact High.sub_trans h d

theorem detune (p : Plane) {n m : Note} (e : n.1 = m.1) :
    p.Λ n - p.Λ m = (n.key-m.key) + (n.spin-m.spin)*p.Ω +
      |m.q|/m.q*p.Φ*(n.level-m.level) := by
  simp only [Λ_formula, Plane.tune, Note.lab, Label.ell, Label.b, Label.q, Note.q, e]
  ring

theorem quiet_change [PlaneTheory] (hp : p.Valid M) (pos : 0 < N) {m : Note}
    (e : n.1 = m.1) (q : ExactPrice (-N) m.q)
    (spin : Price 0 (n.spin-m.spin)) (level : High (-N) (n.level-m.level))
    (key : High (-N) (n.key-m.key)) :
    Quiet p N n ↔ Quiet p N m := by
  have rate : Price 0 (|m.q|/m.q*p.Φ) := by
    simpa using (q.abs.price.div q.low).mul hp.bounds.Φ.price
  have v : High (-N) (p.Λ n - p.Λ m) := by
    rw [detune _ e]
    refine (key.add ((spin.mul hp.bounds.Ω.price).high (by simpa))).add ?_
    simpa using rate.mul_high level
  apply high_cong
  rw [← mul_sub]
  simpa using (Price.mon N).mul_high v

namespace Stereo
variable {u : MF}
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]
variable [PacketTheory] [PlaneTheory] [ElemTheory] [ModeTheory] [FourierTheory]

/-- Just controlling radius. -/
theorem round (s : Stereo p M N l)
    (t : Tone N l u) {a b L W} (Lsmall : L < N)
    (sector : p.MatrixSector l a b L W u) :
    Pure N (Round p N l a) u := by
  intro _ _ _ hx h
  obtain ⟨n, c, _, m, i, j, bad⟩ := s.capture t hx h
  obtain ⟨gap, _⟩ := c.sector (sector i j) (fun e => bad (e.symm ▸ Price.zero))
  exact (m.round.iff s.toLoud).mpr (gap.high (neg_lt_neg Lsmall))

/-- A narrow oscillator sector fixes both invariants. -/
theorem fixed (s : Stereo p M N l)
    (t : Tone N l u)
    (e : n.1 = l.1) (spin : Price 0 n.spin)
    (sector : p.MatrixSector l n.level n.key 0 M u) :
    Pure N (Mark p N l n) u := by
  intro _ _ _ hx h
  obtain ⟨k, c, _, m, i, j, bad⟩ := s.capture t hx h
  obtain ⟨hl, hk⟩ := c.sector (sector i j) (fun e => bad (e.symm ▸ Price.zero))
  have hl := hl.high (neg_lt_neg s.pos)
  refine ⟨m.null.trans ?_, (m.round.iff s.toLoud).mpr hl⟩
  apply quiet_change s.plane s.pos (c.fst.trans e.symm) _ _ hl
    (hk.high (neg_lt_neg s.gap))
  · rw [Note.q, e]
    exact s.charge
  · rw [c.spin]
    exact Price.zero.sub spin

end Stereo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
