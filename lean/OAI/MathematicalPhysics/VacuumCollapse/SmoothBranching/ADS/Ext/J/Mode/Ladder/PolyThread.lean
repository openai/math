module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolyCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI

/-!
# Angle threads and classical symbols

Preparations for the joint ladder calculation.

* `Thread` tracks an angular coefficient: its regularity, price
  and Floquet twist for the additional tag.
* We do some of the classical calculus, in phase space, in
  particular for the rotation harmonics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom]

theorem ph_mute (ℓ y u k : K) :
    ph (mute ℓ) y u k = KC.wave (ℓ * k) := by
  simp [ph, mute, Label.b, Label.q, Label.ell, KC.wave]

variable [Request] [Design] [Forecast] {g : Setup}

structure Thread (g : Setup) (ℓ : K) (d : ℕ) (a : K → KC) : Prop where
  reg : Reg a
  twist (t j : K) (hj : IntK j) : a (t + 2 * K.pi * j) = KC.wave (ℓ * j) * a t
  unif (h : g.tight) : UniformZ g.w a
  price (h : g.tight) : Price (g.fee d) a

namespace Thread

variable {ℓ ℓ' : K} {d e : ℕ} {a b : K → KC}

theorem cong (ha : Thread g ℓ d a) (h : ∀ t, a t = b t) : Thread g ℓ d b :=
  funext h ▸ ha

theorem mono (ha : Thread g ℓ d a) (h : d ≤ e) : Thread g ℓ e a :=
  { ha with price := fun ht => (ha.price ht).mono (g.fee_anti h) }

theorem zero : Thread g ℓ d (fun _ => 0) :=
  ⟨.const _, by simp, fun _ => .const _, fun _ => .zero⟩

theorem const₀ {z : KC} (h : Price 0 z) : Thread g 0 d (fun _ => z) :=
  ⟨.const _, by simp, fun _ => .const _, fun _ _ => h.mono (g.fee_nonpos _)⟩

theorem one : Thread g 0 d (fun _ => 1) := .const₀ .one

theorem add (ha : Thread g ℓ d a) (hb : Thread g ℓ d b) :
    Thread g ℓ d (fun t => a t + b t) where
  reg := ha.reg.add hb.reg
  twist t j hj := by rw [ha.twist t j hj, hb.twist t j hj, mul_add]
  unif h := (ha.unif h).add' (hb.unif h)
  price h := (ha.price h).add (hb.price h)

theorem neg (ha : Thread g ℓ d a) : Thread g ℓ d (fun t => -a t) where
  reg := ha.reg.neg
  twist t j hj := by rw [ha.twist t j hj, mul_neg]
  unif h := (ha.unif h).neg'
  price h := (ha.price h).neg

theorem sub (ha : Thread g ℓ d a) (hb : Thread g ℓ d b) :
    Thread g ℓ d (fun t => a t - b t) :=
  (ha.add hb.neg).cong fun _ => (sub_eq_add_neg ..).symm

theorem mul (ha : Thread g ℓ d a) (hb : Thread g ℓ' e b) :
    Thread g (ℓ + ℓ') (d + e) (fun t => a t * b t) where
  reg := ha.reg.mul hb.reg
  twist t j hj := by
    rw [ha.twist t j hj, hb.twist t j hj, add_mul, KC.wave_add, mul_mul_mul_comm]
  unif h := (ha.unif h).mul' (hb.unif h)
  price h := by
    rw [g.fee_add]
    exact (ha.price h).mul (hb.price h)

theorem mul0 (ha : Thread g ℓ d a) (hb : Thread g 0 0 b) :
    Thread g ℓ d (fun t => a t * b t) := by
  simpa using ha.mul hb

theorem flo (ha : Thread g ℓ d a) : Flo (mute ℓ) (fun X => a (X 3)) := by
  intro X y u j hj
  rw [ph_mute]
  exact ha.twist _ j hj

theorem dif [ArcTheory] [TransferTheory] [FilterTheory] (ha : Thread g ℓ d a) :
    Thread g ℓ (d + 1) (fun t => difZ a t 1) where
  reg := ha.reg.difZ_dir _
  unif h := (ha.unif h).difZ_dir _
  price h := by
    rw [g.fee_add, g.fee_one, ← sub_eq_add_neg]
    simpa only [add_zero] using (ha.unif h).price_difZ (ha.price h) .one
  twist t j hj := by
    refine Eq.trans ?_ ((ha.reg.holAt t).difZ_linear (LinearMap.mulLeft K (KC.wave (ℓ * j))) 1)
    refine difZ_congr_line (.of_forall fun b => ?_)
    rw [add_right_comm, ha.twist _ _ hj]
    rfl

end Thread

/-! ## Supply from the plane -/

namespace Setup

variable (g : Setup)

abbrev p := g.s.toPlane
abbrev narrow := g.s.fy g.s.geom

theorem hp : g.p.Valid g.narrow := g.valid.frame.plane

theorem wide : g.narrow ≤ g.w := by eprice [g.s.weight_pos]

variable [PlaneTheory]

theorem calculus : g.p.Calculus g.narrow := PlaneTheory.calculus g.hp
theorem bounds : g.p.Bounds := PlaneTheory.bounds g.hp

theorem exactA (t : K) : ExactPrice 0 (g.p.A t) := (g.bounds.A_unit t).exactPrice
theorem exactρ (t : K) : ExactPrice 0 (g.p.ρ t) := (g.bounds.ρ_unit t).exactPrice
theorem exactΦ : ExactPrice 0 g.p.Φ := g.bounds.Φ.exactPrice

end Setup

/-- Convenient zeroth-cost, untwisted building block. -/
structure Seed (g : Setup) (a : K → K) : Prop where
  unif : UniformZ g.narrow a
  wraps : Plane.Wraps a
  price : Price 0 a

namespace Seed

variable {a b : K → K}

theorem wide (h : Seed g a) : UniformZ g.w a := h.unif.mono' g.wide

theorem periodic (h : Seed g a) (t j : K) (hj : IntK j) : a (t + 2 * K.pi * j) = a t := by
  rw [mul_comm _ j]
  exact h.wraps _ _ hj

theorem thread (h : Seed g a) : Thread g 0 0 (fun t => a t) where
  reg := .of_uniform h.unif.ofK
  twist t j hj := by simp [h.periodic t j hj]
  unif _ := h.wide.ofK
  price _ := by
    rw [g.fee_zero]
    exact fun t => (h.price t).ofK

theorem const {z : K} (h : Price 0 z) : Seed g (fun _ => z) :=
  ⟨.const _, fun _ _ _ => rfl, fun _ => h⟩

theorem mul (ha : Seed g a) (hb : Seed g b) : Seed g (fun t => a t * b t) where
  unif := ha.unif.mul' hb.unif
  wraps t j hj := by beta_reduce; rw [ha.wraps _ _ hj, hb.wraps _ _ hj]
  price t := by simpa using (ha.price t).mul (hb.price t)

theorem sq (ha : Seed g a) : Seed g (fun t => a t ^ 2) := by
  simpa only [pow_two] using ha.mul ha

theorem inv [ArcTheory] (ha : Seed g a) (hex : ∀ t, ExactPrice 0 (a t)) :
    Seed g (fun t => (a t)⁻¹) where
  unif := ha.unif.inv hex
  wraps t j hj := by beta_reduce; rw [ha.wraps _ _ hj]
  price t := by simpa using (hex t).inv.price

theorem div [ArcTheory] (ha : Seed g a) (hb : Seed g b) (hex : ∀ t, ExactPrice 0 (b t)) :
    Seed g (fun t => a t / b t) := by
  simpa only [div_eq_mul_inv] using ha.mul (hb.inv hex)

theorem of_plane (h : Plane.Reg a g.narrow) (l : Plane.LimitedSix a) :
    Seed g a :=
  ⟨h.uniform, h.wraps, fun t => (l.value t).price⟩

theorem of_dif [ArcTheory] [TransferTheory] [FilterTheory]
    (h : Plane.Reg a g.narrow) (l : Plane.LimitedSix a) :
    Seed g (fun t => difZ a t 1) :=
  ⟨h.uniform.difZ_dir 1, h.dif_periodic, fun t => (l.dif t).price⟩

end Seed

namespace Setup

variable [PlaneTheory] (g : Setup)

theorem seedA : Seed g g.p.A := .of_plane g.hp.A_reg g.bounds.A

theorem seedB : Seed g g.p.B := .of_plane g.hp.B_reg g.bounds.B

theorem seedC : Seed g g.p.C := .of_plane g.hp.C_reg g.bounds.C

theorem seedρ : Seed g g.p.ρ := .of_plane g.hp.ρ_reg g.bounds.ρ

theorem seedξ : Seed g g.p.ξ := .of_plane g.hp.ξ_reg g.bounds.ξ

theorem seedd : Seed g g.p.d := .of_plane g.calculus.d g.bounds.d

theorem seedk : Seed g g.p.k := .of_plane g.calculus.k g.bounds.k

theorem seedD : Seed g g.p.D :=
  ⟨g.calculus.D_uniform, g.calculus.D_periodic, fun t => (g.bounds.D.value t).price⟩

theorem exactClockDen (t : K) : ExactPrice 0 (g.p.Φ * g.p.ρ t ^ 2) := by
  simpa using g.exactΦ.mul ((g.exactρ t).pow 2)

theorem exactClock (t : K) : ExactPrice 0 (g.p.clockRate t) := by
  simpa [Plane.clockRate] using (g.exactClockDen t).inv

variable [ArcTheory]

theorem seedA_inv : Seed g (fun t => (g.p.A t)⁻¹) := g.seedA.inv g.exactA
theorem seedρ_inv : Seed g (fun t => (g.p.ρ t)⁻¹) := g.seedρ.inv g.exactρ
theorem seedBA : Seed g (fun t => g.p.B t / g.p.A t) := g.seedB.div g.seedA g.exactA

theorem seedClock : Seed g g.p.clockRate :=
  (Seed.const Price.one).div ((Seed.const g.exactΦ.price).mul g.seedρ.sq) g.exactClockDen

variable [TransferTheory] [FilterTheory]

theorem seedA' : Seed g (fun t => difZ g.p.A t 1) :=
  .of_dif g.hp.A_reg g.bounds.A

theorem seedρ' : Seed g (fun t => difZ g.p.ρ t 1) :=
  .of_dif g.hp.ρ_reg g.bounds.ρ

theorem seedξ' : Seed g (fun t => difZ g.p.ξ t 1) :=
  .of_dif g.hp.ξ_reg g.bounds.ξ

end Setup

end

/-! ## Rotation harmonics and their coefficients -/

section

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom]

def ζ (p : Plane) (z : PathPoint) : K :=
  z.X - z.y * p.d z.t

def radius2 (p : Plane) (z : PathPoint) : K :=
  ζ p z ^ 2 + z.V ^ 2

/-- Classical parameter values. -/
def face (p : Plane) (z : PathPoint) : Knobs :=
  ![z.y, radius2 p z, 0, 0]

/-- For sign a: elementary harmonic. -/
def color (p : Plane) (a : ℤ) (z : PathPoint) : KC :=
  (ζ p z : KC) + KC.I * a * z.V

/-- Pure rotation harmonic: |m|-th power of (ζ ± iV). -/
def harmonic (p : Plane) (m : ℤ) (z : PathPoint) : KC :=
  outwardRec 1 (fun _ a h => color p a z * h) m

theorem harmonic_zero (p : Plane) (z : PathPoint) : harmonic p 0 z = 1 :=
  outwardRec_zero ..

theorem harmonic_out (p : Plane) {m a : ℤ} (ha : Step a) (he : Outward m a) (z : PathPoint) :
    harmonic p (m + a) z = color p a z * harmonic p m z :=
  outwardRec_add _ _ ha he

theorem color_mul_harmonic (p : Plane) {a : ℤ} (ha : Step a) (m : ℤ) (z : PathPoint) :
    color p a z * harmonic p m z = along m a (face p z) * harmonic p (m + a) z := by
  unfold along
  split
  next he => rw [harmonic_out p ha he, KC.ofK_one, one_mul]
  next he =>
    have back := harmonic_out p ha.neg (ha.back he) z
    rw [add_neg_cancel_right] at back
    rw [back, ← mul_assoc]
    congr 1
    have : radicand m a (face p z) = radius2 p z := by
      unfold radicand face
      simp
    rw [this]
    unfold radius2 color
    push_cast
    have h : (a : KC) ^ 2 = 1 := by rcases ha with rfl | rfl <;> simp
    linear_combination
      - (a : KC) ^ 2 * (z.V : KC) ^ 2 * KC.I_sq +
        (z.V : KC) ^ 2 * h

private theorem spatial (p : Plane) {X y V : K → K} (t : K)
    (hx : LowDegree 1 X) (hy : LowDegree 1 y) (hv : LowDegree 1 V) :
    let z : K → PathPoint := fun u => ((X u, t), y u, V u)
    LowDegree 2 (fun u => face p (z u)) ∧
    ∀ m : ℤ, LowDegree m.natAbs (fun u => harmonic p m (z u)) := by
  intro z
  have hz : LowDegree 1 (fun u => ζ p (z u)) := hx.sub (hy.mul_const (p.d t))
  constructor
  · refine LowDegree.pi fun i => ?_
    fin_cases i
    · exact hy.mono (by decide)
    · exact (hz.pow 2).add (hv.pow 2)
    · exact .const 0
    · exact .const 0
  · intro m
    induction m using outward_induction with
    | zero =>
      simp only [harmonic_zero]
      exact .const _
    | step m a ha he ih =>
      simp only [harmonic_out p ha he]
      rw [he, Nat.add_comm]
      exact ((hz.map (Algebra.linearMap K KC)).add
        ((hv.map (Algebra.linearMap K KC)).const_mul _)).mul ih

def angleShift (z : PathPoint) (j : K) : PathPoint :=
  ((z.X, z.t + 2 * K.pi * j), z.y, z.V)

variable [Request] [Design] [Forecast] {g : Setup}

/-- Bounds on a classical symbol built by the ladder calculus. -/
structure Symbol (g : Setup) (ℓ : K) (d : ℕ) (S : Response) : Prop where
  reg : Reg S
  twist (z : PathPoint) (j : K) (hj : IntK j) : S (angleShift z j) = KC.wave (ℓ * j) * S z
  perch : Perch (3 * d) S
  unif (h : g.tight) : UniformZ g.w S
  price (h : g.tight) (z : PathPoint) (hz : z.Fits) : Price (g.fee (2 * d)) (S z)

theorem Symbol.add {ℓ d} {S T : Response} (hs : Symbol g ℓ d S) (ht : Symbol g ℓ d T) :
    Symbol g ℓ d (fun z => S z + T z) where
  reg := hs.reg.add ht.reg
  twist z j hj := by rw [hs.twist _ _ hj, ht.twist _ _ hj, mul_add]
  perch := {
    x _ _ _ := (hs.perch.x ..).add (ht.perch.x ..)
    pitch _ _ _ := (hs.perch.pitch ..).add (ht.perch.pitch ..)
    velocity _ _ _ := (hs.perch.velocity ..).add (ht.perch.velocity ..) }
  unif h := (hs.unif h).add' (ht.unif h)
  price h z hz := (hs.price h z hz).add (ht.price h z hz)

namespace Setup

variable [PlaneTheory] (g : Setup)

theorem unif_ζ : UniformZ g.w (ζ g.p) :=
  .sub' UniformZ.id.fst.fst (.mul' UniformZ.id.snd.fst g.seedd.wide.pre_snd.pre_fst)

theorem unif_radius2 : UniformZ g.w (radius2 g.p) :=
  .add' (g.unif_ζ.pow 2) (.pow UniformZ.id.snd.snd 2)

theorem unif_face : UniformZ g.w (face g.p) := by
  refine UniformZ.pi fun i => ?_
  fin_cases i
  · exact UniformZ.id.snd.fst
  · exact g.unif_radius2
  · exact .const 0
  · exact .const 0

theorem unif_color (a : ℤ) : UniformZ g.w (color g.p a) :=
  .add' g.unif_ζ.ofK (.mul' (.const (KC.I * a)) UniformZ.id.snd.snd.ofK)

theorem unif_harmonic (m : ℤ) : UniformZ g.w (harmonic g.p m) := by
  induction m using outward_induction with
  | zero =>
    rw [funext (harmonic_zero g.p)]
    exact .const _
  | step m a ha he ih =>
    rw [funext (harmonic_out g.p ha he)]
    exact .mul' (g.unif_color _) ih

theorem price_ζ {z : PathPoint} (hz : z.Fits) : Price 0 (ζ g.p z) := by
  refine hz.1.sub ?_
  simpa using hz.2.1.mul (g.seedd.price z.t)

theorem price_radius2 {z : PathPoint} (hz : z.Fits) : Price 0 (radius2 g.p z) := by
  simpa [radius2] using ((g.price_ζ hz).pow 2).add (hz.2.2.pow 2)

theorem price_face {z : PathPoint} (hz : z.Fits) : Price 0 (face g.p z) := by
  intro i
  fin_cases i
  · exact hz.2.1
  · exact g.price_radius2 hz
  · exact .zero
  · exact .zero

theorem price_harmonic {z : PathPoint} (hz : z.Fits) (m : ℤ) :
    Price 0 (harmonic g.p m z) := by
  induction m using outward_induction with
  | zero => rw [harmonic_zero]; exact .one
  | step m a ha he ih =>
    rw [harmonic_out _ ha he]
    have p : Price 0 (color g.p a z) := by
      refine (g.price_ζ hz).ofK.add ?_
      simpa using (Price.I.mul (.intCast a)).mul hz.2.2.ofK
    simpa using p.mul ih

theorem ζ_angleShift (z : PathPoint) {j} (hj : IntK j) :
    ζ g.p (angleShift z j) = ζ g.p z := by
  change z.X - z.y * g.p.d (z.t + _) = _
  rw [g.seedd.periodic _ _ hj]
  rfl

theorem face_angleShift (z : PathPoint) {j} (hj : IntK j) :
    face g.p (angleShift z j) = face g.p z := by
  unfold face radius2
  rw [g.ζ_angleShift _ hj]
  rfl

theorem harmonic_angleShift (z : PathPoint) {j} (hj : IntK j) (m : ℤ) :
    harmonic g.p m (angleShift z j) = harmonic g.p m z := by
  induction m using outward_induction with
  | zero => simp only [harmonic_zero]
  | step m a ha he ih =>
    rw [harmonic_out _ ha he, harmonic_out _ ha he, ih]
    unfold color
    rw [g.ζ_angleShift _ hj]
    rfl

end Setup

variable {d : ℕ} {ℓ : K} {c : Knobs → KC} {a : K → KC} [PlaneTheory]

theorem Symbol.atom (hc : Coin g d c) (ha : Thread g ℓ d a)
    {m : ℤ} (hm : m.natAbs ≤ d) :
    Symbol g ℓ d (fun z : PathPoint => c (face g.p z) * a z.t * harmonic g.p m z) where
  reg :=
    .mul (.mul (.of_uniform (g.unif_face.post hc.lifts hc.hol)) ha.reg.pre_snd.pre_fst)
      (.of_uniform (g.unif_harmonic m))
  twist z j hj := by
    rw [g.face_angleShift _ hj, g.harmonic_angleShift _ hj,
      show (angleShift z j).t = z.t + 2 * K.pi * j from rfl, ha.twist _ _ hj]
    ring
  perch := by
    have line {X y V : K → K} (t : K)
        (hx : LowDegree 1 X) (hy : LowDegree 1 y) (hv : LowDegree 1 V) :
        LowDegree (3 * d) (fun u =>
          let z : PathPoint := ((X u, t), y u, V u)
          c (face g.p z) * a t * harmonic g.p m z) := by
      obtain ⟨h, h'⟩ := spatial g.p t hx hy hv
      exact (((hc.lowDegree h).mul_const (a t)).mul (h' m)).mono (by omega)
    exact
      ⟨fun t y V => line t .X (.const y) (.const V),
       fun X t V => line t (.const X) .X (.const V),
       fun X t y => line t (.const X) (.const y) .X⟩
  unif h :=
    .mul' (.mul' (g.unif_face.post hc.lifts hc.hol) (ha.unif h).pre_snd.pre_fst)
      (g.unif_harmonic m)
  price h z hz := by
    have p := hc.price h fun i _ => g.price_face hz i
    rw [two_mul, g.fee_add]
    simpa only [add_zero] using (p.mul (ha.price h z.t)).mul (g.price_harmonic hz m)

end

open ZoomCalc Det
open scoped Matrix ComplexConjugate

/-! ## Ray derivative -/

variable [Zoom]

section
variable {A X : Type} [Add X] [SMul K X] {x v : X}

theorem dv [Sub A] [SMul K A] [Prices A] {f : X → A} {a b : A} (h : HasDifZ f x v a)
    (e : a = b) : HasDifZ f x v b := e ▸ h

theorem ofK_dv {f : X → K} {a : K} (h : HasDifZ f x v a) :
    HasDifZ (fun x => (f x : KC)) x v (a : KC) :=
  h.linear (Algebra.linearMap K KC)

end

def rate (p : Plane) (t : K) : K := 1 / p.ρ t ^ 2

variable (p : Plane) (z : PathPoint)

theorem sail_t : HasDifZ PathPoint.t z (sail p z) 1 := (HasDifZ.id (v := sail p z)).fst.snd
theorem sail_y : HasDifZ PathPoint.y z (sail p z) 0 := (HasDifZ.id (v := sail p z)).snd.fst

theorem sail_V :
    HasDifZ PathPoint.V z (sail p z) (-ζ p z * rate p z.t) := by
  refine dv (HasDifZ.id (v := sail p z)).snd.snd ?_
  change -(z.X - _ * _) / _ = _
  unfold ζ rate
  ring

variable [Request] [Design] [Forecast] [PlaneTheory] [ArcTheory]

namespace Setup

variable (g : Setup) (z : PathPoint)

theorem sail_ζ :
    HasDifZ (ζ g.p) z (sail g.p z) (z.V * rate g.p z.t) := by
  have d := (sail_t g.p z).comp (g.seedd.unif.holAt z.t)
  rw [g.calculus.d_dif] at d
  have x : HasDifZ PathPoint.X z (sail g.p z)
      ((z.V + g.p.D z.t * z.y) / g.p.ρ z.t ^ 2) :=
    (HasDifZ.id (v := sail g.p z)).fst.fst
  refine dv (x.sub ((sail_y g.p z).mul d)) ?_
  unfold rate; ring

theorem sail_radius2 : HasDifZ (radius2 g.p) z (sail g.p z) 0 := by
  refine dv (((g.sail_ζ z).pow 2).add ((sail_V g.p z).pow 2)) ?_
  ring

theorem sail_face : HasDifZ (face g.p) z (sail g.p z) 0 := by
  rw [hasDifZ_pi_iff]
  intro i
  fin_cases i
  · exact sail_y g.p z
  · exact g.sail_radius2 z
  · exact .const 0
  · exact .const 0

theorem sail_color {a : ℤ} (ha : Step a) :
    HasDifZ (color g.p a) z (sail g.p z)
      (-KC.I * a * rate g.p z.t * color g.p a z) := by
  refine dv ((ofK_dv (g.sail_ζ z)).add
    ((HasDifZ.const (KC.I * a)).mul (ofK_dv (sail_V g.p z)))) ?_
  unfold color
  push_cast
  have h : (a : KC) ^ 2 = 1 := by rcases ha with rfl | rfl <;> simp
  linear_combination (rate g.p z.t : KC) * z.V * (a : KC) ^ 2 * KC.I_sq -
      (rate g.p z.t : KC) * z.V * h

theorem sail_harmonic (m : ℤ) :
    HasDifZ (harmonic g.p m) z (sail g.p z)
      (-KC.I * m * rate g.p z.t * harmonic g.p m z) := by
  induction m using outward_induction with
  | zero =>
    rw [funext (harmonic_zero g.p)]
    exact dv (.const _) (by simp)
  | step m a ha he ih =>
    rw [funext (harmonic_out g.p ha he)]
    exact dv ((g.sail_color z ha).mul ih) (by rw [Int.cast_add]; ring)

theorem sail_coin {c : Knobs → KC} {d} (hc : Coin g d c) :
    HasDifZ (fun z => c (face g.p z)) z (sail g.p z) 0 :=
  dv ((g.sail_face z).comp ⟨0, hc.hol.mono (Set.subset_univ _)⟩) (difZ_dir_zero ..)

/-- Transport of the symbol replaces angle derivatives by a
shifted derivative, according to rotation harmonic. -/
theorem ride_atom {d c} (hc : Coin g d c) {a : K → KC} (ha : Reg a) (m : ℤ) :
    ride g.p (fun z : PathPoint => c (face g.p z) * a z.t * harmonic g.p m z) z =
      c (face g.p z) * (difZ a z.t 1 - KC.I * m * rate g.p z.t * a z.t) * harmonic g.p m z := by
  have h := (sail_t g.p z).comp (ha.holAt _)
  have j := (((g.sail_coin z hc).mul h).mul (g.sail_harmonic z m)).difZ
  exact j.trans (by ring)

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
