module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorSweep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Normal coordinates and jets

Normal to the foot, we use coordinates adapted to the two hyperbolic
directions of the photon dynamics. In round-flow parameter and at
leading order the radial dynamics are

* derivative of (radius - 3) = 3 radial-momentum / I,
* derivative of 3 radial-momentum / I = radius - 3.

Thus we see rates ±1.

Here we give some calculus, including size and regularity for normal
jets on windows. The leading normal quadratic in the Hamiltonian,
`initialQ`, generates this hyperbolic field along with a tangential
remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

namespace TS

/-- Second normal coordinate. -/
def alt (z : TS K) : K := 3*z.2.2 1/z.I

/-- Diagonal hyperbolic coordinate, for either sign of σ.
Together they are dual to the computational basis `direction`. -/
def slot (σ : K) (z : TS K) : K :=
  (z.2.1 1 - 3 + σ*z.alt)/2

def direction (σ : K) (z : TS K) : TS K :=
  radial + (σ*(z.I/3)) • vertical

/-- Model normal field. -/
def swing (z : TS K) : TS K :=
  z.alt • radial + ((z.2.1 1-3)*(z.I/3)) • vertical

/-- Function sampled at foot. -/
def base (f : TS K → K) (z : TS K) : K := f z.foot

/-- Derivative in a diagonal direction at foot. -/
def normal (σ : K) (f : TS K → K) (z : TS K) : K :=
  difZ f z.foot (z.direction σ)

/-- First normal jet (normal-affine field). -/
def jet (f : TS K → K) (z : TS K) : K :=
  f z.foot + difZ f z.foot (z-z.foot)

/-- Independent of normal coordinates. -/
def Level (f : TS K → K) : Prop := ∀ z : TS K, f z.foot = f z

/-- No linear-normal part at z. -/
structure NoTilt (f : TS K → K) (z : TS K) : Prop where
  radial : difZ f z radial = 0
  vertical : difZ f z vertical = 0

/-- Normal displacement. -/
def hop (x y : K) : TS K := x • radial + y • vertical

theorem hop_eq (x y : K) : hop x y = of 0 0 x 0 0 y 0 := by
  apply same <;> simp [hop, of, radial, ex, vertical, ep, vec3]

theorem foot_hop (z : TS K) (x y) : foot (z + hop x y) = z.foot := by
  rw [hop_eq]
  exact same (add_zero _) (add_zero _) rfl (add_zero _) (add_zero _) rfl (add_zero _)

theorem smul_hop (a x y : K) : a • hop x y = hop (a*x) (a*y) := by
  rw [hop, hop, smul_add, smul_smul, smul_smul]

theorem hop_foot (z : TS K) : hop (z.2.1 1-3) (z.2.2 1) = z-z.foot := by
  rw [hop_eq]
  symm
  exact same (sub_self _) (sub_self _) rfl (sub_self _)
    (sub_self _) (sub_zero _) (sub_self _)

theorem r_hop (z : TS K) (x y) : (z + hop x y).2.1 1 = z.2.1 1 + x := by
  rw [hop_eq]
  rfl

theorem p_hop (z : TS K) (x y) : (z + hop x y).2.2 1 = z.2.2 1 + y := by
  rw [hop_eq]
  rfl

theorem radial_eq : radial = hop 1 0 := by rw [hop, one_smul, zero_smul, add_zero]

theorem vertical_eq : vertical = hop 0 1 := by rw [hop, one_smul, zero_smul, zero_add]

theorem swing_eq (z : TS K) : z.swing = hop z.alt ((z.2.1 1-3)*(z.I/3)) := rfl

variable {f g : TS K → K} {z y : TS K}
open Filter

theorem level_I : Level I := fun _ => rfl

theorem level_c : Level c := fun _ => rfl

theorem level_base (f) : Level (base f) := fun _ => rfl

theorem level_normal (σ f) : Level (normal σ f) := fun _ => rfl

theorem Level.eq (h : Level f) (e : y.foot = z.foot) : f y = f z := by rw [← h y, e, h]

theorem Level.hop (h : Level f) (z x y) : f (z + TS.hop x y) = f z :=
  h.eq (foot_hop ..)

theorem Level.difZ_hop (h : Level f) (z x y) : difZ f z (TS.hop x y) = 0 := by
  apply difZ_of_linear
  filter_upwards with t
  rw [smul_hop, h.hop, smul_zero, add_zero]

theorem Level.noTilt (h : Level f) (z) : NoTilt f z :=
  ⟨by rw [radial_eq,h.difZ_hop],by rw [vertical_eq,h.difZ_hop]⟩

theorem Level.swing (h : Level f) (z) : difZ f z z.swing = 0 := h.difZ_hop ..

theorem jet_foot (f) (z : TS K) : jet f z.foot = f z.foot := by
  rw [jet,foot_foot,sub_self,difZ_dir_zero,add_zero]

theorem Crown.alt_mul (h : z.Crown) : z.alt*z.I = 3*z.2.2 1 :=
  div_mul_cancel₀ _ h.I_pos.ne'

theorem Crown.decomp (h : z.Crown) :
    z.slot 1 • z.direction 1 + z.slot (-1) • z.direction (-1) = z-z.foot := by
  rw [← hop_foot,direction,direction,smul_add,smul_add,smul_smul,smul_smul,
    add_add_add_comm,← add_smul,← add_smul,hop]
  unfold slot
  congr 2 <;> karith [h.alt_mul]

theorem slot_foot (σ : K) (z : TS K) : z.foot.slot σ = 0 := by
  change (3-3 + σ*(3*0/z.I))/2 = _
  simp

theorem slot_hop (σ : K) (z : TS K) (x y) :
    slot σ (z + hop x y) = z.slot σ + (x + σ*(3*y/z.I))/2 := by
  rw [slot,slot,alt,alt,r_hop,p_hop,level_I.hop,mul_add (3:K),add_div (3*z.2.2 1)]
  karith

theorem Crown.slot_rotor (h : z.Crown) (σ x y) :
    (z.rotor x y).slot σ = z.slot σ := by
  rw [slot,alt,h.I_rotor]
  rfl

theorem slot_expansion (σ : K) (z : TS K) :
    z.slot σ = (z.2.1 1-3)/2 + z.2.2 1 * (σ*(3/2)*(z.I)⁻¹) := by
  rw [slot,alt,div_eq_mul_inv _ z.I]
  karith

theorem slot_slope (σ : K) (z : TS K) (x y) :
    difZ (slot σ) z (hop x y) = (x + σ*(3*y/z.I))/2 := by
  apply difZ_of_linear
  filter_upwards with t
  rw [smul_hop,slot_hop,smul_eq_mul,div_eq_mul_inv _ z.I,div_eq_mul_inv _ z.I]
  karith

theorem Crown.slot_swing (h : z.Crown) {σ : K} (s : σ^2 = 1) :
    difZ (slot σ) z z.swing = σ*z.slot σ := by
  have e : 3*((z.2.1 1-3)*(z.I/3))/z.I = z.2.1 1-3 := by
    rw [div_eq_iff h.I_pos.ne']
    karith
  rw [swing_eq,slot_slope,e,slot]
  rcases sq_eq_one_iff.mp s with rfl|rfl <;> karith

/-! ## Affine-normal fields -/

/-- Affine in each normal fiber. -/
def Straight (f : TS K → K) : Prop :=
  ∀ z : TS K, ∃ a b : K, ∀ x y, f (z + hop x y) = f z + (x*a + y*b)

theorem Level.straight (h : Level f) : Straight f :=
  fun _ => ⟨0,0,fun _ _ => by rw [h.hop,mul_zero,mul_zero,zero_add,add_zero]⟩

theorem Straight.add (h : Straight f) (k : Straight g) :
    Straight (fun z => f z + g z) :=
  fun z => let ⟨a,b,p⟩ := h z; let ⟨c,d,q⟩ := k z
           ⟨a+c,b+d,fun x y => by beta_reduce; karith [p x y,q x y]⟩

theorem Straight.mul (h : Straight f) (k : Level g) :
    Straight (fun z => f z * g z) :=
  fun z => let ⟨a,b,p⟩ := h z
           ⟨a*g z,b*g z,fun _ _ => by beta_reduce; rw [k.hop,p]; karith⟩

theorem straight_slot (σ : K) : Straight (slot σ) :=
  fun z => ⟨1/2,σ*(3/2)*(z.I)⁻¹,fun x y => by rw [slot_hop,div_eq_mul_inv _ z.I]; karith⟩

theorem Straight.slope (h : Straight f) (z x y) :
    difZ f z (hop x y) = f (z + hop x y) - f z := by
  obtain ⟨a,b,p⟩ := h z
  apply difZ_of_linear
  filter_upwards with t
  rw [smul_hop, p, p, smul_eq_mul]
  karith

theorem Straight.jet (h : Straight f) (z) : TS.jet f z = f z := by
  rw [TS.jet,← hop_foot,h.slope,hop_foot,add_sub_cancel,add_sub_cancel]

theorem hop_add (a b c d) : hop a b + hop c d = hop (a+c) (b+d) := by
  unfold hop
  rw [add_smul, add_smul, add_add_add_comm]

theorem Straight.level (h : Straight f) (x y) :
    Level (fun z => difZ f z (hop x y)) := by
  intro z
  beta_reduce
  obtain ⟨_,_,p⟩ := h z.foot
  have e : z = z.foot + hop (z.2.1 1-3) (z.2.2 1) := by rw [hop_foot,add_sub_cancel]
  rw [h.slope, p, h.slope]
  conv_rhs => rw [e,add_assoc,hop_add,p,p]
  karith

variable [ArcTheory]

/-! ## Calculus at the foot -/

theorem Crown.jet (h : z.Crown) (g : HolAt f z.foot) :
    TS.jet f z = base f z + z.slot 1 * normal 1 f z + z.slot (-1) * normal (-1) f z := by
  rw [TS.jet,← h.decomp,g.difZ_dir_add,g.difZ_dir_smul,g.difZ_dir_smul, ← add_assoc]
  rfl

theorem NoTilt.slope (h : NoTilt f z) (g : HolAt f z) (x y) :
    difZ f z (hop x y) = 0 := by
  rw [hop,g.difZ_dir_add,g.difZ_dir_smul,g.difZ_dir_smul,h.radial,h.vertical,
    smul_zero,smul_zero,add_zero]

theorem NoTilt.jet (h : NoTilt f z.foot) (g : HolAt f z.foot) :
    TS.jet f z = f z.foot := by
  rw [TS.jet, ← hop_foot, h.slope g, add_zero]

theorem NoTilt.add (h : NoTilt f z) (k : NoTilt g z)
    (a : HolAt f z) (b : HolAt g z) :
    NoTilt (fun z => f z + g z) z := by
  constructor
  · rw [((a.hasDifZ _).add (b.hasDifZ _)).difZ,h.radial,k.radial,add_zero]
  · rw [((a.hasDifZ _).add (b.hasDifZ _)).difZ,h.vertical,k.vertical,add_zero]

theorem NoTilt.sub (h : NoTilt f z) (k : NoTilt g z)
    (a : HolAt f z) (b : HolAt g z) :
    NoTilt (fun z => f z - g z) z := by
  constructor
  · rw [((a.hasDifZ _).sub (b.hasDifZ _)).difZ,h.radial,k.radial,sub_self]
  · rw [((a.hasDifZ _).sub (b.hasDifZ _)).difZ,h.vertical,k.vertical,sub_self]

theorem holAt_jet (h : HolAt f z.foot) : HolAt (jet f) z :=
  let i := holAt_foot z
  (alongZ i h).add (alongZ (i.pair (HolAt.id.sub i)) (h.holAt_difZ _))

theorem difZ_jet (h : HolAt f z) (e : z.foot = z) (v) :
    difZ (jet f) z v = difZ f z v := by
  have j : HolAt f z.foot := e.symm ▸ h
  have i := (holAt_foot z).hasDifZ v
  unfold jet
  rw [((i.comp j).add (throughZ i (HasDifZ.id.sub i) j)).difZ,
    e,sub_self,difZ_dir_zero,zero_add,h.difZ_dir_sub,add_sub_cancel]

theorem jet_line {a : K} (h : HolAt f z.foot) (k : HolAt g z.foot) :
    jet (f + a • g) z = jet f z + a * jet g z := by
  change jet (fun t => f t + a * g t) z = _
  rw [jet,jet,jet, ((h.hasDifZ _).add ((HasDifZ.const _).mul (k.hasDifZ _))).difZ,
    zero_mul, zero_add, add_add_add_comm, mul_add]

theorem normal_line (σ : K) {a : K} (h : HolAt f z.foot) (k : HolAt g z.foot) :
    normal σ (f + a • g) z = normal σ f z + a * normal σ g z := by
  have e := ((h.hasDifZ (z.direction σ)).add ((HasDifZ.const a).mul (k.hasDifZ _))).difZ
  rw [zero_mul,zero_add] at e
  exact e

/-- A scalar field along rotor coordinates, sampled along the first rotation. -/
def uTrack (f : TS K → K) (z : TS K) (t : K) := f (z.rotor t 0)

variable [ElemTheory]

theorem Crown.track_deriv (h : z.Crown) (a : HolAt f z) :
    HasDifZ (uTrack f z) 0 1 (difZ f z z.U) := by
  have b : HolAt f (z.rotor 0 0) := by rwa [h.rotor_zero]
  have d := (h.rotor_flow 0 0).comp b
  rw [h.rotor_zero] at d
  exact d

theorem Crown.holAt_slot (h : z.Crown) (σ : K) :
    HolAt (slot σ) z :=
  let i := HolAt.id (x := z)
  (((i.snd.fst.apply 1).sub (.const 3)).add
    ((HolAt.const σ).mul (((HolAt.const 3).mul (i.snd.snd.apply 1)).div
      h.holAt_I h.I_pos.ne'))).div (.const 2) (by change (2:K) ≠ 0; karith)

theorem Crown.slot_U (h : z.Crown) (σ : K) :
    difZ (slot σ) z z.U = 0 := by
  rw [← (h.track_deriv (h.holAt_slot σ)).difZ]
  have e : uTrack (slot σ) z = fun _ => z.slot σ := funext fun _ => h.slot_rotor ..
  rw [e, difZ_const]

end TS

namespace Tor
open TS

/-! ## The normal quadratic -/

theorem initialQ_eq : initialQ =
    fun z => nu * ((3/2)*(z.2.2 1)^2*z.I⁻¹ - (1/6)*z.I*(z.2.1 1-3)^2) := by
  funext z
  rw [initialQ, div_mul_eq_div_div, div_eq_mul_inv _ z.I]
  karith

theorem initialQ_foot (z : TS K) : initialQ z.foot = 0 := by
  change nu * (_ * 0^2 / _ - _ * (3-3)^2 / _) = _
  simp

/-- Angular coefficient in the model normal field (after dividing by ν). -/
def retard (z : TS K) : K :=
  (3/2)*(z.2.2 1)^2*(z.I⁻¹)^2 + (1/6)*(z.2.1 1-3)^2

section
variable [ArcTheory] [ElemTheory] {z : TS K}

theorem holAt_initialQ (h : z.Crown) : HolAt initialQ z := by
  rw [initialQ_eq]
  have i := HolAt.id (x := z)
  exact (HolAt.const nu).mul
    ((((HolAt.const _).mul ((i.snd.snd.apply 1).pow 2)).mul (h.holAt_I.inv h.I_pos.ne')).sub
      (((HolAt.const _).mul h.holAt_I).mul (((i.snd.fst.apply 1).sub (.const 3)).pow 2)))

theorem difZ_initialQ (h : z.Crown) (v : TS K) :
    difZ initialQ z v =
      nu * (z.alt * v.2.2 1 - ((z.2.1 1-3)*(z.I/3)) * v.2.1 1 -
        retard z * difZ I z v) := by
  have i := HasDifZ.id (x := z) (v := v)
  have j := h.holAt_I.hasDifZ v
  have d := (HasDifZ.const nu).mul
    ((((HasDifZ.const (3/2)).mul ((i.snd.snd.apply 1).pow 2)).mul (j.inv h.I_pos.ne')).sub
      (((HasDifZ.const (1/6)).mul j).mul (((i.snd.fst.apply 1).sub (.const 3)).pow 2)))
  rw [initialQ_eq]
  refine d.difZ.trans ?_
  simp only [alt, retard, div_eq_mul_inv, ← inv_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    zero_mul, zero_add, sub_zero]
  apply congrArg (nu * ·)
  karith

theorem difZ_initialQ_foot (h : z.Crown) (e : z.foot = z) (v : TS K) :
    difZ initialQ z v = 0 := by
  obtain ⟨x,y⟩ := foot_eq.mp e
  rw [difZ_initialQ h,alt,retard,x,y]
  simp

theorem initialQ_swing (h : z.Crown) {f : TS K → K} (a : HolAt f z) :
    difZ f z (ham initialQ z) =
      nu * (difZ f z z.swing - retard z * difZ f z z.U) := by
  rw [ham_skew a (holAt_initialQ h),difZ_initialQ h,ham_skew h.holAt_I a,
    swing,a.difZ_dir_add,a.difZ_dir_smul,a.difZ_dir_smul]
  have r : (ham f z).2.2 1 = -difZ f z radial := rfl
  have p : (ham f z).2.1 1 = difZ f z vertical := rfl
  rw [r,p,U,smul_eq_mul,smul_eq_mul]
  karith

end

namespace Motion

/-! ## Covariance -/

variable (m : Motion) (z : TS K)

theorem slot_act (σ) :
    (m.act z).slot σ = z.slot (m.e*σ) := by
  rw [slot,slot,r_act,alt,alt,pr_act,I_act,mul_assoc m.l, mul_left_comm (3:K),
    mul_div_mul_left _ _ m.pos.ne',div_eq_mul_inv _ z.I,div_eq_mul_inv _ z.I]
  karith

theorem lin_add (v w) : m.lin (v+w) = m.lin v + m.lin w := by
  ext <;> simp [lin,mul_add]

theorem lin_direction (σ) :
    m.lin (z.direction (m.e*σ)) = (m.act z).direction σ := by
  rw [direction, direction,lin_add,lin_smul,radial,vertical,lin_ex,lin_ep,I_act,
    sp,show m.sx 1 = 1 from rfl,mul_one,one_smul,smul_smul]
  congr 2
  rcases m.e_or with h|h <;> rw [h] <;> karith

variable [ArcTheory] {m z} {k : K} {f g : TS K → K}

theorem Link.jet (h : m.Link k f g z.foot) :
    TS.jet g (m.act z) = k * TS.jet f z := by
  have e : m.act z - m.act z.foot = m.lin (z-z.foot) :=
    sub_eq_of_eq_add' (by rw [← act_add,add_sub_cancel])
  rw [TS.jet, TS.jet, foot_act, e, h.slope,
    (show g (m.act z.foot) = _ from mem_of_mem_nhdsZ
      (S := {y | g (m.act y) = k*f y}) h.law), mul_add]

theorem Link.normal (h : m.Link k f g z.foot) (σ) :
    TS.normal σ g (m.act z) = k * TS.normal (m.e*σ) f z := by
  rw [TS.normal, foot_act, ← lin_direction, h.slope]
  rfl

end Motion

/-! ## Regularity and size -/

theorem price_half : Price 0 ((2:K)⁻¹) :=
  (low_coin (by karith)).inv.mono (neg_zero).ge

theorem price_third : Price 0 ((3:K)⁻¹) :=
  (low_coin (by karith)).inv.mono (neg_zero).ge

theorem price_nu : Price 0 nu := by
  have l : Low 0 (K.sqrt 27) := low_coin (by
    have h := K.sq_sqrt (a := 27) (by karith)
    by_contra! p
    karith [p,p*K.sqrt_nonneg (27:K),h])
  exact (Price.one.div l).mono (sub_zero _).ge

end Tor

namespace Fringe
variable {A A' : Type} [Reps A A'] {P : Pad A} {p : ℝ} {f g : A → K}

theorem mul0K (h : Fringe P 0 f) (k : Fringe P p g) :
    Fringe P p (fun x => f x * g x) :=
  (h.mul k).mono (zero_add _).ge

theorem mulK0 (h : Fringe P p f) (k : Fringe P 0 g) :
    Fringe P p (fun x => f x * g x) :=
  (h.mul k).mono (add_zero _).ge

theorem scaleK (h : Fringe P p f) {a : K} (k : Price 0 a) :
    Fringe P p (fun x => a * f x) :=
  (Fringe.const k).mul0K h

theorem overK (h : Fringe P p f) {a : K} (k : Price 0 a⁻¹) :
    Fringe P p (fun x => f x / a) :=
  (h.mulK0 (.const k)).congr fun _ _ => (div_eq_mul_inv _ _).symm

theorem sqK (h : Fringe P p f) :
    Fringe P (p+p) (fun x => (f x)^2) :=
  (h.mul h).congr fun _ _ => (sq _).symm

end Fringe

namespace Tor.Desk
open scoped RealArith
variable [ArcTheory] [ElemTheory] (D : Desk) {m : Bool} {j : Booth.Span}

theorem alt : Fringe (D.pool m j) D.s TS.alt :=
  ((D.p.scaleK (Price.ofNat 3)).mulK0 D.invI.fringe).congr
    fun _ _ => (div_eq_mul_inv _ _).symm

theorem slot {σ : K} (k : Price 0 σ) :
    Fringe (D.pool m j) D.s (TS.slot σ) :=
  (D.r.add (D.alt.scaleK k)).overK price_half

theorem direction {σ : K} (k : Price 0 σ) :
    Fringe (D.pool m j) 0 (TS.direction σ) :=
  (Fringe.const (TS.price_ex _)).add
    ((((D.I.fringe.overK price_third).scaleK k).smul (.const (TS.price_ep _))).mono
      (add_zero _).ge)

theorem swing : Fringe (D.pool m j) D.s TS.swing :=
  ((D.alt.smul (.const (TS.price_ex _))).add
    ((D.r.mulK0 (D.I.fringe.overK price_third)).smul (.const (TS.price_ep _)))).mono
      (add_zero _).ge

omit [ArcTheory] [ElemTheory] in
private theorem fractions : Price 0 (3/2 : K) ∧ Price 0 (1/6 : K) :=
  ⟨((Price.ofNat 3).div (low_coin (by karith))).mono (sub_zero _).ge,
    (Price.one.div (low_coin (by karith))).mono (sub_zero _).ge⟩

theorem initialQ : Fringe (D.pool m j) (D.s+D.s) Tor.initialQ := by
  rw [initialQ_eq]
  exact (((D.p.sqK.scaleK fractions.1).mulK0 D.invI.fringe).sub
    ((D.I.fringe.scaleK fractions.2).mul0K D.r.sqK)).scaleK price_nu

theorem retard : Fringe (D.pool m j) (D.s+D.s) Tor.retard :=
  ((D.p.sqK.scaleK fractions.1).mulK0 (D.invI.fringe.sqK.mono (add_zero _).ge)).add
    (D.r.sqK.scaleK fractions.2)

variable {q : ℝ} {f : TS K → K}

theorem jet (h : Fringe D.deep q f) :
    Fringe (D.pool m j) (q+D.s-D.w) (TS.jet f) :=
  ((h.comp D.foot).mono (by rarith [D.look.le])).add
    (h.diff_comp D.cozy D.foot D.normal)

theorem normalDeriv (h : Fringe D.deep q f) {σ : K} (k : Price 0 σ) :
    Fringe (D.pool m j) (q-D.w) (TS.normal σ f) :=
  (h.diff_comp D.cozy D.foot (D.direction k)).mono
    (by rw [add_zero]; exact le_rfl)

end Tor.Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
