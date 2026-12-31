module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Course

/-!
# Launch computation in pocket variables

We want at launch a tightly tangent initial velocity. This requires
calibrating the phase tilt (which chooses our chords), including all
small shifts in the pocket metric.

This file first computes the root exactly in pocket coordinates.
We can then work there with mild constants, rather than having to
do quadratic root sensitivity in Cartesian alias units.

For the rest of a trajectory, we start with `Flight.Afloat`, assuming
readiness for the Cartesian shot and basic pocket chart sanity through
its track. Then `Cruising` gives us exact laws back in pocket variables:
the shot itself solves the pocket geodesic equation there; we also get
a frame-rate identity for the chirp, for use once we have good estimates
on position, momentum and their variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc Geod T.Glide
open Matrix

variable [Zoom]

/-- Socket data reduced to trial covector h and *inverse* metric G. -/
structure Notch where
  h : Vec4 K
  G : Mat4 K

def ender : Vec4 K := Pi.single 3 1

namespace Notch
variable (f : Notch)

def a : K := Geod.bil f.G ender ender

def b : K := -Geod.bil f.G ender f.h

def c : K := Geod.bil f.G f.h f.h

def delta : K := f.b ^ 2 - f.a * f.c

def tilt : K := f.c / (f.b + K.sqrt f.delta)

def key : Vec4 K := f.h + f.tilt • ender

def dir : Vec4 K := -(f.G *ᵥ f.key)

/-! ## Coordinate dictionary -/

/-- Socket and pocket data correspond via Jacobian J and
squared length unit U. Shear by `-h 3` for the transverse lead. -/
structure Fits (s : Socket K) (J : Mat4 K) (U : K) : Prop where
  det : IsUnit J.det
  unit : U ≠ 0
  first : f.h 0 = 1
  inv : J⁻¹ * s.g⁻¹ * J⁻¹ᵀ = U⁻¹ • f.G
  E : s.E = J * transvection 0 3 (-f.h 3)
  k (i : Fin 3) : s.k i = U * f.h i.castSucc

variable {f} {s : Socket K} {J : Mat4 K} {U : K} (r : f.Fits s J U)

namespace Fits
include r

theorem E_det : s.E.det = J.det := by
  rw [r.E, det_mul, det_transvection_of_ne _ _ (by decide), mul_one]

private theorem straighten (v : Vec4 K) :
    s.E⁻¹ᵀ *ᵥ (v + (-(f.h 3) * v 0) • ender) = J⁻¹ᵀ *ᵥ v := by
  let S : Mat4 K := transvection 0 3 (-f.h 3)
  have eq : Sᵀ *ᵥ v = v + (-(f.h 3) * v 0) • ender := by
    rw [show S = 1 + single 0 3 (-f.h 3) from rfl,
      transpose_add, transpose_one, transpose_single, add_mulVec, one_mulVec,
      single_mulVec_eq]
    rfl
  have h : IsUnit S.det := by
    rw [det_transvection_of_ne _ _ (by decide)]
    exact isUnit_one
  rw [← eq, show s.E = J*S from r.E, Matrix.mul_inv_rev, mulVec_mulVec, ← transpose_mul,
    ← mul_assoc, mul_nonsing_inv S h, one_mul]

theorem n : s.n = J⁻¹ᵀ *ᵥ ender := by
  have e : pack (0 : Launch K) 1 = ender := by
    ext i
    fin_cases i <;> rfl
  rw [Socket.n, e]
  simpa [show ender 0 = 0 from rfl] using r.straighten ender

theorem P : s.P = J⁻¹ᵀ *ᵥ U • f.h := by
  rw [Socket.P, ← r.straighten, Pi.smul_apply, r.first, smul_eq_mul, mul_one]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change 0 = U * f.h 3 + (-(f.h 3) * U) * 1
    ring
  · have e : ender j.castSucc = 0 := by fin_cases j <;> rfl
    rw [e, mul_zero, add_zero, pack, Fin.snoc_castSucc, r.k]

private theorem pair (p q : Vec4 K) :
    Geod.bil s.g⁻¹ (J⁻¹ᵀ *ᵥ p) (J⁻¹ᵀ *ᵥ q) =
      U⁻¹ * Geod.bil f.G p q := by
  rw [Geod.bil, Geod.bil, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, r.inv, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem a : s.a = U⁻¹ * f.a := by rw [Socket.a, r.n, r.pair]; rfl

theorem b : s.b = f.b := by
  rw [Socket.b, r.n, r.P, r.pair, Geod.bil, mulVec_smul, dotProduct_smul,
    smul_eq_mul, inv_mul_cancel_left₀ r.unit]
  rfl

theorem c : s.c = U * f.c := by
  rw [Socket.c, r.P, r.pair, Geod.bil, smul_dotProduct, mulVec_smul, dotProduct_smul,
    smul_eq_mul, inv_mul_cancel_left₀ r.unit]
  rfl

theorem delta : s.delta = f.delta := by
  rw [Socket.delta, r.b, r.a, r.c, mul_mul_mul_comm, inv_mul_cancel₀ r.unit, one_mul]
  rfl

/-- True Cartesian momentum by pocket recipe. -/
theorem root : s.root = J⁻¹ᵀ *ᵥ U • f.key := by
  rw [Socket.root_def, Socket.rootWith, r.delta, r.b, r.c, r.P, r.n, mul_div_assoc,
    key, smul_add, smul_smul, mulVec_add, mulVec_smul]
  simp only [mulVec_smul, tilt]

/-- Velocity back in pocket coordinates. -/
theorem dir : J⁻¹ *ᵥ (-(s.g⁻¹ *ᵥ s.root)) = f.dir := by
  rw [r.root, mulVec_neg, mulVec_mulVec, mulVec_mulVec, r.inv, smul_mulVec,
    mulVec_smul, smul_smul, inv_mul_cancel₀ r.unit, one_smul]
  rfl

end Fits
end Notch

namespace Stone
variable (m : Stone K)

/-- Pocket-chart Jacobian. -/
def J (south : Bool) : Background K :=
  pen.jac (m.chart south)

/-- Metric in pocket units. -/
def metric (south : Bool) (g : Background K) (u : Vec4 K) : Mat4 K :=
  let A := m.J south u
  (m.b.pocketUnit^2)⁻¹ • (Aᵀ * g (m.chart south u) * A)

variable (i : Seat) (t : K) (g : Background K) (l : Launch K)

/-- Actual launch root data in pocket variables. -/
def notch : Notch where
  h := m.trial pen i t l
  G := (m.metric i.south g (m.embed pen i l))⁻¹

private theorem pull_inv (A g : Mat4 K) (U : K)
    (ha : IsUnit A.det) (hg : IsUnit g.det) (hu : U ≠ 0) :
    A⁻¹ * g⁻¹ * A⁻¹ᵀ = U⁻¹ • (U⁻¹ • (Aᵀ * g * A))⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hu)
  have h : IsUnit (Aᵀ * g * A).det := by
    rw [det_mul, det_mul, det_transpose]
    exact (ha.mul hg).mul ha
  rw [Matrix.inv_smul _ _ h, invOf_eq_inv, inv_inv, smul_smul, inv_mul_cancel₀ hu, one_smul,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, transpose_nonsing_inv]

/-- Differential relation on the first three columns, as given by
the chain rule since the launch sits at a constant latitude. -/
def Seated : Prop :=
  ∀ (j : Fin 3) (p : Fin 4),
    difZ (m.q pen i) l (Pi.single j 1) p =
      m.J i.south (m.embed pen i l) p j.castSucc

theorem frame (hd : m.Seated i l) :
    (m.guide pen i t g).frame l = m.J i.south (m.embed pen i l) *
      transvection 0 (Fin.last 3) (-(m.aim pen i t 3)) := by
  ext p j
  induction j using Fin.lastCases with
  | cast j =>
    rw [mul_transvection_apply_of_ne _ _ _ _ (Fin.castSucc_ne_last _),
      Guide.frame, basis4, of_apply, pack, Fin.snoc_castSucc]
    exact hd j p
  | last =>
    rw [mul_transvection_apply_same,
      Guide.frame, basis4, of_apply, pack, Fin.snoc_last]
    change ((m.J _ _) *ᵥ m.transverse pen i t) p = _
    simp [mulVec, dotProduct, transverse, Fin.sum_univ_four]

    rw [add_comm, mul_comm]

def socket : Socket K :=
  let d := m.guide pen i t g
  d.socket l (d.j l)

theorem fits (hd : m.Seated i l)
    (ha : IsUnit (m.J i.south (m.embed pen i l)).det)
    (hg : IsUnit (g (m.q pen i l)).det)
    (hu : m.b.pocketUnit ≠ 0) :
    (m.notch i t g l).Fits (m.socket i t g l)
      (m.J i.south (m.embed pen i l)) (m.b.pocketUnit^2) where
  det := ha
  unit := pow_ne_zero _ hu
  first := rfl
  inv := pull_inv _ _ _ ha hg (pow_ne_zero _ hu)
  E := m.frame i t g l hd
  k _ := rfl

end Stone

/-! ## Pulling Cartesian shots to pocket coordinates -/

namespace Cot

variable (g : Background K) (c : K) (z : Phase K)

theorem vel_retime : Geod.vel g (retime c z) = c • Geod.vel g z := by
  simp [retime, Geod.vel, mulVec_smul]

theorem energy_retime : energy g (retime c z) = c^2 * energy g z := by
  rw [energy, vel_retime, dotProduct_smul, energy]
  simp only [retime, smul_dotProduct, smul_eq_mul]
  ring

theorem ham_retime : ham g (retime c z) = c • retime c (ham g z) := by
  simp only [ham, vel_retime]
  simp only [retime, Prod.smul_mk]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Geod.bil, mulVec_smul, smul_dotProduct, dotProduct_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem wr_ext {x y : Phase K} (h : ∀ v, wr x v = wr y v) : x = y := by
  apply Prod.ext
  · funext i
    simpa [wr] using h (0, Pi.single i 1)
  · funext i
    simpa [wr] using h (Pi.single i 1, 0)

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x : A} {z Z : A → Phase K}

theorem difZ_retime (hz : HolAt z x) (v : A) :
    difZ (fun x => retime c (z x)) x v = retime c (difZ z x v) := by
  unfold retime
  rw [hz.fst.difZ_pair ((HolAt.const c).smul hz.snd),
    hz.difZ_fst, hz.snd.difZ_const_smul, hz.difZ_snd]

/-- Equation for the pocket lift of a null Cartesian shot. -/
theorem pull [ConformalAPI] {g h : Background K} {f : K4 → K4} {v : A} {c : K}
    (hc : Conformal f (fun _ => c) g h (Z x).1)
    (hz : HolAt z x) (hZ : HolAt Z x)
    (he : energy g (z x) = 0)
    (hd : difZ z x v = ham g (z x))
    (hm : NearZ x {y | cotangent f (Z y) = retime c (z y)}) :
    difZ Z x v = ham h (Z x) := by
  have m : cotangent f (Z x) = retime c (z x) := hm.mem
  have l := hc.law
  have ez : energy h (Z x) = 0 := by
    apply mul_left_cancel₀ hc.weight
    rw [← l.energy_eq, m, energy_retime, he, mul_zero, mul_zero]
  apply wr_ext
  intro u
  rw [← l.symplectic, ← l.symplectic _ u]
  congr 1
  apply smul_right_injective _ hc.weight
  beta_reduce
  rw [← l.field ez, m, ham_retime, ← hd, ← difZ_retime _ hz, ← l.hol_cotangent.difZ_comp hZ,
    difZ_congr hm]

end Cot

/-- One setting for the shots. -/
structure Flight where
  m : Stone K
  i : Seat
  t : K
  g : Background K

namespace Flight
variable (d : Flight)

def train : Guide K := d.m.guide pen d.i d.t d.g
def chart := d.m.chart d.i.south
def weight := (d.m.b.pocketUnit^2)⁻¹
def J := T.Glide.jac d.chart
def metric := d.m.metric d.i.south d.g

/-- Cartesian position. -/
def Z := d.train.Z

/-- Pocket position. -/
def pos := d.m.course pen d.i d.t d.g

def mom (a : Coord K) : K4 :=
  d.weight • ((d.J (d.pos a))ᵀ *ᵥ (d.train.ride a).2)

def phase (a : Coord K) : Phase K := (d.pos a, d.mom a)

/-- Pocket velocity. -/
def vel (a : Coord K) := Geod.vel d.metric (d.phase a)

def notch := d.m.notch d.i d.t d.g
def begin := d.m.embed pen d.i

theorem metric_eq (x : K4) :
    d.metric x = d.weight • ((d.J x)ᵀ * d.g (d.chart x) * d.J x) :=
  rfl

/-- Inputs at a point of a shot. -/
structure Afloat (a : Coord K) : Prop where
  chart : d.chart (d.pos a) = d.Z a
  hol_pos : HolAt d.pos a
  map : HolAt d.chart (d.pos a)
  det : (d.J (d.pos a)).det ≠ 0
  weight : d.weight ≠ 0
  regular : (d.g (d.Z a)).det ≠ 0
  hol_g : HolAt d.g (d.Z a)
  ready : ∃ h w, d.train.Ready h w a

/-- Pocket identities. -/
structure Law (a : Coord K) extends d.Afloat a where
  dchart (v : Coord K) : d.J (d.pos a) *ᵥ difZ d.pos a v = difZ d.Z a v
  hol_mom : HolAt d.mom a
  det_metric : (d.metric (d.pos a)).det ≠ 0
  hol_metric : HolAt d.metric (d.pos a)
  symm : (d.metric (d.pos a)).IsSymm
  speed : difZ d.pos a (0,1) = d.vel a
  force : difZ d.mom a (0,1) = (ham d.metric (d.phase a)).2

variable {d} {a : Coord K}

namespace Afloat
variable [ArcTheory]

private theorem J_eq {x : K4} (h : HolAt d.chart x) : jac4 d.chart x = d.J x :=
  Matrix.ext fun _ _ => (h.difZ_apply _ _).symm

theorem match_cotangent (h : d.Afloat a) :
    cotangent d.chart (d.phase a) = retime d.weight (d.train.ride a) := by
  apply Prod.ext h.chart
  change ((jac4 d.chart (d.pos a))⁻¹)ᵀ *ᵥ d.mom a = _

  rw [mom, J_eq h.map, mulVec_smul, mulVec_mulVec, ← transpose_mul,
    mul_nonsing_inv _ h.det.isUnit, transpose_one, one_mulVec]
  rfl

theorem conformal (h : d.Afloat a) :
    Conformal d.chart (fun _ => d.weight) d.g d.metric (d.pos a) where
  hol_f := h.map
  hol_w := .const _
  hol_g := by rw [h.chart]; exact h.hol_g
  det := by rw [J_eq h.map]; exact h.det
  weight := h.weight
  regular := by rw [h.chart]; exact h.regular
  symm := by
    rw [h.chart]
    obtain ⟨t, w, r⟩ := h.ready
    have H := r.symm 1 (Set.right_mem_Icc.mpr zero_le_one)
    simp only [mul_one, Prod.mk.eta] at H
    exact ⟨t, H⟩
  pull := h.map.eventually.mono fun x hx => by
    rw [J_eq hx]; exact d.metric_eq _

omit [ArcTheory] in
theorem hol_ride [ShootAPI] (h : d.Afloat a) : HolAt d.train.ride a := by
  obtain ⟨t, w, r⟩ := h.ready
  simpa only [Guide.report, sub_add_cancel] using
    r.ride_fair.holAt.fst.add (HolAt.const (d.train.Z a,0))

end Afloat

theorem law [ArcTheory] [ShootAPI] [ConformalAPI]
    (hh : ∀ᶠ b in nhdsZ a, d.Afloat b) : d.Law a := by
  have h : d.Afloat a := NearZ.mem hh
  have hc : Conformal d.chart (fun _ => d.weight) d.g d.metric (d.phase a).1 :=
    h.conformal
  have l := hc.law
  have hm : HolAt d.mom a := (HolAt.const _).smul
    (((jac_holAt h.map).comp h.hol_pos).transposeZ.mulVecZ h.hol_ride.snd)
  have hp : HolAt d.phase a := h.hol_pos.pair hm
  have e : difZ d.phase a (0,1) = ham d.metric (d.phase a) := by
    obtain ⟨t, w, r⟩ := h.ready
    exact Cot.pull hc h.hol_ride hp
      (r.fire_laws _ (mem_disc_self ..)).null r.ride_time
      (hh.mono fun _ hr => hr.match_cotangent)
  exact {
    toAfloat := h
    dchart v := by
      rw [J, jac_mulVec h.map, ← h.map.difZ_comp h.hol_pos]
      exact difZ_congr (hh.mono fun _ hr => hr.chart) _
    hol_mom := hm
    det_metric := l.det
    hol_metric := l.hol
    symm := l.symm
    speed := (hp.difZ_fst _).trans (congrArg Prod.fst e)
    force := (hp.difZ_snd _).trans (congrArg Prod.snd e) }

/-! ### Acceleration and lengths of columns -/

/-- Normalized Gram entry between two columns. -/
def bar (d : Flight) (v w : Coord K) (a : Coord K) : K :=
  Geod.bil (d.metric (d.pos a)) (difZ d.pos a v) (difZ d.pos a w)

namespace Law

theorem lower (h : d.Law a) : d.metric (d.pos a) *ᵥ d.vel a = -d.mom a := by
  change _ *ᵥ (-((d.metric (d.pos a))⁻¹ *ᵥ _)) = _
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ h.det_metric.isUnit, one_mulVec]
  rfl

theorem bar_eq (h : d.Law a) (v w : Coord K) :
    d.bar v w a = d.weight *
      Geod.bil (d.g (d.Z a)) (difZ d.Z a v) (difZ d.Z a w) := by
  rw [bar, metric_eq, h.chart, ← h.dchart, ← h.dchart]
  exact (Jacobian.pair_scale ..).trans (congrArg _ (Jacobian.pair_conj ..))

variable [ArcTheory]

theorem hol_bar (h : d.Law a) (v w : Coord K) : HolAt (d.bar v w) a :=
  (h.hol_pos.holAt_difZ_const v).dotZ
    ((h.hol_metric.comp h.hol_pos).mulVecZ (h.hol_pos.holAt_difZ_const w))

theorem hol_vel (h : d.Law a) : HolAt d.vel a :=
  (((h.hol_metric.comp h.hol_pos).matrix_invZ h.det_metric).mulVecZ h.hol_mom).neg

end Law

/-- The identities locally. -/
structure Cruising (d : Flight) (a : Coord K) : Prop extends d.Law a where
  around : ∀ᶠ b in nhdsZ a, d.Law b

theorem cruising [ArcTheory] [ShootAPI] [ConformalAPI]
    (hh : ∀ᶠ b in nhdsZ a, d.Afloat b) : d.Cruising a :=
  ⟨law hh, let ⟨p, H⟩ := hh
    ⟨p, fun _ hb => law ⟨p, (disc_subset hb).trans H⟩⟩⟩

namespace Cruising
variable [ArcTheory] (h : d.Cruising a)
include h

theorem lower_difZ (v : Coord K) :
    d.metric (d.pos a) *ᵥ difZ d.vel a v = -difZ d.mom a v -
      difZ d.metric (d.pos a) (difZ d.pos a v) *ᵥ d.vel a := by
  apply eq_sub_of_add_eq'
  exact ((((h.hol_pos.hasDifZ v).comp h.hol_metric).mulVecZ
    (h.hol_vel.hasDifZ v)).congr (h.around.mono fun _ hb => hb.lower)).uniq
      (h.hol_mom.hasDifZ v).neg

theorem accel :
    difZ d.vel a (0,1) = -(T.Glide.connection d.metric (d.pos a) (d.vel a)) := by
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr h.det_metric.isUnit)
  rw [h.lower_difZ, h.force, h.speed, T.Glide.connection, mulVec_neg, mulVec_mulVec,
    mul_nonsing_inv _ h.det_metric.isUnit, one_mulVec, neg_sub]
  congr 1
  funext i
  change -(-_ / (2:K)) = _
  rw [neg_div, neg_neg]
  rfl

theorem ddpos (v : Coord K) :
    difZ (fun b => difZ d.pos b v) a (0,1) = difZ d.vel a v :=
  (h.hol_pos.difZ_comm ..).trans (difZ_congr (h.around.mono fun _ hb => hb.speed) v)

/-- Rate of squared length on a column, with the momentum derivative out front. -/
theorem rate (v : Coord K) :
    let X := difZ d.pos a v
    let V := d.vel a
    let D := difZ d.metric (d.pos a)
    difZ (d.bar v v) a (0,1) = -2 * (X ⬝ᵥ difZ d.mom a v) +
      Geod.bil (D V) X X - 2 * Geod.bil (D X) X V := by
  have dx := (h.hol_pos.holAt_difZ_const v).hasDifZ (0,1)
  refine (dx.dotZ (((h.hol_pos.hasDifZ (0,1)).comp h.hol_metric).mulVecZ dx)).difZ.trans ?_
  rw [h.ddpos, h.speed]
  have sw := Jacobian.pair_swap h.symm (difZ d.vel a v) (difZ d.pos a v)
  unfold T.Glide.pair at sw
  rw [sw, h.lower_difZ, dotProduct_add, dotProduct_sub, dotProduct_neg]
  unfold Geod.bil
  ring

end Cruising

/-! ### At launch -/

structure Ready (d : Flight) (l : Launch K) : Prop where
  chart : HolAt d.chart (d.begin l)
  J : IsUnit (d.J (d.begin l)).det
  metric : IsUnit (d.g (d.chart (d.begin l))).det
  unit : d.m.b.pocketUnit ≠ 0
  crop : ∀ᶠ k in nhdsZ l, d.m.crop pen 115 120 k = k
  back : d.m.back d.i.south (d.begin l) (d.chart (d.begin l)) = d.begin l

def socket (d : Flight) := d.m.socket d.i d.t d.g

variable {l : Launch K}

theorem Ready.dif_begin (h : d.Ready l) (v : Launch K) :
    HasDifZ d.begin l v (pack v 0) := by
  refine hasDifZ_pi_iff.mpr (Fin.lastCases ?_ (fun j => ?_))
  · simp only [begin, Stone.embed, pack, Fin.snoc_last]
    exact .const _
  · simp only [begin, Stone.embed, pack, Fin.snoc_castSucc]
    exact ((HasDifZ.id).congr (h.crop.mono fun _ e => e.symm)).apply j

theorem ride_zero (d : Flight) (l : Launch K) :
    d.train.ride (l,0) = (d.chart (d.begin l), (d.socket l).root) :=
  sail_zero ..

namespace Ready
variable (h : d.Ready l)
include h

theorem pos : d.pos (l,0) = d.begin l := by
  change d.m.back _ (d.begin l) (d.train.ride (l,0)).1 = _
  rw [ride_zero]
  exact h.back

variable [ArcTheory]

theorem seated : d.m.Seated d.i l := by
  intro j p
  change difZ (fun k => d.chart (d.begin k)) _ _ _ = _
  have e : pack (Pi.single j 1 : Launch K) 0 = Pi.single j.castSucc 1 := by
    funext k
    fin_cases j <;> fin_cases k <;> rfl
  rw [((h.dif_begin _).comp h.chart).difZ, e]
  exact (h.chart.difZ_apply _ _).symm

theorem fits :
    (d.notch l).Fits (d.socket l) (d.J (d.begin l)) (d.m.b.pocketUnit^2) :=
  d.m.fits d.i d.t d.g l h.seated h.J h.metric h.unit

theorem mom : d.mom (l,0) = (d.notch l).key := by
  rw [Flight.mom, ride_zero, h.pos, h.fits.root, mulVec_mulVec,
    ← transpose_mul, nonsing_inv_mul _ h.J, transpose_one, one_mulVec,
    smul_smul, weight, inv_mul_cancel₀ h.fits.unit, one_smul]

theorem vel : d.vel (l,0) = (d.notch l).dir := by
  simp only [Flight.vel, Geod.vel, phase, h.mom, h.pos]
  rfl

end Ready

end Flight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
