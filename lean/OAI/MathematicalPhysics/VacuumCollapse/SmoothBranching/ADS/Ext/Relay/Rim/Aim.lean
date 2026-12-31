module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Socket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize

/-!
# Stability of aiming

Here we collect estimates *in pocket variables* on the choices we
make at launch.

* Meridian prescription: properties and stability under pitch
  changes. It is helpful to know Lipschitz dependence of the
  exact covector.
* Notch: stability of the actual null root.

Thus we can tightly calibrate a launch relative to a static target.
See also ADS `dann` on the related launches at a finer scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped KSize KSolve
open DSL Ultra ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ Geod T.Glide
open scoped Matrix

variable [Zoom]

section
variable [GenericTheory]

namespace Aim
open D.Geo D.Geo.Meridian Matrix

omit [GenericTheory] in
theorem mink_eq : (mink : Mat4 K) = diagonal ![-1,1,1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mink_size : size (mink : Mat4 K) ≤ 1 := by
  apply size_matrixK_le_iff.mpr
  intro i j
  rw [mink_eq]
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    fin_cases i <;> simp
  · rw [diagonal_apply_ne _ h, abs_zero]
    exact zero_le_one

variable {g : Mat4 K}

/-- Near flat metric. -/
structure Mild (g : Mat4 K) : Prop extends Close g

namespace Mild
variable (h : Mild g)
include h

theorem flat : size (g - mink) ≤ 0.0002 :=
  size_matrixK_le_iff.mpr h.bound

theorem val : size g ≤ 1.001 := by ksize [h.flat, mink_size]

theorem inverse : size g⁻¹ ≤ 1.01 := by
  have id : (1 : Mat4 K) = mink * mink := by
    rw [mink_eq, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  have w : size (1 - mink * g) ≤ 0.001 := by
    rw [id, size_sub_rev, ← mul_sub]
    ksize [h.flat, mink_size]
  have f : ((Fintype.card (Fin 4) : ℕ) : K) = 4 := by norm_num
  have hm := size_inv_le (P := mink) (M := g) (by rw [f]; ksolve [w])
  rw [f] at hm
  ksolve [w, hm, mink_size]

omit [GenericTheory] in
theorem scale : |K.sqrt (g 1 1) - 1| ≤ 0.001 := by
  ksolve [show |g 1 1 - 1| ≤ 2e-4 from h.bound 1 1]

end Mild

/-- Tangential ray rates together with the leading covector entries. -/
structure Target (g : Mat4 K) (h v : Vec4 K) : Prop where
  mild : Mild g
  lower : h = -(g *ᵥ v)
  dual : g⁻¹ *ᵥ h = -v
  leading : h 0 = 1
  null : h ⬝ᵥ v = 0
  tangent : v 2 = 0
  ray : size (v - stdRay false) ≤ 0.01
  near : size (h - stdHeading false) ≤ 0.01

theorem Mild.meridian [MeridianTheory] (h : Mild g) {q : K} (hq : |q| ≤ 1e-4) :
    Target g (heading g false q) (forward g false q) ∧
      heading g false q 1 = q * K.sqrt (g 1 1) :=
  let r := MeridianTheory.isDirection h.toClose false hq
  ⟨⟨h, rfl, r.dual, r.leading, r.null, r.tangent, size_vector_le_iff.mpr r.forward_bound,
    size_vector_le_iff.mpr r.bound⟩, r.axial⟩

theorem stdRay_size : size (stdRay false : Vec4 K) ≤ 1 := by
  apply size_vector_le_iff.mpr
  intro i
  fin_cases i <;> simp [stdRay, sign]

theorem stdHeading_size : size (stdHeading false : Vec4 K) ≤ 1 := by
  apply size_vector_le_iff.mpr
  intro i
  fin_cases i <;> simp [stdHeading, sign]

namespace Target
variable {h j v w : Vec4 K} (a : Target g h v) (b : Target g j w)
include a

theorem val : size h ≤ 1.01 := by ksize [a.near, stdHeading_size]

theorem speed : size v ≤ 1.01 := by ksize [a.ray, stdRay_size]

theorem vy : |v 3 - 1| ≤ 0.01 := size_vector_le_iff.mp a.ray 3

theorem vz : |v 1| ≤ 0.01 := by
  rw [← sub_zero (v 1)]
  exact size_vector_le_iff.mp a.ray 1

theorem x : |h 2| ≤ 0.01 := by
  rw [← sub_zero (h 2)]
  exact size_vector_le_iff.mp a.near 2

include b

theorem diff_y : |h 3 - j 3| ≤ |h 1 - j 1| := by
  have e : (h-j) ⬝ᵥ (v+w) = 0 := by
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, a.null, b.null, zero_add, add_zero,
      sub_eq_zero, a.lower, b.lower, neg_dotProduct, neg_dotProduct, dotProduct_comm,
      dotProduct_comm _ v]
    exact congrArg _ (Jacobian.pair_swap a.mild.symm w v)
  simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.add_apply, a.leading, b.leading,
    a.tangent, b.tangent, sub_self, zero_mul, zero_add, mul_zero, add_zero] at e
  ksolve [e, a.vz, b.vz, a.vy, b.vy]

theorem diff_vel : size (v-w) ≤ 5 * size (h-j) := by
  rw [← size_neg (v-w), neg_sub', ← a.dual, ← b.dual, ← mulVec_sub]
  ksize [a.mild.inverse]

theorem diff_x : |h 2 - j 2| ≤ 0.01 * size (h-j) := by
  have e : h-j = - (g *ᵥ (v-w)) := by rw [mulVec_sub, neg_sub', a.lower, b.lower]
  change |(h-j) 2| ≤ _
  conv_lhs =>
    rw [e, show g = g - mink + mink by rw [sub_add_cancel], add_mulVec]
  have m : (mink *ᵥ (v-w)) 2 = 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_four, mink, a.tangent, b.tangent]
  rw [Pi.neg_apply, Pi.add_apply, m, add_zero, abs_neg]
  ksize [a.mild.flat, a.diff_vel b]

/-- Stability of the entire aim from the one momentum difference. -/
theorem diff : size (h-j) ≤ |h 1 - j 1| := by
  by_contra! hh
  have r : size (h-j) ≤ max |h 1 - j 1| (0.01 * size (h-j)) := by
    apply size_vector_le_iff.mpr
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.sub_apply, a.leading, b.leading, sub_self, abs_zero]
      exact le_max_of_le_left (abs_nonneg _)
    · exact le_max_left ..
    · exact le_max_of_le_right (a.diff_x b)
    · exact le_max_of_le_left (a.diff_y b)
  ksolve [hh, r]

end Target
end Aim

namespace Notch

/-- Bounded root data. -/
structure Fit (f : Notch) : Prop where
  h : size f.h ≤ 2
  G : size f.G ≤ 2

structure Tuned (f : Notch) : Prop extends f.Fit where
  /-- The trial residual is already small. -/
  small : |f.c| ≤ 0.001
  beat : |f.b-1| ≤ 0.02

variable {f g : Notch}

theorem ender_size : size ender = 1 := by unfold ender; ksize []

omit [GenericTheory] in
theorem a_eq (f : Notch) : f.a = f.G 3 3 := by simp [a, Geod.bil, ender]

namespace Fit
variable (a : f.Fit) (b : g.Fit)
include a

theorem aa : |f.a| ≤ 2 := by
  simp only [a_eq]
  ksize [a.G]

include b
variable {r : K} (hh : size (f.h - g.h) ≤ r) (hG : size (f.G - g.G) ≤ r)

omit a b in
theorem diff_a : size (f.G - g.G) ≤ r → |f.a - g.a| ≤ r := by
  intro h
  simp only [a_eq]
  ksize [h]

include hh hG

theorem diff_gh : size (f.G *ᵥ f.h - g.G *ᵥ g.h) ≤ 16 * r := by
  ksize [hh, hG, a.h, b.G]

theorem diff_b : |f.b - g.b| ≤ 16 * r := by
  simp only [Notch.b, Geod.bil, ender, single_dotProduct, one_mul, ← neg_sub', abs_neg]
  exact size_vector_le_iff.mp (a.diff_gh b hh hG) 3

omit a b hh hG in
private theorem dot {x y u v : Vec4 K} (h₁ : size (x-y) ≤ r) (h₂ : size (u-v) ≤ 16 * r)
    (h₃ : size u ≤ 16) (h₄ : size y ≤ 2) :
    |x ⬝ᵥ u - y ⬝ᵥ v| ≤ 192*r := by
  ksize [h₁, h₂, h₃, h₄]

theorem diff_c : |f.c - g.c| ≤ 192 * r :=
  dot hh (a.diff_gh b hh hG) (by ksize [a.G, a.h]) b.h

end Fit

namespace Tuned
variable (a : f.Tuned) (b : g.Tuned)
include a

theorem margin : |f.delta - 1| ≤ 0.1 := by
  unfold delta
  ksolve [a.aa, a.beat, a.small]

theorem denom : |f.b + K.sqrt f.delta - 2| ≤ 0.2 := by
  ksolve [a.margin, a.beat]

theorem tilt_size : |f.tilt| ≤ 0.001 := by
  unfold tilt
  ksolve [a.denom, a.small]

theorem key_size : size f.key ≤ 3 := by
  unfold key
  ksize [a.h, ender_size, a.tilt_size]

variable {r : K} (hh : size (f.h - g.h) ≤ r) (hG : size (f.G - g.G) ≤ r)
include b hh hG

theorem diff_delta : |f.delta - g.delta| ≤ 500*r := by
  have e : |f.a * f.c - g.a * g.c| ≤ 400 * r := by
    ksolve [a.aa, b.small, a.diff_c b.toFit hh hG, Fit.diff_a hG]
  unfold delta
  ksolve [e, a.beat, b.beat, a.diff_b b.toFit hh hG]

theorem diff_denom :
    |(f.b + K.sqrt f.delta) - (g.b + K.sqrt g.delta)| ≤ 520*r := by
  have e : |K.sqrt f.delta - K.sqrt g.delta| ≤ 500*r := by
    have m := a.margin
    have n := b.margin
    have h : 1 ≤ K.sqrt f.delta + K.sqrt g.delta := by ksolve [m, n]
    have l : K.sqrt f.delta ^ 2 - K.sqrt g.delta ^ 2 = f.delta - g.delta := by ksolve [m, n]
    ksolve [h, l, a.diff_delta b hh hG]
  ksolve [e, a.diff_b b.toFit hh hG]

theorem diff_tilt : |f.tilt - g.tilt| ≤ 200*r := by
  let bot (f : Notch) := f.b + K.sqrt f.delta
  have e : (f.tilt - g.tilt) * bot f = f.c - g.c - g.tilt * (bot f - bot g) := by
    have m (f : Notch) (a : f.Tuned) : f.tilt * bot f = f.c :=
      div_mul_cancel₀ _ (by ksolve [a.denom])
    rw [sub_mul, m f a, mul_sub, m g b]
    ring
  ksolve [e, show |bot f - 2| ≤ _ from a.denom, show |bot f - bot g| ≤ _ from
    a.diff_denom b hh hG, b.tilt_size, a.diff_c b.toFit hh hG]

theorem diff_key : size (f.key - g.key) ≤ 201*r := by
  unfold key
  rw [add_sub_add_comm, ← sub_smul]
  ksize [hh, a.diff_tilt b hh hG, ender_size]

theorem diff_dir : size (f.dir - g.dir) ≤ 2000*r := by
  unfold dir
  rw [← neg_sub', size_neg]
  ksize [hG, a.diff_key b hh hG, a.key_size, b.G]

end Tuned

end Notch

/-! ## Compared to a tangential aim -/

namespace Aim.Target
variable {f : Notch} {g : Mat4 K} {h v : Vec4 K} (a : Aim.Target g h v)
include a

omit [GenericTheory] in
theorem notch_b : (Notch.mk h g⁻¹).b = v 3 := by
  simp [Notch.b, Geod.bil, ender, a.dual]

omit [GenericTheory] in
theorem notch_c : (Notch.mk h g⁻¹).c = 0 := by
  simp [Notch.c, Geod.bil, a.dual, a.null]

theorem tuned : (Notch.mk h g⁻¹).Tuned where
  h := a.val.trans (by norm_num)
  G := a.mild.inverse.trans (by norm_num)
  small := by rw [a.notch_c]; norm_num
  beat := by rw [a.notch_b]; exact a.vy.trans (by norm_num)

variable {r : K} (hh : size (f.h - h) ≤ r) (hG : size (f.G - g⁻¹) ≤ r) (hr : r ≤ 1e-6)
include hh hG hr

theorem tuned_of_close : f.Tuned := by
  have e : f.Fit :=
    ⟨by ksize [a.val, hh, hr], by ksize [a.mild.inverse, hG, hr]⟩
  exact ⟨e, by
      ksolve [hr, a.notch_c, e.diff_c a.tuned.toFit hh hG],
    by ksolve [hr, a.notch_b, a.vy, e.diff_b a.tuned.toFit hh hG]⟩

theorem calibrated :
    f.Tuned ∧ size (f.key - h) ≤ 201*r ∧ size (f.dir - v) ≤ 2000*r := by
  have t := a.tuned_of_close hh hG hr
  have k : (Notch.mk h g⁻¹).key = h := by
    rw [Notch.key, Notch.tilt, a.notch_c, zero_div, zero_smul, add_zero]
  have v : (Notch.mk h g⁻¹).dir = v := by
    rw [Notch.dir, k]; simp [a.dual]
  exact ⟨t, k ▸ t.diff_key a.tuned hh hG, v ▸ t.diff_dir a.tuned hh hG⟩

end Aim.Target

end

/-! ## Parks and rides

Packaging of scale arguments. We'll chiefly organize our estimates
(slot powers with base d) over one Park at a time. A Park captures
the cap parameters that do not change from year to year. A ride is
one congruence in one geometry, usable throughout the park with a
fixed slot.
-/

structure Park where
  d : K
  small : 0 < d ∧ d ≤ 0.5
  b : Ann K

structure Ride (_p : Park) (_i : Seat) where
  t : K
  g : Background K

section
variable [Request] [Design] [Block]

namespace Park
variable (p : Park)

@[expose] section

/-- Power used as small parameter. -/
abbrev ε (q : ℚ) : K := p.d ^ s q

/-- Corresponding large parameter. -/
abbrev M (q : ℚ) : K := (p.ε q)⁻¹

abbrev L := p.ε 610
abbrev yaw := p.ε 605
abbrev H := p.M 606

def m : Stone K := ⟨p.b, p.L, p.yaw, p.H⟩

end

theorem pos (q) : 0 < p.ε q := pow_pos p.small.1 _
theorem L_pos : 0 < p.L := p.pos _

end Park

namespace Short

scoped macro "ks " p:term:max " [" xs:term,* "]" : tactic =>
  `(tactic| ksolve (dial := Park.small $p) [$xs,*])

scoped macro "kv " p:term:max " [" xs:term,* "]" : tactic =>
  `(tactic| ksize (dial := Park.small $p) [$xs,*])

end Short

open scoped Short

namespace Park
variable (p : Park)

@[expose] section

/-- Working launch labels. -/
def Label (l : Launch K) := |l 2| < 110*p.L^2

/-- Working shot times. -/
def Time (s : K) := |s| < 11*p.L

end

structure Box (a : Coord K) : Prop where
  label : p.Label a.1
  time : p.Time a.2

theorem time_zero : p.Time 0 := by unfold Time; ks p []

variable (i : Seat)

@[expose] section

/-- Reference metric. -/
def ref := p.m.base pen i

def vec := D.Geo.forward (p.ref i) false 0
def vy := p.vec i 3

/-- Pocket latitude at launch. -/
def y := p.m.center pen i.gate + i.band.bar * p.L

def point : Vec4 K := ![0, 0, 0, p.y i]

/-- Explicit embedding. -/
def start (l : Launch K) := pack l (p.y i)

end

end Park

variable {p : Park} {i : Seat}

namespace Ride
variable (r : Ride p i)

@[expose] section

def f : Flight := ⟨p.m, i, r.t, r.g⟩
def pitch := p.m.pitch i r.t

/-- Aim. -/
def h := D.Geo.heading (p.ref i) false r.pitch
def v := D.Geo.forward (p.ref i) false r.pitch

end

/-- Inputs for aiming. -/
structure SetUp : Prop where
  mild : Aim.Mild (p.ref i)
  increment : |r.t| ≤ p.ε 643

/-- Preliminary launch geometry assumption at a working label. -/
structure Seated (l : Launch K) : Prop extends r.f.Ready l where
  close : size ((r.f.notch l).G - (p.ref i)⁻¹) ≤ p.ε 608 * p.L

variable {r} {l : Launch K}

theorem Seated.begin (hs : r.Seated l) : r.f.begin l = p.start i l := by
  change pack (r.f.m.crop pen 115 120 l) _ = _
  rw [NearZ.mem hs.crop]; rfl

theorem Seated.pos (hs : r.Seated l) : r.f.pos (l, 0) = p.start i l :=
  hs.toReady.pos.trans hs.begin

namespace SetUp

theorem pitch (hr : r.SetUp) : |r.pitch| ≤ 4 * p.yaw := by
  have b : |(i.band.bar : K)| ≤ 0.5 := by cases i.band <;> norm_num [Band.bar]
  change |(2 * i.band.bar + 2) * p.yaw + r.t| ≤ _
  ks p [b, hr.increment]

variable [GenericTheory] [D.Geo.MeridianTheory] (hr : r.SetUp)
include hr

theorem solution :
    Aim.Target (p.ref i) r.h r.v ∧
      r.h 1 = r.pitch * K.sqrt (p.ref i 1 1) :=
  hr.mild.meridian (by ks p [hr.pitch])

theorem target : Aim.Target (p.ref i) r.h r.v := hr.solution.1

/-- Comparison with an unpitched meridian. -/
theorem vec : size (r.v - p.vec i) ≤ p.ε 604 := by
  obtain ⟨b, e⟩ := hr.mild.meridian (q := 0) (by norm_num)
  refine (hr.target.diff_vel b).trans ((mul_le_mul_of_nonneg_left (hr.target.diff b)
    (by norm_num)).trans ?_)
  rw [hr.solution.2, e, zero_mul, sub_zero]
  ks p [hr.pitch, hr.mild.scale]

/-- Comparing aims for two rides. -/
theorem diff {r' : Ride p i} (hr' : r'.SetUp) :
    size (r.h - r'.h) ≤ 2 * |r.t - r'.t| := by
  apply (hr.target.diff hr'.target).trans
  rw [hr.solution.2, hr'.solution.2, ← sub_mul,
    show r.pitch - r'.pitch = r.t - r'.t by
      unfold Ride.pitch Stone.pitch; ring]
  ksolve [hr.mild.scale]

/-- Exact accounting for launch curvature. -/
theorem hint (l : Launch K) :
    (r.f.notch l).h = r.h + Pi.single 2 (p.H * l 2) := by
  change ![1, r.h 1, r.h 2 + p.H * l 2, r.h 3] = _
  funext j
  fin_cases j <;> simp [hr.target.leading]

theorem tuned (hl : p.Label l) (hs : r.Seated l) :
    (r.f.notch l).Tuned ∧
    size ((r.f.notch l).key - r.h) ≤ 201 * (p.ε 608 * p.L) ∧
    size ((r.f.notch l).dir - r.v) ≤ 2000 * (p.ε 608 * p.L) := by
  apply hr.target.calibrated _ hs.close (by ks p [])
  rw [hr.hint, add_sub_cancel_left, size_single]
  unfold Park.Label at hl
  kv p [hl]

end SetUp

/-- Ready with initial estimates, including tight tangency. -/
structure Launches (r : Ride p i) (l : Launch K) : Prop extends r.Seated l where
  tuned : (r.f.notch l).Tuned
  mom : size (r.f.mom (l, 0) - r.h) ≤ p.ε 607 * p.L
  vel : size (r.f.vel (l, 0) - r.v) ≤ p.ε 607 * p.L
  tangent : |r.f.vel (l, 0) 2| ≤ p.ε 607 * p.L

theorem SetUp.launch [GenericTheory] [D.Geo.MeridianTheory] [ArcTheory] (hr : r.SetUp)
    (hl : p.Label l) (hs : r.Seated l) : r.Launches l := by
  obtain ⟨ht, hm, hv⟩ := hr.tuned hl hs
  rw [← hs.toReady.mom] at hm
  rw [← hs.toReady.vel] at hv
  refine ⟨hs, ht, by ks p [hm], by ks p [hv], ?_⟩
  have x := size_vector_le_iff.mp hv 2
  rw [Pi.sub_apply, hr.target.tangent, sub_zero] at x
  ks p [x]

theorem Launches.margin [GenericTheory] [ArcTheory] (h : r.Launches l)
    {b : ℝ} (hb : 0 ≤ b) (hl : Low b (r.f.J (r.f.begin l)).det) :
    (r.f.socket l).Margin b := by
  have m : Low b (1/2 : K) := by
    simpa [show (2:ℝ) = 1+1 by norm_num, show (2:K) = 1+1 by norm_num] using
      (ExactPrice.real (c := 1/2) (by norm_num)).low.mono hb
  have hx : (1/2 : K) < (r.f.socket l).b := by
    rw [h.fits.b]
    ksolve [h.tuned.beat]
  have hy : (1/2 : K) < (r.f.socket l).delta := by
    rw [h.fits.delta]
    ksolve [h.tuned.margin]
  exact ⟨by rw [h.fits.E_det]; exact hl, by ksolve [hx], m.of_abs_le (by ksolve [hx]),
    by ksolve [hy], m.of_abs_le (by ksolve [hy])⟩

end Ride

end

/-! ## Stability in terms of metric jets

The same estimates used to tune the acceleration at launch will
also work a short way along the ray. The pocket metric is an
order-one perturbative problem at the value level; we let some of
the derivatives get larger.
-/

/-- Value and first variation of a metric. -/
@[ext] structure Gauge where
  g : Mat4 K
  grad : K4 → Mat4 K

namespace Gauge
variable (a b : Gauge)

@[expose] section

def atPoint (g : Background K) (x : K4) : Gauge :=
  ⟨g x, difZ g x⟩

def speed (p : K4) := -(a.g⁻¹ *ᵥ p)

def push (v : K4) : K4 := fun i =>
  Geod.bil (a.grad (Pi.single i 1)) v v / 2

def lower (v : K4) := a.grad v *ᵥ v - a.push v

def conn (v : K4) := a.g⁻¹ *ᵥ a.lower v

def motor (p : K4) : Phase K := (a.speed p, -a.push (a.speed p))

end

theorem motor_atPoint (g : Background K) (x p : K4) :
    (atPoint g x).motor p = ham g (x, p) :=
  Prod.ext rfl (funext fun _ => (neg_div ..).symm)

structure Diff (e : K) : Prop where
  val : size (a.g - b.g) ≤ e
  grad (v) : size (a.grad v - b.grad v) ≤ e * size v

structure Well (z : K) : Prop extends Aim.Mild a.g where
  det : IsUnit a.g.det
  grad (v) : size (a.grad v) ≤ z * size v
  sub (v w) : a.grad (v - w) = a.grad v - a.grad w
  one : 1 ≤ z

variable [GenericTheory]
variable {a b} {e z : K}

theorem Diff.mono {f : K} (d : a.Diff b e) (h : e ≤ f) : a.Diff b f :=
  ⟨d.val.trans h, fun v => (d.grad v).trans (mul_le_mul_of_nonneg_right h (size_nonneg _))⟩

theorem Diff.nonneg (d : a.Diff b e) : 0 ≤ e :=
  (size_nonneg _).trans d.val

theorem Diff.symm (d : a.Diff b e) : b.Diff a e :=
  ⟨by rw [size_sub_rev]; exact d.val,
    fun v => by rw [size_sub_rev]; exact d.grad v⟩

theorem Diff.trans {f : K} {c : Gauge} (d : a.Diff b e) (d' : b.Diff c f) :
    a.Diff c (e + f) :=
  ⟨(size_sub_le_size_sub_add_size_sub ..).trans (add_le_add d.val d'.val),
    fun v => by
      rw [add_mul]
      exact (size_sub_le_size_sub_add_size_sub ..).trans (add_le_add (d.grad v) (d'.grad v))⟩

namespace Well
variable (h : a.Well z)
include h

theorem speed (p) : size (a.speed p) ≤ 5 * size p := by
  unfold Gauge.speed
  ksize [h.inverse]

theorem entry (i) : size (a.grad (Pi.single i 1)) ≤ z := by ksize [h.grad (Pi.single i 1)]

theorem push {v} (hv : size v ≤ 20) : size (a.push v) ≤ 4000*z := by
  apply size_vector_le_iff.mpr
  intro i
  unfold Gauge.push Geod.bil
  ksize [h.entry i, hv]

theorem lower {v} (hv : size v ≤ 20) : size (a.lower v) ≤ 6000*z := by
  unfold Gauge.lower
  ksize [h.one, hv, h.grad v, h.push hv]

theorem conn {v} (hv : size v ≤ 20) : size (a.conn v) ≤ 1e5*z := by
  unfold Gauge.conn
  ksize [h.inverse, h.lower hv]

end Well

namespace Diff
variable (d : a.Diff b e) (h : a.Well z) (k : b.Well z)
include d h k

theorem inv : size (a.g⁻¹ - b.g⁻¹) ≤ 20*e := by
  rw [Matrix.inv_sub_inv (by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
    exact iff_of_true h.det k.det)]
  ksize [h.inverse, k.inverse, d.symm.val]

theorem speed {p q} (hp : size p ≤ 3) (he : size (p-q) ≤ e) :
    size (a.speed p - b.speed q) ≤ 300*e := by
  unfold Gauge.speed
  rw [← neg_sub', size_neg]
  ksize [hp, he, d.inv h k, k.inverse]

omit d h k in
private theorem dot {x y v w : K4}
    (hv : size v ≤ 80*z) (hy : size y ≤ 20)
    (hxy : size (x-y) ≤ e) (hvw : size (v-w) ≤ 100*z*e) :
    |(x ⬝ᵥ v)/2 - (y ⬝ᵥ w)/2| ≤ 5000*z*e := by
  rw [← sub_div]
  ksize [hv, hy, hxy, hvw]

variable {v w : K4} (hv : size v ≤ 20) (hw : size w ≤ 20) (he : size (v-w) ≤ e)
include hv hw he

theorem push : size (a.push v - b.push w) ≤ 5000*z*e := by
  apply size_vector_le_iff.mpr
  intro i
  rw [Pi.sub_apply, Gauge.push, Gauge.push, Geod.bil, Geod.bil]
  apply dot _ hw he
  · have e : size (a.grad (Pi.single i 1) - b.grad (Pi.single i 1)) ≤ e := by
      ksize [d.grad (Pi.single i 1)]
    ksize [e, hv, k.entry i, he, h.one]
  · ksize [hv, h.entry i]

theorem lower : size (a.lower v - b.lower w) ≤ 8000*z*e := by
  have g : size (a.grad v - b.grad w) ≤ 21*z*e := by
    apply (size_sub_le_size_sub_add_size_sub _ (b.grad v) _).trans
    rw [← k.sub]
    ksolve [he, d.grad v, k.grad (v-w), hv, k.one, d.nonneg]
  have g' : size (b.grad w) ≤ 20*z := by ksolve [k.grad w, hw, k.one]
  have l : size (a.grad v *ᵥ v - b.grad w *ᵥ w) ≤ 2000*z*e := by
    ksize [g, g', hv, he]
  rw [Gauge.lower, Gauge.lower, sub_sub_sub_comm]
  apply (size_sub_le ..).trans
  ksolve [l, d.push h k hv hw he, h.one, d.nonneg]

theorem conn : size (a.conn v - b.conn w) ≤ 1e6*z*e := by
  unfold Gauge.conn
  ksize [d.inv h k, h.lower hv, k.inverse, d.lower h k hv hw he]

omit hv hw he in
theorem motor {p q} (hp : size p ≤ 3) (hq : size q ≤ 3) (he : size (p-q) ≤ e) :
    size (a.motor p - b.motor q) ≤ 1e7*z*e := by
  have f := d.speed h k hp he
  have l := (d.mono (show e ≤ 300*e by ksolve [d.nonneg])).push h k
    (by ksolve [h.speed p, hp]) (by ksolve [k.speed q, hq]) f
  unfold Gauge.motor
  rw [Prod.mk_sub_mk, size_prod, ← neg_sub', size_neg]
  ksolve [l, f, h.one, d.nonneg]

end Diff

end Gauge

open scoped Short

variable [Request] [Design] [Block]

namespace Park
variable (p : Park)

@[expose] section

/-- Neighborhood in pocket coordinates covering all shots we use,
with plenty of spare room. -/
def Sea (x : K4) := |x 2| ≤ p.ε 603

/-- Pilot metric jet. -/
def jet : K4 → Gauge := Gauge.atPoint p.b.gPocket

def pole (i : Seat) := p.jet (p.point i)

/-- Depth component of the negative acceleration of the pilot
shot at tangency. -/
def accel (i : Seat) := (p.pole i).conn (p.vec i) 2

def bend (i : Seat) := p.accel i / (2 * p.vy i ^ 2)

end

structure Pilot : Prop where
  pole (i) : (p.jet (p.point i)).g = p.ref i
  bend (i) : |p.bend i - 0.5| ≤ 0.001
  well {x} : p.Sea x → (p.jet x).Well (p.M 601)
  lip {x y} : p.Sea x → p.Sea y → (p.jet x).Diff (p.jet y) (p.M 601 * size (x-y))
  slide {x y} : p.Sea x → x 2 = y 2 → x 3 = y 3 → p.jet x = p.jet y

end Park

variable {p : Park} {i : Seat}

namespace Ride
variable (r : Ride p i)

@[expose] def jet : K4 → Gauge := Gauge.atPoint r.f.metric

/-- Hypotheses on the pocket metric. -/
structure Trained : Prop where
  pilot : p.Pilot
  increment : |r.t| ≤ p.ε 643
  well {x} : p.Sea x → (r.jet x).Well (p.M 601)
  lip {x y} : p.Sea x → p.Sea y → (r.jet x).Diff (r.jet y) (p.M 601 * size (x-y))
  match_pilot {x} : p.Sea x → (r.jet x).Diff (p.jet x) (p.ε 643)
  slide {x y} : p.Sea x → x 2 = y 2 → x 3 = y 3 →
    (r.jet x).Diff (r.jet y) (p.ε 643 * size (x-y))

end Ride

namespace Park

theorem point_depth : p.point i 2 = 0 := rfl
theorem point_last : p.point i 3 = p.y i := rfl

theorem point_sea : p.Sea (p.point i) := by
  unfold Sea; rw [point_depth, abs_zero]
  exact (p.pos _).le

theorem start_depth (l) : p.start i l 2 = l 2 := rfl
theorem start_last (l) : p.start i l 3 = p.y i := rfl

theorem Label.sea {l} (hl : p.Label l) : p.Sea (p.start i l) := by
  unfold Sea; rw [start_depth]
  unfold Label at hl
  ks p [hl]

namespace Pilot
variable (hp : p.Pilot)
include hp

theorem pole_well (i) : (p.pole i).Well (p.M 601) := hp.well point_sea

theorem mild (i) : Aim.Mild (p.ref i) := hp.pole i ▸ (hp.well point_sea).toMild

variable [GenericTheory] [D.Geo.MeridianTheory]

theorem target (i) : Aim.Target (p.ref i) (D.Geo.heading (p.ref i) false 0) (p.vec i) :=
  ((hp.mild i).meridian (by norm_num)).1

theorem vy (i) : |p.vy i - 1| ≤ 0.01 := (hp.target i).vy

theorem vy_pos (i) : 0 < p.vy i := by ksolve [hp.vy i]

theorem accel_eq (i) : p.accel i = p.bend i * (2 * p.vy i ^ 2) :=
  (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ (hp.vy_pos i).ne'))).symm

theorem accel (i) : |p.accel i - 1| ≤ 0.023 := by
  rw [hp.accel_eq]
  ksolve [hp.bend i, hp.vy i]

end Pilot

end Park

namespace Ride.Trained
variable {r : Ride p i} (tr : r.Trained)
include tr

theorem setup : r.SetUp := ⟨tr.pilot.mild i, tr.increment⟩

variable [GenericTheory]

/-- Compare to the static reference at launch, retaining the small
*depth* scale in the error. -/
theorem start {l} (hl : p.Label l) :
    (r.jet (p.start i l)).Diff (p.pole i) (p.ε 609 * p.L) := by
  let x := p.start i l - Pi.single 2 (l 2)
  have x2 : x 2 = p.point i 2 := by simp [x, Park.start_depth, Park.point_depth]
  have x3 : x 3 = p.point i 3 := by simp [x, Park.start_last, Park.point_last]
  have sea : p.Sea x := by
    unfold Park.Sea; rw [x2]; exact Park.point_sea

  unfold Park.pole
  rw [← tr.pilot.slide sea x2 x3]
  apply ((tr.match_pilot hl.sea).trans (tr.pilot.lip hl.sea sea)).mono
  rw [show _ - x = Pi.single 2 (l 2) from sub_sub_cancel _ _, size_single]
  unfold Park.Label at hl
  kv p [hl]

theorem seated {l} (hl : p.Label l) (h : r.f.Ready l) : r.Seated l := by
  refine ⟨h, ?_⟩
  change size ((r.jet (pack (r.f.m.crop pen 115 120 l) (p.y i))).g⁻¹ - _) ≤ _
  rw [NearZ.mem h.crop, ← tr.pilot.pole]
  refine ((tr.start hl).inv (tr.well hl.sea) (tr.pilot.pole_well i)).trans ?_
  ks p []

theorem launches [ArcTheory] [D.Geo.MeridianTheory] {l} (hl : p.Label l)
    (h : r.f.Ready l) : r.Launches l :=
  tr.setup.launch hl (tr.seated hl h)

/-- Calibration of acceleration for the shot. Use wherever the
velocity is still close to the unperturbed direction and the shot
still close to its launch. -/
theorem acceleration [D.Geo.MeridianTheory] {l} (hl : p.Label l) {x v : K4}
    (s : p.Sea x) (hx : size (x - p.start i l) ≤ p.ε 604)
    (hv : size (v - p.vec i) ≤ 2 * p.ε 604) :
    |connection r.f.metric x v 2 - p.accel i| ≤ p.ε 602 := by
  have d := (tr.lip s hl.sea).trans (tr.start hl)
  have e : (r.jet x).Diff (p.pole i) (p.ε 603) :=
    d.mono (by ks p [hx])
  have hp := (tr.pilot.target i).speed
  have vs : size v ≤ 20 := by kv p [hp, hv]
  have c := e.conn (tr.well s) (tr.pilot.pole_well i)
    vs (hp.trans (by norm_num)) (by ks p [hv])
  exact (size_vector_le_iff.mp c 2).trans (by ks p [])

end Ride.Trained

theorem Ride.Launches.initial [GenericTheory] [D.Geo.MeridianTheory]
    {r : Ride p i} {l} (h : r.Launches l) (hr : r.Trained) (hl : p.Label l) :
    |connection r.f.metric (r.f.pos (l, 0)) (r.f.vel (l, 0)) 2 - p.accel i| ≤ p.ε 602 := by
  rw [h.toSeated.pos]
  refine hr.acceleration hl hl.sea ?_ ?_
  · rw [sub_self, size_zero]
    exact (p.pos _).le
  · apply (size_sub_le_size_sub_add_size_sub _ r.v _).trans
    ks p [h.vel, hr.setup.vec]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
