module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Model.Spacetime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Ratio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Radial gas

Define the square-root brightness (`root`) in punctured space and
prove its regularity (`Family.root`). We exploit deep divisibility
of W near the directions grazing a horizon generator. We use the
unmodified metric g to define velocities (conformal factor doesn't
affect the Hamiltonian).

We do the geometry of the change of momentum variables
(`Spot.injective`, `Spot.covers`, `Spot.jacobian`), for the Einstein
equation in `Implementation`. We also derive properties for the
ray geometry of [V] C6 (`Good.exterior`, `Good.motion_gap`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Model

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Entries Est Price

open Set Filter Real Red
open Cyl (Side)
open scoped Topology Rules

variable {n : ℕ} {f : ℝ → Model} {m : Model} {i : Side}
  {x : X 4} {t y : ℝ}

variable {z : RayPt} {p : X 3}

/-! ## Gas formula

For phase point z (x, spatial covariant momentum), vel is full
velocity; kick scales this by r. Thus

    r • kick = velocity for product metric r⁻² g.

In particular the components of kick in our scaled frame are
ordinary product-metric variables:

    a,b       va,vb: null frame components
    vy        velocity in global y = a + q b
    ℒ         squared angular momentum = 2ab
    charge    homothetic charge (up to sign) = a − q b.

For ℒ positive we take a pair of ratios

    C = charge²/ℒ,    D = vy*charge/ℒ.

The optical speed v should be

    v = D/√C,

i.e. `vy` per unit angular momentum, with a sign. For C below 1 we
use a smoothed formula with `sqr`; this contributes nothing to
brightness as `μ(v) ≤ C` and support requires `μ ≥ 2`.
-/

def vel (m : Model) (z : RayPt) := Ray.vel (m.g z.1) 0 z.2
def kick (m : Model) (z : RayPt) := m.r z.1 • m.vel z

def ℒ (m : Model) (z : RayPt) := len (m.θ z.1 (m.kick z)) ^ 2
def vy (m : Model) (z : RayPt) := m.Y z.1 (m.kick z)

def va (m : Model) (i : Side) (z : RayPt) := m.α i z.1 (m.kick z)
def vb (m : Model) (i : Side) (z : RayPt) := m.β i z.1 (m.kick z)
def charge (m : Model) (i : Side) (z : RayPt) :=
  m.va i z - (m.here i z.1).q * m.vb i z

def num (m : Model) (i : Side) (z : RayPt) :=
  (m.charge i z ^ 2, m.vy z * m.charge i z)
def ratio (m : Model) (i : Side) (z : RayPt) :=
  (m.ℒ z)⁻¹ • m.num i z
def read (p : ℝ × ℝ) := p.2 / sqr p.1

/-- Regularized optical speed v. -/
def optic (m : Model) (i : Side) (z : RayPt) := read (m.ratio i z)

/-- Signed angular amplitude when lit. -/
def amp (m : Model) (i : Side) (z : RayPt) := m.charge i z / sqr (m.ratio i z).1

def weight (m : Model) (x : X 4) := (√π)⁻¹ * len x * m.r x

def light (m : Model) (i : Side) (z : RayPt) :=
  m.weight z.1 * ((m.here i z.1).W (m.optic i z) / m.ℒ z)

open scoped Classical in
/-- Root gas in `Red` normalization:
`π^(-1/2) * len(x) * r * W(v)/ℒ` off the axis, zero on axis
(and zero on radial directions by the division convention). -/
def root (m : Model) (z : RayPt) :=
  if z.1.tail = 0 then 0 else m.light (m.pick (m.coord z.1)) z

def gas (m : Model) : Br := fun x p => m.root (x, p)
def bright (m : Model) : Br := fun x p => m.root (x, p) ^ 2

lemma vy_split (m : Model) (i z) :
    m.vy z = m.va i z + (m.here i z.1).q * m.vb i z := m.Y_split i _ _

lemma ℒ_nonneg (m : Model) (z) : 0 ≤ m.ℒ z := sq_nonneg _

lemma weight_pos (m : Model) (hx : x ≠ 0) : 0 < m.weight x :=
  mul_pos (mul_pos (by positivity) (len_pos.mpr hx)) (m.r_pos _)

lemma On.phys (h : m.On i x) : (m.here i x).Physical :=
  (h.sound h.mem).physical

lemma On.bound (h : m.On i x) : (m.here i x).q ≤ 32 :=
  (h.sound h.mem).bounded

/-! ## Consistency -/

lemma On.other (h : m.On i z.1) (ho : m.On i.other z.1) :
    m.light i.other z = m.light i z := by
  have q := h.signsHere.right.mpr (h.both ho)
  have c : m.charge i.other z = -m.charge i z := by
    obtain ⟨a, b⟩ := h.rev_frame ho (m.kick z)
    rw [charge, va, vb, a, b, h.revHere ho, State.rev_q]
    entries (defs := [charge, va, vb]) [q.ne']
  have a : m.optic i.other z = -m.optic i z := by
    simp [optic, read, ratio, num, c, neg_div]
  rw [light, light, a, h.revHere ho, h.phys.rev_W q]

/-- Local formula on either side. -/
lemma On.root_light (h : m.On i z.1) : m.root z = m.light i z := by
  rw [root, ite_eq_right h.tail]
  have a := h.on_pick
  generalize m.pick (m.coord z.1) = j at a ⊢
  cases i <;> cases j
  · rfl
  · exact h.other a
  · exact h.other a
  · rfl

lemma light_radial (m : Model) (i) (hz : m.ℒ z = 0) : m.light i z = 0 := by
  simp [light, hz]

lemma vel_scale (m : Model) (x p) {r : ℝ} (hr : 0 ≤ r) :
    m.vel (x, r • p) = r • m.vel (x, p) := by
  unfold vel
  simpa using Ray.vel_dil (m.g x) 0 hr p

lemma vel_zero (m : Model) (x) : m.vel (x, 0) = 0 := by
  simpa using m.vel_scale x 0 (le_refl 0)

lemma root_zero (m : Model) (x) : m.root (x, 0) = 0 := by
  simp [root, light, ℒ, kick, vel_zero, θ]

lemma root_axis (m : Model) (hz : z.1.tail = 0) : m.root z = 0 := by simp [root, hz]

lemma Good.root_nonneg (h : m.Good) (z) : 0 ≤ m.root z := by
  unfold root; split
  · exact le_rfl
  rename_i hx
  have a := (show m.At z.1 from ⟨h, hx⟩).on_pick
  exact mul_nonneg (m.weight_pos a.ne).le (div_nonneg (a.phys.nonneg _) (m.ℒ_nonneg _))

lemma Good.deep_root (h : m.Good) (hx : m.Deep i x) (p) :
    m.root (x, p) = 0 := by
  by_cases hc : x.tail = 0
  · exact m.root_axis hc
  have hy : m.rel i x ≤ m.base i := by price only [hx.2 hc]
  have a : m.On i x := ⟨⟨h, hc⟩, hy.trans_lt (h.base_top i)⟩
  have b : (m.here i x).B = 0 := by rw [here, h.toLaws.flat i hy]; rfl
  simp [a.root_light (z := (x, p)), light, State.W, b]

lemma Good.center_bright (h : m.Good) (hx : x ≠ 0) (hc : x.tail = 0) :
    ∀ᶠ u in 𝓝 x, m.bright u = 0 := by
  obtain ⟨i, hi⟩ := center_split hx hc
  filter_upwards [h.deep hc hi] with u hu
  funext p; simp [bright, h.deep_root hu p]

/-! ## Symmetries -/

lemma Good.scale_both (h : m.Good) (x p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    m.root (a • x, b • p) = b⁻¹ ^ 2 * m.root (x, p) := by
  have y := m.coord_scale x ha
  simp only [root, X.tail_smul, smul_eq_zero, ha.ne', false_or, y]
  split
  · rw [mul_zero]
  rename_i hx
  have r := (show m.At x from ⟨h, hx⟩).r_scale ha
  have ab := mul_pos ha hb
  have k : m.kick (a • x, b • p) = (a*b) • m.kick (x, p) := by
    rw [kick, m.vel_scale _ _ hb.le, vel]; dsimp only
    rw [r, m.g_css _ ha]
    entries (defs := [kick, vel])
  generalize m.pick (m.coord x) = i
  have s := normal_scale x ha
  have yy : m.vy (a • x, b • p) = (a*b) * m.vy (x, p) := by
    rw [vy, k, Y_smul]; simp only [vy, Y, y, s]
  have c : m.charge i (a • x, b • p) = (a*b) * m.charge i (x, p) := by
    rw [charge, va, vb, k, α_smul, β_smul]
    simp only [charge, va, vb, α, β, here, rel, S, Y, y, s]
    entries
  have e : m.ℒ (a • x, b • p) = (a*b)^2 * m.ℒ (x, p) := by
    rw [ℒ, k, θ_smul, len_smul, abs_of_pos ab, mul_pow]
    simp only [ℒ, θ, y, s]
  have rr : m.ratio i (a • x, b • p) = m.ratio i (x, p) := by
    simp only [ratio, num, e, c, yy, Prod.smul_mk, smul_eq_mul]
    congr 1 <;> entries [ha.ne', hb.ne']
  simp only [light, weight, optic, rr, e, len_smul, abs_of_pos ha, r, here, rel, y]
  entries [ha.ne']

lemma Good.root_css (h : m.Good) (x p) {a : ℝ} (ha : 0 < a) :
    m.root (a • x, p) = m.root (x, p) := by
  simpa using h.scale_both x p ha zero_lt_one

lemma Good.root_scale (h : m.Good) (x p) {a : ℝ} (ha : 0 < a) :
    m.root (x, a • p) = a⁻¹ ^ 2 * m.root (x, p) := by
  simpa using h.scale_both x p zero_lt_one ha

namespace Rotation

variable {R : Mat 3}

lemma vel (h : Rotation R) (hm : m.Good) (hx : x ≠ 0) (p) :
    m.vel (rotate R x, R.mv p) = rotate R (m.vel (x, p)) := by
  have a := Ray.vel_tail (hm.temporal ((h.zero4 x).not.mpr hx))
    (μ := 0) (v := rotate R (m.vel (x, p)))
    (by
      rw [h.bil]
      exact Ray.bil_vel (hm.temporal hx) (Ray.radicand_nonneg (hm.temporal hx) le_rfl _))
    (by
      have t := (Ray.future_vel (hm.temporal hx) (le_refl 0) p).2
      simpa [rotate, Model.vel, dtCov] using t)
  rw [h.mv, rotate_tail, Model.vel, Ray.mv_vel (hm.temporal hx)] at a
  exact a

lemma root (h : Rotation R) (hm : m.Good) (x p) :
    m.root (rotate R x, R.mv p) = m.root (x, p) := by
  simp only [Model.root, h.tail, h.coord]
  split
  · rfl
  rename_i hx
  have k : m.kick (rotate R x, R.mv p) = rotate R (m.kick (x, p)) := by
    rw [kick, h.vel hm (ne_tail hx)]
    simp only [kick, h.r]
    entries (defs := [rotate])
  simp only [light, weight, h.length4, h.r, optic, ratio, num, charge, va, vb, α, β,
    here, rel, vy, ℒ, k, h.coord, h.S, h.Y, h.θ, h.length]

end Rotation

/-! ## Photon variables -/

/-- A phase point in the working region of one orientation. -/
structure Photon (m : Model) (i : Side) (z : RayPt) : Prop extends m.On i z.1 where
  p : z.2 ≠ 0

namespace Photon
variable (h : m.Photon i z)
include h

lemma null : (m.g z.1).bil (m.vel z) (m.vel z) = 0 :=
  (Ray.lightlike_vel (h.temporal h.ne) h.p).1

lemma forward : 0 < m.vel z 0 := by
  simpa [vel, dtCov] using (Ray.lightlike_vel (h.temporal h.ne) h.p).2

lemma kick_pos : 0 < m.kick z 0 := mul_pos (m.r_pos _) h.forward

lemma ang_sq : m.ℒ z = 2 * m.va i z * m.vb i z := by
  have a : (m.g z.1).bil (m.kick z) (m.kick z) = 0 := by
    rw [kick, Mat.bil_smul_left, Mat.bil_smul_right, h.null]; simp
  rw [h.metric] at a
  rw [ℒ, len_sq_dot, va, vb]; price only [a]

lemma time_split :
    m.kick z 0 = m.va i z * m.tn i (m.rel i z.1) + m.vb i z * m.tk i (m.rel i z.1) := h.time i _

lemma components : 0 ≤ m.va i z ∧ 0 ≤ m.vb i z ∧ 0 < m.va i z + m.vb i z := by
  price only [h.times, h.time_split, h.kick_pos, h.ang_sq, m.ℒ_nonneg z]

end Photon

/-- Speed range for parametrizing the gas momentum integral. -/
def active (s : State) := {v | 1 < s.μ v ∧ s.z v ≠ 0}

variable {s : State} {v : ℝ}

lemma active_open (s : State) : IsOpen (active s) :=
  (isOpen_lt continuous_const s.continuous_μ).inter
    (isOpen_ne_fun s.continuous_z continuous_const)

lemma active_support (h : s.Physical) (hv : s.B v ≠ 0) : v ∈ active s :=
  ⟨(show (1:ℝ) < 2 by norm_num).trans_le (h.support v hv).1,
    fun he => hv (h.z_zero he)⟩

/-- With `v=D/sqr(C)` we have `μ(v) ≤ C`;
thus if `μ(v)>1` the square root is exact. -/
private lemma exact_energy {C D q : ℝ} (hn : 0 ≤ C + 2*q)
    (hd : D^2 = (C+2*q) * C) (hv : 1 < (D / sqr C)^2 - 2*q) :
    (D / sqr C)^2 - 2*q = C := by
  have le : C ≤ sqr C ^ 2 := by
    rw [sqr, sq_sqrt (soften_pos _).le]
    exact Fillet.left_le_blend (half_pos zero_lt_one) ..
  have z : (D / sqr C)^2 ≤ C + 2*q := by
    rw [div_pow, div_le_iff₀ (pow_pos (sqr_pos C) _), hd]
    exact mul_le_mul_of_nonneg_left le hn
  rw [div_pow, hd, sqr_sq (by price)]
  price

/-- Lit photon. Here `amp²=ℒ`, `amp*v=vy`, `b*z(v)=amp`:
the key identities both for regularity and for launching particles. -/
structure Lit (m : Model) (i : Side) (z : RayPt) : Prop extends m.Photon i z where
  root_ne : m.root z ≠ 0

namespace Lit
variable (h : m.Lit i z)
include h

lemma ang_pos : 0 < m.ℒ z :=
  (m.ℒ_nonneg z).lt_of_ne (fun e => h.root_ne
    (h.root_light.trans (m.light_radial i e.symm)))

lemma vb_pos : 0 < m.vb i z := by price only [h.components, h.ang_sq, h.ang_pos]

lemma B_ne : (m.here i z.1).B (m.optic i z) ≠ 0 := by
  intro e; apply h.root_ne; simp [h.root_light, light, State.W, e]

lemma μ : (m.here i z.1).μ (m.optic i z) ∈ Icc 2 441 :=
  h.phys.support _ h.B_ne

lemma optic_mem : m.optic i z ∈ active (m.here i z.1) :=
  active_support h.phys h.B_ne

lemma energy : (m.here i z.1).μ (m.optic i z) = (m.ratio i z).1 := by
  have a : (m.ratio i z).1 + 2 * (m.here i z.1).q =
      m.vy z ^ 2 / m.ℒ z := by
    rw [m.vy_split i z, ratio, num, charge]
    simp only [Prod.smul_fst, smul_eq_mul]
    entries [h.ang_sq, h.ang_pos.ne']
  refine exact_energy ?_ ?_ h.optic_mem.1
  · rw [a]; exact div_nonneg (sq_nonneg _) h.ang_pos.le
  · rw [a]
    simp only [ratio, num, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    entries

lemma energy_sq : sqr (m.ratio i z).1 ^ 2 = (m.ratio i z).1 := by
  rw [← h.energy]; exact sqr_sq h.optic_mem.1.le

lemma amp_sq : m.amp i z ^ 2 = m.ℒ z := by
  rw [amp, div_pow, div_eq_iff (pow_pos (sqr_pos _) _).ne', h.energy_sq]
  simp [ratio, num, h.ang_pos.ne']

lemma amp_optic : m.amp i z * m.optic i z = m.vy z := by
  rw [amp, optic, read, div_mul_div_comm, ← sq,
    div_eq_iff (pow_pos (sqr_pos _) _).ne', h.energy_sq]
  simp only [ratio, num, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; entries

lemma vb_z : m.vb i z * (m.here i z.1).z (m.optic i z) = m.amp i z := by
  have a : m.amp i z * (m.here i z.1).z (m.optic i z) = 2 * m.va i z := by
    rw [State.z, State.e, h.energy, mul_add, h.amp_optic, amp,
      div_mul_cancel₀ _ (sqr_pos _).ne', charge, m.vy_split i z]
    entries
  price +ideal only [h.ang_pos, h.amp_sq, h.ang_sq, a]

lemma va_eq : m.va i z = m.vb i z * ((m.here i z.1).z (m.optic i z)^2 / 2) := by
  price +ideal only [h.vb_z, h.vb_pos, h.amp_sq, h.ang_sq]

lemma compact_ratio : m.ratio i z ∈ Icc 2 441 ×ˢ Icc (-672) 672 := by
  have s := h.phys.small h.bound h.B_ne
  have d : (m.ratio i z).2 = m.optic i z * sqr (m.ratio i z).1 := by
    rw [optic, read, div_mul_cancel₀ _ (sqr_pos _).ne']
  refine ⟨by rw [← h.energy]; exact h.μ, ?_⟩
  have b : sqr (m.ratio i z).1 ≤ 21 := by price only [h.energy_sq, h.energy, h.μ]
  price only [d, s, b, sqr_pos (m.ratio i z).1]

end Lit

/-! ## Regularity

On photons write the root as

    ℒ^(k+1) * lift(point, momentum, ratio),

where ℒ, numerator of ratio and lift are jointly regular to order
`k < n`. Moreover the ratio stays in a fixed compact set where
the root is nonzero; this gives regularity by `Ratio.joint`. In
the lift we use `W/z^(2(k+2))`, also regular; when the ray is lit,

    b z = amp,    a = b z²/2,
    z² = ℒ * ((1+z²/2)/(a+b))².

In particular there's no need to divide even by b. This deep
divisibility of W counters both the singularity in the optical speed
and the ℒ denominator in the root.
-/

def lift (m : Model) (i : Side) (k : ℕ) (u : RayPt × ℝ × ℝ) :=
  let v := read u.2
  let s := m.here i u.1.1
  m.weight u.1.1 * s.wave (2*(k+2)) v *
    ((1 + s.z v ^ 2 / 2) / (m.va i u.1 + m.vb i u.1)) ^ (2*(k+2))

lemma Photon.lift (h : m.Photon i z) (k : ℕ) :
    m.root z = m.ℒ z ^ (k+1) * m.lift i k (z, m.ratio i z) := by
  rw [h.root_light, light, Model.lift]
  dsimp only
  rw [← optic, State.wave]
  by_cases j : m.ℒ z = 0
  · simp [j]
  by_cases w : (m.here i z.1).W (m.optic i z) = 0
  · simp [w]
  have lit : m.Lit i z := ⟨h, by
    rw [h.root_light, light]; exact mul_ne_zero (m.weight_pos h.ne).ne' (div_ne_zero w j)⟩
  have e : m.ℒ z * ((1 + (m.here i z.1).z (m.optic i z) ^ 2 / 2) /
      (m.va i z + m.vb i z)) ^ 2 = (m.here i z.1).z (m.optic i z) ^ 2 := by
    rw [← lit.amp_sq, ← lit.vb_z]
    entries [lit.va_eq, h.components.2.2.ne']
  have ep := congrArg (· ^ (k+2)) e
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ (m.ℒ z) (k+1)] at ep
  entries (gb := 1) [ep, lit.ang_pos.ne', pow_ne_zero (2*(k+2)) lit.optic_mem.2]

namespace Family

variable {k : ℕ}

lemma vel (h : Family n f) (hk : k < n) (hx : z.1 ≠ 0) (hp : z.2 ≠ 0) (t) :
    Joint k (fun t => (f t).vel) t z := by
  have a : Joint k (fun t (z : RayPt) => ((f t).g z.1, (0:ℝ), z.2)) t z := by
    est [h.g hk t hx]
  have b := (h.good t).temporal hx
  exact a.post ((Ray.vel_reg b ((Ray.radicand_zero_pos b).mpr hp)).lower le_top)

lemma evPhoton (h : Family n f) (hz : (f t).Photon i z) :
    ∀ᶠ w in 𝓝 (t, z), (f w.1).Photon i w.2 := by
  filter_upwards [(continuousAt_fst.prodMk continuousAt_snd.fst).eventually (h.evOn hz.toOn),
    continuousAt_snd.snd.eventually_ne hz.p] with w hw hp
  exact ⟨hw, hp⟩

lemma kinetic (h : Family n f) (hk : k < n) (hz : (f t).Photon i z) :
    Joint k (fun t => (f t).charge i) t z ∧
    Joint k (fun t => (f t).vb i) t z ∧
    Joint k (fun t => (f t).va i) t z ∧
    Joint k (fun t => (f t).vy) t z ∧
    Joint k (fun t => (f t).ℒ) t z := by
  have v : Joint k (fun t => (f t).kick) t z := by
    unfold kick
    est [h.vel hk hz.ne hz.p t, h.r t hz.tail]
  have lo : (k : ℕ∞) ≤ n := by exact_mod_cast hk.le
  obtain ⟨s, y, d⟩ := h.decode hk joint_id.fst v hz.tail
  have a : Joint k (fun t (z : RayPt) => (f t).rel i z.1) t z :=
    ((h.rel i t hz.tail).of_le lo).comp joint_id.fst
  have q := ((h.reg hz.mem).q.of_le lo).comp a
  have l := ((h.reg hz.mem).l.of_le lo).comp a
  have b : Joint k (fun t => (f t).vb i) t z :=
    (joint_const.mul s).add (l.mul y)
  have c := y.sub (q.mul b)
  exact ⟨c.sub (q.mul b), b, c, y, d.post' contDiff_len_sq⟩

lemma weight (h : Family n f) (t) (hx : x.tail ≠ 0) :
    Joint n (fun t => (f t).weight) t x := by
  unfold Model.weight
  est [h.r t hx]
  exact ne_tail hx

lemma lift (h : Family n f) (hk : k < n) (hz : (f t).Photon i z) (p) :
    Joint k (fun t => (f t).lift i k) t (z, p) := by
  have lo : (k : ℕ∞) ≤ n := by exact_mod_cast hk.le
  have v : Joint k (fun _ u => read u.2) t (z, p) := by
    unfold read; est; exact (sqr_pos _).ne'
  have a : Joint k (fun t u => (f t).rel i u.1.1) t (z, p) :=
    ((h.rel i t hz.tail).of_le lo).comp joint_id.fst.fst
  have e := (((h.reg hz.mem).lower lo).comp a).z v
  have w := (((h.high hz.mem).wave (read p) (2*(k+2)) (by have := h.room; omega)).of_le lo).comp
    (a.prodMk v)
  obtain ⟨_, b, c, _⟩ := h.kinetic hk hz
  unfold Model.lift here
  dsimp only at w ⊢
  est [h.weight t hz.tail]
  · exact hz.components.2.2.ne'
  · norm_num

lemma root_photon (h : Family n f) (hk : k < n) (hz : (f t).Photon i z) :
    Joint k (fun t => (f t).root) t z := by
  have c : IsCompact (Icc (2:ℝ) 441 ×ˢ Icc (-672:ℝ) 672) := isCompact_Icc.prod isCompact_Icc
  refine (Ratio.joint (a := fun t => (f t).ℒ) (b := fun t => (f t).num i)
    (g := fun t => (f t).lift i k) c ?_).congr
      ((h.evPhoton hz).mono fun _ hu => hu.lift k)
  filter_upwards [h.evPhoton hz] with w hw
  obtain ⟨d, _, _, y, e⟩ := h.kinetic hk hw
  refine ⟨e, (JointEst.pow d 2).prodMk (y.mul d), h.lift hk hw, fun ne => ?_⟩
  exact Lit.compact_ratio ⟨hw, (hw.lift k).trans_ne ne⟩

/-- Joint regularity of the gas, including through both centers. -/
lemma root (h : Family n f) (hk : k < n) (t) (hx : z.1 ≠ 0) (hp : z.2 ≠ 0) :
    Joint k (fun t => (f t).root) t z := by
  by_cases hc : z.1.tail = 0
  · obtain ⟨i, hi⟩ := center_split hx hc
    exact joint_const.congr
      (((continuousAt_fst.prodMk continuousAt_snd.fst).eventually (h.deep hc hi t)).mono
        fun w hw => (h.good w.1).deep_root hw w.2.2)
  · have a : (f t).At z.1 := ⟨h.good t, hc⟩
    exact h.root_photon hk ⟨a.on_pick, hp⟩

end Family

/-! ### Individual regularity and bounds -/

lemma Good.root_reg (h : m.Good) (hx : z.1 ≠ 0) (hp : z.2 ≠ 0) :
    CAt 5 m.root z :=
  (h.family.root (k := 5) (by decide) 0 hx hp).contDiffAt

lemma Good.bright_reg (h : m.Good) (hx : z.1 ≠ 0) (hp : z.2 ≠ 0) :
    CAt 5 (Function.uncurry m.bright) z := (h.root_reg hx hp).pow _

lemma Good.gas (h : m.Good) : Gas 2 m.gas where
  zeroX _ := m.root_axis rfl
  zeroP _ := m.root_zero _
  hom x p _ ha := h.root_scale x p ha
  reg _ _ hx hp := (h.root_reg (z := (_, _)) hx hp).lower (by decide)
  bound := by
    have v : ContinuousOn m.root (StableAttractors.shell 4 ×ˢ StableAttractors.shell 3) :=
      fun _ hz => (h.root_reg (ne_zero_of_mem_shell hz.1) (ne_zero_of_mem_shell hz.2)).continuousAt
        |>.continuousWithinAt
    obtain ⟨c, hc⟩ := ((isCompact_shell 4).prod (isCompact_shell 3)).exists_bound_of_continuousOn v
    refine ⟨max c 0, fun x p hp => ?_⟩
    change |m.root (x, p)| ≤ _
    by_cases hx : x = 0
    · rw [hx, m.root_axis rfl, abs_zero]; exact le_max_right ..
    rw [← h.root_css x p (inv_pos.mpr (len_pos.mpr hx))]
    exact (hc (ang x, p) ⟨ang_mem hx, mem_shell.mpr hp⟩).trans (le_max_left ..)

/-! ## Frame matrix -/

/-- Choice of angular orthonormal frame. -/
structure Axle where
  n : X 3
  e : X 3
  f : X 3
  nn : n ⬝ᵥ n = 1
  ne' : n ⬝ᵥ e = 0
  nf : n ⬝ᵥ f = 0
  ee : e ⬝ᵥ e = 1
  ef : e ⬝ᵥ f = 0
  ff : f ⬝ᵥ f = 1

namespace Axle

def planar (A : Axle) (u v : ℝ) := u • A.e + v • A.f

lemma tangent (A : Axle) (u v) : A.n ⬝ᵥ A.planar u v = 0 := by
  entries (defs := [planar]) [A.ne', A.nf]

lemma dot (A : Axle) (u v y z) :
    A.planar u v ⬝ᵥ A.planar y z = u*y + v*z := by
  entries (defs := [planar]) [A.ee, A.ef, A.ff]

end Axle

/-- Matrix of the null frame. The first two columns are the null
directions, the last two the unit angular directions. -/
def basis (m : Model) (i : Side) (x : X 4) (A : Axle) : Mat 4 :=
  Mat.tp ![m.frame i x 1 0 0, m.frame i x 0 1 0, m.frame i x 0 0 A.e, m.frame i x 0 0 A.f]

def gram : Mat 4 :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

lemma gram_det : gram.det = -1 := by entries (defs := [gram])

lemma basis_mv (m : Model) (i x A v) :
    (m.basis i x A).mv v = m.frame i x (v 0) (v 1) (A.planar (v 2) (v 3)) := by
  entries (defs := [basis, frame, enc, vec, Axle.planar])

/-- Working at a point equipped with angular frame. -/
structure Spot (m : Model) (i : Side) (x : X 4) (A : Axle) : Prop extends m.On i x where
  normal_eq : normal x = A.n

variable {F : Axle}

lemma On.spot (h : m.On i x) : ∃ F, m.Spot i x F := by
  have e : len (![1, 0, 0] : X 3) = len (normal x) := by
    rw [← sq_eq_sq₀ (len_nonneg _) (len_nonneg _), len_sq_dot, len_sq_dot, h.dot]
    entries
  obtain ⟨R, hr, he⟩ := exists_map_of_len e
  refine ⟨⟨R ![1, 0, 0], R ![0, 1, 0], R ![0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩, h, he.symm⟩
  all_goals rw [dot_map_of_len R hr]; entries

namespace Spot

lemma tangent (h : m.Spot i x F) (u v) :
    normal x ⬝ᵥ F.planar u v = 0 := by rw [h.normal_eq, F.tangent]

lemma basis_dec (h : m.Spot i x F) (v) :
    m.α i x ((m.basis i x F).mv v) = v 0 ∧
    m.β i x ((m.basis i x F).mv v) = v 1 ∧
    m.θ x ((m.basis i x F).mv v) = F.planar (v 2) (v 3) := by
  rw [basis_mv]; exact h.decode _ _ _ (h.tangent _ _)

lemma pull (h : m.Spot i x F) :
    (m.g x).pull (m.basis i x F) = gram := by
  apply Mat.ext_bil; intro v w
  rw [Mat.pull_bil, basis_mv, basis_mv, h.metric_frame _ _ _ _ (h.tangent ..) (h.tangent ..),
    F.dot]
  entries (defs := [gram])

lemma det (h : m.Spot i x F) :
    √|(m.g x).det| * |(m.basis i x F).det| = 1 := by
  have e := gram_det
  rw [← h.pull, Mat.det_pull] at e
  apply (sq_eq_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow, sq_sqrt (abs_nonneg _), ← abs_pow, ← abs_mul, e]
  norm_num

lemma reg (h : m.Spot i x F) : (m.basis i x F).det ≠ 0 := by
  price only [h.det]

end Spot

/-! ## Parametrization of lit particles

To integrate in momentum we'll use active speed v, angle a, and
amplitude l (so `vb = r*l`). We show this maps injectively into
the future shell and covers where the root is nonzero. -/

def beam (s : State) (v a : ℝ) : X 4 :=
  ![s.z v ^ 2 / 2, 1, s.z v * cos a, s.z v * sin a]

lemma beam_null (s v a) : gram.bil (beam s v a) (beam s v a) = 0 := by
  entries (defs := [gram, beam]) [sin_sq_add_cos_sq a]

/-- Future null velocity parametrization. -/
def particle (m : Model) (i : Side) (x : X 4) (F : Axle) (v a l : ℝ) :=
  (m.basis i x F).mv (l • beam (m.here i x) v a)

def momentum (m : Model) (x : X 4) (v : X 4) := ((m.g x).mv v).tail

/-- The corresponding spatial momentum. -/
def launchP (m : Model) (i : Side) (x : X 4) (F : Axle) (v a l : ℝ) :=
  m.momentum x (m.particle i x F v a l)

lemma Good.momentum_vel (h : m.Good) (hx : x ≠ 0) (p) :
    m.momentum x (m.vel (x, p)) = p := by
  unfold momentum vel; dsimp only; rw [Ray.mv_vel (h.temporal hx)]; rfl

variable {a l : ℝ}

structure Sent (m : Model) (i : Side) (x : X 4) (F : Axle)
    (v a l : ℝ) (p : X 3) : Prop where
  vel : m.vel (x, p) = m.particle i x F v a l
  ang : m.ℒ (x, p) = (m.r x * l * (m.here i x).z v)^2
  optic : m.optic i (x, p) = v
  ne : p ≠ 0

lemma Spot.particle_time (h : m.Spot i x F) (v a) (hl : 0 < l) :
    0 < m.particle i x F v a l 0 := by
  rw [particle, basis_mv, frame_time]
  change 0 < (l * (_ ^ 2 / 2)) * _ + (l * 1) * _
  price only [hl, h.times]

/-- Inverse optical speed: if we have the launch frame relations then we
recover v. -/
lemma Photon.inverse (h : m.Photon i z)
    (hv : v ∈ active (m.here i z.1))
    (ha : m.va i z = m.vb i z * ((m.here i z.1).z v ^ 2 / 2))
    (hb : m.vb i z ≠ 0) :
    m.optic i z = v := by
  have e : m.ratio i z = ((m.here i z.1).μ v, v * (m.here i z.1).e v) := by
    have eq := (m.here i z.1).z_eq v
    have prod := (m.here i z.1).z_prod hv.1.le
    have y : m.vy z = m.vb i z * (m.here i z.1).z v * v := by
      rw [m.vy_split i z, ha]; entries [eq, prod]
    have c : m.charge i z = m.vb i z * (m.here i z.1).z v * (m.here i z.1).e v := by
      rw [charge, ha]; entries [eq, prod]
    rw [ratio, num, y, c, h.ang_sq, ha, Prod.smul_mk, ← State.e_sq _ hv.1.le]
    simp only [smul_eq_mul]
    congr 1 <;> entries [hb, hv.2]
  rw [optic, e]
  exact mul_div_cancel_right₀ _ (State.e_pos _ _).ne'

namespace Spot

/-- On this beam we recover both velocity and speed. -/
lemma sent (h : m.Spot i x F)
    (hv : v ∈ active (m.here i x)) (a) (hl : 0 < l) :
    m.Sent i x F v a l (m.launchP i x F v a l) := by
  let p := m.launchP i x F v a l
  have ht := h.particle_time v a hl
  have vel : m.vel (x, p) = m.particle i x F v a l :=
    Ray.vel_tail (h.temporal h.ne) (by
      rw [neg_zero, particle, ← Mat.pull_bil, h.pull, Mat.bil_smul_left,
        Mat.bil_smul_right, beam_null]; simp) ht.le
  have np : p ≠ 0 := by
    intro eq; rw [← vel, eq, vel_zero] at ht; simp at ht
  have q : m.Photon i (x, p) := ⟨h.toOn, np⟩
  have k : m.kick (x, p) = (m.basis i x F).mv ((m.r x*l) • beam (m.here i x) v a) := by
    rw [kick, vel, particle, ← Mat.mv_smul, smul_smul]
  have b : m.vb i (x, p) = m.r x*l := by
    rw [vb, k]
    exact (h.basis_dec _).2.1.trans (mul_one _)
  have e : m.va i (x, p) = m.vb i (x, p) * ((m.here i x).z v ^ 2 / 2) := by
    rw [va, k, b]
    exact (h.basis_dec _).1
  have ne : m.vb i (x, p) ≠ 0 := by rw [b]; exact (mul_pos (m.r_pos x) hl).ne'
  exact ⟨vel, by rw [q.ang_sq, e, b]; entries, q.inverse hv e ne, np⟩

lemma root_launch (h : m.Spot i x F)
    (hv : v ∈ active (m.here i x)) (a) (hl : 0 < l) :
    m.root (x, m.launchP i x F v a l) =
      m.weight x * ((m.here i x).W v / (m.r x * l * (m.here i x).z v)^2) := by
  have r : m.On i (x, m.launchP i x F v a l).1 := h.toOn
  rw [r.root_light, light, (h.sent hv a hl).ang, (h.sent hv a hl).optic]

lemma bright_some (h : m.Spot i x F) (hb : (m.here i x).B v ≠ 0) :
    ∃ p, p ≠ 0 ∧ 0 < m.bright x p := by
  have hv := active_support h.phys hb
  refine ⟨_, (h.sent hv 0 zero_lt_one).ne, ?_⟩
  rw [bright, h.root_launch hv 0 zero_lt_one, mul_one]
  exact pow_pos (mul_pos (m.weight_pos h.ne)
    (div_pos (h.phys.positive _ hb) (sq_pos_of_ne_zero (mul_ne_zero (m.r_pos x).ne' hv.2)))) _

end Spot

def arc := Ioc (-π) π

lemma arc_surj {c s : ℝ} (h : c^2 + s^2 = 1) :
    ∃ a ∈ arc, cos a = c ∧ sin a = s := by
  let z : ℂ := ⟨c, s⟩
  have nz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(c*c+s*s) = 1; rw [← sq, ← sq, h, sqrt_one]
  refine ⟨z.arg, Complex.arg_mem_Ioc _, ?_, ?_⟩
  · rw [Complex.cos_arg (norm_ne_zero_iff.mp (by price only [nz])), nz, div_one]
  · rw [Complex.sin_arg, nz, div_one]

lemma arc_inj {a b} (ha : a ∈ arc) (hb : b ∈ arc)
    (hc : cos a = cos b) (hs : sin a = sin b) : a = b := by
  rw [← Angle.toReal_coe_eq_self_iff.mpr ha, ← Angle.toReal_coe_eq_self_iff.mpr hb,
    Angle.cos_sin_inj hc hs]

lemma Spot.injective (h : m.Spot i x F)
    {v' a' l'} (hv : v ∈ active (m.here i x)) (ha : a ∈ arc) (hl : 0 < l)
    (hv' : v' ∈ active (m.here i x)) (ha' : a' ∈ arc) (hl' : 0 < l')
    (eq : m.launchP i x F v a l = m.launchP i x F v' a' l') :
    v = v' ∧ a = a' ∧ l = l' := by
  have u := h.sent hv a hl
  have u' := h.sent hv' a' hl'
  rw [eq] at u
  obtain rfl := u.optic.symm.trans u'.optic
  have b := Mat.mv_injective h.reg (u.vel.symm.trans u'.vel)
  obtain rfl : l = l' := by simpa [beam] using congrFun b 1
  refine ⟨rfl, arc_inj ha ha' ?_ ?_, rfl⟩
  · exact mul_left_cancel₀ hv.2 (mul_left_cancel₀ hl.ne' (congrFun b 2))
  · exact mul_left_cancel₀ hv.2 (mul_left_cancel₀ hl.ne' (congrFun b 3))

lemma Lit.direction (h : m.Lit i z) (hf : m.Spot i z.1 F) :
    ∃ a ∈ arc, m.particle i z.1 F (m.optic i z) a (m.vb i z / m.r z.1) = m.vel z := by
  obtain ⟨u, hu⟩ := Mat.mv_surjective hf.reg (m.kick z)
  have dec := hf.basis_dec u
  rw [hu] at dec
  have w : m.ℒ z = u 2 * u 2 + u 3 * u 3 := by rw [ℒ, len_sq_dot, dec.2.2, F.dot]
  have e : (u 2 / m.amp i z)^2 + (u 3 / m.amp i z)^2 = 1 := by
    price +ideal only [w, h.ang_pos, h.amp_sq]
  obtain ⟨a, ha, c, s⟩ := arc_surj e
  have A := dec.1.symm.trans h.va_eq
  have B : m.vb i z = u 1 := dec.2.1
  have ne : m.amp i z ≠ 0 := by price only [h.ang_pos, h.amp_sq]
  have v : m.vb i z • beam (m.here i z.1) (m.optic i z) a = u := by
    entries (defs := [beam]) (rw := [c, s]) [A, B, ne, h.vb_z]
  refine ⟨a, ha, ?_⟩
  rw [particle, div_eq_inv_mul, mul_smul, v, Mat.mv_smul, hu, kick,
    inv_smul_smul₀ (m.r_pos _).ne']

lemma Spot.covers (h : m.Spot i x F) {p} (hp : m.root (x, p) ≠ 0) :
    ∃ v ∈ active (m.here i x), ∃ a ∈ arc, ∃ l > 0, m.launchP i x F v a l = p := by
  have np : p ≠ 0 := by rintro rfl; exact hp (m.root_zero _)
  have lit : m.Lit i (x, p) := ⟨⟨h.toOn, np⟩, hp⟩
  obtain ⟨a, ha, e⟩ := lit.direction h
  dsimp only at e
  exact ⟨_, lit.optic_mem, a, ha, _, div_pos lit.vb_pos (m.r_pos x),
    by rw [launchP, e, h.momentum_vel h.ne]⟩

/-! ## Momentum Jacobian -/

lemma z_der (hv : v ∈ active s) :
    HasDerivAt s.z (s.z v / s.e v) v := by
  have m := variation (fun v => v^2 - 2*s.q) v 1
  have d := m.deriv ((smooth_sqr (n := 1)).differentiable
    (by decide) _).hasDerivAt
  have a := (d.pow 2).eq m (((active_open s).eventually_mem hv).mono
    fun _ hw => s.e_sq hw.1.le)
  refine (((Moves.id v 1).add d).change (y' := s.z v) rfl ?_).to_deriv
  rw [s.z_eq]
  unfold State.e State.μ
  apply (eq_div_iff (sqr_pos _).ne').mpr
  entries [a]

def beamMap (s : State) (u : X 3) := u 2 • beam s (u 0) (u 1)

def beamJac (s : State) (u : X 3) : Mat 4 3 :=
  let z := s.z (u 0)
  Mat.tp ![
    (u 2 * z / s.e (u 0)) • ![z, 0, cos (u 1), sin (u 1)],
    (u 2 * z) • ![0, 0, -sin (u 1), cos (u 1)],
    beam s (u 0) (u 1)]

variable {u : X 3}

lemma beam_move (hu : u 0 ∈ active s) (w) :
    Moves (beamMap s) u w (beamMap s u) ((beamJac s u).mv w) := by
  have k := Moves.id u w
  have b := (k.apply 0).deriv (z_der hu)
  have c := (k.apply 1).deriv (hasDerivAt_cos _)
  have d := (k.apply 1).deriv (hasDerivAt_sin _)
  have a := (k.apply 2).smul <|
    ((b.pow 2).div (.const _ _ (2:ℝ)) (by norm_num)).cons <|
    (Moves.const _ _ (1:ℝ)).cons <|
    (b.mul c).cons ((b.mul d).cons (.const _ _ ![]))
  exact a.change rfl (by entries (defs := [beamJac, beam]))

/-- Repackaged momentum parametrization for change of variables. -/
def mapP (m : Model) (i : Side) (x : X 4) (F : Axle) (u : X 3) :=
  m.launchP i x F (u 0) (u 1) (u 2)

/-- Full momentum Jacobian, including the time row. -/
def allJac (m : Model) (i : Side) (x : X 4) (F : Axle) (u : X 3) :=
  (m.g x).mm ((m.basis i x F).mm (beamJac (m.here i x) u))

lemma mapP_move (F : Axle) (hu : u 0 ∈ active (m.here i x)) (w) :
    Moves (m.mapP i x F) u w (m.mapP i x F u) ((m.allJac i x F u).mv w).tail := by
  rw [allJac, Mat.mm_mv, Mat.mm_mv]
  exact (((beam_move hu w).map (m.basis i x F).clm).map (m.g x).clm).tail

lemma mapP_diff (F : Axle) (hu : u 0 ∈ active (m.here i x)) :
    DifferentiableAt ℝ (m.mapP i x F) u :=
  (mapP_move F hu 0).diff

private def rowTail (A : Mat 4 3) : Mat 3 := fun i => A i.succ

private def aug (c : X 4) (A : Mat 4 3) : Mat 4 :=
  fun i => X.cons (c i) (A i)

/-- Border by dt to get a 4x4 determinant, then multiply on the left
by the transpose of M. -/
private lemma aug_det (M : Mat 4) (A : Mat 4 3) :
    M.det * (rowTail A).det = (aug (M 0) (M.tp.mm A)).det := by
  have e : (rowTail A).det = (aug dtCov A).det := by
    entries (defs := [aug, rowTail, dtCov])
  rw [e, ← Mat.det_tp, ← Mat.det_mm]
  congr 1
  entries (defs := [aug, dtCov])

private lemma det_beam (s u c) :
    (aug c (gram.mm (beamJac s u))).det =
      (c ⬝ᵥ beamMap s u) * (u 2 * s.z (u 0)^2 / s.e (u 0)) := by
  entries (defs := [aug, gram, beamJac, beamMap, beam]) [sin_sq_add_cos_sq (u 1)]

/-- Momentum Jacobian in (v,a,l). We first compute it multiplied
by the frame determinant (`aug_det`). -/
lemma Spot.jacobian (h : m.Spot i x F) (hu : u 0 ∈ active (m.here i x)) (hl : 0 < u 2) :
    |(jac (m.mapP i x F) u).det| =
      √|(m.g x).det| *
        (m.particle i x F (u 0) (u 1) (u 2) 0 *
          (u 2 * (m.here i x).z (u 0)^2 / (m.here i x).e (u 0))) := by
  have rows : jac (m.mapP i x F) u = rowTail (m.allJac i x F u) := by
    refine Mat.ext_mv fun v => ?_
    rw [jac_mv, (mapP_move F hu v).velocity]
    rfl
  have frame :
      (m.basis i x F).tp.mm (m.allJac i x F u) = gram.mm (beamJac (m.here i x) u) := by
    rw [← h.pull]
    simp only [allJac, Mat.pull, Mat.mm_assoc]
  rw [← one_mul |(jac _ _).det|, ← h.det, mul_assoc, ← abs_mul, rows, aug_det,
    frame, det_beam]
  congr 1
  apply abs_of_pos
  exact mul_pos (h.particle_time (u 0) (u 1) hl)
    (div_pos (mul_pos hl (sq_pos_of_ne_zero hu.2)) (State.e_pos ..))

/-! ## Horizons and future velocities -/

lemma At.at_horizon (h : m.At x) (hy : m.rel i x = m.c i) : m.On i x :=
  ⟨h, by rw [hy]; exact h.gap i⟩

lemma At.horizon_some (h : m.At x) (hy : m.rel i x = m.c i) :
    ∃ p, p ≠ 0 ∧ 0 < m.bright x p := by
  obtain ⟨F, hf⟩ := (h.at_horizon hy).spot
  obtain ⟨v, hv⟩ := h.toLaws.bright i
  exact hf.bright_some (v := v) (by rw [here, hy]; exact hv)

lemma At.horizon (h : m.At x) (hx : x 0 = (-dir i * 4) * len x.tail) :
    m.rel i x = m.c i := by
  have a : m.coord x = axis i (m.c i) := by
    apply h.slope_strict.injective
    rw [h.slope_coord, h.slope_h, hx, mul_div_cancel_right₀ _ h.len_pos'.ne']
  rw [rel, a, axis_axis]

/-- Non-vacuum on both horizons. -/
lemma Good.horizon_some (h : m.Good) (hx : x ≠ 0)
    (hy : len x.tail = 0.25 * |x 0|) : ∃ p, p ≠ 0 ∧ 0 < m.bright x p := by
  have ne : x.tail ≠ 0 := by
    intro e
    price only [hy, len_eq_zero.mpr e, Model.center hx e]
  have a : m.At x := ⟨h, ne⟩
  rcases le_total (x 0) 0 with hz | hz
  · exact a.horizon_some (a.horizon (i := .inner) (by rw [dir]; price only [hy, hz]))
  · exact a.horizon_some (a.horizon (i := .outer) (by rw [dir]; price only [hy, hz]))

lemma wind_met (m : Model) : wind m.met = wind m.g := by
  have a : Ray.H m.met 0 = Ray.H m.g 0 := by
    funext t z
    simp [Ray.H, met, Ray.ham_conf _ _ (factor_pos _)]
  unfold wind Ray.rhs; rw [a]

/-- Ratio of `Red` ray field to product-metric flow (future direction). -/
def rateY (m : Model) (z : RayPt) := len z.1 / m.r z.1 / m.kick z 0

lemma Photon.ray (h : m.Photon i z) :
    Ray.Good m.g 0 (z.1 0) (z.1.tail, z.2) := by
  rw [Ray.good_null, Ray.event]
  dsimp only; rw [X.cons_tail]
  exact ⟨⟨(h.family.g (k := 2) (by decide) 0 h.ne).contDiffAt,
    (eventually_ne_nhds h.ne).mono fun _ hn => h.temporal hn⟩, h.p⟩

lemma Photon.wind_base (h : m.Photon i z) :
    (wind m.met z.1 z.2).1 = (m.kick z 0)⁻¹ • m.kick z := by
  have a := h.ray.base
  simp only [Ray.event, Ray.tick, Ray.velocity, X.cons_tail, Pi.zero_apply,
    Ray.clock_eq (h.temporal h.ne)] at a
  rw [wind_met]
  exact a.trans (by entries (defs := [kick, vel]) [(m.r_pos z.1).ne'])

lemma Photon.rate_pos (h : m.Photon i z) : 0 < m.rateY z :=
  div_pos (div_pos (len_pos.mpr h.ne) (m.r_pos _)) h.kick_pos

lemma Photon.dy (h : m.Photon i z) : m.polar.dy m.met z = m.rateY z * m.vy z := by
  change fderiv ℝ m.coord z.1 (len z.1 • (wind m.met z.1 z.2).1) = _
  rw [h.wind_base, map_smul, map_smul, (h.coords _).2.1.velocity]
  simp only [smul_eq_mul, vy, rateY]; entries

lemma Photon.vy_outer (h : m.Photon i z) (hy : m.c i ≤ m.rel i z.1) :
    0 < m.vy z ∨
    m.vy z = 0 ∧ m.rel i z.1 = m.c i ∧ m.root z = 0 := by
  rw [m.vy_split i]
  rcases hy.eq_or_lt with e|e
  · rw [h.signsHere.zero.mpr e.symm, zero_mul, add_zero]
    rcases h.components.1.eq_or_lt with a|a
    · have j : m.ℒ z = 0 := by price +ideal only [a, h.ang_sq]
      exact .inr ⟨a.symm, e.symm, h.root_light.trans (m.light_radial i j)⟩
    · exact .inl a
  · left; price only [h.components, h.signsHere.right.mpr e]

lemma outer_bound
    (hy : m.coord x ∈ Icc (m.c .inner) (-m.c .outer)) (i) :
    m.c i ≤ m.rel i x := by
  cases i
  · rw [rel_inner]; exact hy.1
  · rw [Model.rel_outer]; price only [hy]

lemma side_horizon (he : m.rel i x = m.c i) :
    m.coord x = m.c .inner ∨ m.coord x = -m.c .outer := by
  cases i
  · left; simpa using he
  · right; rw [rel_outer] at he; price only [he]

/-- Between horizons y increases strictly along rays except for
the generator directions, necessarily dark. -/
lemma Good.exterior (h : m.Good) (z : RayPt) (hx : z.1.tail ≠ 0) (hp : z.2 ≠ 0)
    (hy : m.coord z.1 ∈ Icc (m.c .inner) (-m.c .outer)) :
    0 < m.polar.dy m.met z ∨
      m.polar.dy m.met z = 0 ∧ (m.coord z.1 = m.c .inner ∨ m.coord z.1 = -m.c .outer) ∧
      m.bright z.1 z.2 = 0 := by
  have a : m.At z.1 := ⟨h, hx⟩
  have p : m.Photon _ z := ⟨a.on_pick, hp⟩
  rw [p.dy]
  rcases p.vy_outer (outer_bound hy _) with hv | ⟨hv, he, hr⟩
  · exact .inl (mul_pos p.rate_pos hv)
  · exact .inr ⟨by rw [hv, mul_zero], side_horizon he,
      by change m.root z ^ 2 = 0; rw [hr]; norm_num⟩

lemma At.dot_Y (h : m.At x) (v) :
    len x ^ 2 * v 0 - x 0 * (x ⬝ᵥ v) =
      m.r x * len x.tail * m.delta (m.coord x) * m.Y x v := by
  rw [X.len_sq_tail]
  entries (defs := [Y, normal, ang]) (gb := 1)
    [h.len_pos'.ne', (h.delta_pos (m.coord x)).ne', h.radius_len, h.time_coord]

/-- Causal barrier at the future lip. -/
lemma Good.barrier (h : m.Good) (x : X 4) (hx : x ≠ 0) (he : x 0 = lip * len x)
    (p) (hp : p ≠ 0) :
    lip * (x ⬝ᵥ (wind m.met x p).1) ≤ len x := by
  have four : x 0 = 4 * len x.tail :=
    le_antisymm ((lip_iff x).1.mp he.le) (not_lt.mp ((lip_iff x).2.not.mp (not_lt.mpr he.ge)))
  have a : m.At x :=
    ⟨h, fun e => Model.center hx e (by rw [four, e, len_zero, mul_zero])⟩
  have hy : m.rel .outer x = m.c .outer := a.horizon (by simpa [dir] using four)
  have q : m.Photon .outer (x, p) := ⟨a.at_horizon hy, hp⟩
  have v : 0 ≤ m.vy (x, p) := by
    rcases q.vy_outer hy.ge with w | w
    · exact w.le
    · exact w.1.ge
  have e := a.dot_Y (wind m.met x p).1
  have y : 0 ≤ m.Y x (wind m.met x p).1 := by
    have b := q.wind_base; dsimp only at b
    rw [b, Y_smul]; exact mul_nonneg (inv_pos.mpr q.kick_pos).le v
  rw [show (wind m.met x p).1 0 = 1 by rfl, he, mul_one] at e
  price only [e, y, len_pos.mpr hx, m.r_pos x, a.len_pos', h.delta_pos (m.coord x)]

/-! ### Gap in outgoing velocities near first horizon

With q slightly negative (or zero) and on lit photons,
`μ(v) ≥ 2` gives `vy² ≥ ℒ = 2ab`. If vy is nonnegative this
controls both a and b by vy, giving a uniform lower bound for y
derivative along the ray field. -/

lemma Lit.gap_velocity (h : m.Lit i z) (hq : (m.here i z.1).q ∈ Icc (-1/2) 0)
    (hy : 0 ≤ m.vy z) :
    m.kick z 0 ≤ m.vy z * (2 * m.tn i (m.rel i z.1) + m.tk i (m.rel i z.1)) := by
  have a : 1 ≤ (m.optic i z)^2 := by
    have j := h.μ.1; unfold State.μ at j
    price only [j, hq]
  have e : m.ℒ z ≤ m.vy z ^ 2 := by rw [← h.amp_optic, mul_pow, h.amp_sq]; price only [h.ang_pos, a]
  have b : m.vb i z ≤ m.vy z := by
    price only [m.vy_split i z, h.components, hq, hy, h.ang_sq, h.ang_pos, e]
  have c : m.va i z ≤ 2 * m.vy z := by
    price only [m.vy_split i z, h.components, hq, hy, b]
  price only [h.time_split, c, b, h.times]

def margin (m : Model) (i : Side) (y : ℝ) :=
  m.L (axis i y) / (2 * m.tn i y + m.tk i y)

lemma Lit.gap (h : m.Lit i z) (hq : (m.here i z.1).q ∈ Icc (-1/2) 0)
    (hd : 0 ≤ m.polar.dy m.met z) :
    m.margin i (m.rel i z.1) ≤ m.polar.dy m.met z := by
  rw [h.dy] at hd ⊢
  have hy := nonneg_of_mul_nonneg_right hd h.rate_pos
  have c : 0 < 2 * m.tn i (m.rel i z.1) + m.tk i (m.rel i z.1) := by price only [h.times]
  rw [margin, axis_rel, div_le_iff₀ c, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.gap_velocity hq hy) h.rate_pos.le)
  rw [rateY, div_mul_cancel₀ _ h.kick_pos.ne', le_div_iff₀ (m.r_pos _), mul_comm, h.radius_len]
  exact X.len_tail_le _

lemma Good.margin_pos (h : m.Good) (hy : y < m.top i) : 0 < m.margin i y :=
  div_pos (h.L_pos _) (by price only [h.times hy])

lemma Good.margin_cont (h : m.Good) (hy : y < m.top i) :
    ContinuousAt (m.margin i) y := by
  suffices Joint 0 (fun _ : ℝ => m.margin i) 0 y from this.contDiffAt.continuousAt
  have g := h.family
  have a := g.reg (t := 0) hy
  unfold margin
  apply JointEst.div
  · est [g.L 0]
  · unfold tn tk; est [g.T 0, a.q, a.p, a.l]
  · price only [h.times hy]

lemma Good.margin_uniform (h : m.Good) (i) :
    ∃ e > 0, ∀ y ∈ Icc (m.c i - e) (m.c i),
      e ≤ m.margin i y ∧ (m.st i y).q ∈ Icc (-1/2) 0 := by
  let d := m.margin i (m.c i) / 2
  have dpos := h.margin_pos (h.gap i)
  have ev : ∀ᶠ y in 𝓝 (m.c i), d < m.margin i y ∧ -1/2 < (m.st i y).q :=
    ((h.margin_cont (h.gap i)).eventually (lt_mem_nhds (by price!))).and
      (((h.sound (h.gap i)).dq).continuousAt.eventually (lt_mem_nhds
        (show -1/2 < (m.st i (m.c i)).q by rw [h.horizon]; norm_num)))
  obtain ⟨a, ha, r⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨min d (a/2), by price!, fun y hy => ?_⟩
  have w := r (show dist y (m.c i) < a by rw [Real.dist_eq]; price only [hy, ha])
  exact ⟨(min_le_left ..).trans w.1.le, w.2.le,
    not_lt.mp ((h.sound (hy.2.trans_lt (h.gap i))).right.not.mpr (not_lt.mpr hy.2))⟩

lemma Good.motion_gap (h : m.Good) :
    ∃ ε > (0 : ℝ), ∀ z : RayPt, z.1.tail ≠ 0 → z.2 ≠ 0 →
      m.coord z.1 ∈ Icc (m.c .inner - ε) (m.c .inner) →
      m.bright z.1 z.2 ≠ 0 →
      0 ≤ m.polar.dy m.met z → ε ≤ m.polar.dy m.met z := by
  obtain ⟨e, he, u⟩ := h.margin_uniform .inner
  refine ⟨e, he, fun z hx hp hy hb hd => ?_⟩
  rw [← rel_inner] at hy
  have a : m.On .inner z.1 := ⟨⟨h, hx⟩, hy.2.trans_lt (h.gap _)⟩
  have l : m.Lit .inner z :=
    ⟨⟨a, hp⟩, fun n => hb (by change m.root z ^ 2 = _; rw [n]; norm_num)⟩
  exact (u _ hy).1.trans (l.gap (u _ hy).2 hd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Model
