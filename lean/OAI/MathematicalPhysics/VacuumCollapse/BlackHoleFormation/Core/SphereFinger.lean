module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereMessages
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Meter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Tape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Score
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Fine adjustments in steady gas steering

On top of the ordinary steering theorem (including its whole
homotopy to the spherical anchor), obtain exact E readings in a
finite jet at both poles of a **round test surface**, in
the unstretched station. At the same time we have a family for
small additional adjustments of these jets, prescribed by
polynomial messages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

@[expose] public section
namespace Finger

open _root_.Set _root_.Filter SmoothBranching.Sphere SmoothBranching.Sphere.Steer SmoothBranching.Cyl SmoothBranching.Render
open scoped Topology _root_.ContDiff

/-- As `Steer.Spec`, globally in the secondary parameters. -/
structure Blueprint (n : ℕ) (D : Design) : Prop where
  smooth (a w θ) : rad θ = 1 → ContDiffAt ℝ n D (a, w, θ)
  tang (a w θ) : rad θ = 1 → θ ⬝ᵥ (D (a, w, θ)).2.2 = 0
  base (a w θ) : rad θ = 1 → w 3 = 0 → D (a, w, θ) = (-1, 0, 0)

structure Work (j : ℕ) where
  /-- Ordinary steering family. -/
  base : Family
  station : Par × Message j → Seed

abbrev Echo := ℝ × ℝ × V 2

/-- Scaled meter position: track the trial surface during the homotopy. -/
def u (S : Stage) (s : ℝ) : ℝ := (1-s) / √S.coef

/-- Limiting scaled Toll readings that correspond to a scaled
meter reading. Project to cap coordinates on the velocity component. -/
def ideal (S : Stage) (s : ℝ) (v : Trip) : ℝ × ℝ × V 2 :=
  ((v.2.2 ⬝ᵥ v.2.2 / 2 - (S.coef * (u S s)^2 + v.2.1 * u S s + v.1)) / (meterE S).gain,
    v.2.1 + u S s * (2 * S.coef), Toll.row (-v.2.2))

def shrink (l : ℝ) (y : Echo) : Echo :=
  (l^4 * y.1, l^2 * y.2.1, l^2 • y.2.2)

abbrev Request (j : ℕ) := (jetSlots j → ℝ) × (jetSlots j → V 2)

variable {j : ℕ} {δ ε : ℝ} {n : ℕ}

def plus (I : V 2 → Echo) (v : Request j) (x : V 2) : Echo :=
  ((I x).1, (I x).2.1 + Taylor.unpack v.1 x, (I x).2.2 + Taylor.unpack v.2 x)

/-- Exact readings through order `j`. The Wind and Toll entries
receive the message; Ham does not. -/
def Tuned (l r : ℝ) (b : Bool) (I : V 2 → Echo) (v : Request j) (g : Fabric) : Prop :=
  EqJet j (Toll.readCap (ge g) 0 r b) (fun x => shrink l (plus I v x)) 0

open SmoothBranching.Sphere.Steer.Secondary

def radius {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω]
    (W : Stage.Show δ ε n) (p : GPar Ω) : ℝ :=
  (meterE (W.stage p.1 0)).toR (p.2.2^2 * u (W.stage p.1 0) (blend p.2.1))

def target (W : Stage.Show δ ε n) (D : Design) (p : Par) (b : Bool) (x : V 2) :=
  ideal (W.stage p.1 0) (p.2.1 3) (D (p.1, p.2.1, Toll.capP b x))

namespace Work

structure Good (k : ℕ) (W : Stage.Show δ ε n) (D : Design)
    (F : Work j) (p : Par) (v : Message j) : Prop where
  smooth : SeedAt 1 k F.station (p, v)
  exact : ExactSeed (cut 0.206) (F.station (p, v))
  tuned : 0.9 ≤ p.2.1 3 → ∀ b,
    Tuned p.2.2 (radius W p) b (target W D p b) (v b) (F.station (p, v)).1

structure Valid (k : ℕ) (W : Stage.Show δ ε n) (D : Design) (η : ℝ → ℝ)
    (F : Work j) : Prop where
  base : Steered k W D η F.base
  zero (p : Par) : F.station (p, 0) = F.base.station p
  good : ∀ a, ∀ w ∈ box, ∀ᶠ z in 𝓝 ((a, w, 0), 0), Good k W D F z.1 z.2

end Work

end Finger
end

/-!
## Tiny-disk steering: converting E-meter readings

Here we relate the trial speed, toll and angular velocity to
the E reading of a meter (the local panel quantities chosen for
solving the steering problem). The meter outputs value, slope
and drift at scales `(l^4, l², l²)`; the conversion *at these same
scales* on a test surface
in the scaling region extends regularly through `l = 0`.

To see this, use the lowered time vector equation for radial
momentum in the normalized metric: `β = -a (G₀₀ + G₀ᵢ vⁱ)`
with Hamiltonian (also radial velocity) `β`, affinity `a`, spatial
velocity `v`. This controls `β/l²` using the metric readings;
then get `v/l²` by raising; then go back for `β/l⁴`. Toll (`-∂r β`)
uses the Hamiltonian first variation. These formulas are regular
around a round double E-root, which also gives a triangular
conversion with nonzero diagonal there.
-/

section
namespace Toll

open _root_.Set _root_.Filter SmoothBranching.Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Sphere SmoothBranching.Sphere.Steer

/-! ### Conversion formula -/

def R : ℝ := 0.17

lemma Rpos : 0 < R := by unfold R; norm_num

section
variable (A : Mat 4 4) (w : V 3)

-- Time-radial cross term.

def cross := w ⬝ᵥ sp (A 0)

-- Positive near the round root.

def ratio := cross A w * aff A w

-- Factor solving the lowered time-vector equation.

def fac := aff A w / (1 + ratio A w)

variable (r : ℝ) (d : Trip) (ε : ℝ) -- meter data, scale l²

def side (r : ℝ) (d : Trip) := r⁻¹ • d.2.2

-- β/ε.

def once := fac A w * (side r d ⬝ᵥ Bichar.vel A w - 2 * ε * d.1)

-- Lowering discrepancy divided by ε.

def gap :=
  tx (-(cross A w * once A w r d ε) - 2 * ε * d.1) (side r d)

-- v/ε.

def drift := (ratio A w)⁻¹ • sp (A⁻¹ *ᵥ gap A w r d ε)

def time : V 4 := tx 1 0

-- Full formula; B is the derivative of A in meter position x, g = dx/dr.

def respond (B : Mat 4 4) (g : ℝ) : Trip :=
  let v := drift A w r d ε
  (fac A w * (side r d ⬝ᵥ v - 2 * d.1),
    g * aff A w *
      (d.2.1 + (bil B time (tx 0 v) + bil B (tx 0 v) (tang A w)) / 2),
    -fderiv ℝ angle (r • w) v)
end

/-- Regular converter of E meter readings, to trial readings at the same scales. -/
def «convert» (m : Meter) (g : Met) (l u : ℝ) (d : Trip) (w : V 3) : Trip :=
  let x := l^2 * u
  respond (m.G g w x) w (m.toR x) (m.advance g w (l^2) u d)
    (l^2) (deriv (m.G g w) x) m.gain

structure Safe (A : Mat 4 4) (w : V 3) : Prop where
  slice : Sliced A
  neg : cross A w < 0
  ne : w ≠ 0

lemma Safe.pos {A w} (h : Safe A w) : 0 < ratio A w :=
  mul_pos_of_neg_of_neg h.neg (aff_neg h.slice h.ne)

lemma Safe.denom {A w} (h : Safe A w) : 1 + ratio A w ≠ 0 :=
  (add_pos zero_lt_one h.pos).ne'

/-! ### Algebra -/

structure Input (A : Mat 4 4) (w : V 3) (r : ℝ) (d : Trip) (ε : ℝ) : Prop extends Safe A w where
  value : A 0 0 = 2 * ε^2 * d.1
  spat : sp (A 0) = cross A w • w - ε • side r d

namespace Input
variable {A w r d ε} (h : Input A w r d ε)
include h

lemma speed : ham A w = ε * once A w r d ε := by
  have e := wav_dot h.slice h.ne (tx 1 0)
  rw [Bichar.dot_tx, wav_time, mul_one, dotProduct_zero, add_zero,
      h.slice.bil_comm, tang, Meter.bil_time, one_mul, mul_one, h.value, h.spat,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, dot_vel h.slice h.ne,
      smul_eq_mul, smul_eq_mul] at e
  rw [once, fac, div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff h.denom, ratio]
  linear_combination -e

lemma col : A *ᵥ time = A 0 := by
  funext i
  change A i ⬝ᵥ tx 1 0 = _
  rw [Bichar.dot_tx, mul_one, dotProduct_zero, add_zero, h.slice.isSymm.apply]

lemma charge :
    ε • gap A w r d ε = cross A w • wav A w - A *ᵥ time := by
  rw [h.col, ← tx_sp (z := A 0), gap, ← tx_smul, wav, ← tx_smul, ← tx_sub]
  congr 1
  · rw [h.value, h.speed]
    ring
  · rw [h.spat, sub_sub_cancel]

lemma raised :
    ε • (A⁻¹ *ᵥ gap A w r d ε) = ratio A w • tang A w - time := by
  rw [← Matrix.mulVec_smul, h.charge, Matrix.mulVec_sub, inv_mulVec_mulVec₀ h.slice.det_ne,
    Matrix.mulVec_smul, raise_wav h.slice h.ne, smul_smul, ratio]

lemma velocity : Bichar.vel A w = ε • drift A w r d ε := by
  rw [drift, smul_comm, ← sp_smul, h.raised, sp_sub, time, sp_tx, sub_zero, sp_smul,
    inv_smul_smul₀ h.pos.ne', tang, sp_tx]

lemma readings {l g : ℝ} (he : ε = l^2) {B : Mat 4 4} (hB : B 0 0 / 2 = ε * d.2.1) :
    scale l (respond A w r d ε B g) =
    (ham A w, -(g * hamVar A w B),
      -fderiv ℝ angle (r • w) (Bichar.vel A w)) := by
  simp only [respond, scale, ← show ε^2 = l^4 from he ▸ (pow_mul l 2 2).symm, ← he]
  congr 1
  · rw [h.speed, once, h.velocity, dotProduct_smul, smul_eq_mul]
    ring
  congr 1
  · have t : tang A w = time + ε • tx 0 (drift A w r d ε) := by
      rw [tang, h.velocity, ← tx_zero_smul, time, ← tx_add, add_zero, zero_add]
    rw [hamVar, t, bil_add_left, bil_smul_left,
        bil_add_right B time, bil_smul_right, time, Meter.bil_time _ 1 1 0,
        dotProduct_zero, add_zero, one_mul, mul_one]
    linear_combination -g * aff A w * hB
  · rw [h.velocity, map_smul, smul_neg]

end Input

/-! ### Exact readings -/

section
variable {S : Stage} {w : V 3} {g : Met} {l : ℝ} {d : Trip}

lemma radius : (meterE S).toR 0 = R := by simp [Meter.toR, meterE, R]

lemma orient : (meterE S).orient = -1 := rfl

variable {x : ℝ}
  (hs : Safe ((meterE S).G g w x) w)
  (hd : (meterE S).entries g w x = scale l d)
  (hr : (meterE S).toR x ≠ 0)

include hs hd hr in
lemma input_of_entries :
    Input ((meterE S).G g w x) w ((meterE S).toR x) d (l^2) := by
  refine ⟨hs, ?_, ?_⟩
  · have h : (meterE S).G g w x 0 0 / 2 = l^4 * d.1 := congrArg Prod.fst hd
    linear_combination 2 * h
  · have h : (meterE S).drift g w x = l^2 • d.2.2 := congrArg (fun e => e.2.2) hd
    rw [side, smul_comm, ← h, Meter.drift, orient, neg_one_mul,
      neg_smul, smul_neg, inv_smul_smul₀ hr, sub_neg_eq_add, project, cross, add_sub_cancel]

include hs hd hr in
lemma exact_read (hgain : (meterE S).gain ≠ 0)
    (hN : ∀ᶠ y in 𝓝 x, 0 < (meterE S).N y)
    (hsymm : ∀ z, (g z).IsSymm)
    (hA : DifferentiableAt ℝ ((meterE S).G g w) x)
    (hg : DifferentiableAt ℝ g (tx 0 ((meterE S).toR x • w))) :
    read g 0 ((meterE S).toR x) w =
      scale l (respond ((meterE S).G g w x) w ((meterE S).toR x) d
        (l^2) (deriv ((meterE S).G g w) x) (meterE S).gain) := by
  have hB : deriv ((meterE S).G g w) x 0 0 / 2 = l^2 * d.2.1 :=
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hA.hasDerivAt 0) 0).div_const 2).deriv.symm.trans
      (congrArg (fun e => e.2.1) hd)
  rw [(input_of_entries hs hd hr).readings rfl hB]
  let m := meterE S
  have hslice : ∀ᶠ y in 𝓝 x, Sliced (m.G g w y) :=
    hA.continuousAt.tendsto.eventually_sliced hs.slice (.of_forall fun _ => (hsymm _).smul _)
  have H : (fun x => (read g 0 (m.toR x) w).1) =ᶠ[𝓝 x] fun x => ham (m.G g w x) w := by
    filter_upwards [hN] with x hx
    exact (ham_scale (inv_pos.mpr hx)).symm
  have hp := inv_pos.mpr hN.self_of_nhds
  refine Prod.ext H.self_of_nhds (Prod.ext ?_ ?_)
  · dsimp only
    have h := slope hg ((sliced_smul_iff hp).mp hs.slice) hs.ne
    have hg' := deriv_ham hA.hasDerivAt (hasDerivAt_const x w) hslice hs.ne
    rw [zero_dotProduct, add_zero] at hg'
    rw [← (h.comp x ((meterE S).hasDerivAt_toR x)).unique (hg'.congr_of_eventuallyEq H),
      mul_left_comm, mul_inv_cancel₀ hgain, mul_one, neg_neg]
  · dsimp only [read]
    rw [Meter.G, vel_scale hp]

end

/-! ### The round double -/

open SmoothBranching.Cyl (ge)

section
variable {S : Stage} {g : Met} {w : V 3} {x q : ℝ}

-- The round time-angular entries vanish identically.

lemma angular_orth (hw : rad w = 1)
    (h : (meterE S).Round g x q) (hr : (meterE S).toR x ≠ 0)
    {u} (hu : w ⬝ᵥ u = 0) :
    bil ((meterE S).G g w x) time (tx 0 u) = 0 ∧
    bil ((meterE S).G g w x) (tx 0 u) time = 0 := by
  have et : time = (meterE S).vector w x (-1) 0 0 := by
    simp [Meter.vector, orient, time]
  have eu : tx 0 u = (meterE S).vector w x 0 0 (((meterE S).toR x)⁻¹ • u) := by
    simp [Meter.vector, smul_inv_smul₀ hr]
  have e : w ⬝ᵥ (((meterE S).toR x)⁻¹ • u) = 0 := by rw [dotProduct_smul, hu, smul_zero]
  rw [et, eu, h.formula hw (dotProduct_zero _) e, h.formula hw e (dotProduct_zero _)]
  simp

-- Lower an angular vector at the round trial radius.

lemma angular_col (hw : rad w = 1)
    (h : (meterE S).Round g 0 q) (hn : (meterE S).gain ≠ 0)
    {u} (hu : w ⬝ᵥ u = 0) :
    (meterE S).G g w 0 *ᵥ tx 0 (R • u) = tx 0 (R⁻¹ • u) := by
  have eu : tx 0 (R • u) = (meterE S).vector w 0 0 0 u := by
    simp [Meter.vector, radius]
  rw [eu]
  have eqn (z : V 4) :
      bil ((meterE S).G g w 0) z ((meterE S).vector w 0 0 0 u) = z ⬝ᵥ tx 0 (R⁻¹ • u) := by
    let y := (meterE S).gain * (w ⬝ᵥ sp z)
    let v := R⁻¹ • project w (sp z)
    have e : (meterE S).vector w 0 (-z 0 - 0.01 * y) y v = z := by
      rw [Meter.vector, orient, radius, sub_add_cancel, neg_one_mul, neg_neg,
          smul_inv_smul₀ Rpos.ne', inv_mul_cancel_left₀ hn, project, sub_add_cancel, tx_sp]
    have hv : w ⬝ᵥ v = 0 := by rw [dotProduct_smul, dot_project hw, smul_zero]
    have eq := h.formula hw hv hu (-z 0 - 0.01 * y) y 0 0
    rw [e] at eq
    simp only [eq, mul_zero, sub_zero, zero_add, v, project, dot_tx_zero, dotProduct_smul,
      smul_dotProduct, sub_dotProduct, hu, smul_zero]
  funext i
  simpa only [bil, single_dotProduct, one_mul] using eqn (Pi.single i 1)

end

lemma bil_deriv_zero {A : ℝ → Mat 4 4} {u v : V 4}
    (h : ∀ᶠ x in 𝓝 0, bil (A x) u v = 0) : bil (deriv A 0) u v = 0 := by
  by_cases d : DifferentiableAt ℝ A 0
  · have h₀ := d.hasDerivAt.bil (hasDerivAt_const 0 u) (hasDerivAt_const 0 v)
    simpa [bil] using h₀.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq h)
  · simp [deriv_zero_of_not_differentiableAt d, bil]

section
variable {S : Stage} {w : V 3} {n : ℕ} (h : S.Valid n) (hm : S.m = 0) (hw : rad w = 1)
include h

lemma gain_neg : (meterE S).gain < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) h.b_pos

include hw

lemma orth_deriv {u} (hu : w ⬝ᵥ u = 0) :
    bil (deriv ((meterE S).G (ge S.g) w) 0) time (tx 0 u) = 0 ∧
    bil (deriv ((meterE S).G (ge S.g) w) 0) (tx 0 u) time = 0 := by
  have e := ((meterE S).hasDerivAt_toR 0).continuousAt.eventually_ne
    (by rw [radius]; exact Rpos.ne')
  have b := ((round_nearE h).and e).mono fun _ p => angular_orth hw p.1 p.2 hu
  exact ⟨bil_deriv_zero (b.mono fun _ => And.left), bil_deriv_zero (b.mono fun _ => And.right)⟩

include hm

lemma round_cross :
    cross ((meterE S).G (ge S.g) w 0) w = (meterE S).gain := by
  have e := (round_nearE h).self_of_nhds.radial hw
  rw [Meter.radial, div_eq_iff (gain_neg h).ne, h.qE_zero, hm, mul_zero, sub_zero, orient,
    neg_one_mul, neg_one_mul, dotProduct_comm, neg_inj] at e
  exact e

lemma round_safe : Safe ((meterE S).G (ge S.g) w 0) w where
  slice := by
    rw [Meter.G]
    refine (h.base.sliced_e ?_).smul (inv_pos.mpr (h.bE_pos (edgeE h.toDry)))
    rw [sp_tx, radius, rad_smul, hw, abs_of_pos Rpos, mul_one]
    unfold R
    norm_num
  neg := (round_cross h hm hw).trans_lt (gain_neg h)
  ne := by intro e; rw [e, rad_zero] at hw; exact zero_ne_one hw

lemma respond_round {d : Trip} (hd : w ⬝ᵥ d.2.2 = 0) :
    respond ((meterE S).G (ge S.g) w 0) w R d 0
        (deriv ((meterE S).G (ge S.g) w) 0) (meterE S).gain =
    ((d.2.2 ⬝ᵥ d.2.2 / 2 - d.1) / (meterE S).gain, d.2.1, -d.2.2) := by
  let A := (meterE S).G (ge S.g) w 0
  have hr : (meterE S).read (ge S.g) w = scale 0 d := by simp [readE h hw, hm, scale]
  rw [Meter.read_eq] at hr
  have hi : Input A w R d 0 := by
    have hn : (meterE S).toR 0 ≠ 0 := by rw [radius]; exact Rpos.ne'
    simpa [radius] using input_of_entries (round_safe h hm hw) hr hn
  have hv : Bichar.vel A w = 0 := hi.velocity.trans (zero_smul ..)
  have ht : tang A w = time := by rw [tang, hv, time]
  have e1 : ratio A w = 1 := by
    have e := hi.raised.symm
    rw [zero_smul, sub_eq_zero, ht] at e
    simpa only [time, Pi.smul_apply, tx_zero, smul_eq_mul, mul_one] using congrFun e 0
  have hd' : drift A w R d 0 = R • d.2.2 := by
    have col : A *ᵥ tx 0 (R • d.2.2) = tx 0 (R⁻¹ • d.2.2) :=
      angular_col hw (round_nearE h).self_of_nhds (gain_neg h).ne hd
    rw [drift, e1, inv_one, one_smul, gap, once, hv]
    simp only [dotProduct_zero, mul_zero, zero_mul, sub_zero, neg_zero, side]
    rw [← col, inv_mulVec_mulVec₀ hi.slice.det_ne, sp_tx]
  have ea : (meterE S).gain * aff A w = 1 := by rw [← round_cross h hm hw]; exact e1
  have eh : w ⬝ᵥ (R • d.2.2) = 0 := by rw [dotProduct_smul, hd, smul_zero]
  obtain ⟨o₁, o₂⟩ := orth_deriv h hw eh
  rw [respond]
  rw [hd', ht, o₁, o₂, add_zero, zero_div, add_zero, ea, one_mul,
      fderiv_angle (smul_ne_zero Rpos.ne' hi.ne), rad_smul, abs_of_pos Rpos, hw, mul_one,
      angle_smul Rpos, angle_eq hw, eh, zero_smul, sub_zero, inv_smul_smul₀ Rpos.ne']
  congr 1
  rw [side, smul_dotProduct, dotProduct_smul, inv_smul_smul₀ Rpos.ne', fac, e1,
      eq_div_iff (gain_neg h).ne]
  linear_combination (d.2.2 ⬝ᵥ d.2.2 / 2 - d.1) * ea

/-- The limiting triangular formula. (Drift tangent to the sphere.) -/
lemma convert_round {d : Trip} (u : ℝ) (hd : w ⬝ᵥ d.2.2 = 0) :
    «convert» (meterE S) (ge S.g) 0 u d w =
    ((d.2.2 ⬝ᵥ d.2.2 / 2 - (S.coef * u^2 + d.2.1 * u + d.1)) / (meterE S).gain,
      d.2.1 + u * (2 * S.coef), -d.2.2) := by
  rw [«convert»]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, radius, Meter.advance_round h hw]
  exact respond_round h hm hw hd

end

/-! ### Regularity -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
  {w : P → V 3} {d : P → Trip} {n : ℕ}

section
variable {A B : P → Mat 4 4} {ε g : P → ℝ}
    (ha : ContDiffAt ℝ n A p) (hw : ContDiffAt ℝ n w p)
include ha hw

lemma cd_cross : ContDiffAt ℝ n (fun b => cross (A b) (w b)) p :=
  hw.dotProduct (contDiffAt_pi.mp ha 0).sp

lemma cd_respond
    {r : P → ℝ} (hR : ContDiffAt ℝ n r p) (hn : r p ≠ 0)
    (hd : ContDiffAt ℝ n d p) (he : ContDiffAt ℝ n ε p)
    (hb : ContDiffAt ℝ n B p) (hg : ContDiffAt ℝ n g p)
    (hs : Safe (A p) (w p)) :
    ContDiffAt ℝ n (fun b => respond (A b) (w b) (r b) (d b) (ε b) (B b) (g b)) p := by
  have hv := (cd_vel hs.slice hs.ne).comp p (ha.prodMk hw)
  have ht := (cd_tang hs.slice hs.ne).comp p (ha.prodMk hw)
  have h := (cd_aff hs.slice hs.ne).comp p (ha.prodMk hw)
  have hc := cd_cross ha hw
  have hr : ContDiffAt ℝ n (fun b => ratio (A b) (w b)) p := hc.mul h
  have hf : ContDiffAt ℝ n (fun b => fac (A b) (w b)) p :=
    h.div (contDiffAt_const.add hr) hs.denom
  have hside : ContDiffAt ℝ n (fun b => side (r b) (d b)) p :=
    (hR.inv hn).smul hd.snd.snd
  have h2 : ContDiffAt ℝ n (fun b => 2 * ε b * (d b).1) p :=
    (contDiffAt_const.mul he).mul hd.fst
  have ho := hf.mul ((hside.dotProduct hv).sub h2)
  have hp : ContDiffAt ℝ n (fun b => gap (A b) (w b) (r b) (d b) (ε b)) p :=
    ((hc.mul ho).neg.sub h2).tx hside
  have hD : ContDiffAt ℝ n (fun b => drift (A b) (w b) (r b) (d b) (ε b)) p :=
    (hr.inv hs.pos.ne').smul ((ha.matrix_inv hs.slice.det_ne).matrix_mulVec hp).sp
  have hx : ContDiffAt ℝ n (fun b => tx 0 (drift (A b) (w b) (r b) (d b) (ε b))) p :=
    contDiffAt_const.tx hD
  have hang : ContDiffAt ℝ n (fun b => fderiv ℝ angle (r b • w b)) p :=
    (contDiffAt_angle (smul_ne_zero hn hs.ne)).fderiv_right_succ.comp p
      (hR.smul hw)
  refine ContDiffAt.prodMk (hf.mul ((hside.dotProduct hD).sub (contDiffAt_const.mul hd.fst)))
    (ContDiffAt.prodMk ?_ (hang.clm_apply hD).neg)
  exact (hg.mul h).mul (hd.snd.fst.add
    (((hb.bil contDiffAt_const hx).add (hb.bil hx ht)).div_const _))

end

/-- The converter is regular near a round double, and gives exact readings there. -/
lemma convert_at [FiniteDimensional ℝ P]
    {k : ℕ} {S : Stage} (h : S.Valid k) (hm : S.m = 0)
    {m : P → Meter} {g : P → Met} {l u : P → ℝ}
    (em : m p = meterE S) (eg : g p = ge S.g) (er : rad (w p) = 1) (el : l p = 0)
    (hr : Meter.Ready (n+2) m p) (hg : ChamberAt (n+2) g p)
    (hl : ContDiffAt ℝ n l p) (hu : ContDiffAt ℝ n u p)
    (hd : ContDiffAt ℝ n d p) (hw : ContDiffAt ℝ (n+2 : ℕ) w p) :
    ContDiffAt ℝ n (fun b => «convert» (m b) (g b) (l b) (u b) (d b) (w b)) p ∧
    ∀ᶠ b in 𝓝 p, ∀ {U : Stage}, m b = meterE U →
      (∀ z, (g b z).IsSymm) →
      (m b).read (g b) (w b) = scale (l b) (d b) →
      read (g b) 0 ((m b).toR (l b ^ 2 * u b)) (w b) =
        scale (l b) («convert» (m b) (g b) (l b) (u b) (d b) (w b)) := by
  have hr : Meter.ReadyAt (n+2) m p 0 := by
    have : (m p).x0 = 0 := by rw [em]; rfl
    exact this ▸ hr
  have hd' := hr.advance hg hw (hl.pow 2) (by simp [el]) hu hd
  let x (b : P) := l b ^ 2 * u b
  let r (b : P) := (m b).toR (x b)
  let G (b : P) := (m b).G (g b) (w b)
  have hx : ContDiffAt ℝ n x p := (hl.pow 2).mul hu
  have hz : x p = 0 := by simp [x, el]
  rw [← hz] at hr
  have hG : ContDiffAt ℝ (n+2 : ℕ) (fun a => G a.1 a.2) (p, x p) :=
    (hr.comp (b := (p, x p)) contDiffAt_fst).G (hg.comp contDiffAt_fst)
      (hw.comp (p, x p) contDiffAt_fst) contDiffAt_snd
  have le : (n : ℕ∞ω) ≤ (n+2 : ℕ) := by simp
  have hw := hw.of_le le
  have H := contDiffAt_id.prodMk hx
  have ha : ContDiffAt ℝ n (fun b => G b (x b)) p :=
    (hG.of_le le).comp (g := Function.uncurry G) p H
  have hs : Safe (G p (x p)) (w p) := by
    unfold G
    rw [em, eg, hz]
    exact round_safe h hm er
  have hR : ContDiffAt ℝ n r p := (hr.of_le (by omega)).toR hx
  have hn : r p ≠ 0 := by unfold r; rw [hz, em, radius]; exact Rpos.ne'
  constructor
  · refine cd_respond ha hw hR hn hd' (hl.pow 2) ?_ (hr.gain.of_le le) hs
    exact (ContDiffAt.fderiv (f := G) (m := n) hG hx (by exact_mod_cast Nat.le_succ _)
      ).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  · have ht : ContDiffAt ℝ n (fun b => (b, tx 0 (r b • w b))) p :=
      contDiffAt_id.prodMk (contDiffAt_const.tx (hR.smul hw))
    have fin : ((n+2 : ℕ) : ℕ∞ω) ≠ ∞ := by generalize n+2 = a; simp
    filter_upwards [ht.continuousAt.eventually ((hg _).eventually fin),
      H.continuousAt.eventually (hG.eventually fin),
      H.continuousAt.eventually hr.eventually,
      ha.continuousAt.eventually hs.slice.eventually_symm,
      (cd_cross ha hw).continuousAt.eventually (gt_mem_nhds hs.neg),
      hw.continuousAt.eventually_ne hs.ne,
      hR.continuousAt.eventually_ne hn]
      with b hb hc hr hs hneg hne hn
    intro U e hsymm hd
    have safe : Safe (G b (x b)) (w b) := ⟨hs ((hsymm _).smul _), hneg, hne⟩
    have hN := (continuousAt_const (y := b) |>.prodMk continuousAt_id).eventually
      (hr.N.continuousAt.eventually (lt_mem_nhds hr.pos))
    unfold G at safe
    unfold r at hn
    rw [Meter.scale_eq] at hd
    rw [e] at hd safe hn ⊢
    refine exact_read safe ?_ hn ?_ ?_ hsymm ?_ ?_
    · rw [Meter.scale_eq]; exact Meter.advance_exact _ hd
    · rw [← e]; exact hr.gain_ne
    · rw [← e]; exact hN
    · rw [← e]
      exact (hc.comp (f := fun t => (b, t)) _ (contDiffAt_const.prodMk contDiffAt_id)
        ).differentiableAt (by simp)
    · rw [← e]
      exact (hb.comp (f := fun t => (b, t)) _ (contDiffAt_const.prodMk contDiffAt_id)
        ).differentiableAt (by simp)

end Toll
end

namespace Finger

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

open SmoothBranching.Sphere SmoothBranching.Sphere.Steer SmoothBranching.Sphere.Steer.Secondary SmoothBranching.Render
open SmoothBranching.Cyl hiding blend
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Taylor (unpack)

/-!
## Reading convergence and tolerances
-/

section

variable {ι : Type*}

/-- From stability along all families, extract a continuous
primary-dependent error tolerance. -/
lemma tolerance (a e : ι → ℝ) (p : ι → Prop)
    (h : ∀ (x : ℝ) (l : Filter ι), Tendsto a l (𝓝 x) → Tendsto e l (𝓝 0) →
      ∀ᶠ i in l, p i) :
    ∃ t : ℝ → ℝ, Continuous t ∧ (∀ x, 0 < t x) ∧ (∀ i, e i = t (a i) → p i) := by
  let f (i : ι) := (a i, e i)
  let P (x y : ℝ) := ∀ i, f i = (x, y) → p i
  have hw (x : ℝ) : ∀ᶠ z in 𝓝 x ×ˢ 𝓝[>] 0, P z.1 z.2 := by
    let l := comap f (𝓝 x ×ˢ 𝓝 0)
    have hf : Tendsto f l _ := tendsto_comap
    have hx := h x l (tendsto_fst.comp hf) (tendsto_snd.comp hf)
    obtain ⟨s, hs, hs'⟩ := mem_comap.mp hx
    exact (eventually_mem_set.mpr ((Filter.prod_mono le_rfl nhdsWithin_le_nhds) hs)).mono
      fun _ hz i heq => hs' (show f i ∈ s from heq.symm ▸ hz)
  obtain ⟨t, hc, hp, he⟩ := small_width hw
  exact ⟨t, hc, hp, fun i hi => he _ _ ⟨hp _, le_rfl⟩ i (Prod.ext rfl hi)⟩

variable {l : Filter ι} {k : ℕ}

lemma tends_comp_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → E} {x : E}
    {g : ι → E → F} {e : ι → ℝ}
    (hu : ContDiffAt ℝ k u x) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ k (g z.1) (u z.2) ∧
      jnorm k (g z.1) (u z.2) ≤ e z.1) :
    TendsCAt k l (fun i y => g i (u y)) 0 x := by
  have hg : TendsJet k (l ×ˢ 𝓝 x) (fun z => g z.1) (fun z => u z.2) 0 (u x) := by
    refine ⟨contDiffAt_const, h.mono (fun _ hz => hz.1), fun i hi => ?_⟩
    rw [iteratedFDeriv_zero, Pi.zero_apply]
    exact squeeze_zero_norm' (h.mono fun _ hz => (iteratedFDeriv_le_jnorm hi).trans hz.2)
      (he.comp tendsto_fst)
  have ht := (hu.tendsJet tendsto_snd).andThen hg
  exact ⟨ht.cd, fun hi _ => ht.eventually_cd.mono fun _ hd => hd.of_le hi,
    fun i hi => ht.iter i (Nat.cast_le.mp hi)⟩

variable {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω]

lemma ne_zero {θ : V 3} (ht : rad θ = 1) : θ ≠ 0 := by
  rintro rfl
  simp at ht

variable {D : GDesign Ω} {a : ι → ℝ} {x : ℝ} {w : Ω} {θ : V 3}

lemma design_tends (hd : Spec k D) (ha : Tendsto a l (𝓝 x))
    (hw : w ∈ rack Ω) (ht : rad θ = 1) :
    TendsCAt k l (fun i z => D (a i, z.1, dir z.2))
      (fun z => D (x, z.1, dir z.2)) (w, θ) :=
  ((tendsCAt_const ha).prodMk (tendsCAt_fst.prodMk
    (tendsCAt_snd.post (contDiffAt_dir (ne_zero ht))))).post
    (hd.smooth _ _ hw _ (rad_dir (ne_zero ht)))

lemma reading_tends {m : ℝ → Meter} {g : ι → GPar Ω → V 4 → Mat 4 4}
    {e : ι → ℝ → ℝ} {R : ι → GReadout Ω}
    (hd : Spec k D) (hr : ∀ i, ReadingOK k m (g i) D (e i) (R i))
    (ha : Tendsto a l (𝓝 x)) (he : Tendsto (fun i => e i (a i)) l (𝓝 0))
    (hw : rack Ω ∈ 𝓝 w) (ht : rad θ = 1) :
    TendsCAt k l (fun i z => R i ((a i, z.1, 0), dir z.2))
      (fun z => D (x, z.1, dir z.2)) (w, θ) := by
  let u (z : Ω × V 3) := (z.1, dir z.2)
  let f (i : ι) (z : Ω × V 3) :=
    R i ((a i, z.1, 0), dir z.2) - D (a i, z.1, dir z.2)
  have h : TendsCAt k l (fun i z => f i (u z)) 0 (w, θ) := by
    have hu : ContDiffAt ℝ k u (w, θ) :=
      contDiffAt_fst.prodMk ((contDiffAt_dir (ne_zero ht)).comp (w, θ) contDiffAt_snd)
    have hs : ∀ᶠ z in 𝓝 (w, θ), z.1 ∈ rack Ω ∧ z.2 ≠ 0 :=
      (continuousAt_fst.eventually (eventually_mem_set.mpr hw)).and
        (continuousAt_snd.eventually_ne (ne_zero ht))
    refine tends_comp_zero hu he ?_
    filter_upwards [tendsto_snd.eventually hs] with ⟨i, z⟩ ⟨hz, hn⟩
    have hn' := ne_zero (rad_dir hn)
    have ht' := rad_dir hn'
    have hd' : ContDiffAt ℝ k (fun y : Ω × V 3 => dir y.2) (u z) :=
      (contDiffAt_dir hn').comp (u z) contDiffAt_snd
    exact ⟨(((hr i).smooth _ _ hz _ ht').comp (u z)
        ((contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_const)).prodMk hd')).sub
        ((hd.smooth _ _ hz _ ht').comp (u z)
          (contDiffAt_const.prodMk (contDiffAt_fst.prodMk hd'))),
      (hr i).error _ _ hz _ (rad_dir hn)⟩
  simpa only [u, f, dir_dir, Pi.zero_apply, zero_add, sub_add_cancel] using
    h.add (design_tends hd ha (mem_of_mem_nhds hw) ht)

end

/-!
## Enlarged rack and reserve knobs

Extend a steering design to include fine controls: variations of
all three ideal readouts by arbitrary polynomial germs.
-/

section

variable {j k : ℕ}

abbrev Key (j : ℕ) := jetSlots j → Echo
abbrev Reserve (j : ℕ) := Bool → Key j
abbrev Deck (j : ℕ) := V 4 × Reserve j

lemma smooth_ev {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {z : P} {f : P → jetSlots j → E} {g : P → V 2}
    (hf : ContDiffAt ℝ m f z) (hg : ContDiffAt ℝ m g z) :
    ContDiffAt ℝ m (fun y => unpack (f y) (g y)) z :=
  Taylor.contDiff_uncurry_unpack.contDiffAt.comp z (hf.prodMk hg)

def wide : Set (V 4) :=
  {w | |w 0| ≤ 3 / 4} ∩ Metric.closedBall 0 2

end

local instance {j : ℕ} : Secondary (Deck j) where
  regionSec := wide ×ˢ Metric.closedBall 0 1
  splitD w := splitD w.1
  shiftE w := shiftE w.1
  blend w := blend w.1
  finish w := (finish w.1, w.2)
  compact := by
    refine IsCompact.prod ?_ (isCompact_closedBall _ _)
    exact (isCompact_closedBall _ _).inter_left
      (isClosed_le (continuous_apply 0).abs continuous_const)
  split_lt hw := lt_of_le_of_lt hw.1.1 (by norm_num)
  split_cd := split_cd.comp contDiff_fst
  shift_cd := shift_cd.comp contDiff_fst
  blend_cd := blend_cd.comp contDiff_fst
  finish_cd := (finish_cd.comp contDiff_fst).prodMk contDiff_snd
  finish_mem {w} hw := by
    refine ⟨⟨hw.1.1, ?_⟩, hw.2⟩
    have : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp hw.1.2
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have h (i : Fin 4) : ‖w.1 i‖ ≤ 2 := (norm_le_pi_norm _ _).trans this
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · change ‖(1 : ℝ)‖ ≤ 2
      norm_num
  finish_split w := finish_split w.1
  finish_shift w := finish_shift w.1
  finish_blend w := finish_blend w.1
  finish_eq h := Prod.ext (finish_eq h) rfl

section

variable {j k : ℕ}

lemma rack_near {w : V 4} {r : Reserve j} (hw : w ∈ box) (hr : ‖r‖ ≤ 1/2) :
    rack (Deck j) ∈ 𝓝 (w, r) := by
  have b : wide ∈ 𝓝 w := inter_mem
    (((continuous_apply 0).abs.tendsto w) (ge_mem_nhds (hw.1.trans_lt (by norm_num))))
    (Metric.closedBall_mem_nhds_of_mem (by
      rw [Metric.mem_ball, dist_zero_right]
      exact (box_norm hw).trans_lt (by norm_num)))
  rw [nhds_prod_eq]
  change wide ×ˢ Metric.closedBall 0 1 ∈ _
  exact prod_mem_prod b (Metric.closedBall_mem_nhds_of_mem (by
    rw [Metric.mem_ball, dist_zero_right]; exact hr.trans_lt (by norm_num)))

variable {δ ε : ℝ} {n : ℕ} (W : Stage.Show δ ε n)

abbrev meter (a : ℝ) := meterE (W.stage a 0)

lemma cd_gain : ContDiff ℝ k (fun a => (meter W a).gain) := by
  simp only [meter, meterE, W.b_eq]
  exact contDiff_const.mul (W.smooth_b.of_le (Stage.nat_le_top k))

lemma gain_ne (a : ℝ) : (meter W a).gain ≠ 0 :=
  mul_ne_zero (by norm_num) (W.valid_zero a).b_pos.ne'

lemma cd_u (hk : k ≤ n) :
    ContDiff ℝ k (fun z : ℝ × ℝ => u (W.stage z.1 0) z.2) := by
  have hp (a : ℝ) : 0 < (W.stage a 0).coef :=
    lt_trans (by norm_num) (W.valid_zero a).coef_range.1
  have hc := W.coef_cd.of_le (Nat.cast_le.mpr hk)
  exact (contDiff_const.sub contDiff_snd).div
    ((hc.sqrt (fun a => (hp a).ne')).comp contDiff_fst)
    (fun z => (Real.sqrt_pos.mpr (hp z.1)).ne')

lemma cd_ideal (hk : k ≤ n) :
    ContDiff ℝ k (fun z : (ℝ × ℝ) × Trip => ideal (W.stage z.1.1 0) z.1.2 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hu := (cd_u W hk).comp_contDiffAt z contDiffAt_fst
  have hc := (W.coef_cd.of_le (Nat.cast_le.mpr hk)).comp_contDiffAt z contDiffAt_fst.fst
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_
    (Toll.row.contDiff.comp_contDiffAt z contDiffAt_snd.snd.snd.neg))
  · exact (((contDiffAt_snd.snd.snd.dotProduct contDiffAt_snd.snd.snd).div_const _).sub
      (((hc.mul (hu.pow 2)).add (contDiffAt_snd.snd.fst.mul hu)).add contDiffAt_snd.fst)).div
      ((cd_gain W).comp_contDiffAt z contDiffAt_fst.fst) (gain_ne W _)
  · exact contDiffAt_snd.snd.fst.add (hu.mul (contDiffAt_const.mul hc))

/-! Smooth tangential lift of chart vectors; accurate near poles. -/

def recip (x : ℝ) : ℝ :=
  x / (x^2 + Real.smoothTransition (1/4 - x^2))

lemma cd_recip : ContDiff ℝ ∞ recip := by
  refine contDiff_id.div ((contDiff_id.pow 2).add
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))) ?_
  intro x
  refine ne_of_gt ?_
  by_cases h : x = 0
  · subst x
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.smoothTransition.pos_of_pos (by norm_num))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (Real.smoothTransition.nonneg _)

def lift (θ : V 3) (v : V 2) : V 3 :=
  recip (θ 2) • ![θ 2 * v 0, θ 2 * v 1, -(Toll.row θ ⬝ᵥ v)]

lemma dot_lift (θ v) : θ ⬝ᵥ lift θ v = 0 := by
  rw [lift, dotProduct_smul]
  simp [dotProduct, Fin.sum_univ_succ, Toll.row_apply]
  right
  ring

lemma lift_zero (θ) : lift θ 0 = 0 := by
  ext i
  fin_cases i <;> simp [lift]

lemma row_lift {θ : V 3} (h : 1/4 ≤ θ 2 ^ 2) (v) : Toll.row (lift θ v) = v := by
  have hr : recip (θ 2) * θ 2 = 1 := by
    have : θ 2 ≠ 0 := by
      intro h0
      rw [h0] at h
      norm_num at h
    rw [recip, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), add_zero]
    field_simp
  ext i
  fin_cases i <;> simp [Toll.row_apply, lift, ← mul_assoc, hr]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {z : P}

lemma cd_lift {θ : P → V 3} {v : P → V 2}
    (ht : ContDiffAt ℝ k θ z) (hv : ContDiffAt ℝ k v z) :
    ContDiffAt ℝ k (fun p => lift (θ p) (v p)) z := by
  have h := contDiffAt_pi.mp ht 2
  refine (((cd_recip.of_le (Stage.nat_le_top k)).contDiffAt.comp z h).smul
    (contDiffAt_pi.mpr fun i => ?_))
  fin_cases i
  · exact h.mul (contDiffAt_pi.mp hv 0)
  · exact h.mul (contDiffAt_pi.mp hv 1)
  · exact ((Toll.row.contDiff.contDiffAt.comp z ht).dotProduct hv).neg

/-! Shifting the ideal readout. -/

def addAt (a t : ℝ) (θ : V 3) (v : Trip) (s : Echo) : Trip :=
  let b := v.2.2 - lift θ s.2.2
  (v.1 + (b ⬝ᵥ b - v.2.2 ⬝ᵥ v.2.2)/2 - s.2.1 * u (W.stage a 0) t -
     (meter W a).gain * s.1,
    v.2.1 + s.2.1, b)

lemma addAt_zero (a t θ v) : addAt W a t θ v 0 = v := by simp [addAt, lift_zero]

lemma ideal_addAt (a t : ℝ) {θ : V 3} (h : 1/4 ≤ θ 2 ^ 2) (v s) :
    ideal (W.stage a 0) t (addAt W a t θ v s) = ideal (W.stage a 0) t v + s := by
  simp only [ideal, addAt, map_neg, map_sub, row_lift h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add]
    have := gain_ne W a
    simp only [meter] at *
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.fst_add]; ring
  · simp only [Prod.snd_add]
    abel

lemma cd_addAt (hk : k ≤ n) {a t : P → ℝ} {θ : P → V 3} {v : P → Trip} {s : P → Echo}
    (ha : ContDiffAt ℝ k a z) (hu : ContDiffAt ℝ k t z) (ht : ContDiffAt ℝ k θ z)
    (hv : ContDiffAt ℝ k v z) (hs : ContDiffAt ℝ k s z) :
    ContDiffAt ℝ k (fun p => addAt W (a p) (t p) (θ p) (v p) (s p)) z := by
  have hd := hv.snd.snd
  have hb := hd.sub (cd_lift ht hs.snd.snd)
  exact (((hv.fst.add (((hb.dotProduct hb).sub (hd.dotProduct hd)).div_const _)).sub
    (hs.snd.fst.mul ((cd_u W hk).comp_contDiffAt z (ha.prodMk hu)))).sub
    (((cd_gain W).contDiffAt.comp z ha).mul hs.fst)).prodMk
    ((hv.snd.fst.add hs.snd.fst).prodMk hb)

variable {D : Design}

def lamp (w : V 4) :=
  Real.smoothTransition (2 * blend w)

lemma lamp_cd : ContDiff ℝ k lamp :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul blend_cd)

lemma lamp_one {w : V 4} (h : 0.9 ≤ w 3) : lamp w = 1 :=
  Real.smoothTransition.one_of_one_le (by change 1 ≤ 2 * w 3; linarith)

def offset (r : Reserve j) (θ : V 3) :=
  let w := Real.smoothTransition (θ 2 + 1/2)
  w • unpack (r true) (Toll.row θ) + (1-w) • unpack (r false) (Toll.row θ)

def expand (j : ℕ) (D : Design) : GDesign (Deck j) :=
  fun z => addAt W z.1 (blend z.2.1.1) z.2.2 (D (z.1, z.2.1.1, z.2.2))
    (lamp z.2.1.1 • offset z.2.1.2 z.2.2)

lemma cd_offset {r : P → Reserve j} {θ : P → V 3}
    (hr : ContDiffAt ℝ k r z) (ht : ContDiffAt ℝ k θ z) :
    ContDiffAt ℝ k (fun p => offset (r p) (θ p)) z := by
  have hw := Real.smoothTransition.contDiff.comp_contDiffAt z
    ((contDiffAt_pi.mp ht 2).add (contDiffAt_const (c := (1:ℝ)/2)))
  have hx := Toll.row.contDiff.comp_contDiffAt z ht
  exact (hw.smul (smooth_ev (contDiffAt_pi.mp hr true) hx)).add
    ((contDiffAt_const.sub hw).smul (smooth_ev (contDiffAt_pi.mp hr false) hx))

lemma expand_zero (a w θ) : expand W j D (a, (w, 0), θ) = D (a, w, θ) := by
  simp [expand, offset, Toll.unpack_zero, addAt_zero]

lemma expand_spec (hk : k ≤ n) (hd : Blueprint k D) : Spec k (expand W j D) where
  smooth a w _ θ ht := by
    let z := (a, w, θ)
    exact cd_addAt W hk contDiffAt_fst (blend_cd.comp_contDiffAt z contDiffAt_snd.fst.fst)
      contDiffAt_snd.snd ((hd.smooth _ _ _ ht).comp z
        (contDiffAt_fst.prodMk (contDiffAt_snd.fst.fst.prodMk contDiffAt_snd.snd)))
      ((lamp_cd.comp_contDiffAt z contDiffAt_snd.fst.fst).smul
        (cd_offset contDiffAt_snd.fst.snd contDiffAt_snd.snd))
  data _ _ _ := by
    refine Eventually.of_forall fun b θ ht => ⟨?_, fun h => ?_⟩
    · simp only [expand, addAt, dotProduct_sub, dot_lift, sub_zero]
      exact hd.tang _ _ _ ht
    · change blend b.2.1 = 0 at h
      have e : lamp b.2.1 = 0 := Real.smoothTransition.zero_of_nonpos (by rw [h, mul_zero])
      simp only [expand, e, zero_smul, addAt_zero]
      exact hd.base _ _ _ ht h

lemma ideal_expand (a : ℝ) (w : V 4)
    (r : Reserve j) (b : Bool) {x : V 2} (hx : 1/2 ≤ Toll.mark b * Toll.capP b x 2) :
    ideal (W.stage a 0) (blend w) (expand W j D (a, (w, r), Toll.capP b x)) =
    ideal (W.stage a 0) (blend w) (D (a, w, Toll.capP b x)) + lamp w • unpack (r b) x := by
  have h : 1/4 ≤ Toll.capP b x 2 ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num) hx 2
    rw [mul_pow, Toll.mark_sq, one_mul] at h
    exact (by norm_num : (1:ℝ)/4 ≤ (1/2)^2).trans h
  simp only [expand, ideal_addAt W a _ h, offset, Toll.row_capP]
  cases b
  · have e : Toll.capP false x 2 + 1/2 ≤ 0 := by rw [Toll.mark_false] at hx; linarith
    rw [Real.smoothTransition.zero_of_nonpos e]; simp
  · have e : 1 ≤ Toll.capP true x 2 + 1/2 := by rw [Toll.mark_true] at hx; linarith
    rw [Real.smoothTransition.one_of_one_le e]; simp

end

/-!
## Regular and limiting response

Scaled round-surface readouts, regular through zero amplitude.
At zero amplitude the formula is algebraic in steering readouts,
so we also get stability of response jets.
-/

section

variable {δ ε : ℝ} {n k : ℕ} {Ω : Type}
  [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω]

def response (W : Stage.Show δ ε n) (F : GFamily Ω)
    (p : GPar Ω) (β : Bool) (x : V 2) : Echo :=
  let v := Toll.convert (meter W p.1) (ge (F.station p).1) p.2.2
    (u (W.stage p.1 0) (blend p.2.1)) (F.reading (p, Toll.capP β x)) (Toll.capP β x)
  (v.1, v.2.1, Toll.row v.2.2)

lemma cap_cd (β : Bool) : ContDiffAt ℝ k (Toll.capP β) 0 :=
  (Toll.cd_capP β (by simp)).of_le (Stage.nat_le_top k)

lemma cap_unit (β : Bool) : rad (Toll.capP β 0) = 1 :=
  Toll.rad_capP β (by simp)

lemma cap_near (β : Bool) :
    ∀ᶠ x in 𝓝 0, rad (Toll.capP β x) = 1 ∧ 1/2 ≤ Toll.mark β * Toll.capP β x 2 := by
  have h : ContinuousAt (fun x => Toll.mark β * Toll.capP β x 2) 0 :=
    continuousAt_const.mul ((continuous_apply 2).continuousAt.comp
      ((cap_cd β (k := 0)).continuousAt))
  have e : 1/2 < Toll.mark β * Toll.capP β 0 2 := by norm_num [Toll.capP_last]
  have hr : Tendsto rad (𝓝 (0 : V 2)) (𝓝 (rad (0 : V 2))) :=
    continuous_rad.continuousAt
  filter_upwards [hr.eventually_le_const (show rad (0 : V 2) < 1 by simp),
    h.eventually (le_mem_nhds e)] with _ hx he
  exact ⟨Toll.rad_capP β hx, he⟩

variable {W : Stage.Show δ ε n} {D : GDesign Ω} {a : ℝ} {w : Ω}

section
variable {F : GFamily Ω} {e : ℝ → ℝ}

lemma base_metric (h : Steered k W D e F) (hw : w ∈ rack Ω) :
    ge (F.station (a, w, 0)).1 = ge (W.stage a 0).g := by
  rw [(h.eventually a _ hw).self_of_nhds.base rfl]
  rfl

lemma response_regular [FiniteDimensional ℝ Ω] (β : Bool)
    (h : Steered (k+2) W D e F) (hn : k+2 ≤ n)
    (a : ℝ) (hw : w ∈ rack Ω) :
    ContDiffAt ℝ k (fun z => response W F z.1 β z.2) ((a, w, 0), 0) ∧
    (∀ᶠ z in 𝓝 ((a, w, 0), 0),
      Toll.readCap (ge (F.station z.1).1) 0 (radius W z.1) β z.2 =
        shrink z.1.2.2 (response W F z.1 β z.2)) := by
  let p : GPar Ω := (a, w, 0)
  let b : GPar Ω × V 2 := (p, 0)
  have hs := (h.eventually a _ hw).self_of_nhds.station
  have hr : Meter.Ready (k+2) (fun z => meter W z.1.1) b :=
    ((readyE (W.smooth_zero _).toSoftAt (W.valid_zero _).toDry).comp
      (a := fun z => z.1.1) (b := b) contDiffAt_fst.fst).of_le (by omega)
  have hg : ChamberAt (k+2) (fun p => ge (F.station p).1) p :=
    chamberAt_back (fun _ hx => hs.fst.smooth hx) .e
  have ht : ContDiffAt ℝ k (fun z => Toll.capP β z.2) b :=
    (cap_cd β).comp b contDiffAt_snd
  have hd : ContDiffAt ℝ k (fun z => F.reading (z.1, Toll.capP β z.2)) b :=
    ((h.reading.smooth a _ hw _ (cap_unit β)).of_le (Nat.cast_le.mpr (by omega : k ≤ k+2))).comp b
      (contDiffAt_fst.prodMk ht)
  have hu : ContDiffAt ℝ k (fun z => u (W.stage z.1.1 0) (blend z.1.2.1)) b :=
    (cd_u W (by omega : k ≤ n)).comp_contDiffAt b
      (contDiffAt_fst.fst.prodMk (blend_cd.comp_contDiffAt b contDiffAt_fst.snd.fst))
  obtain ⟨hc, he⟩ := Toll.convert_at (p := b) (m := fun z => meter W z.1.1)
    (g := fun z => ge (F.station z.1).1) (l := fun z => z.1.2.2)
    (w := fun z => Toll.capP β z.2) (W.valid_zero a) (W.m_eq _ _)
    rfl (base_metric h hw) (cap_unit β) rfl hr (hg.comp (b := b) (a := Prod.fst) contDiffAt_fst)
    contDiffAt_fst.snd.snd hu hd ((cap_cd β).comp b contDiffAt_snd)
  refine ⟨hc.fst.prodMk (hc.snd.fst.prodMk
    (Toll.row.contDiff.contDiffAt.comp b hc.snd.snd)), ?_⟩
  filter_upwards [he, (continuous_fst.tendsto b).eventually (h.reading.exact_read a _ hw),
    (continuous_snd.tendsto b).eventually (cap_near β)] with z hz hr ht
  rw [Toll.readCap, radius, hz rfl (back_symm .e _) (hr _ ht.1)]
  simp only [scale, map_smul]
  rfl

lemma reading_tangent (h : Steered k W D e F) (hw : w ∈ rack Ω)
    {θ : V 3} (ht : rad θ = 1) :
    θ ⬝ᵥ (F.reading ((a, w, 0), θ)).2.2 = 0 := by
  let p (l : ℝ) : GPar Ω := (a, w, l)
  let f (l : ℝ) := θ ⬝ᵥ (F.reading (p l, θ)).2.2
  have hp : ContDiffAt ℝ k p 0 :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hf : ContDiffAt ℝ k f 0 := contDiffAt_const.dotProduct
    ((h.reading.smooth a _ hw _ ht).comp 0 (hp.prodMk contDiffAt_const)).snd.snd
  refine tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds.congr' ?_)
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hp.continuousAt.eventually (h.reading.exact_read a _ hw)] with l hl hne
  have hd : θ ⬝ᵥ (scale l (F.reading (p l, θ))).2.2 = 0 := by
    rw [← hl _ ht]
    exact Meter.dot_drift _ _ ht _
  simp only [scale, dotProduct_smul, smul_eq_mul] at hd
  exact ((mul_eq_zero.mp hd).resolve_left (pow_ne_zero 2 hne)).symm

lemma response_zero (h : Steered k W D e F) (hw : w ∈ rack Ω)
    {x : V 2} {β : Bool} (hx : rad (Toll.capP β x) = 1) :
    response W F (a, w, 0) β x =
      ideal (W.stage a 0) (blend w) (F.reading ((a, w, 0), Toll.capP β x)) := by
  simp only [response, base_metric h hw, meter,
    Toll.convert_round (W.valid_zero _) (W.m_eq _ _) hx _ (reading_tangent h hw hx), ideal]

end

lemma response_tends (β : Bool) (hk : k ≤ n) {ι : Type*} {l : Filter ι}
    {F : ι → GFamily Ω} {e : ι → ℝ → ℝ} {b : ι → ℝ}
    (hd : Spec k D) (hs : ∀ i, Steered k W D (e i) (F i))
    (ha : Tendsto b l (𝓝 a)) (he : Tendsto (fun i => e i (b i)) l (𝓝 0))
    (hw : rack Ω ∈ 𝓝 w) :
    TendsCAt k l
      (fun i z => response W (F i) (b i, z.1, 0) β z.2)
      (fun z => ideal (W.stage a 0) (blend z.1) (D (a, z.1, Toll.capP β z.2))) (w, 0) := by
  let c (z : Ω × V 2) := (z.1, Toll.capP β z.2)
  have hc : ContDiffAt ℝ k c (w, 0) :=
    contDiffAt_fst.prodMk ((cap_cd β).comp (w, 0) contDiffAt_snd)
  have ht := hc.tendsCAt.andThen
    (reading_tends hd (fun i => (hs i).reading) ha he hw (cap_unit β))
  have hn : ∀ᶠ z in 𝓝 ((w, 0) : Ω × V 2), z.1 ∈ rack Ω ∧ rad (Toll.capP β z.2) = 1 :=
    (continuousAt_fst.eventually (eventually_mem_set.mpr hw)).and
      (((continuous_snd.tendsto (w, 0)).eventually (cap_near β)).mono fun _ hz => hz.1)
  refine ((((tendsCAt_const ha).prodMk (tendsCAt_fst.post blend_cd.contDiffAt)).prodMk ht).post
    ((cd_ideal W hk).contDiffAt)).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually hn] with z hz
    simp only [c, response_zero (hs z.1) hz.1 hz.2, dir_eq hz.2]
  · exact hn.mono fun z hz => by simp only [c, dir_eq hz.2]

end

/-!
## Jet adjustment equation

To tune the exact jets, we set the Taylor coefficients of (response
minus request) to zero, solving for a matching list of reserve knobs.
This is away from the start of the homotopy. Add a damping term to
permit continuing the knob settings back through regions where they
don't affect the response.
-/

section

variable {j : ℕ}

def adjust (s : ℝ) (r : Key j) (f g : V 2 → Echo) : Key j :=
  (1-s) • r + Taylor.pack (jetSlots j) (fun x => f x - g x)

lemma adjust_add (s : ℝ) (r : Key j) {f g : V 2 → Echo}
    (h : ∀ᶠ x in 𝓝 0, f x = g x + s • unpack r x) :
    adjust s r f g = r := by
  have e : (fun x => f x - g x) =ᶠ[𝓝 0] unpack (s • r) :=
    h.mono fun x hx => by simp only [hx, add_sub_cancel_left, Taylor.unpack_smul]
  have p : Taylor.pack (jetSlots j) (fun x => f x - g x) = s • r := by
    funext i
    exact (congrFun (Taylor.coeff_congr e) i.val).trans (Taylor.coeff_unpack _ i)
  rw [adjust, p, ← add_smul, sub_add_cancel, one_smul]

lemma plus_zero (I : V 2 → Echo) : plus I (0 : Request j) = I := by
  funext x
  simp [plus, Toll.unpack_zero]

lemma tune {l r₀ : ℝ} {β : Bool} {I f : V 2 → Echo} {v : Request j} {g : Fabric}
    {r : Key j} (h : adjust 1 r f (plus I v) = 0)
    (hf : ContDiffAt ℝ j f 0) (hi : ContDiffAt ℝ j (plus I v) 0)
    (he : ∀ᶠ x in 𝓝 0, Toll.readCap (ge g) 0 r₀ β x = shrink l (f x)) :
    Tuned l r₀ β I v g := by
  simp only [adjust, sub_self, zero_smul, zero_add] at h
  have eq : EqJet j f (plus I v) 0 := by
    refine EqJet.of_coeff_eq hf hi fun s hs => ?_
    have le : (s.card : ℕ∞ω) ≤ j := Nat.cast_le.mpr hs
    rw [← sub_eq_zero, ← Taylor.coeff_sub (hf.of_le le) (hi.of_le le)]
    exact congrFun h ⟨s, Taylor.mem_through.mpr hs⟩
  have cd : ContDiff ℝ j (shrink l) :=
    (contDiff_const.mul contDiff_fst).prodMk
      ((contDiff_const.mul contDiff_snd.fst).prodMk (contDiff_snd.snd.const_smul (l^2)))
  exact (eq.post cd.contDiffAt).congr_left he

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
  {s : P → ℝ} {r : P → Key j} {f g : P × V 2 → Echo} {k : ℕ}

lemma adjust_tends {ι : Type*} {l : Filter ι} {F G : ι → P × V 2 → Echo}
    (hs : ContDiffAt ℝ (k+j : ℕ) s p) (hr : ContDiffAt ℝ (k+j : ℕ) r p)
    (hf : TendsCAt (k+j : ℕ) l F f (p, 0)) (hg : TendsCAt (k+j : ℕ) l G g (p, 0)) :
    TendsCAt k l
      (fun i z => adjust (s z) (r z) (fun x => F i (z, x)) (fun x => G i (z, x)))
      (fun z => adjust (s z) (r z) (fun x => f (z, x)) (fun x => g (z, x))) p := by
  unfold adjust
  refine (((contDiffAt_const.sub hs).smul hr).of_le
    (Nat.cast_le.mpr (Nat.le_add_right k j))).tendsCAt.add ?_
  refine TendsCAt.pi fun s => Frame.tc_coeff (hf.sub hg) _ ?_
  rw [← Nat.cast_add, Nat.cast_le]
  exact Nat.add_le_add_left (Taylor.mem_through.mp s.property) _

lemma adjust_cd
    (hs : ContDiffAt ℝ (k+j : ℕ) s p) (hr : ContDiffAt ℝ (k+j : ℕ) r p)
    (hf : ContDiffAt ℝ (k+j : ℕ) f (p, 0)) (hg : ContDiffAt ℝ (k+j : ℕ) g (p, 0)) :
    ContDiffAt ℝ k (fun z => adjust (s z) (r z) (fun x => f (z, x)) (fun x => g (z, x))) p :=
  (adjust_tends (l := (⊥ : Filter Unit)) hs hr hf.tendsCAt hg.tendsCAt).contDiffAt

end

/-!
## Canonical simple roots

Near a simple root isolated in the closed ball of radius 1/2 we use
implicit functions simultaneously for two purposes:
smoothness in all parameters, and stability in families where
uniform control extends only to derivatives in certain parameters.
So use a canonical pointwise choice.
-/

section

variable {R P : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

open Classical in
def solve (f : R → R) : R :=
  if h : ∃ r, ‖r‖ < 1/2 ∧ f r = 0 then h.choose else 0

structure Simple (f : R → R) : Prop where
  small : ‖solve f‖ < 1/2
  root : f (solve f) = 0
  unique (r) : ‖r‖ ≤ 1/2 → f r = 0 → r = solve f
  iso : (fderiv ℝ f (solve f)).IsInvertible

lemma simple_of {f : R → R} (r : R) (hs : ‖r‖ < 1/2) (he : f r = 0)
    (hu : ∀ r', ‖r'‖ ≤ 1/2 → f r' = 0 → r' = r)
    (hi : (fderiv ℝ f r).IsInvertible) : Simple f ∧ solve f = r := by
  have h : solve f = r := by
    have hex : ∃ x, ‖x‖ < 1/2 ∧ f x = 0 := ⟨r, hs, he⟩
    rw [solve, dite_eq_left hex]
    exact hu _ hex.choose_spec.1.le hex.choose_spec.2
  subst r
  exact ⟨⟨hs, he, hu, hi⟩, rfl⟩

lemma id_simple : Simple (@id R) ∧ solve (@id R) = 0 := by
  refine simple_of _ (by norm_num) rfl (fun _ _ e => e) ?_
  rw [fderiv_id]
  exact ⟨.refl ℝ R, rfl⟩

variable [ProperSpace R] [CompleteSpace P]
  {ι : Type*} {l : Filter ι} {n : ℕ∞ω} {x : P}
  {F : ι → P × R → R} {f : P × R → R}

lemma persist (hn : 1 ≤ n)
    (h : ∀ r, ‖r‖ ≤ 1/2 → TendsCAt n l F f (x, r))
    (h₀ : Simple (fun r => f (x, r))) :
    (∀ᶠ z in l ×ˢ 𝓝 x, Simple (fun r => F z.1 (z.2, r))) ∧
    Tendsto (fun z => solve (fun r => F z.1 (z.2, r))) (l ×ˢ 𝓝 x)
      (𝓝 (solve (fun r => f (x, r)))) := by
  let y := solve (fun r => f (x, r))
  have hy := h y h₀.small.le
  obtain ⟨g, g₀, hg, hg₀, he, -, hu, -⟩ := hy.exists_implicit hn h₀.root h₀.iso
  have ht : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y) := hg₀ ▸ hg.tendsto
  have hu' : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ r ∈ Metric.closedBall 0 (1/2),
      F z.1 (z.2, r) = 0 → r = g z.1 z.2 := by
    refine (isCompact_closedBall _ _).eventually_all fun r hr => ?_
    rw [mem_closedBall_zero_iff] at hr
    have hevent : ∀ᶠ z in l ×ˢ 𝓝 (x, r),
        F z.1 z.2 = 0 → z.2.2 = g z.1 z.2.1 := by
      by_cases e : f (x, r) = 0
      · rw [h₀.unique _ hr e]
        exact hu
      · exact ((h r hr).tendsto.eventually (eventually_ne_nhds e)).mono fun _ hne e => (hne e).elim
    rw [nhds_prod_eq] at hevent
    exact tendsto_prodAssoc.eventually hevent
  have hi := (hy.fderiv2 (m := 0) (by simpa using hn)).tendsto.eventually
    (ContinuousLinearEquiv.isOpen.mem_nhds h₀.iso)
  have hv : ∀ᶠ z in l ×ˢ 𝓝 x,
      Simple (fun r => F z.1 (z.2, r)) ∧ solve (fun r => F z.1 (z.2, r)) = g z.1 z.2 := by
    filter_upwards [he, hu', ht.norm.eventually (gt_mem_nhds h₀.small),
      (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds ht)).eventually hi]
      with z hz hu hs hi
    exact simple_of _ hs hz (fun r hr => hu r (mem_closedBall_zero_iff.mpr hr)) hi
  exact ⟨hv.mono fun _ h => h.1, ht.congr' (hv.mono fun _ h => h.2.symm)⟩

lemma smooth_solve (hn : 1 ≤ n)
    (h : ∀ r, ‖r‖ ≤ 1/2 → ContDiffAt ℝ n f (x, r))
    (h₀ : Simple (fun r => f (x, r))) :
    ContDiffAt ℝ n (fun p => solve (fun r => f (p, r))) x ∧
    (∀ᶠ p in 𝓝 x, Simple (fun r => f (p, r))) := by
  let g (p : P) := solve (fun r => f (p, r))
  let l := 𝓝 ()
  obtain ⟨he, ht⟩ := persist (l := l) hn (fun r hr => (h r hr).tendsCAt) h₀
  have hd : Tendsto (fun p => ((), p)) (𝓝 x) (l ×ˢ 𝓝 x) :=
    tendsto_const_nhds.prodMk tendsto_id
  refine ⟨?_, hd.eventually he⟩
  exact ((h _ h₀.small.le).tendsCAt.implicit (f := fun _ => g) (f₀ := g)
    hn h₀.iso ht (ht.comp hd) (he.mono fun _ h => h.root)
    ((hd.eventually he).mono fun _ h => h.root)).contDiffAt

lemma stable_solve (hn : 1 ≤ n)
    (h : ∀ r, ‖r‖ ≤ 1/2 → TendsCAt n l F Prod.snd (x, r)) :
    TendsCAt n l (fun i p => solve (fun r => F i (p, r))) (fun _ => 0) x ∧
    (∀ᶠ z in l ×ˢ 𝓝 x, Simple (fun r => F z.1 (z.2, r))) := by
  obtain ⟨he, ht⟩ := persist hn h id_simple.1
  change Tendsto _ _ (𝓝 (solve (@id R))) at ht
  rw [id_simple.2] at ht
  have hi : (fderiv ℝ id (0 : R)).IsInvertible := (id_simple (R := R)).2 ▸ id_simple.1.iso
  exact ⟨(h 0 (by norm_num)).implicit hn hi ht continuousAt_const
    (he.mono fun _ h => h.root) (Eventually.of_forall fun _ => rfl), he⟩

end

/-!
## Fine control construction

The extra reserve setting is implicitly tuned for each station.
Along the homotopy this keeps all of the original conclusions available.
Some reserve controls fade out near the start of the homotopy; exact
fine adjustment is achieved at `blend ≥ 0.9`.

Here we define candidates and the acceptance criteria at each primary
setting; these concern only zero amplitude. Assembly uses smooth
continuation to small amplitudes. Stability verifies the criteria
if original steering errors are sufficiently small.
-/

section

/-- Steering problem with regularity budget. -/
structure Plan where
  j : ℕ
  k : ℕ
  δ : ℝ
  ε : ℝ
  n : ℕ
  W : Stage.Show δ ε n
  D : Design
  η : ℝ → ℝ
  room : k+1+j+2 ≤ n-2
  design : Blueprint (n-2) D
  continuous : Continuous η
  pos (a : ℝ) : 0 < η a

abbrev Plan.N (Q : Plan) := Q.k+1+Q.j+2
abbrev Plan.designR (Q : Plan) := expand Q.W Q.j Q.D

/-- Coarse solution with controls. -/
structure Offer (Q : Plan) where
  F : GFamily (Deck Q.j)
  err : ℝ → ℝ
  coarse : Steered Q.N Q.W Q.designR err F

abbrev Dial (j : ℕ) := Par × Message j

variable {j : ℕ}

def home (a : ℝ) (w : V 4) : Dial j := ((a, w, 0), 0)
def plug (p : Par) (r : Reserve j) : GPar (Deck j) :=
  (p.1, (p.2.1, r), p.2.2)

def Plan.request (Q : Plan) (p : Par) (v : Message Q.j) (b : Bool) :=
  plus (target Q.W Q.D p b) (v b)

namespace Offer

variable {Q : Plan} (O : Offer Q)

def equation (z : Dial Q.j) (r : Reserve Q.j) : Reserve Q.j :=
  fun b => adjust (lamp z.1.2.1) (r b) (response Q.W O.F (plug z.1 r) b) (Q.request z.1 z.2 b)

def reserve (z : Dial Q.j) := solve (O.equation z)

def setting (z : Dial Q.j) := plug z.1 (O.reserve z)

def work : Work Q.j where
  station z := O.F.station (O.setting z)
  base := {
    station p := O.F.station (O.setting (p, 0))
    sheet p := O.F.sheet (O.setting (p, 0))
    drift := O.F.drift
    reading t := O.F.reading (O.setting (t.1, 0), t.2) }

structure Accept (a : ℝ) : Prop where
  simple : ∀ w ∈ box, Simple (O.equation (home a w))
  error : ∀ w ∈ box, ∀ θ, rad θ = 1 →
    jnorm Q.k (fun z => O.work.base.reading ((a, z.1, 0), dir z.2) -
      Q.D (a, z.1, dir z.2)) (w, θ) ≤ Q.η a

end Offer

/-! Elementary facts. -/

namespace Plan

variable (Q : Plan)

lemma specR : Spec (Q.n-2) Q.designR := expand_spec Q.W (Nat.sub_le _ _) Q.design

lemma spec : Spec Q.N Q.D := by
  refine Spec.of_le ?_ Q.room
  exact ⟨fun _ _ _ _ ht => Q.design.smooth _ _ _ ht, fun _ _ _ =>
    Eventually.of_forall fun _ _ ht => ⟨Q.design.tang _ _ _ ht, Q.design.base _ _ _ ht⟩⟩

lemma N_le : Q.N ≤ Q.n := Q.room.trans (Nat.sub_le _ _)

lemma request_cd (z : Dial Q.j) (b : Bool) :
    ContDiffAt ℝ Q.N (fun t => Q.request t.1.1 t.1.2 b t.2) (z, 0) := by
  have hd := (Q.design.smooth z.1.1 z.1.2.1 _ (cap_unit b)).of_le (Nat.cast_le.mpr Q.room)
  have hin : ContDiffAt ℝ Q.N (fun t =>
      ((t.1.1.1, t.1.1.2.1 3), Q.D (t.1.1.1, t.1.1.2.1, Toll.capP b t.2))) (z, 0) :=
    (contDiffAt_fst.fst.fst.prodMk (contDiffAt_pi.mp contDiffAt_fst.fst.snd.fst 3)).prodMk
      (hd.comp (z, 0) (contDiffAt_fst.fst.fst.prodMk
        (contDiffAt_fst.fst.snd.fst.prodMk ((cap_cd b).comp (z, 0) contDiffAt_snd))))
  have ht : ContDiffAt ℝ Q.N (fun t => target Q.W Q.D t.1.1 b t.2) (z, 0) := by
    unfold target
    have h := (cd_ideal Q.W Q.N_le).comp_contDiffAt (z, 0) hin
    simp only [Function.comp_def] at h
    exact h
  have hv : ContDiffAt ℝ Q.N (fun t => t.1.2 b) (z, (0 : V 2)) :=
    contDiffAt_pi.mp contDiffAt_fst.snd b
  exact ht.fst.prodMk
    ((ht.snd.fst.add (smooth_ev hv.fst contDiffAt_snd)).prodMk
      (ht.snd.snd.add (smooth_ev hv.snd contDiffAt_snd)))

end Plan

end

/-!
## Acceptance suffices for a solution

By the implicit function theorem, the adjustment solution
continues smoothly to small amplitudes and messages. Feed
it back into the coarse solution.
-/

section

lemma plug_cd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n j : ℕ} {p : P → Par} {r : P → Reserve j} {z : P}
    (hp : ContDiffAt ℝ n p z) (hr : ContDiffAt ℝ n r z) :
    ContDiffAt ℝ n (fun x => plug (p x) (r x)) z :=
  hp.fst.prodMk ((hp.snd.fst.prodMk hr).prodMk hp.snd.snd)

variable {Q : Plan} {O : Offer Q} {a : ℝ} {w : V 4}

lemma equation_cd (O : Offer Q) (a : ℝ) (hw : w ∈ box)
    (r : Reserve Q.j) (hr : ‖r‖ ≤ 1/2) :
    ContDiffAt ℝ (Q.k+1 : ℕ) (fun y => O.equation y.1 y.2) (home a w, r) := by
  refine contDiffAt_pi.mpr fun b => ?_
  have hc := (response_regular b O.coarse Q.N_le a (mem_of_mem_nhds (rack_near hw hr))).1
  let t := (((home a w : Dial Q.j), r), (0 : V 2))
  let m := Q.k+1+Q.j
  have le : (m : ℕ∞ω) ≤ Q.N := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hf := hc.comp t (f := fun z => (plug z.1.1.1 z.1.2, z.2))
    ((plug_cd contDiffAt_fst.fst.fst contDiffAt_fst.snd).prodMk contDiffAt_snd)
  have hg := ((Q.request_cd _ b).of_le le).comp t
    (f := fun z => (z.1.1, z.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  simp only [Function.comp_def] at hf hg
  exact adjust_cd (lamp_cd.comp_contDiffAt _ contDiffAt_fst.fst.snd.fst)
    (contDiffAt_pi.mp contDiffAt_snd b) hf hg

lemma control (h : O.Accept a) (hw : w ∈ box) :
    ContDiffAt ℝ Q.k O.setting (home a w) ∧
    (w, O.reserve (home a w)) ∈ rack (Deck Q.j) ∧
    (∀ᶠ z in 𝓝 (home a w), O.equation z (O.reserve z) = 0) := by
  obtain ⟨hs, he⟩ := smooth_solve (by simp) (equation_cd O a hw) (h.simple w hw)
  exact ⟨plug_cd contDiffAt_fst (hs.of_le (Nat.cast_le.mpr (Nat.le_succ _))),
    mem_of_mem_nhds (rack_near hw (h.simple w hw).small.le),
    he.mono fun _ hz => hz.root⟩

lemma k_le_N : Q.k ≤ Q.N := by unfold Plan.N; omega

lemma response_fiber (O : Offer Q) (a : ℝ) {d : Deck Q.j} (hd : d ∈ rack (Deck Q.j)) :
    ∀ᶠ p in 𝓝 (a, d, 0), ∀ b, ContDiffAt ℝ Q.j (response Q.W O.F p b) 0 ∧
      (∀ᶠ x in 𝓝 0, Toll.readCap (ge (O.F.station p).1) 0 (radius Q.W p) b x =
        shrink p.2.2 (response Q.W O.F p b x)) := by
  refine eventually_all.mpr fun b => ?_
  obtain ⟨hc, he⟩ := response_regular b O.coarse Q.N_le a hd
  have hc' := (hc.of_le (Nat.cast_le.mpr (Nat.le_add_left Q.j _))).eventually (by simp)
  rw [nhds_prod_eq] at hc' he
  exact (hc'.and he).curry.mono fun p hp =>
    ⟨hp.self_of_nhds.1.comp (f := fun x => (p, x)) 0 (contDiffAt_const.prodMk contDiffAt_id),
      hp.mono fun _ hx => hx.2⟩

lemma good (h : O.Accept a) (hw : w ∈ box) :
    ∀ᶠ z in 𝓝 (home a w), O.work.Good Q.k Q.W Q.D z.1 z.2 := by
  obtain ⟨hc, hr, he⟩ := control h hw
  filter_upwards [he, hc.eventually (by simp),
    hc.continuousAt.eventually (O.coarse.eventually a _ hr),
    hc.continuousAt.eventually (response_fiber O a hr)]
    with z he hc ha hf
  refine ⟨(ha.station.of_le k_le_N).comp hc, ha.exact, fun hb b => ?_⟩
  have he := congrFun he b
  rw [Offer.equation, lamp_one hb] at he
  have hi : ContDiffAt ℝ Q.j (Q.request z.1 z.2 b) 0 := by
    have le : Q.j ≤ Q.N := by unfold Plan.N; omega
    exact ((Q.request_cd z b).comp (f := fun x => (z, x)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (Nat.cast_le.mpr le)
  exact tune he (hf b).1 hi (hf b).2

lemma base_cd (h : O.Accept a) (hw : w ∈ box) :
    ContDiffAt ℝ Q.k (fun p => O.setting (p, 0)) (a, w, 0) :=
  (control h hw).1.comp (f := fun p => (p, 0)) _ (contDiffAt_id.prodMk contDiffAt_const)

lemma Offer.valid (h : ∀ a, O.Accept a) : O.work.Valid Q.k Q.W Q.D Q.η where
  base := {
    drift := O.coarse.drift.of_le (Nat.cast_le.mpr k_le_N)
    reading := {
      smooth a w hw θ ht :=
        ((O.coarse.reading.smooth a _ (control (h a) hw).2.1 _ ht).of_le
          (Nat.cast_le.mpr k_le_N)).comp (f := fun z => (O.setting (z.1, 0), z.2)) ((a, w, 0), θ)
          (((base_cd (h a) hw).comp ((a, w, 0), θ) contDiffAt_fst).prodMk contDiffAt_snd)
      exact_read a w hw := (base_cd (h a) hw).continuousAt.eventually
        (O.coarse.reading.exact_read a _ (control (h a) hw).2.1)
      error a := (h a).error }
    eventually a w hw := by
      have hc := base_cd (h a) hw
      filter_upwards [hc.eventually (by simp), hc.continuousAt.eventually
        (O.coarse.eventually a _ (control (h a) hw).2.1)] with p hp ha
      exact ⟨(ha.station.of_le k_le_N).comp (m := fun p => O.setting (p, 0)) hp,
        fun s x hx => ((ha.sheet _ _ hx).of_le (Nat.cast_le.mpr k_le_N)).comp
          (f := fun z => (O.setting (z.1, 0), z.2)) (p, s, x)
          ((hp.comp (p, s, x) contDiffAt_fst).prodMk contDiffAt_snd),
        ha.exact, ha.css, ha.base, ha.round, ha.sphere, ha.star⟩ }
  zero _ := rfl
  good a _ hw := good (h a) hw

end

/-!
## Stability at zero amplitude

Send the coarse error at a varying primary setting to zero.
The adjustment map then tends to identity on the reserve, so
implicit controls tend smoothly to zero (secondary derivatives!).
After correction, coarse readings converge to the *original*
design. This gives a primary-dependent tolerance, chosen before
steering.
-/

section

variable {Q : Plan} {ι : Type*} {l : Filter ι} {O : ι → Offer Q} {a : ι → ℝ}
  {x : ℝ} {w : V 4} (ha : Tendsto a l (𝓝 x)) (he : Tendsto (fun i => (O i).err (a i)) l (𝓝 0))

section
include ha he

lemma equation_limit (hw : w ∈ box) (r : Reserve Q.j) (hr : ‖r‖ ≤ 1/2) :
    TendsCAt (Q.k+1 : ℕ) l
      (fun i z => (O i).equation (home (a i) z.1) z.2) Prod.snd (w, r) := by
  let t := ((w, r), (0 : V 2))
  refine TendsCAt.pi fun b => ?_
  have hu := response_tends b Q.N_le (Q.specR.of_le Q.room) (fun i => (O i).coarse) ha he
    (rack_near hw hr)
  have v : TendsCAt Q.N l
      (fun i z => (home (a i) z.1.1 : Dial Q.j)) (fun z => home x z.1.1) t :=
    ((tendsCAt_const ha).prodMk (tendsCAt_fst.fst.prodMk tendsCAt_fixed)).prodMk tendsCAt_fixed
  have hv := (v.prodMk tendsCAt_snd).post (Q.request_cd _ b)
  have le : ((Q.k+1+Q.j : ℕ) : ℕ∞ω) ≤ Q.N := Nat.cast_le.mpr (Nat.le_add_right _ _)
  refine (adjust_tends (lamp_cd.comp_contDiffAt (w, r) contDiffAt_fst)
    (contDiffAt_pi.mp contDiffAt_snd b) (hu.of_le le) (hv.of_le le)).congr
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun z => ?_)
  refine adjust_add _ (z.2 b) ?_
  simp only [Plan.request, home, Pi.zero_apply, plus_zero]
  exact (cap_near b).mono fun _ hy => ideal_expand Q.W x z.1 z.2 b hy.2

lemma reserve_limit (hw : w ∈ box) :
    TendsCAt (Q.k+1 : ℕ) l (fun i z => (O i).reserve (home (a i) z)) (fun _ => 0) w ∧
    (∀ᶠ z in l ×ˢ 𝓝 w, Simple ((O z.1).equation (home (a z.1) z.2))) :=
  stable_solve (by simp) (equation_limit ha he hw)

lemma reading_limit (hw : w ∈ box) {θ : V 3} (ht : rad θ = 1) :
    TendsCAt Q.k l
      (fun i z => (O i).work.base.reading ((a i, z.1, 0), dir z.2) -
        Q.D (a i, z.1, dir z.2)) 0 (w, θ) := by
  have le : (Q.k : ℕ∞ω) ≤ Q.N := Nat.cast_le.mpr (by unfold Plan.N; omega)
  have hr := reading_tends (Q.specR.of_le Q.room) (fun i => (O i).coarse.reading)
    ha he (rack_near hw (r := 0) (by norm_num)) ht
  have hs := (reserve_limit ha he hw).1.of_le (Nat.cast_le.mpr (Nat.le_succ _))
  have hm := ((tendsCAt_fst.prodMk ((tendsCAt_fst (p := (w, θ))).andThen hs)).prodMk
    tendsCAt_snd).andThen (hr.of_le le)
  refine (hm.sub ((design_tends Q.spec ha hw ht).of_le le)).congr
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun z => ?_)
  simp only [Plan.designR, expand_zero, sub_self, Pi.zero_apply]

end

lemma compact_small {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (f : ι → P → E) {s : Set P}
    (hs : IsCompact s) (h : ∀ p ∈ s, TendsCAt k l f 0 p)
    (hx : 0 < x) (ha : Tendsto a l (𝓝 x)) :
    ∀ᶠ i in l, ∀ p ∈ s, jnorm k (f i) p ≤ a i := by
  refine hs.eventually_all fun p hp => ?_
  have hj := (h p hp).tendsto_jnorm le_rfl
  rw [jnorm_zero_fun] at hj
  exact (hj.eventually_lt (ha.comp tendsto_fst) hx).mono fun _ h => h.le

include ha he in
lemma accept : ∀ᶠ i in l, (O i).Accept (a i) := by
  have hs : ∀ᶠ i in l, ∀ w ∈ box, Simple ((O i).equation (home (a i) w)) :=
    isCompact_box.eventually_all fun _ hw => (reserve_limit ha he hw).2
  have hr := compact_small
    (fun i (z : V 4 × V 3) => (O i).work.base.reading ((a i, z.1, 0), dir z.2) -
      Q.D (a i, z.1, dir z.2)) (isCompact_box.prod (isCompact_rad_eq 1))
    (fun _ hb => reading_limit ha he hb.1 hb.2)
    (Q.pos x) ((Q.continuous.tendsto x).comp ha)
  exact (hs.and hr).mono fun _ h => ⟨h.1, fun w hw θ ht => h.2 (w, θ) ⟨hw, ht⟩⟩

lemma threshold (Q : Plan) :
    ∃ t : ℝ → ℝ, Continuous t ∧ (∀ a, 0 < t a) ∧
      ∀ O : Offer Q, O.err = t → ∀ a, O.Accept a := by
  obtain ⟨t, hc, hp, ht⟩ := tolerance (fun z : ℝ × Offer Q => z.1)
    (fun z => z.2.err z.1) (fun z => z.2.Accept z.1) (fun _ _ => accept)
  exact ⟨t, hc, hp, fun O h x => ht (x, O) (congrFun h x)⟩

end

/-! ## Theorem -/

public theorem steer [Steer.API] (j k : ℕ) : ∀ᶠ n in atTop, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ {δ : ℝ}
    (W : Stage.Show δ ε n), Excellent W →
    ∀ {D : Design}, Blueprint (n-2) D →
    ∀ {η : ℝ → ℝ}, Continuous η → (∀ a, 0 < η a) →
    ∃ F : Work j, F.Valid k W D η := by
  filter_upwards [Steer.API.steer (k+1+j+2), eventually_ge_atTop (k+1+j+2+2)]
    with n hn hroom
  obtain ⟨ε₀, hp, hs⟩ := hn
  refine ⟨ε₀, hp, ?_⟩
  intro ε he δ W hw D hd η hc hη
  let Q : Plan := ⟨j, k, δ, ε, n, W, D, η, by omega, hd, hc, hη⟩
  obtain ⟨t, tc, tp, ht⟩ := threshold Q
  obtain ⟨F, hF⟩ := hs ε he W hw Q.specR tc tp
  let O : Offer Q := ⟨F, t, hF⟩
  exact ⟨O.work, O.valid (ht O rfl)⟩

end Finger

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
