module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.OscSpec
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NCCoord
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.NC
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Attitude
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.GeographicPrimitive
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
open Set Filter Triple Geographic Symp NC
open scoped Topology Real FastNormed FastBox FastCoord

namespace FastExterior
/-- `Center 3` is a product; use the same performance shortcut here. -/
scoped instance : FastBox (Center 3) :=
  inferInstanceAs (FastBox (Pair × Pair))
-- Cache Coord on some larger products involving these angular variables.
scoped instance (priority := 1002) : Coord Z := inferInstance
scoped instance (priority := 1002) : Coord (Peel.Ext Z) := inferInstance
end FastExterior

open scoped FastExterior

namespace Outer

variable {d : ℕ}

/-- A spatial canonical pair. -/
abbrev Pair (d : ℕ) := V d × V d

/-- `p=(k, σ, ν)`. -/
abbrev Param (d : ℕ) := ℝ × ℝ × V d

def site (p : Param d) (x : V d) : V d :=
  p.2.2 + p.2.1 • x

def dom (p : Param d) : Set (Pair d) := {z | site p z.1 ≠ 0}

def vec (p : Param d) (z : Pair d) : Pair d :=
  (z.2, p.2.1 ^ 2 • Kepler.force p.1 (site p z.1))

lemma isOpen_dom : IsOpen {u : Param d × Pair d | u.2 ∈ dom u.1} :=
  isOpen_ne_fun (by unfold site; fun_prop) continuous_const

lemma nc_vec {p : Param d} {z : Pair d} (hz : z ∈ dom p) :
    NCAt (fun u => vec u.1 u.2) (p, z) := by
  have hu := NCAt.id (x := (p, z))
  have hs := hu.fst.snd.snd.add (hu.fst.snd.fst.smul hu.snd.fst)
  have hf := Kepler.ncAt_force hu.fst.fst hs hz
  exact hu.snd.snd.pair ((hu.fst.snd.fst.pow 2).smul hf)

/-- Exterior flow in displacement variables. -/
def vf (p : Param d) : VF (Pair d) where
  dom := dom p
  vec := vec p
  isOpen := isOpen_dom.preimage (continuous_const.prodMk continuous_id)
  contDiff z hz :=
    ((nc_vec hz).analyticAt.contDiffAt.comp z
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- Ordinary Kepler field. -/
def grav (k : ℝ) : VF (Pair d) := vf (k, 1, 0)

lemma grav_mem {k : ℝ} {z : Pair d} : z ∈ (grav k).dom ↔ z.1 ≠ 0 := by
  change (0 : V d) + (1 : ℝ) • z.1 ≠ 0 ↔ _
  rw [one_smul, zero_add]

lemma grav_vec (k : ℝ) (z : Pair d) : (grav k).vec z = Kepler.vec k z := by
  change (z.2, (1 : ℝ) ^ 2 • Kepler.force k (0 + (1 : ℝ) • z.1)) = _
  rw [one_smul, zero_add, one_pow, one_smul]
  rfl

private lemma flow_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : VF E)
    (p v : E) (hm : ∀ s : ℝ, s • v + p ∈ X.dom) (hv : ∀ s : ℝ, X.vec (s • v + p) = v)
    (t : ℝ) : t ∈ X.times p ∧ X.flow t p = t • v + p := by
  have hs : X.SolvesOn (fun t => t • v + p) (uIcc 0 t) := by
    refine ⟨fun _ _ => hm _, fun s _ => ?_⟩
    rw [hv]
    have hd : HasDerivAt (fun t : ℝ => t • v) v s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const v
    exact (hd.add_const p).hasDerivWithinAt
  exact hs.flow_end (by rw [zero_smul, zero_add])

lemma flow_at_zero (k : ℝ) {ν : V d} (hν : ν ≠ 0) (v : V d) (t : ℝ) :
    t ∈ (vf (k, 0, ν)).times (0, v) ∧ (vf (k, 0, ν)).flow t (0, v) = (t • v, v) := by
  have he (s : ℝ) : s • (v, (0 : V d)) + ((0 : V d), v) = (s • v, v) :=
    Prod.ext (add_zero _) ((congrArg (· + v) (smul_zero s)).trans (zero_add _))
  rw [← he]
  refine flow_line _ _ _ (fun s => ?_) (fun s => ?_) t
  · rw [he]
    change ν + (0 : ℝ) • _ ≠ 0
    rwa [zero_smul, add_zero]
  · rw [he]
    change (v, (0 : ℝ) ^ 2 • _) = _
    rw [sq, zero_mul, zero_smul]

private lemma force_scale {σ : ℝ} (hσ : 0 < σ) (k : ℝ) (x : V d) :
    σ ^ 2 • Kepler.force k (σ • x) = Kepler.force k x := by
  rw [Kepler.force, Kepler.force, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow, smul_smul,
    smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_inv]
  calc
    _ = (σ ^ 3 * (σ ^ 3)⁻¹) * (-k * (‖x‖ ^ 3)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hσ.ne'), one_mul, div_eq_mul_inv]

lemma bridge {k σ t : ℝ} (hσ : 0 < σ) {ν v : V d}
    (ht : t ∈ (vf (k, σ, ν)).times (0, v)) :
    t ∈ (grav k).times (σ⁻¹ • ν, v) ∧
    (grav k).flow t (σ⁻¹ • ν, v) =
      (σ⁻¹ • ν, (0 : V d)) + (vf (k, σ, ν)).flow t (0, v) := by
  let f : Pair d → Pair d := fun z => (σ⁻¹ • ν, (0 : V d)) + z
  have ht0 : f (0, v) = (σ⁻¹ • ν, v) := Prod.ext (add_zero _) (zero_add _)
  have hs (z : Pair d) : site (k, σ, ν) z.1 = σ • (f z).1 := by
    change ν + σ • z.1 = σ • (σ⁻¹ • ν + z.1)
    rw [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hm : MapsTo f (vf (k, σ, ν)).dom (grav k).dom := by
    intro z hz
    rw [grav_mem]
    intro he
    apply hz
    rw [hs z, he, smul_zero]
  have hc (z) : fderiv ℝ f z (vec (k, σ, ν) z) = (1 : ℝ) • (grav k).vec (f z) := by
    rw [fderiv_const_add, fderiv_fun_id, one_smul, grav_vec]
    change (z.2, σ ^ 2 • Kepler.force k (site (k, σ, ν) z.1)) =
      (0 + z.2, Kepler.force k (f z).1)
    rw [zero_add, hs z, force_scale hσ]
  simpa only [one_mul, ht0] using
    (vf (k, σ, ν)).flow_map_diff (grav k) 1 hm (fun _ _ => by unfold f; fun_prop)
      (fun z _ => hc z) ht

/-! ### Global symmetries

We can state these for the totalized flow as well. This is convenient
when doing an implicit solve that may itself involve function values
outside the range of interest. -/

private lemma flow_map_aux {k σ t : ℝ} {ν : V d} {z : Pair d}
    (i : V d →L[ℝ] V d) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (ht : t ∈ (vf (k, σ, ν)).times z) :
    t ∈ (vf (k, σ, i ν)).times (i.prodMap i z) ∧
    (vf (k, σ, i ν)).flow t (i.prodMap i z) = i.prodMap i ((vf (k, σ, ν)).flow t z) := by
  have hs (x) : site (k, σ, i ν) (i x) = i (site (k, σ, ν) x) := by
    rw [site, site, map_add, map_smul]
  have hm : MapsTo (i.prodMap i) (dom (k, σ, ν)) (dom (k, σ, i ν)) := by
    intro y hy
    change site (k, σ, i ν) (i y.1) ≠ 0
    rwa [hs, ← norm_ne_zero_iff, hi, norm_ne_zero_iff]
  have hv (y) : i.prodMap i (vec (k, σ, ν) y) = (1 : ℝ) • vec (k, σ, i ν) (i.prodMap i y) := by
    rw [one_smul]
    refine Prod.ext rfl ?_
    change i (σ ^ 2 • Kepler.force k _) = σ ^ 2 • Kepler.force k (site _ (i y.1))
    rw [hs, Kepler.force, Kepler.force, hi, map_smul, map_smul]
  simpa only [one_mul] using (vf (k, σ, ν)).flow_map (vf (k, σ, i ν)) 1 (i.prodMap i) hm
    (fun y _ => hv y) ht

lemma flow_map (i : V d →L[ℝ] V d) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (k σ t : ℝ) (ν : V d) (z : Pair d) :
    (vf (k, σ, i ν)).flow t (i.prodMap i z) = i.prodMap i ((vf (k, σ, ν)).flow t z) := by
  by_cases ht : t ∈ (vf (k, σ, ν)).times z
  · exact (flow_map_aux i hi ht).2
  have hn : t ∉ (vf (k, σ, i ν)).times (i.prodMap i z) := by
    intro ht'
    let e := LinearIsometry.toLinearIsometryEquiv ⟨i.toLinearMap, hi⟩ rfl
    let j := e.symm.toLinearIsometry.toContinuousLinearMap
    have hj (x) : j (i x) = x := e.symm_apply_apply x
    have hjz : j.prodMap j (i.prodMap i z) = z := Prod.ext (hj _) (hj _)
    have ht'' := (flow_map_aux j e.symm.norm_map ht').1
    rw [hj, hjz] at ht''
    exact ht ht''
  rw [VF.flow_of_notMem _ hn, VF.flow_of_notMem _ ht]

lemma flow_rev (p : Param d) (t : ℝ) (z : Pair d) :
    (vf p).flow (-t) (z.1, -z.2) =
      (((vf p).flow t z).1, -((vf p).flow t z).2) := by
  let C : Pair d →L[ℝ] Pair d := ContinuousLinearMap.prodMap (.id _ _) (-.id _ _)
  have hm : MapsTo C (dom p) (dom p) := fun _ hx => hx
  have hv (x) : C (vec p x) = (-1 : ℝ) • vec p (C x) := by
    rw [neg_one_smul]
    exact Prod.ext (neg_neg x.2).symm rfl
  have h {t : ℝ} {z} (ht : t ∈ (vf p).times z) :
      -t ∈ (vf p).times (C z) ∧ (vf p).flow (-t) (C z) = C ((vf p).flow t z) := by
    simpa only [neg_one_mul] using (vf p).flow_map (vf p) (-1) C hm (fun x _ => hv x) ht
  change (vf p).flow (-t) (C z) = C _
  by_cases ht : t ∈ (vf p).times z
  · exact (h ht).2
  have hn : -t ∉ (vf p).times (C z) := by
    intro ht'
    have hC : C (C z) = z := Prod.ext rfl (neg_neg _)
    exact ht (by simpa only [hC, neg_neg] using (h ht').1)
  rw [VF.flow_of_notMem _ hn, VF.flow_of_notMem _ ht]

lemma wedge_flow (k t : ℝ) (z : Pair d) :
    wedge ((grav k).flow t z).1 ((grav k).flow t z).2 = wedge z.1 z.2 := by
  have hd (x : Pair d) := wedge.isBoundedBilinearMap.hasFDerivAt x
  refine (grav k).eq_of_first_integral (fun x _ => (hd x).differentiableAt) ?_ t z
  intro x _
  rw [(hd x).fderiv, grav_vec]
  change wedge x.1 (Kepler.force k x.1) + wedge x.2 x.2 = 0
  rw [wedge_self, add_zero, Kepler.force, map_smul, wedge_self, smul_zero]

end Outer

/-!
## Raw and compact coordinates

* `Raw`: the symplectic coordinates (before regraphing).
* `X` (defined in `OscSpec`): peel coordinates (no r) with parameters.
* `Core`: variables needed for the normalized Hamiltonian, using
  inverse radius σ, and c = cos θ, d = sin θ. Useful for compactness.
  The formulas give an extension at σ = 0 and we even use them off-circle.
* `Shape`: omit σ, c, d (in particular, here not the "shape" of a binary).
  `Pose`: omit σ, thus shape with phase pair c, d.
-/

/-- Symplectic coordinates `((r, p), (((θ, L), z), (t, b)))`. -/
abbrev Raw := Pair × Peel.Ext Z

/-- Non-phase parameters and coordinates `(m, p, L, z, b)`. -/
abbrev Shape := M × ℝ × ℝ × Z × ℝ

abbrev Pose := Shape × Pair
abbrev Core := ℝ × Pose

def raw (r : ℝ) (x : X) : Raw := ((r, x.p), x.2)

def shape (x : X) : Shape := (x.m, x.p, x.L, x.z, x.h)

def trig (θ : ℝ) : Pair := (Real.cos θ, Real.sin θ)

def pose (x : X) : Pose := (shape x, trig x.θ)

def core (σ : ℝ) (x : X) : Core := (σ, pose x)

namespace Raw

abbrev r (y : Raw) := y.1.1
abbrev p (y : Raw) := y.1.2
abbrev θ (y : Raw) := y.2.1.1.1
abbrev L (y : Raw) := y.2.1.1.2
abbrev z (y : Raw) := y.2.1.2
abbrev t (y : Raw) := y.2.2.1
abbrev b (y : Raw) := y.2.2.2

def form : Bil Raw := prodForm (canon ℝ) (Peel.extForm Osc.form)

def toPoint (m : M) (y : Raw) : X := ((m, y.p), y.2)
def toCore (m : M) (y : Raw) := core y.r⁻¹ (y.toPoint m)

end Raw

namespace Core

abbrev σ (u : Core) := u.1
abbrev m (u : Core) := u.2.1.1
abbrev p (u : Core) := u.2.1.2.1
abbrev L (u : Core) := u.2.1.2.2.1
abbrev z (u : Core) := u.2.1.2.2.2.1
abbrev b (u : Core) := u.2.1.2.2.2.2
abbrev c (u : Core) := u.2.2.1
abbrev d (u : Core) := u.2.2.2

def r (u : Core) := u.σ⁻¹
def ν (u : Core) := (Osc.rays u.z).1.1
def lam (u : Core) := (Osc.rays u.z).1.2
def g (u : Core) := (Osc.rays u.z).2.1
def l (u : Core) := (Osc.rays u.z).2.2

def mapZ (u : Core) (f : Z → Z) : Core :=
  (u.σ, (u.m, u.p, u.L, f u.z, u.b), u.c, u.d)

def atL (u : Core) (L : ℝ) : Core :=
  (u.σ, (u.m, u.p, L, u.z, u.b), u.c, u.d)

/-! ### Hamiltonian and decoder expressions

Physical descriptions apply on the appropriate domain (on circle, etc.),
with σ positive; see `Raw.Good` and `Physical`.
-/

variable (s : Split) (u : Core)

def k := s.k u.m
def κ := s.kappa u.m

def D := u.p ^ 2 / 2 + ((pole s).e u.m u.L + u.b)

def centrifugal := ‖u.lam‖ ^ 2 / 2

/-- Outer energy plus b. -/
def A := u.p ^ 2 / 2 + u.b - u.κ s * u.σ + u.σ ^ 2 * u.centrifugal

/-- Velocity scale of the binary. -/
def a := √(2 * u.A s)

def delta := Kepler.oscDelta u.L u.l

/-- Binary position. -/
def q := (u.a s)⁻¹ • ((u.L * u.c + u.delta) • u.g + u.d • u.l)

/-- Binary radius. -/
def rho := (u.L + u.delta * u.c) / u.a s

/-- Negative of the binary dilation moment divided by a². -/
def tau := u.delta * u.d / (u.a s) ^ 2

def outerVF := Outer.vf (u.κ s, u.σ, u.ν)

def vel := u.p • u.ν + u.σ • u.lam

/-- Outer correction: displacement, final velocity. -/
def corr := (u.outerVF s).flow (u.tau s) (0, u.vel)

def scaled := u.ν + u.σ • (u.corr s).1

/-- Actual outer physical state (σ > 0). -/
def outer : Outer.Pair 3 := (u.r • u.ν, (0 : V 3)) + u.corr s

/-- Cubic coefficient in the tidal Hamiltonian. -/
def tide := -s.outerRem u.m u.σ (u.scaled s, u.q s)

/-- Normalization factor. -/
def factor := (u.a s + u.k s / u.L) / (2 * u.L)

def F := u.centrifugal + u.σ * (u.factor s * u.rho s * u.tide s)

/-- Normalized constraint. -/
def K := u.D s - u.κ s * u.σ + u.σ ^ 2 * u.F s

end Core

def LatitudeOK (z : Z) : Prop := |z.1.2.1| < Real.pi / 2

namespace Core

variable (s : Split)

/-- Domain for elementary formulas. -/
structure Valid (u : Core) : Prop where
  mass : u.m.Pos
  lat : LatitudeOK u.z
  momentum : ‖u.l‖ < u.L
  pos : 0 < u.A s
  time : u.tau s ∈ (u.outerVF s).times (0, u.vel)
  scaled : u.scaled s ≠ 0
  dom : (u.scaled s, u.q s) ∈ s.outerDom u.m u.σ

def sep (u : Core) (t : Split) :=
  ‖(s.changeQ t u.m (u.scaled s, u.σ • u.q s)).2‖

def ds (u : Core) := deriv (fun σ => K s (σ, u.2)) u.σ
def dL (u : Core) := deriv (fun L => K s (u.atL L)) u.L

/-- Additional open conditions for the regime of interest. -/
structure Nice (u : Core) : Prop extends Valid s u where
  far : u.σ < ‖u.scaled s‖
  other : ∀ t, t ≠ s → u.σ < u.sep s t
  ds_neg : u.ds s < 0
  dL_pos : 0 < u.dL s

end Core

namespace Raw

variable (s : Split) (m : M) (y : Raw)

/-- Normalized Hamiltonian in raw coordinates. -/
def K := (y.toCore m).K s

def osc := Kepler.osc y.θ y.L (Osc.rays y.z).2.1 (Osc.rays y.z).2.2

def binary := y.osc.dilate ((y.toCore m).a s)

def outer := (y.toCore m).outer s

/-- Outer part only, re-encoded in the default split; input for joining
with the regularized oscillator state. -/
def vacant : Pt 3 :=
  s.change .A m (((y.outer s m).1, 0), ((y.outer s m).2, 0))

/-- Ordinary decoded state (at positive binary radius), in split s. -/
def state : Pt 3 :=
  (((y.outer s m).1, (y.binary s m).q), ((y.outer s m).2, (y.binary s m).p))

/-- Decoded regularized state, in the default split. -/
def decode : RPt 3 :=
  (sys m 3).join s (y.vacant s m) (y.binary s m)

/-- Physical time. -/
def clock := y.t + (y.toCore m).tau s

def field := ham (fun _ => form) (K s m) y

structure Good (y : Raw) : Prop where
  pos : 0 < y.r
  nice : (y.toCore m).Nice s

end Raw

/-!
### Normalization identity

This algebra is shared by the real-coordinate and compactified interpretations.
-/

namespace Core

variable {s : Split} {u : Core}

lemma Valid.L_pos (hu : u.Valid s) : 0 < u.L := (norm_nonneg _).trans_lt hu.momentum

lemma Valid.a_pos (hu : u.Valid s) : 0 < u.a s :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) hu.pos)

lemma Valid.a_sq (hu : u.Valid s) : (u.a s) ^ 2 = 2 * u.A s :=
  Real.sq_sqrt (mul_nonneg (by norm_num) hu.pos.le)

private lemma normalizer_cancel (v k L : ℝ) (h : L ≠ 0) :
    (v + k / L) / (2 * L) * (v * L - k) = v ^ 2 / 2 - k ^ 2 / (2 * L ^ 2) := by
  field_simp
  ring

lemma Valid.K_eq (hu : u.Valid s) :
    u.K s = u.factor s * (u.a s * u.L - u.k s + u.rho s * (u.σ ^ 3 * u.tide s)) := by
  have hc : u.factor s * (u.a s * u.L - u.k s) =
      u.A s + (pole s).e u.m u.L := by
    rw [factor, normalizer_cancel _ _ _ hu.L_pos.ne', hu.a_sq]
    change _ = u.A s + -(u.k s) ^ 2 / (2 * u.L ^ 2)
    ring
  rw [mul_add, hc]
  unfold K D F A
  ring

end Core

lemma isOpen_lat : IsOpen {z | LatitudeOK z} :=
  isOpen_lt continuous_fst.snd.fst.abs continuous_const

lemma lat_zero : LatitudeOK 0 := by
  change |(0 : ℝ)| < _
  rw [abs_zero]
  exact half_pos Real.pi_pos

lemma isSymp_form : IsSymp form :=
  (isSymp_centerForm 3).prodForm (isSymp_centerForm 3)

lemma rev_involutive : Function.Involutive rev := by
  intro z
  have hc (x : Center 3) : Center.rev 3 (Center.rev 3 x) = x :=
    Prod.ext (Prod.ext rfl (neg_neg _)) (Prod.ext rfl (neg_neg _))
  exact Prod.ext (hc _) (hc _)

lemma form_rev (x y : Z) : form (rev x) (rev y) = -form x y := by
  have h := Center.preserves_rev (.inr rfl)
  rw [form, prodForm_apply, prodForm_apply, neg_add]
  exact congrArg₂ (· + ·) (h x.1 y.1) (h x.2 y.2)

lemma form_equator (x y : Z) : form (equator x) (equator y) = form x y := by
  have h := Center.preserves_equator (.inr rfl)
  exact h.prodMap h x y

lemma form_meridian (x y : Z) : form (meridian x) (meridian y) = form x y := by
  have h := Center.preserves_meridian (.inr rfl)
  exact h.prodMap h x y

lemma eq_zero_of_fixed {z : Z} (he : equator z = z) (hm : meridian z = z) : z = 0 := by
  have h : -z = z := show meridian (equator z) = z by rw [he, hm]
  have hz : (2 : ℝ) • z = 0 := (two_smul ℝ z).trans (neg_eq_iff_add_eq_zero.mp h)
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

/-! ### Rays -/

lemma rays_valid (z : Z) : IsRays (rays z) := isRays_full (.inr rfl) ..

lemma totalJ_rays (z : Z) : totalJ (rays z) = mom z := totalJ_full (.inr rfl) ..

lemma rays_yaw (z : Z) (a : ℝ) : rays (yaw a z) = mapRays (azimuth 3 a) (rays z) := by
  rw [rays, yaw, add_comm, Prod.snd_add, zero_add]
  exact full_shift (.inr rfl) a z.1 z.2

lemma rays_rev (z : Z) : rays (rev z) = revRays 3 (rays z) :=
  full_rev (.inr rfl) z.1 z.2

lemma rays_equator (z : Z) : rays (equator z) = mapRays (flipAxis 3 2) (rays z) :=
  full_equator (.inr rfl) z.1 z.2

lemma rays_meridian (z : Z) : rays (meridian z) = mapRays (flipAxis 3 1) (rays z) :=
  full_meridian (.inr rfl) z.1 z.2

lemma rays_zero : rays 0 = ((axis 3 0, 0), (axis 3 0, 0)) := by
  have he := congrArg (fun x => x.1.2) (rays_rev 0)
  rw [map_zero] at he
  have he' : (2 : ℝ) • (rays 0).1.2 = 0 :=
    (two_smul ..).trans (eq_neg_iff_add_eq_zero.mp he)
  refine Prod.ext (Prod.ext ?_ ((smul_eq_zero.mp he').resolve_left two_ne_zero)) ?_
  · rw [rays, full_fst, Prod.fst_zero, attFrame_zero]
    rfl
  · rw [rays, full_snd, Prod.fst_zero, Prod.snd_zero, attFrame_zero, stereo_zero]
    rfl

private lemma full_component {F : Z → ℝ} (hF : F ∈ integrals) :
    ∃ a : Biv 3, ‖a‖ = 1 ∧ fullHamilton a = F := by
  obtain ⟨i, rfl⟩ := hF
  refine ⟨EuclideanSpace.single i 1, by rw [PiLp.norm_single, norm_one], ?_⟩
  funext z
  rw [fullHamilton, EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

namespace LatitudeOK
variable {z : Z} (hz : LatitudeOK z)
include hz

lemma preserves :
    Preserves form (prodForm (canon _) (canon _)) (fderiv ℝ rays z) :=
  preserves_full (.inr rfl) hz

lemma nc_rays : NCAt rays z :=
  NCAt.Geographic_full NCAt.id.fst NCAt.id.snd (FullOK.cos_pos (s := z.1) hz).ne'

lemma analytic_integral {F : Z → ℝ} (hF : F ∈ integrals) : AnalyticAt ℝ F z := by
  obtain ⟨a, -, rfl⟩ := full_component hF
  exact analyticAt_fullHamilton (p := z) hz a

lemma rotate_integral {F : Z → ℝ} (hF : F ∈ integrals) :
    ∃ c : ℝ → Z, c 0 = z ∧ HasDerivAt c (ham (fun _ => form) F z) 0 ∧
      ∀ᶠ t in 𝓝 0, ∃ R : V 3 →L[ℝ] V 3,
        (∀ x, ‖R x‖ = ‖x‖) ∧ rays (c t) = mapRays R (rays z) := by
  obtain ⟨a, ha, rfl⟩ := full_component hF
  obtain ⟨c, hc, h⟩ := exists_full_curve (.inr rfl) (p := z) hz ha
  exact ⟨c, hc, hc ▸ h.self_of_nhds.2, h.mono fun t ht =>
    ⟨turn a t, (isRot_turn (.inr rfl) ha t).norm_map, ht.1⟩⟩

end LatitudeOK
end OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
