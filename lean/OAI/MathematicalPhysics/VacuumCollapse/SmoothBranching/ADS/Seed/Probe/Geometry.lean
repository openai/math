module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe.Extraction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Geometry of the probe carriers

On the kinematic patch, use the port metric and Cartan fields.
Here we verify the Engine hypotheses from the actual background,
produce a `Fitted` polarization, and prove the probe packet contract.

* `Site` is a point in the kinematic coordinate range.
* `Point` is a point in the full patch with background solution.
* At a `Point`, `leg` reads port tangents internally. The metric is
  `mu²` times the rectangle metric. `factor` is their scaled optical
  coefficient, so the internal dual ray `beam` has radial speed
  `1/factor` in port coordinates. Resolve it as `rayInt`.
* Besides checking the phase is null, check latitude has spacelike
  gradient via null orthogonality.
* For calibration we need that at scri the pairing of the scale tractor's
  middle with `beam` is `mu/factor`. We can then calculate the band
  response to any TT polarization given as a difference of squares
  from the transverse screen (`display_light`).
* `ears`: explicit even trace-free pattern smooth and nonvanishing
  along the equator. Use through the patch to prescribe initial data.
* At the end all that remains is to invoke the abstract transport,
  extraction and saturation results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily RealArith VRing

open _root_.Filter _root_.Set CEFE Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE.Wave
open scoped FastTopo

local notation "X" => V 4

open _root_.Matrix

variable {D : Deck} {b : Pattern} {x : X}

def mu (D : Deck) (x : X) := D.factor x * R x
def dockD (D : Deck) (x : X) := fderiv ℝ D.dock (D.port x)
def leg (D : Deck) (b : Pattern) (x a : X) := (b.W x).cof *ᵥ dockD D x a

namespace Site
variable (h : Site D b x)
include h

lemma mu_pos : 0 < mu D x := mul_pos (h.geo.factor_pos _) h.radius

lemma cd_mu : Smooth (mu D) x := h.geo.cd_factor.contDiffAt.mul h.cd_radius

lemma cd_dockD : Smooth (dockD D) x :=
  (h.chart.cd_inv.fderiv_right (by simp)).comp x h.chart.cd

lemma cd_radial : Smooth radial x := contDiffAt_const.tx h.cd_angle

lemma dleft (a : X) : dockD D x (fderiv ℝ D.port x a) = a := by
  have e := h.chart.left.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (h.chart.cd_inv.differentiableAt (by decide))
    (h.chart.cd.differentiableAt (by decide)), fderiv_id] at e
  exact DFunLike.congr_fun e a

lemma dright (a : X) : fderiv ℝ D.port x (dockD D x a) = a := by
  have e := h.chart.right.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ _ (h.chart.cd_inv.differentiableAt (by decide)), fderiv_id, h.chart.eq] at e
  · exact DFunLike.congr_fun e a
  rw [h.chart.eq]; exact h.chart.cd.differentiableAt (by decide)

lemma du (a : X) : fderiv ℝ D.ret x (dockD D x a) = a 0 := by
  have e := h.dright a
  change fderiv ℝ (fun x => D.port x 0) x _ = _
  rw [fderiv_apply (h.chart.cd.differentiableAt (by decide)), ContinuousLinearMap.comp_apply, e]
  rfl

lemma rp : 0 < R (D.port x) := by
  have e := h.geo.port_v h.domain
  change R (D.port x)-1 = _ at e
  rarith [e, depths_pos h.depth]

lemma dz (a : X) :
    fderiv ℝ latitude x (dockD D x a) =
      (R (D.port x))⁻¹ * (sp a 2 - (angle x ⬝ᵥ sp a) * angle x 2) := by
  have e : angle =ᶠ[𝓝 x] dir ∘ ((spCLM 3) ∘ D.port) :=
    h.near.mono fun _ h => h.angle_port.symm
  have n := rad_pos_iff.mp h.rp
  have k : DifferentiableAt ℝ dir ((spCLM 3) (D.port x)) :=
    (contDiffAt_dir (k := 1) n).differentiableAt (by decide)
  have d := h.chart.cd.differentiableAt (by decide)
  rw [show latitude = (fun x => angle x 2) from rfl, fderiv_apply h.cd_angle.diff, e.fderiv_eq,
    fderiv_comp x k ((spCLM 3).differentiableAt.comp x d),
    fderiv_comp x (spCLM 3).differentiableAt d,
    (spCLM 3).fderiv]
  simp only [ContinuousLinearMap.comp_apply, h.dright]
  change fderiv ℝ dir (sp (D.port x)) (sp a) 2 = _
  rw [fderiv_dir n, ← angle, h.angle_port]
  rfl

lemma along_z : fderiv ℝ latitude x (vector D x) = 0 := by
  change fderiv ℝ latitude x (dockD D x (radial x)) = 0
  rw [h.dz, radial, sp_tx, rad_eq_one.mp h.unit, one_mul, sub_self, mul_zero]

end Site

lemma mulvec_cd {f : X → Mat 4 4} {g : X → X} (hf : Smooth f x) (hg : Smooth g x) :
    Smooth (fun y => f y *ᵥ g y) x := by
  unfold Smooth at *
  poly_fam <;> assumption

namespace Point
variable (h : Point D b x)
include h

lemma smooth : Smooth b.W x := h.region.solves.cd

lemma det : (b.W x).cof.det ≠ 0 := h.region.solves.thread.det

lemma cd_leg {a : X → X} (ha : Smooth a x) :
    Smooth (fun y => leg D b y (a y)) x :=
  mulvec_cd h.smooth.cof (h.cd_dockD.clm_apply ha)

lemma leg_pair (v w : X) :
    mdot (leg D b x v) (leg D b x w) =
      mu D x ^ 2 * bil (b.rect (D.port x)) v w := by
  rw [leg, leg, mdot_eq_bil, ← bil_pull]
  change bil (b.W x).metric _ _ = _
  rw [h.region.made.metric]
  change bil (mu D x ^ 2 • pull _ (jacmat D.port x)) _ _ = _
  rw [bil, smul_mulVec, dotProduct_smul, ← bil, bil_pull, jacmat_mulVec, jacmat_mulVec, h.dright, h.dright]
  rfl

end Point

lemma m_flip (v w : X) : mdot v w = mdot w v := by vring

lemma m_smul (v w : X) (r : ℝ) : mdot v (r • w) = r * mdot v w := by vring

lemma m_zero (v : X) : mdot v 0 = 0 := by vring

def timeUnit : X := tx 1 0

def factor (D : Deck) (b : Pattern) (x : X) :=
  mdot (leg D b x timeUnit) (leg D b x (radial x))

lemma mdot_cd {v w : X → X} (hv : Smooth v x) (hw : Smooth w x) :
    Smooth (fun x => mdot (v x) (w x)) x := by
  unfold Smooth at *
  poly_fam <;> assumption

def beam (D : Deck) (b : Pattern) (x : X) :=
  (factor D b x)⁻¹ • leg D b x (radial x)

namespace Point
variable (h : Point D b x)
include h

lemma factor_eq {a} (g : b.rect (D.port x) *ᵥ radial x = tx a 0) (v : X) :
    mdot (leg D b x v) (leg D b x (radial x)) =
      (mu D x ^ 2 * a) * v 0 := by
  have e : v ⬝ᵥ tx a 0 = a * v 0 := by vring
  rw [h.leg_pair, bil, g, e, mul_assoc]

lemma factor_prop :
    0 < factor D b x ∧ ∀ v,
      mdot (leg D b x v) (leg D b x (radial x)) = factor D b x * v 0 := by
  obtain ⟨a, p, g⟩ := h.wake.radial h.harbor
  rw [← angle, h.angle_port, ← radial] at g
  rw [factor, h.factor_eq g timeUnit, timeUnit, tx_zero, mul_one]
  exact ⟨mul_pos (sq_pos_of_pos h.mu_pos) p, h.factor_eq g⟩

lemma nz_factor : factor D b x ≠ 0 := h.factor_prop.1.ne'

lemma cd_factor : Smooth (factor D b) x :=
  mdot_cd (h.cd_leg contDiffAt_const) (h.cd_leg h.cd_radial)

lemma cd_beam : Smooth (beam D b) x :=
  (h.cd_factor.inv h.nz_factor).smul (h.cd_leg h.cd_radial)

lemma dual (v : X) : mdot (leg D b x v) (beam D b x) = v 0 := by
  rw [beam, m_smul, h.factor_prop.2, inv_mul_cancel_left₀ h.nz_factor]

lemma nonzero : beam D b x ≠ 0 := by
  intro e
  have g := h.dual timeUnit
  rw [e, m_zero, timeUnit, tx_zero] at g
  exact zero_ne_one g

lemma square : mdot (beam D b x) (beam D b x) = 0 := by
  calc
    _ = mdot (beam D b x) ((factor D b x)⁻¹ • leg D b x (radial x)) := rfl
    _ = 0 := by rw [m_smul, m_flip, h.dual, radial, tx_zero, mul_zero]

end Point

lemma null_zero (v : X) (p : mdot v v = 0) (z : v 0 = 0) : v = 0 := by
  have e : rad v ^ 2 = 0 := by
    rw [rad_sq, show v ⬝ᵥ v = mdot v v + 2 * v 0 ^ 2 by vring, p, z]
    ring
  exact rad_eq_zero.mp (sq_eq_zero_iff.mp e)

lemma null_parallel {v w : X} (p : mdot v v = 0) (q : mdot w w = 0)
    (s : mdot v w = 0) (n : w 0 ≠ 0) :
    ∃ r : ℝ, v = r • w := by
  let r := v 0 / w 0
  have a (t : ℝ) : mdot (v-t • w) (v-t • w) =
      mdot v v + t^2 * mdot w w - 2*t*mdot v w := by vring
  refine ⟨r, sub_eq_zero.mp (null_zero _ (by rw [a, p, q, s]; ring) ?_)⟩
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ n).symm

def tempo (D : Deck) (b : Pattern) (x : X) := -beam D b x 0

def normal (D : Deck) (b : Pattern) (x : X) :=
  (tempo D b x)⁻¹ • sp (beam D b x)

namespace Point
variable (h : Point D b x)
include h

lemma axis : beam D b x 0 ≠ 0 := fun g => h.nonzero (null_zero _ h.square g)
lemma nz_tempo : tempo D b x ≠ 0 := neg_ne_zero.mpr h.axis

lemma internal : rayInt (tempo D b x) (normal D b x) = beam D b x := by
  rw [rayInt, join_eq_tx, ← tx_smul, normal, smul_inv_smul₀ h.nz_tempo, tempo]
  rw [neg_mul_neg, mul_one, tx_sp]

lemma cd_tempo : Smooth (tempo D b) x := (contDiffAt_pi.mp h.cd_beam 0).neg

lemma cd_normal : Smooth (normal D b) x := (h.cd_tempo.inv h.nz_tempo).smul h.cd_beam.sp

lemma unit_normal : dot (normal D b x) (normal D b x) = 1 := by
  have e (t : ℝ) (n : V 3) : mdot (rayInt t n) (rayInt t n) = t^2 * (dot n n - 1) := by
    unfold rayInt; vring
  have z := h.square
  rw [← h.internal, e] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero _ h.nz_tempo))

end Point

lemma eval (f : X → ℝ) (x v : X) :
    v ⬝ᵥ parts f x = fderiv ℝ f x v :=
  (fderiv_apply_eq_sum_pd ..).symm

lemma freq_eval (m : Mat 4 4) (t : ℝ) (n : V 3) (v : X) :
    v ⬝ᵥ freq m t n = mdot (m *ᵥ v) (rayInt t n) := by
  unfold freq rayInt; vring

namespace Point
variable (h : Point D b x)
include h

lemma null : Null (b.W x) (parts D.ret x) (tempo D b x) (normal D b x) := by
  refine ⟨h.det, ?_, h.nz_tempo, h.unit_normal, ?_⟩
  · intro z
    have g := h.du timeUnit
    rw [← eval, z, dotProduct_zero, timeUnit, tx_zero] at g
    exact zero_ne_one g
  have e (v : X) :
      v ⬝ᵥ parts D.ret x = v ⬝ᵥ freq (b.W x).cof (tempo D b x) (normal D b x) := by
    rw [eval, freq_eval, h.internal, ← h.dleft v, h.du, ← leg, h.dual]
  funext i
  simpa only [single_dotProduct, one_mul] using e (Pi.single i 1)

lemma ray_eq :
    ray (b.W x).cof (tempo D b x) (normal D b x) =
      (factor D b x)⁻¹ • vector D x := by
  rw [ray, h.internal, push_eq_mulVec, beam, leg, mulVec_smul, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det), one_mulVec]
  rfl

end Point

def raised (m : Mat 4 4) (k : X) := raiseSlot (pull₁ m⁻¹ k)

lemma raised_eval {m : Mat 4 4} (hm : m.det ≠ 0) (k v : X) :
    mdot (m *ᵥ v) (raised m k) = v ⬝ᵥ k := by
  have e (A : Mat 4 4) (w : X) :
      mdot w (raiseSlot (pull₁ A k)) = (A *ᵥ w) ⬝ᵥ k := by unfold raiseSlot; vring
  rw [raised, e, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm), one_mulVec]

lemma raised_square (m : Mat 4 4) (k : X) :
    mdot (raised m k) (raised m k) = quad m k := by
  unfold raised quad
  generalize pull₁ m⁻¹ k = w
  unfold raiseSlot
  vring

namespace Point
variable (h : Point D b x)
include h

lemma tangent_z :
    ∃ v, v 0 = 0 ∧ fderiv ℝ latitude x (dockD D x v) ≠ 0 := by
  refine ⟨tx 0 (Pi.single 2 1), rfl, ?_⟩
  rw [h.dz, sp_tx, Pi.single_eq_same, dotProduct_single, mul_one, ← sq]
  refine mul_ne_zero (inv_ne_zero h.rp.ne') (sub_ne_zero.mpr (Ne.symm (ne_of_lt ?_)))
  have z : |angle x 2| < 1 := h.lat.trans (by norm_num)
  simpa only [sq_abs, one_pow] using pow_lt_pow_left₀ z (abs_nonneg _) (by decide : 2 ≠ 0)

lemma nz : parts latitude x ≠ 0 := by
  obtain ⟨_, _, p⟩ := h.tangent_z
  intro e
  exact p (by rw [← eval, e, dotProduct_zero])

lemma spacelike : quad (b.W x).cof (parts latitude x) ≠ 0 := by
  let z := raised (b.W x).cof (parts latitude x)
  have j (v : X) : mdot (leg D b x v) z = fderiv ℝ latitude x (dockD D x v) :=
    (raised_eval h.det _ _).trans (eval _ _ _)
  have g : mdot z (beam D b x) = 0 := by
    rw [beam, m_smul, m_flip, j]
    rw [show dockD D x (radial x) = vector D x from rfl, h.along_z, mul_zero]
  intro t
  obtain ⟨r, e⟩ := null_parallel ((raised_square _ _).trans t) h.square g h.axis
  obtain ⟨v, p, n⟩ := h.tangent_z
  change z = _ at e
  exact n (by rw [← j, e, m_smul, h.dual, p, mul_zero])

end Point

lemma healthy : ∀ x, Point D b x → Smooth (factor D b) x ∧ factor D b x ≠ 0 :=
  fun _ h => ⟨h.cd_factor, h.nz_factor⟩

def engine (D : Deck) (b : Pattern) (m : Rate) : Engine (loom D b m) where
  w := b.W
  t := tempo D b
  n := normal D b
  R x := (factor D b x)⁻¹ • vector D x
  smooth_w _ := Point.smooth
  smooth_t _ := Point.cd_tempo
  smooth_n _ := Point.cd_normal
  field_eq h :=
    let g := (Point.region h).solves.exact
    Prod.ext (sub_eq_zero.mpr g.normEq) g.eqn
  null := Point.null
  ray_eq := Point.ray_eq
  nz := Point.nz
  spacelike := Point.spacelike
  along_u {x} h := by
    rw [map_smul]
    exact smul_eq_zero_of_right _ ((show Point D b x from h).du (radial x))
  along_z {x} h := by
    rw [map_smul]
    exact smul_eq_zero_of_right _ (show Point D b x from h).along_z
  solve A _ k t := by
    obtain ⟨v, h, e, _⟩ := Boundary.zero.carry _ healthy A k t
    exact ⟨v, h, e⟩

lemma Boundary.adv [KineticAPI] {q : X → Pol} (k : Boundary D b q) (m) :
    ∃ v, Room (loom D b m) v ∧
      (∀ x, Point D b x → (engine D b m).adv v x = 0) ∧
      (∀ x, Point D b x → D.depth x = 0 → v x = q x) :=
  k.carry _ healthy _ (engine D b m).matrix_reg Room.zero

/-! ## Reading at scri -/

def optic (r : Two LorAlg) (a v : X) : LorAlg :=
  ∑ i, ∑ j, (a i * v j) • r.get i j

def readPair (w y : Raw) (a v t : X) :=
  mdot ((optic y.r a v).act w.I.n) (w.cof *ᵥ t)

def tangent (D : Deck) (p : X) (i : Fin 3) :=
  fderiv ℝ D.dock p (tx 0 (angular (sp p) i))

def test (D : Deck) (b : Pattern) (p : X) (y : Raw) : Mat 3 3 :=
  of fun i j => readPair (b.W (D.dock p)) y (fderiv ℝ D.dock p timeUnit)
    (tangent D p i) (tangent D p j)

lemma to_timeUnit : timeUnit = Pi.single 0 1 := by vring

variable {u : ℝ} {θ : V 3}

lemma glass_eq (y : Raw) :
    glass D b u θ y = test D b (tx u θ) y := by
  unfold test tangent
  rw [sp_tx, to_timeUnit]
  rfl

/-! ### Reflecting the band -/

def invert (l : LorAlg) : LorAlg := (-l.1, l.2)

lemma r_flip (y : Raw) :
    (parityRaw y).r = CEFE.map₂ invert (pull₂ parityQ y.r) := by
  change CEFE.map₂ (gaugeR parityH) (pull₂ parityQ y.r) = _
  congr 1
  funext l
  rw [gaugeR, parityH, Cartan.parabolic_factor, inv_one, one_smul,
    Cartan.parabolic_quotientMap, lorAd, inv_eq_right_inv parityQ_sq]
  vring

lemma optic_flip (r : Two LorAlg) (a v : X) :
    optic (CEFE.map₂ invert (pull₂ parityQ r)) (turn a) (-turn v) =
      -invert (optic r a v) := by vring

lemma invert_m (l : LorAlg) (n a : X) :
    mdot ((-invert l).act (turn n)) (-turn a) = mdot (l.act n) a := by vring

lemma n_flip (w : Raw) : (parityRaw w).I.n = turn w.I.n := by
  have hd := parityGauge.det_quotientMap
  rw [parityH, Cartan.parabolic_quotientMap] at hd
  rw [parityRaw_I, gaugeI_n _ parityGauge, parityH, Cartan.parabolic_quotientMap,
    Cartan.parabolic_shift _ _ _ hd, smul_zero, add_zero]
  rfl

lemma read_flip [InitialAPI] (w y : Raw) (a v t : X) :
    readPair (parityRaw w) (parityRaw y) (turn a) (-turn v) (-turn t) =
      readPair w y a v t := by
  have e : (parityRaw w).cof *ᵥ (-turn t) = -turn (w.cof *ᵥ t) := by
    rw [parity_cof, mulVec_neg, ← mulVec_mulVec, ← turn, turn_turn, ← mulVec_mulVec]
    rfl
  rw [readPair, readPair, r_flip, optic_flip, n_flip, e, invert_m]

lemma angular_neg (i : Fin 3) : angular (-θ) i = angular θ i := by
  rw [angular, Pi.neg_apply, neg_smul, smul_neg, neg_neg, angular]

namespace Stage
variable (s : Stage D b)
include s

lemma on_slab (h : Spot b u θ) : port D u θ ∈ slab :=
  (s.dock h).front (s.dock h).coord

lemma on_port (h : Spot b u θ) : D.port (port D u θ) = tx u θ := by
  rw [(s.dock h).port_eq, pass, add_zero, one_smul, tx_sp]

lemma cd_dock (h : Spot b u θ) : Smooth D.dock (tx u θ) :=
  s.on_port h ▸ (s.dock h).chart.cd_inv

lemma mirror_dock (h : Spot b u θ) (v : X) :
    turn (fderiv ℝ D.dock (tx u θ) v) = fderiv ℝ D.dock (tx u (-θ)) (turn v) := by
  let L := parityQ.mulVecLin.toContinuousLinearMap
  have k := L.hasFDerivAt.comp _ (s.cd_dock h).diff.hasFDerivAt
  have t : Smooth D.dock (L (tx u θ)) := by
    change Smooth _ (turn _)
    rw [turn_tx]; exact s.cd_dock h.neg
  have e : L ∘ D.dock = D.dock ∘ L := funext fun _ => dock_turn.symm
  rw [e] at k
  have w := DFunLike.congr_fun (k.unique (t.diff.hasFDerivAt.comp _ L.hasFDerivAt)) v
  rw [← turn_tx]
  exact w

lemma mirror [InitialAPI] (h : Spot b u θ) (y : Raw) :
    glass D b u θ (parityRaw y) = glass D b u (-θ) y := by
  have g : b.W (D.dock (tx u θ)) = parityRaw (b.W (D.dock (tx u (-θ)))) := by
    have a := (s.basic.parity.self_of_nhdsSet (s.on_slab h)).symm
    rw [twist, ← port_neg] at a
    exact a
  have r := s.mirror_dock h.neg
  rw [neg_neg] at r
  have c : fderiv ℝ D.dock (tx u θ) timeUnit =
      turn (fderiv ℝ D.dock (tx u (-θ)) timeUnit) := by
    rw [r, timeUnit, turn_tx, neg_zero]
  have d i : tangent D (tx u θ) i = -turn (tangent D (tx u (-θ)) i) := by
    have e (v : V 3) : tx 0 (-v) = -tx 0 v := by simpa using tx_smul 0 v (-1)
    rw [tangent, tangent, sp_tx, sp_tx, angular_neg, r, turn_tx, e, map_neg, neg_neg]
  rw [glass_eq, glass_eq]
  ext i j
  rw [test, test, of_apply, of_apply, g, c, d i, d j, read_flip]

/-! ### Bounded readout -/

omit s in
private lemma cd_read {w : X → Raw} {a v t : X → X} (hw : Smooth w x) (y : Raw)
    (ha : Smooth a x) (hv : Smooth v x) (ht : Smooth t x) :
    Smooth (fun x => readPair (w x) y (a x) (v x) (t x)) x := by
  unfold Smooth readPair optic
  poly_fam <;> assumption

lemma cd_glass (h : Spot b u θ) :
    Smooth (fun z => glass D b (z 0) (sp z)) (tx u θ) := by
  have hw : Smooth (b.W ∘ D.dock) (tx u θ) :=
    (s.basic.solves.self_of_nhdsSet _ (s.on_slab h)).cd.comp (f := D.dock) (tx u θ) (s.cd_dock h)
  have hd := (s.cd_dock h).fderiv_right (m:=∞) (by simp)
  have t i : Smooth (fun p => tangent D p i) (tx u θ) :=
    hd.clm_apply (contDiffAt_const.tx (contDiffAt_const.sub
      ((contDiffAt_pi.mp contDiff_sp.contDiffAt i).smul contDiff_sp.contDiffAt)))
  refine smooth_clm fun y => ?_
  simp only [glass_eq, tx_sp, test]
  exact contDiffAt_matrix.mpr fun i j =>
    cd_read hw y (hd.clm_apply contDiffAt_const) (t i) (t j)

lemma bounded :
    ∃ C : ℝ, ∀ ⦃u θ⦄, Spot b u θ → ‖glass D b u θ‖ ≤ C := by
  have ct : ContinuousOn (Function.uncurry (glass D b))
      (Probe.window b.U ×ˢ {θ | rad θ = 1}) := by
    rintro ⟨u, θ⟩ ⟨hu, hθ⟩
    apply ContinuousAt.continuousWithinAt
    have h := ContinuousAt.comp (f := fun p : ℝ × V 3 => tx p.1 p.2) (x := (u, θ))
      (s.cd_glass ⟨hu, hθ⟩).continuousAt (continuousAt_fst.tx continuousAt_snd)
    simp only [Function.comp_def, tx_zero, sp_tx] at h
    exact h
  obtain ⟨C, e⟩ := (isCompact_Icc.prod (isCompact_rad_eq _)).exists_bound_of_continuousOn ct
  exact ⟨C, fun _ _ h => e (_, _) ⟨h.window, h.unit⟩⟩

end Stage

/-! ## Scri geometry -/

lemma pair_tractor (w : Raw) (v : X) :
    mdot w.I.n (w.cof *ᵥ v) =
      ∑ i, v i * mdot (w.A i).e w.I.n := by vring

namespace Point
variable (h : Point D b x)
include h

lemma omega : (b.W x).I.Ω = mu D x * D.depth x := by
  rw [h.region.made.omega]
  change D.factor x * D.omg x = (_ * R x) * (D.omg x / R x)
  rw [mul_assoc, mul_div_cancel₀ _ h.radius.ne']

lemma omega_pair (z : D.depth x = 0) (v : X) :
    mdot (b.W x).I.n ((b.W x).cof *ᵥ v) =
      mu D x * fderiv ℝ D.depth x v := by
  have i (i : Fin 4) :
      pd i (fun t => (b.W t).I.Ω) x = mdot ((b.W x).A i).e (b.W x).I.n := by
    have e := congrArg (fun q : Res => (q.E i).Ω) h.region.solves.exact.eqn
    change (pd i (fun t => (b.W t).I) x).Ω +
      (_ * (b.W x).I.Ω - mdot _ _) = 0 at e
    rw [h.omega, z, mul_zero, mul_zero, zero_sub, ← sub_eq_add_neg] at e
    exact (pd_fst h.smooth.diff.fst).trans (sub_eq_zero.mp e)
  have e : (fun t => (b.W t).I.Ω) =ᶠ[𝓝 x] (mu D * D.depth) :=
    h.near.mono fun _ h => h.omega
  rw [pair_tractor]
  simp only [← i]
  change (_ ⬝ᵥ parts _ x) = _
  rw [eval, e.fderiv_eq, fderiv_mul h.cd_mu.diff h.cd_depth.diff, z, zero_smul, add_zero]
  rfl

lemma depth_vector : fderiv ℝ D.depth x (vector D x) = 1 := by
  have e : id =ᶠ[𝓝 (D.depth x)] D.depth ∘ route D x :=
    (isOpen_Ioo.eventually_mem h.depth).mono fun _ hd => (h.travel hd).coord.symm
  have a : HasFDerivAt D.depth (fderiv ℝ D.depth x) (route D x (D.depth x)) := by
    rw [h.recover]
    exact h.cd_depth.diff.hasFDerivAt
  exact ((a.comp_hasDerivAt _ h.tangent).congr_of_eventuallyEq e).unique (hasDerivAt_id _)

lemma normal_pair (z : D.depth x = 0) :
    mdot (b.W x).I.n (beam D b x) =
      (factor D b x)⁻¹ * mu D x := by
  rw [beam, m_smul]
  rw [show leg D b x (radial x) = (b.W x).cof *ᵥ vector D x from rfl,
    h.omega_pair z, h.depth_vector, mul_one]

omit h in
private lemma angle_bil (d : V 3) (v w : V 3) :
    let U : X := tx 1 0
    let r : X := tx 0 d
    bil (vecMulVec U r + vecMulVec r U + (1 - vecMulVec U U - vecMulVec r r))
        (tx 0 v) (tx 0 w) =
      v ⬝ᵥ w - (d ⬝ᵥ v)*(d ⬝ᵥ w) := by dsimp only; vring

lemma angle_leg (z : D.depth x = 0) (v w : V 3) :
    mdot (leg D b x (tx 0 v)) (leg D b x (tx 0 w)) =
      mu D x ^ 2 * (v ⬝ᵥ w - (angle x ⬝ᵥ v)*(angle x ⬝ᵥ w)) := by
  have t := (h.geo.port_v h.domain).trans z
  have r : rad (sp (D.port x)) = 1 := sub_eq_zero.mp t
  rw [h.leg_pair, h.wake.scri h.harbor t]
  simp only [Align.schwEnd, t, r, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, zero_smul,
    zero_add, one_pow, inv_one, one_smul]
  rw [← angle, h.angle_port, angle_bil]

end Point

def screenVec (n : V 3) (w : X) := sp w + w 0 • n

lemma dot3 (v w : V 3) : dot v w = v ⬝ᵥ w := by vring

def screenAt (D : Deck) (b : Pattern) (x : X) (a : V 3) :=
  screenVec (normal D b x) (leg D b x (tx 0 a))

namespace Point
variable (h : Point D b x)
include h

lemma cd_screen {a : X → V 3} (ha : Smooth a x) :
    Smooth (fun y => screenAt D b y (a y)) x :=
  let g := h.cd_leg (contDiffAt_const.tx ha)
  g.sp.add ((contDiffAt_pi.mp g 0).smul h.cd_normal)

lemma lateral (v : V 3) :
    normal D b x ⬝ᵥ sp (leg D b x (tx 0 v)) = -leg D b x (tx 0 v) 0 := by
  have e (w : X) (t : ℝ) (n : V 3) :
      mdot w (rayInt t n) = t * (n ⬝ᵥ sp w + w 0) := by vring
  have s := h.dual (tx 0 v)
  rw [← h.internal, tx_zero, e] at s
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp s).resolve_left h.nz_tempo)

lemma transverse (v : V 3) : normal D b x ⬝ᵥ screenAt D b x v = 0 := by
  rw [screenAt, screenVec, dotProduct_add, h.lateral, dotProduct_smul, ← dot3, h.unit_normal,
    smul_eq_mul, mul_one, neg_add_cancel]

lemma projection (z : D.depth x = 0) {a : V 3} (ha : angle x ⬝ᵥ a = 0) (v : V 3) :
    screenAt D b x a ⬝ᵥ sp (leg D b x (tx 0 v)) = mu D x ^ 2 * (a ⬝ᵥ v) := by
  have e (w u : X) : sp w ⬝ᵥ sp u = mdot w u + w 0 * u 0 := by vring
  rw [screenAt, screenVec, add_dotProduct, smul_dotProduct, h.lateral, e, h.angle_leg z, ha,
    zero_mul, sub_zero, smul_eq_mul, mul_neg, add_neg_cancel_right]

lemma norm_screen (z : D.depth x = 0) {a : V 3} (ha : angle x ⬝ᵥ a = 0) :
    screenAt D b x a ⬝ᵥ screenAt D b x a = mu D x ^ 2 * (a ⬝ᵥ a) := by
  nth_rw 2 [screenAt]
  rw [screenVec, dotProduct_add, dotProduct_smul, h.projection z ha, dotProduct_comm _ (normal D b x),
    h.transverse, smul_zero, add_zero]

end Point

/-! ## Polarization algebra -/

def pairForm (c : ℝ) (v w : V 3) : Pol :=
  fun i j => c * (v i * v j - w i * w j)

lemma tt_pair {v w n : V 3} (c : ℝ)
    (hv : n ⬝ᵥ v = 0) (hw : n ⬝ᵥ w = 0) (he : v ⬝ᵥ v = w ⬝ᵥ w) :
    IsTT n (pairForm c v w) := by
  constructor
  · have e : contract3 n (pairForm c v w) = c • ((n ⬝ᵥ v) • v - (n ⬝ᵥ w) • w) := by vring
    rw [e, hv, hw, zero_smul, zero_smul, sub_self, smul_zero]
  · intro i j
    rw [pairForm, mul_comm (v i), mul_comm (w i)]
    rfl
  · have e : tracePol (pairForm c v w) = c * (v ⬝ᵥ v - w ⬝ᵥ w) := by vring
    rw [e, he, sub_self, mul_zero]

lemma optic_k (k a v : X) (y : Frm LorAlg) :
    optic (wedgeK k y) a v =
      (a ⬝ᵥ k) • contract4 v y - (v ⬝ᵥ k) • contract4 a y := by vring

lemma contract_wave (m : Mat 4 4) (t : ℝ) (n : V 3) (p : Pol) (v : X) :
    contract4 v (waveA m t n p) =
      skew (contract4 v (polForm m n p)) (rayInt t n) := by
  unfold waveA
  generalize polForm _ _ _ = f, rayInt _ _ = a
  vring

lemma skew_test (u v n y : X) :
    mdot ((skew u v).act n) y =
      mdot n v * mdot u y - mdot n u * mdot v y := by vring

lemma contract_form (m : Mat 4 4) (v : X) (n : V 3) (p : Pol) :
    contract4 v (polForm m n p) =
      tx 0 ((2:ℝ)⁻¹ • contract3 (sp (m *ᵥ v)) (tt n p)) := by
  unfold polForm
  generalize tt n p = q
  vring

lemma dyadic (c : ℝ) (a b v : V 3) (w : X) :
    mdot (tx 0 ((2:ℝ)⁻¹ • contract3 v (pairForm c a b))) w =
      c / 2 * ((a ⬝ᵥ v) * (a ⬝ᵥ sp w) - (b ⬝ᵥ v) * (b ⬝ᵥ sp w)) := by vring

abbrev light (D : Deck) (b : Pattern) (m : Rate) := strike (engine D b m)

def displayPair (D : Deck) (b : Pattern) (x : X) (y : Raw) (v w : V 3) :=
  readPair (b.W x) y (dockD D x timeUnit) (dockD D x (tx 0 v)) (dockD D x (tx 0 w))

namespace Point
variable (h : Point D b x)
include h

lemma optic_light (m : Rate) (q : X → Pol) (v : V 3) :
    optic (light D b m q x).r (dockD D x timeUnit) (dockD D x (tx 0 v)) =
      skew (tx 0 ((2:ℝ)⁻¹ • contract3 (sp (leg D b x (tx 0 v))) (tt (normal D b x) (q x))))
        (beam D b x) := by
  have e : (light D b m q x).r = wedgeK (parts D.ret x)
      (waveA (b.W x).cof (tempo D b x) (normal D b x) (q x)) := by
    rw [light, strike, roll_sym]
    rfl
  rw [e, optic_k, eval, h.du, eval, h.du, tx_zero, timeUnit, tx_zero, one_smul, zero_smul,
    sub_zero, contract_wave, h.internal, contract_form]
  rfl

lemma display_light [LiftAPI] (z : D.depth x = 0)
    {a r : V 3} (ha : angle x ⬝ᵥ a = 0) (hr : angle x ⬝ᵥ r = 0) (e : a ⬝ᵥ a = r ⬝ᵥ r)
    {q : X → Pol} {c : ℝ}
    (front : q x = pairForm c (screenAt D b x a) (screenAt D b x r))
    (m : Rate) (v w : V 3) :
    displayPair D b x (light D b m q x) v w =
      c * (factor D b x)⁻¹ * mu D x ^ 5 / 2 *
        ((a ⬝ᵥ v) * (a ⬝ᵥ w) - (r ⬝ᵥ v) * (r ⬝ᵥ w)) := by
  have t : IsTT (normal D b x) (q x) := by
    rw [front]
    refine tt_pair _ (h.transverse _) (h.transverse _) ?_
    rw [h.norm_screen z ha, h.norm_screen z hr, e]
  rw [displayPair, readPair, h.optic_light, skew_test, h.normal_pair z, ← leg,
    m_flip (beam D b x), h.dual, tx_zero, mul_zero, sub_zero,
    LiftAPI.tt_fixed h.unit_normal t, front, dyadic,
    h.projection z ha, h.projection z ha, h.projection z hr, h.projection z hr]
  rarith

end Point

/-! ## Two even ears -/

def star (θ : V 3) := angular θ 2

def crescent (θ : V 3) : V 3 := ![-θ 1, θ 0, 0]

def chordSq (θ : V 3) := 1 - (θ 2)^2

def ears (θ : V 3) : Mat 3 3 :=
  of fun i j => star θ i * star θ j - crescent θ i * crescent θ j

lemma perp_star (unit : rad θ = 1) : θ ⬝ᵥ star θ = 0 := by
  rw [star, angular, dotProduct_sub, dotProduct_single, dotProduct_smul,
    rad_eq_one.mp unit, smul_eq_mul, sub_self]

lemma perp_crescent : θ ⬝ᵥ crescent θ = 0 := by vring

lemma perp_ears : star θ ⬝ᵥ crescent θ = 0 := by vring

lemma angle_test {a : V 3} (ha : θ ⬝ᵥ a = 0) (i : Fin 3) :
    a ⬝ᵥ angular θ i = a i := by
  rw [angular, dotProduct_sub, dotProduct_single, dotProduct_smul, dotProduct_comm _ θ,
    ha, mul_one, smul_zero, sub_zero]

lemma star_sq (unit : rad θ = 1) : star θ ⬝ᵥ star θ = chordSq θ :=
  (angle_test (perp_star unit) _).trans (by vring)

lemma crescent_sq (unit : rad θ = 1) : crescent θ ⬝ᵥ crescent θ = chordSq θ := by
  have e : crescent θ ⬝ᵥ crescent θ = θ ⬝ᵥ θ - θ 2 ^ 2 := by vring
  rw [e, chordSq, rad_eq_one.mp unit]

lemma ears_sq (unit : rad θ = 1) : intensity (ears θ) = 2 * chordSq θ ^ 2 := by
  have e (v w : V 3) : intensity (of fun i j => v i*v j - w i*w j) =
      (v ⬝ᵥ v)^2 - 2*(v ⬝ᵥ w)^2 + (w ⬝ᵥ w)^2 := by vring
  rw [ears, e, star_sq unit, crescent_sq unit, perp_ears]
  rarith

lemma ears_neg : ears (-θ) = ears θ := by
  have e : crescent (-θ) = -crescent θ := by vring
  ext i j
  rw [ears, ears, of_apply, of_apply, e, star, star, angular_neg, Pi.neg_apply, Pi.neg_apply, neg_mul_neg]

lemma Point.chord (h : Point D b x) : chordSq (angle x) ≠ 0 := by
  have z : |angle x 2| < 1 := h.lat.trans (by norm_num)
  have p : angle x 2 ^ 2 < 1 := by
    simpa only [sq_abs, one_pow] using pow_lt_pow_left₀ z (abs_nonneg _) (by decide : 2 ≠ 0)
  exact sub_ne_zero.mpr p.ne'

/-! ## Boundary value -/

def tap (b : Pattern) (u : ℝ) :=
  Real.smoothTransition ((u-5.3*b.U)*(5.7*b.U-u))

def tint (z : ℝ) := Real.smoothTransition (2-50*z^2)

def target (b : Pattern) (u : ℝ) := 8 * tap b u ^ 2

lemma cd_tap : ContDiff ℝ ∞ (tap b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul
    (contDiff_const.sub contDiff_id))

lemma cd_tint : ContDiff ℝ ∞ tint :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow _)))

lemma ct_target : Continuous (target b) := continuous_const.mul (cd_tap.continuous.pow _)

lemma Stage.integral_pos (s : Stage D b) :
    0 < ∫ u in 4.85*b.U..5.8*b.U, target b u := by
  refine intervalIntegral.integral_pos (by linarith only [s.pos]) ct_target.continuousOn
    (fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _))
    ⟨5.5*b.U, ⟨by linarith only [s.pos], by linarith only [s.pos]⟩, ?_⟩
  refine mul_pos (by norm_num) (sq_pos_of_pos (Real.smoothTransition.pos_of_pos ?_))
  apply mul_pos <;> linarith only [s.pos]

lemma tint_one {z : ℝ} (h : |z| ≤ 0.1) : tint z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [sq_le_sq.mpr (h.trans (le_abs_self _))])

def level (D : Deck) (b : Pattern) (x : X) :=
  tap b (D.ret x) * tint (latitude x)

lemma Point.level_zero [SlabAPI] (h : Point D b x) (g : ¬gate D b.U x) : level D b x = 0 := by
  by_cases t : D.ret x ∈ Icc (5.3*b.U) (5.7*b.U)
  · have a : -4 < 5.3*b.U := by linarith only [h.pos]
    have l : 0.3 < |latitude x| := by
      rw [gate, h.phase] at g
      exact lt_of_not_ge fun z => g ⟨⟨SlabAPI.mono_label.monotoneOn a (a.trans_le t.1) t.1,
        SlabAPI.mono_label.monotoneOn (a.trans_le t.1) (a.trans_le (t.1.trans t.2)) t.2⟩, z⟩
    have d : (0.3:ℝ)^2 ≤ latitude x ^ 2 :=
      sq_le_sq.mpr ((abs_of_pos (by norm_num)).trans_le l.le)
    exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith only [d]))
  refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
  rcases lt_or_ge (D.ret x) (5.3*b.U) with u|u
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u.le) (by linarith only [u, h.pos])
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u)
    (sub_nonpos.mpr (le_of_not_ge (fun v => t ⟨u, v⟩)))

def ratio (D : Deck) (b : Pattern) (x : X) :=
  level D b x * (2*factor D b x) / (mu D x ^ 5 * chordSq (angle x))

def initial (D : Deck) (b : Pattern) (x : X) :=
  pairForm (ratio D b x) (screenAt D b x (star (angle x))) (screenAt D b x (crescent (angle x)))

lemma cd_star : ContDiff ℝ ∞ star := by unfold star angular; poly_fam
lemma cd_crescent : ContDiff ℝ ∞ crescent := by unfold crescent; poly_fam

lemma cd_pairForm {c : X → ℝ} {a r : X → V 3} (hc : Smooth c x) (ha : Smooth a x)
    (hr : Smooth r x) : Smooth (fun y => pairForm (c y) (a y) (r y)) x := by
  unfold Smooth pairForm
  poly_fam <;> assumption

lemma boundary [SlabAPI] : Boundary D b (initial D b) where
  smooth {x} h _ :=
    cd_pairForm
      ((((cd_tap.contDiffAt.comp x h.cd_time).mul (cd_tint.contDiffAt.comp x h.cd_z)).mul
        (contDiffAt_const.mul h.cd_factor)).div
        ((h.cd_mu.pow _).mul (contDiffAt_const.sub (h.cd_z.pow _)))
        (mul_ne_zero (pow_ne_zero _ h.mu_pos.ne') h.chord))
      (h.cd_screen (cd_star.contDiffAt.comp x h.cd_angle))
      (h.cd_screen (cd_crescent.contDiffAt.comp x h.cd_angle))
  silent h _ g := by
    rw [initial, ratio, h.level_zero g, zero_mul, zero_div]
    funext _ _
    exact zero_mul _

lemma Point.ratio_eq (h : Point D b x) :
    ratio D b x * (factor D b x)⁻¹ * mu D x ^ 5 / 2 =
      level D b x / chordSq (angle x) := by
  unfold ratio
  field_simp [h.chord, h.mu_pos.ne', h.nz_factor]

lemma Point.signal [LiftAPI] (h : Point D b x) (z : D.depth x = 0)
    {q : X → Pol} (e : q x = initial D b x) (m : Rate) (i j : Fin 3) :
    displayPair D b x (light D b m q x) (angular (angle x) i) (angular (angle x) j) =
      (level D b x / chordSq (angle x)) * ears (angle x) i j := by
  have v := perp_star h.unit
  rw [h.display_light z v perp_crescent
      ((star_sq h.unit).trans (crescent_sq h.unit).symm) e, h.ratio_eq,
    angle_test v, angle_test v, angle_test perp_crescent, angle_test perp_crescent]
  rfl

namespace Stage
variable (s : Stage D b)
include s

lemma on_angle (h : Spot b u θ) : angle (port D u θ) = θ :=
  (s.dock h).angle_eq.trans (sp_tx ..)

lemma on_lat (h : Spot b u θ) : latitude (port D u θ) = θ 2 := congrFun (s.on_angle h) _

lemma spot_point [SlabAPI] (h : Spot b u θ) (l : |θ 2| ≤ 0.1) :
    Point D b (port D u θ) :=
  (s.dock h).point (s.on_slab h) (by rw [s.on_lat h]; exact l.trans_lt (by norm_num))

variable [SlabAPI] [LiftAPI] {q : X → Pol}
  (front : ∀ x, Point D b x → D.depth x = 0 → q x = initial D b x)
include front

lemma signal (m) (h : Spot b u θ) (l : |θ 2| ≤ 0.1) :
    band D b u θ (light D b m q) = (tap b u / chordSq θ) • ears θ := by
  rw [band_eq, glass_eq]
  ext i j
  have p := s.spot_point h l
  have z := (s.dock h).coord
  have g := p.signal z (front _ p z) m i j
  rw [displayPair, dockD, s.on_port h, level, s.on_lat h, tint_one l, mul_one, s.on_angle h,
    (s.dock h).time_eq, tx_zero] at g
  rw [test, of_apply, tangent, tangent, sp_tx]
  exact g

lemma focus [InitialAPI] (m) : Focus D b (target b) (loom D b m) (light D b m q) where
  slab := s.on_slab
  turn _ := port_neg.symm
  mirror _ h := s.mirror h _
  bounded := s.bounded
  latitude h _ := s.on_lat h
  intensity := by
    refine ⟨0.1, by norm_num, ?_⟩
    intro u θ h l
    have p := s.spot_point h l
    have ne := p.chord
    rw [s.on_angle h] at ne
    rw [s.signal front m h l, s.signal front m h.neg (by rwa [Pi.neg_apply, abs_neg]),
      ears_neg, show chordSq (-θ) = chordSq θ by rw [chordSq, chordSq, Pi.neg_apply, neg_sq],
      intensity_smul, ears_sq h.unit, target]
    refine ⟨p, rfl, ?_⟩
    field_simp [ne]
    ring

end Stage

/-! ## The probe -/

variable [SlabAPI] [LiftAPI] [InitialAPI] [KineticAPI]

lemma Stage.fitted (s : Stage D b) (m) : ∃ q, Fitted D b (target b) (engine D b m) q := by
  obtain ⟨q, r, v, f⟩ := boundary.adv (D := D) (b := b) m
  exact ⟨q, {
    through := s.through m
    ret := fun _ _ => rfl
    field := fun _ _ => rfl
    flip := flip_loom m
    parity := fun _ h => (Point.region h).parity
    room := r
    moves := v
    focus := s.focus f m
  }⟩

open Years ADS.Wave Wave.WStable

variable [DivAPI] [Request] [Design] [Scene] [Dial] [Paint] [PaintOK] [Sparse]

theorem makeProbe : ProbeAPI where
  launch {D b} g a w := by
    let s : Stage D b := ⟨g.geometry, g, a, w⟩
    suffices ∃ (l e : Hy ℝ) (y : Hy Packet), Packet.Good D b l e (target b) y by
      obtain ⟨l, e, y, h⟩ := this; exact ⟨_, _, _, _, h⟩
    apply grade ct_target s.integral_pos
    intro l pos short n
    have narrow : belt ≲ 1 := belt_tiny.strict.bound
    let m : Rate := ⟨costs, l, belt, pos.and belt_p, short, narrow⟩
    obtain ⟨q, f⟩ := s.fitted m
    exact f.draft rfl (fun {_} => rfl) n

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Probe.makeProbe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe
