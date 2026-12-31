module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Fixed spaces for bolt regularity

Geometry of the Wick rotation in the stationary bolt problem
(ADS, stationary inverse in the counterpropagating tori section;
for continuation through the horizon,
see also the end of the exterior construction there).

A field has two members:

* A real field on an exterior region, `srad > 2`.
* A complex field on a tube about a two-sphere (the bolt).
  We call it the Wick field; a loop in the normal plane
  corresponds to imaginary time (period fixed here).

Both are in ordinary Cartesian coordinates. The link between them
is expressed in the exterior coordinates, via a polar map to the tube.
It determines one from the other (where they overlap).

We're using normalized stationary components (`center`) of the real
field: compared with the actual components, a change of frame
which near the bolt amounts to passing to a rescaled corotating
chart (`spiral`). Normalized fields form *fixed* spaces: the link,
domains, norms, etc. don't have to change with spin.

The Kerr reference metric is put in this format, with a radial
reparametrization in a small collar (`recentre`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Extensions
open scoped RealArith

open Ax

abbrev M₄ := Mat 4 4
abbrev CM₄ := Matrix (Fin 4) (Fin 4) ℂ

/-- A pair of fields, in exterior-normalized and Wick coordinates resp. -/
abbrev Pair (k : Rank) := (V 4 → k.R) × (V 4 → k.C)

/-- Exterior domain. `srad p` uses a horizon-centered radius even for nonzero spin. -/
def extDom : Set (V 4) := {p | 2 < srad p}

/-- Radial coordinate in the normal plane, squared; the plane coordinates
are (v,u) = (srad − 1, time). -/
def rho (y : V 4) : ℝ := y 0 ^ 2 + (srad y - 1) ^ 2

def wickDom : Set (V 4) := {y | rho y < 0.2}

def overlap : Set (V 4) := {p | 2 < srad p ∧ srad p < 2.2}

/-- Polar map. -/
def whirl (p : V 4) : V 4 :=
  let r := √(srad p - 2)
  tx (r * Real.sin (p 0 / 4)) ((1 + r * Real.cos (p 0 / 4)) • dir (sp p))

/-- Imaginary time change. -/
def imag : CM₄ := Matrix.diagonal (vec4 Complex.I 1 1 1)

variable {k : Rank}

/-- The link: polar pullback = Wick rotation (`t↦it` rule).
The exterior field will be stationary; on the Wick side this amounts
to rotation invariance. -/
def Linked (f : Pair k) : Prop :=
  ∀ p ∈ overlap,
    k.pull ((jacmat whirl p).map Complex.ofReal) (f.2 (whirl p)) =
      k.pull imag (k.cast (f.1 p))

/-- The invariances and the link; independent of regularity and spin. -/
structure Valid (f : Pair k) : Prop where
  both : ∀ p ∈ extDom, k.Both f.1 p
  symm : ∀ p ∈ extDom, k.Symm (f.1 p)
  wick_symm : ∀ y ∈ wickDom, k.Symm (f.2 y)
  linked : Linked f

structure Regular (n : ℕ∞ω) (f : Pair k) : Prop where
  cd : ∀ p ∈ extDom, ContDiffAt ℝ n f.1 p
  wick_cd : ∀ y ∈ wickDom, ContDiffAt ℝ n f.2 y

structure Agree (f g : Pair k) : Prop where
  real : Set.EqOn f.1 g.1 extDom
  wick : Set.EqOn f.2 g.2 wickDom

/-! ## Changes of frame, and reference metric -/

/-- Cutoff near the horizon, 1 for r ≤ 2.2 and 0 near r ≥ 2.3. -/
def cut (r : ℝ) := Real.smoothTransition (45 - 20*r)

/-- Time rescaling near the horizon. -/
def speed (a : ℝ) := (4 * Kerr.kappa a)⁻¹

/-- Constant rotation speed near the horizon. -/
def turn (a : ℝ) := speed a * Kerr.horizVel a

/-- Normalizing change of frame. -/
def frame (a : ℝ) (p : V 4) : M₄ :=
  coframe (1 + cut (srad p) * (speed a - 1)) (cut (srad p) * turn a) p 0 0

/-- Pass to normalized exterior components. -/
def center (k : Rank) (a : ℝ) (g : V 4 → k.R) (p : V 4) : k.R :=
  k.pull (frame a p) (g p)

/-- Recover actual exterior components. -/
def out (k : Rank) (a : ℝ) (g : V 4 → k.R) (p : V 4) : k.R :=
  k.pull (frame a p)⁻¹ (g p)

/-- In the overlap the component change comes from a genuine coordinate change
(for fields with the symmetries). -/
def spiral (a : ℝ) (p : V 4) : V 4 :=
  rot (turn a * p 0) (tx (speed a * p 0) (sp p))

/-- Radial coordinate change (to the radius in `Kerr.bl`). -/
def recentre (a : ℝ) (p : V 4) : V 4 :=
  p + (cut (srad p) * (Kerr.rplus a - 2)) • dr p

/-- Horizon-centered Kerr background for the exterior equations. -/
def base (a : ℝ) : V 4 → M₄ :=
  Coord.pullback (recentre a) (Kerr.bl a)

/-- Continuous partner across the bolt, if any (then unique on the domain). -/
def partner (k : Rank) (f : V 4 → k.R) : V 4 → k.C :=
  Classical.epsilon fun g => Linked (k := k) (f, g) ∧ ContinuousOn g wickDom

/-- Reference field pair. -/
def model (a : ℝ) : Pair .m :=
  let f := center .m a (base a)
  (f, partner .m f)

/-! ## Basic properties -/

variable {p y : V 4}

lemma shiftT_mem_extDom (hp : p ∈ extDom) (t : ℝ) : shiftT t p ∈ extDom := by
  change 2 < srad _
  rw [srad_shiftT]
  exact hp

lemma rot_mem_extDom (hp : p ∈ extDom) (z : ℝ) : rot z p ∈ extDom := by
  change 2 < srad _
  rw [srad_rot]
  exact hp

lemma rev_mem_extDom (hp : p ∈ extDom) : rev p ∈ extDom := by
  change 2 < srad _
  rw [srad_rev]
  exact hp

lemma isOpen_extDom : IsOpen extDom := isOpen_lt continuous_const continuous_srad

lemma isOpen_overlap : IsOpen overlap :=
  isOpen_extDom.inter (isOpen_lt continuous_srad continuous_const)

lemma overlap_sub : overlap ⊆ extDom := fun _ h => h.1

lemma continuous_rho : Continuous rho :=
  ((continuous_apply 0).pow _).add ((continuous_srad.sub continuous_const).pow _)

lemma isOpen_wickDom : IsOpen wickDom := isOpen_lt continuous_rho continuous_const

section
variable {f g : Pair k} {n : ℕ∞ω}

lemma Linked.zero : Linked (0 : Pair k) := fun _ _ => by
  change k.pull _ 0 = k.pull _ (k.cast 0)
  simp only [map_zero, Rank.pull_zero]

lemma Linked.add (hf : Linked f) (hg : Linked g) : Linked (f + g) := by
  intro p hp
  change k.pull _ (_ + _) = k.pull _ (k.cast (_ + _))
  rw [Rank.pull_add, hf p hp, hg p hp, map_add, Rank.pull_add]

lemma Linked.smul (hf : Linked f) (c : ℝ) : Linked (c • f) := by
  intro p hp
  change k.pull _ (c • _) = k.pull _ (k.cast (c • _))
  rw [Rank.pull_smul_real, hf p hp, map_smul, Rank.pull_smul_real]

lemma Valid.zero : Valid (0 : Pair k) :=
  ⟨fun _ _ => k.both_zero _, fun _ _ => k.symm_zero, fun _ _ => k.symm_zero, Linked.zero⟩

lemma Valid.add (hf : Valid f) (hg : Valid g) : Valid (f + g) where
  both p hp := (hf.both p hp).add (hg.both p hp)
  symm p hp := (hf.symm p hp).add (hg.symm p hp)
  wick_symm y hy := (hf.wick_symm y hy).add (hg.wick_symm y hy)
  linked := hf.linked.add hg.linked

lemma Valid.smul (hf : Valid f) (c : ℝ) : Valid (c • f) where
  both p hp := (hf.both p hp).smul c
  symm p hp := (hf.symm p hp).smul c
  wick_symm y hy := (hf.wick_symm y hy).smul_real c
  linked := hf.linked.smul c

lemma Valid.neg (hf : Valid f) : Valid (-f) := by
  rw [← neg_one_smul ℝ]; exact hf.smul _

lemma Valid.sub (hf : Valid f) (hg : Valid g) : Valid (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Regular.zero : Regular n (0 : Pair k) :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => contDiffAt_const⟩

lemma Regular.add (hf : Regular n f) (hg : Regular n g) : Regular n (f + g) :=
  ⟨fun p hp => (hf.cd p hp).add (hg.cd p hp),
    fun y hy => (hf.wick_cd y hy).add (hg.wick_cd y hy)⟩

lemma Regular.smul (hf : Regular n f) (c : ℝ) : Regular n (c • f) :=
  ⟨fun p hp => (hf.cd p hp).const_smul c,
    fun y hy => (hf.wick_cd y hy).const_smul c⟩

lemma Regular.neg (hf : Regular n f) : Regular n (-f) := by
  rw [← neg_one_smul ℝ]; exact hf.smul _

lemma Regular.sub (hf : Regular n f) (hg : Regular n g) : Regular n (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Regular.of_le (hf : Regular n f) {m : ℕ∞ω} (h : m ≤ n) : Regular m f :=
  ⟨fun p hp => (hf.cd p hp).of_le h, fun y hy => (hf.wick_cd y hy).of_le h⟩

lemma Agree.refl (f : Pair k) : Agree f f := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma Agree.symm (h : Agree f g) : Agree g f := ⟨h.real.symm, h.wick.symm⟩

lemma Agree.trans (h : Agree f g) {u : Pair k} (h' : Agree g u) : Agree f u :=
  ⟨h.real.trans h'.real, h.wick.trans h'.wick⟩

end

/-! ## Frame lemmas -/

variable {a r : ℝ}

lemma cut_zero (hr : 2.25 ≤ r) : cut r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cut_one (hr : r ≤ 2.2) : cut r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

@[simp] lemma speed_zero : speed 0 = 1 := by
  norm_num [speed]

@[simp] lemma turn_zero : turn 0 = 0 := by
  simp [turn]

@[simp] lemma frame_zero (p : V 4) : frame 0 p = 1 := by
  simp [frame, coframe]

lemma speed_pos (ha : |a| < 1) : 0 < speed a :=
  inv_pos.mpr (mul_pos (by norm_num) (Kerr.kappa_pos ha))

lemma frame_ne (ha : |a| < 1) (p : V 4) : (frame a p).det ≠ 0 := by
  apply coframe_ne
  have h₀ : 0 ≤ cut (srad p) := Real.smoothTransition.nonneg _
  have h₁ : cut (srad p) ≤ 1 := Real.smoothTransition.le_one _
  rcases h₀.eq_or_lt with h | h
  · rw [← h, zero_mul, add_zero]; exact one_ne_zero
  · apply ne_of_gt
    rarith [h₁, h * speed_pos ha]

variable (k) (g : V 4 → k.R)

lemma center_out (ha : |a| < 1) : center k a (out k a g) = g := by
  funext p; exact k.pull_inv_pull (frame_ne ha p) _

lemma out_center (ha : |a| < 1) : out k a (center k a g) = g := by
  funext p; exact k.inv_pull_pull (frame_ne ha p) _

@[simp] lemma center_schw : center k 0 g = g := by
  funext p; rw [center, frame_zero, Rank.pull_one]

@[simp] lemma out_schw : out k 0 g = g := by
  funext p; rw [out, frame_zero, inv_one, Rank.pull_one]

lemma frame_far (hp : 2.25 ≤ srad p) : frame a p = 1 := by
  simp [frame, cut_zero hp, coframe]

lemma out_far (hp : 2.25 ≤ srad p) : out k a g p = g p := by
  rw [out, frame_far hp, inv_one, Rank.pull_one]

lemma center_far (hp : 2.25 ≤ srad p) : center k a g p = g p := by
  rw [center, frame_far hp, Rank.pull_one]

lemma cut_cd : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

open Kerr

private lemma cd_root (ha : |a| < 1) : ContDiffAt ℝ ω (fun a => √(1-a^2)) a :=
  (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (one_sub_sq_pos ha).ne'

lemma cd_plus (ha : |a| < 1) : ContDiffAt ℝ ω rplus a :=
  contDiffAt_const.add (cd_root ha)

private lemma cd_inv (ha : |a| < 1) :
    ContDiffAt ℝ ω (fun a => (rplus a ^ 2 + a ^ 2)⁻¹) a :=
  (((cd_plus ha).pow 2).add (contDiffAt_id.pow 2)).inv
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (rplus_pos a)) (sq_nonneg _)).ne'

lemma cd_speed (ha : |a| < 1) : ContDiffAt ℝ ω speed a := by
  have hk : ContDiffAt ℝ ω kappa a := by
    unfold kappa
    simp only [div_eq_mul_inv]
    exact (cd_root ha).mul (cd_inv ha)
  exact (contDiffAt_const.mul hk).inv (mul_pos (by norm_num) (kappa_pos ha)).ne'

lemma cd_horiz (ha : |a| < 1) : ContDiffAt ℝ ω horizVel a := by
  unfold horizVel
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul (cd_inv ha)

lemma cd_turn (ha : |a| < 1) : ContDiffAt ℝ ω turn a :=
  (cd_speed ha).mul (cd_horiz ha)

lemma cd_frame (ha : |a| < 1) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (Function.uncurry frame) (a,p) := by
  have hr : 0 < srad p := lt_trans (by norm_num : (0:ℝ) < 2) hp
  have cc : ContDiffAt ℝ ∞ (fun x : ℝ × V 4 => cut (srad x.2)) (a,p) :=
    (cut_cd.contDiffAt.comp p (contDiffAt_srad hr)).comp (f := Prod.snd) (a,p) contDiffAt_snd
  refine cd_coframe ?_ ?_ contDiffAt_snd hr contDiffAt_const contDiffAt_const
  · exact contDiffAt_const.add (cc.mul
      ((((cd_speed ha).of_le le_top).comp (a,p) contDiffAt_fst).sub contDiffAt_const))
  · exact cc.mul (((cd_turn ha).of_le le_top).comp (a,p) contDiffAt_fst)

lemma cd_frame_inv (ha : |a| < 1) (hp : p ∈ extDom) :
    ContDiffAt ℝ ∞ (fun x : ℝ × V 4 => (frame x.1 x.2)⁻¹) (a,p) :=
  (cd_frame ha hp).matrix_inv (frame_ne ha p)

variable {g} {n : ℕ∞} -- finite or smooth

lemma cd_center (ha : |a| < 1) (hp : p ∈ extDom) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (center k a g) p :=
  k.contDiffAt_pull (((cd_frame ha hp).comp (f := fun q => (a,q)) p
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top)) hg

lemma cd_out (ha : |a| < 1) (hp : p ∈ extDom) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (out k a g) p :=
  k.contDiffAt_pull (((cd_frame_inv ha hp).comp (f := fun q => (a,q)) p
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top)) hg

lemma frame_overlap (hp : p ∈ overlap) :
    frame a p = coframe (speed a) (turn a) p 0 0 := by
  rw [frame, cut_one hp.2.le, one_mul, one_mul, add_sub_cancel]

lemma frame_shift (a t : ℝ) (p : V 4) : frame a (shiftT t p) = frame a p := by
  rw [frame, srad_shiftT, coframe_shift]; rfl

lemma frame_rot (a z : ℝ) (p : V 4) :
    frame a (rot z p) * rotM z = rotM z * frame a p := by
  rw [frame, srad_rot, coframe_rot]; rfl

lemma frame_rev (a : ℝ) (p : V 4) :
    frame a (rev p) * revM = revM * frame a p := by
  unfold frame
  have t : rev dt = -dt := by apply ext4 <;> simp [rev, dt]
  have y : rev (axis p) = -axis (rev p) := by apply ext4 <;> simp [rev, axis]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, revM_mulVec, coframe_mulVec, srad_rev,
    ← Matrix.mulVec_mulVec, coframe_mulVec]
  have z (v : V 4) : rev v 0 = -v 0 := rfl
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, revM_mulVec, t, y, z]
  simp

lemma both_center (ha : |a| < 1) : k.Both (center k a g) p ↔ k.Both g p := by
  have inj := k.pull_injective (frame_ne ha p)
  have rotE (z : ℝ) : k.pull (rotM z) (center k a g (rot z p)) =
      k.pull (frame a p) (k.pull (rotM z) (g (rot z p))) := by
    rw [center, ← Rank.pull_mul, frame_rot, Rank.pull_mul]
  have revE : k.pull revM (center k a g (rev p)) =
      k.pull (frame a p) (k.pull revM (g (rev p))) := by
    rw [center, ← Rank.pull_mul, frame_rev, Rank.pull_mul]
  have shift (t : ℝ) : center k a g (shiftT t p) =
      k.pull (frame a p) (g (shiftT t p)) := by rw [center, frame_shift]
  constructor
  · intro h
    exact ⟨fun t => inj ((shift t).symm.trans (h.time t)),
      fun z => inj ((rotE z).symm.trans (h.axial z)),
      inj (revE.symm.trans h.reverse)⟩
  · intro h
    refine ⟨fun t => ?_, fun z => ?_, ?_⟩
    · rw [shift, h.time, center]
    · rw [rotE, h.axial, center]
    · rw [revE, h.reverse, center]

lemma both_out (ha : |a| < 1) : k.Both (out k a g) p ↔ k.Both g p := by
  rw [← both_center k ha, center_out _ _ ha]

/-! ## Coordinate interpretation on overlap -/

lemma srad_spiral (a : ℝ) (p : V 4) : srad (spiral a p) = srad p := by
  rw [spiral, srad_rot, srad, sp_tx]

lemma cd_spiral (a : ℝ) : ContDiff ℝ ω (spiral a) :=
  contDiff_rot (contDiff_const.mul (contDiff_apply ..))
    ((contDiff_const.mul (contDiff_apply ..)).tx contDiff_sp)

lemma spiral_eq (a : ℝ) : spiral a = wind (speed a) (turn a) (fun _ => 0) (fun _ => 0) := by
  funext p
  simp [spiral, wind]

lemma jac_spiral (hp : p ∈ overlap) :
    jacmat (spiral a) p = rotM (turn a * p 0) * frame a p := by
  have hr : 0 < srad p := lt_trans (by norm_num : (0:ℝ) < 2) hp.1
  rw [spiral_eq, jac_wind _ _ hr contDiffAt_const contDiffAt_const, frame_overlap hp]
  simp

lemma center_eq_pull (hb : ∀ p ∈ overlap, k.Both g p) (hp : p ∈ overlap) :
    center k a g p = k.pull (jacmat (spiral a) p) (g (spiral a p)) := by
  have hr : 0 < srad p := lt_trans (by norm_num : (0:ℝ) < 2) hp.1
  have hs (q) (eq : srad q = srad p) : StationaryAt g q :=
    (hb q (by simpa only [overlap, Set.mem_ofPred_eq, eq])).time
  rw [center, frame_overlap hp, spiral_eq, pull_wind _ _ k hr contDiffAt_const contDiffAt_const
    hs (hb p hp).axial]
  simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart
