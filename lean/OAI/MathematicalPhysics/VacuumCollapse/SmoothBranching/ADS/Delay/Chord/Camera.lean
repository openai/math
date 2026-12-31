module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory

/-!
# Local cone chart: exact Riccati equation and curvature source
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open WGeo _root_.Set _root_.Filter
open scoped Real
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ext Ext.EE.Spot

/-! ## The exact Riccati identities -/

/-- Screen slots. Slots 0 (ray) and 3 (transverse) reserved. -/
def sc (i : Fin 2) : Fin 4 := i.castSucc.succ

lemma sc_ne (i : Fin 2) : sc i ≠ 3 := by fin_cases i <;> decide

lemma sum4 {A : Type} [AddCommMonoid A] (f : Fin 4 → A) :
    ∑ i, f i = f 0 + f 3 + ∑ i, f (sc i) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two]
  change f 0 + f 1 + f 2 + f 3 = _ + (f 1 + f 2)
  abel

/-- The null row structure. -/
structure Shape (A : Mat 4 4) : Prop where
  symm : A.IsSymm
  row (i : Fin 4) : i ≠ 3 → A 0 i = 0

def gram (A : Mat 4 4) : Mat 2 2 := Matrix.of fun i j => A (sc i) (sc j)

lemma Shape.col {A} (h : Shape A) (i) (hi : i ≠ 3) : A i 0 = 0 :=
  (h.symm.apply _ _).trans (h.row i hi)

lemma Shape.det {A} (h : Shape A) : A.det = -(A 0 3 ^ 2) * (gram A).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, h.row 0 (by decide), h.row 1 (by decide),
    h.row 2 (by decide)]
  simp only [mul_zero, zero_mul, zero_add]
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  change (-1 : ℝ) ^ 3 * A 0 3 *
    (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
     A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) =
     -(A 0 3 ^ 2) * (A 1 1 * A 2 2 - A 1 2 * A 2 1)
  rw [h.col 1 (by decide), h.col 2 (by decide), h.symm.apply 0 3]
  ring

section

variable (g : Rep) (x : V 4)

/-- Inaffinity, the ray connection coefficient in the ray direction. -/
def inaff : ℝ := christ g x 0 0 0
/-- Optical endomorphism via the connection. -/
def rayshape : Mat 2 2 := Matrix.of fun i j => christ g x (sc i) (sc j) 0
def screenR : Mat 2 2 := Matrix.of fun i j => riemannUp g x (sc i) 0 (sc j) 0
def screenW : Mat 2 2 := Matrix.of fun i j => weyl g x (sc i) 0 (sc j) 0

/-- Point of an adapted cone chart; on the slice through x the matrix
has null row shape. -/
structure Cone : Prop where
  metric : IsMetricAt g x
  shapes : ∀ᶠ y in 𝓝 x, y 3 = x 3 → Shape (g y)

end

def unit (i : Fin 4) : V 4 := Pi.single i 1

lemma half_real : (EE.half : ℝ) = 2⁻¹ := by simp [EE.half]

namespace Cone

variable {g} {x} (h : Cone g x)
include h

lemma ev : ∀ᶠ y in 𝓝 x, y 3 = x 3 → Cone g y := by
  have hm : ∀ᶠ y in 𝓝 x, IsMetricAt g y := h.metric.eventually
  filter_upwards [hm, eventually_eventually_nhds.mpr h.shapes] with y hy hh he
  exact ⟨hy, he ▸ hh⟩

lemma shape : Shape (g x) := h.shapes.self_of_nhds rfl

lemma ne : g x 0 3 ≠ 0 ∧ (gram (g x)).det ≠ 0 := by
  have := h.metric.det_ne
  rwa [h.shape.det, mul_ne_zero_iff, neg_ne_zero, pow_ne_zero_iff (by decide)] at this

lemma silk : Silk g x := Cal.niceM_real.mp h.metric.nice

lemma d_zero {f : V 4 → ℝ} (hf : Silk f x) (hv : ∀ y, Cone g y → f y = 0)
    (i) (hi : i ≠ 3) : Cal.D i f x = 0 := by
  have c : Tendsto (fun t : ℝ => x + t • unit i) (𝓝 0) (𝓝 x) := by
    simpa using (line x (unit i)).continuousAt.tendsto
  rw [Cal.D_real]
  refine (hf.lineD (unit i)).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq ?_)
  exact (c.eventually h.ev).mono fun _ hu => hv _ (hu (by simp [unit, hi.symm]))

lemma d_row (i j) (hi : i ≠ 3) (hj : j ≠ 3) : dm g x i 0 j = 0 :=
  h.d_zero (Silk.mat.mp h.silk _ _) (fun _ u => u.shape.row j hj) i hi

lemma d_col (i j) (hi : i ≠ 3) (hj : j ≠ 3) : dm g x i j 0 = 0 :=
  h.d_zero (Silk.mat.mp h.silk _ _) (fun _ u => u.shape.col j hj) i hi

lemma lower (i j k) :
    g x i 0 * christ g x 0 j k + g x i 3 * christ g x 3 j k +
    ∑ l, g x i (sc l) * christ g x (sc l) j k =
    2⁻¹ * (dm g x j k i + dm g x k j i - dm g x i j k) := by
  rw [← half_real, ← EE.christLow, h.metric.jet.isMetric.christLow_eq, sum4]
  rfl

lemma row_sc (l) : g x 0 (sc l) = 0 := h.shape.row _ (sc_ne _)

lemma gamma3 (j) (hj : j ≠ 3) : christ g x 3 j 0 = 0 := by
  have e : (0 : Fin 4) ≠ 3 := by decide
  have b := h.lower 0 j 0
  rw [h.shape.row _ e, h.d_row _ _ hj e] at b
  have : g x 0 3 * christ g x 3 j 0 = 0 := by simpa [h.row_sc] using b
  exact (mul_eq_zero.mp this).resolve_left h.ne.1

lemma lower_scr (i j) (hj : j ≠ 3) :
    ∑ l, g x (sc i) (sc l) * christ g x (sc l) j 0 = 2⁻¹ * dm g x 0 j (sc i) := by
  have b := h.lower (sc i) j 0
  rw [h.shape.col _ (sc_ne _), h.gamma3 _ hj, h.d_row _ _ hj (sc_ne _),
    h.d_col _ _ (sc_ne _) hj] at b
  simpa using b

lemma gamma00 (i) : christ g x (sc i) 0 0 = 0 := by
  suffices (fun i => christ g x (sc i) 0 0) = 0 from congrFun this i
  apply Matrix.eq_zero_of_mulVec_eq_zero h.ne.2
  funext j
  refine (h.lower_scr j 0 (by decide)).trans ?_
  rw [h.d_row 0 _ (by decide) (sc_ne _), mul_zero]
  rfl

lemma speed :
    g x 0 3 * inaff g x = dm g x 0 0 3 - dm g x 3 0 0 / 2 := by
  have b := h.lower 3 0 0
  rw [h.gamma3 0 (by decide), h.shape.symm.apply 0 3] at b
  simp [h.gamma00] at b
  rw [inaff, b]
  ring

lemma strain :
    gram (g x) * rayshape g x = (2 : ℝ)⁻¹ • gram (dm g x 0) := by
  ext i j
  rw [Matrix.mul_apply]
  refine (h.lower_scr i (sc j) (sc_ne _)).trans ?_
  rw [(dm_isSymm h.metric.nice h.metric.eventually_isSymm 0).apply (sc i) (sc j)]
  rfl

/-- Exact matrix Riccati equation. -/
lemma riccati :
    dm (rayshape g) x 0 =
      inaff g x • rayshape g x - rayshape g x * rayshape g x - screenR g x := by
  ext i j
  have d := h.d_zero (h.metric.nice_christ (sc i) 0 0)
    (fun _ c => c.gamma00 i) (sc j) (sc_ne _)
  rw [h.metric.D_christ] at d
  have e (l) := h.metric.isSymmAt.christ_symm (sc i) 0 (sc l)
  simp only [dm, Matrix.of_apply, inaff, rayshape, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, h.metric.D_christ]
  change _ = _ - (dChrist g x (sc j) _ _ _ - dChrist g x 0 _ _ _ +
    EE.wedge (christ g x) (christ g x) (sc i) 0 (sc j) 0)
  rw [d, EE.wedge]
  conv => rhs; rhs; rhs; rw [sum4]
  simp [h.gamma00, h.gamma3 0 (by decide), h.gamma3 _ (sc_ne j), e]
  ring

lemma R3 (j) : riemannUp g x 3 0 j 0 = 0 := by
  have a : riemann g x 0 0 j 0 = 0 := by
    linarith [h.metric.riemann_isCurv.skew_left 0 0 j 0]
  change (∑ i, g x 0 i * riemannUp g x i 0 j 0) = 0 at a
  rw [sum4, h.shape.row _ (by decide)] at a
  simp [h.row_sc] at a
  exact a.resolve_left h.ne.1

lemma trace : (screenR g x).trace = ricci g x 0 0 := by
  change _ = ∑ i, riemannUp g x i 0 i 0
  have : riemannUp g x 0 0 0 0 = 0 := by
    change EE.curl (dChrist g x) 0 0 0 0 + EE.wedge (christ g x) (christ g x) 0 0 0 0 = _
    simp [EE.curl, EE.wedge]
  rw [sum4, h.R3, this, add_zero, zero_add]
  rfl

lemma weyl_eq :
    gram (g x) * screenR g x = screenW g x + (ricci g x 0 0 / 2) • gram (g x) := by
  have hs : schouten g x 0 0 = ricci g x 0 0 / 2 := by
    simp [schouten, EE.schouten, h.shape.row 0 (by decide), ricci, half_real, div_eq_mul_inv,
      mul_comm]
  ext i j
  have a : (gram (g x) * screenR g x) i j = riemann g x (sc i) 0 (sc j) 0 := by
    change _ = ∑ l, g x (sc i) l * riemannUp g x l 0 (sc j) 0
    rw [sum4, h.R3, h.shape.col _ (sc_ne _), zero_mul, mul_zero, add_zero, zero_add]
    rfl
  rw [a]
  change _ = riemann g x (sc i) 0 (sc j) 0 - EE.kul (g x) (schouten g x) (sc i) 0 (sc j) 0 +
    ricci g x 0 0 / 2 * g x (sc i) (sc j)
  rw [EE.kul, hs, h.row_sc, h.shape.col _ (sc_ne _), h.shape.row 0 (by decide)]
  ring

end Cone

namespace Silk

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {n : ℕ}
  {f g : X → Mat n n}

lemma sq {u : X → ℝ} (h : Silk u x) : Silk (fun y => u y ^ 2) x := by
  simpa only [pow_two] using h.mul h

lemma mm (hf : Silk f x) (hg : Silk g x) :
    Silk (fun y => f y * g y) x :=
  (Eventually.and hf hg).mono fun _ h => h.1.matrix_mul h.2

lemma trans (hf : Silk f x) : Silk (fun y => (f y)ᵀ) x :=
  Eventually.mono hf fun _ h => h.matrix_transpose

lemma nonsing (hf : Silk f x) (h : (f x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (f y).det ≠ 0 :=
  hf.cd.matrix_det.continuousAt.eventually_ne h

end Silk

/-! ## The two metrics on the disk -/

lemma silk_z {x} : Silk defZ x :=
  (Silk.all ((sph.contDiff_factor _).comp contDiff_sp)).sub Silk.const

lemma silk_bg {x} : Silk bg x := by
  apply Silk.mat.mpr
  intro i j
  simp only [bg, Matrix.diagonal_apply]
  split_ifs
  · exact Silk.const
  · exact (Silk.all ((sph.contDiff_factor _).comp contDiff_sp)).sq
  · exact Silk.const

lemma metric_bg (x) : IsMetricAt bg x := by
  refine ⟨Cal.niceM_real.mpr silk_bg, .of_forall fun _ => Matrix.isSymm_diagonal _, ?_⟩
  rw [bg, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  intro i _
  split
  · simp
  · exact pow_ne_zero _ (sph.factor_pos _).ne'

lemma zpos {x} (h : 0 < defZ x) : ∀ᶠ y in 𝓝 x, 0 < defZ y :=
  silk_z.ct.eventually (lt_mem_nhds h)

namespace Bench

variable [Bench] {ε : ℝ} {x : V 4}

/-- Disk pencil, in compact normalization. -/
def G (ε : ℝ) : Rep := bg + ε • g₁ + ε ^ 2 • g₂
def phys (ε : ℝ) : Rep := WAction.phys defZ (G ε)

lemma G0 : G 0 = bg := by simp [G]

lemma silk_G (h : 0 < defZ x) :
    Silk (fun p => G p.1 p.2) (ε, x) := by
  have hx := DiskChart.tube_iff.mpr h.le
  have d₁ : Silk g₁ x := Cal.niceM_real.mp (input.fst.smooth _ hx)
  have d₂ : Silk g₂ x := Cal.niceM_real.mp (input.snd.smooth _ hx)
  change Silk (fun p => bg p.2 + p.1 • g₁ p.2 + p.1 ^ 2 • g₂ p.2) (ε, x)
  exact ((silk_bg.comp Silk.id.snd).add (Silk.id.fst.smul (d₁.after Silk.id.snd))).add
    (Silk.id.fst.sq.smul (d₂.after Silk.id.snd))

lemma silk_phys (h : 0 < defZ x) :
    Silk (fun p => phys p.1 p.2) (ε, x) :=
  (((silk_z.sq.inv (pow_ne_zero 2 h.ne')).after Silk.id.snd).smul (silk_G h))

lemma sym_G (h : 0 < defZ x) : (G ε x).IsSymm := by
  have hx := DiskChart.tube_iff.mpr h.le
  change (bg x + ε • g₁ x + ε ^ 2 • g₂ x).IsSymm
  rw [bg]
  exact ((Matrix.isSymm_diagonal _).add ((input.fst.symm _ hx).smul _)).add
    ((input.snd.symm _ hx).smul _)

lemma G_metric (h : 0 < defZ x) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x), IsMetricAt (G p.1) p.2 := by
  have : (G 0 x).det ≠ 0 := G0.symm ▸ (metric_bg x).det_ne
  filter_upwards [(silk_G h).nonsing this, continuousAt_snd.eventually (zpos h)]
    with p hp hz
  exact ⟨Cal.niceM_real.mpr (silk_G hz).right, (zpos hz).mono fun _ v => sym_G v, hp⟩

lemma interior [WAction.Theory] (h : 0 < defZ x) (hg : IsMetricAt (G ε) x) :
    WAction.Interior defZ (G ε) x :=
  WAction.Theory.interior (by simp) silk_z hg h.ne'

lemma frame_G {p} (h : 0 ≤ ESU.z p) :
    SmoothBranching.pull (G ε (ESU.stereo p)) (diskFrame (ESU.stereo p)) = pencil ε p := by
  rw [pencil, Ray.pencil, show ESU.eta = framed bg p from
    (congrFun DoubleTheory.framed_bg p).symm]
  simp only [G, develop_pos h, doubled_pos h, framed_eq (DiskChart.source h), SmoothBranching.pull,
    Pi.add_apply, Pi.smul_apply, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

end Bench

/-! ## Ray coordinates -/

def axis (s : ℝ) : V 4 := s • unit 0

lemma axis₀ (s : ℝ) : axis s 0 = s := by simp [axis, unit]
lemma axis₃ (s : ℝ) : axis s 3 = 0 := by simp [axis, unit]

lemma silk_axis {s} : Silk axis s := Silk.id.smul Silk.const

lemma Silk.coord {x : V 4} (i : Fin 4) : Silk (fun y => y i) x :=
  Silk.pi.mp Silk.id i

namespace Bench

/-- A fixed frame on a fixed inward ray. -/
class Lens [Bench] where
  w : V 3
  e : Fin 2 → V 3
  hw : w ⬝ᵥ w = 1
  inward : 0 < mu q w
  pair : Pair w e
  act : WAction.Theory
  hyp : Hyp.API
  real : Hyp.RealAPI
  algebra : EE.Theory

namespace Lens

attribute [scoped instance] act hyp real algebra

variable [Bench] [Lens] {ε s : ℝ} {x : V 4}

def μ := mu q w
lemma pos : 0 < μ := inward
lemma ne : w ≠ 0 := unit_ne hw

/-- Initial momentum. -/
def aim (x : V 4) := w + x 1 • e 0 + x 2 • e 1

def station (ε : ℝ) (x : V 4) : ESU :=
  (t + x 0 + x 3, (ray ε (x 0) (aim x)).1)

/-- Map to the disk; time, two launch parameters and a time offset. -/
def photo (ε : ℝ) (x : V 4) : V 4 := ESU.stereo (station ε x)

def J (ε : ℝ) := Cal.Jac (photo ε)

/-- Pulled physical metric. -/
def M (ε : ℝ) : Rep := EE.Spot.pull (photo ε) (phys ε)

lemma M_eq : M ε x = (J ε x)ᵀ * phys ε (photo ε x) * J ε x := by
  rfl

lemma silk_aim : Silk aim x :=
  (Silk.const.add ((Silk.coord 1).smul Silk.const)).add ((Silk.coord 2).smul Silk.const)

lemma aim_axis : aim (axis s) = w := by simp [aim, axis, unit]

/-- Part of the domain in which we have regularity. -/
structure Vis (ε : ℝ) (x : V 4) : Prop where
  good : Ok ε
  live : aim x ≠ 0
  tall : 0 < ESU.z (station ε x)

namespace Vis

variable (h : Vis ε x)
include h

lemma src : station ε x ∈ ESU.stereo.source := DiskChart.source h.tall.le

lemma silk_station :
    Silk (fun p => Ray.incl (station p.1 p.2)) (ε, x) := by
  change Silk (fun p => (t + p.2 0 + p.2 3, Q p.1 (p.2 0) (aim p.2))) (ε, x)
  have d : Silk (fun p => ((p.1, p.2 0), aim p.2)) (ε, x) :=
    ((Silk.id.fst.prod ((Silk.coord 0).comp Silk.id.snd)).prod (silk_aim.comp Silk.id.snd))
  have q0 := (silk_Q (s := x 0) h.good h.live).after d
  exact ((Silk.const.add ((Silk.coord 0).comp Silk.id.snd)).add
    ((Silk.coord 3).comp Silk.id.snd)).prod q0

lemma ev : ∀ᶠ p in 𝓝 (ε, x), Vis p.1 p.2 := by
  have c : Silk (fun p => ESU.z (station p.1 p.2)) (ε, x) := h.silk_station.snd.lin reL
  filter_upwards [continuousAt_fst.eventually h.good.ev,
    (silk_aim.comp Silk.id.snd).ct.eventually_ne h.live,
    c.ct.eventually (lt_mem_nhds h.tall)] with _ a b c
  exact ⟨a, b, c⟩

lemma cd_read : ContDiffAt ℝ ∞ (Ray.lift ESU.stereo) (Ray.incl (station ε x)) :=
  Ray.cd_lift_incl (ESU.isChart_stereo.cdAt h.src).cmAt

lemma silk_photo : Silk (fun p => photo p.1 p.2) (ε, x) := by
  refine h.ev.mono fun p hp => ?_
  refine (hp.cd_read.comp p hp.silk_station.cd).congr_of_eventuallyEq ?_
  exact .of_forall fun _ => (Ray.lift_incl ..).symm

lemma silk_J : Silk (fun p => J p.1 p.2) (ε, x) := by
  apply Silk.mat.mpr
  intro i j
  exact (Silk.pi.mp h.silk_photo i).DR.app (Silk.const (a := unit j))

lemma height : defZ (photo ε x) = ESU.z (station ε x) := DiskChart.z_stereo h.src
lemma inside : 0 < defZ (photo ε x) := h.height.symm ▸ h.tall

lemma silk_M : Silk (fun p => M p.1 p.2) (ε, x) := by
  simp only [M_eq]
  have d := (silk_phys (ε := ε) h.inside).after (Silk.id.fst.prod h.silk_photo)
  exact (h.silk_J.trans.mm d).mm h.silk_J

end Vis

/-- A column of the station map in the chosen frame. -/
def Col (ε : ℝ) (x : V 4) (i : Fin 4) (v : V 4) : Prop :=
  HasDerivAt (fun s : ℝ => Ray.incl (station ε (x + s • unit i)))
    (Ray.boxFrame (station ε x) v) 0

namespace Vis

variable (h : Vis ε x)
include h

lemma col0 : Col ε x 0 (K ε (x 0) (aim x)) := by
  have a := speed (s := x 0) h.good h.live
  have b : HasDerivAt (fun s => Q ε (x 0 + s) (aim x))
      (Ray.frame (Q ε (x 0) (aim x)) (space (K ε (x 0) (aim x)))) 0 := by
    exact HasDerivAt.comp_const_add (f := fun r => Q ε r (aim x)) (x 0) 0 (by simpa using a)
  unfold Col Ray.boxFrame
  rw [K_time h.good h.live]
  refine ((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_add t).add_const (x 3)
    |>.prodMk b).congr_of_eventuallyEq ?_
  refine .of_forall fun s => ?_
  simp [Ray.incl, station, aim, unit, Q]

lemma col_sc (i) : Col ε x (sc i) (vecT 0 (Y ε (x 0) (aim x) (e i))) := by
  unfold Col Ray.boxFrame
  rw [vecT_zero, space_vecT, show (station ε x).2.1 = Q ε (x 0) (aim x) from rfl,
    frame_Y h.good h.live]
  have d := (silk_Q (s := x 0) h.good h.live).right.lineD (e i)
  refine ((hasDerivAt_const _ (t + x 0 + x 3)).prodMk d).congr_of_eventuallyEq ?_
  refine .of_forall fun s => ?_
  have b : aim (x + s • unit (sc i)) = aim x + s • e i := by
    fin_cases i <;> simp [aim, sc, unit, add_smul] <;> abel
  have : (0 : Fin 4) ≠ sc i := by fin_cases i <;> decide
  simp only [station, Ray.incl, b]
  simp [unit, this, (sc_ne i).symm, Q]

omit h in
lemma col3 : Col ε x 3 (vecT 1 0) := by
  unfold Col Ray.boxFrame
  rw [vecT_zero, space_vecT, Ray.frame_zero]
  refine ((((hasDerivAt_id' (0 : ℝ)).const_add (x 3)).const_add (t + x 0)).prodMk
    (hasDerivAt_const _ (Q ε (x 0) (aim x)))).congr_of_eventuallyEq ?_
  refine .of_forall fun s => ?_
  simp [Ray.incl, station, aim, unit, Q]

variable {i j : Fin 4} {u v : V 4}

lemma jac_col (c : Col ε x i u) :
    (J ε x).col i = diskFrame (photo ε x) *ᵥ u := by
  have d : Silk (photo ε) x := h.silk_photo.right
  have hj : (J ε x).col i = fderiv ℝ (photo ε) x (unit i) :=
    funext fun j => (Cal.SmoothNear.fderiv_pi d (unit i) j).symm
  have df := h.cd_read.differentiableAt (by simp)
  have e := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 c (by simp)
  have m : fderiv ℝ (photo ε) x (unit i) =
      mderiv ESU ESU.stereo (station ε x) (ESU.frame (station ε x) *ᵥ u) := by
    rw [← Ray.mderiv_lift df]
    refine (d.lineD _).unique (e.congr_of_eventuallyEq ?_)
    exact .of_forall fun _ => (Ray.lift_incl ..).symm
  rw [hj, m, diskFrame, photo]
  simp only [ESU.stereo.left_inv h.src]
  rw [← Matrix.mulVec_mulVec, jac_mulVec_eq_mderiv]
  rfl

lemma sym : (M ε x).IsSymm :=
  DiskChart.pull_symm _ _ ((sym_G h.inside).smul _)

lemma value (c : Col ε x i u) (d : Col ε x j v) (slice : x 3 = 0 ∨ ε = 0) :
    M ε x i j = ((ESU.z (station ε x)) ^ 2)⁻¹ * (u ⬝ᵥ P ε (x 0) (aim x) *ᵥ v) := by
  have p : P ε (x 0) (aim x) = SmoothBranching.pull (G ε (photo ε x)) (diskFrame (photo ε x)) := by
    rw [photo, frame_G h.tall.le]
    rcases slice with a | rfl
    · simp [P, station, a]
    · rw [P_zero, pencil_zero]; rfl
  rw [M_eq, mul_assoc]
  change (J ε x).col i ⬝ᵥ phys ε (photo ε x) *ᵥ (J ε x).col j = _
  rw [h.jac_col c, h.jac_col d, phys, WAction.phys, h.height, Matrix.smul_mulVec,
    dotProduct_smul, p, SmoothBranching.pull, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose, smul_eq_mul]

lemma M00 (slice : x 3 = 0 ∨ ε = 0) : M ε x 0 0 = 0 := by
  rw [h.value h.col0 h.col0 slice, null h.good, mul_zero]

lemma shape (slice : x 3 = 0) : Shape (M ε x) := by
  have u i : M ε x 0 (sc i) = 0 := by
    rw [h.sym.apply, h.value (h.col_sc i) h.col0 (.inl slice), null_Y h.good h.live, mul_zero]
  refine ⟨h.sym, ?_⟩
  intro i hi
  fin_cases i
  exact h.M00 (.inl slice)
  exact u 0
  exact u 1
  contradiction

end Vis

/-! ### On-axis fields -/

def z (ε s : ℝ) : ℝ := reQ (Q ε s w)
def bars (ε s : ℝ) (i : Fin 2) := Y ε s w (e i)
/-- Physical normalized screen at this station (in the compact frame). -/
def image (ε s : ℝ) (i : Fin 2) := (z ε s)⁻¹ • bars ε s i

def base (s : ℝ) (i : Fin 2) := μ⁻¹ • axes q w s (e i)

/-- On-axis physical screen Gram matrix. -/
def H (ε s : ℝ) := gram (M ε (axis s))
/-- On-axis optical endomorphism. -/
def L (ε s : ℝ) := rayshape (M ε) (axis s)
def rate (ε s : ℝ) := inaff (M ε) (axis s)
def tidalR (ε s : ℝ) := screenR (M ε) (axis s)

lemma axis_station :
    station ε (axis s) = (t + s, (ray ε s w).1) := by
  simp [station, axis₀, axis₃, aim_axis]

lemma axis_z : ESU.z (station ε (axis s)) = z ε s := by rw [axis_station]; rfl

lemma z0 : z 0 s = μ * Real.sin s := z_zero hw
lemma bars0 (i) : bars 0 s i = Real.sin s • axes q w s (e i) := Y_zero hw (pair.perp i)

lemma image0 (hs : Real.sin s ≠ 0) (i) : image 0 s i = base s i := by
  rw [image, z0, bars0, ← mul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hs, mul_one, base]

lemma H_eq (h : Vis ε (axis s)) (i j) :
    H ε s i j = vecT 0 (image ε s i) ⬝ᵥ P ε s w *ᵥ vecT 0 (image ε s j) := by
  change M ε (axis s) _ _ = _
  rw [h.value (h.col_sc i) (h.col_sc j) (.inl (axis₃ _)), axis₀, aim_axis, axis_z]
  simp [image, bars, Ray.vecT_smul_zero, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    sq, ← mul_assoc]

lemma base_dot (i j) :
    base s i ⬝ᵥ base s j = ((μ ^ 2)⁻¹ • (1 : Mat 2 2)) i j := by
  rw [base, base, smul_dotProduct, dotProduct_smul, axes_dot hw (pair.perp i) (pair.perp j),
    pair.dot]
  simp [Matrix.one_apply, sq]

/-- Interior time. -/
def Open (s : ℝ) : Prop := s ∈ Ioo 0 π

namespace Open

variable (hs : Open s)
include hs

omit [Bench] [Lens] in
lemma sin_pos : 0 < Real.sin s := Real.sin_pos_of_mem_Ioo hs

omit [Bench] [Lens] in
lemma ev : ∀ᶠ r in 𝓝 s, Open r := Ioo_mem_nhds hs.1 hs.2

lemma vis : Vis 0 (axis s) :=
  ⟨ok, aim_axis.symm ▸ ne, by rw [axis_z, z0]; exact mul_pos pos hs.sin_pos⟩

lemma H0 : H 0 s = (μ ^ 2)⁻¹ • (1 : Mat 2 2) := by
  ext i j
  rw [H_eq hs.vis, image0 hs.sin_pos.ne', image0 hs.sin_pos.ne', P_zero, Ray.eta_vecT,
    Ray.dot_vecT, zero_mul, zero_add, space_vecT, base_dot]

lemma cross : M 0 (axis s) 0 3 = -((μ * Real.sin s) ^ 2)⁻¹ := by
  rw [hs.vis.value hs.vis.col0 Vis.col3 (.inr rfl), axis_z, z0, aim_axis, K_zero hw, P_zero,
    Ray.eta_vecT, Ray.dot_vecT, space_vecT, vecT_zero, dotProduct_zero]
  ring

lemma det : (M 0 (axis s)).det ≠ 0 := by
  have g := hs.vis.shape (axis₃ s)
  rw [g.det, hs.cross, ← H, hs.H0, Matrix.det_smul, Matrix.det_one]
  have := hs.sin_pos
  have := pos
  simp only [neg_sq]
  exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)

end Open

/-- Interior regime for the exact metric. -/
structure Sharp (ε s : ℝ) : Prop where
  vis : Vis ε (axis s)
  det : (M ε (axis s)).det ≠ 0
  metric : IsMetricAt (G ε) (photo ε (axis s))

lemma Open.sharp_near (hs : Open s) : ∀ᶠ ε in 𝓝 0, Sharp ε s := by
  have m : Tendsto (fun ε => (ε, axis s)) (𝓝 0) (𝓝 ((0 : ℝ), axis s)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [m.eventually hs.vis.ev, m.eventually (hs.vis.silk_M.nonsing hs.det),
    (continuousAt_id.prodMk_nhds hs.vis.silk_photo.left.ct).eventually (G_metric hs.vis.inside)]
    with ε a b c
  exact ⟨a, b, c⟩

lemma Open.sharp (hs : Open s) : Sharp 0 s := hs.sharp_near.self_of_nhds

namespace Sharp

variable (h : Sharp ε s)
include h

lemma chart : IsChartAt (photo ε) (axis s) := by
  refine ⟨Cal.niceV_real.mpr h.vis.silk_photo.right, ?_⟩
  have hh := h.det
  rw [M_eq, Matrix.det_mul] at hh
  exact (mul_ne_zero_iff.mp hh).2

lemma interior_disk : WAction.Interior defZ (G ε) (photo ε (axis s)) :=
  interior h.vis.inside h.metric

lemma cone : Cone (M ε) (axis s) := by
  refine ⟨h.interior_disk.phys_metric.pull h.chart, ?_⟩
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually h.vis.ev]
    with y hy hd
  exact hy.shape (hd.trans (axis₃ _))

omit [Bench] [Lens] h in
lemma joint {f : ℝ → V 4 → ℝ} {x} :
    Cal.niceJoint f ε x ↔ Silk (fun p => f p.1 p.2) (ε, x) :=
  Cal.niceJoint_real

omit [Bench] [Lens] h in
lemma jointM {f : ℝ → Rep} {x} :
    Cal.niceJointM f ε x ↔ Silk (fun p => f p.1 p.2) (ε, x) :=
  Cal.niceJointM_real

omit [Bench] [Lens] h in
private lemma along {f : ℝ → V 4 → ℝ} (d : Cal.niceJoint f ε (axis s)) :
    Silk (fun p => f p.1 (axis p.2)) (ε, s) :=
  (joint.mp d).after (Silk.id.fst.prod (silk_axis.comp Silk.id.snd))

lemma silk_gamma (i j k) :
    Silk (fun p => christ (M p.1) (axis p.2) i j k) (ε, s) := by
  have hm : Cal.niceJointM M ε (axis s) := jointM.mpr h.vis.silk_M
  exact along (f := fun u y => christ (M u) y i j k) (niceJoint_christ hm h.det i j k)

lemma silk_L : Silk (fun p => L p.1 p.2) (ε, s) :=
  Silk.mat.mpr fun i j => h.silk_gamma (sc i) (sc j) 0

lemma silk_rate : Silk (fun p => rate p.1 p.2) (ε, s) := h.silk_gamma 0 0 0

omit [Bench] [Lens] h in
lemma axis_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → V 4 → E) (d : Silk (fun p => f p.1 p.2) (ε, axis s)) :
    Silk (fun p => f p.1 (axis p.2)) (ε, s) :=
  d.after (Silk.id.fst.prod (silk_axis.comp Silk.id.snd))

lemma silk_H : Silk (fun p => H p.1 p.2) (ε, s) := by
  have d := axis_comp M h.vis.silk_M
  exact Silk.mat.mpr fun i j => Silk.mat.mp d (sc i) (sc j)

omit [Bench] [Lens] h in
lemma d_axis {f : V 4 → ℝ} (d : Silk f (axis s)) :
    HasDerivAt (fun u => f (axis u)) (Cal.D 0 f (axis s)) s := by
  have v : HasDerivAt axis (unit 0) s := by
    simpa only [one_smul] using! (hasDerivAt_id' s).smul_const (unit 0)
  exact d.diff.hasFDerivAt.comp_hasDerivAt _ v

omit [Bench] [Lens] h in
lemma d_mat {f : ℝ → Mat 2 2} {v : Mat 2 2}
    (d : ∀ i j, HasDerivAt (fun u => f u i j) (v i j) s) :
    HasDerivAt f v s :=
  show HasDerivAt (fun u i j => f u i j) (fun i j => v i j) s from
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (d i)

lemma strain : H ε s * L ε s = (2 : ℝ)⁻¹ • deriv (H ε) s := by
  have d : HasDerivAt (H ε) (gram (dm (M ε) (axis s) 0)) s :=
    d_mat (fun i j => d_axis (Silk.mat.mp h.vis.silk_M.right (sc i) (sc j)))
  rw [d.deriv]
  exact h.cone.strain

lemma riccati :
    deriv (L ε) s = rate ε s • L ε s - L ε s * L ε s - tidalR ε s := by
  have d : HasDerivAt (L ε) (dm (rayshape (M ε)) (axis s) 0) s :=
    d_mat (fun i j => d_axis (h.cone.metric.nice_christ (sc i) (sc j) 0))
  exact d.deriv.trans h.cone.riccati

end Sharp

namespace Open

variable (hs : Open s)
include hs

lemma L0 : L 0 s = 0 := by
  have e : H 0 =ᶠ[𝓝 s] fun _ => (μ ^ 2)⁻¹ • (1 : Mat 2 2) := hs.ev.mono fun _ hr => hr.H0
  have a := hs.sharp.strain
  rw [hs.H0, smul_mul_assoc, one_mul, e.deriv_eq, deriv_const, smul_zero] at a
  exact (smul_eq_zero.mp a).resolve_left (by have := pos; positivity)

lemma rate0 : rate 0 s = -(2 * Real.cos s) / Real.sin s := by
  have e0 : (fun x => M 0 x 0 0) =ᶠ[𝓝 (axis s)] fun _ => (0 : ℝ) :=
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually hs.vis.ev).mono
      fun _ hy => hy.M00 (.inr rfl)
  have d0 : dm (M 0) (axis s) 3 0 0 = 0 := by
    change Cal.D 3 (fun x => M 0 x 0 0) (axis s) = 0
    rw [Cal.D_real, e0.fderiv_eq]
    simp
  have d := Sharp.d_axis (Silk.mat.mp hs.vis.silk_M.right 0 3)
  change HasDerivAt (fun u => M 0 (axis u) 0 3) (dm (M 0) (axis s) 0 0 3) s at d
  have ps := hs.sin_pos
  have pm := pos
  have dh := ((((Real.hasDerivAt_sin s).const_mul μ).pow 2).inv
    (show (μ * Real.sin s) ^ 2 ≠ 0 from by positivity)).neg
  have v := d.unique (dh.congr_of_eventuallyEq (hs.ev.mono fun _ hy => hy.cross))
  apply mul_left_cancel₀ hs.sharp.cone.ne.1
  rw [rate, hs.sharp.cone.speed, d0, v, hs.cross]
  dsimp
  field_simp
  ring

end Open
end Lens
end Bench

/-! ## Vacuum expansions

First on the disk in fixed coordinates; then along our moving ray chart. -/

lemma weyl_phys [EE.Theory] {g : Rep} {x} (h : IsMetricAt g x) (hz : defZ x ≠ 0) :
    weyl (WAction.phys defZ g) x = (defZ x ^ 2)⁻¹ • weyl g x := by
  have : WAction.phys defZ g = scale defZ g := by
    funext x
    rw [scale, inv_pow]
    rfl
  rw [this, weyl_scale silk_z hz h (by simp), inv_pow]

lemma empty [Hyp.API] [WAction.Theory] [EE.Theory] {x} (hz : defZ x ≠ 0) :
    WAction.N defZ bg x = 0 ∧ weyl bg x = 0 := by
  have hd := WAction.Theory.interior (by simp) silk_z (metric_bg x) hz
  have G : WAction.phys defZ bg = Hyp.G := rfl
  have hg := hd.phys_metric
  rw [G] at hg
  have ric : ricci Hyp.G x = (-3 : ℝ) • Hyp.G x := Hyp.API.ricci_G hz
  constructor
  · rw [hd.phys_N, G, ric]
    simp
  have scal : scalar Hyp.G x = -12 := by
    change EE.pair _ (ricci Hyp.G x) = _
    rw [ric, EE.pair_smul, hg.isMetric.pair_inv_self]
    norm_num
  have sch : schouten Hyp.G x = (-(2 : ℝ)⁻¹) • Hyp.G x := by
    change (EE.half : ℝ) • ricci Hyp.G x - (_ * scalar Hyp.G x) • _ = _
    rw [half_real, scal, ric, ← mul_smul, ← sub_smul]
    norm_num
  apply smul_right_injective _ (inv_ne_zero (pow_ne_zero 2 hz))
  dsimp only
  rw [← weyl_phys (metric_bg x) hz, G, smul_zero]
  funext i j k l
  change riemann Hyp.G x i j k l - EE.kul (Hyp.G x) (schouten Hyp.G x) i j k l = 0
  rw [Hyp.API.riemann_G hz, EE.kul, sch]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

lemma Silk.dot {f : ℝ → Mat 4 4} {t} (hf : Silk f t) :
    Cal.dotM f t = deriv f t :=
  Cal.dotM_real (Cal.niceAtM_real.mpr hf)

lemma Silk.dot2 {f : ℝ → Mat 4 4} {t} (hf : Silk f t) :
    Cal.dotM (Cal.dotM f) t = deriv (deriv f) t := by
  have e : Cal.dotM f =ᶠ[𝓝 t] deriv f := hf.ev.mono fun _ h => h.dot
  rw [(hf.der.congr e.symm).dot, e.deriv_eq]

namespace Bench

variable [Bench] {x : V 4}

lemma vel (ε : ℝ) :
    WAction.vel G ε = g₁ + (2 * ε) • g₂ := by
  funext x
  have h : Silk (fun δ => G δ x) ε :=
    (Silk.const.add (Silk.id.smul Silk.const)).add (Silk.id.sq.smul Silk.const)
  have d := (((hasDerivAt_id' ε).smul_const (g₁ x)).const_add (bg x)).add
    (((hasDerivAt_id' ε).pow 2).smul_const (g₂ x))
  rw [WAction.vel, h.dot]
  simpa using! d.deriv

lemma vel0 : WAction.vel G 0 = g₁ := by simp [vel]

lemma acc : WAction.vel (WAction.vel G) 0 = (2 : ℝ) • g₂ := by
  rw [funext vel]
  funext x
  have h : Silk (fun δ : ℝ => g₁ x + (2 * δ) • g₂ x) 0 :=
    Silk.const.add ((Silk.const.mul Silk.id).smul Silk.const)
  have d := ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).smul_const (g₂ x)).const_add (g₁ x))
  change Cal.dotM _ 0 = (2 : ℝ) • g₂ x
  exact h.dot.trans (by simpa using! d.deriv)

lemma jointG (h : 0 < defZ x) : Cal.niceJointM G 0 x :=
  Lens.Sharp.jointM.mpr (silk_G h)

lemma detG : (G 0 x).det ≠ 0 := G0.symm ▸ (metric_bg x).det_ne

omit [Bench] in
lemma jzero : Cal.niceJoint (0 : ℝ → V 4 → ℝ) 0 x :=
  Lens.Sharp.joint.mpr Silk.const

lemma silkN (h : 0 < defZ x) :
    Silk (fun p => WAction.N defZ (G p.1) p.2) (0, x) :=
  Lens.Sharp.jointM.mp (WAction.niceJoint_T .ric silk_z jzero (jointG h) detG)

variable [Hyp.API] [WAction.Theory] [EE.Theory]

lemma headN (h : 0 < defZ x) :
    Head 2 (fun ε => WAction.N defZ (G ε) x) 0 := by
  have u : Silk (fun ε => WAction.N defZ (G ε) x) 0 := (silkN h).left
  refine (u.h2 (G0.symm ▸ (empty h.ne').1) ?_).eq ?_
  · rw [← u.dot, WAction.dotM_N defZ (jointG h) detG, G0, vel0, input.one _ h]
  · have e := WAction.dotM2_T .ric silk_z jzero
      (WAction.eventually_moves_zero (jointG h) detG)
    rw [G0, vel0, acc] at e
    change Cal.dotM (Cal.dotM fun ε => WAction.N defZ (G ε) x) 0 =
      WAction.d2N defZ bg g₁ g₁ x + WAction.dN defZ bg ((2 : ℝ) • g₂) x at e
    have sm : WAction.dN defZ bg ((2 : ℝ) • g₂) x = (2 : ℝ) • WAction.dN defZ bg g₂ x :=
      (WAction.dN_slot defZ bg x).smul 2
        (input.snd.smooth _ (DiskChart.tube_iff.mpr h.le))
    rw [u.dot2, sm, input.two x h] at e
    simp [pick, e]

lemma leadN (h : 0 < defZ x) :
    Lead 2 (fun p => WAction.N defZ (G p.1) p.2) (fun _ => 0) x :=
  ⟨silkN h, (zpos h).mono fun _ hy => headN hy⟩

def wave (x : V 4) := defZ x • WCart.disk x (color a (ESU.stereo.symm x))

lemma leadW (h : 0 < defZ x) (i j k l) :
    Lead 1 (fun p => weyl (G p.1) p.2 i j k l) (fun y => wave y i j k l) x := by
  have silk {x} (h : 0 < defZ x) :
      Silk (fun p => weyl (G p.1) p.2 i j k l) (0, x) :=
    Lens.Sharp.joint.mp (niceJoint_weyl (jointG h) detG i j k l)
  refine ⟨silk h, (zpos h).mono fun y hy => ?_⟩
  refine ((silk hy).left.h1 ?_).eq ?_
  · rw [G0, (empty hy.ne').2]
    rfl
  · change deriv (fun ε => weyl (G ε) y i j k l) 0 = _
    rw [← Cal.dot_real, dot_weyl (jointG hy) detG]
    change linWeyl (G 0) (WAction.vel G 0) y i j k l = _
    rw [G0, vel0, input.wave y hy, wave]

end Bench

namespace Head

lemma sum {ι : Type} [Fintype ι] {f : ℝ → ι → ℝ} {a : ι → ℝ} {n}
    (h : ∀ i, Head n (fun ε => f ε i) (a i)) :
    Head n (fun ε => ∑ i, f ε i) (∑ i, a i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simpa using (zero (E := ℝ) (n := n))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma mm {k : ℕ} {f g : ℝ → Mat k k} {a b} {n m}
    (hf : Head n f a) (hg : Head m g b) :
    Head (n + m) (fun ε => f ε * g ε) (a * b) :=
  hf.bi hg (biCL (LinearMap.mul _ _))

end Head

/-! ### Weyl evaluation -/

section

variable (A : Mat 4 4) (W : WCart.R4 ℝ) (u v y z : V 4)

private abbrev I := Fin 4 × Fin 4 × Fin 4 × Fin 4

private lemma eval_eq :
    evaluate W u v y z = ∑ i : I, u i.1 * v i.2.1 * y i.2.2.1 * z i.2.2.2 *
      W i.1 i.2.1 i.2.2.1 i.2.2.2 := by
  simp [Fintype.sum_prod_type, evaluate]

private lemma pf_eval (a b c d) :
    EE.pullFour A W a b c d = evaluate W (A.col a) (A.col b) (A.col c) (A.col d) := rfl

lemma eval_pf :
    evaluate (EE.pullFour A W) u v y z =
      evaluate W (A *ᵥ u) (A *ᵥ v) (A *ᵥ y) (A *ᵥ z) := by
  simp only [eval_eq, pf_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type, Matrix.col_apply, Matrix.mulVec, dotProduct]
  simp only [mul_assoc]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma eval_smul (r : ℝ) :
    evaluate W (r • u) v (r • y) z = r ^ 2 * evaluate W u v y z := by
  simp only [eval_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

namespace Bench.Lens

variable [Bench] [Lens] {ε s : ℝ}

lemma Sharp.ric_eq (h : Sharp ε s) :
    ricci (M ε) (axis s) 0 0 =
      ((defZ (photo ε (axis s))) ^ 2)⁻¹ *
      ((J ε (axis s))ᵀ * WAction.N defZ (G ε) (photo ε (axis s)) * J ε (axis s)) 0 0 := by
  have v := h.chart.ricci_pull h.interior_disk.phys_metric
  change ricci (M ε) (axis s) =
    (J ε (axis s))ᵀ * ricci (phys ε) (photo ε (axis s)) * J ε (axis s) at v
  rw [h.interior_disk.phys_N, ← phys]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, ← v, ← M_eq,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h.cone.shape.row 0 (by decide), mul_zero,
    add_zero]
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ h.vis.inside.ne')]

lemma Sharp.weyl_eq (h : Sharp ε s) :
    weyl (M ε) (axis s) =
      ((defZ (photo ε (axis s))) ^ 2)⁻¹ •
      EE.pullFour (J ε (axis s)) (weyl (G ε) (photo ε (axis s))) := by
  have u := h.chart.weyl_pull h.interior_disk.phys_metric
  rw [weyl_phys h.metric h.vis.inside.ne', EE.pullFour_smul] at u
  exact u

namespace Open

variable (hs : Open s)
include hs

lemma headZ :
    Head 0 (fun ε => ((defZ (photo ε (axis s))) ^ 2)⁻¹)
      (((defZ (photo 0 (axis s))) ^ 2)⁻¹) :=
  ((silk_z.sq.inv (pow_ne_zero 2 hs.vis.inside.ne')).after hs.vis.silk_photo.left).h0

lemma ric : Head 2 (fun ε => ricci (M ε) (axis s) 0 0) 0 := by
  have f := hs.vis.silk_J.left
  have n := (leadN hs.vis.inside).path hs.vis.silk_photo.left.ct
  have d := hs.headZ.mul (Head.mat.mp ((f.trans.h0.mm n).mm f.h0) 0 0)
  exact (d.congr (hs.sharp_near.mono fun _ h => h.ric_eq.symm)).eq (by simp)

lemma pf (i j k l) :
    Head 1 (fun ε => EE.pullFour (J ε (axis s)) (weyl (G ε) (photo ε (axis s))) i j k l)
      (EE.pullFour (J 0 (axis s)) (wave (photo 0 (axis s))) i j k l) := by
  unfold EE.pullFour
  refine Head.sum fun a => Head.sum fun b => Head.sum fun c => Head.sum fun d => ?_
  have h := Head.mat.mp hs.vis.silk_J.left.h0
  exact ((((h a i).mul (h b j)).mul (h c k)).mul (h d l)).mul
    ((leadW hs.vis.inside a b c d).path hs.vis.silk_photo.left.ct)

lemma frame :
    diskFrame (photo 0 (axis s)) = Hyp.frame (photo 0 (axis s)) := by
  rw [photo, diskFrame]
  simp only [ESU.stereo.left_inv hs.vis.src]
  exact Hyp.frame_stereo hs.vis.src

lemma photo_wave :
    wave (photo 0 (axis s)) =
      (μ * Real.sin s) • EE.pullFour (Hyp.coframe (photo 0 (axis s)))
        (color a (t + s, path q w s)) := by
  have p : ESU.stereo.symm (photo 0 (axis s)) = (t + s, path q w s) := by
    rw [photo, ESU.stereo.left_inv hs.vis.src, axis_station, ray_zero hw]
  rw [wave, p, hs.vis.height, axis_z, z0]
  rfl

lemma pf_eval (i j) :
    EE.pullFour (J 0 (axis s)) (wave (photo 0 (axis s))) (sc i) 0 (sc j) 0 =
      Real.sin s ^ 2 * tidal a t q w e s i j := by
  have col {i v} (c : Col 0 (axis s) i v) :
      Hyp.coframe (photo 0 (axis s)) *ᵥ (J 0 (axis s)).col i = v := by
    rw [hs.vis.jac_col c, hs.frame, Matrix.mulVec_mulVec, Hyp.co_frame, Matrix.one_mulVec]
  rw [hs.photo_wave, EE.pullFour_smul]
  simp only [Pi.smul_apply]
  rw [Chord.pf_eval, eval_pf, col hs.vis.col0, col (hs.vis.col_sc i), col (hs.vis.col_sc j),
    axis₀, aim_axis, K_zero hw, Y_zero hw (pair.perp i), Y_zero hw (pair.perp j),
    Ray.vecT_smul_zero, Ray.vecT_smul_zero, eval_smul]
  exact mul_left_comm _ _ _

lemma W :
    Head 1 (fun ε => screenW (M ε) (axis s)) ((μ ^ 2)⁻¹ • tidal a t q w e s) := by
  apply Head.mat.mpr
  intro i j
  refine ((hs.headZ.mul (hs.pf (sc i) 0 (sc j) 0)).congr ?_).eq ?_
  · refine hs.sharp_near.mono fun ε h => ?_
    change _ = weyl (M ε) (axis s) _ _ _ _
    rw [h.weyl_eq]
    rfl
  · rw [hs.pf_eval, hs.vis.height, axis_z, z0, mul_pow, mul_inv, mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero _ hs.sin_pos.ne')]
    rfl

lemma HR :
    Head 1 (fun ε => H ε s * tidalR ε s) ((μ ^ 2)⁻¹ • tidal a t q w e s) := by
  have c : Head 0 (fun _ => (2 : ℝ)⁻¹) _ := Silk.const.h0
  have r := (hs.ric.lower (by decide : 1 < 2)).mul c
  refine ((hs.W.add (r.smul hs.sharp.silk_H.left.h0)).congr ?_).eq (by simp)
  refine hs.sharp_near.mono fun ε h => ?_
  dsimp only
  rw [H, tidalR, h.cone.weyl_eq, div_eq_mul_inv]

end Open
end Bench.Lens

lemma Silk.mi {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X → Mat 2 2} (hf : Silk f x) (hd : (f x).det ≠ 0) :
    Silk (fun y => (f y)⁻¹) x :=
  (hf.ev.and (hf.nonsing hd)).mono fun _ h => h.1.cd.matrix_inv h.2

namespace Bench.Lens

variable [Bench] [Lens] {s : ℝ}

lemma Sharp.unitH {ε} (h : Sharp ε s) : IsUnit (H ε s).det :=
  isUnit_iff_ne_zero.mpr h.cone.ne.2

namespace Open

lemma invH (hs : Open s) :
    Head 0 (fun ε => (H ε s)⁻¹) (μ ^ 2 • 1) := by
  refine (hs.sharp.silk_H.left.mi hs.sharp.unitH.ne_zero).h0.eq ?_
  apply Matrix.inv_eq_right_inv
  rw [hs.H0, smul_mul_assoc, one_mul, inv_smul_smul₀ (pow_ne_zero _ pos.ne')]

/-- Curvature expansion: linear term and vanishing trace through second order. -/
lemma R (hs : Open s) :
    Head 1 (fun ε => tidalR ε s) (tidal a t q w e s) := by
  refine ((hs.invH.mm hs.HR).congr ?_).eq ?_
  · refine hs.sharp_near.mono fun ε h => ?_
    dsimp only
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ h.unitH, one_mul]
  · rw [smul_mul_assoc, one_mul, smul_inv_smul₀ (pow_ne_zero _ pos.ne')]

lemma trR (hs : Open s) : Head 2 (fun ε => (tidalR ε s).trace) 0 :=
  hs.ric.congr (hs.sharp_near.mono fun _ h => h.cone.trace.symm)

end Open
end Bench.Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Chord
