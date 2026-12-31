module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse.Tap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKCurlbackAPI

/-!
# Driving the beacon

We apply the representation to the *full* cosmological curvature
linearization. The desired chiral Weyl field is furnished
by Curlback. Under inversion composed with time-half-period it
exchanges with its other chirality (orientation-reversing frame
rotation). Combined with wall matching this lets us meet the
`Ray` seam condition.

The Chord readings are in bare frames. At the center their real
parts give the desired electric components. For Hessians there
is a purely algebraic lower-order correction to this (`tint`):
the frame itself varies and we must covariantize. Here we also
use inversion symmetry (at fixed time).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

variable [FluxTheory] [TT.KTheory] [Diamond.ZoomAPI] [InstallTheory] [WallMotionTheory]
  [DiracTheory] [WAction.Theory] [Ward.KStripTheory]

variable [EE.Theory] [Ward.CurlbackTheory] [FG.Theory]

variable {j H : Disk K K} {x : KV 4}

open Ext.EE.Spot
abbrev flipMat := Ward.invMat
abbrev flip (t : K) := Hyp.transform t (-1 : Collar.M3 K)

theorem orth : (-1 : Collar.M3 K)ᵀ * -1 = 1 := by simp

theorem border : Collar.border (-1) = flipMat := by
  ext i j : 1; refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [flipMat, Ward.invMat, Matrix.diagonal_apply, Collar.border, Collar.block, put, Matrix.one_apply]
  · exact (Fin.succ_ne_zero _).symm
  · split <;> simp

theorem transpose_flip : flipMatᵀ = flipMat := Matrix.diagonal_transpose _

theorem flip_twice : flipMat * flipMat = 1 := by
  simp only [flipMat,Ward.invMat,Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem flip_chart (t x) : IsChartAt (flip t) x := by
  refine ⟨Hyp.nice_transform _ _ _, ?_⟩
  have e := congrArg Matrix.det flip_twice; rw [Matrix.det_mul, Matrix.det_one] at e
  rw [Hyp.jac_transform, border]; exact left_ne_zero_of_mul_eq_one e

theorem jac_flip (t x) : EE.Spot.jac K (flip t) x = flipMat := by
  rw [EE.Spot.jac, Hyp.jac_transform, border]; rfl

theorem flip_z (t x) : z (flip t x) = z x := Hyp.z_transform orth ..

theorem flip_bg (t) : EE.Spot.pull (flip t) kBg = kBg := by
  funext x
  rw [EE.Spot.pull, jac_flip, ← border]
  exact Hyp.g_transform orth ..

theorem flip_on (t x) : flip t x = ktx (x 0 + t) (-tail x) := by
  rw [flip,Hyp.transform,Matrix.neg_mulVec, Matrix.one_mulVec]; rfl

theorem base : IsMetricAt kBg x := FG.metric_base

theorem Interior.flip_at (d : Interior x) (t) : Interior (flip t x) :=
  ⟨(kTube_iff _).mpr (by rw [show kZ = z by rfl,flip_z]; exact (kTube_iff _).mp d.1),
   by rw [flip_z]; exact d.2⟩

abbrev dome := phys z kBg
theorem unpack (g : Disk K K) : phys z g = EE.Spot.scale z g := by
  funext y; rw [phys,EE.Spot.scale, inv_pow]

theorem dome_metric (d : Interior x) : IsMetricAt dome x := by
  rw [dome, unpack]
  exact base.scale (Collar.nice_z x) d.2

theorem flip_phys (g : Disk K K) (t) :
    EE.Spot.pull (flip t) (phys z g) = phys z (EE.Spot.pull (flip t) g) := by
  funext x; simp only [EE.Spot.pull, EE.pull, phys, flip_z,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Properties of the driven solution. -/
def Feed (j H : Disk K K) := FedBy j H

namespace Feed
variable (f : Feed j H)
include f

theorem compact (d : Interior x) : IsSymmAt j x := by
  obtain ⟨p,h⟩ := f.normal.smooth
  exact ⟨fun i k => ⟨p, (h.entry i k).hol x d.1⟩,
    d.around.mono fun _ m => f.normal.symm _ m.1⟩

theorem physical (d : Interior x) : IsSymmAt (phys z j) x :=
  ⟨(f.compact d).nice.smul (((Collar.nice_z x).pow 2).inv (pow_ne_zero _ d.2)),
   (f.compact d).eventually_isSymm.mono fun _ e => e.smul _⟩

theorem compact_flip (d : Interior x) {t} (a : t = 0 ∨ t = K.pi) :
    j =ᶠ[hood x] EE.Spot.pull (flip t) j := by
  refine d.around.mono fun y m => ?_
  have e : j (flip t y) = flipMat * j y * flipMat := by
    rw [flip_on]; change j (ktx _ (-ksp y)) = _
    rcases a with rfl|rfl
    · rw [add_zero, f.inv _ (ksp y) m.1, ktx_ksp]
    · rw [f.even _ (ksp y) m.1, ktx_ksp]
  rw [EE.Spot.pull,EE.pull,e,jac_flip,transpose_flip,
    ← mul_assoc, ← mul_assoc, flip_twice, one_mul, mul_assoc, flip_twice,mul_one]

theorem weyl_flip (d : Interior x) : linWeyl kBg j x =
    WCart.pull flipMat (linWeyl kBg j (flip K.pi x)) := by
  have e := (flip_chart K.pi x).linWeyl_pull base (f.compact (d.flip_at _))
  rw [flip_bg, jac_flip] at e
  exact ((linWeyl_linear kBg).congr (f.compact d).nice (f.compact_flip d (.inr rfl))).trans e

theorem curvature_flip (d : Interior x) : linCurv j x =
    WCart.pull flipMat (linCurv j (flip 0 x)) := by
  have e := (flip_chart 0 x).linRiemann_pull (dome_metric (d.flip_at _))
    (f.physical (d.flip_at _))
  have g : EE.Spot.pull (flip 0) dome = dome := by rw [dome, flip_phys, flip_bg]
  have h : phys z j =ᶠ[hood x] EE.Spot.pull (flip 0) (phys z j) := by
    rw [flip_phys]
    exact (f.compact_flip d (.inl rfl)).mono fun _ l => congrArg (_ • ·) l
  rw [g, jac_flip, ← (linRiemann_linear dome).congr (f.physical d).nice h] at e
  unfold linCurv; dsimp only
  rw [WCart.pull_add]
  refine congrArg₂ (·+·) e ?_
  calc
    _ = EE.kul (EE.Spot.pull (flip 0) dome x) (EE.Spot.pull (flip 0) (phys z j) x) := by
      rw [g, ← hood_self h]
    _ = _ := by rw [EE.Spot.pull,EE.Spot.pull,EE.kul_pull,jac_flip]; rfl

end Feed

theorem wall_extension {g h : KV 4 → KC} (a : nice g x) (b : nice h x) (m : x ∈ kTube)
    (e : ∀ y, Interior y → g y = h y) : g x = h x := by
  by_contra n
  let t := fun y => g y - h y
  have k : HolAt t x := a.sub b
  obtain ⟨u,l⟩ := exists_low (show t x ≠ 0 from sub_ne_zero.mpr n)
  obtain ⟨p,v⟩ := mem_nhdsZ.mp (k.contAtZ.tendsto (disc_mem_nhdsZ u))
  obtain ⟨y,r,d⟩ := dense_disk m p
  have s : High u ((g y - h y) - t x) := v r
  rw [e y d, sub_self, zero_sub] at s
  exact l (by simpa using s.neg)

abbrev Mode := KESU → WCart.R4 KC

structure Lamp (j H : Disk K K) (p : ℝ) (w : Mode) : Prop where
  feed : Feed j H
  pos : 0 ≤ p
  forced : Ward.HalfForcedW (colorize H) w
  returns : Ward.ReturnsWK j w
  source : RegularZ p H kTube
  reg : RegularZ p w KESU.half

theorem Feed.lamp (f : Feed j H) : ∃ p w, Lamp j H p w := by
  obtain ⟨w,a,b⟩ := Ward.CurlbackTheory.forced_real f.source.smooth f.source.symm
    f.source.divC f.normal f.eqn
  obtain ⟨p,c⟩ := a.smooth
  obtain ⟨q,d⟩ := f.source.smooth
  exact ⟨max (max p q) 0,w,f,le_max_right _ _,a,b,d.weaken (by grind),c.weaken (by grind)⟩

def glossy (W : WCart.R4 K) : WCart.R4 KC :=
  fun i j k l => inc (W i j k l)

theorem glossy_pull (W : WCart.R4 K) (A) :
    glossy (WCart.pull A W) = WCart.pull (A.map inc) (glossy W) := by
  funext i j k l
  simp only [glossy,WCart.pull,map_sum,map_mul,Matrix.map_apply]

def facet (w : Mode) (x) := w (KESU.unstereo x)
def facetDisk (w : Mode) (x) := WCart.disk x (facet w x)

namespace Lamp
variable {p : ℝ} {w : Mode} (l : Lamp j H p w)
include l

theorem regular_facet : RegularZ p (facet w) kTube :=
  (regularZ_unstereo_iff l.pos).mpr l.reg

theorem nice_disk (m : x ∈ kTube) : niceR (facetDisk w) x :=
  WCart.nice_disk fun a b i j =>
    ⟨p, ((((l.regular_facet.apply a).apply b).apply i).apply j).hol x m⟩

theorem inside (m : x ∈ kTube) :
    glossy (linWeyl kBg j x) = inc (z x) • facetDisk w x := by
  rw [algebraMap_smul]
  exact l.returns.weyl _ m

theorem swap_inside (d : Interior x) :
    facetDisk w x = WCart.pull (flipMat.map inc) (facetDisk w (flip K.pi x)) := by
  have e := congrArg glossy (l.feed.weyl_flip d)
  rw [glossy_pull,l.inside d.1,l.inside (d.flip_at _).1, flip_z, WCart.pull_smul] at e
  exact smul_right_injective _ ((map_ne_zero inc).mpr d.2) e

theorem swap_disk (m : x ∈ kTube) :
    facetDisk w x = WCart.pull (flipMat.map inc) (facetDisk w (flip K.pi x)) := by
  have t : flip K.pi x ∈ kTube := (kTube_iff _).mpr (by
    change 0 ≤ z _; rw [flip_z]; exact (kTube_iff _).mp m)
  funext a b i k
  have h : niceR (fun y => WCart.pull (flipMat.map inc) (facetDisk w (flip K.pi y))) x :=
    WCart.nice_pull (fun _ _ => nice_const _) (fun a b i j =>
      (l.nice_disk t a b i j).comp (flip_chart ..).nice)
  exact wall_extension (l.nice_disk m a b i k) (h a b i k) m fun _ d =>
    congrFun (congrFun (congrFun (congrFun (l.swap_inside d) _) _) _) _

theorem swap (m : x ∈ kTube) :
    facet w x = WCart.pull ((Hyp.frameRot (-1) x).map inc) (facet w (flip K.pi x)) := by
  have e := congrArg (frameR x) (l.swap_disk m)
  rw [facetDisk, frameR_disk, facetDisk, WCart.disk, frameR, pull_pull, pull_pull,
    ← Matrix.map_mul, ← Matrix.map_mul, ← border, ← Hyp.frame_transform _ K.pi,
    ← mul_assoc, Hyp.co_frame, one_mul] at e
  exact e

end Lamp

theorem west_east (t n) : flip K.pi (west t n) = east t n := by
  rw [flip_on,west,east]
  change ktx (_ + K.pi) (-ksp _) = _
  rw [ksp_ktx, neg_neg]; congr 1
  change (t-wall) + K.pi = _; rw [wall]; ring

def patch (t : K) (n : KS2) :=
  (Hyp.axes (east t n) * -1 * (Hyp.axes (west t n))ᵀ).map inc

theorem patch_orth (t n) : (patch t n)ᵀ * patch t n = 1 := by
  rw [patch,←Matrix.transpose_map, ←Matrix.map_mul, mul_neg_one, neg_mul,
    Matrix.transpose_neg, neg_mul_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
    mul_assoc, ←mul_assoc ((Hyp.axes _)ᵀ), Hyp.axes_t_mul, one_mul, Hyp.axes_mul_t]
  simp

theorem patch_det (t n) : (patch t n).det = -1 := by
  unfold patch
  refine (inc.map_det _).symm.trans ?_
  rw [mul_neg_one, neg_mul, Matrix.det_neg, Matrix.det_mul, Matrix.det_transpose,
    Hyp.axes_det, Hyp.axes_det]
  norm_num

theorem patch_border (t n) :
    ((Hyp.frameRot (-1) (west t n)).map inc) = Collar.border (patch t n) := by
  rw [Hyp.frameRot_eq orth K.pi, show Hyp.transform K.pi (-1) = flip K.pi from rfl,
    west_east, patch]
  ext i j : 1; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Collar.border, Collar.block, put]

theorem patch_flip (t n) : patch t n = TT.kFlipO (KS3.equator n) := by
  have h : n.val ⬝ᵥ n.val = 1 := n.property
  have a : Hyp.crossMat (-n.val) = -Hyp.crossMat n.val := by
    ext; simp only [Hyp.crossMat,Collar.spin, Matrix.neg_apply, Matrix.of_apply, Pi.neg_apply]
    split_ifs <;> ring
  have b : (Hyp.crossMat n.val) *ᵥ n.val = 0 := by
    ext; simp [Hyp.crossMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Collar.spin, Pi.single_apply]
    split_ifs <;> ring
  have e : Hyp.axes (east t n) = Collar.nn n.val + Hyp.crossMat n.val := by
    rw [Hyp.axes,Ray.z_east,show tail (east t n) = n.val from ksp_ktx ..]
    norm_num [Collar.factor,h]
  have d : Hyp.axes (west t n) = Collar.nn n.val + -Hyp.crossMat n.val := by
    rw [Hyp.axes,Ray.z_west,show tail (west t n) = -n.val from ksp_ktx .., a]
    norm_num [Collar.factor,h,Collar.nn]
  have c : Hyp.axes (west t n) *ᵥ n.val = n.val := by
    rw [d,Matrix.add_mulVec,Matrix.neg_mulVec,b, Collar.nn, Matrix.vecMulVec_mulVec,h]
    simp
  have y : Hyp.axes (east t n) * -1 = Hyp.axes (west t n) - (Collar.nn n.val + Collar.nn n.val) := by
    rw [mul_neg_one, e,d]; abel
  rw [patch,y, sub_mul,Hyp.axes_mul_t,add_mul, Collar.nn,
    Matrix.vecMulVec_mul,Matrix.vecMul_transpose,c,TT.KTheory.flipO_equator,refM,two_smul]
  ext i j : 1
  simp [Matrix.one_apply, Matrix.vecMulVec_apply]
  split <;> simp

theorem corner (t n) : KESU.unstereo (east t n) = (t + wall, KS3.equator n) := by
  rw [← end_east, path, one_mul, ←KS3.polar_pi_div_two]
  exact tip_lens rim _ _

def dazzle (w : Mode) := WCart.chiral KC.I ∘ w
def glimmer (w : Mode) : Chiral := dazzle w ∘ KESU.unstereo

namespace Lamp
variable {p : ℝ} {w : Mode} (l : Lamp j H p w)
include l

theorem weyl (m : x ∈ kTube) : IsW (facet w x) :=
  l.forced.isW _ (KESU.mapsTo_unstereo m)

theorem seam (t n) : glimmer w (east t n) = glimmer w (west t n) := by
  change _ = WCart.chiral KC.I (facet w _)
  rw [l.swap (west_mem ..), west_east, patch_border,
    chiral_pull (l.weyl (east_mem ..)) (patch_orth ..), patch_det, mul_neg_one, patch_flip]
  simp only [glimmer,dazzle,facet, Function.comp_apply, corner]
  rw [l.forced.matching (t+wall,KS3.equator n) (KS3.z_equator _), TT.kFlip, KESU.mirror, KS3.mirror_equator]; rfl

theorem regular_dazzle : RegularZ p (dazzle w) KESU.half :=
  .matrix fun _ _ =>
    ((((l.reg.apply 0).apply _).apply _).apply _).sub
      ((RegularZ.const KC.I).mul ((((l.reg.apply _).apply _).apply _).apply _))

theorem regular_glimmer : RegularZ p (glimmer w) kTube :=
  (regularZ_unstereo_iff l.pos).mpr l.regular_dazzle

theorem jet (m : x ∈ kTube) :
    qmatrix (glimmer w) x = TT.kJet (dazzle w) (KESU.unstereo x) := by
  funext k; ext i j : 1
  have y := KESU.mapsTo_unstereo m
  have h := Hol.has_kEderiv (l.regular_dazzle.hol _ y) k
  exact (Q_fd k ⟨p, (l.regular_glimmer.entry i j).hol _ m⟩).trans
    ((Ward.CurlbackTheory.fd_unstereo m ⟨p, (l.regular_dazzle.entry i j).hol _ y⟩ k).trans
      ((h.apply i).apply j).difZ)

theorem dirac_eq (m : x ∈ kTube) :
    dirac KC.I (glimmer w x) (qmatrix (glimmer w) x) = WCart.source KC.I (colorize H) x := by
  have h := l.forced.plus _ (KESU.mapsTo_unstereo m)
  rw [KESU.stereo_unstereo] at h
  rw [l.jet m]
  exact h

end Lamp

theorem color_regular {p} (r : RegularZ p H kTube) :
    RegularZ p (colorize H) kTube := .matrix fun i j => (r.entry i j).ofK

theorem nice_pulse (h : PulseSource H) (m : x ∈ kTube) : niceM H x := by
  obtain ⟨p,r⟩ := h.smooth
  exact fun i j => ⟨p,(r.entry i j).hol _ m⟩

theorem pulse_order (h : PulseSource H) (m : x ∈ kTube) :
    FG.OrderM 2 H x :=
  .of_vanish (nice_pulse h m) (.of_forall fun _ e => h.wall _ ⟨_,FG.z_eq_zero.mp e⟩)

theorem scalar_map : ScalarMap K inc := scalarMap_algebraMap _ _

theorem color_div (h : PulseSource H) (m : x ∈ kTube) :
    divC z (FG.base KC) (colorize H) x = 0 := by
  refine (scalar_map.divC_map (Collar.nice_z _) base.nice (nice_pulse h m)).trans ?_
  rw [show divC z kBg H x = 0 from h.divC _ m]
  funext i; exact map_zero _

theorem color_order (h : PulseSource H) (m : x ∈ kTube) :
    FG.OrderM 2 (colorize H) x := by
  intro i j
  have e := pulse_order h m i j
  refine .of_factor (scalar_map.nice_map e.strip) (e.eqn.mono fun y t => ?_)
  dsimp only at t ⊢
  change inc (H y i j) = _; rw [t, smul_eq_mul, map_mul, Algebra.smul_def]

theorem color_sym (h : PulseSource H) (m : x ∈ kTube) :
    FG.SymSide (colorize H) x :=
  ⟨(color_order h m).nice,
   FG.side_pos.mono fun y t => (h.symm y ((kTube_iff y).mpr t.le)).map _⟩

theorem color_layer_sym (h : PulseSource H) (m : x ∈ kTube) :
    (layer (colorize H) x).IsSymm := by
  have r : (readSch H x).IsSymm :=
    ((h.symm _ m).smul _).sub ((hood_self base.eventually_isSymm).smul _)
  have e : (readFrame H x).IsSymm := by
    unfold Matrix.IsSymm readFrame
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,r.eq,mul_assoc]
  rw [read_layer]; exact (e.smul _).map _

theorem Lamp.ray {p w} (l : Lamp j H p w) :
    Ray p (colorize H) (glimmer w) where
  cost := l.pos
  source_reg := color_regular l.source
  reg := l.regular_glimmer
  layer_sym _ := color_layer_sym l.feed.source
  trace _ m := srcCurl_trace ((kTube_iff _).mp m)
    (color_sym l.feed.source m) (color_div l.feed.source m)
  stf _ m := chiral_stf (l.weyl m) _
  dirac_eq _ := l.dirac_eq
  order _ := color_order l.feed.source
  seam := l.seam

theorem sch_combine (g : Disk K K) :
    schouten g x + (1/2:K) • g x =
      (1/3:K) • (ricci g x + (3:K) • g x) + (1/6:K) • einstein (-3) g x := by
  rw [schouten, ricci, einstein, EE.schouten, EE.einstein]
  norm_num [EE.half]
  module

theorem sch_lin (g h : Disk K K) :
    linSchouten g h x + (1/2:K) • h x =
      (1/3:K) • (linRicci g h x + (3:K) • h x) + (1/6:K) • linEinstein (-3) g h x := by
  rw [linSchouten, linRicci, linEinstein, EE.linSchouten, EE.linEinstein]
  norm_num [EE.half]
  module

theorem laws (d : Interior x) : WAction.Interior z kBg x :=
  WAction.Theory.interior (Fintype.card_fin _) (Collar.nice_z _) base d.2

theorem dome_sch (d : Interior x) :
    schouten dome x = -((1/2:K) • dome x) := by
  rw [← add_eq_zero_iff_eq_neg, sch_combine]
  apply smul_right_injective _ (pow_ne_zero 2 d.2)
  dsimp only
  rw [smul_add, smul_comm (z x ^ 2), smul_comm (z x ^ 2) (1/6:K),
    ← (laws d).phys_N, ← (laws d).phys_B, backN,
    show B z kBg x = 0 from congrFun FG.B_base x]
  simp

theorem sch_source (x) :
    (1/3 : K) • mirrorRic x (H x) + (1/6:K) • H x = readSch H x := by
  rw [readSch, mirrorRic,EE.rev]
  norm_num [EE.half]
  module

theorem Feed.sch (f : Feed j H) (d : Interior x) :
    linSchouten dome (phys z j) x = (z x)^2 • readSch H x - (1/2:K) • phys z j x := by
  rw [eq_sub_iff_add_eq, sch_lin]
  apply smul_right_injective _ (pow_ne_zero 2 d.2)
  dsimp only
  rw [smul_add, smul_comm (z x ^ 2), smul_comm (z x ^ 2) (1/6:K),
    ← (laws d).phys_dN (f.compact d).nice, ← (laws d).phys_dB (f.compact d).nice,
    ← mirror_sq x (dN z kBg j x), ← ric_d _ (f.normal.symm _ d.1), f.eqn _ d.1, ← sch_source,
    mirrorRic, EE.rev_smul, ← mirrorRic]
  module

theorem kul_base (g h u : M4 K) :
    EE.kul g (u - (1/2:K) • h) + EE.kul h (-((1/2:K) • g)) + EE.kul g h =
      EE.kul g u := by
  funext i j k l
  simp only [Pi.add_apply, EE.kul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.neg_apply, smul_eq_mul]
  ring

theorem kul_smul (g h : M4 K) (a b : K) :
    EE.kul (a • g) (b • h) = (a*b) • EE.kul g h := by
  funext i j k l
  simp only [Pi.smul_apply, EE.kul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Feed.as_weyl (f : Feed j H) (d : Interior x) :
    linCurv j x = linWeyl dome (phys z j) x + EE.kul (kBg x) (readSch H x) := by
  have c : EE.kul (kBg x) (readSch H x) = EE.kul (dome x) ((z x)^2 • readSch H x) := by
    rw [dome,phys,kul_smul, inv_mul_cancel₀ (pow_ne_zero _ d.2),one_smul]
  rw [c, ← kul_base _ (phys z j x), ← f.sch d, ← dome_sch d]
  let a := EE.kul (dome x) (linSchouten dome (phys z j) x)
  let b := EE.kul (phys z j x) (schouten dome x)
  change linRiemann dome (phys z j) x + EE.kul (dome x) (phys z j x) =
    linRiemann dome (phys z j) x - a - b + (a + b + _)
  abel

theorem Feed.scale_weyl (f : Feed j H) (d : Interior x) :
    linWeyl dome (phys z j) x = (z x)⁻¹ ^ 2 • linWeyl kBg j x := by
  rw [dome, unpack, unpack]
  exact linWeyl_scale (Collar.nice_z _) d.2 base (Fintype.card_fin _) (f.compact d)

def glaze (j : Disk K K) (x) :=
  z x • WCart.pull (Hyp.frame x) (linCurv j x)

theorem glossy_add (a b : WCart.R4 K) : glossy (a + b) = glossy a + glossy b :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => map_add inc _ _

theorem glossy_smul (a : WCart.R4 K) (r : K) : glossy (r • a) = inc r • glossy a :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => map_mul inc _ _

theorem glossy_kul (a b : M4 K) :
    glossy (EE.kul a b) = EE.kul (a.map inc) (b.map inc) := by
  funext i j k l
  simp only [glossy,EE.kul,Matrix.map_apply,map_add,map_mul,map_sub]

theorem glaze_layer : glossy (z x • WCart.pull (Hyp.frame x) (EE.kul (kBg x) (readSch H x))) =
    EE.kul eta (layer (colorize H) x) := by
  have e : WCart.pull (Hyp.frame x) (EE.kul (kBg x) (readSch H x)) =
      EE.kul mink (readFrame H x) := by
    have h := EE.kul_pull (Hyp.frame x) (kBg x) (readSch H x)
    rw [show EE.pull (Hyp.frame x) (kBg x) = mink from Hyp.frame_metric x] at h
    exact h.symm
  have b := kul_smul mink (readFrame H x) 1 (z x)
  rw [one_smul,one_mul] at b
  rw [e,← b,glossy_kul, read_layer]
  congr 1
  ext i j : 1
  simp only [Matrix.map_apply,mink,Hyp.η4,Matrix.diagonal_apply,eta]
  split
  · cases i using Fin.cases <;> simp [put]
  · simp

namespace Lamp
variable {p : ℝ} {w : Mode} (l : Lamp j H p w)
include l

theorem glazed (d : Interior x) :
    glossy (glaze j x) = facet w x + EE.kul eta (layer (colorize H) x) := by
  rw [glaze, l.feed.as_weyl d, WCart.pull_add,smul_add, glossy_add,glaze_layer,
    l.feed.scale_weyl d, WCart.pull_smul, smul_smul,
    show z x * (z x)⁻¹ ^ 2 = (z x)⁻¹ by field_simp [d.2],
    glossy_smul, glossy_pull,l.inside d.1,WCart.pull_smul,map_inv₀,
    inv_smul_smul₀ ((map_ne_zero inc).mpr d.2)]
  congr 1
  exact frameR_disk x _

theorem twirl (d : Interior x) (a b) :
    glaze j x 0 a 0 b = glaze j x a 0 b 0 := by
  apply inc.injective
  change glossy (glaze j x) _ _ _ _ = glossy (glaze j x) _ _ _ _
  rw [l.glazed d]; simp only [Pi.add_apply]
  have h := l.weyl d.1
  rw [h.skew₁ 0, h.skew₂ a _ 0, neg_neg]
  unfold EE.kul; ring

theorem real_light (d : Interior x) (a b) :
    (light (colorize H) (glimmer w) (x 0) a b x).re =
      glaze j x a.succ 0 b.succ 0 := by
  have e : lensField (colorize H) (glimmer w) x = WCart.chiral KC.I (glossy (glaze j x)) := by
    rw [l.glazed d,chiral_add]; rfl
  rw [light,e,token,sub_self,mul_zero,KC.phase_zero,one_mul,← l.twirl d]
  simp [WCart.chiral,electric,magnetic,glossy]

end Lamp

/-! ## Covariant Hessian at the center -/

abbrev Note := KV 4 → K

structure Clear (f : Note) : Prop where
  reg : RegularZ 0 f kTube
  price : ∀ y ∈ deck, Price 0 (f y)

namespace Clear
variable {f g : Note}

theorem const {a : K} (h : Price 0 a) : Clear (fun _ => a) := ⟨.const a,fun _ _ => h⟩

theorem add (a : Clear f) (b : Clear g) : Clear (fun x => f x + g x) :=
  ⟨a.reg.add b.reg,fun _ m => (a.price _ m).add (b.price _ m)⟩

theorem sub (a : Clear f) (b : Clear g) : Clear (fun x => f x - g x) :=
  ⟨a.reg.sub b.reg,fun _ m => (a.price _ m).sub (b.price _ m)⟩

theorem mul (a : Clear f) (b : Clear g) : Clear (fun x => f x * g x) :=
  ⟨a.reg.mul b.reg,fun _ m => by zprice [a.price _ m, b.price _ m]⟩

theorem sum {ι : Type} [Fintype ι] {g : ι → Note} (h : ∀ i, Clear (g i)) :
    Clear (fun x => ∑ i, g i x) :=
  ⟨.sum fun i _ => (h i).reg, fun _ m => Price.sum fun i _ => (h i).price _ m⟩

theorem zed : Clear z :=
  ⟨(Road.deck_id le_rfl).boundary.mono subset_kThick,fun _ m => p_z (deck_price m)⟩

theorem frame (a b) : Clear (fun x => Hyp.frame x a b) :=
  ⟨(reg_frame le_rfl).entry a b,fun _ m => (p_frame (deck_price m)).entry a b⟩

theorem metric (a b) : Clear (fun x => kBg x a b) :=
  ⟨(((Road.deck_id le_rfl).g.entry a b).mono subset_kThick),
    fun _ m => (p_g (deck_price m)).entry a b⟩

theorem dual (a b) : Clear (fun x => (kBg x)⁻¹ a b) :=
  ⟨(((Road.deck_id le_rfl).gInv.entry a b).mono subset_kThick),
    fun _ m => (p_gInv (deck_price m)).entry a b⟩

theorem dif (a : Clear f) {v : KV 4 → KV 4} (b : ∀ i, Clear (fun x => v x i)) :
    Clear (fun x => difZ f x (v x)) := by
  refine ⟨a.reg.difZ_self (.pi fun i => (b i).reg), ?_⟩
  rintro x m
  have p : Price 0 (v x) := fun i => (b i).price _ m
  have e := (a.reg.thick.hol _ m).price_difZ_disc (fun _ h => a.price _ ?_) mem_kBall p
  · simpa using e
  · obtain ⟨y,d,r⟩ := m
    exact ⟨y,d,(disc_eq r).subset h⟩

theorem diff (a : Clear f) (i) : Clear (D i f) :=
  a.dif fun j => const (by simp only [Pi.single_apply]; split <;> zprice [])

theorem sp (a : Clear f) (i) : Clear (S i f) :=
  a.dif fun _ => frame _ _

theorem niceAt (a : Clear f) (d : Interior x) : nice f x := ⟨_,a.reg.hol _ d.1⟩

end Clear

open Pole.Buoy (center_tube center_z center_dz phys_deriv)

theorem axis (t) : Interior (slide t) := ⟨center_tube t,by simp⟩

def fret (i j k) (x : KV 4) :=
  EE.christ (kBg x)⁻¹ (weightOne z kBg x) i j k

theorem fret_clear (i j k) : Clear (fret i j k) := by
  have h (a b c) : Clear (fun x => weightOne z kBg x a b c) :=
    (Clear.zed.mul ((Clear.metric b c).diff a)).sub
      (((Clear.const (a := 2) (by zprice [])).mul (Clear.zed.diff a)).mul (Clear.metric b c))
  exact (Clear.const (a := EE.half) (by norm_num [EE.half]; zprice [])).mul
    (Clear.sum fun a => (Clear.dual i a).mul (((h _ _ _).add (h _ _ _)).sub (h _ _ _)))

theorem zero_christ (t i j k) : christ dome (slide t) i j k = 0 := by
  have e (i) : Pole.L (slide t) i = 0 := by
    rw [Pole.L,Pole.d_lambda,← Hyp.D_z, center_dz, zero_div]
  rw [christ,dome,phys_deriv base.nice]
  simp [EE.christ,Pole.bg_dm,e]

theorem fret_zone (d : Interior x) (i j k) :
    fret i j k x = z x * christ dome x i j k := by
  rw [dome,unpack,christ_scale (Collar.nice_z _) d.2 base.nice]
  simp only [Pi.smul_apply, smul_eq_mul,mul_inv_cancel_left₀ d.2]
  rfl

theorem fret_der (t i j k a) :
    D a (fret i j k) (slide t) = D a (fun x => christ dome x i j k) (slide t) := by
  rw [D_congr ((fret_clear i j k).niceAt (axis _))
    ((axis t).around.mono fun _ d => fret_zone d i j k),
    D_mul (Collar.nice_z _) ((dome_metric (axis _)).nice_christ ..), center_z,center_dz,
    one_mul,zero_mul,zero_add]

def pluck (x : KV 4) (r s i j k l) (w : WCart.R4 K) :=
  ∑ a, (D r (fret a s i) x * w a j k l +
    D r (fret a s j) x * w i a k l +
    D r (fret a s k) x * w i j a l +
    D r (fret a s l) x * w i j k a)

theorem pluck_second (w : KV 4 → WCart.R4 K) (t)
    (h : niceR w (slide t)) (r s i j k l) :
    secondFour dome w (slide t) r s i j k l =
      D r (D s (fun y => w y i j k l)) (slide t) - pluck (slide t) r s i j k l (w (slide t)) := by
  rw [secondFour,nablaFive,nablaFour,EE.nablaFour,dFour]
  simp only [zero_christ,zero_mul,add_zero,Finset.sum_const_zero,sub_zero]
  let slot (a b i j k l) (x) := christ dome x a s b * w x i j k l
  have n (a b i j k l) : nice (slot a b i j k l) (slide t) :=
    ((dome_metric (axis _)).nice_christ ..).mul (h ..)
  have d (a b i j k l) : D r (slot a b i j k l) (slide t) =
      D r (fret a s b) (slide t) * w (slide t) i j k l := by
    rw [fret_der]; unfold slot
    rw [D_mul ((dome_metric (axis _)).nice_christ ..) (h ..),zero_christ,zero_mul,add_zero]
  let g (a) (x) :=
    slot a i a j k l x + slot a j i a k l x + slot a k i j a l x + slot a l i j k a x
  have b (a) : nice (g a) (slide t) :=
    (((n ..).add (n ..)).add (n ..)).add (n ..)
  change D r (fun x => D s (fun y => w y i j k l) x - ∑ a, g a x) _ = _
  rw [D_sub ((h ..).diff _) (nice_sum b), D_sum b]
  unfold pluck
  simp only [D_add (((n ..).add (n ..)).add (n ..)) (n ..),
    D_add ((n ..).add (n ..)) (n ..), D_add (n ..) (n ..),d]

def sign : X4 → K := Fin.cons 1 (-1)
@[simp] theorem sign0 : sign 0 = 1 := rfl
@[simp] theorem signS (i) : sign (Fin.succ i) = -1 := by simp [sign]

def echo (j : Disk K K) (a b : X3) : Note :=
  fun x => linCurv j x a.succ 0 b.succ 0

def echoMat (j : Disk K K) (x) := Matrix.of fun a b => echo j a b x

def bite (x : KV 4) (r s) (i k : X3) (M : M3 K) :=
  (D r (fret 0 s 0) x * M i k + D r (fret 0 s 0) x * M i k) +
    ∑ a : X3, (D r (fret a.succ s i.succ) x * M a k + D r (fret a.succ s k.succ) x * M i a)

theorem flip_axis (t) : flip 0 (slide t) = slide t := by
  rw [flip_on]; simp [show slide t = put t 0 from rfl]; rfl

namespace Feed
variable (f : Feed j H)
include f

theorem nice_full (d : Interior x) : niceR (linCurv j) x := by
  have a := dome_metric d
  have b := (f.physical d).nice
  exact fun _ _ _ _ => (a.nice_linRiemann b ..).add
    (((((a.nice ..).mul (b ..)).sub ((a.nice ..).mul (b ..))).sub
       ((a.nice ..).mul (b ..))).add ((a.nice ..).mul (b ..)))

theorem nice_echo (d : Interior x) (a b) : nice (echo j a b) x := f.nice_full d _ _ _ _

theorem parity (d : Interior x) (a b c e) :
    linCurv j x a b c e =
      sign a * sign b * sign c * sign e * linCurv j (flip 0 x) a b c e := by
  conv => lhs; rw [f.curvature_flip d]
  rw [show flipMat = Matrix.diagonal sign by rfl]
  simp [WCart.pull,Matrix.diagonal_apply,ite_mul,mul_ite]

theorem hush (t a b c e) (h : sign a * sign b * sign c * sign e = -1) :
    linCurv j (slide t) a b c e = 0 := by
  have l := f.parity (axis t) a b c e
  rw [flip_axis,h] at l; linarith

theorem bite_eq (t r s) (a b : X3) :
    pluck (slide t) r s a.succ 0 b.succ 0 (linCurv j (slide t)) =
      bite (slide t) r s a b (echoMat j (slide t)) := by
  rw [pluck,Fin.sum_univ_succ,bite,
    f.hush _ 0 _ _ _ (by simp), f.hush _ _ _ 0 _ (by simp)]
  simp only [mul_zero,zero_add,add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f.hush _ _ i.succ _ _ (by simp), f.hush _ _ _ _ i.succ (by simp)]
  simp only [mul_zero,add_zero]
  rfl

theorem echo_flat (t a b) (i : X3) : D i.succ (echo j a b) (slide t) = 0 := by
  have d := axis t
  have h : echo j a b =ᶠ[hood (slide t)] fun y => echo j a b (flip 0 y) :=
    d.around.mono fun _ m => by simpa [echo] using f.parity m a.succ 0 b.succ 0
  have e := D_congr (f.nice_echo d a b) h i.succ
  rw [D_comp (f.nice_echo (d.flip_at 0) a b) (flip_chart ..).nice, flip_axis] at e
  change _ = ∑ k, Jac (flip 0) (slide t) k i.succ • D k (echo j a b) (slide t) at e
  rw [Hyp.jac_transform,border, show flipMat = Matrix.diagonal sign by rfl] at e
  simp [Matrix.diagonal_apply,ite_mul] at e
  linarith

end Feed

def pedals (x : KV 4) (i : X3) := (Hyp.frame x).col i.succ

theorem elbow (x i) : pedals x i 0 = 0 := by
  simp [pedals,Hyp.frame,Collar.border,Collar.block,put]

theorem sp_sum {g : Note} (h : nice g x) (i) :
    S i g x = ∑ a : X3, pedals x i a.succ * D a.succ g x := by
  have b : ktx 0 (ksp (pedals x i)) = pedals x i := by
    rw [← elbow x i,ktx_ksp]
  change difZ g x (pedals x i) = _
  nth_rw 1 [← b]
  exact dir_sum h _

theorem pedals_axis (t i) (a : X3) :
    pedals (slide t) i a.succ = if a=i then 1/2 else 0 := by
  have e : Hyp.crossMat (F:=K) 0 = 0 := by ext; simp [Hyp.crossMat, Collar.spin]
  rw [pedals,Hyp.frame,Hyp.axes,center_z,show tail (slide t) = 0 from Collar.tail_put ..]
  simp [Matrix.one_apply, mul_ite,Collar.factor,Collar.nn,e,Collar.border,Collar.block,put]

theorem sp_has {g : Note} (h : nice g x) (i) :
    HasDifZ g x (pedals x i) (S i g x) := HolAt.hasDifZ h _

theorem sp_axis {g : Note} {t} (h : nice g (slide t)) (i) :
    S i g (slide t) = 1/2 * D i.succ g (slide t) := by
  simp [sp_sum h,pedals_axis,ite_mul]

structure Cue (t : K) (r s : X3) (f : Note) (v : K) : Prop where
  ok : ∀ x, Interior x → nice f x
  has : HasDifZ (S s f) (slide t) (pedals (slide t) r) v

theorem Cue.sum {t r s} {ι : Type} [Fintype ι] {f : ι → Note} {v : ι → K}
    (h : ∀ i, Cue t r s (f i) (v i)) :
    Cue t r s (fun x => ∑ i, f i x) (∑ i, v i) where
  ok _ d := nice_sum fun i => (h i).ok _ d
  has := (HasDifZ.sum fun i _ => (h i).has).congr
    ((axis t).around.mono fun _ d =>
      (HasDifZ.sum fun i _ => sp_has ((h i).ok _ d) s).difZ.symm)

theorem Cue.mul {t r s} {f g : Note} {v : K}
    (a : Clear f) (b : Cue t r s g v) (h : ∀ i, S i g (slide t) = 0) :
    Cue t r s (fun x => f x * g x)
      (S r (S s f) (slide t) * g (slide t) + f (slide t) * v) where
  ok _ d := (a.niceAt d).mul (b.ok _ d)
  has := by
    have d := axis t
    have n := ((sp_has ((a.sp s).niceAt d) r).mul (sp_has (b.ok _ d) r)).add
      ((sp_has (a.niceAt d) r).mul b.has)
    simp only [h,mul_zero,add_zero,zero_add] at n
    exact n.congr (d.around.mono fun _ m =>
      ((sp_has (a.niceAt m) s).mul (sp_has (b.ok _ m) s)).difZ.symm)

namespace Feed
variable (f : Feed j H)
include f

theorem echo_first (t a b i) : S i (echo j a b) (slide t) = 0 := by
  rw [sp_axis (f.nice_echo (axis t) a b), f.echo_flat, mul_zero]

theorem echo_cue (t r s a b) :
    Cue t r s (echo j a b)
      (D r.succ (D s.succ (echo j a b)) (slide t) / 4) where
  ok _ d := f.nice_echo d a b
  has := by
    have n (i : X3) : nice (D i.succ (echo j a b)) (slide t) :=
      (f.nice_echo (axis t) a b).diff _
    have h (i : X3) :
        HasDifZ (fun x => pedals x s i.succ * D i.succ (echo j a b) x)
          (slide t) (pedals (slide t) r)
          (if i = s then D r.succ (D s.succ (echo j a b)) (slide t) / 4 else 0) := by
      have g : nice (fun x => pedals x s i.succ) (slide t) :=
        (Clear.frame i.succ s.succ).niceAt (axis t)
      have c := (sp_has g r).mul (sp_has (n i) r)
      rw [f.echo_flat,pedals_axis,sp_axis (n i),mul_zero,zero_add] at c
      convert c using 1; try rfl
      split
      · subst i; ring
      rw [zero_mul]
    have v := HasDifZ.sum (s := Finset.univ) fun i _ => h i
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at v
    exact v.congr ((axis t).around.mono fun _ d => (sp_sum (f.nice_echo d a b) s).symm)

end Feed

def filterNote (a b i k : X3) : Note :=
  fun x => z x * pedals x a i.succ * pedals x b k.succ

theorem filter_clear (a b i k) : Clear (filterNote a b i k) :=
  (Clear.zed.mul (Clear.frame i.succ a.succ)).mul (Clear.frame k.succ b.succ)

def sheet (j : Disk K K) (a b : X3) : Note :=
  fun x => ∑ i, ∑ k, filterNote a b i k x * echo j i k x

theorem sheet_glaze (x a b) :
    glaze j x a.succ 0 b.succ 0 = sheet j a b x := by
  have h (a) : Hyp.frame x a 0 = if a = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun a => ?_) a <;>
      simp [Hyp.frame,Collar.border,Collar.block,put]
  have c (a) : Hyp.frame x 0 (Fin.succ a) = 0 := elbow x a
  simp [glaze,WCart.pull,Fin.sum_univ_succ (n := 3),h,c,
    sheet,filterNote,pedals,echo, Finset.mul_sum, mul_assoc]

theorem filter_axis (t a b) (G : X3 → X3 → K) :
    (∑ i, ∑ k, filterNote a b i k (slide t) * G i k) = G a b / 4 := by
  simp [filterNote,pedals_axis, mul_assoc,ite_mul, mul_ite]
  ring

def flutter (x) (r s a b) (M : M3 K) :=
  ∑ i, ∑ k, S r (S s (filterNote a b i k)) x * M i k

theorem Feed.sheet_cue (f : Feed j H) (t r s a b) :
    Cue t r s (sheet j a b)
      (flutter (slide t) r s a b (echoMat j (slide t)) +
        D r.succ (D s.succ (echo j a b)) (slide t) / 4 / 4) := by
  have h := Cue.sum fun i => Cue.sum fun k =>
    Cue.mul (filter_clear a b i k) (f.echo_cue t r s i k) (f.echo_first t i k)
  simp only [Finset.sum_add_distrib] at h
  rw [filter_axis _ _ _ (fun i k =>
    D r.succ (D s.succ (echo j i k)) (slide t) / 4)] at h
  exact h

theorem Cue.compare {t r s f v} (c : Cue t r s f v) {g : Note}
    (e : ∀ x, Interior x → x 0 = t → f x = g x) :
    S r (S s g) (slide t) = v := by
  have a {f g : Note} (h : ∀ x, Interior x → x 0 = t → f x = g x)
      (x : KV 4) (d : Interior x) (m : x 0 = t)
      {i b} (k : HasDifZ f x (pedals x i) b) :
      b = S i g x := by
    refine (k.congr_line ?_).difZ.symm
    have h₂ : Tendsto (fun s : K => x + s • pedals x i) (nhdsZ 0) (nhdsZ x) :=
      (limZ_line _ _).tendsto
    exact (h₂.eventually d.around).mono fun _ l => h _ l (by simp [elbow,m])
  exact (a (fun x d m => a e x d m (sp_has (c.ok _ d) s)) _ (axis _) rfl c.has).symm

/-- Purely algebraic lower-order center correction to the tidal second data. -/
def tint (t : K) (r s a b : X3) (M : M3 K) :=
  let m := (4:K) • M;
  -(flutter (slide t) r s a b m + bite (slide t) r.succ s.succ a b m / 16)

namespace Lamp
variable {p : ℝ} {w : Mode} (l : Lamp j H p w)
include l

theorem horizontal (t a b) (d : Interior x) (h : x 0 = t) :
    sheet j a b x = (light (colorize H) (glimmer w) t a b x).re := by
  rw [← sheet_glaze,← h,l.real_light d]

theorem read (t a b) :
    (light (colorize H) (glimmer w) t a b (slide t)).re = (linTide j t).1 a b :=
  (l.horizontal _ _ _ (axis t) rfl).symm.trans (filter_axis _ _ _ _)

omit l in
theorem inflate (t) : (4:K) • (linTide j t).1 = echoMat j (slide t) := by
  ext a b
  change 4 * (echo j a b (slide t) / 4) = echo j a b (slide t)
  ring

theorem read_twice (t r s a b) :
    (S r (S s (light (colorize H) (glimmer w) t a b)) (slide t)).re +
      tint t r s a b (linTide j t).1 = (linTide j t).2 r s a b := by
  have d := axis t
  have q : S r (S s (fun x => (light (colorize H) (glimmer w) t a b x).re)) (slide t) = _ :=
    (l.feed.sheet_cue t r s a b).compare fun _ => l.horizontal _ _ _
  unfold S at q
  rw [← real_QQ (l.ray.regular_light t a b) l.pos d.1, q, tint]
  rw [inflate]
  change _ = secondFour dome (linCurv j) (slide t) _ _ _ _ _ _ / 16
  rw [pluck_second _ _ (l.feed.nice_full d), l.feed.bite_eq]
  unfold echo
  ring

end Lamp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
