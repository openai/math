module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Real coordinates and extension of scalars

Two bridges:

* The curvature operators used for reflecting agree, on ordinary smooth
  fields, with the real coordinate definitions in the manifold formalization.
* They also agree across field extensions, for example from real to complex
  fields or on the zoom. More generally, one can use a map compatible
  with calculus, e.g., to implement a reality symmetry.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot

set_option autoImplicit false

noncomputable section

open Filter Cal

/-! ## Real coordinates -/

section Real
open scoped Extensions.Matrix
open scoped Topology ContDiff FastInstances Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise
sb_fix_matrix

section
variable {E ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype α]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ι → ℝ}

theorem dm_real {g : (ι → ℝ) → Matrix κ α E} (hg : niceM g x) (i) :
    dm g x i = pd i g x :=
  Matrix.ext fun j k => (hg.fderiv_D i j k).symm

theorem dv_real {Y : (ι → ℝ) → κ → E} (hY : niceV Y x) (i) :
    dv Y x i = pd i Y x :=
  funext fun j => (hY.fderiv_D i j).symm

theorem Jac_real {f : (ι → ℝ) → κ → ℝ} (hf : niceV f x) :
    Cal.Jac f x = jacmat f x :=
  Matrix.ext fun i j => (hf.fderiv_D j i).symm

theorem ddm_real {g : (ι → ℝ) → Matrix κ α E} (hg : niceM g x) (i j) :
    ddm g x i j = pd i (pd j g) x := by
  have hs := niceM_real.mp hg
  have he : pd j g =ᶠ[𝓝 x] fun y => dm g y j :=
    hs.eventually.mono fun _ hy => (dm_real (niceM_real.mpr hy) j).symm
  have ht : SmoothNear (pd j g) x :=
    hs.fderiv_right.mono fun _ hy => hy.clm_apply contDiffAt_const
  rw [ddm, dm_real (niceM_real.mpr (ht.congr he))]
  unfold pd at *
  rw [he.fderiv_eq]

end

variable {n : ℕ} {g h : V n → Mat n n} {f : V n → V n} {x : V n}

theorem IsMetricAt.real (hg : IsMetricAt g x) : Coord.IsMetricAt ∞ g x :=
  ⟨(niceM_real.mp hg.nice).contDiffAt, hg.eventually_isSymm, hg.det_ne⟩

theorem isMetricAt_real :
    IsMetricAt g x ↔ ∀ᶠ y in 𝓝 x, Coord.IsMetricAt ∞ g y := by
  refine ⟨fun hg => hg.eventually.mono fun _ hy => hy.real, fun hg => ?_⟩
  have hx := hg.self_of_nhds
  exact ⟨niceM_real.mpr (hg.mono fun _ hy => hy.contDiffAt), hx.eventually_isSymm, hx.det_ne⟩

theorem pull_real (hf : niceV f x) (g : V n → Mat n n) :
    pull f g x = Coord.pullback f g x := by
  rw [pull, jac, Jac_real hf]
  rfl

theorem half_real : (half : ℝ) = 2⁻¹ := by simp [half]

theorem christ_real (hg : niceM g x) : christ g x = Coord.christ g x := by
  funext i j k
  simp only [christ, EE.christ, Coord.christ, half_real, dm_real hg]

theorem nabla_real (hg : niceM g x) (hh : niceM h x) (i j k) :
    nabla g h x i j k = Coord.nabla g h x i j k := by
  rw [nabla, EE.nabla, christ_real hg, dm_real hh i]
  rfl

theorem divCov_real (hg : niceM g x) (hh : niceM h x) :
    divCov g h x = Coord.div g h x := by
  funext i
  simp only [Coord.div, ← nabla_real hg hh]
  rfl

private theorem pd_apply {a : V n → T3 n} (ha : SmoothNear a x) (p i j k) :
    pd p a x i j k = D p (fun y => a y i j k) x := by
  have hi := SmoothNear.pi.mp ha i
  have hj := SmoothNear.pi.mp hi j
  rw [pd, ha.fderiv_pi, hi.fderiv_pi, hj.fderiv_pi]
  rfl

section
variable (hg : niceM g x) (hn : (g x).det ≠ 0)
include hg hn

open Fiber in
theorem dChrist_real (p : Fin n) : dChrist g x p = pd p (Coord.christ g) x := by
  have he : christ g =ᶠ[𝓝 x] Coord.christ g :=
    hg.eventually.mono fun _ hy => christ_real hy
  have h := frame hg hn
  have hs : SmoothNear (christ g) x :=
    SmoothNear.pi.mpr fun i => SmoothNear.pi.mpr fun j => SmoothNear.pi.mpr fun k =>
      (h.christ i j k).nice
  have ep : pd p (christ g) x = pd p (Coord.christ g) x := by rw [pd, pd, he.fderiv_eq]
  funext i j k
  rw [← ep, pd_apply hs]
  symm
  exact ((h.christ i j k).deriv p).eq (h.dChrist p i j k)
    ((coord x).deriv_christ h.isUnit_det p i j k)

theorem riemannUp_real : riemannUp g x = Coord.riemannUp g x := by
  funext i j k l
  simp only [Coord.riemannUp, ← dChrist_real hg hn, ← christ_real hg]
  rfl

theorem riemann_real : riemann g x = Coord.riemann g x := by
  funext i j k l
  simp only [Coord.riemann, ← riemannUp_real hg hn]
  rfl

theorem ricci_real : ricci g x = Coord.ricci g x := by
  simp only [Coord.ricci, ← riemannUp_real hg hn]
  rfl

theorem scalar_real : scalar g x = Coord.scalar g x := by
  simp only [Coord.scalar, ← ricci_real hg hn]
  rfl

theorem einstein_real (Λ : ℝ) :
    einstein Λ g x = Coord.einstein g x + Λ • g x := by
  rw [Coord.einstein, ← ricci_real hg hn, ← scalar_real hg hn, einstein, EE.einstein,
    half_real, sub_smul, ← add_sub_assoc, add_sub_right_comm]
  rfl

end
end Real

/-! ## Extension of scalars -/

variable {E L : Type} [Field E] [Field L]

/-- A map compatible with calculus on scalar fields.
For `algebraMap` use `scalarMap_algebraMap`. -/
structure ScalarMap (F : Type) [Spots F E] [Spots F L] (φ : E →+* L) : Prop where
  nice_map {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → E}
    (hf : nice f x) : nice (fun y => φ (f y)) x
  D_map {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F} {f : (ι → F) → E}
    (hf : nice f x) (i : ι) : D i (fun y => φ (f y)) x = φ (D i f x)

theorem scalarMap_algebraMap (F K : Type) [Field F] [Streets F] [Spots F F]
    [Field K] [Algebra F K] [Spots F K] [Laws F K] :
    ScalarMap F (algebraMap F K) :=
  ⟨fun hf => Cal.nice_map hf, fun hf => Cal.D_map hf⟩

variable {F ι κ α : Type} [Fintype ι] [DecidableEq ι]

theorem inv_map_field (φ : E →+* L) (A : Matrix ι ι E) :
    (A.map φ)⁻¹ = A⁻¹.map φ := by
  rw [← φ.mapMatrix_apply, Matrix.inv_def, Matrix.inv_def, ← φ.map_det, ← φ.map_adjugate]
  ext i j
  simp

variable [Spots F E] [Spots F L] {x : ι → F} {φ : E →+* L}

namespace ScalarMap
variable (e : ScalarMap F φ)
include e

section
variable {g : (ι → F) → Matrix κ α E} {Y : (ι → F) → κ → E}

theorem niceM_map (hg : niceM g x) : niceM (fun y => (g y).map φ) x :=
  fun i j => e.nice_map (hg i j)

theorem niceV_map (hY : niceV Y x) : niceV (fun y i => φ (Y y i)) x :=
  fun i => e.nice_map (hY i)

theorem dm_map (hg : niceM g x) :
    dm (fun y => (g y).map φ) x = fun i => (dm g x i).map φ :=
  funext fun i => Matrix.ext fun j k => e.D_map (hg j k) i

theorem dv_map (hY : niceV Y x) (i j) :
    dv (fun y a => φ (Y y a)) x i j = φ (dv Y x i j) :=
  e.D_map (hY j) i

end

variable [Streets F] {g : (ι → F) → Matrix ι ι E}

theorem isSymmAt_map (hg : IsSymmAt g x) : IsSymmAt (fun y => (g y).map φ) x :=
  ⟨e.niceM_map hg.nice, hg.eventually_isSymm.mono fun _ hy => hy.map φ⟩

theorem isMetricAt_map (hg : IsMetricAt g x) : IsMetricAt (fun y => (g y).map φ) x := by
  refine ⟨e.niceM_map hg.nice, hg.eventually_isSymm.mono fun _ hy => hy.map φ, ?_⟩
  rw [← φ.mapMatrix_apply, ← φ.map_det]
  exact (map_ne_zero φ).mpr hg.det_ne

variable [Algebra ℚ E] [Algebra ℚ L]
variable {h : (ι → F) → Matrix ι ι E} (Λ : E) (μ : (ι → F) → E)

section
omit [Streets F]

theorem christ_map (hg : niceM g x) (i j k) :
    christ (fun y => (g y).map φ) x i j k =
      φ (christ g x i j k) := by
  unfold christ
  rw [inv_map_field, e.dm_map hg]
  symm
  apply EE.map_christ

theorem linChrist_map (hg : niceM g x) (hh : niceM h x) (i j k) :
    linChrist (fun y => (g y).map φ) (fun y => (h y).map φ) x i j k =
      φ (linChrist g h x i j k) := by
  unfold linChrist
  rw [inv_map_field, e.dm_map hg, e.dm_map hh]
  symm
  apply EE.map_linChrist

theorem boundary_map (hg : niceM g x) (hh : niceM h x) (i) :
    boundary (fun y => φ (μ y)) (fun y => (g y).map φ) (fun y => (h y).map φ) x i =
      φ (boundary μ g h x i) := by
  unfold boundary
  rw [inv_map_field, e.dm_map hg, e.dm_map hh]
  symm
  apply EE.map_boundary

theorem nabla_map (hg : niceM g x) (hh : niceM h x) (i) :
    nabla (fun y => (g y).map φ) (fun y => (h y).map φ) x i =
      (nabla g h x i).map φ := by
  ext j k
  simp only [nabla, EE.nabla, Matrix.map_apply, Matrix.of_apply, e.dm_map hh,
    e.christ_map hg, map_sub, map_sum, map_add, map_mul]

theorem divCov_map (hg : niceM g x) (hh : niceM h x) (i) :
    divCov (fun y => (g y).map φ) (fun y => (h y).map φ) x i =
      φ (divCov g h x i) := by
  simp only [divCov, EE.divCov, EE.nabla, Matrix.map_apply, Matrix.of_apply, e.dm_map hh,
    inv_map_field, e.christ_map hg, map_sub, map_sum, map_add, map_mul]

theorem divDen_map (hg : niceM g x) (hh : niceM h x) (i) :
    divDen (fun y => (g y).map φ) (fun y => (h y).map φ) x i =
      φ (divDen g h x i) := by
  simp only [divDen, EE.divDen, Matrix.map_apply, e.dm_map hh,
    e.christ_map hg, map_sum, map_add, map_mul]

omit [Algebra ℚ E] [Algebra ℚ L]
variable {Y : (ι → F) → ι → E}

theorem lieCov_map (hY : niceV Y x) (hg : niceM g x) :
    lieCov (fun y i => φ (Y y i)) (fun y => (g y).map φ) x =
      (lieCov Y g x).map φ := by
  ext i j
  simp only [lieCov, EE.lieCov, Matrix.map_apply, Matrix.of_apply, e.dm_map hg,
    e.dv_map hY, map_sum, map_add, map_mul]

theorem lieDen_map (hY : niceV Y x) (hg : niceM g x) :
    lieDen (fun y i => φ (Y y i)) (fun y => (g y).map φ) x =
      (lieDen Y g x).map φ := by
  ext i j
  simp only [lieDen, EE.lieDen, Matrix.map_apply, Matrix.of_apply, e.dm_map hg,
    e.dv_map hY, map_sum, map_add, map_sub, map_mul]

end

variable [Field F] [Spots F F] [Algebra F E] [Laws F E]

theorem isVolumeAt_map {μ : (ι → F) → E} (hg : niceM g x) (hμ : IsVolumeAt g μ x) :
    IsVolumeAt (fun y => (g y).map φ) (fun y => φ (μ y)) x := by
  refine ⟨e.nice_map hμ.nice, ?_⟩
  filter_upwards [hg.eventually, hμ.nice.eventually, hμ.compat] with y hy ny cy
  intro i
  rw [e.D_map ny, e.dm_map hy, inv_map_field, cy i, EE.map_linVol]

variable [Algebra F L] [Laws F L]

omit [Algebra ℚ E] [Algebra ℚ L] in
theorem ddm_map [Finite κ] [Finite α] {f : (ι → F) → Matrix κ α E} (hf : niceM f x) :
    ddm (fun y => (f y).map φ) x = fun i j => (ddm f x i j).map φ := by
  funext i j
  have he : (fun y => dm (fun z => (f z).map φ) y j)
      =ᶠ[hood x] fun y => (dm f y j).map φ :=
    hf.eventually.mono fun _ hy => congrFun (e.dm_map hy) j
  rw [ddm, dm_congr (nice_dm (e.niceM_map hf) j) he, e.dm_map (nice_dm hf j)]
  rfl

theorem dChrist_map (hg : niceM g x) (i j k l) :
    dChrist (fun y => (g y).map φ) x i j k l =
      φ (dChrist g x i j k l) := by
  unfold dChrist
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_dChrist

theorem riemannUp_map (hg : niceM g x) (i j k l) :
    riemannUp (fun y => (g y).map φ) x i j k l =
      φ (riemannUp g x i j k l) := by
  unfold riemannUp
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_riemannUp

theorem riemann_map (hg : niceM g x) (i j k l) :
    riemann (fun y => (g y).map φ) x i j k l =
      φ (riemann g x i j k l) := by
  unfold riemann
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_riemann

theorem ricci_map (hg : niceM g x) :
    ricci (fun y => (g y).map φ) x =
      (ricci g x).map φ := by
  unfold ricci
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_ricci

theorem scalar_map (hg : niceM g x) :
    scalar (fun y => (g y).map φ) x =
      φ (scalar g x) := by
  unfold scalar
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_scalar

theorem einstein_map (hg : niceM g x) :
    einstein (φ Λ) (fun y => (g y).map φ) x =
      (einstein Λ g x).map φ := by
  unfold einstein
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_einstein

theorem density_map (hg : niceM g x) :
    density (φ Λ) (fun y => φ (μ y)) (fun y => (g y).map φ) x =
      (density Λ μ g x).map φ := by
  unfold density
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_density

theorem lagr_map (hg : niceM g x) :
    lagr (φ Λ) (fun y => φ (μ y)) (fun y => (g y).map φ) x =
      φ (lagr Λ μ g x) := by
  unfold lagr
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_lagr

theorem weyl_map (hg : niceM g x) (i j k l) :
    weyl (fun y => (g y).map φ) x i j k l =
      φ (weyl g x i j k l) := by
  unfold weyl
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg]
  symm
  apply EE.map_weyl

theorem linDChrist_map (hg : niceM g x) (hh : niceM h x) (i j k l) :
    linDChrist (fun y => (g y).map φ) (fun y => (h y).map φ) x i j k l =
      φ (linDChrist g h x i j k l) := by
  unfold linDChrist
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linDChrist

theorem linRiemannUp_map (hg : niceM g x) (hh : niceM h x) (i j k l) :
    linRiemannUp (fun y => (g y).map φ) (fun y => (h y).map φ) x i j k l =
      φ (linRiemannUp g h x i j k l) := by
  unfold linRiemannUp
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linRiemannUp

theorem linRiemann_map (hg : niceM g x) (hh : niceM h x) (i j k l) :
    linRiemann (fun y => (g y).map φ) (fun y => (h y).map φ) x i j k l =
      φ (linRiemann g h x i j k l) := by
  unfold linRiemann
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linRiemann

theorem linRicci_map (hg : niceM g x) (hh : niceM h x) :
    linRicci (fun y => (g y).map φ) (fun y => (h y).map φ) x =
      (linRicci g h x).map φ := by
  unfold linRicci
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linRicci

theorem linScalar_map (hg : niceM g x) (hh : niceM h x) :
    linScalar (fun y => (g y).map φ) (fun y => (h y).map φ) x =
      φ (linScalar g h x) := by
  unfold linScalar
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linScalar

theorem linEinstein_map (hg : niceM g x) (hh : niceM h x) :
    linEinstein (φ Λ) (fun y => (g y).map φ) (fun y => (h y).map φ) x =
      (linEinstein Λ g h x).map φ := by
  unfold linEinstein
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linEinstein

theorem linDensity_map (hg : niceM g x) (hh : niceM h x) :
    linDensity (φ Λ) (fun y => φ (μ y)) (fun y => (g y).map φ) (fun y => (h y).map φ) x =
      (linDensity Λ μ g h x).map φ := by
  unfold linDensity
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linDensity

theorem linLagr_map (hg : niceM g x) (hh : niceM h x) :
    linLagr (φ Λ) (fun y => φ (μ y)) (fun y => (g y).map φ) (fun y => (h y).map φ) x =
      φ (linLagr Λ μ g h x) := by
  unfold linLagr
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linLagr

theorem linWeyl_map (hg : niceM g x) (hh : niceM h x) (i j k l) :
    linWeyl (fun y => (g y).map φ) (fun y => (h y).map φ) x i j k l =
      φ (linWeyl g h x i j k l) := by
  unfold linWeyl
  rw [inv_map_field, e.dm_map hg, e.ddm_map hg, e.dm_map hh, e.ddm_map hh]
  symm
  apply EE.map_linWeyl

end ScalarMap

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot
