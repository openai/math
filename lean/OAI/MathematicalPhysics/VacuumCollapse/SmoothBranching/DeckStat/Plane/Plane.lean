module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Plane profiles

Local algebra for deck welding (Rh, especially Rh1.1, Rh2.3–4).

* `mode`: real metric wave profile with transverse and longitudinal parts
* `ac`, `bc`: its Cauchy data symbol
* Encoder in cofactor momentum variables and quadratic constraint stress
* `rotH`, `rotK`: rotating the Cauchy lift to recover the polarized split fields

Use the positive temporal branch (future-increasing covector) of the wave cone.
Convention on amplitudes: actual metric profile real, second form amplitude i times
`bc`. `v` is an arbitrary spatial tensor; the TT projection is built in.
`l` is an internal vector. Slice-aligned frame `sliceCoframe`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix

open CEFE CEFE.Wave Constraint

/-! ## Positive branch -/

section
variable (h : Mat 3 3) (η : V 3)

def co : V 3 := (cholesky h)⁻¹ᵀ *ᵥ η

def size : ℝ := rad (co h η)

def normal : V 3 := dir (co h η)

def TT (v : Pol) : Pol := tt (normal h η) v

end

/-- Time reversal. -/
def flip (l : V 4) : V 4 := eta 4 *ᵥ l

/-- Zero-extend a polarization as spatial covariant tensor. -/
def extend (v : Pol) : Mat 4 4 := Matrix.of (Fin.cons 0 fun i => tx 0 (v i))

lemma extend_zero (v : Pol) (i : Fin 4) :
    extend v 0 i = 0 ∧ extend v i 0 = 0 := by
  cases i using Fin.cases <;> simp [extend]

lemma extend_spatial (v : Pol) (i j : Fin 3) :
    extend v i.succ j.succ = v i j := by simp [extend]

def profile (m : Mat 4 4) (ζ : V 4) (n : V 3) (v : Pol) (l : V 4) : Mat 4 4 :=
  let f := legsMat (polForm m n v + long4 ζ l)
  mᵀ * eta 4 * f + fᵀ * eta 4 * m

def mode (G : Mat 4 4) (η : V 3) : Pol → V 4 → Mat 4 4 :=
  profile (sliceCoframe G) (Bichar.wav G η) (normal (sliceMetric G) η)

lemma profile_symm (m : Mat 4 4) (ζ : V 4) (n : V 3) (v : Pol) (l : V 4) :
    (profile m ζ n v l).IsSymm := by
  simp [profile, Matrix.IsSymm, transpose_mul, (isSymm_eta _).eq, Matrix.mul_assoc, add_comm]

lemma mode_symm (G : Mat 4 4) (η : V 3) (v : Pol) (l : V 4) :
    (mode G η v l).IsSymm := profile_symm ..

/-! ## Spatial profiles -/

section
variable (h : Mat 3 3) (η : V 3) (v : Pol) (l : V 4)

/-- Symmetrized TT contribution (already symmetric on unit directions). -/
def transv : Mat 3 3 :=
  let w := Matrix.of (TT h η v)
  pull ((2:ℝ)⁻¹ • (w + wᵀ)) (cholesky h)

/-- Spatial metric amplitude -/
def ac : Mat 3 3 :=
  let y := (cholesky h)ᵀ *ᵥ sp l
  transv h η v + (vecMulVec η y + vecMulVec y η)

/-- Second form amplitude (without i) -/
def bc : Mat 3 3 :=
  (size h η / 2) • transv h η v + (l 0) • vecMulVec η η

lemma transv_symm : (transv h η v).IsSymm := by
  apply Matrix.IsSymm.pull
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, transpose_add, transpose_transpose, add_comm]

lemma ac_symm : (ac h η v l).IsSymm :=
  (transv_symm h η v).add (by simp [Matrix.IsSymm, add_comm, transpose_vecMulVec])

lemma bc_symm : (bc h η v l).IsSymm :=
  ((transv_symm h η v).smul _).add (by simp [Matrix.IsSymm, transpose_vecMulVec])

def encH : Mat 3 3 := fderiv ℝ toH h (ac h η v l)

def encK : Mat 3 3 := toK h (bc h η v l)

def tone : ℝ := dotPol (TT h η v) (TT h η v) / 4

/-- Source vector in encoded constraints from unit-strength stress. -/
def src : ℝ × V 3 :=
  (-2 * h.det * size h η ^ 2, size h η • (h⁻¹ *ᵥ η))

end

/-- Second form from a first jet of spacetime metric. -/
def kOp (ν : V 4) : Frm (Mat 4 4) →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d => Matrix.of fun i j =>
      -(2:ℝ)⁻¹ * ∑ l, ν l *
        (d i.succ j.succ l + d j.succ i.succ l - d l i.succ j.succ)
    map_add' := by
      intro d f
      ext i j
      simp only [of_apply, Pi.add_apply, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      ring
    map_smul' := by
      intro r d
      ext i j
      simp only [of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [mul_left_comm r]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
  }

def kData (G : Mat 4 4) := kOp (sliceNormal G)

/-! ## Rotation symbols -/

/-- Cayley chart -/
def put (r : LorAlg) : Mat 4 4 :=
  let b := (2:ℝ)⁻¹ • r.mat
  (1 - b)⁻¹ * (1 + b)

lemma put_zero : put 0 = 1 := by simp [put, LorAlg.mat_zero]

lemma spinSlots_add (p q : V 3) (a b : Mat 3 3) :
    spinSlots (p + q) (a + b) = spinSlots p a + spinSlots q b := by
  refine Prod.ext rfl ?_
  funext i; fin_cases i <;> rfl

lemma spinSlots_smul (r : ℝ) (p : V 3) (a : Mat 3 3) :
    spinSlots (r • p) (r • a) = r • spinSlots p a := by
  refine Prod.ext rfl ?_
  funext i; fin_cases i <;> rfl

lemma spinSlots_zero : spinSlots 0 0 = 0 := by simpa using spinSlots_smul 0 0 0

/-- Convert a metric amplitude, in internal frame, to a coframe amplitude -/
def coamp (n : V 3) (a : Mat 3 3) : Mat 3 3 :=
  let P := vecMulVec n n
  (2:ℝ)⁻¹ • (a + a * P - P * a)

def rotH (h : Mat 3 3) (η : V 3) : Mat 3 3 →L[ℝ] LorAlg :=
  let n := normal h η
  let r := (cholesky h)⁻¹
  LinearMap.toContinuousLinearMap {
    toFun := fun a =>
      spinSlots 0 (coamp n (pull a r) - fderiv ℝ cholesky h a * r)
    map_add' := by
      intro a b
      rw [← spinSlots_add, add_zero, add_pull, map_add, Matrix.add_mul]
      congr 1
      simp only [coamp, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
      abel
    map_smul' := by
      intro c a
      rw [RingHom.id_apply, ← spinSlots_smul, smul_zero, smul_pull, map_smul,
        Matrix.smul_mul]
      simp only [coamp, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_sub]
      rw [smul_comm _ c, ← smul_sub]
  }

/-- Acts on the *real* second form profile, i.e. removing i -/
def rotK (h : Mat 3 3) (η : V 3) : Mat 3 3 →L[ℝ] LorAlg :=
  let n := normal h η
  let r := (cholesky h)⁻¹
  LinearMap.toContinuousLinearMap {
    toFun := fun b => spinSlots ((bil (pull b r) n n / size h η) • n) 0
    map_add' := by
      intro a b
      rw [← spinSlots_add, add_zero, add_pull, add_bil, add_div, add_smul]
    map_smul' := by
      intro c a
      rw [RingHom.id_apply, ← spinSlots_smul, smul_zero, smul_pull, smul_bil,
        mul_div_assoc, mul_smul]
  }

def rot (h : Mat 3 3) (η : V 3) (v : Pol) (l : V 4) : LorAlg :=
  rotH h η (ac h η v l) + rotK h η (bc h η v l)

/-! ## Direction API -/

lemma dot_eq (x y : V 3) : dot x y = x ⬝ᵥ y := by
  rw [dot, sum3_eq]; rfl

section
variable {h : Mat 3 3} {G : Mat 4 4} {η : V 3} {k : ℕ∞ω}

section
variable (hp : h.PosDef)
include hp

lemma co_back (η : V 3) : (cholesky h)ᵀ *ᵥ co h η = η := by
  rw [co, mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ (isUnit_det_cholesky hp),
    transpose_one, one_mulVec]

lemma co_ne (he : η ≠ 0) : co h η ≠ 0 := fun eq => he (by
  rw [← co_back hp η, eq, mulVec_zero])

lemma size_pos (he : η ≠ 0) : 0 < size h η := rad_pos_iff.mpr (co_ne hp he)

lemma normal_unit (he : η ≠ 0) : dot (normal h η) (normal h η) = 1 := by
  rw [dot_eq, ← rad_eq_one]
  exact rad_dir (co_ne hp he)

lemma cd_co (η : V 3) : ContDiffAt ℝ k (fun z => co z.1 z.2) (h,η) :=
  (((contDiffAt_cholesky hp).comp (h,η) contDiffAt_fst).matrix_inv
    (isUnit_det_cholesky hp).ne_zero).matrix_transpose.matrix_mulVec contDiffAt_snd

lemma cd_size (he : η ≠ 0) : ContDiffAt ℝ k (fun z => size z.1 z.2) (h,η) :=
  (contDiffAt_rad (co_ne hp he)).comp (h,η) (cd_co hp η)

lemma cd_normal (he : η ≠ 0) : ContDiffAt ℝ k (fun z => normal z.1 z.2) (h,η) :=
  (contDiffAt_dir (co_ne hp he)).comp (h,η) (cd_co hp η)

end

section
variable (h η)

lemma size_eq : size h η = √(dot (co h η) (co h η)) := by rw [dot_eq]; rfl

lemma size_normal : size h η • normal h η = co h η := rad_smul_dir _

lemma co_neg : co h (-η) = -co h η := mulVec_neg ..
lemma co_smul (r : ℝ) : co h (r • η) = r • co h η := mulVec_smul ..

lemma size_neg : size h (-η) = size h η := by simp [size, co_neg]
lemma normal_neg : normal h (-η) = -normal h η := by simp [normal, co_neg]
lemma TT_neg : TT h (-η) = TT h η := funext fun _ => by rw [TT, normal_neg, tt_neg]; rfl

variable {r : ℝ} (hr : 0 < r)
include hr

lemma size_smul : size h (r • η) = r * size h η := by
  simp [size, co_smul, rad_smul, abs_of_pos hr]

lemma normal_smul : normal h (r • η) = normal h η := by
  simp [normal, co_smul, dir_smul hr]

lemma TT_smul : TT h (r • η) = TT h η := funext fun _ => by rw [TT, normal_smul h η hr]; rfl

end

lemma flip_time (l : V 4) : flip l 0 = -l 0 := by simp [flip, eta_mulVec_apply]

lemma flip_sp (l : V 4) : sp (flip l) = sp l := by
  funext i; simp [flip, sp, eta_mulVec_apply]

lemma flip_flip (l : V 4) : flip (flip l) = l := by
  rw [flip, flip, mulVec_mulVec, eta_mul_eta, one_mulVec]

lemma flip_neg (l : V 4) : flip (-l) = -flip l := mulVec_neg ..

/-! ## Symmetries and linearity -/

section
variable (h η) (v : Pol) (l : V 4)

lemma transv_neg : transv h (-η) v = transv h η v := by rw [transv, TT_neg]; rfl

lemma ac_flip : ac h (-η) v (-flip l) = ac h η v l := by
  simp [ac, transv_neg, sp_neg, flip_sp, mulVec_neg]

lemma bc_flip : bc h (-η) v (-flip l) = bc h η v l := by
  simp [bc, size_neg, transv_neg, flip_time]

variable {r : ℝ} (hr : 0 < r)
include hr

lemma transv_smul : transv h (r • η) v = transv h η v := by
  rw [transv, TT_smul h η hr]
  rfl

lemma ac_smul : ac h (r • η) v (r⁻¹ • l) = ac h η v l := by
  simp only [ac, transv_smul h η v hr, sp_smul, mulVec_smul, smul_vecMulVec, vecMulVec_smul,
    inv_smul_smul₀ hr.ne', smul_inv_smul₀ hr.ne']

lemma bc_smul : bc h (r • η) v (r⁻¹ • l) = r • bc h η v l := by
  simp only [bc, transv_smul h η v hr, size_smul h η hr, Pi.smul_apply, smul_eq_mul,
    smul_vecMulVec, vecMulVec_smul, smul_add]
  rw [mul_div_assoc, mul_smul, mul_smul, smul_comm (l 0) r, inv_smul_smul₀ hr.ne',
    smul_comm (l 0) r]

end

section
variable [LiftAPI] (h η)

lemma linear_TT : IsLinearMap ℝ (TT h η) := LiftAPI.linear_tt _

lemma linear_transv : IsLinearMap ℝ (transv h η) := by
  let w := fun v => Matrix.of (TT h η v)
  change IsLinearMap ℝ (fun v => pull ((2:ℝ)⁻¹ • (w v + (w v)ᵀ)) (cholesky h))
  constructor
  · intro a b
    rw [show w (a+b) = w a + w b from congrArg Matrix.of ((linear_TT h η).map_add ..),
      transpose_add, add_add_add_comm, smul_add, add_pull]
  · intro c a
    rw [show w (c • a) = c • w a from congrArg Matrix.of ((linear_TT h η).map_smul ..),
      transpose_smul, ← smul_add, smul_comm _ c, smul_pull]

lemma linear_ac : IsLinearMap ℝ (fun z : Pol × V 4 => ac h η z.1 z.2) := by
  constructor
  · intro a b
    simp only [ac, Prod.fst_add, Prod.snd_add, (linear_transv h η).map_add,
      sp_add, mulVec_add, vecMulVec_add, add_vecMulVec]
    abel
  · intro c a
    simp only [ac, Prod.smul_fst, Prod.smul_snd, (linear_transv h η).map_smul,
      sp_smul, mulVec_smul, vecMulVec_smul, smul_vecMulVec, smul_add]

lemma linear_bc : IsLinearMap ℝ (fun z : Pol × V 4 => bc h η z.1 z.2) := by
  constructor
  · intro a b
    simp only [bc, Prod.fst_add, Prod.snd_add, Pi.add_apply, (linear_transv h η).map_add,
      smul_add, add_smul]
    abel
  · intro c a
    simp only [bc, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, (linear_transv h η).map_smul,
      smul_eq_mul, mul_smul, smul_add]
    rw [smul_comm _ c]

end

lemma rotH_apply (h : Mat 3 3) (η : V 3) (a : Mat 3 3) :
    rotH h η a =
      spinSlots 0 (coamp (normal h η) (pull a (cholesky h)⁻¹) -
        fderiv ℝ cholesky h a * (cholesky h)⁻¹) := rfl

lemma rotK_apply (h : Mat 3 3) (η : V 3) (b : Mat 3 3) :
    rotK h η b =
      spinSlots ((bil (pull b (cholesky h)⁻¹) (normal h η) (normal h η) / size h η) •
        normal h η) 0 := rfl

section
variable (h η)

lemma rotH_neg : rotH h (-η) = rotH h η := by
  apply ContinuousLinearMap.ext
  intro a
  simp [rotH_apply, normal_neg, coamp]

lemma rotK_neg : rotK h (-η) = -rotK h η := by
  apply ContinuousLinearMap.ext
  intro b
  rw [_root_.neg_apply, rotK_apply, rotK_apply, normal_neg, size_neg,
    bil_neg_left, bil_neg_right, neg_neg, smul_neg,
    ← neg_one_smul ℝ (spinSlots (_ • normal h η) 0), ← spinSlots_smul,
    neg_one_smul, smul_zero]

variable {r : ℝ} (hr : 0 < r)
include hr

lemma rotH_smul : rotH h (r • η) = rotH h η := by
  apply ContinuousLinearMap.ext
  intro a
  rw [rotH_apply, rotH_apply, normal_smul h η hr]

lemma rotK_smul : rotK h (r • η) = r⁻¹ • rotK h η := by
  apply ContinuousLinearMap.ext
  intro b
  rw [_root_.smul_apply, rotK_apply, rotK_apply, normal_smul h η hr, size_smul h η hr,
    ← spinSlots_smul, smul_zero, ← mul_smul]
  rw [show ∀ x : ℝ, x / (r * size h η) = r⁻¹ * (x / size h η) by
    intro x; rw [div_mul_eq_div_div_swap, div_eq_inv_mul]]

end

/-! ## Regularity -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

open Module in
lemma cd_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E →L[ℝ] F} (hf : ∀ v, ContDiffAt ℝ k (fun z => f z v) x) :
    ContDiffAt ℝ k f x := by
  -- As in Mathlib contDiffOn_clm_apply
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let g := (e.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing _)
  exact g.comp_contDiffAt_iff.mp (contDiffAt_pi.mpr fun _ => hf _)

lemma cd_vecMulVec {n m : ℕ} {v : X → V n} {w : X → V m}
    (hv : ContDiffAt ℝ k v x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun z => vecMulVec (v z) (w z)) x :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hw j)

lemma cd_spinSlots {v : X → V 3} {a : X → Mat 3 3}
    (hv : ContDiffAt ℝ k v x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => spinSlots (v z) (a z)) x := by
  let L : V 3 × Mat 3 3 →L[ℝ] LorAlg :=
    LinearMap.toContinuousLinearMap {
      toFun := fun z => spinSlots z.1 z.2
      map_add' := fun _ _ => spinSlots_add ..
      map_smul' := fun _ _ => spinSlots_smul ..
    }
  exact L.contDiff.comp_contDiffAt x (hv.prodMk ha)

lemma cd_coamp {n : X → V 3} {a : X → Mat 3 3}
    (hn : ContDiffAt ℝ k n x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => coamp (n z) (a z)) x :=
  have hp := cd_vecMulVec hn hn
  (contDiffAt_const (c := (2:ℝ)⁻¹)).smul ((ha.add (ha.matrix_mul hp)).sub (hp.matrix_mul ha))

end

lemma cd_kOp : ContDiff ℝ k kOp := by
  refine contDiff_iff_contDiffAt.mpr fun ν =>
    cd_clm fun d => contDiffAt_matrix.mpr fun i j => ?_
  change ContDiffAt ℝ k (fun v => -(2:ℝ)⁻¹ * ∑ l, v l *
        (d i.succ j.succ l + d j.succ i.succ l - d l i.succ j.succ)) ν
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
    (contDiffAt_pi.mp contDiffAt_id l).mul contDiffAt_const)

lemma cd_kData (hg : Sliced G) : ContDiffAt ℝ k kData G :=
  cd_kOp.comp_contDiffAt G (contDiffAt_id.sliceNormal hg)

section
variable (hp : h.PosDef) (he : η ≠ 0)
include hp he

omit he in
private lemma cd_r (η : V 3) :
    ContDiffAt ℝ k (fun z => (cholesky z.1)⁻¹) (h,η) :=
  ((contDiffAt_cholesky hp).comp (h,η) contDiffAt_fst).matrix_inv
    (isUnit_det_cholesky hp).ne_zero

lemma cd_rotH : ContDiffAt ℝ k (fun z => rotH z.1 z.2) (h,η) := by
  refine cd_clm fun a => ?_
  simp only [rotH_apply]
  have dc := ((contDiffAt_cholesky (k := k+1) hp).fderiv_right le_rfl).comp (h,η) contDiffAt_fst
  exact cd_spinSlots contDiffAt_const
    ((cd_coamp (cd_normal hp he) (contDiffAt_const.pull (cd_r hp η))).sub
      ((dc.clm_apply contDiffAt_const).matrix_mul (cd_r hp η)))

lemma cd_rotK : ContDiffAt ℝ k (fun z => rotK z.1 z.2) (h,η) := by
  refine cd_clm fun b => ?_
  simp only [rotK_apply]
  have dn := cd_normal (k := k) hp he
  exact cd_spinSlots
    ((((contDiffAt_const.pull (cd_r hp η)).bil dn dn).div (cd_size hp he)
      (size_pos hp he).ne').smul dn) contDiffAt_const

variable [LiftAPI] (v : Pol) (l : V 4)

lemma cd_TT : ContDiffAt ℝ k (fun z => TT z.1 z.2.1 z.2.2) (h,η,v) := by
  unfold TT
  exact (LiftAPI.cd_tt k).comp₂_contDiffAt
    ((cd_normal hp he).comp (h,η,v) (contDiffAt_fst.prodMk contDiffAt_snd.fst))
    contDiffAt_snd.snd

lemma cd_transv : ContDiffAt ℝ k (fun z => transv z.1 z.2.1 z.2.2) (h,η,v) :=
  have w : ContDiffAt ℝ k (fun z => Matrix.of (TT z.1 z.2.1 z.2.2)) (h,η,v) :=
    contDiffAt_matrix.mpr fun i j =>
      contDiffAt_pi.mp (contDiffAt_pi.mp (cd_TT hp he v) i) j
  ((contDiffAt_const (c := (2:ℝ)⁻¹)).smul (w.add w.matrix_transpose)).pull
    ((contDiffAt_cholesky hp).comp (h,η,v) contDiffAt_fst)

lemma cd_ac : ContDiffAt ℝ k (fun z => ac z.1 z.2.1 z.2.2.1 z.2.2.2) (h,η,v,l) := by
  have y := ((contDiffAt_cholesky (k := k) hp).comp (h,η,v,l) contDiffAt_fst).matrix_transpose
    |>.matrix_mulVec contDiffAt_snd.snd.snd.sp
  exact ((cd_transv hp he v).comp (h,η,v,l)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.fst))).add
    ((cd_vecMulVec contDiffAt_snd.fst y).add (cd_vecMulVec y contDiffAt_snd.fst))

lemma cd_bc : ContDiffAt ℝ k (fun z => bc z.1 z.2.1 z.2.2.1 z.2.2.2) (h,η,v,l) := by
  have s := (cd_size (k := k) hp he).comp (h,η,v,l)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact ((s.div_const 2).smul ((cd_transv hp he v).comp (h,η,v,l)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.fst)))).add
    ((contDiffAt_pi.mp contDiffAt_snd.snd.snd 0).smul
      (cd_vecMulVec contDiffAt_snd.fst contDiffAt_snd.fst))

end

end

/-! ## Contract: symbol identities -/

class API : Prop where

  wav_eq_freq {G : Mat 4 4} (hg : Sliced G) (η : V 3) :
    Bichar.wav G η = freq (sliceCoframe G) (size (sliceMetric G) η)
      (normal (sliceMetric G) η)

  size_eq_normal {G : Mat 4 4} (hg : Sliced G) (η : V 3) :
    size (sliceMetric G) η = Bichar.wav G η ⬝ᵥ sliceNormal G

  profile_eq (m : Mat 4 4) (ζ : V 4) {n : V 3} (hn : dot n n = 1) (v : Pol) (l : V 4) :
    profile m ζ n v l =
      let y := mᵀ *ᵥ eta 4 *ᵥ l
      pull (extend (tt n v)) m + (vecMulVec ζ y + vecMulVec y ζ)

  linear_profile (m : Mat 4 4) (ζ : V 4) (n : V 3) :
    IsLinearMap ℝ (fun z : Pol × V 4 => profile m ζ n z.1 z.2)

  cd_profile (k : ℕ∞ω) : ContDiff ℝ k
    (fun z : Mat 4 4 × V 4 × V 3 × Pol × V 4 =>
      profile z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

  cd_mode {G : Mat 4 4} {η : V 3} {k : ℕ∞ω}
      (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    ContDiffAt ℝ k (fun z => mode z.1 z.2.1 z.2.2.1 z.2.2.2) (G,η,v,l)

  mode_smul (G : Mat 4 4) (η : V 3) (v : Pol) (l : V 4) {r : ℝ} (hr : 0 < r) :
    mode G (r • η) v (r⁻¹ • l) = mode G η v l

  slice_mode {G : Mat 4 4} {η : V 3}
      (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    sliceMetric (mode G η v l) = ac (sliceMetric G) η v l

  sliceData_eq (g : V 4 → Mat 4 4) (t : ℝ) (x : V 3) (hg : Sliced (g (tx t x))) :
    Coord.sliceData g t x =
      (sliceMetric (g (tx t x)), kData (g (tx t x)) (parts g (tx t x)))

  kData_mode {G : Mat 4 4} {η : V 3}
      (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    kData G (long4 (Bichar.wav G η) (mode G η v l)) = bc (sliceMetric G) η v l

  cd_put {k : ℕ∞ω} : ContDiffAt ℝ k put 0

  d_put : fderiv ℝ put 0 = LorAlg.matCL

  put_boost : ∀ᶠ r in 𝓝 0, LorentzBoost (put r)

  leg_response {G : Mat 4 4} {η : V 3}
      (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    let h := sliceMetric G
    fderiv ℝ (fun z => boostLeg z.1 z.2) (h,1)
        (ac h η v l, (rot h η v l).mat) =
      tail (waveE (sliceCoframe G) 1 (size h η) (normal h η) v l)

  spin_response {G : Mat 4 4} {η : V 3}
      (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    let h := sliceMetric G
    boostGamma h 1 (bc h η v l) (long3 η (ac h η v l)) (long3 η (rot h η v l).mat) =
      tail (waveA (sliceCoframe G) (size h η) (normal h η) v)

  d_toH {h : Mat 3 3} (hd : h.det ≠ 0) (a : Mat 3 3) :
    fderiv ℝ toH h a = (-h.det) • toK h a

  principalH {h : Mat 3 3} {η : V 3}
      (hp : h.PosDef) (he : η ≠ 0) (v : Pol) (l : V 4) :
    bil (encH h η v l) η η = 0

  principalK {h : Mat 3 3} {η : V 3}
      (hp : h.PosDef) (he : η ≠ 0) (v : Pol) (l : V 4) :
    encK h η v l *ᵥ η = 0

  /-- Quadratic stress read from encoded plane waves. -/
  stress {h : Mat 3 3} {η : V 3}
      (hp : h.PosDef) (he : η ≠ 0) (v : Pol) (l : V 4) :
    Change.lower 0 ((toH h, encK h η v l), long3 η (encH h η v l)) =
      (-tone h η v) • src h η

export API (wav_eq_freq size_eq_normal profile_eq linear_profile cd_profile cd_mode mode_smul
  slice_mode sliceData_eq kData_mode cd_put d_put put_boost leg_response spin_response
  d_toH principalH principalK stress)

lemma linear_mode [API] (G : Mat 4 4) (η : V 3) :
    IsLinearMap ℝ (fun z : Pol × V 4 => mode G η z.1 z.2) := linear_profile ..

lemma encK_symm {h : Mat 3 3} (hs : h.IsSymm) (η : V 3) (v : Pol) (l : V 4) :
    (encK h η v l).IsSymm :=
  Change.toK_symm hs (bc_symm ..)

lemma encH_symm [API] {h : Mat 3 3} (hp : h.PosDef) (η : V 3) (v : Pol) (l : V 4) :
    (encH h η v l).IsSymm := by
  rw [encH, d_toH ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit).ne_zero]
  exact (Change.toK_symm hp.isSymm (ac_symm ..)).smul _

/-! ## TT redundancy -/

section
variable [LiftAPI] {h : Mat 3 3} {η : V 3} (hp : h.PosDef) (he : η ≠ 0)
  (v : Pol) (l : V 4)
include hp he

lemma isTT_TT : IsTT (normal h η) (TT h η v) :=
  LiftAPI.isTT_tt (normal_unit hp he) v

lemma TT_TT : TT h η (TT h η v) = TT h η v :=
  LiftAPI.tt_idem (normal_unit hp he) v

lemma transv_TT : transv h η (TT h η v) = transv h η v := by rw [transv, TT_TT hp he]; rfl

lemma ac_TT : ac h η (TT h η v) l = ac h η v l := by rw [ac, transv_TT hp he]; rfl

lemma bc_TT : bc h η (TT h η v) l = bc h η v l := by rw [bc, transv_TT hp he]; rfl

lemma tone_TT : tone h η (TT h η v) = tone h η v := by rw [tone, TT_TT hp he]; rfl

lemma sum_tone :
    ∑ ij, tone h η (polUnit ij) = 1 / 2 := by
  simp only [tone, TT, ← Finset.sum_div, LiftAPI.trace_tt (normal_unit hp he)]
  norm_num

end

lemma mode_TT [LiftAPI] {G : Mat 4 4} {η : V 3}
    (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    mode G η (TT (sliceMetric G) η v) l = mode G η v l := by
  simp only [mode, TT, profile, polForm,
    LiftAPI.tt_idem (normal_unit hg.sliceMetric_posDef he)]

lemma mode_eq [API] {G : Mat 4 4} {η : V 3}
    (hg : Sliced G) (he : η ≠ 0) (v : Pol) (l : V 4) :
    mode G η v l =
      let m := sliceCoframe G
      let y := mᵀ *ᵥ eta 4 *ᵥ l
      let ζ := Bichar.wav G η
      pull (extend (TT (sliceMetric G) η v)) m +
        (vecMulVec ζ y + vecMulVec y ζ) :=
  profile_eq _ _ (normal_unit hg.sliceMetric_posDef he) _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane
