module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopMachine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Rings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Complex waves on outward chambers

Basic conventions shared across several arguments; cf. PRS II.A.

* `Twist`: translation multiplier on a field (we use the curried convention
  `Ground` for calendar time).
* `InBall`: zero past the rim of a chamber, allowing periodic copies.
* `fshop`, `bshop`: the forward problem (zero inflow, implemented by working
  on a spatial torus and imposing support); and the backward problem
  (restriction/quotient, formulated after time reversal).
* `wcC`: local complexified wave operator.
* `mach`, `op`: the actual machine with a delay, and its complexified linear
  operator. We use the real machine theory by taking all real probes of a
  complex wave (`pairing`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Set WJ Ha Micro
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

def Twist (P : ℝ) (z : ℂ) {E : Type*} [SMul ℂ E] (u : Ground E) : Prop :=
  ∀ t, u (t + P) = z • u t

def InBall (r : ℝ) {E : Type*} [Zero E] (u : Ground E) : Prop :=
  ∀ t x, x ∈ outer r → u t x = 0

def fshop (r : ℝ) : Shop := ⟨univ, fun _ => outer r, outerStencil⟩
def bshop (r : ℝ) : Shop := ⟨ball r, fun _ => ∅, ballStencil⟩
def shop (back : Bool) (r : ℝ) : Shop := if back then bshop r else fshop r

variable {I : Type}

/-- Take real probes pointwise. -/
def pairing : Ground (I → ℂ) ≃ₗ[ℂ] Cx (Ground (I → ℝ)) where
  toFun u := Cx.ofLinear {
    toFun w t x i := (w * u t x i).re
    map_add' _ _ := by funext t x i; exact congrArg Complex.re (add_mul ..)
    map_smul' _ _ := by funext t x i; rw [smul_mul_assoc, Complex.smul_re]; rfl
  }
  invFun v t x i := ⟨v.re t x i, v.im t x i⟩
  map_add' u v := Cx.ext fun _ => by
    funext t x i
    exact congrArg Complex.re (mul_add ..)
  map_smul' _ _ := Cx.ext fun _ => by
    funext t x i
    exact congrArg Complex.re (mul_assoc ..).symm
  left_inv u := by
    funext t x i
    let z := u t x i
    change Complex.mk (1 * z).re (-Complex.I * z).re = z
    simp
  right_inv v := Cx.ext fun w => by
    refine Eq.trans ?_ (Cx.formula v w).symm
    funext t x i
    exact Complex.mul_re w ⟨_, _⟩

theorem pairing_apply (u : Ground (I → ℂ)) (w : ℂ) (t : ℝ) (x : V 3) (i : I) :
    pairing u w t x i = (w * u t x i).re := rfl

theorem pairing_re (u : Ground (I → ℂ)) (t : ℝ) (x : V 3) (i : I) :
    (pairing u).re t x i = (u t x i).re :=
  congrArg Complex.re (one_mul _)

theorem pairing_im (u : Ground (I → ℂ)) (t : ℝ) (x : V 3) (i : I) :
    (pairing u).im t x i = (u t x i).im := by
  rw [Cx.im, pairing_apply]
  simp

irreducible_def pairConj (A : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ)) :
    Ground (I → ℂ) →ₗ[ℂ] Ground (I → ℂ) :=
  pairing.symm.toLinearMap ∘ₗ Cx.map A ∘ₗ pairing.toLinearMap

theorem pairing_pairConj (A : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ))
    (u : Ground (I → ℂ)) (w : ℂ) :
    pairing (pairConj A u) w = A (pairing u w) := by
  rw [pairConj_def]
  exact DFunLike.congr_fun (pairing.apply_symm_apply _) w

def mach (L : Ground (LC I ℝ)) (d : Delay I) : Machine I :=
  ⟨L, .actual, 0, 0, d⟩

section

variable [Fintype I] (L : Ground (LC I ℝ)) (d : Delay I)

def op : Ground (I → ℂ) →ₗ[ℂ] Ground (I → ℂ) :=
  pairConj (mach L d).op

def wcC (u : Ground (I → ℂ)) : Ground (I → ℂ) :=
  fun t x => (L t x).toComplex.resid (u.j2 t x)

theorem pairing_op (u : Ground (I → ℂ)) (w : ℂ) :
    pairing (op L d u) w = (mach L d).op (pairing u w) :=
  pairing_pairConj ..

theorem mach_delay :
    (mach L d).op = (mach L .off).op + d.actL := by
  rw [(show (mach L .off).NoDelay from rfl).op_eq_now, Machine.op_def]
  rfl

theorem op_delay :
    op L d = op L .off + pairConj d.actL := by
  refine LinearMap.ext fun u => pairing.injective (Cx.ext fun w => ?_)
  rw [LinearMap.add_apply, map_add, Cx.add_apply, pairing_op, pairing_op,
    pairing_pairConj, mach_delay L d, LinearMap.add_apply]

theorem mach_off {T : Set ℝ} {u : Ground (I → ℝ)} (hu : u.Class 2 T)
    {t : ℝ} (ht : t ∈ T) (x : V 3) :
    (mach L .off).op u t x = (L t x).resid (u.j2 t x) := by
  rw [(show (mach L .off).NoDelay from rfl).op_apply hu ht]
  change (WaveChoice.actual.op L u t + (0 : He.Damp).op 0 u t) x = _
  rw [He.Damp.op_off, Pi.zero_apply, add_zero, WaveChoice.op_actual]

end

/-! ## Real probes -/

section
variable [Fintype I]

def project (w : ℂ) : (I → ℂ) →L[ℝ] (I → ℝ) :=
  ((Complex.reLm ∘ₗ LinearMap.mulLeft ℝ w).compLeft I).toContinuousLinearMap

theorem project_apply (w : ℂ) (a : I → ℂ) (i : I) :
    project w a i = (w * a i).re := rfl

theorem project_ext {a b : I → ℂ} (h : ∀ w, project w a = project w b) : a = b :=
  funext fun i => Complex.ext
    (by simpa only [project_apply, one_mul] using congrFun (h 1) i)
    (by simpa [project_apply] using congrFun (h (-Complex.I)) i)

theorem norm_project (w : ℂ) (a : I → ℂ) :
    ‖project w a‖ ≤ ‖w‖ * ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  refine (Complex.abs_re_le_norm (w * a i)).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)

def fuse : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun a i := ⟨a.1 i, a.2 i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := by funext; apply Complex.ext <;> simp
  }

theorem fuse_project (a : I → ℂ) :
    fuse (project 1 a, project (-Complex.I) a) = a := by
  funext i
  change Complex.mk (project 1 a i) (project (-Complex.I) a i) = _
  simp [project_apply]

variable {u : Ground (I → ℂ)} {T : Set ℝ} {k : ℕ}

theorem pairing_project (u : Ground (I → ℂ)) (w : ℂ) (t : ℝ) (x : V 3) :
    pairing u w t x = project w (u t x) := rfl

theorem Class_pairing (hu : u.Class k T) (w : ℂ) :
    (pairing u w).Class k T :=
  fun t ht x => (project (I := I) w).contDiff.contDiffAt.comp _ (hu t ht x)

theorem Class_of_pairing (hu : ∀ w, (pairing u w).Class k T) :
    u.Class k T := by
  intro t ht x
  rw [show u.uncurry = _ from funext fun _ => (fuse_project _).symm]
  exact fuse.contDiff.contDiffAt.comp _ ((hu 1 t ht x).prodMk (hu (-Complex.I) t ht x))

theorem Per_pairing (hu : u.Per T) (w : ℂ) : (pairing u w).Per T :=
  fun t ht x k => congrArg (project w) (hu t ht x k)

theorem Per_of_pairing (hu : ∀ w, (pairing u w).Per T) : u.Per T :=
  fun t ht x k => project_ext fun w => hu w t ht x k

theorem InBall.pairing {r : ℝ} (hu : InBall r u) (w : ℂ) :
    InBall r (pairing u w) :=
  fun t x hx => by rw [pairing_project, hu t x hx, map_zero]

theorem InBall.of_pairing {r : ℝ} (hu : ∀ w, InBall r (Storm.pairing u w)) :
    InBall r u :=
  fun t x hx => project_ext fun w => by rw [map_zero]; exact hu w t x hx

theorem twist_iff_pairing {P : ℝ} {z : ℂ} :
    Twist P z u ↔ ∀ w t, pairing u w (t + P) = pairing u (w * z) t := by
  have h (w : ℂ) : pairing u (w * z) = pairing (z • u) w := by
    rw [map_smul, Cx.smul_apply]
  constructor
  · intro ht w t
    funext x
    rw [h, pairing_project, pairing_project, ht]
    rfl
  · intro ht t
    funext x
    refine project_ext fun w => ?_
    exact congrFun ((ht w t).trans (congrFun (h w) t)) x

theorem project_mulVec (w : ℂ) (A : Matrix I I ℝ) (x : I → ℂ) :
    project w (A.map Complex.ofReal *ᵥ x) = A *ᵥ project w x := by
  funext i
  simp only [project_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  simp

theorem project_resid (w : ℂ) (A : LC I ℝ) (j : Jet2 (I → ℂ)) :
    project w (A.toComplex.resid j) =
      A.resid ((project w j.1.1, fun i => project w (j.1.2 i)),
        fun i i' => project w (j.2 i i')) := by
  simp only [LC.toComplex, LC.resid, LC.a, LC.b, LC.c, boxJet, LC.lower, map_neg,
    map_add, map_sum, map_smul, project_mulVec]

theorem j2_pairing (hu : u.Class 2 T) (w : ℂ) {t : ℝ} (ht : t ∈ T) (x : V 3) :
    (pairing u w).j2 t x =
      ((project w (u.j2 t x).1.1, fun i => project w ((u.j2 t x).1.2 i)),
        fun i j => project w ((u.j2 t x).2 i j)) :=
  Prod.ext (Prod.ext rfl
    (funext fun _ => pd_clm_comp (project (I := I) w) ((hu t ht x).differentiableAt (by decide))))
    (funext fun i => funext fun j => pds_clm_comp (l := [i,j]) (project (I := I) w) (hu t ht x))

theorem op_off_apply (L : Ground (LC I ℝ)) (hu : u.Class 2 T) {t : ℝ} (ht : t ∈ T) :
    op L .off u t = wcC L u t := by
  funext x
  refine project_ext fun w => ?_
  rw [← pairing_project, pairing_op, mach_off _ (Class_pairing hu w) ht, wcC, project_resid,
    j2_pairing hu w ht]

theorem op_off (L : Ground (LC I ℝ)) (hu : u.Class 2 univ) :
    op L .off u = wcC L u :=
  funext fun _ => op_off_apply _ hu (mem_univ _)

end

/-! ## Support and twist algebra -/

variable {E : Type*} {r P : ℝ} {z : ℂ} {u v : Ground E}

theorem InBall.mono [Zero E] {r' : ℝ} (hu : InBall r u) (h : r ≤ r') :
    InBall r' u :=
  fun t x hx => hu t x (outer_anti h hx)

section
variable [AddCommGroup E]

theorem InBall.zero : InBall r (0 : Ground E) := fun _ _ _ => rfl

theorem InBall.add (hu : InBall r u) (hv : InBall r v) : InBall r (u + v) :=
  fun t x hx => by rw [Pi.add_apply, Pi.add_apply, hu t x hx, hv t x hx, zero_add]

theorem InBall.sub (hu : InBall r u) (hv : InBall r v) : InBall r (u - v) :=
  fun t x hx => by rw [Pi.sub_apply, Pi.sub_apply, hu t x hx, hv t x hx, sub_self]

theorem InBall.smul {R : Type*} [SMulZeroClass R E] (hu : InBall r u) (a : R) :
    InBall r (a • u) :=
  fun t x hx => by rw [Pi.smul_apply, Pi.smul_apply, hu t x hx, smul_zero]

variable [Module ℂ E]

theorem Twist.zero : Twist P z (0 : Ground E) := fun _ => (smul_zero _).symm

theorem Twist.add (hu : Twist P z u) (hv : Twist P z v) : Twist P z (u + v) :=
  fun t => by rw [Pi.add_apply, hu, hv, Pi.add_apply, smul_add]

theorem Twist.sub (hu : Twist P z u) (hv : Twist P z v) : Twist P z (u - v) :=
  fun t => by rw [Pi.sub_apply, hu, hv, Pi.sub_apply, smul_sub]

theorem Twist.smul {R : Type*} [SMul R E] [SMulCommClass R ℂ E] (hu : Twist P z u)
    (a : R) : Twist P z (a • u) :=
  fun t => by rw [Pi.smul_apply, hu, Pi.smul_apply, smul_comm]

theorem twist_one_iff : Twist P 1 u ↔ Function.Periodic u P := by
  simp only [Twist, one_smul]; rfl

theorem Twist.sub_period (hu : Twist P z u) (hz : z ≠ 0) (t : ℝ) :
    u (t - P) = z⁻¹ • u t := by
  calc u (t - P)
    _ = z⁻¹ • u (t - P + P) := by rw [hu, inv_smul_smul₀ hz]
    _ = _ := by rw [sub_add_cancel]

theorem Twist.int (hu : Twist P z u) (hz : z ≠ 0) (n : ℤ) (t : ℝ) :
    u (t + n * P) = z ^ n • u t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hu, ih, smul_smul,
      zpow_add₀ hz, zpow_one, mul_comm z]
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, hu.sub_period hz, ih,
      smul_smul, zpow_sub₀ hz, zpow_one, div_eq_mul_inv, mul_comm z⁻¹]

end

section
open SmoothBranching.Extensions
open _root_.Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem InBall.eventually {q : V 4} (hu : InBall r u) (hq : sp q ∈ outer r) :
    u.uncurry =ᶠ[𝓝 q] 0 :=
  mem_of_superset (((tor_outer r).isOpen.preimage continuous_sp).mem_nhds hq) fun _ h => hu _ _ h

theorem InBall.pds (hu : InBall r u) (l : List (Fin 4)) :
    InBall r (Ground.curry (pds l u.uncurry)) := by
  intro t x hx
  exact (hu.eventually (q := tx t x) (by rwa [sp_tx])).pds_eq.trans pds_zero

theorem InBall.j1 (hu : InBall r u) : InBall r u.j1 :=
  fun t x hx => Prod.ext (hu t x hx) (funext fun i => hu.pds [i] t x hx)

theorem InBall.j2 (hu : InBall r u) : InBall r u.j2 :=
  fun t x hx => Prod.ext (hu.j1 t x hx)
    (funext fun i => funext fun j => hu.pds [i,j] t x hx)

theorem pds_translate (b : V 4) (f : V 4 → E) (l : List (Fin 4)) :
    pds l (fun y => f (y + b)) = fun y => pds l f (y + b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pds_cons, ih]
    funext y
    rw [pd, fderiv_comp_add_right]; rfl

theorem per_pds (hu : u.Per univ) (l : List (Fin 4)) :
    (Ground.curry (pds l u.uncurry)).Per univ := by
  intro t _ x k
  have h : (fun y => u.uncurry (y + tx 0 (grid k))) = u.uncurry := by
    funext y
    rw [Ground.uncurry_apply, Pi.add_apply, tx_zero, add_zero, sp_add, sp_tx, hu _ (mem_univ _)]
    rfl
  simpa only [h, ← tx_add, add_zero, Ground.curry_apply] using
    (congrFun (pds_translate (tx 0 (grid k)) u.uncurry l) (tx t x)).symm

theorem per_j1 (hu : u.Per univ) : u.j1.Per univ :=
  fun t ht x k => Prod.ext (hu t ht x k) (funext fun i => per_pds hu [i] t ht x k)

theorem per_j2 (hu : u.Per univ) : u.j2.Per univ :=
  fun t ht x k => Prod.ext (per_j1 hu t ht x k)
    (funext fun i => funext fun j => per_pds hu [i,j] t ht x k)

variable [Module ℂ E] [SMulCommClass ℝ ℂ E] [ContinuousConstSMul ℂ E]

theorem pds_complex_smul (z : ℂ) (f : V 4 → E) (l : List (Fin 4)) :
    pds l (z • f) = z • pds l f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pds_cons, ih]
    funext y
    rw [pd, fderiv_const_smul_field]; rfl

theorem Twist.pds (hu : Twist P z u) (l : List (Fin 4)) :
    Twist P z (Ground.curry (pds l u.uncurry)) := by
  have h : (fun y => u.uncurry (y + tx P 0)) = z • u.uncurry := by
    funext y
    rw [Ground.uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, hu]
    rfl
  intro t
  funext x
  simpa only [h, pds_complex_smul, ← tx_add, add_zero, Pi.smul_apply, Ground.curry_apply] using
    (congrFun (pds_translate (tx P 0) u.uncurry l) (tx t x)).symm

theorem Twist.j1 (hu : Twist P z u) : Twist P z u.j1 :=
  fun t => funext fun x =>
    Prod.ext (congrFun (hu t) x) (funext fun i => congrFun (hu.pds [i] t) x)

theorem Twist.j2 (hu : Twist P z u) : Twist P z u.j2 :=
  fun t => funext fun x => Prod.ext (congrFun (hu.j1 t) x)
    (funext fun i => funext fun j => congrFun (hu.pds [i,j] t) x)

end

section
variable [Fintype I] {L : Ground (LC I ℝ)} {u : Ground (I → ℂ)}

theorem complex_smul_resid (A : LC I ℂ) (z : ℂ) (j : Jet2 (I → ℂ)) :
    A.resid (z • j) = z • A.resid j := by
  simp only [LC.resid, LC.lower, boxJet, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
    Matrix.mulVec_smul, smul_comm _ z, smul_neg, smul_add, Finset.smul_sum]

theorem Twist.wcC (hu : Twist P z u) (hL : Function.Periodic L P) :
    Twist P z (wcC L u) := by
  intro t
  funext x
  rw [Pi.smul_apply, Storm.wcC, Storm.wcC, hL, hu.j2, Pi.smul_apply, complex_smul_resid]

theorem InBall.wcC (hu : InBall r u) (L : Ground (LC I ℝ)) :
    InBall r (wcC L u) := by
  intro t x hx
  rw [Storm.wcC, hu.j2 t x hx, ← LC.residL_apply, map_zero]

theorem per_wcC (hL : L.Per univ) (hu : u.Per univ) :
    (wcC L u).Per univ := by
  intro t ht x k
  rw [wcC, wcC, hL t ht, per_j2 hu t ht]

def toComplexL : LC I ℝ →L[ℝ] LC I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.map_add _ Complex.ofReal_add _ _)
      (Matrix.map_add _ Complex.ofReal_add _ _))
    map_smul' r _ :=
      have h : ∀ a : ℝ, ((r • a : ℝ) : ℂ) = r • (a : ℂ) := by simp
      Prod.ext rfl (Prod.ext (funext fun _ => Matrix.map_smul _ _ h _)
        (Matrix.map_smul _ _ h _))
  }

theorem Class_wcC {T : Set ℝ} {k : ℕ} (hL : L.Class k T) (hu : u.Class (k + 2) T) :
    (wcC L u).Class k T := by
  intro t ht x
  rw [show (wcC L u).uncurry =
    (fun z : LC I ℂ × Jet2 (I → ℂ) => z.1.resid z.2) ∘
    (fun y => ((toComplexL ∘ L.uncurry) y, u.j2.uncurry y)) from rfl]
  apply (LC.resid_cd (I := I) (K := ℂ)).contDiffAt.comp
  exact ((toComplexL (I := I)).contDiff.contDiffAt.comp _ (hL t ht x)).prodMk (hu.j2 t ht x)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
