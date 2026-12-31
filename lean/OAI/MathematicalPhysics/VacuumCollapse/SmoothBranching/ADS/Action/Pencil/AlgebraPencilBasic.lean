module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil.APIAlgebraGraph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.AlgebraSymmetries
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomIcon

/-!
# The principal pencil: basic properties

Provides `Pencil.API` and `Pencil.GraphAPI`: covariance, smooth dependence,
the gradings of the principal symbol, its solder derivative, and the graph
constraint. Its kernel and cancellation properties are proved later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily
open CEFE Matrix Reflection RM
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-!
## Linear algebra of the pencil

Preliminaries on its real, packed matrices. Extraction and trimming,
reflection covariance, mass, polarized slopes.
-/

section

open Pack

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

attribute [local instance] makeReflectionAPI makeCovarianceAPI makeSymmetryAPI

/-! ### Pairings

It is convenient to reason by testing on real encodings.
-/

section
variable {E F I J : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
variable [Fintype I] [Fintype J]
variable (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))

lemma star_adjoint_dot (x) (A : Matrix I J ℂ) (y) :
    star x ⬝ᵥ Aᴴ *ᵥ y = star (A *ᵥ x) ⬝ᵥ y := by rw [star_mulVec, dotProduct_mulVec]

lemma star_move_dot (x) (A : Matrix I J ℂ) (y) :
    star x ⬝ᵥ A *ᵥ y = star (Aᴴ *ᵥ x) ⬝ᵥ y := by rw [← star_adjoint_dot, conjTranspose_conjTranspose]

lemma ext_dot {z w : I → ℂ}
    (h : ∀ x, enc d x ⬝ᵥ z = enc d x ⬝ᵥ w) : z = w :=
  ext_dot_enc d fun x => by rw [dotProduct_comm, h, dotProduct_comm]

lemma mat_ext_dot {A B : Matrix I J ℂ}
    (h : ∀ x y, enc d x ⬝ᵥ A *ᵥ enc e y = enc d x ⬝ᵥ B *ᵥ enc e y) : A = B :=
  matrix_ext_enc e fun _ => ext_dot d (fun _ => h ..)

lemma adj_apply {A : Matrix I J ℂ} (x : E) (g : F → E) (z : F)
    (ha : ∀ y, A *ᵥ enc e y = enc d (g y))
    (hz : ∀ y, d (g y) ⬝ᵥ d x = e y ⬝ᵥ e z) :
    Aᴴ *ᵥ enc d x = enc e z := by
  refine ext_dot e fun y => ?_
  conv_lhs => rw [← star_enc e, star_adjoint_dot, ha, star_enc]
  rw [dot_enc, dot_enc, hz]

lemma eval_dot {f : E → ℝ} (hf : IsLinearMap ℝ f) (x) :
    enc d x ⬝ᵥ (fun i => (f (vector d i) : ℂ)) = (f x : ℂ) := by
  let g := hf.mk' f
  change _ = (g x : ℂ)
  conv_rhs => rw [← sum_vector d x, map_sum]
  simp only [map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, dotProduct, enc_apply]
  rfl

lemma eval_bil {f : E → F → ℝ} (hf : IsBilinearMap ℝ f)
    (A : Matrix I J ℂ)
    (ha : ∀ i j, A i j = (bias * f (vector d i) (vector e j) : ℝ)) (x y) :
    enc d x ⬝ᵥ A *ᵥ enc e y = (bias * f x y : ℝ) := by
  have hs {G : Type} [AddCommGroup G] [Module ℝ G] {g : G → ℝ}
      (hg : IsLinearMap ℝ g) : IsLinearMap ℝ (fun x => bias * g x) :=
    ⟨fun u v => by rw [hg.map_add, mul_add],
     fun r v => by rw [hg.map_smul, mul_smul_comm]⟩
  have ht (i) : A i = (fun j => (↑(bias * f (vector d i) (vector e j)) : ℂ)) := funext (ha i)
  have hu : A *ᵥ enc e y = (fun i => (↑(bias * f (vector d i) y) : ℂ)) := by
    funext i
    change A i ⬝ᵥ _ = _
    rw [ht, dotProduct_comm]
    exact eval_dot e (hs (g := f _) ⟨hf.add_right _, fun c z => hf.smul_right ..⟩) y
  rw [hu]
  exact eval_dot d (hs (g := fun x => f x y) ⟨fun _ _ => hf.add_left .., fun _ _ => hf.smul_left ..⟩) x
end

/-! ### Selectors -/

def packC := Pack.one lor
def packF := Pack.two lor
def packGrad := Pack.one packA

lemma rowA_enc (u) : rowA *ᵥ enc phase u = enc packA u.a :=
  matrix_mulVec_enc phase packA (f := Phase.a) (by poly_fam) _

lemma rowB_enc (u) : rowB *ᵥ enc phase u = enc packB u.b :=
  matrix_mulVec_enc phase packB (f := Phase.b) (by poly_fam) _

lemma rowC_enc (u) : rowC *ᵥ enc phase u = enc packC u.c :=
  matrix_mulVec_enc phase packC (f := Phase.c) (by poly_fam) _

lemma rowF_enc (u) : rowF *ᵥ enc phase u = enc packF u.F :=
  matrix_mulVec_enc phase packF (f := Phase.F) (by poly_fam) _

lemma rowVals_enc (u) : rowVals *ᵥ enc state u = enc phase u.vals :=
  matrix_mulVec_enc state phase (f := State.vals) (by poly_fam) _

lemma rowGrad_enc (u) : rowGrad *ᵥ enc state u = enc packGrad u.grad :=
  matrix_mulVec_enc state packGrad (f := State.grad) (by poly_fam) _

def onlyA (a : Frm TAlg) : Phase := (a, 0, 0, 0)

lemma rowA_adj (a) : rowAᴴ *ᵥ enc packA a = enc phase (onlyA a) := by
  refine adj_apply _ _ _ _ _ rowA_enc fun y => ?_
  rw [dot_phase]
  dsimp only [onlyA, Phase.a, Phase.b, Phase.c, Phase.F]
  simp only [map_zero, dotProduct_zero, add_zero, packA]

set_option backward.isDefEq.respectTransparency.types false in
lemma rowVals_adj (a) : rowValsᴴ *ᵥ enc phase a = enc state (a, 0) := by
  refine adj_apply _ _ _ _ _ rowVals_enc fun y => ?_
  simp only [dot_state, State.vals, State.grad, map_zero, dotProduct_zero, add_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma rowGrad_adj (a) : rowGradᴴ *ᵥ enc packGrad a = enc state (0, a) := by
  refine adj_apply _ _ _ _ _ rowGrad_enc fun y => ?_
  simp only [dot_state, State.vals, State.grad, map_zero, dotProduct_zero, zero_add, packGrad, packA]

lemma trim_enc (u) : trimA *ᵥ enc phase u = enc phase u.withoutA :=
  matrix_mulVec_enc phase phase (f := Phase.withoutA) (by poly_fam) _

theorem trimA_idem : trimA * trimA = trimA := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, trim_enc, trim_enc]
  rfl

theorem rowA_right : rowA * rowAᴴ = 1 := by
  refine matrix_ext_enc packA fun _ => ?_
  rw [← mulVec_mulVec, rowA_adj, rowA_enc, one_mulVec]
  rfl

theorem rowA_left : rowAᴴ * rowA = 1 - trimA := by
  refine matrix_ext_enc phase fun u => ?_
  rw [← mulVec_mulVec, rowA_enc, rowA_adj, sub_mulVec, one_mulVec, trim_enc, ← map_sub]
  exact congrArg _ (show onlyA u.a = u - u.withoutA from
    Prod.ext (sub_zero u.a).symm (Prod.ext (sub_self u.b).symm
      (Prod.ext (sub_self u.c).symm (sub_self u.F).symm)))

theorem trimA_adj : trimAᴴ = trimA := by
  rw [← sub_sub_self (1 : Matrix _ _ _) trimA, ← rowA_left,
    conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]

lemma rowA_trim : rowA * trimA = 0 := by
  rw [← sub_sub_self (1 : Matrix _ _ _) trimA, ← rowA_left, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, rowA_right, Matrix.one_mul, sub_self]

lemma trim_rowA : trimA * rowAᴴ = 0 := by
  rw [← trimA_adj, ← conjTranspose_mul, rowA_trim, conjTranspose_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma rowA_apply (v) (i) : (rowA *ᵥ v) i = v (.inl i) := by
  have ht (u) : enc packA u.a i = enc phase u (.inl i) := by
    rw [enc_apply, enc_apply]
    rfl
  rw [← re_add_im phase v, mulVec_add, mulVec_smul, rowA_enc, rowA_enc]
  simp only [Pi.add_apply, Pi.smul_apply, ht]

theorem rowA_mul {J : Type} (M : Matrix Ix.Phase J ℂ) (i j) :
    (rowA * M) i j = M (.inl i) j :=
  rowA_apply (fun k => M k j) i

set_option backward.isDefEq.respectTransparency.types false in
lemma rowGrad_apply (v) (i) : (rowGrad *ᵥ v) i = v (.inr i) := by
  have ht (u) : enc packGrad u.grad i = enc state u (.inr i) := by
    rw [enc_apply, enc_apply]
    rfl
  rw [← re_add_im state v, mulVec_add, mulVec_smul, rowGrad_enc, rowGrad_enc]
  simp only [Pi.add_apply, Pi.smul_apply, ht]

/-! ### Extraction -/

lemma proj_enc (q u) : proj q *ᵥ enc phase u = enc phase (project (0, q) u) :=
  matrix_mulVec_enc _ _ (StabilizerAPI.project_lin _) _

lemma proj_idem (q) : proj q * proj q = proj q := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, proj_enc, proj_enc,
    StabilizerAPI.project_eq (StabilizerAPI.project_admissible _ _)]

lemma proj_trim (q) : proj q * trimA = trimA * proj q := by
  refine matrix_ext_enc phase fun u => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, trim_enc, proj_enc, proj_enc, trim_enc]
  refine congrArg _ (Prod.ext ?_ rfl)
  exact funext fun i => (StabilizerAPI.projectAlg_lin (0, q)).map_zero

lemma main_def (q) : main q = proj q * trimA * rowVals := rfl

lemma extract_def (q h) : extract q h =
    main q + proj q * rowAᴴ * ((-Complex.I) • icon₁ h) * rowGrad := rfl

theorem trim_main (q) : trimA * main q = main q := by
  rw [main_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← proj_trim,
    Matrix.mul_assoc (proj q), trimA_idem]

theorem rowA_extract (q h) : rowA * extract q h = conn q h :=
  Matrix.ext fun i j => rowA_mul (extract q h) i j

theorem trim_extract (q h) : trimA * extract q h = main q := by
  rw [extract_def, Matrix.mul_add, trim_main, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← proj_trim, Matrix.mul_assoc (proj q), trim_rowA, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]

theorem extract_eq (q h) : extract q h = main q + rowAᴴ * conn q h := by
  rw [← rowA_extract, ← Matrix.mul_assoc, rowA_left, Matrix.sub_mul, trim_extract, Matrix.one_mul,
    add_sub_cancel]

lemma conn_def (q h) :
    conn q h = rowA * (proj q * rowAᴴ * ((-Complex.I) • icon₁ h) * rowGrad) := by
  rw [← rowA_extract, extract_def, ← trim_main q, Matrix.mul_add, ← Matrix.mul_assoc, rowA_trim,
    Matrix.zero_mul, zero_add]

lemma proj_extract (q h) : proj q * extract q h = extract q h := by
  simp only [extract_def, main_def, Matrix.mul_add, ← Matrix.mul_assoc, proj_idem]

/-! ### Mass and first variation -/

open TensorAPI

lemma mass_entry (q e i j) : mass q e i j =
    (bias * quadratic (0, q) e (vector phase i) (vector phase j) : ℝ) := rfl

lemma mass_eval (q e u v) : enc phase u ⬝ᵥ mass q e *ᵥ enc phase v =
    (bias * quadratic (0, q) e u v : ℝ) :=
  eval_bil _ _ (quadratic_bil ..) _ (mass_entry q e) u v

lemma slope_eval (q e d u v) : enc phase u ⬝ᵥ slope q e d *ᵥ enc phase v =
    (bias * current (0, q) e d u v : ℝ) :=
  eval_bil _ _ (current_bil ..) _ (fun _ _ => rfl) u v

theorem mass_adj (q e) : (mass q e)ᴴ = mass q e := by
  refine Matrix.ext fun i j => ?_
  rw [conjTranspose_apply, mass_entry, mass_entry, Complex.star_def, Complex.conj_ofReal,
    quadratic_comm]

theorem mass_trim (q e) : mass q e * trimA = mass q e := by
  refine mat_ext_dot phase phase fun _ _ => ?_
  rw [← mulVec_mulVec, trim_enc, mass_eval, mass_eval]
  rfl

theorem trim_mass (q e) : trimA * mass q e = mass q e := by
  rw [← mass_adj, ← trimA_adj, ← conjTranspose_mul, mass_trim]

lemma dK_def (q e d) : dK q e d = (main q)ᴴ * slope q e d * main q := rfl

lemma tri_eval (q e a u v) :
    enc phase u ⬝ᵥ Matrix.of (triCell q e a) *ᵥ enc phase v =
      (bias * triple (0, q) e (vector packA a) u v : ℝ) :=
  eval_bil _ _ (triple_bil ..) _ (fun _ _ => rfl) u v

theorem dK_leg (q e a) :
    dK q e (legDir a) = (main q)ᴴ * Matrix.of (triCell q e a) * main q := by
  have h : trimAᴴ * Matrix.of (triCell q e a) * trimA = slope q e (legDir a) := by
    refine mat_ext_dot phase phase fun u v => ?_
    rw [slope_eval, ← mulVec_mulVec, trim_enc, ← mulVec_mulVec, ← star_enc phase u,
      star_adjoint_dot, trim_enc, star_enc, tri_eval, triple_withoutA]
    rfl
  rw [dK_def, ← h]
  simp only [← Matrix.mul_assoc, ← conjTranspose_mul, trim_main]
  rw [Matrix.mul_assoc, trim_main]

/-! ### Covariance -/

open ReflectionAPI CovarianceAPI SymmetryAPI

lemma viaConn_swing (r) : Swing (viaConnMat r) 4 := swing (viaConn_unit r)

lemma viaConn_enc (r q u) :
    viaConnMat r q *ᵥ enc packA u = enc packA (viaConn r q u) :=
  matrix_mulVec_enc packA packA ((viaConn_unit r).lin q) _

lemma viaPhase_swing (r) : Swing (viaPhaseMat r) 6 := swing (viaPhase_unit r)

lemma viaPhase_enc (r q u) :
    viaPhaseMat r q *ᵥ enc phase u = enc phase (viaPhase r q u) :=
  matrix_mulVec_enc phase phase ((viaPhase_unit r).lin q) _

lemma viaState_swing (r) : Swing (viaStateMat r) 6 := swing (viaState_unit r)

lemma viaState_enc (r q u) :
    viaStateMat r q *ᵥ enc state u = enc state (viaState r q u) :=
  matrix_mulVec_enc state state ((viaState_unit r).lin q) _

theorem rowA_via (r q) : rowA * viaPhaseMat r q = viaConnMat r q * rowA := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, viaPhase_enc, rowA_enc, rowA_enc, viaConn_enc]
  rfl

theorem trim_via (r q) : trimA * viaPhaseMat r q = viaPhaseMat r q * trimA := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, viaPhase_enc, trim_enc, trim_enc, viaPhase_enc]
  dsimp only [viaPhase, Phase.withoutA, Phase.a, Phase.b, Phase.c, Phase.F]
  rw [((viaConn_unit r).lin q).map_zero]

theorem proj_via (r q) : proj q * viaPhaseMat r q = viaPhaseMat r q * proj (r.space q) := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, viaPhase_enc, proj_enc, proj_enc, viaPhase_enc]
  exact congrArg _ (project_via r (0, q) _)

theorem main_via (r q) : main q * viaStateMat r q = viaPhaseMat r q * main (r.space q) := by
  have h : rowVals * viaStateMat r q = viaPhaseMat r q * rowVals := by
    refine matrix_ext_enc state fun _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, viaState_enc, rowVals_enc, rowVals_enc, viaPhase_enc]
    rfl
  rw [main_def, main_def, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    Matrix.mul_assoc (proj q), trim_via, ← Matrix.mul_assoc, proj_via]
  simp only [Matrix.mul_assoc]

lemma via_op (r q) {A B : Matrix Ix.Phase Ix.Phase ℂ}
    (h : ∀ u v, enc phase (viaPhase r q u) ⬝ᵥ A *ᵥ enc phase (viaPhase r q v) =
      enc phase u ⬝ᵥ B *ᵥ enc phase v) : A * viaPhaseMat r q = viaPhaseMat r q * B := by
  have H : (viaPhaseMat r q)ᴴ * (A * viaPhaseMat r q) = B := by
    refine mat_ext_dot phase phase fun u v => ?_
    conv_lhs => rw [← mulVec_mulVec, ← mulVec_mulVec, ← star_enc phase u, star_adjoint_dot,
      viaPhase_enc, viaPhase_enc, star_enc]
    exact h ..
  rw [← H, ← Matrix.mul_assoc, (viaPhase_swing r).adjoint r, (viaPhase_swing r).inv,
    Matrix.one_mul]

theorem mass_via (r q e) :
    mass q (turnSolder q e) * viaPhaseMat r q = viaPhaseMat r q * mass (r.space q) e := by
  refine via_op r q (fun u v => ?_)
  rw [mass_eval, mass_eval]
  exact congrArg (fun x => ((bias * x : ℝ) : ℂ)) (quadratic_via r (0, q) ..)

theorem dK_via (r q e d) :
    dK q (turnSolder q e) (turnSolder q d) * viaStateMat r q =
      viaStateMat r q * dK (r.space q) e d := by
  have hs : slope q (turnSolder q e) (turnSolder q d) * viaPhaseMat r q =
      viaPhaseMat r q * slope (r.space q) e d := by
    refine via_op r q (fun u v => ?_)
    rw [slope_eval, slope_eval]
    exact congrArg (fun x => ((bias * x : ℝ) : ℂ)) (current_via r (0, q) ..)
  have hm := congrArg conjTranspose (main_via r (r.space q))
  rw [space_inv, conjTranspose_mul, conjTranspose_mul, (viaPhase_swing r).adjoint r,
    (viaState_swing r).adjoint r, space_inv] at hm
  rw [dK_def, dK_def, Matrix.mul_assoc, main_via, ← Matrix.mul_assoc, Matrix.mul_assoc _ _
    (viaPhaseMat r q), hs, ← Matrix.mul_assoc, ← hm]
  simp only [Matrix.mul_assoc]

/-! ### Probes -/

theorem probe_real (e n m) : star (probe e n m) = probe e n m :=
  funext fun _ => Complex.conj_ofReal _

lemma probe_eval (e n m u) :
    enc packA u ⬝ᵥ probe e n m = mdot (e *ᵥ n) (legPart u *ᵥ m) :=
  eval_dot packA (f := fun u => mdot (e *ᵥ n) (legPart u *ᵥ m)) (by poly_fam) _

theorem probe_turn (r q e n m) :
    probe (turnSolder q e) (turnLeg q n) (turnLeg q m) =
      connSign r • (viaConnMat r q *ᵥ probe e n m) := by
  let v := probe (turnSolder q e) (turnLeg q n) (turnLeg q m)
  have h : (viaConnMat r q)ᴴ *ᵥ v = connSign r • probe e n m := by
    refine ext_dot packA fun u => ?_
    conv_lhs =>
      rw [← star_enc, star_adjoint_dot, viaConn_enc, star_enc]
      unfold v
    rw [probe_eval, dotProduct_smul, probe_eval, viaConn, PairingAPI.legPart_lin.map_smul,
      legPart_turn, smul_mulVec, turnSolder_apply, turnSolder_apply, Internal.mdot_bil.smul_right,
      mdot_turn, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  rw [← mulVec_smul, ← h, mulVec_mulVec, (viaConn_swing r).adjoint r, (viaConn_swing r).inv,
    one_mulVec]

end

/-!
## Structure of the normalized pencil

Hermitian property, real structure, scaling and solder dependence.
-/

section

open Pack

lemma rowB_trim : rowB * trimA = rowB := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, trim_enc, rowB_enc, rowB_enc]
  rfl

lemma rowC_trim : rowC * trimA = rowC := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, trim_enc, rowC_enc, rowC_enc]
  rfl

lemma rowF_trim : rowF * trimA = rowF := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, trim_enc, rowF_enc, rowF_enc]
  rfl

lemma through_trim {I : Type} {A : Matrix I Ix.Phase ℂ} (hA : A * trimA = A) (q h) :
    A * extract q h = A * main q := by
  conv_lhs => rw [← hA, Matrix.mul_assoc, trim_extract]

lemma through_trim₂ {A : Matrix Ix.Phase Ix.Phase ℂ}
    (hA : A * trimA = A) (hB : trimA * A = A) (q h) :
    (extract q h)ᴴ * A * extract q h = (main q)ᴴ * A * main q := by
  rw [Matrix.mul_assoc, through_trim hA, ← Matrix.mul_assoc, ← hB,
    ← Matrix.mul_assoc, ← trimA_adj, ← conjTranspose_mul, trim_extract, trimA_adj, hB]

lemma raw_def (q e ζ) :
    raw q e ζ = mass q e + (kineticBlock ζ + (kineticBlock ζ)ᴴ) := rfl

lemma excess_def (q ζ h) : excess q ζ h = 1 - inject ζ * extract q h := rfl

lemma K_def (q e ζ h) : K q e ζ h =
    (extract q h)ᴴ * raw q e ζ * extract q h + gram (excess q ζ h) +
    gram (gaugeA ζ h * extract q h) +
    gram (gaugeR ζ h * extract q h) + gram (gaugeD ζ h * extract q h) := rfl

lemma raw_adj (q e ζ) : (raw q e ζ)ᴴ = raw q e ζ := by
  rw [raw_def, conjTranspose_add, mass_adj, conjTranspose_add, conjTranspose_conjTranspose,
    add_comm (kineticBlock ζ)]

theorem K_adj (q e ζ h) : (K q e ζ h)ᴴ = K q e ζ h := by
  simp only [K_def, gram, conjTranspose_add, conjTranspose_mul, raw_adj,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem K_sub (q e g ζ h) :
    K q e ζ h - K q g ζ h = (main q)ᴴ * (mass q e - mass q g) * main q := by
  rw [K_def, K_def]
  simp only [add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, raw_def]
  exact through_trim₂
    (by rw [Matrix.sub_mul, mass_trim, mass_trim]) (by rw [Matrix.mul_sub, trim_mass, trim_mass]) q h

/-! ### Conjugation -/

section
variable {I J : Type} (A B : Matrix I J ℂ)

lemma cj_add : (A + B).map conj = A.map conj + B.map conj :=
  Matrix.map_add _ (_root_.map_add _) _ _

lemma cj_sub : (A - B).map conj = A.map conj - B.map conj :=
  Matrix.map_sub _ (_root_.map_sub _) _ _

lemma cj_adj : Aᴴ.map conj = (A.map conj)ᴴ := rfl

lemma cj_C (z : ℂ) : (z • A).map conj = conj z • A.map conj :=
  Matrix.ext fun i j => _root_.map_mul conj z (A i j)

lemma cj_R (z : ℝ) : (z • A).map conj = z • A.map conj :=
  Matrix.ext fun _ _ => by
    simp only [Matrix.map_apply, Matrix.smul_apply, Complex.real_smul, _root_.map_mul, Complex.conj_ofReal]

lemma cj_matrix {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ)) (f : E → F) :
    (matrix d e f).map conj = matrix d e f := Matrix.ext (conj_matrix d e f)
variable {f : (Fin 4 → ℂ) → Matrix I J ℂ}

lemma lin_neg (h : IsLinearMap ℂ f) (v) : f (-v) = -f v := by
  rw [← neg_one_smul ℂ v, h.map_smul, neg_one_smul]

lemma lin_smul (h : IsLinearMap ℂ f) (t : ℝ) (v) : f (t • v) = t • f v := by
  rw [← Complex.coe_smul, h.map_smul, Complex.coe_smul]
end

theorem main_real (q) : (main q).map (conj : ℂ → ℂ) = main q := by
  simp only [main_def, Matrix.map_mul, proj, Ambient.proj, trimA, rowVals, cj_matrix]

lemma column_real (ζ) : star (column ζ) = column ζ :=
  funext fun _ => Complex.conj_ofReal _

lemma column_lin : IsLinearMap ℝ column :=
  ⟨fun _ _ => funext fun _ => Complex.ofReal_add ..,
   fun _ _ => funext fun _ => Complex.ofReal_mul ..⟩

variable [IconAPI]

theorem extract_conj (q h) : extract q (-star h) = (extract q h).map (conj : ℂ → ℂ) := by
  rw [extract_def, extract_def, cj_add, main_real]
  simp only [Matrix.map_mul, cj_C, cj_adj, proj, Ambient.proj, rowA, rowGrad, cj_matrix]
  rw [(Icon.mat _).icon₁_conj, lin_neg (Icon.mat _).icon₁_lin, _root_.map_neg,
    Complex.conj_I, neg_smul, smul_neg, neg_neg, neg_neg]

theorem conn_conj (q h) : conn q (-star h) = (conn q h).map (conj : ℂ → ℂ) := by
  rw [← rowA_extract, ← rowA_extract, extract_conj, Matrix.map_mul, rowA, cj_matrix]

lemma raw_cj (q e ζ) : (raw q e ζ).map conj = raw q e (-ζ) := by
  have h : (mass q e).map conj = mass q e :=
    Matrix.ext fun _ _ => by rw [Matrix.map_apply, mass_entry, Complex.conj_ofReal]
  have g : (kineticBlock ζ).map conj = kineticBlock (-ζ) := by
    simp only [kineticBlock, rowA, rowB, drive, Matrix.map_mul, cj_adj, cj_matrix]
    rw [cj_C, (Icon.mat _).wedge₁_conj, column_real, column_lin.map_neg,
      lin_neg (Icon.mat _).wedge₁_lin, Complex.conj_I, smul_neg, neg_smul]
  rw [raw_def, raw_def, cj_add, cj_add, h, cj_adj, g]

lemma inject_cj (ζ) : (inject ζ).map conj = inject (-ζ) := by
  simp only [inject, cj_add, Matrix.map_mul, cj_adj, rowVals, rowA, rowGrad, trimA, cj_matrix]
  rw [cj_C, (Icon.mat _).wedge₀_conj, column_real, column_lin.map_neg,
    lin_neg (Icon.mat _).wedge₀_lin, Complex.conj_I, smul_neg, neg_smul]

theorem K_conj (q e ζ h) : K q e (-ζ) (-star h) = (K q e ζ h).map (conj : ℂ → ℂ) := by
  have ex : (excess q ζ h).map conj = excess q (-ζ) (-star h) := by
    rw [excess_def, excess_def, cj_sub,
      Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), Matrix.map_mul, inject_cj,
      extract_conj]
  have a : (gaugeA ζ h).map conj = gaugeA (-ζ) (-star h) := by
    rw [gaugeA, gaugeA, Matrix.map_mul, rowA, cj_matrix, cj_R, cj_C, (Icon.mat _).icon₁_conj,
      _root_.map_neg, Complex.conj_I, neg_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      lin_neg (Icon.mat _).icon₁_lin, smul_neg, neg_smul, neg_neg]
  have r : (gaugeR ζ h).map conj = gaugeR (-ζ) (-star h) := by
    rw [gaugeR, gaugeR, Matrix.map_mul, Matrix.map_mul, rowC, cj_matrix, (Icon.mat _).wedge₀_conj,
      column_real, (Icon.mat _).icon₁_conj, column_lin.map_neg, lin_neg (Icon.mat _).wedge₀_lin,
      lin_neg (Icon.mat _).icon₁_lin, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have d : (gaugeD ζ h).map conj = gaugeD (-ζ) (-star h) := by
    rw [gaugeD, gaugeD, Matrix.map_neg _ (_root_.map_neg _), Matrix.map_mul, Matrix.map_mul,
      rowF, cj_matrix, (Icon.mat _).wedge₁_conj, column_real, (Icon.mat _).icon₂_conj,
      column_lin.map_neg, lin_neg (Icon.mat _).wedge₁_lin, lin_neg (Icon.mat _).icon₂_lin,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  simp only [K_def, gram, cj_add, Matrix.map_mul, cj_adj, ex, a, r, d, raw_cj, ← extract_conj]

/-! ### Scaling

After composing with extraction every term has weight zero:
a single connection row costs weight −1, exactly balanced by
the kinetic cross term or the A measurement.
-/

theorem conn_smul (t : ℝ) (q h) : conn q (t • h) = t • conn q h := by
  rw [conn_def, conn_def, lin_smul (Icon.mat _).icon₁_lin, smul_comm (-Complex.I) t,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]

section
variable {t : ℝ} (ht : t ≠ 0) (q : S3) (e : Mat 4 4) (ζ : V 4) (h : Fin 4 → ℂ)

include ht

omit [IconAPI] in
lemma balance {I J L : Type} [Fintype J] (A : Matrix I J ℂ) (B : Matrix J L ℂ) :
    (t • A) * (t⁻¹ • B) = A * B := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ ht]

lemma excess_smul : excess q (t • ζ) (t⁻¹ • h) = excess q ζ h := by
  simp only [excess_def, inject, Matrix.add_mul, Matrix.mul_assoc, trim_extract, rowA_extract]
  rw [column_lin.map_smul, lin_smul (Icon.mat _).wedge₀_lin, conn_smul,
    smul_comm Complex.I t, balance ht]

lemma gaugeA_smul :
    gaugeA (t • ζ) (t⁻¹ • h) * extract q (t⁻¹ • h) = gaugeA ζ h * extract q h := by
  simp only [gaugeA, Matrix.mul_assoc, rowA_extract]
  rw [smul_dotProduct, dotProduct_smul, lin_smul (Icon.mat _).icon₁_lin,
    conn_smul, smul_comm (-Complex.I) t⁻¹]
  simp only [smul_eq_mul, mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_comm (ζ ⬝ᵥ ζ) t⁻¹, smul_inv_smul₀ ht, inv_smul_smul₀ ht]

lemma gaugeR_smul :
    gaugeR (t • ζ) (t⁻¹ • h) * extract q (t⁻¹ • h) = gaugeR ζ h * extract q h := by
  rw [gaugeR, column_lin.map_smul, lin_smul (Icon.mat _).wedge₀_lin,
    lin_smul (Icon.mat _).icon₁_lin, balance ht]
  simp only [gaugeR, Matrix.mul_assoc, through_trim rowC_trim]

lemma gaugeD_smul :
    gaugeD (t • ζ) (t⁻¹ • h) * extract q (t⁻¹ • h) = gaugeD ζ h * extract q h := by
  rw [gaugeD, column_lin.map_smul, lin_smul (Icon.mat _).wedge₁_lin,
    lin_smul (Icon.mat _).icon₂_lin, balance ht]
  simp only [gaugeD, Matrix.neg_mul, Matrix.mul_assoc, through_trim rowF_trim]

omit ht [IconAPI] in
lemma kinetic_sandwich :
    (extract q h)ᴴ * kineticBlock ζ * extract q h =
      (rowB * main q)ᴴ * (drive * ((Complex.I • wedge₁ (I := Ix.Alg) (column ζ)) * conn q h)) := by
  rw [← through_trim rowB_trim q h, conjTranspose_mul]
  simp only [kineticBlock, Matrix.mul_assoc, rowA_extract]

omit ht [IconAPI] in
lemma raw_sandwich :
    (extract q h)ᴴ * raw q e ζ * extract q h =
      (main q)ᴴ * mass q e * main q +
      ((extract q h)ᴴ * kineticBlock ζ * extract q h +
        ((extract q h)ᴴ * kineticBlock ζ * extract q h)ᴴ) := by
  simp only [raw_def, Matrix.mul_add, Matrix.add_mul,
    through_trim₂ (mass_trim q e) (trim_mass q e), conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc]

end

theorem K_smul {t : ℝ} (ht : t ≠ 0) (q e ζ h) : K q e (t • ζ) (t⁻¹ • h) = K q e ζ h := by
  rw [K_def, K_def, excess_smul ht, gaugeA_smul ht, gaugeR_smul ht, gaugeD_smul ht,
    raw_sandwich, raw_sandwich, kinetic_sandwich, kinetic_sandwich, column_lin.map_smul,
    lin_smul (Icon.mat _).wedge₁_lin, conn_smul, smul_comm Complex.I t,
    balance ht]

end

/-!
## Smooth dependence of the action pencil

Provides `Pencil.API`.
-/

section

open Pack

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

section
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma cd_partial {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F → G → G → ℝ)
    (h : ContDiff ℝ ∞ (fun x : E × F × G × G => f x.1 x.2.1 x.2.2.1 x.2.2.2))
    (a b : G) : ContDiff ℝ ∞ (fun x : E × F => f x.1 x.2 a b) :=
  h.comp (f := fun x : E × F => (x.1, x.2, a, b))
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

lemma cd_cx {f : E → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp h

lemma cd_biased {f : E → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (↑(bias * f x) : ℂ)) :=
  cd_cx (contDiff_const.mul h)

lemma cd_lin [FiniteDimensional ℝ E] {f : E → F} (h : IsLinearMap ℝ f) : ContDiff ℝ ∞ f :=
  (asCLM (h.mk' f)).contDiff

lemma cd_lin_cpx {f : (Fin 4 → ℂ) → Matrix I J ℂ} (h : IsLinearMap ℂ f) :
    ContDiff ℝ ∞ f := cd_lin ⟨h.map_add, lin_smul h⟩

variable {A : E → Matrix I J ℂ}

lemma cd_mat : ContDiff ℝ ∞ A ↔ ∀ i j, ContDiff ℝ ∞ (fun x => A x i j) := by
  change ContDiff ℝ ∞ (fun x i j => A x i j) ↔ _
  simp only [contDiff_pi]

lemma cd_mm (h : ContDiff ℝ ∞ A) {B : E → Matrix J L ℂ} (g : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => A x * B x) := by
  refine cd_mat.mpr fun i j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (cd_mat.mp h i k).mul (cd_mat.mp g k j)

lemma cd_adj (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x => (A x)ᴴ) :=
  cd_mat.mpr fun i j => Complex.conjCLE.contDiff.comp (cd_mat.mp h j i)

lemma cd_gram (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x => gram (A x)) := cd_mm (cd_adj h) h

lemma cd_matrix [FiniteDimensional ℝ F] (d : F ≃ₗ[ℝ] (I → ℝ))
    {f : E → F → F} (h : ContDiff ℝ ∞ (fun x : E × F => f x.1 x.2)) :
    ContDiff ℝ ∞ (fun x => matrix d d (f x)) := by
  refine cd_mat.mpr fun i j => cd_cx ?_
  apply contDiff_pi.mp _ i
  exact (asCLM d.toLinearMap).contDiff.comp (h.comp (contDiff_id.prodMk contDiff_const))
end

theorem probe_smooth : ContDiff ℝ ∞ (fun x : Mat 4 4 × V 4 × V 4 => probe x.1 x.2.1 x.2.2) := by
  refine contDiff_pi.mpr fun a => cd_cx ?_
  poly_fam

theorem probe_bil (e) : IsBilinearMap ℝ (probe e) := by
  constructor <;> intros <;> funext a <;>
    simp only [probe, mulVec_add, mulVec_smul, Internal.mdot_bil.add_left,
      Internal.mdot_bil.add_right, Internal.mdot_bil.smul_left, Internal.mdot_bil.smul_right,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul]

theorem proj_smooth : ContDiff ℝ ∞ Ambient.proj :=
  cd_matrix phase StabilizerAPI.project_smooth

theorem triCell_smooth : ContDiff ℝ ∞ (fun x : Tcr × Mat 4 4 => AtI.triCell x.1 x.2) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => cd_biased ?_
  exact TensorAPI.triple_smooth.comp
    (f := fun x : Tcr × Mat 4 4 => (x.1, x.2, vector packA a, vector phase i, vector phase j))
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

theorem quartCell_smooth : ContDiff ℝ ∞ AtI.quartCell := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b =>
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => cd_biased ?_
  exact TensorAPI.quart_smooth.comp
    (f := fun x : Tcr => (x, vector packA a, vector packA b, vector phase i, vector phase j))
    (contDiff_id.prodMk contDiff_const)

theorem mass_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 => Ambient.mass x.1 x.2) := by
  refine cd_mat.mpr fun i j => cd_biased ?_
  exact cd_partial AtI.quadratic TensorAPI.quadratic_smooth _ _

lemma slope_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × Mat 4 4 => Ambient.slope x.1 x.2.1 x.2.2) := by
  refine cd_mat.mpr fun i j => cd_biased ?_
  exact TensorAPI.current_smooth.comp
    (f := fun x : Tcr × Mat 4 4 × Mat 4 4 => (x.1, x.2.1, x.2.2, vector phase i, vector phase j))
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_const)))

theorem main_smooth : ContDiff ℝ ∞ Ambient.main :=
  cd_mm (cd_mm proj_smooth contDiff_const) contDiff_const

theorem dK_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × Mat 4 4 => Ambient.dK x.1 x.2.1 x.2.2) :=
  cd_mm (cd_mm (cd_adj (main_smooth.comp contDiff_fst)) slope_smooth)
    (main_smooth.comp contDiff_fst)

section
open SmoothBranching.Extensions
variable [IconAPI]

theorem extract_smooth : ContDiff ℝ ∞
    (fun x : Tcr × (Fin 4 → ℂ) => Ambient.extract x.1 x.2) := by
  unfold Ambient.extract
  exact (main_smooth.comp contDiff_fst).add
    (cd_mm (cd_mm (cd_mm (proj_smooth.comp contDiff_fst) contDiff_const)
      (contDiff_const.fun_smul ((cd_lin_cpx (Icon.mat _).icon₁_lin).comp contDiff_snd)))
      contDiff_const)

theorem conn_smooth : ContDiff ℝ ∞
    (fun x : Tcr × (Fin 4 → ℂ) => Ambient.conn x.1 x.2) :=
  cd_mat.mpr fun i j => cd_mat.mp extract_smooth (.inl i) j

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : E → Tcr} {e : E → Mat 4 4} {ζ : E → V 4} {h : E → Fin 4 → ℂ}
variable (hi : ContDiff ℝ ∞ I) (he : ContDiff ℝ ∞ e)
variable (hz : ContDiff ℝ ∞ ζ) (hh : ContDiff ℝ ∞ h)
include hz

lemma inject_cd : ContDiff ℝ ∞ (fun x => inject (ζ x)) := by
  unfold inject
  exact contDiff_const.add (cd_mm (cd_mm contDiff_const (contDiff_const.fun_smul
    ((cd_lin_cpx (Icon.mat _).wedge₀_lin).comp ((cd_lin column_lin).comp hz)))) contDiff_const)

include hi he in
lemma raw_cd : ContDiff ℝ ∞ (fun x => Ambient.raw (I x) (e x) (ζ x)) := by
  have hk : ContDiff ℝ ∞ (fun x => kineticBlock (ζ x)) := by
    unfold kineticBlock
    exact cd_mm (cd_mm contDiff_const (contDiff_const.fun_smul
      ((cd_lin_cpx (Icon.mat _).wedge₁_lin).comp ((cd_lin column_lin).comp hz)))) contDiff_const
  exact (mass_smooth.comp (f := fun x => (I x, e x)) (hi.prodMk he)).add (hk.add (cd_adj hk))

include hh

lemma gaugeA_cd : ContDiff ℝ ∞ (fun x => gaugeA (ζ x) (h x)) := by
  unfold gaugeA
  exact cd_mm ((hz.dotProduct hz).fun_smul (contDiff_const.fun_smul
    ((cd_lin_cpx (Icon.mat _).icon₁_lin).comp hh))) contDiff_const

lemma gaugeR_cd : ContDiff ℝ ∞ (fun x => gaugeR (ζ x) (h x)) :=
  cd_mm (cd_mm ((cd_lin_cpx (Icon.mat _).wedge₀_lin).comp ((cd_lin column_lin).comp hz))
    ((cd_lin_cpx (Icon.mat _).icon₁_lin).comp hh)) contDiff_const

lemma gaugeD_cd : ContDiff ℝ ∞ (fun x => gaugeD (ζ x) (h x)) := by
  unfold gaugeD
  apply ContDiff.neg
  exact cd_mm (cd_mm ((cd_lin_cpx (Icon.mat _).wedge₁_lin).comp ((cd_lin column_lin).comp hz))
    ((cd_lin_cpx (Icon.mat _).icon₂_lin).comp hh)) contDiff_const

include hi he

lemma K_cd : ContDiff ℝ ∞ (fun x => Ambient.K (I x) (e x) (ζ x) (h x)) := by
  have hx : ContDiff ℝ ∞ (fun x => Ambient.extract (I x) (h x)) :=
    extract_smooth.comp (f := fun x => (I x, h x)) (hi.prodMk hh)
  have hy : ContDiff ℝ ∞ (fun x => Ambient.excess (I x) (ζ x) (h x)) :=
    contDiff_const.sub (cd_mm (inject_cd hz) hx)
  exact ((((cd_mm (cd_mm (cd_adj hx) (raw_cd hi he hz)) hx).add (cd_gram hy)).add
    (cd_gram (cd_mm (gaugeA_cd hz hh) hx))).add
    (cd_gram (cd_mm (gaugeR_cd hz hh) hx))).add (cd_gram (cd_mm (gaugeD_cd hz hh) hx))

end

section
variable [IconAPI]

theorem K_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × V 4 × (Fin 4 → ℂ) =>
      Ambient.K x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  K_cd contDiff_fst contDiff_snd.fst contDiff_snd.snd.fst contDiff_snd.snd.snd

end

/-! ### First variation -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma diff_line {f : E → F} {x : E} (h : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  let g (t : ℝ) := x + t • v
  have hg : HasDerivAt g v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h' : HasFDerivAt f (fderiv ℝ f x) (g 0) := by
    simpa only [g, zero_smul, add_zero] using h.hasFDerivAt
  exact h'.comp_hasDerivAt 0 hg

lemma diff_lin [FiniteDimensional ℝ E] {f : ℝ → E} {f'} {g : E → F}
    (hg : IsLinearMap ℝ g) (h : HasDerivAt f f' 0) :
    HasDerivAt (fun t => g (f t)) (g f') 0 :=
  (asCLM (hg.mk' g)).hasFDerivAt.comp_hasDerivAt 0 h

variable {I J : Type} [Fintype I] [Fintype J]

lemma diff_mat {f : ℝ → Matrix I J ℂ} {f' : Matrix I J ℂ} :
    HasDerivAt f f' 0 ↔ ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0 := by
  change HasDerivAt (fun t i j => f t i j) (fun i j => f' i j) 0 ↔ _
  simp only [hasDerivAt_pi]

lemma diff_congr (M : Matrix I J ℂ) {f : ℝ → Matrix I I ℂ} {f'}
    (h : HasDerivAt f f' 0) : HasDerivAt (fun t => Mᴴ * f t * M) (Mᴴ * f' * M) 0 :=
  diff_lin (g := fun A => Mᴴ * A * M)
    ⟨fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul],
     fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul]⟩ h

end

lemma mass_diff (q e d) :
    HasDerivAt (fun t : ℝ => mass q (e + t • d)) (slope q e d) 0 := by
  refine diff_mat.mpr fun i j => ?_
  obtain ⟨h, g⟩ := TensorAPI.quadratic_deriv (0, q) e (vector phase i) (vector phase j)
  have hf := diff_line h d
  rw [g] at hf
  exact (hf.const_mul bias).ofReal_comp

variable [IconAPI]

theorem K_hasFDeriv (q e ζ h) :
    DifferentiableAt ℝ (fun g => K q g ζ h) e ∧
      ∀ d, fderiv ℝ (fun g => K q g ζ h) e d = dK q e d := by
  have hcd : ContDiff ℝ ∞ (fun g => K q g ζ h) :=
    K_cd contDiff_const contDiff_id contDiff_const contDiff_const
  have hf := hcd.differentiable (by simp) e
  refine ⟨hf, fun d => (diff_line hf d).unique ?_⟩
  have hs (g) : K q g ζ h =
      (main q)ᴴ * (mass q g - mass q e) * main q + K q e ζ h :=
    sub_eq_iff_eq_add.mp (K_sub ..)
  conv in K _ _ _ _ => rw [hs]
  exact (diff_congr _ ((mass_diff q e d).sub_const _)).add_const _

theorem makeAPI : API where
  probe_smooth := Pencil.probe_smooth
  probe_bil := Pencil.probe_bil
  probe_real := Pencil.probe_real
  probe_turn := Pencil.probe_turn
  triCell_smooth := Pencil.triCell_smooth
  quartCell_smooth := Pencil.quartCell_smooth
  proj_smooth := Pencil.proj_smooth
  main_smooth := Pencil.main_smooth
  extract_smooth := Pencil.extract_smooth
  conn_smooth := Pencil.conn_smooth
  mass_smooth := Pencil.mass_smooth
  K_smooth := Pencil.K_smooth
  dK_smooth := Pencil.dK_smooth
  trimA_idem := Pencil.trimA_idem
  trimA_adj := Pencil.trimA_adj
  rowA_right := Pencil.rowA_right
  rowA_left := Pencil.rowA_left
  rowA_mul := Pencil.rowA_mul
  trim_main := Pencil.trim_main
  rowA_extract := Pencil.rowA_extract
  trim_extract := Pencil.trim_extract
  extract_eq := Pencil.extract_eq
  main_real := Pencil.main_real
  conn_smul := Pencil.conn_smul
  conn_conj := Pencil.conn_conj
  extract_conj := Pencil.extract_conj
  mass_adj := Pencil.mass_adj
  trim_mass := Pencil.trim_mass
  mass_trim := Pencil.mass_trim
  K_sub := Pencil.K_sub
  K_adj := Pencil.K_adj
  K_conj := Pencil.K_conj
  K_smul := Pencil.K_smul
  K_hasFDeriv := Pencil.K_hasFDeriv
  dK_leg := Pencil.dK_leg
  rowA_via := Pencil.rowA_via
  trim_via := Pencil.trim_via
  proj_via := Pencil.proj_via
  main_via := Pencil.main_via
  mass_via := Pencil.mass_via
  dK_via := Pencil.dK_via

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Pencil.makeAPI

end

/-!
## Principal graph constraint and normal equation

Provides `Pencil.GraphAPI`. Also proves the reduction to a variational
equation on phases, allowing forcing.
-/

section

open Pack

set_option backward.isDefEq.respectTransparency.types false in
lemma rowGrad_left : rowGrad * rowGradᴴ = 1 := by
  refine matrix_ext_enc packGrad fun _ => ?_
  rw [← mulVec_mulVec, rowGrad_adj, rowGrad_enc, one_mulVec]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma rowVals_left : rowVals * rowValsᴴ = 1 := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, rowVals_adj, rowVals_enc, one_mulVec]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma rowGrad_vals : rowGrad * rowValsᴴ = 0 := by
  refine matrix_ext_enc phase fun _ => ?_
  rw [← mulVec_mulVec, rowVals_adj, rowGrad_enc, zero_mulVec]
  exact (enc packGrad).map_zero

lemma rowVals_grad : rowVals * rowGradᴴ = 0 := by
  rw [← conjTranspose_conjTranspose rowVals, ← conjTranspose_mul, rowGrad_vals, conjTranspose_zero]

lemma grad_inject (ζ) :
    rowGrad * inject ζ = (Complex.I • wedge₀ (column ζ)) * rowA := by
  simp only [inject, Matrix.mul_add, ← Matrix.mul_assoc, rowGrad_vals, Matrix.zero_mul,
    zero_add, rowGrad_left, Matrix.one_mul]

lemma vals_inject (ζ) : rowVals * inject ζ = trimA := by
  simp only [inject, Matrix.mul_add, ← Matrix.mul_assoc, rowVals_grad, Matrix.zero_mul,
    add_zero, rowVals_left, Matrix.one_mul]

lemma extract_inject [IconAPI] (q) {ζ h} (hu : column ζ ⬝ᵥ h = 1) :
    extract q h * inject ζ = proj q := by
  simp only [extract_def, main_def, Matrix.add_mul, Matrix.mul_assoc, vals_inject,
    grad_inject, trimA_idem]
  rw [← Matrix.mul_assoc _ _ rowA, Matrix.smul_mul, Matrix.mul_smul,
    (Icon.mat _).cartan₀, hu, one_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
    one_smul, Matrix.one_mul, rowA_left, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]

def penalty (ζ h) :=
  gram (gaugeA ζ h) + gram (gaugeR ζ h) + gram (gaugeD ζ h)

lemma gram_comp {I J L : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (X : Matrix J L ℂ) :
    gram (A * X) = Xᴴ * gram A * X := by
  simp only [gram, conjTranspose_mul, Matrix.mul_assoc]

lemma K_penalty (q e ζ h) :
    K q e ζ h =
      (extract q h)ᴴ * (raw q e ζ + penalty ζ h) * extract q h + gram (excess q ζ h) := by
  simp only [K_def, penalty, gram_comp, Matrix.mul_add, Matrix.add_mul]
  rw [add_right_comm _ (gram (excess q ζ h)), add_right_comm _ (gram (excess q ζ h)),
    add_right_comm _ (gram (excess q ζ h))]
  simp only [add_assoc]

/-- A phase equation tested on the admissible subspace
(`proj` need not be orthogonal). -/
def Silent (q : S3) (w : Ix.Phase → ℂ) : Prop := (proj q)ᴴ *ᵥ w = 0

variable {q : S3} {e : Mat 4 4} {ζ : V 4} {h : Fin 4 → ℂ}

lemma silent_of_test {w}
    (hw : ∀ x, proj q *ᵥ x = x → star x ⬝ᵥ w = 0) : Silent q w := by
  refine ext_dot phase fun u => ?_
  rw [dotProduct_zero, ← star_enc, star_adjoint_dot]
  exact hw _ (by rw [mulVec_mulVec, proj_idem])

lemma Silent.test {w x} (hw : Silent q w) (hx : proj q *ᵥ x = x) : star x ⬝ᵥ w = 0 := by
  rw [← hx, ← star_adjoint_dot, hw, dotProduct_zero]

variable [IconAPI]

lemma silent_extract (hu : column ζ ⬝ᵥ h = 1) (w) :
    (extract q h)ᴴ *ᵥ w = 0 ↔ Silent q w := by
  unfold Silent
  constructor
  · intro h
    rw [← extract_inject q hu, conjTranspose_mul, ← mulVec_mulVec, h, mulVec_zero]
  · intro h
    rw [← proj_extract, conjTranspose_mul, ← mulVec_mulVec, h, mulVec_zero]

open scoped ComplexOrder in
lemma graph_reduce (hu : column ζ ⬝ᵥ h = 1) (w v) :
    (extract q h)ᴴ *ᵥ w + gram (excess q ζ h) *ᵥ v = 0 ↔
      inject ζ *ᵥ (extract q h *ᵥ v) = v ∧ Silent q w := by
  have ex : extract q h * excess q ζ h = 0 := by
    rw [excess_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, extract_inject q hu,
      proj_extract, sub_self]
  have idm : excess q ζ h * excess q ζ h = excess q ζ h := by
    nth_rw 1 [excess_def]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ex, Matrix.mul_zero, sub_zero]
  have ker : inject ζ *ᵥ (extract q h *ᵥ v) = v ↔ excess q ζ h *ᵥ v = 0 := by
    rw [excess_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero, eq_comm]
  rw [ker, ← silent_extract hu, gram, ← mulVec_mulVec]
  constructor
  · intro hv
    have h0 := congrArg (fun x => star (excess q ζ h *ᵥ v) ⬝ᵥ x) hv
    rw [dotProduct_add, star_adjoint_dot, star_adjoint_dot, dotProduct_zero, mulVec_mulVec, ex,
      zero_mulVec, star_zero, zero_dotProduct, zero_add, mulVec_mulVec, idm,
      dotProduct_star_self_eq_zero] at h0
    rw [h0, mulVec_zero, add_zero] at hv
    exact ⟨h0, hv⟩
  · rintro ⟨hx, hy⟩
    rw [hx, mulVec_zero, add_zero, hy]

lemma normal (hu : column ζ ⬝ᵥ h = 1) (j v) :
    K q e ζ h *ᵥ v = (extract q h)ᴴ *ᵥ j ↔
      inject ζ *ᵥ (extract q h *ᵥ v) = v ∧
      Silent q ((raw q e ζ + penalty ζ h) *ᵥ (extract q h *ᵥ v) - j) := by
  rw [← graph_reduce hu, mulVec_sub, sub_add_eq_add_sub, sub_eq_zero,
    K_penalty, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

lemma normal₀ (hu : column ζ ⬝ᵥ h = 1) (v) :
    K q e ζ h *ᵥ v = 0 ↔
      inject ζ *ᵥ (extract q h *ᵥ v) = v ∧
      Silent q ((raw q e ζ + penalty ζ h) *ᵥ (extract q h *ᵥ v)) := by
  simpa only [mulVec_zero, sub_zero] using (normal (q := q) (e := e) hu 0 v)

omit [IconAPI] in
lemma wedge₀_apply {I : Type} [Fintype I] (z v i) (a : I) :
    (wedge₀ z *ᵥ v) (i, a) = z i * v a := by
  classical
  simp only [mulVec, dotProduct, wedge₀, of_apply, Micro.unit_apply, mul_ite, ite_mul, mul_one,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem makeGraphAPI : GraphAPI where
  inject hu hv := ((normal₀ hu _).mp hv).1
  grad {q e ζ h v} hu hv i := by
    funext a
    conv_lhs => rw [← rowGrad_apply v, ← ((normal₀ hu _).mp hv).1]
    rw [mulVec_mulVec, grad_inject, ← mulVec_mulVec, mulVec_mulVec v, rowA_extract,
      smul_mulVec, Pi.smul_apply, wedge₀_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Pencil.makeGraphAPI

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil
