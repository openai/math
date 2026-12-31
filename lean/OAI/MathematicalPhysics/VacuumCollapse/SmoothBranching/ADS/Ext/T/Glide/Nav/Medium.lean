module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav.Gaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sailor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
Elementary pp Hamiltonian equations, reversal, and the model calculations,
for continuing the glider families (`Sailor`).

We use the covariant metric `g` as input. In Hamilton's equations the
velocity is `liftVel` and the derivative of the momentum is the
meridian `force` (extended by zero).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Function Sailor
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 2
local notation "M" => Mat 4 4

/-! ## Fiber / meridian -/

def bow : X →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap
    { toFun := top2
      map_add' := fun _ _ => ext2 rfl rfl
      map_smul' := fun _ _ => ext2 rfl rfl }

def stern : X →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap
    { toFun := bot2
      map_add' := fun _ _ => ext2 rfl rfl
      map_smul' := fun _ _ => ext2 rfl rfl }

def raft : Z × Z →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
    { toFun := uncurry stack2
      map_add' := fun _ _ => ext4 rfl rfl rfl rfl
      map_smul' := fun _ _ => ext4 rfl rfl rfl rfl }

lemma bow_raft (u v : Z) : bow (raft (u, v)) = u := top2_stack2 u v
lemma stern_raft (u v : Z) : stern (raft (u, v)) = v := bot2_stack2 u v
lemma raft_eta (x : X) : raft (bow x, stern x) = x := stack2_eta _

lemma dot_raft (u v : Z) (x : X) :
    raft (u, v) ⬝ᵥ x = u ⬝ᵥ bow x + v ⬝ᵥ stern x := by
  simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, add_assoc]
  rfl

def pairL : ℝ × ℝ →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap
    { toFun := uncurry vec2
      map_add' := fun _ _ => ext2 rfl rfl
      map_smul' := fun _ _ => ext2 rfl rfl }

def R : Z →L[ℝ] Z :=
  pairL.comp ((ContinuousLinearMap.proj 0).prod (-(ContinuousLinearMap.proj 1)))

lemma R_vec (a b : ℝ) : R (vec2 a b) = vec2 a (-b) := ext2 rfl rfl
lemma R0 (x : Z) : R x 0 = x 0 := rfl
lemma R1 (x : Z) : R x 1 = -x 1 := rfl

lemma R_eq (x : Z) : R x = Test.reflect x := ext2 rfl rfl
lemma RR : Involutive R := fun _ => ext2 rfl (neg_neg _)
lemma dot_R (x y : Z) : R x ⬝ᵥ R y = x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_two, R0, R1]

def turn : Z →L[ℝ] Z :=
  pairL.comp ((ContinuousLinearMap.proj 1).prod (-(ContinuousLinearMap.proj 0)))

lemma turn_R (x : Z) : turn (R x) = -R (turn x) := ext2 rfl (neg_neg _).symm
lemma turn_vec (x : Z) : turn x = vec2 (x 1) (-x 0) := ext2 rfl rfl
lemma turn_dot (x : Z) : turn x ⬝ᵥ x = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, turn_vec, vec2_zero, vec2_one]
  ring

lemma turn_square (x : Z) : turn x ⬝ᵥ turn x = x ⬝ᵥ x := by
  simp [dotProduct, Fin.sum_univ_two, turn_vec, add_comm]

/-! ## Reflection -/

def Jrev : X →L[ℝ] X := raft.comp ((-bow).prod (R.comp stern))

lemma Jrev_eq (x : X) : Jrev x = Roll.reflect x := ext4 rfl rfl rfl rfl

lemma Jrev_raft (u v : Z) : Jrev (raft (u, v)) = raft (-u, R v) := ext4 rfl rfl rfl rfl
lemma bow_Jrev (x : X) : bow (Jrev x) = -bow x := ext2 rfl rfl
lemma stern_Jrev (x : X) : stern (Jrev x) = R (stern x) := ext2 rfl rfl
lemma JJ : Involutive Jrev := fun _ => ext4 (neg_neg _) (neg_neg _) rfl (neg_neg _)

lemma dot_Jrev (x y : X) : Jrev x ⬝ᵥ Jrev y = x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_four, Jrev_eq, Roll.reflect]

lemma rev_mat (x : X) : revMat *ᵥ x = Jrev x := by
  rw [Jrev_eq]
  apply ext4 <;> simp [Matrix.mulVec_diagonal, revMat, Roll.reflect]

lemma sq_rev : revMat * revMat = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [← Matrix.mulVec_mulVec, rev_mat, rev_mat, JJ, Matrix.one_mulVec]

def flipMat : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => revMat * A * revMat
      map_add' := fun _ _ => by simp only [mul_add, add_mul]
      map_smul' := fun _ _ => by simp }

lemma flip_flip (A : M) : flipMat (flipMat A) = A := by
  change revMat * (revMat * A * revMat) * revMat = A
  rw [← mul_assoc, ← mul_assoc, sq_rev, one_mul, mul_assoc, sq_rev, mul_one]

lemma flip_inv (A : M) : (flipMat A)⁻¹ = flipMat A⁻¹ := by
  change (revMat * A * revMat)⁻¹ = revMat * A⁻¹ * revMat
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv sq_rev, mul_assoc]

lemma flip_apply (A : M) (x : X) :
    flipMat A *ᵥ Jrev x = Jrev (A *ᵥ x) := by
  change (revMat * A * revMat) *ᵥ Jrev x = _
  rw [← Matrix.mulVec_mulVec, rev_mat, JJ, ← Matrix.mulVec_mulVec, rev_mat]

section

variable {g : Sheet ℝ}

lemma flip_eq (he : EvenSheet g) (z : Z) : g (R z) = flipMat (g z) := by
  rw [R_eq]; exact he.rev z

lemma flip_deriv (he : EvenSheet g) (z y : Z) :
    fderiv ℝ g (R z) (R y) = flipMat (fderiv ℝ g z y) := by
  have hf : g = flipMat ∘ g ∘ R := by
    funext u; simp [flip_eq he, flip_flip]
  by_cases h : DifferentiableAt ℝ g z
  · have hd := flipMat.hasFDerivAt.comp (R z) ((show HasFDerivAt g (fderiv ℝ g z) (R (R z))
        by rw [RR]; exact h.hasFDerivAt).comp _ R.hasFDerivAt)
    rw [← hf] at hd
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, RR]
  · have h' : ¬DifferentiableAt ℝ g (R z) := by
      intro hd
      apply h
      rw [hf]
      exact flipMat.differentiableAt.comp z (hd.comp z R.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt h', fderiv_zero_of_not_differentiableAt h]
    exact (map_zero flipMat).symm

/-! ## Geometry of the RHS -/

def liftVel (g : Sheet ℝ) (z : Z) (p : X) : X :=
  (g z)⁻¹ *ᵥ p

def pair (A : M) (x y : X) : ℝ := x ⬝ᵥ (A *ᵥ y)

def force (g : Sheet ℝ) (z : Z) (v : X) : Z :=
  fun i => pair (fderiv ℝ g z (Pi.single i 1)) v v / 2

lemma lift_flip (he : EvenSheet g) (z : Z) (p : X) :
    liftVel g (R z) (Jrev p) = Jrev (liftVel g z p) := by
  rw [liftVel, flip_eq he, flip_inv, flip_apply]
  rfl

lemma lift_neg (g : Sheet ℝ) (z : Z) (p : X) : liftVel g z (-p) = -liftVel g z p :=
  Matrix.mulVec_neg ..

lemma lift_smul (g : Sheet ℝ) (z : Z) (r : ℝ) (p : X) :
    liftVel g z (r • p) = r • liftVel g z p :=
  Matrix.mulVec_smul ..

lemma pair_flip (A : M) (x y : X) :
    pair (flipMat A) (Jrev x) (Jrev y) = pair A x y := by
  rw [pair, flip_apply, dot_Jrev]
  rfl

lemma force_flip (he : EvenSheet g) (z : Z) (v : X) :
    force g (R z) (Jrev v) = R (force g z v) := by
  apply ext2
  · rw [R0, force, force]
    nth_rw 1 [show (Pi.single 0 1 : Z) = R (Pi.single 0 1) from ext2 rfl (neg_zero.symm)]
    rw [flip_deriv he, pair_flip]
  · rw [R1, force, force]
    nth_rw 1 [show (Pi.single 1 1 : Z) = R (-(Pi.single 1 1)) from
      ext2 (neg_zero.symm) (neg_neg _).symm]
    rw [flip_deriv he, pair_flip, map_neg]
    simp [pair, Matrix.neg_mulVec, neg_div]

lemma force_neg (g : Sheet ℝ) (z : Z) (v : X) : force g z (-v) = force g z v := by
  funext i
  simp [force, pair, Matrix.mulVec_neg]

lemma force_smul (g : Sheet ℝ) (z : Z) (r : ℝ) (v : X) :
    force g z (r • v) = r • r • force g z v := by
  funext i
  simp [force, pair, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, mul_div_assoc]

/-- Relation to the four-dimensional force. -/
lemma force_raft (g : Sheet ℝ) (z : Z) (v : X) (i : Fin 4) :
    pair (fderiv ℝ g z (stern (Pi.single i 1))) v v / 2 =
      raft (0, force g z v) i := by
  have zero (i : Fin 4) (h : stern (Pi.single i 1) = 0) :
      pair (fderiv ℝ g z (stern (Pi.single i 1))) v v / 2 = 0 := by simp [h, pair]
  have e2 : stern (Pi.single 2 1) = Pi.single 0 1 := ext2 rfl rfl
  have e3 : stern (Pi.single 3 1) = Pi.single 1 1 := ext2 rfl rfl
  apply congrFun _ i
  exact ext4 (zero _ (ext2 rfl rfl)) (zero _ (ext2 rfl rfl))
    (by rw [e2]; rfl) (by rw [e3]; rfl)

/-! ## pp metric -/

def pp (r : ℝ) : M :=
  diag2 (Matrix.of (vec2 (vec2 (-2*r) 1) (vec2 1 0))) 1

lemma raft_eq (x y : Z) : raft (x, y) = stack2 x y := rfl

lemma pp_vec (r : ℝ) (x : X) :
    pp r *ᵥ x = raft (vec2 (-2*r*x 0 + x 1) (x 0), stern x) := by
  rw [pp, diag2_mulVec, Matrix.one_mulVec, ← raft_eq]
  refine congrArg (fun y => raft (y, stern x)) ?_
  apply ext2 <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, top2]

def ppDual (r : ℝ) : M :=
  diag2 (Matrix.of (vec2 (vec2 0 1) (vec2 1 (2*r)))) 1

lemma ppDual_vec (r : ℝ) (x : X) :
    ppDual r *ᵥ x = raft (vec2 (x 1) (x 0 + 2*r*x 1), stern x) := by
  rw [ppDual, diag2_mulVec, Matrix.one_mulVec, ← raft_eq]
  refine congrArg (fun y => raft (y, stern x)) ?_
  apply ext2 <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, top2]

lemma dual_pp (r : ℝ) : ppDual r * pp r = 1 := by
  apply Matrix.ext_of_mulVec_single
  suffices ∀ x, (ppDual r * pp r) *ᵥ x = (1 : M) *ᵥ x from fun _ => this _
  intro x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, ppDual_vec, pp_vec, stern_raft]
  change raft (vec2 (x 0) (-2*r*x 0 + x 1 + 2*r*x 0), stern x) = x
  rw [show -2*r*x 0 + x 1 + 2*r*x 0 = x 1 by ring]
  exact raft_eta x

lemma pp_inv (r : ℝ) : (pp r)⁻¹ = ppDual r := Matrix.inv_eq_left_inv (dual_pp r)
lemma pp_det (r : ℝ) : (pp r).det ≠ 0 := Matrix.det_ne_zero_of_left_inverse (dual_pp r)

lemma pp_flip (r : ℝ) : flipMat (pp r) = pp r := by
  have h (x : X) : flipMat (pp r) *ᵥ x = pp r *ᵥ x := by
    obtain ⟨x, rfl⟩ := JJ.surjective x
    rw [flip_apply, pp_vec, Jrev_raft, pp_vec, stern_Jrev]
    refine congrArg (fun y => raft (y, R (stern x))) (ext2 ?_ rfl)
    change -(-2*r*x 0 + x 1) = -2*r*(-x 0) + -x 1
    ring
  exact Matrix.ext_of_mulVec_single fun _ => h _

lemma pp_symm (r : ℝ) : (pp r).IsSymm := by
  rw [Matrix.IsSymm, pp, diag2_transpose, Matrix.transpose_one]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma pp_sub_vec (r : ℝ) (x : X) :
    (pp r - pp 0) *ᵥ x = vec4 (-2*r*x 0) 0 0 0 := by
  rw [Matrix.sub_mulVec, pp_vec, pp_vec]
  refine ext4 ?_ (sub_self _) (sub_self _) (sub_self _)
  change -2*r*x 0 + x 1 - (-2*0*x 0 + x 1) = -2*r*x 0
  ring

lemma pp_affine : pp = fun r => pp 0 + r • (pp 1 - pp 0) := by
  funext r
  rw [← sub_eq_iff_eq_add']
  have h (x : X) : (pp r - pp 0) *ᵥ x = (r • (pp 1 - pp 0)) *ᵥ x := by
    rw [Matrix.smul_mulVec, pp_sub_vec, pp_sub_vec]
    apply ext4 <;> simp [mul_left_comm, mul_assoc]
  exact Matrix.ext_of_mulVec_single fun _ => h _

lemma pp_smooth : ContDiff ℝ ∞ pp := by
  rw [pp_affine]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

lemma pair_dpp {V₀ : Z → ℝ} {z : Z} (hd : DifferentiableAt ℝ V₀ z) (d : Z) (x y : X) :
    pair (fderiv ℝ (pp ∘ V₀) z d) x y =
      -2 * fderiv ℝ V₀ z d * x 0 * y 0 := by
  have h := ((hd.hasFDerivAt.smul_const (pp 1 - pp 0)).const_add (pp 0)).fderiv
  rw [pp_affine, Function.comp_def, h, ContinuousLinearMap.smulRight_apply, pair,
    Matrix.smul_mulVec, pp_sub_vec, dotProduct_smul]
  simp [dotProduct, Fin.sum_univ_four]
  ring

lemma sheet_even {h : Harbor} (hh : h.Safe) (θ : Z) : EvenSheet (h.sheet θ) where
  symm z := pp_symm _
  rev z := by
    change pp _ = flipMat (pp _)
    rw [pp_flip, hh.reflect]

lemma model_smooth {h : Harbor} (hh : h.Safe) {p : Aux × Z}
    (ha : ‖p.1‖ ≤ h.b) (hz : p.2 ∈ h.box) :
    ContDiffAt ℝ ∞ (uncurry h.model) p :=
  pp_smooth.comp_contDiffAt _
    ((hh.smooth _ _ ((norm_fst_le _).trans ha) hz).comp p (f := fun q => (q.1.1, q.2))
      (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd))

/-! ## Reduced dynamics -/

def P (e : ℝ) (w : Z) : X :=
  raft (vec2 (-e) 1, w)

def Kvel (g : Sheet ℝ) (e : ℝ) (x : Z × Z) : X :=
  liftVel g x.1 (P e x.2)

def ham (g : Sheet ℝ) (e : ℝ) (x : Z × Z) : ℝ :=
  (P e x.2 ⬝ᵥ Kvel g e x) / 2

def dyn (g : Sheet ℝ) (e : ℝ) (x : Z × Z) : Z × Z :=
  (stern (Kvel g e x), force g x.1 (Kvel g e x))

def Rev2 : Z × Z →L[ℝ] Z × Z := R.prodMap (-R)

lemma RevRev : Involutive Rev2 := by
  intro x
  change (R (R x.1), -R (-R x.2)) = _
  rw [map_neg, neg_neg, RR, RR]

lemma P_rev (e : ℝ) (x : Z × Z) :
    P e (Rev2 x).2 = -Jrev (P e x.2) := by
  rw [P, P, Jrev_raft, ← map_neg, Prod.neg_mk, neg_neg]
  rfl

lemma Kvel_rev (he : EvenSheet g) (e : ℝ) (x : Z × Z) :
    Kvel g e (Rev2 x) = -Jrev (Kvel g e x) := by
  rw [Kvel, P_rev, lift_neg]
  exact congrArg Neg.neg (lift_flip he _ _)

lemma dyn_rev (he : EvenSheet g) (e : ℝ) (x : Z × Z) :
    dyn g e (Rev2 x) = -Rev2 (dyn g e x) := by
  rw [dyn, Kvel_rev he, map_neg, stern_Jrev, force_neg, show (Rev2 x).1 = R x.1 from rfl,
    force_flip he]
  exact Prod.ext rfl (neg_neg _).symm

lemma Kvel_pp (V₀ : Z → ℝ) (e : ℝ) (x : Z × Z) :
    Kvel (pp ∘ V₀) e x = raft (vec2 1 (-e + 2 * V₀ x.1), x.2) := by
  rw [Kvel, liftVel, Function.comp_apply, pp_inv, ppDual_vec, P, stern_raft]
  change raft (vec2 1 (-e + 2 * V₀ x.1 * 1), x.2) = _
  rw [mul_one]

lemma ham_pp (V₀ : Z → ℝ) (e : ℝ) (x : Z × Z) :
    ham (pp ∘ V₀) e x = (x.2 ⬝ᵥ x.2) / 2 + V₀ x.1 - e := by
  rw [ham, Kvel_pp, P, dot_raft, bow_raft, stern_raft]
  simp only [dotProduct, Fin.sum_univ_two, vec2_zero, vec2_one]
  ring

lemma dyn_pp {V₀ : Z → ℝ} {e : ℝ} {x : Z × Z}
    (hd : DifferentiableAt ℝ V₀ x.1) :
    dyn (pp ∘ V₀) e x = (x.2, -Test.grad V₀ x.1) := by
  rw [dyn, Kvel_pp, stern_raft]
  congr 1
  funext i
  rw [force, pair_dpp hd]
  change -2 * _ * 1 * 1 / 2 = -fderiv ℝ V₀ x.1 (Pi.single i 1)
  ring

/-! ## Initial data for Gaussian coordinates and profiles -/

/-- Outward/inward according to ε. Covector annihilating both fiber directions
and the (unscaled) glider velocity k. -/
def perp (ε : ℝ) (k : X) : X := raft (0, ε • turn (stern k))

def norm2 (g : Sheet ℝ) (z : Z) (c : X) : ℝ := c ⬝ᵥ liftVel g z c

def conormal (ε : ℝ) (g : Sheet ℝ) (z : Z) (k : X) : X :=
  (√(norm2 g z (perp ε k)))⁻¹ • perp ε k

/-- Fiber screen direction, and fields A² and B for the plane. -/
def screen (ε ℓ e : ℝ) : X := (-ε / ℓ) • raft (vec2 1 e, 0)

def area2 (g : Sheet ℝ) (z : Z) (Y : X) : ℝ := pair (g z) Y Y

def bend (g : Sheet ℝ) (z : Z) (Y N v : X) : ℝ :=
  pair (fderiv ℝ g z (stern N)) v Y - pair (fderiv ℝ g z (stern v)) N Y

section

variable (ε : ℝ) (g : Sheet ℝ) (z : Z) (k : X)

lemma bow_conormal : bow (conormal ε g z k) = 0 := by
  rw [conormal, map_smul, perp, bow_raft, smul_zero]

lemma dot_conormal (ℓ : ℝ) : conormal ε g z k ⬝ᵥ (ℓ • k) = 0 := by
  rw [dotProduct_smul, conormal, smul_dotProduct, perp, dot_raft, zero_dotProduct,
    smul_dotProduct, turn_dot]
  simp

lemma norm2_conormal (h : 0 < norm2 g z (perp ε k)) :
    norm2 g z (conormal ε g z k) = 1 := by
  rw [norm2, conormal, lift_smul, dotProduct_smul, smul_dotProduct]
  let a := norm2 g z (perp ε k)
  change (√a)⁻¹ * ((√a)⁻¹ * a) = 1
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma perp_flip : perp ε (-Jrev k) = Jrev (perp ε k) := by
  rw [perp, perp, map_neg, stern_Jrev, map_neg, turn_R, neg_neg, Jrev_raft, neg_zero, map_smul]

lemma conormal_flip (he : EvenSheet g) :
    conormal ε g (R z) (-Jrev k) = Jrev (conormal ε g z k) := by
  rw [conormal, perp_flip, norm2, lift_flip he, dot_Jrev, conormal, map_smul]
  rfl

lemma screen_flip (ℓ e : ℝ) : Jrev (screen ε ℓ e) = -screen ε ℓ e := by
  rw [screen, map_smul, Jrev_raft, map_zero, ← smul_neg, ← map_neg, Prod.neg_mk, neg_zero]

lemma area2_flip (he : EvenSheet g) {Y : X} (hy : Jrev Y = -Y) :
    area2 g (R z) Y = area2 g z Y := by
  rw [area2, flip_eq he, area2, ← pair_flip (g z), hy]
  simp [pair, Matrix.mulVec_neg]

lemma bend_flip (he : EvenSheet g) {Y : X} (hy : Jrev Y = -Y) (N v : X) :
    bend g (R z) Y (Jrev N) (-Jrev v) = bend g z Y N v := by
  have eq : Y = -Jrev Y := by rw [hy, neg_neg]
  rw [bend, bend]
  rw [stern_Jrev, map_neg, stern_Jrev, map_neg, flip_deriv he, flip_deriv he]
  congr 1
  · nth_rw 1 [eq]
    rw [← pair_flip (fderiv ℝ g z (stern N))]
    simp [pair, Matrix.mulVec_neg]
  · nth_rw 1 [eq]
    rw [← pair_flip (fderiv ℝ g z (stern v))]
    simp [pair, Matrix.neg_mulVec, Matrix.mulVec_neg]

end

lemma dot_nn (w : Z) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
lemma dot_pos {w : Z} (hw : w ≠ 0) : 0 < w ⬝ᵥ w :=
  (dot_nn w).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hw))
lemma mag_pos {w : Z} (hw : w ≠ 0) : 0 < Test.mag w := Real.sqrt_pos.mpr (dot_pos hw)

lemma lift_pp_mer (V₀ : Z → ℝ) (z u : Z) :
    liftVel (pp ∘ V₀) z (raft (0, u)) = raft (0, u) := by
  rw [liftVel, Function.comp_apply, pp_inv, ppDual_vec, stern_raft]
  change raft (vec2 0 (0 + 2 * V₀ z * 0), u) = _
  rw [mul_zero, add_zero, show vec2 (0:ℝ) 0 = 0 from ext2 rfl rfl]

lemma norm2_pp_perp {ε : ℝ} (he : ε ^ 2 = 1) (V₀ : Z → ℝ) (e : ℝ) (x : Z × Z) :
    norm2 (pp ∘ V₀) x.1 (perp ε (Kvel (pp ∘ V₀) e x)) = x.2 ⬝ᵥ x.2 := by
  rw [Kvel_pp, norm2, perp, stern_raft, lift_pp_mer, dot_raft, stern_raft,
    zero_dotProduct, zero_add, dotProduct_smul, smul_dotProduct, turn_square,
    ← mul_smul, ← sq, he, one_smul]

section

variable {V₀ : Z → ℝ} {o : Test.Orbit} {e ε : ℝ}
  (he : ε ^ 2 = 1) (ho : o.Solves V₀ e)

local notation "g₀" => pp ∘ V₀
local notation "k" s:arg => Kvel g₀ e (o.z s, o.w s)
local notation "n" s:arg => conormal ε g₀ (o.z s) (k s)

include he in
lemma conormal_pp (s : ℝ) : (n s) = raft (0, ε • o.normal s) := by
  rw [conormal, norm2_pp_perp he _ _ (o.z s, o.w s), Kvel_pp, perp, stern_raft, ← map_smul, Prod.smul_mk,
    smul_zero, smul_comm _ ε]
  have h : (Test.mag (o.w s))⁻¹ • turn (o.w s) = o.normal s := by
    rw [turn_vec]
    apply ext2 <;> simp [Test.Orbit.normal, div_eq_inv_mul]
  exact congrArg (fun w => raft (0, ε • w)) h

include he in
lemma N_pp (s : ℝ) :
    liftVel g₀ (o.z s) (n s) = raft (0, ε • o.normal s) := by
  rw [conormal_pp he, lift_pp_mer]

omit he in
lemma grad_dot (V₀ : Z → ℝ) (z u : Z) :
    Test.grad V₀ z ⬝ᵥ u = fderiv ℝ V₀ z u := by
  have eq : u 0 • (Pi.single 0 1 : Z) + u 1 • (Pi.single 1 1 : Z) = u := by
    apply ext2 <;> simp
  conv_rhs => rw [← eq, map_add, map_smul, map_smul]
  simp [dotProduct, Test.grad, Fin.sum_univ_two, mul_comm]

lemma kin_deriv {w : ℝ → Z} {w' : Z} {s : ℝ} (h : HasDerivAt w w' s) :
    HasDerivAt (fun t => (w t ⬝ᵥ w t) / 2) (w s ⬝ᵥ w') s := by
  have h' := hasDerivAt_pi.mp h
  simp only [dotProduct, Fin.sum_univ_two]
  convert (((h' 0).mul (h' 0)).add ((h' 1).mul (h' 1))).div_const 2 using 1; first | rfl | ring

include ho

lemma energy_all (hd : ∀ s, DifferentiableAt ℝ V₀ (o.z s)) (s : ℝ) :
    (o.w s ⬝ᵥ o.w s) / 2 + V₀ (o.z s) = e := by
  have h (s : ℝ) : HasDerivAt (fun s => (o.w s ⬝ᵥ o.w s) / 2 + V₀ (o.z s)) 0 s := by
    have h := (kin_deriv (ho.w_eq s)).add ((hd s).hasFDerivAt.comp_hasDerivAt s (ho.z_eq s))
    rwa [dotProduct_smul, dotProduct_comm, grad_dot, map_smul, neg_smul, neg_add_cancel] at h
  exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) s 0).trans ho.energy

lemma A_pp_pos (s : ℝ) : 0 < o.A s := div_pos (mag_pos (ho.w_ne _)) ho.ell_pos

include he

lemma area2_pp (hd : ∀ s, DifferentiableAt ℝ V₀ (o.z s)) (s : ℝ) :
    area2 g₀ (o.z s) (screen ε o.ℓ e) = o.A s ^ 2 := by
  rw [screen, area2, pair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, ← mul_smul,
    ← sq, div_pow, neg_sq, he, Function.comp_apply, pp_vec, dot_raft, bow_raft,
    zero_dotProduct, add_zero, Test.Orbit.A, div_pow, Test.mag, Real.sq_sqrt (dot_nn _)]
  change (1 / o.ℓ ^ 2) • (vec2 1 e ⬝ᵥ vec2 (-2 * _ * 1 + e) 1) = _
  rw [show (vec2 1 e ⬝ᵥ vec2 (-2 * V₀ (o.z s) * 1 + e) 1) = o.w s ⬝ᵥ o.w s by
    rw [← energy_all ho hd s]
    simp only [dotProduct, Fin.sum_univ_two, vec2_zero, vec2_one]
    ring]
  rw [smul_eq_mul, one_div, div_eq_inv_mul]

lemma bend_pp {s : ℝ} (hd : DifferentiableAt ℝ V₀ (o.z s)) :
    bend g₀ (o.z s) (screen ε o.ℓ e)
      (liftVel g₀ (o.z s) (n s)) (o.ℓ • k s) = o.B V₀ s := by
  rw [bend, N_pp he, pair_dpp hd, pair_dpp hd, Kvel_pp, screen, stern_raft]
  change -2 * _ * (o.ℓ * 1) * (-ε / o.ℓ * 1) - (-2 * _ * 0 * _) = _
  rw [map_smul, smul_eq_mul, Test.Orbit.B, grad_dot, mul_zero, zero_mul, sub_zero]
  have hl := ho.ell_pos.ne'
  field_simp
  linear_combination (fderiv ℝ V₀ (o.z s) (o.normal s)) * he

end

end

/-! ## Costs for the elementary medium operations -/

section

variable {W E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Sight W} {d : ℕ} {x : E}
  {u v c : W → E → X} {w z : W → E → Z} {a e : W → E → ℝ}

namespace Gaze
open SmoothBranching.Extensions

lemma vec (ha : Gaze s d a x) (he : Gaze s d e x) :
    Gaze s d (fun i y => vec2 (a i y) (e i y)) x :=
  (ha.prod he).map pairL

lemma toZ {f : W → E → Z} (h : ∀ j, Gaze s d (fun i y => f i y j) x) :
    Gaze s d f x := by
  simpa only [vec2_eta] using (h 0).vec (h 1)

lemma hull (hz : Gaze s d z x) (hw : Gaze s d w x) :
    Gaze s d (fun i y => raft (z i y, w i y)) x :=
  (hz.prod hw).map raft

lemma sqrt (ha : Gaze s d a x) (hne : a s.base x ≠ 0) :
    Gaze s d (fun i y => √(a i y)) x :=
  ha.thenGo (.smooth (f := Real.sqrt) ((eventually_ne_nhds hne).mono
    fun _ h => contDiffAt_id.sqrt h))

lemma dot (hu : Gaze s d u x) (hv : Gaze s d v x) :
    Gaze s d (fun i y => u i y ⬝ᵥ v i y) x :=
  (hu.prod hv).post (contDiff_fst.dotProduct contDiff_snd)

variable {f : W → E → M}

lemma applyVec (hf : Gaze s d f x) (hu : Gaze s d u x) :
    Gaze s d (fun i y => f i y *ᵥ u i y) x :=
  (hf.prod hu).post (contDiff_fst.matrix_mulVec contDiff_snd)

lemma matInv (hf : Gaze s d f x) (hd : (f s.base x).det ≠ 0) :
    Gaze s d (fun i y => (f i y)⁻¹) x :=
  hf.thenGo (.smooth (f := Inv.inv)
    ((continuous_id.matrix_det.continuousAt.eventually_ne hd).mono
      fun _ h => contDiffAt_matrix_inv h))

lemma pairing (hf : Gaze s d f x) (hu : Gaze s d u x) (hv : Gaze s d v x) :
    Gaze s d (fun i y => pair (f i y) (u i y) (v i y)) x :=
  hu.dot (hf.applyVec hv)

lemma perpAt (hu : Gaze s d u x) (ε : ℝ) :
    Gaze s d (fun i y => perp ε (u i y)) x :=
  (const 0).hull ((const ε).smul ((hu.map stern).map turn))

lemma screenAt (ha : Gaze s d a x) (he : Gaze s d e x) (hne : a s.base x ≠ 0) (ε : ℝ) :
    Gaze s d (fun i y => screen ε (a i y) (e i y)) x :=
  ((const _).div ha hne).smul (((const 1).vec he).hull (const 0))

lemma moment (he : Gaze s d e x) (hw : Gaze s d w x) :
    Gaze s d (fun i y => P (e i y) (w i y)) x :=
  (he.neg.vec (const 1)).hull hw

end Gaze

structure Layer (s : Sight W) (d : ℕ) (g : W → E → Sheet ℝ)
    (z : W → E → Z) (x : E) : Prop where
  met : Gaze s d (fun i y => g i y (z i y)) x
  dmet : Gaze s d (fun i y => fderiv ℝ (g i y) (z i y)) x
  det : (g s.base x (z s.base x)).det ≠ 0

namespace Layer

variable {g : W → E → Sheet ℝ} (h : Layer s d g z x)

include h

lemma vel (hc : Gaze s d c x) :
    Gaze s d (fun i y => liftVel (g i y) (z i y) (c i y)) x :=
  (h.met.matInv h.det).applyVec hc

lemma push (hv : Gaze s d v x) :
    Gaze s d (fun i y => force (g i y) (z i y) (v i y)) x :=
  .toZ fun j => ((h.dmet.clm_apply (.const (Pi.single j 1))).pairing hv hv).div
    (.const 2) (by norm_num)

lemma normSq (hc : Gaze s d c x) :
    Gaze s d (fun i y => norm2 (g i y) (z i y) (c i y)) x :=
  hc.dot (h.vel hc)

lemma area (hu : Gaze s d u x) :
    Gaze s d (fun i y => area2 (g i y) (z i y) (u i y)) x :=
  h.met.pairing hu hu

lemma bendAt (hu : Gaze s d u x) (hc : Gaze s d c x) (hv : Gaze s d v x) :
    Gaze s d (fun i y => bend (g i y) (z i y) (u i y) (c i y) (v i y)) x :=
  ((h.dmet.clm_apply (hc.map stern)).pairing hv hu).sub
    ((h.dmet.clm_apply (hv.map stern)).pairing hc hu)

lemma covector (ε : ℝ) (hu : Gaze s d u x)
    (hp : 0 < norm2 (g s.base x) (z s.base x) (perp ε (u s.base x))) :
    Gaze s d (fun i y => conormal ε (g i y) (z i y) (u i y)) x :=
  (((h.normSq (hu.perpAt ε)).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul (hu.perpAt ε)

lemma hamVel (he : Gaze s d e x) (hw : Gaze s d w x) :
    Gaze s d (fun i y => Kvel (g i y) (e i y) (z i y, w i y)) x :=
  h.vel (he.moment hw)

lemma hamAt (he : Gaze s d e x) (hw : Gaze s d w x) :
    Gaze s d (fun i y => ham (g i y) (e i y) (z i y, w i y)) x :=
  ((he.moment hw).dot (h.hamVel he hw)).div (.const 2) (by norm_num)

lemma dynAt (he : Gaze s d e x) (hw : Gaze s d w x) :
    Gaze s d (fun i y => dyn (g i y) (e i y) (z i y, w i y)) x :=
  ((h.hamVel he hw).map stern).prod (h.push (h.hamVel he hw))

end Layer

end

/-! ## The world of low comparisons -/

open Ultra

abbrev Sea := Aux → Sheet ℝ

structure Cruise where
  h : Harbor
  hh : h.Safe
  m : ℕ

namespace Cruise

variable (c : Cruise)

def shore : Set (Aux × Z) := {p | ‖p.1‖ ≤ c.h.b ∧ p.2 ∈ c.h.box}

structure Calm (δ : ℝ) (μ : Sea) : Prop where
  even (a : Aux) : EvenSheet (μ a)
  cd (p) (hp : p ∈ c.shore) : ContDiffAt ℝ ((c.m+100 : ℕ) : ℕ∞ω) (uncurry μ) p
  close (p) (hp : p ∈ c.shore) :
    jnorm (c.m+100) (uncurry μ - uncurry c.h.model) p ≤ δ

lemma calm_mono {δ γ : ℝ} {μ : Sea} (hle : δ ≤ γ) (h : c.Calm δ μ) : c.Calm γ μ :=
  ⟨h.even, h.cd, fun p hp => (h.close p hp).trans hle⟩

lemma calm_base {δ : ℝ} (hd : 0 ≤ δ) : c.Calm δ c.h.model where
  even a := sheet_even c.hh _
  cd _ hp := (model_smooth c.hh hp.1 hp.2).of_le (WithTop.coe_le_coe.mpr le_top)
  close _ _ := by simpa only [sub_self, jnorm_zero_fun] using hd

def tides : Filter Sea where
  sets := {S | ∃ δ > 0, ∀ μ, c.Calm δ μ → μ ∈ S}
  univ_sets := ⟨1, one_pos, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro S T ⟨δ, hd, h⟩ hst
    exact ⟨δ, hd, fun μ hm => hst (h μ hm)⟩
  inter_sets := by
    rintro S T ⟨δ, hd, h⟩ ⟨γ, hg, h'⟩
    exact ⟨min δ γ, lt_min hd hg, fun μ hm =>
      ⟨h μ (c.calm_mono (min_le_left ..) hm), h' μ (c.calm_mono (min_le_right ..) hm)⟩⟩

def eye : Sight Sea where
  base := c.h.model
  l := c.tides
  base_le := by
    rintro _ ⟨δ, hd, h⟩
    exact h _ (c.calm_base hd.le)
  n := c.m + 99
  viewing v := ∀ y : Hy (Aux × Z), Ev (y ∈ c.shore) → v.Resolved 0 (uncurry v.world) y

lemma calm {δ} (hd : 0 < δ) : ∀ᶠ μ in c.eye.l, c.Calm δ μ :=
  ⟨δ, hd, fun _ h => h⟩

lemma even : ∀ᶠ μ in c.eye.l, ∀ a, EvenSheet (μ a) :=
  (c.calm one_pos).mono fun _ h => h.even

lemma badge {p : Sea → Prop} (h : ∀ᶠ μ in c.eye.l, p μ) :
    ∃ δ > 0, ∀ μ, c.Calm δ μ → p μ :=
  h

lemma raw {z : Z} (hz : z ∈ interior c.h.box) :
    Gaze c.eye 0 (fun μ => uncurry μ) (0, z) := by
  have hs : c.shore ∈ 𝓝 (0, z) :=
    inter_mem (continuousAt_fst.norm.tendsto (ge_mem_nhds (by simpa using c.hh.pos)))
      (continuousAt_snd.tendsto (mem_interior_iff_mem_nhds.mp hz))
  refine ⟨TendsCAt.of_tendsto_jnorm_sub
    ((c.calm_base zero_le_one).cd _ (mem_of_mem_nhds hs)) ?_ ?_, ?_⟩
  · filter_upwards [tendsto_fst.eventually (c.calm one_pos), tendsto_snd.eventually hs]
      with z h hp
    exact h.cd _ hp
  · refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [tendsto_fst.eventually (c.calm (half_pos hd)), tendsto_snd.eventually hs]
      with z h hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (jnorm_nonneg ..)]
    exact (h.close _ hp).trans_lt (half_lt_self hd)
  · exact ⟨_, tendsto_snd.eventually hs, fun _ hv _ h => hv _ h⟩

lemma dive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {z : Sea → E → Z} {a : Sea → E → Aux}
    (hz : Gaze c.eye 1 z x) (ha : Gaze c.eye 1 a x)
    (h0 : a c.h.model x = 0) (hin : z c.h.model x ∈ interior c.h.box) :
    Layer c.eye 1 (fun μ y => μ (a μ y)) z x where
  met := ((c.raw hin).lift zero_le_one).atop (ha.prod hz) (Prod.ext h0 rfl)
  dmet := ((c.raw hin).deriv2 (by unfold eye; simp)).atop (ha.prod hz) (Prod.ext h0 rfl)
  det := pp_det _

/-! ## The Newton family in pitch parameters -/

abbrev Helm := Aux × ℝ
def home : Helm := (0, c.h.p)
def energy (p : ℝ) : ℝ := -c.h.ε * p
def depth (x : Helm) : Test.Orbit := c.h.f.path x.1.1 (c.energy x.2)
def potential (x : Helm) : Z → ℝ := c.h.V x.1.1

lemma sign : c.h.ε ^ 2 = 1 := by rcases c.hh.sign with h|h <;> rw [h] <;> norm_num

lemma energy_home : c.energy c.home.2 = c.h.f.E 0 := by
  change -c.h.ε * (-c.h.ε * _) = _
  rw [← mul_assoc, ← sq, neg_sq, c.sign, one_mul]

lemma depth_home : c.depth c.home = c.h.f.mid 0 := by
  rw [depth, c.energy_home]
  rfl

lemma pivot : (c.depth c.home).Pivot (c.potential c.home) := by
  rw [c.depth_home]; exact c.hh.runs.pivot

lemma inside (s : ℝ) : (c.depth c.home).z s ∈ interior c.h.box := by
  rw [c.depth_home]; exact c.hh.runs.inside _

local notation "orb" => c.depth

structure Water (x : Helm) : Prop where
  solves : (orb x).Solves (c.potential x) (c.energy x.2)
  length : ContDiffAt ℝ ∞ (fun y => (orb y).ℓ) x
  z (s) : ContDiffAt ℝ ∞ (fun y : Helm × ℝ => (orb y.1).z y.2) (x, s)
  w (s) : ContDiffAt ℝ ∞ (fun y : Helm × ℝ => (orb y.1).w y.2) (x, s)
  rho (s) : ContDiffAt ℝ ∞ (fun y : Helm × ℝ => (orb y.1).ρ y.2) (x, s)
  smooth (s) : ContDiffAt ℝ ∞ (c.potential x) ((orb x).z s)

lemma water : ∀ᶠ x in 𝓝 c.home, c.Water x := by
  let f (x : Helm) := (x.1.1, c.energy x.2)
  have h : ContDiff ℝ ∞ f := contDiff_fst.fst.prodMk (contDiff_const.mul contDiff_snd)
  have ht := h.continuous.continuousAt (x := c.home)
  have ht' : Tendsto f (𝓝 c.home) (𝓝 (0, c.h.f.E 0)) := by
    rw [← c.energy_home]; exact ht
  let F (y : Helm × ℝ) := (f y.1, y.2)
  have hpair : ContDiff ℝ ∞ F := (h.comp contDiff_fst).prodMk (contDiff_snd (F := ℝ))
  have he := ht'.eventually c.hh.runs.runs
  have heq (s : ℝ) := ((he.self_of_nhds.2.2 s).1.comp
    (f := fun y : Helm × ℝ => (f y.1, y.2)) (c.home, s) hpair.contDiffAt).continuousAt
  have hi : ∀ᶠ x in 𝓝 c.home, ∀ s ∈ Icc 0 (2 * Real.pi), (orb x).z s ∈ c.h.box := by
    rw [← uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine Evolution.eventually_uIcc tendsto_const_nhds tendsto_const_nhds fun s _ => ?_
    rw [← nhds_prod_eq]
    exact heq s (mem_interior_iff_mem_nhds.mp (c.inside s))
  filter_upwards [he, hi, continuousAt_fst.fst.norm.eventually
    (ge_mem_nhds (show ‖c.home.1.1‖ < c.h.b by simpa [home] using c.hh.pos))]
    with x he hi hb
  refine ⟨he.1, he.2.1.comp _ h.contDiffAt,
    fun s => (he.2.2 s).1.comp (f := F) (x, s) hpair.contDiffAt,
    fun s => (he.2.2 s).2.1.comp (f := F) (x, s) hpair.contDiffAt,
    fun s => (he.2.2 s).2.2.comp (f := F) (x, s) hpair.contDiffAt, fun s => ?_⟩
  have e : Periodic (orb x).z (2*Real.pi) := he.1.z_periodic
  have hx : (orb x).z s ∈ range (orb x).z := mem_range_self s
  rw [← e.image_Icc (by positivity) 0, zero_add] at hx
  obtain ⟨t, ht, he⟩ := hx
  rw [← he]
  exact (c.hh.smooth _ _ hb (hi t ht)).comp _ (f := fun z => (x.1.1, z))
    (contDiffAt_const.prodMk contDiffAt_id)

lemma centerWater : c.Water c.home := c.water.self_of_nhds

lemma energyGaze {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Sea → E → ℝ} {x : E} {d}
    (hp : Gaze c.eye d p x) :
    Gaze c.eye d (fun μ y => c.energy (p μ y)) x :=
  (Gaze.const _).mul hp

end Cruise

open Gaze

lemma wrap (s : ℝ) :
    ∃ m : ℤ, s + m • (2*Real.pi) ∈ uIcc (0 : ℝ) (2*Real.pi) := by
  obtain ⟨m, h⟩ := (existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2*Real.pi) s 0).exists
  simpa only [zero_add] using
    (show ∃ m : ℤ, s + m • (2*Real.pi) ∈ uIcc (0 : ℝ) (0 + 2*Real.pi)
      from ⟨m, Icc_subset_uIcc (Ico_subset_Icc_self h)⟩)

lemma global_clock {E W : Type} [TopologicalSpace E] {s : Sight W} {x : E}
    {p : W × E → ℝ → Prop} (hp : ∀ᶠ z in locale s x, Periodic (p z) (2*Real.pi))
    (h : ∀ t, ∀ᶠ z in locale s (x, t), p (z.1, z.2.1) z.2.2) :
    ∀ᶠ z in locale s x, ∀ t, p z t := by
  have ht : ∀ᶠ z in locale s x, ∀ t ∈ uIcc (0 : ℝ) (2*Real.pi), p z t :=
    Evolution.eventually_uIcc tendsto_const_nhds tendsto_const_nhds fun t _ =>
      ((tendsto_fst.comp tendsto_fst).prodMk
        ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)).eventually (h t)
  filter_upwards [hp, ht] with z hp ht t
  obtain ⟨m, hm⟩ := wrap t
  rw [← hp.zsmul m t]
  exact ht _ hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav
