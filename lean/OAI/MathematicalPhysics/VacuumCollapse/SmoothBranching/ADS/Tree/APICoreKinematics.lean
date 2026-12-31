module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySpin

/-!
# Kinematics for the AdS quartic

Conventions for computing the quartic of ADS Chapter Q via the diamond tree.
See `Reflect.Common.Empty.Spin`. A leg is a momentum spinor, in Cartesian
coordinates `V 4`. Each of the four legs is future; in conservation laws we
subtract the output momenta from the input momenta.

We work on **ordered** pairs, projecting where necessary. A quad `(C,D)` has
the input pair first. A sign flag (`true` for a flip) reverses the radial
component of a leg by conjugation, e.g., when indexing the full momentum
conservation sheets that occur in comparing kernels.

`tang` is a covector (time component nonpositive). Multiplication of
Cartesian matrices uses no metric unless explicitly inserted.
`asPairMat` collects two legs as complex columns. Thus `mix C U` is a
**right** action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Matrix
open scoped ComplexConjugate

abbrev Pr := V 4 × V 4
abbrev Quad := Pr × Pr
abbrev Signs := Bool × Bool
abbrev Branch := Signs × Signs

/-! ## Single leg -/

def eta3 : Mat 3 3 := diagonal (arr3 (-1) 1 1)
def ceta3 : CM 3 := diagonal (arr3 (-1) 1 1)

def mink (p q : V 3) : ℝ := p ⬝ᵥ (eta3 *ᵥ q)
def minkSq (p : V 3) : ℝ := mink p p
def cmink (p q : CV 3) : ℂ := p ⬝ᵥ (ceta3 *ᵥ q)

def reCol (a : V 4) : V 2 := arr2 (a 0) (a 1)
def imCol (a : V 4) : V 2 := arr2 (a 2) (a 3)

def ofCols (x y : V 2) : V 4 := arr4 (x 0) (x 1) (y 0) (y 1)

def cols (a : V 4) : Mat 2 2 := (of (arr2 (reCol a) (imCol a)))ᵀ
def ofMat (m : Mat 2 2) : V 4 := ofCols (mᵀ 0) (mᵀ 1)

/-- Left multiplication by a real matrix (on each real column). -/
def act (m : Mat 2 2) (a : V 4) : V 4 :=
  ofCols (m *ᵥ reCol a) (m *ᵥ imCol a)

def cact (m : CM 2) (a : V 4) : V 4 := Spin.asReal (m *ᵥ Spin.asSpin a)

/-- Quadratic phase associated to `m` (customarily symmetric). -/
def chirpPhase (m : Mat 2 2) (a : V 4) : ℝ := (a ⬝ᵥ act m a) / 2

def mirror (s : Bool) : V 4 → V 4 := if s then Spin.flip else id

def wedge {R : Type*} [Sub R] [Mul R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

def rad (a : V 4) : ℝ := wedge (reCol a) (imCol a)

def gram (a : V 4) : Mat 2 2 := cols a * (cols a)ᵀ

def polar {R : Type*} [Field R] (x y : Fin 2 → R) : Fin 3 → R :=
  arr3 ((- (x 0 * y 0) - x 1 * y 1) / 2)
       ((x 0 * y 0 - x 1 * y 1) / 2)
       ((x 0 * y 1 + x 1 * y 0) / 2)

def tang (a : V 4) : V 3 :=
  polar (reCol a) (reCol a) + polar (imCol a) (imCol a)

def zz (a : V 4) : CV 3 := polar (Spin.asSpin a) (Spin.asSpin a)

/-- Weight-four tensor for a tangential metric plane wave. -/
def zsq (a : V 4) : CM 3 := vecMulVec (zz a) (zz a)

/-! ## Pairs -/

def bracket (a b : V 4) : ℂ := wedge (Spin.asSpin a) (Spin.asSpin b)

def asPairMat (C : Pr) : CM 2 := (of <| arr2 (Spin.asSpin C.1) (Spin.asSpin C.2))ᵀ
def ofPairMat (m : CM 2) : Pr := (Spin.asReal (mᵀ 0), Spin.asReal (mᵀ 1))

def mix (C : Pr) (U : CM 2) : Pr := ofPairMat (asPairMat C * U)

def flips (s : Signs) (C : Pr) : Pr := (mirror s.1 C.1, mirror s.2 C.2)
def phases (θ : ℝ × ℝ) (C : Pr) : Pr := (Spin.phase θ.1 C.1, Spin.phase θ.2 C.2)

def total (C : Pr) : V 3 := tang C.1 + tang C.2
def depth (C : Pr) : ℝ := rad C.1 + rad C.2

def noFlips : Signs := (false, false)
def signsCompl (s : Signs) : Signs := (!s.1, !s.2)

/-- Nongrazing and distinct tangential momenta. -/
structure RegPair (C : Pr) : Prop where
  fst : rad C.1 ≠ 0
  snd : rad C.2 ≠ 0
  ne : tang C.1 ≠ tang C.2

/-! ## Quads and comparison loci -/

def quadFlips (s : Branch) (X : Quad) : Quad := (flips s.1 X.1, flips s.2 X.2)
def branchCompl (s : Branch) : Branch := (signsCompl s.1, signsCompl s.2)

def balance (X : Quad) : V 3 := total X.1 - total X.2
def radial (X : Quad) : ℝ := depth X.1 - depth X.2
def fault (X : Quad) : V 3 × ℝ := (balance X, radial X)

def IsForward (C D : Pr) : Prop :=
  (tang C.1 = tang D.1 ∧ tang C.2 = tang D.2) ∨
  (tang C.1 = tang D.2 ∧ tang C.2 = tang D.1)

def forward : Set Quad := {X | IsForward X.1 X.2}

/-- Excluding collinear, reflected-collinear, and common absolute radial component. -/
structure Transverse (a b : V 4) : Prop where
  rad_ne : |rad a| ≠ |rad b|
  bracket_ne (s t : Bool) : bracket (mirror s a) (mirror t b) ≠ 0

def leg (i : Fin 4) (X : Quad) : V 4 := arr4 X.1.1 X.1.2 X.2.1 X.2.2 i

/-- Open set used for kernel comparison. -/
structure Good (X : Quad) : Prop where
  rad_ne (i : Fin 4) : rad (leg i X) ≠ 0
  transverse : Pairwise (fun i j => Transverse (leg i X) (leg j X))

def good : Set Quad := {X | Good X}

/-! ## Basic real column operations -/

section Basics

variable (m n : Mat 2 2) (a b : V 4) (x y : V 2)

@[simp] theorem reCol_ofCols : reCol (ofCols x y) = x := by
  funext i; fin_cases i <;> rfl

@[simp] theorem imCol_ofCols : imCol (ofCols x y) = y := by
  funext i; fin_cases i <;> rfl

@[simp] theorem ofCols_reCol_imCol : ofCols (reCol a) (imCol a) = a := by
  funext i; fin_cases i <;> rfl

theorem ofCols_ext {a b : V 4} (hr : reCol a = reCol b) (hi : imCol a = imCol b) : a = b := by
  calc a = _ := (ofCols_reCol_imCol a).symm
       _ = b := by rw [hr, hi, ofCols_reCol_imCol]

theorem reCol_add : reCol (a + b) = reCol a + reCol b := by
  funext i; fin_cases i <;> rfl

theorem imCol_add : imCol (a + b) = imCol a + imCol b := by
  funext i; fin_cases i <;> rfl

theorem reCol_smul (t : ℝ) : reCol (t • a) = t • reCol a := by
  funext i; fin_cases i <;> rfl

theorem imCol_smul (t : ℝ) : imCol (t • a) = t • imCol a := by
  funext i; fin_cases i <;> rfl

@[simp] theorem cols_col_zero : (cols a).col 0 = reCol a := rfl
@[simp] theorem cols_col_one : (cols a).col 1 = imCol a := rfl

@[simp] theorem cols_ofMat : cols (ofMat m) = m := by
  apply ext_col; intro i; fin_cases i
  · exact reCol_ofCols ..
  · exact imCol_ofCols ..

@[simp] theorem ofMat_cols : ofMat (cols a) = a := ofCols_reCol_imCol a

theorem cols_add : cols (a + b) = cols a + cols b := by
  apply ext_col; intro i; fin_cases i
  · exact reCol_add ..
  · exact imCol_add ..

theorem cols_smul (t : ℝ) : cols (t • a) = t • cols a := by
  apply ext_col; intro i; fin_cases i
  · exact reCol_smul ..
  · exact imCol_smul ..

theorem cols_injective : Function.Injective cols :=
  Function.LeftInverse.injective ofMat_cols

theorem dot_cols : a ⬝ᵥ b = reCol a ⬝ᵥ reCol b + imCol a ⬝ᵥ imCol b := by
  simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  rw [add_assoc]; rfl

@[simp] theorem reCol_act : reCol (act m a) = m *ᵥ reCol a := reCol_ofCols ..

@[simp] theorem imCol_act : imCol (act m a) = m *ᵥ imCol a := imCol_ofCols ..

theorem cols_act : cols (act m a) = m * cols a := by
  apply ext_col; intro i; fin_cases i
  · exact reCol_act ..
  · exact imCol_act ..

theorem act_add : act m (a + b) = act m a + act m b :=
  cols_injective (by rw [cols_act, cols_add, cols_add, cols_act, cols_act, mul_add])

theorem add_act : act (m + n) a = act m a + act n a :=
  cols_injective (by rw [cols_act, cols_add, cols_act, cols_act, add_mul])

theorem act_smul (t : ℝ) : act m (t • a) = t • act m a :=
  cols_injective (by rw [cols_act, cols_smul, cols_smul, cols_act, Matrix.mul_smul])

theorem smul_act (t : ℝ) : act (t • m) a = t • act m a :=
  cols_injective (by rw [cols_act, cols_smul, cols_act, Matrix.smul_mul])

@[simp] theorem one_act : act 1 a = a :=
  cols_injective (by rw [cols_act, one_mul])

theorem mul_act : act (m * n) a = act m (act n a) :=
  cols_injective (by rw [cols_act, cols_act, cols_act, mul_assoc])

theorem dot_act : a ⬝ᵥ act m b = act mᵀ a ⬝ᵥ b := by
  rw [dot_cols, dot_cols _ b]
  simp only [reCol_act, imCol_act, dotProduct_mulVec, mulVec_transpose]

theorem act_dot : act m a ⬝ᵥ b = a ⬝ᵥ act mᵀ b := by
  rw [dot_act, transpose_transpose]

theorem det_cols : (cols a).det = rad a := by
  rw [det_fin_two, mul_comm (cols _ 0 1)]; rfl

theorem rad_act : rad (act m a) = m.det * rad a := by
  rw [← det_cols, cols_act, det_mul, det_cols]

theorem gram_apply (i j : Fin 2) :
    gram a i j = reCol a i * reCol a j + imCol a i * imCol a j := by
  rw [gram, Matrix.mul_apply, Fin.sum_univ_two]; rfl

@[simp] theorem gram_transpose : (gram a)ᵀ = gram a := by
  rw [gram, transpose_mul, transpose_transpose]

theorem gram_det : (gram a).det = rad a ^ 2 := by
  rw [gram, det_mul, det_transpose, det_cols, sq]

theorem gram_act : gram (act m a) = m * gram a * mᵀ := by
  simp only [gram, cols_act, transpose_mul, mul_assoc]

/-! ## Symmetric matrix coordinates -/

/-- The symmetric matrix representing a covector. -/
def symM (p : V 3) : Mat 2 2 :=
  of (arr2 (arr2 (-p 0 + p 1) (p 2)) (arr2 (p 2) (-p 0 - p 1)))

def unsymM (m : Mat 2 2) : V 3 :=
  arr3 ((-m 0 0 - m 1 1) / 2) ((m 0 0 - m 1 1) / 2) ((m 0 1 + m 1 0) / 2)

variable (p q : V 3)

@[simp] theorem symM_transpose : (symM p)ᵀ = symM p := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem symM_isSymm : (symM p).IsSymm := symM_transpose p

@[simp] theorem unsymM_symM : unsymM (symM p) = p := by
  simp only [unsymM, symM, of_apply, arr2_0, arr2_1]
  apply ext3; all_goals simp only [arr3_0, arr3_1, arr3_2]; rarith

theorem mat2_ext {R : Type*} {m n : Matrix (Fin 2) (Fin 2) R}
    (h00 : m 0 0 = n 0 0) (h01 : m 0 1 = n 0 1)
    (h10 : m 1 0 = n 1 0) (h11 : m 1 1 = n 1 1) : m = n := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem symM_unsymM {m : Mat 2 2} (hm : m.IsSymm) : symM (unsymM m) = m := by
  apply mat2_ext
  all_goals
    simp only [symM, unsymM, of_apply, arr3_0, arr3_1, arr3_2,
      arr2_0, arr2_1, hm.apply 0 1]
    rarith

theorem symM_injective : Function.Injective symM :=
  Function.LeftInverse.injective unsymM_symM

theorem symM_add : symM (p + q) = symM p + symM q := by
  apply mat2_ext <;> simp only [symM, of_apply, arr2_0, arr2_1, Matrix.add_apply,
    Pi.add_apply] <;> rarith

theorem symM_smul (t : ℝ) : symM (t • p) = t • symM p := by
  apply mat2_ext <;> simp only [symM, of_apply, arr2_0, arr2_1, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul] <;> rarith

theorem tang_eq_unsymM : tang a = unsymM (gram a) := by
  apply ext3 <;> simp only [tang, unsymM, polar, Pi.add_apply, arr3_0, arr3_1, arr3_2,
    gram_apply] <;> rarith

theorem symM_tang : symM (tang a) = gram a := by
  rw [tang_eq_unsymM]
  exact symM_unsymM (gram_transpose a)

theorem tang_eq_iff : tang a = tang b ↔ gram a = gram b := by
  rw [← symM_injective.eq_iff, symM_tang, symM_tang]

theorem chirpPhase_symM : chirpPhase (symM p) a = tang a ⬝ᵥ p := by
  rw [chirpPhase, dot_cols, reCol_act, imCol_act]
  simp only [tang, symM, polar, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    of_apply, arr2_0, arr2_1, Pi.add_apply, arr3_0, arr3_1, arr3_2]
  rarith

theorem mink_def : mink p q = - (p 0 * q 0) + p 1 * q 1 + p 2 * q 2 := by
  simp only [mink, dotProduct, eta3, Fin.sum_univ_three, mulVec_diagonal,
    arr3_0, arr3_1, arr3_2]
  rarith

theorem symM_det : (symM p).det = -minkSq p := by
  simp only [symM, det_fin_two, of_apply, arr2_0, arr2_1, minkSq, mink_def]
  rarith

theorem minkSq_tang : minkSq (tang a) = -(rad a ^ 2) :=
  neg_injective (by rw [← symM_det, symM_tang, gram_det, neg_neg])

theorem tang_energy : tang a 0 = - (a ⬝ᵥ a) / 2 := by
  rw [dot_cols]
  simp only [tang, polar, Pi.add_apply, arr3_0, dotProduct, Fin.sum_univ_two]
  rarith

theorem mink_tang :
    2 * (mink (tang a) (tang b) + rad a * rad b) =
      -Complex.normSq (bracket a b) := by
  simp only [mink_def, tang, polar, rad, wedge, bracket, Spin.asSpin, reCol, imCol,
    Pi.add_apply, arr3_0, arr3_1, arr3_2, arr2_0, arr2_1, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rarith

theorem minkSq_add :
    minkSq (p + q) = minkSq p + minkSq q + 2 * mink p q := by
  simp only [minkSq, mink_def, Pi.add_apply]; rarith

theorem minkSq_sub :
    minkSq (p - q) = minkSq p + minkSq q - 2 * mink p q := by
  simp only [minkSq, mink_def, Pi.sub_apply]; rarith

theorem minkSq_tang_add :
    minkSq (tang a + tang b) + (rad a + rad b)^2 =
      -Complex.normSq (bracket a b) := by
  rw [minkSq_add, minkSq_tang, minkSq_tang]; rarith [mink_tang a b]

theorem minkSq_tang_sub :
    minkSq (tang a - tang b) + (rad a - rad b)^2 =
      Complex.normSq (bracket a b) := by
  rw [minkSq_sub, minkSq_tang, minkSq_tang]; rarith [mink_tang a b]

theorem det_asPairMat (C : Pr) : (asPairMat C).det = bracket C.1 C.2 := by
  rw [det_fin_two, mul_comm (asPairMat _ 0 1)]; rfl

end Basics

/-! ## Mirrors -/

section

variable (s t : Bool) (a b : V 4)

@[simp] theorem mirror_false : mirror false a = a := rfl
theorem mirror_true : mirror true a = Spin.flip a := rfl

@[simp] theorem reCol_mirror : reCol (mirror s a) = reCol a := by
  cases s <;> rfl

@[simp] theorem imCol_mirror_true : imCol (mirror true a) = -imCol a := by
  funext i; fin_cases i <;> rfl

@[simp] theorem mirror_mirror : mirror s (mirror s a) = a := by
  cases s
  · rfl
  · apply ofCols_ext <;> simp

theorem mirror_xor : mirror (s ^^ t) a = mirror s (mirror t a) := by
  cases s <;> cases t <;> simp

theorem mirror_add : mirror s (a + b) = mirror s a + mirror s b := by
  apply ofCols_ext
  · simp [reCol_add]
  · cases s <;> simp [imCol_add, add_comm]

theorem mirror_smul (u : ℝ) : mirror s (u • a) = u • mirror s a := by
  apply ofCols_ext
  · simp [reCol_smul]
  · cases s <;> simp [imCol_smul]

theorem dot_mirror : mirror s a ⬝ᵥ mirror s b = a ⬝ᵥ b := by
  cases s
  · rfl
  · rw [dot_cols, dot_cols a b]; simp

@[simp] theorem gram_mirror : gram (mirror s a) = gram a := by
  ext i j; rw [gram_apply, gram_apply]
  cases s <;> simp

@[simp] theorem tang_mirror : tang (mirror s a) = tang a := by
  rw [tang_eq_iff, gram_mirror]

@[simp] theorem rad_mirror_true : rad (mirror true a) = -rad a := by
  simp only [rad, reCol_mirror, imCol_mirror_true, wedge, Pi.neg_apply]
  rarith

theorem rad_mirror_not : rad (mirror (!s) a) = -rad (mirror s a) := by
  cases s <;> simp

@[simp] theorem abs_rad_mirror : |rad (mirror s a)| = |rad a| := by
  cases s <;> simp

theorem act_mirror (m : Mat 2 2) : act m (mirror s a) = mirror s (act m a) := by
  apply ofCols_ext
  · simp
  · cases s <;> simp [mulVec_neg]

end

section

variable (s : Signs) (u : Branch) (C D : Pr) (X Y : Quad)

@[simp] theorem flips_flips : flips s (flips s C) = C := by
  simp [flips]

@[simp] theorem flips_noFlips : flips noFlips C = C := rfl

theorem flips_add : flips s (C + D) = flips s C + flips s D :=
  Prod.ext (mirror_add ..) (mirror_add ..)

theorem flips_smul (r : ℝ) : flips s (r • C) = r • flips s C :=
  Prod.ext (mirror_smul ..) (mirror_smul ..)

@[simp] theorem quadFlips_quadFlips : quadFlips u (quadFlips u X) = X := by
  simp [quadFlips]

theorem quadFlips_add : quadFlips u (X + Y) = quadFlips u X + quadFlips u Y :=
  Prod.ext (flips_add ..) (flips_add ..)

theorem quadFlips_smul (r : ℝ) : quadFlips u (r • X) = r • quadFlips u X :=
  Prod.ext (flips_smul ..) (flips_smul ..)

@[simp] theorem total_flips : total (flips s C) = total C := by
  simp [total, flips]

@[simp] theorem balance_quadFlips : balance (quadFlips u X) = balance X := by
  simp [balance, quadFlips]

theorem depth_flips_compl : depth (flips (signsCompl s) C) = -depth (flips s C) := by
  simp only [depth, flips, signsCompl, rad_mirror_not]; rarith

theorem radial_quadFlips_compl :
    radial (quadFlips (branchCompl u) X) = -radial (quadFlips u X) := by
  simp only [radial, quadFlips, branchCompl, depth_flips_compl]; rarith

@[simp] theorem signsCompl_signsCompl : signsCompl (signsCompl s) = s := by
  simp [signsCompl]

@[simp] theorem branchCompl_branchCompl : branchCompl (branchCompl u) = u := by
  simp [branchCompl]

end

/-! ## Comparison locus facts -/

variable {a b : V 4}

theorem Transverse.tang_ne (h : Transverse a b) : tang a ≠ tang b := by
  intro he
  apply h.rad_ne
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
  rw [← gram_det, ← gram_det, (tang_eq_iff ..).mp he]

theorem Transverse.plain (h : Transverse a b) : bracket a b ≠ 0 :=
  h.bracket_ne false false

theorem Transverse.mirror (h : Transverse a b) (s t : Bool) :
    Transverse (mirror s a) (mirror t b) where
  rad_ne := by rw [abs_rad_mirror, abs_rad_mirror]; exact h.rad_ne
  bracket_ne _ _ := by rw [← mirror_xor, ← mirror_xor]; exact h.bracket_ne _ _

theorem Transverse.rad_add_ne (h : Transverse a b) : rad a + rad b ≠ 0 :=
  fun he ↦ h.rad_ne (by rw [eq_neg_of_add_eq_zero_left he, abs_neg])

theorem Transverse.rad_sub_ne (h : Transverse a b) : rad a - rad b ≠ 0 :=
  fun he ↦ h.rad_ne (by rw [sub_eq_zero.mp he])

@[simp] theorem leg_0 (X : Quad) : leg 0 X = X.1.1 := rfl
@[simp] theorem leg_1 (X : Quad) : leg 1 X = X.1.2 := rfl
@[simp] theorem leg_2 (X : Quad) : leg 2 X = X.2.1 := rfl
@[simp] theorem leg_3 (X : Quad) : leg 3 X = X.2.2 := rfl

def flag (i : Fin 4) (s : Branch) : Bool := arr4 s.1.1 s.1.2 s.2.1 s.2.2 i

theorem leg_quadFlips (i : Fin 4) (s : Branch) (X : Quad) :
    leg i (quadFlips s X) = mirror (flag i s) (leg i X) := by
  fin_cases i <;> rfl

variable {X : Quad}

theorem Good.mirror (h : Good X) (s : Branch) : Good (quadFlips s X) where
  rad_ne i := by
    rw [leg_quadFlips, ← abs_ne_zero, abs_rad_mirror, abs_ne_zero]
    exact h.rad_ne i
  transverse := by
    intro i j hij; rw [leg_quadFlips, leg_quadFlips]
    exact (h.transverse hij).mirror ..

theorem Good.fst (h : Good X) : RegPair X.1 :=
  ⟨h.rad_ne 0, h.rad_ne 1, (h.transverse (show 0 ≠ 1 by decide)).tang_ne⟩

theorem Good.snd (h : Good X) : RegPair X.2 :=
  ⟨h.rad_ne 2, h.rad_ne 3, (h.transverse (show 2 ≠ 3 by decide)).tang_ne⟩

theorem Good.det_fst (h : Good X) : (asPairMat X.1).det ≠ 0 := by
  rw [det_asPairMat]; exact (h.transverse (show 0 ≠ 1 by decide)).plain

theorem Good.det_snd (h : Good X) : (asPairMat X.2).det ≠ 0 := by
  rw [det_asPairMat]; exact (h.transverse (show 2 ≠ 3 by decide)).plain

theorem Good.not_forward (h : Good X) : ¬IsForward X.1 X.2 := by
  rintro (⟨e, _⟩|⟨e, _⟩)
  · exact (h.transverse (show 0 ≠ 2 by decide)).tang_ne e
  · exact (h.transverse (show 0 ≠ 3 by decide)).tang_ne e

private theorem same_triple (h : Good X) (s t u : Bool) (h0 : radial X = 0)
    (hf : radial (quadFlips ((false, s), t, u) X) = 0) :
    s = false ∧ t = false ∧ u = false := by
  have hA := h.rad_ne 0
  have hB := h.rad_ne 1
  have hC := h.rad_ne 2
  have hD := h.rad_ne 3
  have hAB := (h.transverse (show 0 ≠ 1 by decide)).rad_add_ne
  have hAC := (h.transverse (show 0 ≠ 2 by decide)).rad_sub_ne
  have hAD := (h.transverse (show 0 ≠ 3 by decide)).rad_sub_ne
  simp only [leg_0, leg_1, leg_2, leg_3] at hA hB hC hD hAB hAC hAD
  simp only [radial, depth] at h0
  cases s <;> cases t <;> cases u
  · exact ⟨rfl, rfl, rfl⟩
  all_goals
    exfalso
    simp only [radial, depth, quadFlips, flips, mirror_false, rad_mirror_true] at hf
  · apply hD; rarith [h0, hf]
  · apply hC; rarith [h0, hf]
  · apply hAB; rarith [h0, hf]
  · apply hB; rarith [h0, hf]
  · apply hAC; rarith [h0, hf]
  · apply hAD; rarith [h0, hf]
  · apply hA; rarith [h0, hf]

theorem Good.branch_eq (h : Good X) {s t : Branch}
    (hs : radial (quadFlips s X) = 0) (ht : radial (quadFlips t X) = 0)
    (he : s.1.1 = t.1.1) : s = t := by
  obtain ⟨h1, h2, h3⟩ := same_triple (h.mirror s) (t.1.2 ^^ s.1.2)
    (t.2.1 ^^ s.2.1) (t.2.2 ^^ s.2.2) hs (by
      simpa only [quadFlips, flips, mirror_false, mirror_xor, mirror_mirror, he] using ht)
  have hx : ∀ a b : Bool, (a ^^ b) = false ↔ a = b := by decide
  simp only [hx] at h1 h2 h3
  exact Prod.ext (Prod.ext he h1.symm) (Prod.ext h2.symm h3.symm)

theorem Good.branch_unique (h : Good X) {s t : Branch}
    (hs : radial (quadFlips s X) = 0) (ht : radial (quadFlips t X) = 0) :
    s = t ∨ s = branchCompl t := by
  by_cases he : s.1.1 = t.1.1
  · exact .inl (h.branch_eq hs ht he)
  right
  apply h.branch_eq hs
  · rw [radial_quadFlips_compl, ht, neg_zero]
  · change s.1.1 = !t.1.1
    have hx : ∀ a b : Bool, a ≠ b → a = !b := by decide
    exact hx _ _ he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
