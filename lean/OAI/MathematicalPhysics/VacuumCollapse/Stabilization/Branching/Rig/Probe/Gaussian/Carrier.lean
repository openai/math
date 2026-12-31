module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Grade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Carrier equations

In radius units, the normalized amplitude is `a = rad • A`.
`Carrier.aug_wave` is the expansion for the augmented second order system.
The leading matrix `symb` is denoted L.
The next term, `transport`, has coefficients `flux`, `lower` denoted T, B.

Formal symmetry through the first order is `lower_div`. The phase
and its derivatives can be complex; see `real_skew_lower` and
`real_D_symb` for reality properties at points with real gradient,
also used to get a transport energy.

## Symbol algebra for complex covectors

We augment the Einstein operator with a stiff zeroth order term
checking the axial gauge. The numerator of the inverse across the
null cone is `Carrier.residue`. This is just the residue of `EAlg.TT` specialized to
the gauge and extended to complex phase gradient. We want grade bounds
uniform through the cone, also for first symbol derivatives; the only
non-background denominator in this calculation is the pairing between
the gauge vector and phase gradient.

See manuscript Mb2 for the single-wave construction; our transport uses
this residue instead of frames for the augmented equations.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow BJ
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom _root_.Filter
open _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

abbrev Vec := Ix → ℂ
abbrev MatC := Matrix (Fin 10) (Fin 10) ℂ

/-! ## Scaled derivatives -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
 {f g : V 4 → E} {h : V 4 → F} {x : V 4} {i : Ix}

def D2 (i j : Ix) (f : V 4 → E) (x : V 4) := (rj2 f x).2 i j

theorem D_congr (eq : f =ᶠ[𝓝 x] g) : D i f x = D i g x := by
  rw [D, D, (eq.pd _).self_of_nhds]

theorem D_map (L : E →L[ℝ] F) (hf : DifferentiableAt ℝ f x) :
    D i (fun y => L (f y)) x = L (D i f x) := by
  rw [D, D, pd_clm_comp _ hf, map_smul]

theorem D_bilinear (L : E →L[ℝ] F →L[ℝ] G) (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) :
    D i (fun y => L (f y) (h y)) x = L (D i f x) (h x) + L (f x) (D i h x) := by
  rw [D, D, D, pd_bilinear _ hf hh, smul_add, map_smul, map_smul]; rfl

theorem D_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D i (fun y => f y + g y) x = D i f x + D i g x := by
  rw [D, D, D, pd_fun_add hf hg, smul_add]

theorem D_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  rw [D, D, D, pd_fun_sub hf hg, smul_sub]

theorem D_sum {κ : Type} [Fintype κ] {f : κ → V 4 → E}
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    D i (fun y => ∑ j, f j y) x = ∑ j, D i (f j) x := by
  simp only [D, pd_fun_sum (fun j _ => hf j), Finset.smul_sum]

theorem D_smul {c : V 4 → ℝ} (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) :
    D i (fun y => c y • f y) x = D i c x • f x + c x • D i f x :=
  D_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hc hf

theorem D_csmul [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {c : V 4 → ℂ} (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) :
    D i (fun y => c y • f y) x = D i c x • f x + c x • D i f x :=
  D_bilinear (ContinuousLinearMap.lsmul ℝ ℂ) hc hf

theorem D_const_csmul [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ)
    (hf : DifferentiableAt ℝ f x) :
    D i (fun y => c • f y) x = c • D i f x :=
  D_map (ContinuousLinearMap.lsmul ℝ ℂ c) hf

theorem D_cmul {c d : V 4 → ℂ} (hc : DifferentiableAt ℝ c x)
    (hd : DifferentiableAt ℝ d x) :
    D i (fun y => c y * d y) x = D i c x * d x + c x * D i d x :=
  D_csmul hc hd

variable {m n p K : Type} [Fintype m] [Fintype n] [Fintype p] [RCLike K]
  {A : V 4 → Matrix m n K}

theorem D_mul {B : V 4 → Matrix n p K} (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) :
    D i (fun y => A y * B y) x = D i A x * B x + A x * D i B x :=
  D_bilinear (isBoundedBilinearMap_of_linear
    (mulLinearMap (l := m) (m := n) (n := p) (A := K) ℝ)).toContinuousLinearMap ha hb

theorem D_mulVec {v : V 4 → n → K} (ha : DifferentiableAt ℝ A x)
    (hv : DifferentiableAt ℝ v x) :
    D i (fun y => A y *ᵥ v y) x = D i A x *ᵥ v x + A x *ᵥ D i v x :=
  D_bilinear (isBoundedBilinearMap_of_linear
    (Matrix.mulVecBilin (m := m) (n := n) (A := K) ℝ ℝ)).toContinuousLinearMap ha hv

theorem D_transpose (ha : DifferentiableAt ℝ A x) :
    D i (fun y => (A y)ᵀ) x = (D i A x)ᵀ :=
  D_map (transposeLinearEquiv m n ℝ K).toLinearMap.toContinuousLinearMap ha

theorem D_diff (hx : x ∈ X) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (D i f) x :=
  (differentiableAt_rad hx).smul ((hf.pd i (m := 1) le_rfl).differentiableAt one_ne_zero)

theorem D_D (hx : x ∈ X) (hf : ContDiffAt ℝ 2 f x) (i j : Ix) :
    D i (D j f) x = dir x i • D j f x + D2 i j f x := by
  change _ = _ + rad x ^ 2 • pd i (pd j f) x
  unfold D
  rw [pd_fun_smul (differentiableAt_rad hx)
    ((hf.pd j (m := 1) le_rfl).differentiableAt one_ne_zero), pd_rad _ hx, smul_add, smul_comm]
  rw [sq, mul_smul]

theorem D2_symm (hf : ContDiffAt ℝ 2 f x) (i j : Ix) :
    D2 i j f x = D2 j i f x :=
  congrArg (rad x ^ 2 • ·) (pd_comm hf i j)

theorem D2_map (L : E →L[ℝ] F) (hf : ContDiffAt ℝ 2 f x) (i j : Ix) :
    D2 i j (fun y => L (f y)) x = L (D2 i j f x) := by
  have h : pd j (fun y => L (f y)) =ᶠ[𝓝 x] fun y => L (pd j f y) :=
    (hf.eventually (by decide)).mono fun _ h => pd_clm_comp L (h.differentiableAt (by decide))
  change rad x ^ 2 • pd i (pd j _) x = L (rad x ^ 2 • pd i (pd j _) x)
  rw [(h.pd i).self_of_nhds, map_smul,
    pd_clm_comp L ((hf.pd j (m := 1) le_rfl).differentiableAt one_ne_zero)]

theorem D2_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (i j : Ix) :
    D2 i j (fun y => f y + g y) x = D2 i j f x + D2 i j g x := by
  have h : pd j (fun y => f y + g y) =ᶠ[𝓝 x] fun y => pd j f y + pd j g y := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y a b
    exact pd_fun_add (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
  change rad x ^ 2 • pd i (pd j (fun y => f y + g y)) x = _
  rw [(h.pd i).self_of_nhds, pd_fun_add ((hf.pd j (m := 1) le_rfl).differentiableAt one_ne_zero)
    ((hg.pd j (m := 1) le_rfl).differentiableAt one_ne_zero), smul_add]
  rfl

theorem rj2_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    rj2 (fun y => f y + g y) x = rj2 f x + rj2 g x :=
  Prod.ext (Prod.ext rfl (funext fun _ =>
    D_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))))
    (funext fun i => funext fun j => D2_add hf hg i j)
end

/-! ## Complexification -/

section
variable {m n p : Type}
abbrev cv (v : m → ℝ) := fun i => (v i : ℂ)

theorem realPart_cv (v : m → ℝ) : realPart (cv v) = v := rfl
theorem imagPart_cv (v : m → ℝ) : imagPart (cv v) = 0 := rfl

theorem cv_add (u v : m → ℝ) : cv (u + v) = cv u + cv v :=
  funext fun _ => Complex.ofReal_add ..

theorem cv_zero : cv (0 : m → ℝ) = 0 := funext fun _ => Complex.ofReal_zero

theorem cv_smul (c : ℝ) (u : m → ℝ) : cv (c • u) = (c : ℂ) • cv u :=
  funext fun _ => Complex.ofReal_mul ..

variable (A B : Matrix m n ℝ)
theorem cx_add : cx (A + B) = cx A + cx B := Matrix.map_add _ Complex.ofReal_add A B

theorem cx_sub : cx (A - B) = cx A - cx B := ext fun _ _ => Complex.ofReal_sub ..

theorem cx_zero : cx (0 : Matrix m n ℝ) = 0 := ext fun _ _ => Complex.ofReal_zero

theorem cx_one [DecidableEq m] : cx (1 : Matrix m m ℝ) = 1 := by
  ext; simp [cx, one_apply, apply_ite Complex.ofReal]

theorem cx_transpose : cx Aᵀ = (cx A)ᵀ := rfl

theorem cx_smul (c : ℝ) : cx (c • A) = (c : ℂ) • cx A := ext fun _ _ => Complex.ofReal_mul ..

theorem cx_sum [Fintype p] (A : p → Matrix m n ℝ) :
    cx (∑ i, A i) = ∑ i, cx (A i) := by
  ext; simp [cx, Matrix.sum_apply]

variable [Fintype n]

theorem cx_mul (C : Matrix n p ℝ) :
    cx (A * C) = cx A * cx C :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem cv_mulVec (u : n → ℝ) : cv (A *ᵥ u) = cx A *ᵥ cv u := by
  funext i; simp [cv, cx, mulVec, dotProduct]

theorem realPart_mulVec (u : n → ℂ) : realPart (cx A *ᵥ u) = A *ᵥ realPart u := by
  funext i; simp [cx, mulVec, dotProduct]

theorem imagPart_mulVec (u : n → ℂ) : imagPart (cx A *ᵥ u) = A *ᵥ imagPart u := by
  funext i; simp [cx, mulVec, dotProduct]

omit [Fintype n] in
theorem parts_ext {u v : n → ℂ} (h₁ : realPart u = realPart v)
    (h₂ : imagPart u = imagPart v) : u = v :=
  funext fun i => Complex.ext (congrFun h₁ i) (congrFun h₂ i)

def cvL : (n → ℝ) →L[ℝ] (n → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := cv, map_add' := cv_add,
    map_smul' := fun c u => (cv_smul c u).trans (Complex.coe_smul ..)}

variable [Fintype m]

def cxL : Matrix m n ℝ →L[ℝ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := cx, map_add' := cx_add,
    map_smul' := fun c v => (cx_smul v c).trans (Complex.coe_smul ..)}

theorem D_cx {f : V 4 → Matrix m n ℝ} {x : V 4} {i : Ix} (hf : DifferentiableAt ℝ f x) :
    D i (fun y => cx (f y)) x = cx (D i f x) := D_map cxL hf
end

section
variable {m n p : Type}

def MatReal (A : Matrix m n ℂ) := Aᴴ = Aᵀ

namespace MatReal

variable {A B : Matrix m n ℂ}
theorem cx (A : Matrix m n ℝ) : MatReal (cx A) := by
  ext; simp [Gaussian.cx]

theorem add (ha : MatReal A) (hb : MatReal B) : MatReal (A + B) := by
  rw [MatReal, conjTranspose_add, transpose_add, ha, hb]

theorem sub (ha : MatReal A) (hb : MatReal B) : MatReal (A - B) := by
  rw [MatReal, conjTranspose_sub, transpose_sub, ha, hb]

theorem mul [Fintype n] {B : Matrix n p ℂ} (ha : MatReal A) (hb : MatReal B) :
    MatReal (A * B) := by
  rw [MatReal, conjTranspose_mul, transpose_mul, ha, hb]

theorem transpose (ha : MatReal A) : MatReal Aᵀ :=
  congrArg Matrix.transpose ha

theorem smul (c : ℝ) (ha : MatReal A) : MatReal (c • A) := by
  rw [MatReal, conjTranspose_smul, transpose_smul, star_trivial, ha]

theorem cast (c : ℝ) (ha : MatReal A) : MatReal ((c : ℂ) • A) :=
  Complex.coe_smul c A ▸ ha.smul c

theorem sum [Fintype p] {A : p → Matrix m n ℂ} (ha : ∀ i, MatReal (A i)) :
    MatReal (∑ i, A i) := by
  rw [MatReal, conjTranspose_sum, transpose_sum]
  exact Finset.sum_congr rfl fun i _ => ha i
end MatReal
end

/-! ## Waves -/

section
variable {r : ℝ} {φ ψ : V 4 → ℂ} {x : V 4} {i : Ix}

def slope (r : ℝ) := Complex.I / r

theorem slope_sq (r : ℝ) : slope r ^ 2 = -(((r ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp [slope, div_pow, neg_div]

theorem cis_cd (r : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (cis r) :=
  ((contDiff_const.mul contDiff_id).div_const _).cexp

theorem cis_deriv (r : ℝ) (z : ℂ) :
    HasDerivAt (cis r) (cis r z * slope r) z := by
  unfold cis slope
  simpa only [mul_one] using (((hasDerivAt_id' z).const_mul Complex.I).div_const (r : ℂ)).cexp

theorem D_cis (h : DifferentiableAt ℝ φ x) :
    D i (fun y => cis r (φ y)) x = cis r (φ x) * (slope r * D i φ x) := by
  have d := (cis_deriv r (φ x)).hasFDerivAt.restrictScalars ℝ
  rw [D, pd_fun_comp d.differentiableAt h, d.fderiv]
  change rad x • (pd i φ x * _) = _
  rw [D, ← smul_mul_assoc, mul_comm, mul_assoc]

theorem wave_apply (r : ℝ) (φ) (A) (x) :
    wave r φ A x = cis r (φ x) • A x := rfl

theorem wave_cd {k : ℕ∞ω} {A : CField} (h : ContDiffAt ℝ k φ x) (a : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (wave r φ A) x :=
  ((cis_cd r).contDiffAt.comp x h).smul a

theorem D_wave {A : CField} (h : DifferentiableAt ℝ φ x) (a : DifferentiableAt ℝ A x) :
    D i (wave r φ A) x =
      cis r (φ x) • (slope r • D i φ x • A x + D i A x) := by
  simp only [funext (wave_apply r φ A)]
  rw [D_csmul (c := fun y => cis r (φ y))
    (((cis_deriv _ _).differentiableAt.restrictScalars ℝ).comp x h) a, D_cis h]
  rw [mul_smul, mul_smul, smul_add]

theorem D2_wave {A : CField} (hx : x ∈ X)
    (h : ContDiffAt ℝ 2 φ x) (a : ContDiffAt ℝ 2 A x) (i j : Ix) :
    D2 i j (wave r φ A) x = cis r (φ x) •
      (slope r ^ 2 • (D i φ x * D j φ x) • A x +
        slope r • (D i φ x • D j A x + D j φ x • D i A x + D2 i j φ x • A x)
        + D2 i j A x) := by
  let b := fun y => slope r • D j φ y • A y + D j A y
  have e : D j (wave r φ A) =ᶠ[𝓝 x] wave r φ b := by
    filter_upwards [h.eventually (by decide), a.eventually (by decide)] with y h a
    exact D_wave (h.differentiableAt (by decide)) (a.differentiableAt (by decide))
  have p := h.differentiableAt (by decide)
  have q := a.differentiableAt (by decide)
  have u : DifferentiableAt ℝ (fun y => D j φ y • A y) x :=
    (D_diff hx h).smul q
  have v : DifferentiableAt ℝ (fun y => slope r • D j φ y • A y) x := u.const_smul (slope r)
  have hb : DifferentiableAt ℝ b x := v.add (D_diff (i := j) hx a)
  apply add_left_cancel (a := dir x i • D j (wave r φ A) x)
  rw [← D_D hx (wave_cd h a), D_congr e, D_wave p hb, D_wave p q]
  unfold b
  rw [D_add v (D_diff hx a), D_const_csmul _ u, D_csmul (D_diff hx h) q,
    D_D hx h, D_D hx a]
  rw [smul_comm (dir x i), ← smul_add]
  congr 1
  rw [add_smul, smul_assoc]
  simp only [smul_add, sq, mul_smul]
  rw [smul_comm (D i φ x) (slope r), smul_comm (slope r) (dir x i)]
  abel
end

namespace Carrier

open SmoothBranching.Render.Gravity

def zeta (φ : V 4 → ℂ) (x : V 4) : Vec := fun i => D i φ x

def principal (g : Ten ℝ) (z : Vec) : MatC :=
  ∑ i, ∑ j, (z i * z j) • cx (einA g i j)

def symb (g : Ten ℝ) (l : V 4) (z : Vec) : MatC :=
  principal g z + cx ((axial l)ᵀ * axial l)

def flux (g : Ten ℝ) (z : Vec) (i : Ix) : MatC :=
  ∑ j, z j • cx (einA g i j + einA g j i)

def raw (g : Fabric) (φ : V 4 → ℂ) (x : V 4) : MatC :=
  (∑ i, ∑ j, D2 i j φ x • cx (einA (g x) i j)) +
    ∑ i, D i φ x • cx (einB (rj1 g x) i)

def lower (g : Fabric) (φ : V 4 → ℂ) (x : V 4) : MatC :=
  raw g φ x - ∑ i, dir x i • flux (g x) (zeta φ x) i

def rawTransport (g : Fabric) (φ : V 4 → ℂ) (A : CField) (x : V 4) : Ten ℂ :=
  (∑ i, flux (g x) (zeta φ x) i *ᵥ D i A x) + raw g φ x *ᵥ A x

def transport (g : Fabric) (φ : V 4 → ℂ) (a : CField) (x : V 4) : Ten ℂ :=
  (∑ i, flux (g x) (zeta φ x) i *ᵥ D i a x) + lower g φ x *ᵥ a x

def unscale (a : CField) : CField := fun x => (rad x)⁻¹ • a x

def tail (g : Fabric) (a : CField) : CField := fun x => rad x • gravC g (unscale a) x

def boxTransport (g : Fabric) (φ : V 4 → ℂ) (A : CField) (x : V 4) : Ten ℂ :=
  ∑ i, ∑ j, (met g x)⁻¹ i j •
    (D i φ x • D j A x + D j φ x • D i A x + D2 i j φ x • A x)

/-! ### Expansion -/

section
variable {g : Fabric} {φ : V 4 → ℂ} {A a : CField} {x : V 4} {r : ℝ}

theorem box_expand (g : Fabric) (A : CField) (x : V 4) :
    box g A x = ∑ i, ∑ j, (met g x)⁻¹ i j • D2 i j A x := rfl

theorem box_wave (hx : x ∈ X) (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 A x) :
    box g (wave r φ A) x =
      cis r (φ x) • (slope r ^ 2 • eik g φ x • A x +
        slope r • boxTransport g φ A x + box g A x) := by
  have eq : eik g φ x = ∑ i, ∑ j,
      (((met g x)⁻¹ i j : ℝ) : ℂ) * (D i φ x * D j φ x) := by
    simp only [eik, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp only [box_expand, boxTransport, D2_wave hx hp ha, eq]
  simp only [Finset.sum_smul, Finset.smul_sum, mul_smul, Complex.coe_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]
  congr 1
  rw [smul_add, smul_add, smul_comm _ (slope r ^ 2), smul_comm _ (slope r)]

theorem real_grav (g : Fabric) (A : CField) (x : V 4) :
    realPart (gravC g A x) = gravLin g (fun y => realPart (A y)) x := rfl

theorem imag_grav (g : Fabric) (A : CField) (x : V 4) :
    imagPart (gravC g A x) = gravLin g (fun y => imagPart (A y)) x := rfl

variable [Gravity.API]

private theorem expand_map (hx : x ∈ X) (hd : (mat (g x)).det ≠ 0)
    (ha : ContDiffAt ℝ 2 A x) (P : Ten ℂ →L[ℝ] Ten ℝ) :
    gravLin g (fun y => P (A y)) x =
      -(∑ i, ∑ j, einA (g x) i j *ᵥ P (D2 i j A x)) -
      (∑ i, einB (rj1 g x) i *ᵥ P (D i A x)) -
      einC (rj2 g x) *ᵥ P (A x) := by
  rw [gravLin, puncture_eq _ hx, Gravity.API.ein_expand (g := rj2 g x) hd]
  simp only [← D2_map P ha, ← D_map P (ha.differentiableAt (by decide))]
  rfl

theorem grav_expand (hx : x ∈ X) (hd : (mat (g x)).det ≠ 0)
    (ha : ContDiffAt ℝ 2 A x) :
    gravC g A x =
      -(∑ i, ∑ j, cx (einA (g x) i j) *ᵥ D2 i j A x) -
      (∑ i, cx (einB (rj1 g x) i) *ᵥ D i A x) -
      cx (einC (rj2 g x)) *ᵥ A x := by
  apply parts_ext <;>
    simp only [real_grav, imag_grav, expand_map hx hd ha, map_sub, map_neg, map_sum,
      realPart_mulVec, imagPart_mulVec]

omit [Gravity.API] in
private theorem raw_eq (g : Fabric) (φ : V 4 → ℂ) (A : CField) (x : V 4) :
    rawTransport g φ A x =
      (∑ i, ∑ j, cx (einA (g x) i j) *ᵥ
        (D i φ x • D j A x + D j φ x • D i A x + D2 i j φ x • A x)) +
      ∑ i, cx (einB (rj1 g x) i) *ᵥ (D i φ x • A x) := by
  simp only [rawTransport, raw, flux, zeta, cx_add, mulVec_add, mulVec_smul,
    add_mulVec, sum_mulVec, smul_mulVec, smul_add, Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 2
  rw [add_comm, Finset.sum_comm]

theorem grav_wave (hx : x ∈ X) (hd : (mat (g x)).det ≠ 0)
    (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 A x) :
    gravC g (wave r φ A) x =
      cis r (φ x) •
        ((r ^ 2)⁻¹ • (principal (g x) (zeta φ x) *ᵥ A x) -
          slope r • rawTransport g φ A x + gravC g A x) := by
  rw [grav_expand hx hd (wave_cd hp ha), grav_expand hx hd ha, raw_eq]
  simp only [D2_wave hx hp ha,
    D_wave (hp.differentiableAt (by decide)) (ha.differentiableAt (by decide)),
    wave_apply, mulVec_smul]
  simp only [← Finset.smul_sum, ← smul_neg, ← smul_sub]
  congr 1
  let cross := fun i j => D i φ x • D j A x + D j φ x • D i A x + D2 i j φ x • A x
  have eq (i j) : D i φ x • D j A x + D j φ x • D i A x + D2 i j φ x • A x = cross i j := rfl
  simp only [eq]
  simp only [principal, zeta, sum_mulVec, smul_mulVec, mulVec_add, mulVec_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [slope_sq, neg_smul, Complex.coe_smul]
  rw [smul_add]
  abel

omit [Gravity.API] in section

theorem scale_unscale (hx : x ∈ X) : rad x • unscale a x = a x :=
  smul_inv_smul₀ (rad_pos_iff.mpr hx).ne' _

theorem cd_unscale (hx : x ∈ X) {k : ℕ∞ω} (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (unscale a) x :=
  ((contDiffAt_rad hx).inv (rad_pos_iff.mpr hx).ne').smul ha

theorem scale_D_unscale (hx : x ∈ X) (ha : DifferentiableAt ℝ a x) (i) :
    rad x • D i (unscale a) x = D i a x - dir x i • a x := by
  have hr := differentiableAt_rad hx
  have hu : DifferentiableAt ℝ (unscale a) x :=
    (hr.inv (rad_pos_iff.mpr hx).ne').smul ha
  have eq : (fun y => rad y • unscale a y) =ᶠ[𝓝 x] a :=
    (eventually_ne_nhds hx).mono fun _ h => scale_unscale h
  rw [← D_congr eq, D_smul hr hu]
  rw [D.eq_1 i (rad : V 4 → ℝ), pd_rad _ hx, smul_eq_mul, mul_comm, mul_smul, scale_unscale hx]
  abel

theorem scale_transport (hx : x ∈ X) (ha : DifferentiableAt ℝ a x) :
    rad x • rawTransport g φ (unscale a) x = transport g φ a x := by
  rw [rawTransport, smul_add, ← mulVec_smul, scale_unscale hx]
  simp only [Finset.smul_sum, ← mulVec_smul, scale_D_unscale hx ha, mulVec_sub]
  simp only [transport, lower, sub_mulVec, sum_mulVec, smul_mulVec, mulVec_smul,
    Finset.sum_sub_distrib]
  abel
end

theorem aug_wave_raw (L : VField) (hx : x ∈ X) (hd : (mat (g x)).det ≠ 0)
    (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 A x) :
    wave r (-φ) (aug r g L (wave r φ A)) x =
      (r ^ 2)⁻¹ • (symb (g x) (L x) (zeta φ x) *ᵥ A x) -
        slope r • rawTransport g φ A x + gravC g A x := by
  simp only [wave_apply, Pi.neg_apply, aug, grav_wave hx hd hp ha, mulVec_smul]
  rw [smul_comm ((r ^ 2)⁻¹) (cis ..), ← smul_add, smul_smul,
    ← cis_add, neg_add_cancel, cis_zero, one_smul]
  rw [symb, cx_mul, cx_transpose, add_mulVec, smul_add]
  abel

theorem aug_wave (L : VField) (hx : x ∈ X) (hd : (mat (g x)).det ≠ 0)
    (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 a x) :
    rad x • wave r (-φ) (aug r g L (wave r φ (unscale a))) x =
      (r ^ 2)⁻¹ • (symb (g x) (L x) (zeta φ x) *ᵥ a x) -
        slope r • transport g φ a x + tail g a x := by
  rw [aug_wave_raw L hx hd hp (cd_unscale hx ha),
    smul_add, smul_sub, smul_comm, ← mulVec_smul, scale_unscale hx, smul_comm _ (slope r),
    scale_transport hx (ha.differentiableAt (by decide))]
  rfl
end

/-! ### Symmetry -/

theorem principal_cv (g : Ten ℝ) (z : V 4) :
    principal g (cv z) = cx (einSymbol g z) := by
  simp only [principal, cv, einSymbol_eq, cx_sum, cx_smul, Complex.ofReal_mul]

theorem principal_smul (g : Ten ℝ) (z : Vec) (c : ℂ) :
    principal g (c • z) = c ^ 2 • principal g z := by
  simp only [principal, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring

theorem symb_cv (g : Ten ℝ) (l z : V 4) :
    symb g l (cv z) = cx (einSymbol g z + (axial l)ᵀ * axial l) := by
  rw [symb, principal_cv, cx_add]

theorem real_symb (g : Ten ℝ) (l z : V 4) :
    MatReal (symb g l (cv z)) :=
  symb_cv .. ▸ .cx _

theorem real_flux (g : Ten ℝ) (z : V 4) (i) :
    MatReal (flux g (cv z) i) :=
  .sum fun _ => .cast _ (.cx _)

section
variable {g : Ten ℝ} (hd : (mat g).det ≠ 0)
include hd

theorem transpose_principal (z : Vec) :
    (principal g z)ᵀ = principal g z := by
  simp only [principal, transpose_sum, transpose_smul, ← cx_transpose, transpose_einA hd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem transpose_symb (l : V 4) (z : Vec) :
    (symb g l z)ᵀ = symb g l z := by
  rw [symb, transpose_add, transpose_principal hd,
    ← cx_transpose, transpose_mul, transpose_transpose]

theorem transpose_flux (z : Vec) (i) :
    (flux g z i)ᵀ = flux g z i := by
  simp only [flux, transpose_sum, transpose_smul, ← cx_transpose, transpose_add, transpose_einA hd]
  exact Finset.sum_congr rfl fun _ _ => by rw [add_comm]
end

section
variable {g : Fabric} {x : V 4} (hd : (mat (g x)).det ≠ 0)
  (hg : DifferentiableAt ℝ g x)

include hd in
private theorem diff_A₀ (i j : Ix) :
    DifferentiableAt ℝ (fun z => einA z i j) (g x) :=
  (einA_cd (n := 1) contDiffAt_id hd i j).differentiableAt one_ne_zero

include hd hg

private theorem diff_A (i j : Ix) :
    DifferentiableAt ℝ (fun y => einA (g y) i j) x :=
  (diff_A₀ hd i j).comp x hg

private theorem div_A [Gravity.API] (j : Ix) :
    ∑ i, D i (fun y => cx (einA (g y) i j + einA (g y) j i)) x =
      cx (einB (rj1 g x) j) + (cx (einB (rj1 g x) j))ᵀ := by
  have near : ∀ᶠ y in 𝓝 x, (mat (g y)).det ≠ 0 :=
    ((mat.continuous.continuousAt.comp hg.continuousAt).matrix_det).eventually_ne hd
  rw [← cx_transpose, ← cx_add, Gravity.API.einB_sym (g := rj1 g x) hd,
    transpose_sum, ← Finset.sum_add_distrib, cx_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (fun y => einA (g y) j i) =ᶠ[𝓝 x] (fun y => (einA (g y) i j)ᵀ) :=
    near.mono fun _ hd => (transpose_einA hd ..).symm
  have a := diff_A hd hg
  rw [D_cx ((a i j).fun_add (a j i)), D_add (a i j) (a j i),
    D_congr he, D_transpose (a i j),
    D, pd_fun_comp (diff_A₀ hd i j) hg, ← map_smul]
  rfl

variable {φ : V 4 → ℂ} (hx : x ∈ X) (hp : ContDiffAt ℝ 2 φ x)
include hx hp

private theorem D_flux (i : Ix) :
    D i (fun y => flux (g y) (zeta φ y) i) x =
      dir x i • flux (g x) (zeta φ x) i +
      ((∑ j, D2 i j φ x • cx (einA (g x) i j + einA (g x) j i)) +
        ∑ j, D j φ x • D i (fun y => cx (einA (g y) i j + einA (g y) j i)) x) := by
  have h (j : Ix) : DifferentiableAt ℝ
      (fun y => cx (einA (g y) i j + einA (g y) j i)) x :=
    cxL.differentiableAt.comp x ((diff_A hd hg i j).add (diff_A hd hg j i))
  simp only [flux, zeta]
  rw [D_sum (fun j => (D_diff (i := j) hx hp).fun_smul (h j)),
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_csmul (D_diff hx hp) (h j), D_D hx hp, add_smul, smul_assoc, add_assoc]

theorem raw_div [Gravity.API] :
    ∑ i, D i (fun y => flux (g y) (zeta φ y) i) x =
      (∑ i, dir x i • flux (g x) (zeta φ x) i) +
      (raw g φ x + (raw g φ x)ᵀ) := by
  simp only [D_flux hd hg hx hp, Finset.sum_add_distrib]
  congr 1
  rw [raw, transpose_add, add_add_add_comm (∑ _, ∑ _, _)]
  congr 1
  · simp only [cx_add, smul_add, Finset.sum_add_distrib, transpose_sum, transpose_smul,
      ← cx_transpose, transpose_einA hd]
  · rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, div_A hd hg, smul_add, Finset.sum_add_distrib,
      transpose_sum, transpose_smul]

theorem lower_div [Gravity.API] :
    lower g φ x + (lower g φ x)ᵀ =
      ∑ i, (D i (fun y => flux (g y) (zeta φ y) i) x -
        (3 * dir x i) • flux (g x) (zeta φ x) i) := by
  simp only [lower, transpose_sub, transpose_sum, transpose_smul, transpose_flux hd,
    Finset.sum_sub_distrib, raw_div hd hg hx hp, mul_smul, ← Finset.smul_sum]
  module
end

theorem real_skew_lower {g : Fabric} {x : V 4} {φ : V 4 → ℂ} {z : V 4}
    (hd : (mat (g x)).det ≠ 0) (hp : ContDiffAt ℝ 2 φ x) (he : zeta φ x = cv z) :
    MatReal (lower g φ x - (lower g φ x)ᵀ) := by
  simp only [lower, transpose_sub, transpose_sum, transpose_smul, transpose_flux hd,
    sub_sub_sub_cancel_right]
  let H := ∑ i, ∑ j, D2 i j φ x • cx (einA (g x) i j)
  have sym : Hᵀ = H := by
    simp only [H, transpose_sum, transpose_smul, ← cx_transpose, transpose_einA hd]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [D2_symm hp]
  rw [raw, transpose_add, sym, add_sub_add_left_eq_sub]
  have d (i) : D i φ x = z i := congrFun he i
  simp only [d]
  exact .sub (.sum fun _ => .cast _ (.cx _))
    (.transpose (.sum fun _ => .cast _ (.cx _)))

theorem sum_flux (g : Ten ℝ) (z v :Vec) :
    ∑ i, v i • flux g z i =
      ∑ i, ∑ j, (v i * z j + z i * v j) • cx (einA g i j) := by
  simp only [flux, cx_add, smul_add, Finset.smul_sum, ← mul_smul, add_smul,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

section
variable {g : Fabric} {x : V 4} {φ : V 4 → ℂ} (hd : (mat (g x)).det ≠ 0)
  (hg : DifferentiableAt ℝ g x) (hx : x ∈ X) (hp : ContDiffAt ℝ 2 φ x)
include hd hg

private theorem diff_CA (i j : Ix) :
    DifferentiableAt ℝ (fun y => cx (einA (g y) i j)) x :=
  cxL.differentiableAt.comp x (diff_A hd hg i j)

include hx hp

private theorem diff_CA' (i j : Ix) :
    DifferentiableAt ℝ (fun y => (D i φ y * D j φ y) • cx (einA (g y) i j)) x :=
  ((D_diff hx hp).mul (D_diff hx hp)).smul (diff_CA hd hg i j)

private theorem D_principal (k : Ix) :
    D k (fun y => principal (g y) (zeta φ y)) x =
      (∑ i, D k (D i φ) x • flux (g x) (zeta φ x) i)
      + ∑ i, ∑ j, (D i φ x * D j φ x) • D k (fun y => cx (einA (g y) i j)) x := by
  have h := diff_CA' hd hg hx hp
  rw [sum_flux _ _ (fun i => D k (D i φ) x)]
  simp only [principal, zeta]
  rw [D_sum (fun i => .fun_sum (fun j _ => h i j)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_sum (h i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_csmul ((D_diff hx hp).fun_mul (D_diff hx hp)) (diff_CA hd hg i j),
    D_cmul (D_diff hx hp) (D_diff hx hp)]
end

def axialL : V 4 →L[ℝ] Mat 4 10 :=
  LinearMap.toContinuousLinearMap {
    toFun := axial
    map_add' := by intros; apply ext_mulVec; simp [add_mulVec, axial_mulVec, mulVec_add]
    map_smul' := by intros; apply ext_mulVec; simp [smul_mulVec, axial_mulVec, mulVec_smul] }

theorem real_D_symb {g : Fabric} {L : VField} {φ : V 4 → ℂ} {x : V 4} {z : V 4}
    (hd : (mat (g x)).det ≠ 0) (hg : DifferentiableAt ℝ g x)
    (hx : x ∈ X) (hp : ContDiffAt ℝ 2 φ x) (hl : DifferentiableAt ℝ L x)
    (he : zeta φ x = cv z) (k : Ix) :
    MatReal (D k (fun y => symb (g y) (L y) (zeta φ y)) x -
      ∑ i, D2 k i φ x • flux (g x) (zeta φ x) i) := by
  have hs : DifferentiableAt ℝ (fun y => principal (g y) (zeta φ y)) x :=
    .fun_sum fun i _ => .fun_sum fun j _ => diff_CA' hd hg hx hp i j
  have ha : DifferentiableAt ℝ (fun y => axial (L y)) x :=
    axialL.differentiableAt.comp x hl
  have hb := ha.matrix_transpose.matrix_mul ha
  unfold symb
  rw [D_add hs (g := fun y => cx _) (cxL.differentiableAt.comp x hb),
    D_cx hb, D_principal hd hg hx hp]
  simp only [D_D hx hp, add_smul, Finset.sum_add_distrib]
  rw [add_sub_right_comm, add_sub_right_comm, add_sub_cancel_right]
  have d (i) : D i φ x = z i := congrFun he i
  simp only [he, d, smul_assoc, mul_smul, D_cx (diff_A hd hg _ _)]
  exact .add (.add (.sum fun _ => .smul _ (.cast _ (real_flux ..)))
    (.sum fun _ => .sum fun _ => .cast _ (.cast _ (.cx _)))) (.cx _)

end Carrier

/-! ## Jet costs -/

section
open SmoothBranching.Render.Gravity Carrier
variable {x : Hy (V 4)} {g : Hy Fabric}

namespace Background

theorem mac_round (hg : Background g) (hx : Ev (x ∈ X)) :
    Pulse.RoundAt mac (rad x) 1 g x := hg.jet hx

theorem det (hg : Background g) (hx : Ev (x ∈ X)) :
    Ev ((mat (g x)).det ≠ 0) :=
  (hg.kept hx).mem.mono fun h => h.det_ne

theorem kept₁ (hg : Background g) (hx : Ev (x ∈ X)) :
    Kept (rj1 g x) (fun z => Sliced (mat z.1)) := by
  have p : Ev (0 < rad x) := hx.mono rad_pos_iff.mpr
  have h : Pulse.RoundAt mac (rad x) (1 / rad x) (grad g) x :=
    Pulse.Seen.pi (hg.mac_round hx |>.pd p)
  have hv : ‖grad g x‖ ≲[mac] 1 / rad x := h.val
  have hz : ‖rad x • grad g x‖ ≲[mac] 1 := by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [hv]
  exact ((hg.kept hx).prodMk (Kept.of_bound hz)).mono fun _ => And.left

theorem kept₂ (hg : Background g) (hx : Ev (x ∈ X)) :
    Kept (rj2 g x) (fun z => Sliced (mat z.1.1)) := by
  have p : Ev (0 < rad x) := hx.mono rad_pos_iff.mpr
  have h : Pulse.RoundAt mac (rad x) (1 / rad x / rad x) (hess g) x :=
    Pulse.Seen.pi fun i => Pulse.Seen.pi fun j => (((hg.mac_round hx).pd p j).pd p i)
  have hv : ‖hess g x‖ ≲[mac] 1 / rad x / rad x := h.val
  have hz : ‖rad x ^ 2 • hess g x‖ ≲[mac] 1 := by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [hv]
  exact ((hg.kept₁ hx).prodMk (Kept.of_bound hz)).mono fun _ => And.left

variable [Zoom] [Early] {δ : Hy ℝ}

theorem grade₁ (hg : Background g) (u : Scale δ x) :
    Grade δ 1 (rj1 g) x :=
  Grade.shrink (by simpa using (hg.grade (.one u.mem)).rj1 (.one u.mem)) (.one u.mem) u.bound

theorem grade₂ (hg : Background g) (u : Scale δ x) :
    Grade δ 1 (rj2 g) x :=
  Grade.shrink (by simpa using (hg.grade (.one u.mem)).rj2 (.one u.mem)) (.one u.mem) u.bound

theorem grade_einA (hg : Background g) (u : Scale δ x) :
    Grade δ 1 (fun y => einA (g y)) x :=
  Grade.pi fun i => Grade.pi fun j =>
    (hg.grade u).post_kept (hg.kept u.mem)
      (k := fun z => einA z i j) (fun _ h => einA_cd contDiffAt_id h.det_ne i j)

theorem grade_einB (hg : Background g) (u : Scale δ x) :
    Grade δ 1 (fun y => einB (rj1 g y)) x :=
  (hg.grade₁ u).post_kept (hg.kept₁ u.mem) fun _ h => einB_cd contDiffAt_id h.det_ne

theorem grade_einC (hg : Background g) (u : Scale δ x) :
    Grade δ 1 (fun y => einC (rj2 g y)) x :=
  (hg.grade₂ u).post_kept (hg.kept₂ u.mem) fun _ h => einC_cd contDiffAt_id h.det_ne

theorem grade_inv (hg : Background g) (u : Scale δ x) :
    Grade δ 1 (fun y => (met g y)⁻¹) x :=
  (hg.grade u).post_kept (hg.kept u.mem) (k := fun z => (mat z)⁻¹)
    fun _ h => mat.contDiff.contDiffAt.matrix_inv h.det_ne

theorem near_det (hg : Background g) (hx : Ev (x ∈ X)) :
    Ev (∀ᶠ y in 𝓝 x, y ∈ X ∧ (mat (g y)).det ≠ 0) := by
  have u := Scale.one hx
  filter_upwards [hx, hg.det hx, (hg.grade u).diff u] with i h hd dg
  exact (eventually_ne_nhds h).and
    (((mat.continuous.continuousAt.comp dg.continuousAt).matrix_det).eventually_ne hd)
end Background

variable [Zoom] {δ B : Hy ℝ} {A : Hy CField} {L : Hy VField} {φ : Hy (V 4 → ℂ)}

theorem Grade.D2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (h : Grade δ B f x) (u : Scale δ x) (i j) :
    Grade δ (B / δ ^ 2) (D2 i j f) x := by
  unfold Gaussian.D2
  bjet [h.rj2 u]

theorem Grade.axial (h : Grade δ B L x) :
    Grade δ B (fun y => axial (L y)) x :=
  h.map axialL

theorem grade_unscale (u : Scale δ x) (h : Grade δ B A x) :
    Grade δ (B / rad x) (unscale A) x := by
  unfold unscale; bjet [u.rad_inv, h]

namespace Carrier

theorem grade_zeta (u : Scale δ x) (hp : Grade 1 1 φ x) :
    Grade δ 1 (zeta φ) x :=
  Grade.pi fun i => Grade.shrink (by simpa [zeta] using hp.D (.one u.mem) i) (.one u.mem) u.bound

variable [Early] (u : Scale δ x) (hg : Background g)
include u hg

theorem grade_principal {z : Hy (V 4 → Vec)} (hz : Grade δ 1 z x) :
    Grade δ 1 (fun y => principal (g y) (z y)) x := by
  unfold principal
  refine Grade.sum fun i => Grade.sum fun j => ?_
  bjet [hz, hg.grade_einA u]

theorem grade_flux {z : Hy (V 4 → Vec)} (hz : Grade δ 1 z x) (i) :
    Grade δ 1 (fun y => flux (g y) (z y) i) x := by
  unfold flux
  refine Grade.sum fun j => ?_
  bjet [hz, hg.grade_einA u]

theorem grade_symb {z : Hy (V 4 → Vec)} (hl : Grade δ 1 L x) (hz : Grade δ 1 z x) :
    Grade δ 1 (fun y => symb (g y) (L y) (z y)) x := by
  unfold symb; bjet [grade_principal u hg hz, hl.axial]

theorem grade_raw (hp : Grade 1 1 φ x) :
    Grade δ 1 (raw g φ) x := by
  unfold raw
  have v := Scale.one u.mem
  refine Grade.add (Grade.sum fun i => Grade.sum fun j => ?_) (Grade.sum fun i => ?_)
  · bjet [hg.grade_einA u, (hp.D2 v i j).shrink v u.bound]
  · bjet [hg.grade_einB u, (hp.D v i).shrink v u.bound]

theorem grade_lower (hp : Grade 1 1 φ x) :
    Grade δ 1 (lower g φ) x := by
  unfold lower
  refine Grade.sub (grade_raw u hg hp) (Grade.sum fun i => ?_)
  bjet [u.dir_grade, grade_flux u hg (grade_zeta u hp) i]

theorem grade_rawTransport (hp : Grade 1 1 φ x) (ha : Grade δ B A x) :
    Grade δ (B / δ) (rawTransport g φ A) x := by
  unfold rawTransport
  refine Grade.add (Grade.sum fun i => ?_) ?_
  · bjet [ha.D u i, grade_flux u hg (grade_zeta u hp) i]
  · bjet [ha, grade_raw u hg hp, u.pos, u.bound]

theorem grade_transport (hp : Grade 1 1 φ x) (ha : Grade δ B A x) :
    Grade δ (B / δ) (transport g φ A) x := by
  unfold transport
  refine Grade.add (Grade.sum fun i => ?_) ?_
  · bjet [ha.D u i, grade_flux u hg (grade_zeta u hp) i]
  · bjet [ha, grade_lower u hg hp, u.pos, u.bound]

theorem grade_boxTransport (hp : Grade 1 1 φ x) (ha : Grade δ B A x) :
    Grade δ (B / δ) (boxTransport g φ A) x := by
  unfold boxTransport
  refine Grade.sum fun i => Grade.sum fun j => ?_
  have v := Scale.one u.mem
  bjet [hg.grade_inv u, ha, ha.D u i, ha.D u j,
    (hp.D v i).shrink v u.bound, (hp.D v j).shrink v u.bound,
    (hp.D2 v i j).shrink v u.bound, u.pos, u.bound]

theorem grade_box (ha : Grade δ B A x) :
    Grade δ (B / δ ^ 2) (box g A) x := by
  change Grade _ _ (fun y => ∑ i, ∑ j, (met g y)⁻¹ i j • D2 i j A y) _
  refine Grade.sum fun i => Grade.sum fun j => ?_
  bjet [hg.grade_inv u, ha.D2 u i j]

variable [Gravity.API]

theorem grade_grav (ha : Grade δ B A x) :
    Grade δ (B / δ ^ 2) (gravC g A) x := by
  refine Grade.congr (f := fun y =>
    -(∑ i, ∑ j, cx (einA (g y) i j) *ᵥ D2 i j A y) -
    (∑ i, cx (einB (rj1 g y) i) *ᵥ D i A y) -
    cx (einC (rj2 g y)) *ᵥ A y) ?_ ?_
  · refine Grade.sub (Grade.sub (Grade.neg (Grade.sum fun i => Grade.sum fun j => ?_))
      (Grade.sum fun i => ?_)) ?_
    · bjet [hg.grade_einA u, ha.D2 u i j]
    · bjet [hg.grade_einB u, ha.D u i, u.pos, u.bound]
    · bjet [hg.grade_einC u, ha, u.pos, u.bound]
  filter_upwards [hg.near_det u.mem, ha.cd u 2] with i hn h
  filter_upwards [hn, h.eventually (by decide)] with y hn h using grav_expand hn.1 hn.2 h

theorem grade_tail (ha : Grade δ B A x) :
    Grade δ (B / δ ^ 2) (tail g A) x := by
  unfold tail
  bjet [u.rad_grade, grade_grav u hg (grade_unscale u ha)]
end Carrier
end

/-! ## Linearity and locality -/

section
variable (g : Fabric) {x : V 4} {h k : CField}
open Carrier

theorem gravC_congr (e : h =ᶠ[𝓝 x] k) : gravC g h x = gravC g k x :=
  congrArg packC (Prod.ext (gravLin_congr .rfl (e.fun_comp _))
    (gravLin_congr .rfl (e.fun_comp _)))

theorem gravC_smul (c : ℝ) (h : CField) : gravC g (c • h) = c • gravC g h := by
  have f (P : Ten ℂ →L[ℝ] Ten ℝ) :
      (fun y => P ((c • h) y)) = c • (fun y => P (h y)) := funext fun y => map_smul P c _
  funext x
  simp only [Pi.smul_apply] -- outside
  rw [gravC, f realPart, f imagPart, (gravLin_linear g).smul, (gravLin_linear g).smul,
    gravC, ← map_smul]
  rfl

@[simp] theorem gravC_zero : gravC g 0 = 0 := by
  simpa using gravC_smul g 0 0

theorem gravC_add (hh : ContDiffAt ℝ 2 h x) (hk : ContDiffAt ℝ 2 k x) :
    gravC g (h + k) x = gravC g h x + gravC g k x := by
  have f (P : Ten ℂ →L[ℝ] Ten ℝ) :
      gravLin g (fun y => P ((h + k) y)) x =
        gravLin g (fun y => P (h y)) x + gravLin g (fun y => P (k y)) x := by
    by_cases hx : x=0
    · simp [hx]
    have hd {v : CField} (hv : ContDiffAt ℝ 2 v x) :
        ContDiffAt ℝ 2 (fun y => P (v y)) x := P.contDiff.contDiffAt.comp x hv
    simp only [Pi.add_apply, map_add, gravLin, puncture_eq _ hx, rj2_add (hd hh) (hd hk)]
  rw [gravC, gravC, gravC, ← map_add, f realPart, f imagPart]
  rfl

theorem box_congr (e : h =ᶠ[𝓝 x] k) : box g h x = box g k x := by
  rw [box, box, rj2_congr e]

@[simp] theorem box_zero : box g 0 = 0 := by
  funext x
  rw [box, rj2_linear.zero]
  simp [boxJet]

theorem aug_congr (r : ℝ) (L : VField) (e : h =ᶠ[𝓝 x] k) :
    aug r g L h x = aug r g L k x := by
  rw [aug, aug, gravC_congr g e, e.self_of_nhds]

theorem wave_add_wave (r : ℝ) (φ ψ : V 4 → ℂ) (h : CField) :
    wave r (φ + ψ) h = wave r φ (wave r ψ h) := by
  funext x; simp only [wave_apply, Pi.add_apply, cis_add, mul_smul]

@[simp] theorem wave_zero_phi (r : ℝ) (h : CField) : wave r 0 h = h := by
  funext x; simp [wave_apply]

@[simp] theorem wave_zero_amp (r : ℝ) (φ : V 4 → ℂ) : wave r φ 0 = 0 := by
  funext x; simp [wave_apply]

@[simp] theorem wave_neg_wave (r : ℝ) (φ : V 4 → ℂ) (h : CField) :
    wave r (-φ) (wave r φ h) = h := by rw [← wave_add_wave, neg_add_cancel, wave_zero_phi]

@[simp] theorem wave_wave_neg (r : ℝ) (φ : V 4 → ℂ) (h : CField) :
    wave r φ (wave r (-φ) h) = h := by rw [← wave_add_wave, add_neg_cancel, wave_zero_phi]

namespace Carrier

theorem unscale_add (h k : CField) : unscale (h + k) = unscale h + unscale k :=
  funext fun _ => smul_add ..

theorem unscale_smul (c : ℝ) (h : CField) : unscale (c • h) = c • unscale h :=
  funext fun _ => smul_comm _ c _

theorem tail_add (hx : x ∈ X) (hh : ContDiffAt ℝ 2 h x) (hk : ContDiffAt ℝ 2 k x) :
    tail g (h + k) x = tail g h x + tail g k x := by
  rw [tail, unscale_add, gravC_add g (cd_unscale hx hh) (cd_unscale hx hk), smul_add]
  rfl

theorem tail_smul (c : ℝ) (h : CField) : tail g (c • h) = c • tail g h := by
  funext x
  rw [tail, unscale_smul, gravC_smul, Pi.smul_apply, smul_comm]
  rfl

@[simp] theorem tail_zero : tail g 0 = 0 := by simpa using tail_smul g 0 0

theorem transport_add (φ : V 4 → ℂ) (hh : DifferentiableAt ℝ h x) (hk : DifferentiableAt ℝ k x) :
    transport g φ (h + k) x = transport g φ h x + transport g φ k x := by
  change transport g φ (fun y => h y + k y) x = _
  simp only [transport, D_add hh hk, mulVec_add, Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem transport_smul (φ : V 4 → ℂ) (c : ℝ) (h : CField) :
    transport g φ (c • h) = c • transport g φ h := by
  funext x
  simp only [transport, D, pd_const_smul, smul_comm (rad x) c, Pi.smul_apply,
    mulVec_smul, smul_add, Finset.smul_sum]

@[simp] theorem transport_zero (φ : V 4 → ℂ) : transport g φ 0 = 0 := by
  simpa using transport_smul g φ 0 0
end Carrier
end

/-! # Symbol algebra -/

namespace Carrier

local notation "G" => Ten ℝ
local notation "M" => Matrix (Fin 4) (Fin 4) ℂ
local notation "N" => Matrix (Fin 10) (Fin 4) ℂ

/-! ## The Einstein symbol -/

abbrev basis (i : Ix) : V 4 := Pi.single i 1

def quad (g : G) (z : Vec) := z ⬝ᵥ (cx ((mat g)⁻¹) *ᵥ z)

def vel (g : G) (z : Vec) : Vec := (2 : ℂ) • (cx ((mat g)⁻¹) *ᵥ z)

def gauge (z : Vec) : N := ∑ i, z i • cx (symGauge (basis i))

def lor (g : G) (z : Vec) : Matrix (Fin 4) (Fin 10) ℂ :=
  ∑ i, z i • cx (lorenz g (basis i))

/-- de Donder algebraic numerator. -/
def dedon (g : G) : MatC := cx ((dewitt g)⁻¹)

theorem gauge_cv (z : V 4) : gauge (cv z) = cx (symGauge z) := by
  rw [gauge, ← sum_symGauge z, cx_sum]
  simp only [cx_smul, basis, cv]

theorem lor_cv (g : G) (z : V 4) : lor g (cv z) = cx (lorenz g z) := by
  rw [lor, ← sum_lorenz g z, cx_sum]
  simp only [cx_smul, basis, cv]

theorem dot_cv {m : Type} [Fintype m] (z w : m → ℝ) :
    cv z ⬝ᵥ cv w = ((z ⬝ᵥ w : ℝ) : ℂ) := by simp [cv, dotProduct]

theorem quad_cv (g : G) (z : V 4) : quad g (cv z) = quadChar g z := by
  rw [quad, ← cv_mulVec, dot_cv, quadChar]

theorem vel_cv (g : G) (z : V 4) :
    vel g (cv z) = cv ((2 : ℝ) • ((mat g)⁻¹ *ᵥ z)) := by
  rw [vel, cv_smul, cv_mulVec, Complex.ofReal_ofNat]

theorem lift_cv {m : Type} (z : m → ℂ) :
    ∃ u v : m → ℝ, z = cv u + Complex.I • cv v := by
  refine ⟨realPart z, imagPart z, ?_⟩
  funext i
  change z i = (z i).re + Complex.I * (z i).im
  rw [mul_comm, Complex.re_add_im]

theorem gauge_add (z w : Vec) : gauge (z + w) = gauge z + gauge w := by
  simp only [gauge, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem gauge_smul (c : ℂ) (z : Vec) : gauge (c • z) = c • gauge z := by
  simp only [gauge, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem lor_add (g : G) (z w : Vec) : lor g (z + w) = lor g z + lor g w := by
  simp only [lor, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem lor_smul (g : G) (c : ℂ) (z : Vec) : lor g (c • z) = c • lor g z := by
  simp only [lor, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem extend_quadratic (F : Vec → Vec → M)
    (left : ∀ z w v c, F (z + c • w) v = F z v + (c : ℂ) • F w v)
    (right : ∀ z w v c, F v (z + c • w) = F v z + (c : ℂ) • F v w)
    (re : ∀ z, F (cv z) (cv z) = 0)
    (z : Vec) : F z z = 0 := by
  obtain ⟨u, v, rfl⟩ := lift_cv z
  rw [left, right, right, re, re, smul_zero, add_zero, zero_add, ← smul_add]
  have h := re (u + v)
  rw [cv_add, ← one_smul ℂ (cv v), left, right, right, one_smul, one_smul, one_smul, re, re,
    zero_add, add_zero] at h
  rw [h, smul_zero]

theorem lor_gauge {g : G} (hd : (mat g).det ≠ 0) (z : Vec) :
    lor g z * gauge z = quad g z • (1 : M) := by
  rw [← sub_eq_zero]
  refine extend_quadratic (fun z w => lor g z * gauge w -
    (z ⬝ᵥ (cx ((mat g)⁻¹) *ᵥ w)) • (1 : M)) ?_ ?_ ?_ z
  · intros
    rw [lor_add, lor_smul, Matrix.add_mul, Matrix.smul_mul,
      add_dotProduct, smul_dotProduct, add_smul, smul_assoc, smul_sub]
    abel
  · intros
    rw [gauge_add, gauge_smul, Matrix.mul_add, Matrix.mul_smul,
      mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, add_smul, smul_assoc, smul_sub]
    abel
  · intro v
    rw [lor_cv, gauge_cv, ← cx_mul, lorenz_symGauge hd, cx_smul, cx_one,
      ← quad, quad_cv, sub_self]

theorem principal_eq (g : G) (z : Vec) :
    principal g z = quad g z • cx (dewitt g) -
      cx (dewitt g) * gauge z * lor g z := by
  simp only [principal, einA, cx_sub, cx_smul, cx_mul, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [quad, dotProduct, mulVec, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_assoc, mul_comm (z j)]
    rfl
  · simp only [lor, gauge, Matrix.mul_sum]
    simp only [Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_smul, basis, Finset.smul_sum]

theorem principal_gauge {g : G} (hd : (mat g).det ≠ 0) (z : Vec) :
    principal g z * gauge z = 0 := by
  rw [principal_eq, Matrix.sub_mul, Matrix.mul_assoc, lor_gauge hd, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, sub_self]

theorem transpose_dedon {g : G} (hd : (mat g).det ≠ 0) : (dedon g)ᵀ = dedon g := by
  rw [dedon, ← cx_transpose, transpose_nonsing_inv, (dewitt_sym hd).eq]

theorem dedon_principal {g : G} (hd : (mat g).det ≠ 0) (z : Vec) :
    dedon g * principal g z = quad g z • (1 : MatC) - gauge z * lor g z := by
  rw [dedon, principal_eq, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← cx_mul,
    inv_mul_mat (dewitt_det hd), cx_one, Matrix.one_mul]

theorem principal_dedon {g : G} (hd : (mat g).det ≠ 0) (z : Vec) :
    principal g z * dedon g = quad g z • (1 : MatC) - (lor g z)ᵀ * (gauge z)ᵀ := by
  have h := congrArg Matrix.transpose (dedon_principal hd z)
  rwa [transpose_mul, transpose_principal hd, transpose_dedon hd,
    transpose_sub, transpose_smul, transpose_one, transpose_mul] at h

theorem sum_div (z : Vec) :
    ∑ i, z i • cx (q i) = (2⁻¹ : ℂ) • (gauge z)ᵀ := by
  simp only [q, gauge, cx_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    transpose_sum, transpose_smul, cx_transpose, Finset.smul_sum, basis]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-! ## Axial gauge -/

def pairing (l : V 4) (z : Vec) := z ⬝ᵥ cv l

def coupling (l : V 4) (z : Vec) : M := cx (axial l) * gauge z

theorem pairing_cv (l z : V 4) : pairing l (cv z) = ((z ⬝ᵥ l : ℝ) : ℂ) :=
  dot_cv ..

theorem coupling_cv (l z : V 4) :
    coupling l (cv z) = cx (axial l * symGauge z) := by
  rw [coupling, gauge_cv, cx_mul]

theorem axial_gauge (l z v : V 4) :
    (axial l * symGauge z) *ᵥ v = (z ⬝ᵥ l) • v + (v ⬝ᵥ l) • z := by
  rw [← mulVec_mulVec, axial_mulVec]
  funext i
  change (∑ j, (symGauge z *ᵥ v) (ix i j) * l j) =
    (z ⬝ᵥ l) * v i + (v ⬝ᵥ l) * z i
  simp only [dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [symGauge_ix]; ring

private theorem axial_square (l z : V 4) :
    let S := z ⬝ᵥ l
    let C := axial l * symGauge z
    C * C - S • ((3 : ℝ) • C - (2 * S) • (1 : Mat 4 4)) = 0 := by
  dsimp
  apply ext_mulVec
  intro v
  simp only [sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec]
  rw [← mulVec_mulVec, axial_gauge l z v, mulVec_add, mulVec_smul, mulVec_smul,
    axial_gauge, axial_gauge]
  module

theorem pairing_add (l : V 4) (z w : Vec) :
    pairing l (z + w) = pairing l z + pairing l w := add_dotProduct ..

theorem pairing_smul (l : V 4) (z : Vec) (c : ℂ) :
    pairing l (c • z) = c * pairing l z := smul_dotProduct ..

theorem coupling_add (l : V 4) (z w : Vec) :
    coupling l (z + w) = coupling l z + coupling l w := by
  rw [coupling, gauge_add, Matrix.mul_add]; rfl

theorem coupling_smul (l : V 4) (z : Vec) (c : ℂ) :
    coupling l (c • z) = c • coupling l z := by
  rw [coupling, gauge_smul, Matrix.mul_smul]; rfl

private theorem coupling_square (l : V 4) (z : Vec) :
    coupling l z * coupling l z =
      pairing l z • ((3 : ℂ) • coupling l z - (2 * pairing l z) • (1 : M)) := by
  rw [← sub_eq_zero]
  refine extend_quadratic (fun z w => coupling l z * coupling l w -
    pairing l z • ((3 : ℂ) • coupling l w - (2 * pairing l w) • (1 : M))) ?_ ?_ ?_ z
  · intros
    rw [coupling_add, coupling_smul, pairing_add, pairing_smul, Matrix.add_mul, Matrix.smul_mul,
      add_smul, mul_smul, smul_sub]
    module
  · intros
    rw [coupling_add, coupling_smul, pairing_add, pairing_smul, Matrix.mul_add, Matrix.mul_smul]
    module
  · intro v
    have e := congrArg cx (axial_square l v)
    simpa only [coupling_cv, pairing_cv, cx_sub, cx_mul, cx_smul, cx_one, cx_zero,
      Complex.ofReal_ofNat, Complex.ofReal_mul] using e

def axInverse (l : V 4) (z : Vec) : M :=
  (2 * (pairing l z) ^ 2)⁻¹ • ((3 * pairing l z) • (1 : M) - coupling l z)

theorem coupling_axInverse {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) :
    coupling l z * axInverse l z = 1 := by
  rw [axInverse, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, coupling_square]
  have h : 2 * (pairing l z) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hs)
  rw [inv_smul_eq_iff₀ h]
  module

theorem axInverse_coupling {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) :
    axInverse l z * coupling l z = 1 := mul_eq_one_comm.mp (coupling_axInverse hs)

theorem axial_coupling_det {l z : V 4} (hs : z ⬝ᵥ l ≠ 0) :
    (axial l * symGauge z).det ≠ 0 := by
  have p : pairing l (cv z) ≠ 0 := by simpa only [pairing_cv, Ne, Complex.ofReal_eq_zero]
  have h := det_ne_zero_of_right_inverse (coupling_axInverse p)
  rw [coupling_cv] at h
  exact fun e => h ((Complex.ofRealHom.map_det _).symm.trans (by rw [e, map_zero]))

theorem axInverse_cv {l z : V 4} (hs : z ⬝ᵥ l ≠ 0) :
    axInverse l (cv z) = cx ((axial l * symGauge z)⁻¹) := by
  have p : pairing l (cv z) ≠ 0 := by simpa only [pairing_cv, Ne, Complex.ofReal_eq_zero]
  rw [← inv_eq_right_inv (coupling_axInverse p)]
  apply inv_eq_right_inv
  rw [coupling_cv, ← cx_mul, mul_inv_mat (axial_coupling_det hs), cx_one]

def repair (l : V 4) (z : Vec) : N := gauge z * axInverse l z

def project (l : V 4) (z : Vec) : MatC := 1 - repair l z * cx (axial l)

theorem axial_repair {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) :
    cx (axial l) * repair l z = 1 := by
  rw [repair, ← Matrix.mul_assoc]; exact coupling_axInverse hs

theorem axial_project {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) :
    cx (axial l) * project l z = 0 := by
  rw [project, Matrix.mul_sub, ← Matrix.mul_assoc, axial_repair hs,
    Matrix.mul_one, Matrix.one_mul, sub_self]

theorem project_gauge {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) :
    project l z * gauge z = 0 := by
  rw [project, Matrix.sub_mul, repair, Matrix.mul_assoc, Matrix.mul_assoc,
    ← coupling, axInverse_coupling hs, Matrix.mul_one, Matrix.one_mul, sub_self]

/-! ## Regular numerator -/

def residue (g : G) (l : V 4) (z : Vec) : MatC :=
  project l z * dedon g * (project l z)ᵀ +
    quad g z • (repair l z * (repair l z)ᵀ)

theorem residue_cv (g : G) {l z : V 4} (hs : z ⬝ᵥ l ≠ 0) :
    residue g l (cv z) = cx (TT.residue g z (axial l) 1) := by
  have u : repair l (cv z) = cx (TT.gaugeFix z (axial l)) := by
    rw [repair, gauge_cv, axInverse_cv hs, ← cx_mul, TT.gaugeFix]
  have v : project l (cv z) = cx (TT.proj z (axial l)) := by
    rw [project, u, TT.proj, cx_sub, cx_one, cx_mul]
  simp only [residue, v, dedon, quad_cv, u, TT.residue, inv_one, Matrix.mul_one,
    cx_add, cx_smul, cx_mul, cx_transpose]

theorem real_residue (g : G) {l z : V 4} (hs : z ⬝ᵥ l ≠ 0) :
    MatReal (residue g l (cv z)) := by
  rw [residue_cv g hs]; exact .cx _

section
variable {g : G} (hd : (mat g).det ≠ 0)
include hd

theorem transpose_residue (l : V 4) (z : Vec) :
    (residue g l z)ᵀ = residue g l z := by
  simp only [residue, transpose_add, transpose_mul, transpose_transpose,
    transpose_smul, transpose_dedon hd, Matrix.mul_assoc]

variable {l : V 4} {z : Vec} (hs : pairing l z ≠ 0)
include hs

theorem symb_repair :
    symb g l z * repair l z = (cx (axial l))ᵀ := by
  rw [symb, cx_mul, cx_transpose, Matrix.add_mul, Matrix.mul_assoc,
    axial_repair hs, Matrix.mul_one, repair, ← Matrix.mul_assoc, principal_gauge hd,
    Matrix.zero_mul, zero_add]

theorem symb_project :
    symb g l z * project l z = principal g z := by
  rw [project, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, symb_repair hd hs,
    symb, cx_mul, cx_transpose, add_sub_cancel_right]

theorem symb_residue :
    symb g l z * residue g l z = quad g z • (1 : MatC) := by
  have hz : (gauge z)ᵀ * (project l z)ᵀ = 0 := by
    rw [← transpose_mul, project_gauge hs, transpose_zero]
  rw [residue, Matrix.mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, symb_project hd hs, principal_dedon hd,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hz, Matrix.mul_zero,
    sub_zero, ← Matrix.mul_assoc, symb_repair hd hs,
    project, transpose_sub, transpose_one, transpose_mul, ← smul_add, sub_add_cancel]

theorem residue_symb :
    residue g l z * symb g l z = quad g z • (1 : MatC) := by
  have h := congrArg Matrix.transpose (symb_residue hd hs)
  rwa [transpose_mul, transpose_symb hd, transpose_residue hd, transpose_smul, transpose_one] at h
end

/-! ## Jets -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : Hy E} {b : Budget} {g : Hy (E → G)}
  {l : Hy (E → V 4)} {z : Hy (E → Vec)}

theorem jet_gauge (hz : AllJetAt b 1 z x) :
    AllJetAt b 1 (fun y => gauge (z y)) x := by
  unfold gauge
  refine AllJetAt.sum fun i _ => ?_
  bjet [hz]

theorem jet_pairing (hl : AllJetAt b 1 l x) (hz : AllJetAt b 1 z x) :
    AllJetAt b 1 (fun y => pairing (l y) (z y)) x := by
  have h : AllJetAt b 1 (fun y => cv (l y)) x := hl.map cvL
  unfold pairing; bjet [hz, h]

theorem jet_axial (hl : AllJetAt b 1 l x) :
    AllJetAt b 1 (fun y => axial (l y)) x := hl.map axialL

theorem jet_inverse (hl : AllJetAt b 1 l x) (hz : AllJetAt b 1 z x)
    (hs : 1 ≲[b] ‖pairing (l x) (z x)‖) :
    AllJetAt b 1 (fun y => axInverse (l y) (z y)) x := by
  simp only [axInverse, coupling, mul_inv, ← inv_pow]
  bjet [jet_pairing hl hz, jet_axial hl, jet_gauge hz, hs,
    show AllJetAt b 1 (fun _ => (1 : M)) x from .const (by ugrow [])]

theorem jet_quad (hi : AllJetAt b 1 (fun y => (mat (g y))⁻¹) x)
    (hz : AllJetAt b 1 z x) :
    AllJetAt b 1 (fun y => quad (g y) (z y)) x := by
  unfold quad; bjet [hi, hz]

theorem jet_repair (hl : AllJetAt b 1 l x) (hz : AllJetAt b 1 z x)
    (hs : 1 ≲[b] ‖pairing (l x) (z x)‖) :
    AllJetAt b 1 (fun y => repair (l y) (z y)) x := by
  unfold repair; bjet [jet_inverse hl hz hs, jet_gauge hz]

theorem jet_project (hl : AllJetAt b 1 l x) (hz : AllJetAt b 1 z x)
    (hs : 1 ≲[b] ‖pairing (l x) (z x)‖) :
    AllJetAt b 1 (fun y => project (l y) (z y)) x := by
  unfold project
  bjet [jet_repair hl hz hs, jet_axial hl,
    show AllJetAt b 1 (fun _ => (1 : MatC)) x from .const (by ugrow [])]

theorem jet_residue (hi : AllJetAt b 1 (fun y => (mat (g y))⁻¹) x)
    (hd : AllJetAt b 1 (fun y => dedon (g y)) x)
    (hl : AllJetAt b 1 l x) (hz : AllJetAt b 1 z x)
    (hs : 1 ≲[b] ‖pairing (l x) (z x)‖) :
    AllJetAt b 1 (fun y => residue (g y) (l y) (z y)) x := by
  unfold residue
  bjet [jet_project hl hz hs, hd, jet_quad hi hz, jet_repair hl hz hs]
end

/-- Standard smoothness in the covector just by specializing the jet lemma. -/
theorem residue_diff (g : G) {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) :
    DifferentiableAt ℝ (residue g l) z := by
  have h : AllJetAt Budget.base 1 (residue g l) z :=
    jet_residue (g := fun _ => g) (.const (by ugrow [])) (.const (by ugrow []))
      (.const (by ugrow [])) (.id (by ugrow [])) (by ugrow [norm_ne_zero_iff.mpr hs])
  exact (ev_const.mp (h 1).cd).differentiableAt (by decide)

/-! ## Symbol derivative

Only first derivatives and only increments along real axes are needed.
-/

def shift (z : Vec) (i : Ix) (t : ℝ) := z + t • cv (basis i)

def resD (g : G) (l : V 4) (z : Vec) (i : Ix) :=
  deriv (fun t => residue g l (shift z i t)) 0

@[simp] theorem shift_zero (z : Vec) (i : Ix) : shift z i 0 = z := by
  rw [shift, zero_smul, add_zero]

theorem shift_cv (z : V 4) (i : Ix) (t : ℝ) :
    shift (cv z) i t = cv (z + t • basis i) := by
  rw [shift, cv_add, cv_smul, Complex.coe_smul]

theorem shift_diff (z : Vec) (i : Ix) : DifferentiableAt ℝ (shift z i) 0 :=
  (differentiableAt_const z).add (differentiableAt_id.fun_smul (differentiableAt_const _))

theorem deriv_residue (g : G) {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) (i : Ix) :
    HasDerivAt (fun t => residue g l (shift z i t)) (resD g l z i) 0 :=
  ((residue_diff g (by simpa using hs : pairing l (shift z i 0) ≠ 0)).comp 0
    (shift_diff z i)).hasDerivAt

theorem shift_ne {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) (i : Ix) :
    ∀ᶠ t in 𝓝 (0 : ℝ), pairing l (shift z i t) ≠ 0 := by
  simp only [shift, ← Complex.coe_smul, pairing_add, pairing_smul]
  exact (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul
    continuousAt_const)).eventually_ne (by simpa)

section
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  {t : ℝ} {A : ℝ → Matrix m n ℂ} {a : Matrix m n ℂ}

theorem deriv_transpose (ha : HasDerivAt A a t) :
    HasDerivAt (fun t => (A t)ᵀ) aᵀ t :=
  ((transposeLinearEquiv m n ℝ ℂ).toLinearMap.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
    t ha

def adj : Matrix m n ℂ →L[ℝ] Matrix n m ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := conjTranspose
    map_add' := conjTranspose_add
    map_smul' := fun c a => by rw [conjTranspose_smul, star_trivial]; rfl }

theorem deriv_adj (ha : HasDerivAt A a t) :
    HasDerivAt (fun t => (A t)ᴴ) aᴴ t :=
  (adj (m := m) (n := n)).hasFDerivAt.comp_hasDerivAt
    t ha

theorem deriv_mat_mul {B : ℝ → Matrix n p ℂ} {b}
    (ha : HasDerivAt A a t) (hb : HasDerivAt B b t) :
    HasDerivAt (fun t => A t * B t) (a * B t + A t * b) t :=
  let U := (isBoundedBilinearMap_of_linear
    (mulLinearMap (l := m) (m := n) (n := p) (A := ℂ) ℝ)).toContinuousLinearMap
  (U.hasFDerivAt.comp_hasDerivAt t ha).clm_apply hb
end

theorem transpose_resD {g : G} (hd : (mat g).det ≠ 0)
    {l : V 4} {z : Vec} (hs : pairing l z ≠ 0) (i : Ix) :
    (resD g l z i)ᵀ = resD g l z i := by
  have h := deriv_transpose (deriv_residue g hs i)
  simp only [transpose_residue hd] at h
  exact h.deriv.symm

theorem real_resD (g : G) {l z : V 4} (hs : z ⬝ᵥ l ≠ 0) (i : Ix) :
    MatReal (resD g l (cv z) i) := by
  have h : pairing l (cv z) ≠ 0 := by simpa only [pairing_cv, Ne, Complex.ofReal_eq_zero]
  have d := deriv_residue g h i
  apply (deriv_adj d).unique ((deriv_transpose d).congr_of_eventuallyEq ?_)
  filter_upwards [shift_ne h i] with t ht
  rw [shift_cv, pairing_cv] at ht
  rw [shift_cv]
  exact real_residue g (by simpa only [Ne, Complex.ofReal_eq_zero] using ht)

theorem cv_basis (i : Ix) : cv (basis i) = Pi.single i 1 := by
  funext j
  simp [cv, basis, Pi.single_apply, apply_ite Complex.ofReal]

theorem principal_add_smul (g : G) (z w : Vec) (c : ℂ) :
    principal g (z + c • w) =
      principal g z + c • ((∑ i, w i • flux g z i) + c • principal g w) := by
  rw [sum_flux]
  simp only [principal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← add_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem symb_shift (g : G) (l : V 4) (z : Vec) (i : Ix) (t : ℝ) :
    symb g l (shift z i t) = symb g l z +
      t • (flux g z i + t • principal g (cv (basis i))) := by
  rw [symb, shift, ← Complex.coe_smul, principal_add_smul, Complex.coe_smul, Complex.coe_smul,
    add_right_comm, symb, cv_basis]
  simp [Pi.single_apply, ite_smul]

private theorem deriv_poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b c : E) :
    HasDerivAt (fun t : ℝ => a + t • (b + t • c)) b 0 := by
  have d := hasDerivAt_id' (0 : ℝ)
  simpa only [zero_smul, one_smul, add_zero, zero_add] using
    (d.fun_smul ((d.smul_const c).const_add b)).const_add a

theorem deriv_symb (g : G) (l : V 4) (z : Vec) (i : Ix) :
    HasDerivAt (fun t => symb g l (shift z i t)) (flux g z i) 0 := by
  simp only [symb_shift]
  exact deriv_poly ..

theorem quad_add (g : G) (z w : Vec) :
    quad g (z + w) = quad g z + w ⬝ᵥ vel g z + quad g w := by
  simp only [quad, mulVec_add, add_dotProduct, dotProduct_add, vel, dotProduct_smul, smul_eq_mul]
  have e : z ⬝ᵥ (cx ((mat g)⁻¹) *ᵥ w) = w ⬝ᵥ (cx ((mat g)⁻¹) *ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← cx_transpose, (isSymm_mat g).inv.eq,
      dotProduct_comm]
  rw [e, two_mul]; abel

theorem quad_shift (g : G) (z : Vec) (i : Ix) (t : ℝ) :
    quad g (shift z i t) = quad g z + t • (vel g z i + t • quad g (cv (basis i))) := by
  rw [shift, cv_basis, quad_add, smul_dotProduct, single_one_dotProduct, smul_add, ← add_assoc]
  simp only [quad, mulVec_smul, smul_dotProduct, dotProduct_smul]

theorem deriv_quad (g : G) (z : Vec) (i : Ix) :
    HasDerivAt (fun t => quad g (shift z i t)) (vel g z i) 0 := by
  simp only [quad_shift]
  exact deriv_poly ..

theorem flux_residue {g : G} (hd : (mat g).det ≠ 0) {l : V 4} {z : Vec}
    (hs : pairing l z ≠ 0) (i : Ix) :
    flux g z i * residue g l z + symb g l z * resD g l z i =
      vel g z i • (1 : MatC) := by
  have d := deriv_mat_mul (deriv_symb g l z i) (deriv_residue g hs i)
  simp only [shift_zero] at d
  apply d.unique (((deriv_quad g z i).smul_const (1 : MatC)).congr_of_eventuallyEq ?_)
  filter_upwards [shift_ne hs i] with t ht using symb_residue hd ht

theorem residue_flux {g : G} (hd : (mat g).det ≠ 0) {l : V 4} {z : Vec}
    (hs : pairing l z ≠ 0) (i : Ix) :
    residue g l z * flux g z i + resD g l z i * symb g l z =
      vel g z i • (1 : MatC) := by
  have h := congrArg Matrix.transpose (flux_residue hd hs i)
  rwa [transpose_add, transpose_mul, transpose_mul, transpose_flux hd, transpose_residue hd,
    transpose_symb hd, transpose_resD hd hs, transpose_smul, transpose_one] at h

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Budget} {A : Hy ℝ}

theorem jet_ignore_param {f : Hy (E → F)} (h : AllJetAt b A f 0) :
    AllJetAt b A (fun p : E × ℝ => f p.1) 0 :=
  (show AllJetAt b 1 (fun p : E × ℝ => p.1) 0 by bjet []).comp_left h

theorem jet_param_deriv {f : Hy (E × ℝ → F)} (h : AllJetAt b A f 0) :
    AllJetAt b A (fun y => deriv (fun t => f (y, t)) 0) 0 := by
  have hz : AllJetAt b 1 (fun y : E => (y, (0 : ℝ))) 0 := by bjet []
  have h' : AllJetAt b A (fun y => fderiv ℝ f (y, 0) (0, 1)) 0 :=
    (hz.comp_left h.fderiv).map (.apply ℝ F _)
  refine h'.congr ?_
  filter_upwards [(h 1).cd] with i hf
  have c : Filter.Tendsto (fun y : E => (y, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    (continuousAt_id.prodMk_nhds continuousAt_const)
  filter_upwards [c.eventually (hf.eventually (by decide))] with y h
  exact ((h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ y).prodMk (hasDerivAt_id' 0))).deriv

theorem jet_resD {g : Hy (E → G)} {l : Hy (E → V 4)} {z : Hy (E → Vec)}
    (hi : AllJetAt b 1 (fun y => (mat (g y))⁻¹) 0)
    (hd : AllJetAt b 1 (fun y => dedon (g y)) 0)
    (hl : AllJetAt b 1 l 0) (hz : AllJetAt b 1 z 0)
    (hs : 1 ≲[b] ‖pairing (l 0) (z 0)‖) (i : Ix) :
    AllJetAt b 1 (fun y => resD (g y) (l y) (z y) i) 0 := by
  refine jet_param_deriv (jet_residue
    (g := fun p : E × ℝ => g p.1) (z := fun p => shift (z p.1) i p.2)
    (jet_ignore_param hi) (jet_ignore_param hd) (jet_ignore_param hl) ?_ ?_)
  · unfold shift; bjet [jet_ignore_param hz]
  · simpa only [Prod.fst_zero, Prod.snd_zero, shift_zero]
end

section
variable [Zoom] {δ : Hy ℝ} {x : Hy (V 4)} {z : Hy (V 4 → Vec)} {l : Hy VField}
  (hl : Grade δ 1 l x) (hz : Grade δ 1 z x)
  (hs : 1 ≲[subp] ‖pairing (l x) (z x)‖)

include hl hz hs

theorem grade_axInverse :
    Grade δ 1 (fun y => axInverse (l y) (z y)) x :=
  jet_inverse hl hz (by simpa)

theorem grade_repair :
    Grade δ 1 (fun y => repair (l y) (z y)) x :=
  jet_repair hl hz (by simpa)

theorem grade_project :
    Grade δ 1 (fun y => project (l y) (z y)) x :=
  jet_project hl hz (by simpa)

omit hl hz hs

variable [Early] {g : Hy Fabric} (u : Scale δ x) (hg : Background g)
include u hg

theorem grade_dedon :
    Grade δ 1 (fun y => dedon (g y)) x := by
  have h := (hg.grade u).post_kept (hg.kept u.mem) (k := fun z => (dewitt z)⁻¹)
    fun _ h => (dewitt_cd contDiffAt_id h.det_ne).matrix_inv (dewitt_det h.det_ne)
  exact h.map cxL

include hz

theorem grade_quad :
    Grade δ 1 (fun y => quad (g y) (z y)) x := by
  have h : Grade δ 1 (fun y => (mat (g y))⁻¹) x := hg.grade_inv u
  unfold quad; bjet [hz, h]

theorem grade_vel :
    Grade δ 1 (fun y => vel (g y) (z y)) x := by
  have h : Grade δ 1 (fun y => (mat (g y))⁻¹) x := hg.grade_inv u
  unfold vel; bjet [hz, h]

include hl hs

theorem grade_residue :
    Grade δ 1 (fun y => residue (g y) (l y) (z y)) x :=
  jet_residue (g := fun y => g (x + (δ * rad x) • y))
    (hg.grade_inv u) (grade_dedon u hg) hl hz (by simpa)

theorem grade_resD (i : Ix) :
    Grade δ 1 (fun y => resD (g y) (l y) (z y) i) x :=
  jet_resD (g := fun y => g (x + (δ * rad x) • y))
    (hg.grade_inv u) (grade_dedon u hg) hl hz (by simpa) i
end

end Carrier

/-! ## Along the beam -/

section
open Carrier

variable [Zoom] [Depth] [Early] [Slow] {d : Hy BeamPath}
  {φ : Hy (V 4 → ℂ)} {q : Hy ℝ} {y : Hy (V 4)}

def centerCov (d : BeamPath) (q : ℝ) : V 4 :=
  rad (d.center q) • d.covector q

omit [Early] [Slow] in
theorem PhaseSpec.zeta_center (hp : PhaseSpec d φ) (hq : Ev (q ∈ d.interval)) :
    Ev (zeta φ (d.center q) = cv (centerCov d q)) := by
  filter_upwards [hp.ray, hq] with i h hq
  funext j
  rw [zeta, D, (h q hq).2, centerCov, cv_smul, Complex.coe_smul]
  rfl

omit [Early] [Slow] in
theorem Input.center_trans (h : Input d) (hq : Ev (q ∈ d.interval)) :
    (centerCov d q ⬝ᵥ d.L (d.center q)) ≐[subp] 1 := by
  simp only [centerCov, smul_dotProduct, smul_eq_mul]
  simpa only [mul_comm (rad _)] using h.trans hq

theorem OnTube.paired (s : OnTube d y) {z : Hy (V 4 → Vec)}
    (hz : ∀ w, OnTube d w → Grade 1 1 z w)
    (eq : Ev (z (d.center (y 0)) = cv (centerCov d (y 0)))) :
    ‖pairing (d.L y) (z y)‖ ≐[subp] 1 := by
  let F : Hy (V 4 → ℂ) := fun w => pairing (d.L w) (z w)
  have e : Ev (‖F (d.center (y 0))‖ = |centerCov d (y 0) ⬝ᵥ d.L (d.center (y 0))|) := by
    filter_upwards [eq] with i h
    simp only [F, h, pairing_cv, Complex.norm_real, Real.norm_eq_abs]
  have c : ‖F (d.center (y 0))‖ ≐[subp] 1 := by
    ugrow [e, s.data.center_trans s.time]
  have j : ∀ w, OnTube d w → Grade 1 1 F w :=
    fun w t => jet_pairing (s.data.axis t.tube) (hz w t)
  have v : ‖F y - F (d.center (y 0))‖ ≺[subp] 1 := by
    ugrow [s.compare j, s.near_rad.2, s.close]
  change ‖F y‖ ≐[subp] 1
  have e' : Ev (|‖F y‖ - ‖F (d.center (y 0))‖| ≤ ‖F y - F (d.center (y 0))‖) :=
    .of_forall (abs_norm_sub_norm_le ..)
  ugrow [v, c, e']

theorem PhaseSpec.paired (hp : PhaseSpec d φ) (s : OnTube d y) :
    ‖pairing (d.L y) (zeta φ y)‖ ≐[subp] 1 :=
  s.paired (fun _ t => grade_zeta t.one (hp.slow t.tube)) (hp.zeta_center s.time)
end

section
variable {m : Type} [Fintype m]
open scoped ComplexOrder

theorem star_dot_re (x y : m → ℂ) :
    (star x ⬝ᵥ y).re = realPart x ⬝ᵥ realPart y + imagPart x ⬝ᵥ imagPart y := by
  simp [dotProduct, Finset.sum_add_distrib]

theorem star_dot_im (x y : m → ℂ) :
    (star x ⬝ᵥ y).im = realPart x ⬝ᵥ imagPart y - imagPart x ⬝ᵥ realPart y := by
  simp [dotProduct, sub_eq_add_neg, Finset.sum_add_distrib]

theorem cx_pos {A : Matrix m m ℝ} (h : A.PosSemidef) : (cx A).PosSemidef := by
  obtain ⟨s, h⟩ := posSemidef_iff_dotProduct_mulVec.mp h
  simp only [star_trivial] at h
  have hs : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial, s.eq]
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [IsHermitian, MatReal.cx, ← cx_transpose, hs]
  · intro x
    rw [Complex.nonneg_iff, star_dot_re, star_dot_im, realPart_mulVec, imagPart_mulVec]
    refine ⟨add_nonneg (h _) (h _), ?_⟩
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm, sub_self]
end

open Carrier in
theorem symb_pol (g : Ten ℝ) (l z : V 4) (h : Ten ℂ)
    (hz : cx (einSymbol g z) *ᵥ h = 0)
    (ha : cx (axial l) *ᵥ h = 0) (c : ℝ) :
    symb g l (cv (c • z)) *ᵥ h = 0 := by
  have he : principal g (cv (c • z)) = (c : ℂ) ^ 2 • principal g (cv z) := by
    rw [cv_smul, principal_smul]
  rw [symb, he, principal_cv, cx_mul, add_mulVec, smul_mulVec, hz,
    ← mulVec_mulVec, ha, smul_zero, mulVec_zero, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
