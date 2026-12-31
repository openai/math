module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel

/-!
# Axial projection algebra

Here are the identities producing the differential stress projection
at a nonzero axial frequency. The method can be viewed as dualizing
Killing prolongation. Concretely, for a pair Y (vector and general
contravariant two-tensor, both tensor densities), we identify

  residual := (Lie derivative along the axial generator) Y + symbol * Y

with divergence and symmetry constraints on a certain differential
expression `stress Y`. Namely, setting residual equal to (v, 0)
yields a stress with prescribed divergence v, and symmetric.

To achieve such a residual at a nonzero frequency we can do pointwise
linear algebra, with invertibility guaranteed by a monic test; the
zeroth-order operator `symbol` above is natural, so we can test in an
adapted chart.

* `symbol_pull`, `Related.latch`: change of frame and scaling.
* `stress_solves`: the projection identities.
* `charge`: the formula for Y.
* `Rigid`, `Related.charge_move`, `lie_flow`: equivariance for
  Cartesian calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped TensorRing.Gen

open ZoomCalc
open scoped Matrix

abbrev Mat (R : Type) := Matrix Index Index R
abbrev Square (R : Type) := Matrix Slot Slot R
abbrev Vec (R : Type) := Index → R
abbrev Curv (R : Type) := Index → Index → Index → Index → R

section Ring
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

theorem map_matrix (Z : Vec R) (A : Mat R) (r : Curv R) :
    (matrix Z A r).map φ =
    matrix (fun i => φ (Z i)) (A.map φ) (fun i j k l => φ (r i j k l)) := by
  ext (i|⟨i, k⟩) (j|⟨j, l⟩) <;> simp [matrix, apply_ite φ]

def latch (C : Square R) (η : R) : R := (η^2 • 1 + C*C).det

theorem Recipe.map_build [Algebra ℚ R] [Algebra ℚ S] (g : Touch.GermVar → R) :
    (Recipe.build g).map φ = Recipe.build (fun i => φ (g i)) := by
  simp only [build, map_matrix, EE.map_riemannUp]
  congr 1
  · ext i
    simp [Pi.single_apply, apply_ite φ]
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, EE.map_christ]
    rfl

theorem test_value [Algebra ℚ R] [Algebra ℝ R] (g : Touch.GermVar → R) (η : R) :
    test.value g η = latch (Recipe.build g) η := by
  have e : (fun i => (MvPolynomial.aeval g).toRingHom (MvPolynomial.X (R := ℝ) i)) = g := by
    ext i; simp
  simp only [Touch.Test.value, test, ← Polynomial.eval_map, Polynomial.map_comp,
    ← Matrix.charpoly_map, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X, Matrix.eval_charpoly]
  rw [Matrix.map_neg _ (map_neg _), Matrix.map_mul, Recipe.map_build, e,
    sub_neg_eq_add, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  rfl

def change (J : Mat R) : Square R :=
  Matrix.of fun
    | .inl i, .inl j => J i j
    | .inr (i, j), .inr (k, l) => J i k * J j l
    | _, _ => 0

theorem change_one : change (R := R) 1 = 1 := by
  ext (i|⟨i, k⟩) (j|⟨j, l⟩) <;> simp [change, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

/-- Naturality of the zeroth-order coefficient; allows a rescaling of
the axial generator by `u`. -/
def Related (J : Mat R) (u : R) (C C' : Square R) : Prop :=
  change J * C = u • (C' * change J)

end Ring

section

variable {R : Type} [Field R] [CharZero R]

theorem change_mul (I J : Mat R) : change (I * J) = change I * change J := by
  ext (i|⟨i, k⟩) (j|⟨j, l⟩) <;>
    simp only [change, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type] <;> tensor_ring

variable {J : Mat R} {u : R}

theorem det_change (hJ : J.det ≠ 0) : (change J).det ≠ 0 := by
  refine Matrix.det_ne_zero_of_right_inverse (B := change J⁻¹) ?_
  rw [← change_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ), change_one]

theorem Related.latch {C C' : Square R} (h : Related J u C C') (hJ : J.det ≠ 0)
    (η : R) : latch C (u*η) = u^40 * latch C' η := by
  have e : change J * ((u*η)^2 • 1 + C*C) = u^2 • (η^2 • 1 + C'*C') * change J := by
    rw [mul_add, ← mul_assoc (change J) C, h, smul_mul_assoc, mul_assoc C', h]
    simp only [smul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
      smul_smul, mul_pow, ← sq u, mul_assoc]
  have g := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, ← pow_mul,
      show 2 * Fintype.card Slot = 40 by simp [Slot, Index]] at g
  exact mul_left_cancel₀ (det_change hJ) (g.trans (mul_comm ..))

theorem related_matrix {Z Z' : Vec R} {A A' : Mat R} {r r' : Curv R}
    (hz : ∀ i, ∑ a, J i a * Z a = u * Z' i)
    (ha : ∀ i j, ∑ a, J i a * A a j = u * ∑ a, A' i a * J a j)
    (hr : ∀ i j k l, ∑ a, J i a * r a j k l =
      ∑ a, ∑ b, ∑ c, J a j * J b k * J c l * r' i a b c) :
    Related J u (matrix Z A r) (matrix Z' A' r') := by
  ext (i|⟨i, k⟩) (j|⟨j, l⟩) <;>
    simp only [matrix, change, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type] <;> tensor_ring! [hz, ha, hr]

end

/-! ## Metric pullbacks -/

open Filter Cal EE.Spot

section

variable {F R : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Field R] [Algebra ℚ R] [Algebra F R]
variable [Streets F] [Spots F F] [City F] [Spots F R] [Laws F R]
variable {g : Vec F → Mat R} {x : Vec F}

def axis (g : Vec F → Mat R) (Z : Vec F → Vec R) (x : Vec F) : Mat R :=
  Matrix.of fun i j => nablaVec g Z x j i

def symbol (g : Vec F → Mat R) (Z : Vec F → Vec R) (x : Vec F) : Square R :=
  matrix (Z x) (axis g Z x) (riemannUp g x)

theorem symbol_congr {h : Vec F → Mat R} (hg : niceM g x)
    (e : g =ᶠ[hood x] h) (Z : Vec F → Vec R) :
    symbol g Z x = symbol h Z x := by
  unfold symbol axis nablaVec christ riemannUp
  rw [hood_self e, dm_congr hg e, ddm_congr hg e]

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem symbol_smul (hg : niceM g x) {a : R} (ha : a ≠ 0)
    (Z : Vec F → Vec R) :
    symbol (fun y => a • g y) Z x = symbol g Z x := by
  have e : riemannUp (fun y => a • g y) x = riemannUp g x := by
    unfold riemannUp
    rw [EE.Spot.inv_smul ha, dm_const_smul _ hg, ddm_const_smul _ hg]
    simpa using EE.riemannUp_rescale (mul_inv_cancel₀ ha) 1 (g x)⁻¹ (dm g x) (ddm g x)
  simp only [symbol, axis, nablaVec, christ_smul ha hg, e]

end

section

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable [Streets R] [Spots R R] [City R] [Laws R R]
variable {f : Vec R → Vec R} {g : Vec R → Mat R} {x : Vec R}

omit [Laws R R] in
private theorem rup_eq (hg : IsMetricAt g x) (i j k l : Index) :
    riemannUp g x i j k l = ∑ a, (g x)⁻¹ i a * riemann g x a j k l :=
  (hg.isMetric.raise_riemann ..).symm

variable [EE.Theory]

private theorem rup_pull (hf : IsChartAt f x) (hg : IsMetricAt g (f x))
    (i j k l : Index) :
    ∑ a, Jac f x i a * riemannUp (EE.Spot.pull f g) x a j k l =
      ∑ a, ∑ b, ∑ c, Jac f x a j * Jac f x b k * Jac f x c l *
        riemannUp g (f x) i a b c := by
  simp only [rup_eq (hg.pull hf), rup_eq hg, ← hf.inv_pull hg]
  simp only [hf.riemann_pull hg, jac_self, EE.pullFour, Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring!

theorem symbol_pull (hf : IsChartAt f x) (hg : IsMetricAt g (f x))
    {Z Z' : Vec R → Vec R} (hz : niceV Z x) (hz' : niceV Z' (f x)) {u : R}
    (e : (fun y => Jac f y *ᵥ Z y) =ᶠ[hood x] (fun y => u • Z' (f y))) :
    Related (Jac f x) u (symbol (EE.Spot.pull f g) Z x) (symbol g Z' (f x)) := by
  have ex := hood_self e
  have e₀ (i) : ∑ a, Jac f x i a * Z x a = u * Z' (f x) i := congrFun ex i
  refine related_matrix e₀ ?_ (rup_pull hf hg)
  have diff (i j) :
      ∑ a, Jac f x i a * dv Z x j a =
      u * (∑ a, Jac f x a j * dv Z' (f x) a i) -
        ∑ a, dm (Jac f) x j i a * Z x a := by
    have h := congrFun (dv_congr (hf.nice.jac.mulVec hz) e) j
    rw [dv_mulVec hf.nice.jac hz, dv_const_smul _ (hz'.comp hf.nice), Pi.smul_apply,
      dv_comp hz' hf.nice] at h
    have w := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply] at w
    exact eq_sub_of_add_eq' w
  have p := hf.christ_pull hg
  simp only [show EE.Spot.jac R f = Jac f from funext (jac_self f)] at p
  intro i j
  simp only [axis, nablaVec, EE.nablaVec, Matrix.of_apply]
  tensor_ring! [diff, p, e₀]

end

/-! ## Divergence formula

`potential` builds the alternating tensor B.
`stress` is Z⊗u + DB, written as `bare` + coordinate divergence.
-/

abbrev Pair (E : Type) := Slot → E
abbrev Triple (E : Type) := Index → Index → Index → E

section
variable {E : Type} [Field E]

def source (v : Vec E) : Pair E
  | .inl i => v i
  | .inr _ => 0

def product (Z : Vec E) (Y : Pair E) : Triple E :=
  fun a i j => Z a * Y (.inr (i, j))

def potential (Z : Vec E) (Y : Pair E) : Triple E := fun a i j =>
  let t := product Z Y
  (t a j i - t a i j + (t i a j - t i j a) + (t j a i - t j i a)) * 2⁻¹

def bare (Γ : Triple E) (Z : Vec E) (Y : Pair E) : Mat E :=
  Matrix.of fun i j =>
    Z i * Y (.inl j) + ∑ a, ∑ b, Γ j a b * potential Z Y a i b

variable {F : Type} [Spots F E]

def stress (Γ : Vec F → Triple E) (Z : Vec F → Vec E)
    (Y : Vec F → Pair E) (x : Vec F) : Mat E :=
  bare (Γ x) (Z x) (Y x) +
    Matrix.of fun i j => ∑ a, D a (fun y => potential (Z y) (Y y) a i j) x

/-- Lie derivative of both fields, as tensor densities. -/
def lie (Z : Vec F → Vec E) (Y : Vec F → Pair E) (x : Vec F) : Pair E
  | .inl i =>
    ∑ a, (Z x a * dv Y x a (.inl i) + dv Z x a a * Y x (.inl i)
      - dv Z x a i * Y x (.inl a))
  | .inr (i, j) =>
    ∑ a, (Z x a * dv Y x a (.inr (i, j)) + dv Z x a a * Y x (.inr (i, j))
      - dv Z x a i * Y x (.inr (a, j)) - dv Z x a j * Y x (.inr (i, a)))

end

section
variable {F E : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Field E] [CharZero E] [Algebra F E]
variable [Streets F] [Spots F F] [City F] [Spots F E] [Laws F E]

variable {g : Vec F → Mat E} {Z : Vec F → Vec E} {Y : Vec F → Pair E} {x : Vec F}

theorem potential_alt (z : Vec E) (y : Pair E) (a i j) :
    potential z y a i j = -potential z y i a j := by
  unfold potential; ring

def residual (g : Vec F → Mat E) (Z : Vec F → Vec E)
    (Y : Vec F → Pair E) (x : Vec F) : Pair E :=
  lie Z Y x + symbol g Z x *ᵥ Y x

variable (hg : IsMetricAt g x) (hz : niceV Z x) (hy : niceV Y x)
include hg hz hy

theorem skew (i j : Index) :
    stress (christ g) Z Y x i j - stress (christ g) Z Y x j i =
    residual g Z Y x (.inr (j, i)) - residual g Z Y x (.inr (i, j)) := by
  unfold niceV at hz hy
  simp (maxDischargeDepth := 16) only [stress, bare, Matrix.add_apply, Matrix.of_apply,
    potential, product, D_add, D_sub, D_mul, D_const, hz, hy, nice_const,
    Laws.add, Laws.mul, Spots.nice.sub,
    residual, Pi.add_apply, lie, symbol, axis, nablaVec, EE.nablaVec, dv,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, matrix]
  tensor_ring! [hg.isSymmAt.christ_symm]

omit hz hy in
private theorem curve (z : Vec E) (y : Pair E) (j) :
    ∑ a, ∑ i, ∑ c, riemannUp g x j a c i * z a * y (.inr (i, c)) =
    ∑ i, ∑ a, ∑ c,
      (dChrist g x i j a c + ∑ b, christ g x j i b * christ g x b a c)
        * potential z y a i c := by
  have hdc (p i j k) : dChrist g x p i j k = dChrist g x p i k j := by
    rw [← hg.D_christ, ← hg.D_christ]
    exact D_congr (hg.nice_christ ..) (hg.isSymmAt.eventually.mono fun _ h => h.christ_symm ..) _
  have e : riemannUp g x =
      EE.curl (dChrist g x) + EE.wedge (christ g x) (christ g x) := rfl
  simp only [e, EE.curl, EE.wedge, Pi.add_apply, potential, product]
  tensor_ring! [hdc, hg.isSymmAt.christ_symm]

omit hg hz hy [CharZero E] [City F] [LinearOrder F] [IsStrictOrderedRing F] in
private theorem dd_neg {f g : Vec F → E} (hg : nice g x) (e : ∀ y, f y = -g y) (i j) :
    D i (D j f) x = -D i (D j g) x := by
  rw [← D_neg (hg.diff j), funext e]
  exact D_congr (hg.neg.diff j) (hg.eventually.mono fun _ h => D_neg h _) _

omit hg [CharZero E] [City F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem nice_potential (a i c) : nice (fun t => potential (Z t) (Y t) a i c) x := by
  unfold niceV at hz hy
  simp (maxDischargeDepth := 16) only [potential, product, hz, hy, nice_const, Laws.add,
    Laws.mul, Spots.nice.sub]

theorem divergence (j : Index) :
    divDen g (stress (christ g) Z Y) x j = residual g Z Y x (.inl j) := by
  have hp := nice_potential hz hy
  unfold niceV at hz hy
  have alt (k a i c) :
      D k (fun t => potential (Z t) (Y t) a i c) x =
        -D k (fun t => potential (Z t) (Y t) i a c) x := by
    rw [← D_neg (hp ..)]
    congr 2
    ext; exact potential_alt ..
  have alt₂ (i a c) :
      D i (D a (fun t => potential (Z t) (Y t) a i c)) x =
        -D a (D i (fun t => potential (Z t) (Y t) i a c)) x := by
    rw [D_comm (hp ..)]
    exact dd_neg (hp ..) (fun _ => potential_alt ..) _ _
  simp (maxDischargeDepth := 16) only [divDen, EE.divDen, dm, stress, bare,
    Matrix.add_apply, Matrix.of_apply, D_add, D_mul, D_sum, hg.D_christ,
    Laws.diff, Laws.add, Laws.mul, nice_sum, implies_true, hz, hy, hp, hg.nice_christ,
    residual, Pi.add_apply, lie, symbol, axis, nablaVec, EE.nablaVec, dv,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, matrix]
  tensor_ring! [alt, alt₂, hg.isSymmAt.christ_symm, curve hg (Z x) (Y x)]

theorem stress_solves {k : E} {v : Vec E}
    (hl : lie Z Y x = k • Y x)
    (he : (k • 1 + symbol g Z x) *ᵥ Y x = source v) :
    (stress (christ g) Z Y x).IsSymm ∧
    divDen g (stress (christ g) Z Y) x = v := by
  have r : residual g Z Y x = source v := by
    rw [residual, hl, ← he, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · ext i j
    rw [Matrix.transpose_apply, ← sub_eq_zero, skew hg hz hy, r, source, source, sub_self]
  · ext j
    rw [divergence hg hz hy, r, source]

end

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Streets F] [Spots F F] [City F] [Laws F F]
variable (E : Type) [Field E] [CharZero E] [Algebra F E] [Spots F E] [Laws F E]

theorem extend {g : Vec F → Mat F} {Z : Vec F → Vec F} {x : Vec F}
    (hg : IsMetricAt g x) (hz : niceV Z x) :
    let m := algebraMap F E
    let g' := fun t => (g t).map m
    (∀ i j k, christ g' x i j k = m (christ g x i j k)) ∧
    symbol g' (fun t i => m (Z t i)) x = (symbol g Z x).map m := by
  intro m g'
  have h₁ (t) (ht : niceM g t) (a) : dm g' t a = (dm g t a).map m := by
    ext i j; exact D_map (ht i j) a
  have h₂ (a b) : ddm g' x a b = (ddm g x a b).map m := by
    ext i j
    have n := nice_dm hg.nice b i j
    refine (D_congr (nice_map n) (g := fun t => dm g' t b i j) ?_ a).symm.trans (D_map n _)
    filter_upwards [hg.nice.eventually] with t ht
    rw [h₁ t ht]; rfl
  have hi : (g' x)⁻¹ = ((g x)⁻¹).map m := by
    apply Matrix.inv_eq_right_inv
    dsimp only [g']
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hg.isMetric.isUnit_det]
    exact map_one m.mapMatrix
  have c (i j k) : christ g' x i j k = m (christ g x i j k) := by
    rw [christ, christ, EE.map_christ, hi, funext (h₁ x hg.nice)]
  refine ⟨c, ?_⟩
  rw [symbol, symbol, map_matrix]
  congr 1
  · ext i j
    simp only [axis, Matrix.of_apply, Matrix.map_apply, nablaVec, EE.nablaVec,
      map_add, map_sum, map_mul, c]
    exact congrArg (· + _) (D_map (hz i) j)
  · funext i j k l
    rw [riemannUp, riemannUp, EE.map_riemannUp, hi, funext (h₁ x hg.nice),
      funext fun a => funext (h₂ a)]

end

/-! ## Rigid transport -/

section
variable {F E : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Field E] [CharZero E] [Algebra F E]
variable [Streets F] [Spots F F] [City F] [Spots F E] [Laws F E]

structure Rigid (J : Mat E) (f : Vec F → Vec F) (x : Vec F) : Prop where
  orth : Jᵀ * J = 1
  nice : niceV f x
  jac : EE.Spot.jac E f x = J

/-- Connection transformation for a rigid motion. -/
def Carries (J : Mat E) (Γ Γ' : Triple E) : Prop :=
  ∀ i j k, ∑ b, ∑ c, J b j * J c k * Γ' i b c = ∑ a, J i a * Γ a j k

namespace Rigid
variable {J : Mat E} {f : Vec F → Vec F} {x : Vec F} (h : Rigid J f x) {q : E}
include h

omit [LinearOrder F] [IsStrictOrderedRing F] [CharZero E] [Streets F]
  [City F] [Spots F E] [Laws F E] in
private theorem edge (a b) :
    ∑ i, J i a * J i b = if a = b then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    using congrArg (fun m => m a b) h.orth

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
private theorem weave {p' p : Vec F → E} (hp' : Cal.Spots.nice p' (f x))
    (e : (fun y => p' (f y)) =ᶠ[hood x] p) (a) :
    D a p' (f x) = ∑ i, J a i * D i p x := by
  simp only [← D_congr (hp'.comp h.nice) e, D_comp_jac hp' h.nice, h.jac]
  have r (b) : ∑ i, J a i * J b i = if a = b then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      using congrArg (fun m => m a b) (mul_eq_one_comm.mp h.orth)
  tensor_ring! [r]

theorem div {g g' s s' : Vec F → Mat E}
    (c : Carries J (christ g x) (christ g' (f x)))
    (hs : niceM s x) (hs' : niceM s' (f x))
    (e : ∀ᶠ y in hood x, s' (f y) = q • (J * s y * Jᵀ)) :
    divDen g' s' (f x) = q • (J *ᵥ divDen g s x) := by
  have w (i j) := h.weave (hs' i j)
    (p := fun y => (q • (J * s y * Jᵀ)) i j) (e.mono fun _ he => congrArg (fun m => m i j) he)
  unfold niceM at hs
  ext i
  simp (maxDischargeDepth := 16) only [divDen, EE.divDen, dm, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Pi.smul_apply, w, hood_self e, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    D_sum, D_mul, D_const, nice_sum, Laws.mul, nice_const, hs, implies_true]
  unfold Carries at c
  tensor_ring! [h.edge, c]

theorem stress_move {Γ Γ' : Vec F → Triple E} {Z Z' : Vec F → Vec E}
    {Y Y' : Vec F → Pair E}
    (c : Carries J (Γ x) (Γ' (f x)))
    (hz : niceV Z x) (hy : niceV Y x)
    (hz' : niceV Z' (f x)) (hy' : niceV Y' (f x))
    (ez : ∀ᶠ t in hood x, Z' (f t) = J *ᵥ Z t)
    (ey : ∀ᶠ t in hood x, Y' (f t) = q • (change J *ᵥ Y t)) :
    stress Γ' Z' Y' (f x) = q • (J * stress Γ Z Y x * Jᵀ) := by
  have ep (a i j) : (fun t => potential (Z' (f t)) (Y' (f t)) a i j) =ᶠ[hood x]
      (fun t => q * ∑ b, ∑ k, ∑ l, J a b * J i k * J j l * potential (Z t) (Y t) b k l) := by
    filter_upwards [ez, ey] with t et et'
    simp only [et, et', potential, product, change, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.of_apply, Pi.smul_apply]
    tensor_ring!
  have bx (i j) :
      Z' (f x) i * Y' (f x) (.inl j) =
      q * ∑ k, ∑ l, J i k * J j l * (Z x k * Y x (.inl l)) := by
    simp only [hood_self ez, hood_self ey, change, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.of_apply, Pi.smul_apply]
    tensor_ring!
  have w (a i j) := h.weave (nice_potential hz' hy' ..) (ep a i j)
  have ex (a i j) := hood_self (ep a i j)
  ext i j
  simp (maxDischargeDepth := 16) only [stress, bare, Matrix.add_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, w, ex, bx,
    D_mul, D_sum, D_const, nice_const, nice_sum, Laws.mul, nice_potential hz hy, implies_true]
  unfold Carries at c
  tensor_ring! [h.edge, c]

end Rigid

end

section
variable {E : Type} [Field E]

def pencil (C : Square E) (k : E) : Square E := k • 1 + C

def charge (C : Square E) (k : E) (v : Vec E) : Pair E :=
  (pencil C k)⁻¹ *ᵥ source v

theorem pencil_charge {C : Square E} {k : E} (h : (pencil C k).det ≠ 0) (v : Vec E) :
    pencil C k *ᵥ charge C k v = source v := by
  rw [charge, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

theorem Related.charge_move {J : Mat E} {C C' : Square E} {k : E}
    (e : Related J 1 C C') (h : (pencil C k).det ≠ 0) (h' : (pencil C' k).det ≠ 0)
    (q : E) (v : Vec E) :
    charge C' k (q • (J *ᵥ v)) = q • (change J *ᵥ charge C k v) := by
  have p : change J * pencil C k = pencil C' k * change J := by
    rw [pencil, pencil, mul_add, add_mul, e, one_smul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
  rw [charge, ← Matrix.one_mulVec (q • (change J *ᵥ _)), ← Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr h'), ← Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← p, ← Matrix.mulVec_mulVec, pencil_charge h]
  congr 1
  ext (i|⟨i, j⟩) <;>
    simp [source, change, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

end

section
variable {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E]
variable [Streets F] [Spots F F] [Spots F E] [Laws F E]

/-- A flow law implies the eigen-equation for the Lie derivative. The
generator is assumed divergence-free in coordinate volume, as in
Cartesian coordinates. -/
theorem lie_flow {Z : Vec F → Vec E} {Y : Vec F → Pair E} {x : Vec F}
    (hy : niceV Y x) (tr : ∑ i, dv Z x i i = 0)
    {f : Vec F → Vec F} {q : Vec F → E} {J : Vec F → Mat E}
    (hf : niceV f 0) (hq : nice q 0) (hj : niceM J 0)
    (f0 : f 0 = x) (q0 : q 0 = 1) (j0 : J 0 = 1)
    (fz : ∀ i, EE.Spot.jac E f 0 i 0 = Z x i)
    (jz : ∀ i l, D 0 (fun t => J t i l) 0 = dv Z x l i)
    (w : ∀ᶠ t in hood (0 : Vec F), Y (f t) = q t • (change (J t) *ᵥ Y x)) :
    lie Z Y x = D 0 q 0 • Y x := by
  have d (a : Slot) :
      ∑ i, Z x i * dv Y x i a = D 0 (fun t => (q t • (change (J t) *ᵥ Y x)) a) 0 := by
    have n : niceV Y (f 0) := f0.symm ▸ hy
    refine Eq.trans ?_ (D_congr ((n a).comp hf) (w.mono fun t e => congrFun e a) 0)
    rw [D_comp_jac (n a) hf, f0]
    simp only [fz, dv]
  unfold niceM at hj
  ext a
  specialize d a
  rcases a with i|⟨i, j⟩ <;>
    simp (maxDischargeDepth := 16) only [lie, change, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      D_sum, D_mul, D_const, nice_sum, Laws.mul, nice_const, hq, hj, implies_true,
      q0, j0, jz, Matrix.one_apply] at d ⊢ <;>
    tensor_ring! [d, tr]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing
