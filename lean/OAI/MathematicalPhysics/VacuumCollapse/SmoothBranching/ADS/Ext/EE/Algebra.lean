module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Algebra of curvature operators

Here we verify linearity of the pointwise linearized curvature operators in the variation
jet, isolate the second-derivative and principal-symbol terms (as used e.g. in ADS bchirp
and F Sec. A2), and record basic tracial algebra in four dimensions. We also give scaling
relations and prove symmetry identities for the curvature polynomials.

`(linDensity_linear ..).add` etc. give rewrite rules for applying pointwise linearized
curvature to a sum, scalar multiple, etc.; the `LinearMap` version is available as well.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section
open scoped TensorRing.Gen

section

open scoped Matrix

/-! ## Linear maps of several arguments (joint linearity, not multilinearity) -/

section

variable (R : Type) {A B C D : Type} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module R A] [Module R B] [Module R C] [Module R D]

structure JointLinear2 (f : A → B → C) : Prop where
  add (a b a' b') : f (a + a') (b + b') = f a b + f a' b'
  smul (r : R) (a b) : f (r • a) (r • b) = r • f a b

structure JointLinear3 (f : A → B → C → D) : Prop where
  add (a b c a' b' c') : f (a + a') (b + b') (c + c') = f a b c + f a' b' c'
  smul (r : R) (a b c) : f (r • a) (r • b) (r • c) = r • f a b c

variable {R}

namespace JointLinear2

variable {f : A → B → C}

def toLinearMap (hf : JointLinear2 R f) : A × B →ₗ[R] C where
  toFun x := f x.1 x.2
  map_add' _ _ := hf.add ..
  map_smul' _ _ := hf.smul ..

lemma toLinearMap_apply (hf : JointLinear2 R f) (x : A × B) :
    hf.toLinearMap x = f x.1 x.2 := rfl

lemma zero (hf : JointLinear2 R f) : f 0 0 = 0 := hf.toLinearMap.map_zero

lemma neg (hf : JointLinear2 R f) (a b) : f (-a) (-b) = -f a b :=
  map_neg hf.toLinearMap (a, b)

lemma sub (hf : JointLinear2 R f) (a b a' b') :
    f (a - a') (b - b') = f a b - f a' b' :=
  map_sub hf.toLinearMap (a, b) (a', b')

lemma sum (hf : JointLinear2 R f) {σ : Type*} (s : Finset σ) (a : σ → A) (b : σ → B) :
    f (∑ i ∈ s, a i) (∑ i ∈ s, b i) = ∑ i ∈ s, f (a i) (b i) := by
  simpa only [toLinearMap_apply, Prod.fst_sum, Prod.snd_sum] using
    map_sum hf.toLinearMap (fun i => (a i, b i)) s

end JointLinear2

namespace JointLinear3

variable {f : A → B → C → D}

def toLinearMap (hf : JointLinear3 R f) : A × B × C →ₗ[R] D where
  toFun x := f x.1 x.2.1 x.2.2
  map_add' _ _ := hf.add ..
  map_smul' _ _ := hf.smul ..

lemma toLinearMap_apply (hf : JointLinear3 R f) (x : A × B × C) :
    hf.toLinearMap x = f x.1 x.2.1 x.2.2 := rfl

lemma zero (hf : JointLinear3 R f) : f 0 0 0 = 0 := hf.toLinearMap.map_zero

lemma neg (hf : JointLinear3 R f) (a b c) : f (-a) (-b) (-c) = -f a b c :=
  map_neg hf.toLinearMap (a, b, c)

lemma sub (hf : JointLinear3 R f) (a b c a' b' c') :
    f (a - a') (b - b') (c - c') = f a b c - f a' b' c' :=
  map_sub hf.toLinearMap (a, b, c) (a', b', c')

lemma sum (hf : JointLinear3 R f) {σ : Type*} (s : Finset σ)
    (a : σ → A) (b : σ → B) (c : σ → C) :
    f (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) = ∑ i ∈ s, f (a i) (b i) (c i) := by
  simpa only [toLinearMap_apply, Prod.fst_sum, Prod.snd_sum] using
    map_sum hf.toLinearMap (fun i => (a i, b i, c i)) s

end JointLinear3

end

/-! ## Basic linearity -/

variable {ι R : Type} [Fintype ι] [CommRing R]

section Pair

variable (a b c : Matrix ι ι R) (r : R)

lemma pair_add : pair a (b + c) = pair a b + pair a c := by
  simp only [pair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma pair_zero : pair a 0 = 0 := by
  simp only [pair, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

lemma pair_neg : pair a (-b) = -pair a b := by
  simp only [pair, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma pair_sub : pair a (b - c) = pair a b - pair a c := by
  rw [sub_eq_add_neg, pair_add, pair_neg, sub_eq_add_neg]

lemma pair_smul : pair a (r • b) = r * pair a b := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ r]

lemma pair_sum {σ : Type*} (s : Finset σ) (f : σ → Matrix ι ι R) :
    pair a (∑ i ∈ s, f i) = ∑ i ∈ s, pair a (f i) :=
  map_sum (⟨⟨pair a, pair_zero a⟩, pair_add a⟩ : Matrix ι ι R →+ R) f s

lemma add_pair : pair (a + b) c = pair a c + pair b c := by
  rw [pair_comm, pair_add, pair_comm c a, pair_comm c b]

lemma zero_pair : pair 0 a = 0 := by rw [pair_comm, pair_zero]

lemma neg_pair : pair (-a) b = -pair a b := by rw [pair_comm, pair_neg, pair_comm]

lemma sub_pair : pair (a - b) c = pair a c - pair b c := by
  rw [pair_comm, pair_sub, pair_comm c a, pair_comm c b]

lemma smul_pair : pair (r • a) b = r * pair a b := by rw [pair_comm, pair_smul, pair_comm]

lemma sum_pair {σ : Type*} (s : Finset σ) (f : σ → Matrix ι ι R) :
    pair (∑ i ∈ s, f i) a = ∑ i ∈ s, pair (f i) a :=
  map_sum (⟨⟨fun h => pair h a, zero_pair a⟩, fun _ _ => add_pair ..⟩ : Matrix ι ι R →+ R) f s

end Pair

section Raise

variable (u h k : Matrix ι ι R) (r : R)

lemma raise_add : raise u (h + k) = raise u h + raise u k := by
  rw [raise, Matrix.mul_add, Matrix.add_mul]; rfl

lemma raise_zero : raise u 0 = 0 := by rw [raise, Matrix.mul_zero, Matrix.zero_mul]

lemma raise_neg : raise u (-h) = -raise u h := by
  rw [raise, Matrix.mul_neg, Matrix.neg_mul]; rfl

lemma raise_sub : raise u (h - k) = raise u h - raise u k := by
  rw [sub_eq_add_neg, raise_add, raise_neg, sub_eq_add_neg]

lemma raise_smul : raise u (r • h) = r • raise u h := by
  rw [raise, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma linInv_linear : IsLinearMap R (linInv u) := by
  constructor
  · intro h k
    rw [linInv, raise_add, neg_add]; rfl
  · intro r h
    rw [linInv, raise_smul, ← smul_neg]; rfl

lemma raise_transpose :
    (raise u h)ᵀ = raise uᵀ hᵀ := by
  rw [raise, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc]; rfl

lemma raise_isSymm {u h : Matrix ι ι R} (hu : u.IsSymm) (hh : h.IsSymm) :
    (raise u h).IsSymm := by
  rw [Matrix.IsSymm, raise_transpose, hu.eq, hh.eq]

lemma pair_raise {u : Matrix ι ι R} (hu : u.IsSymm) (h k : Matrix ι ι R) :
    pair h (raise u k) = pair (raise u h) k := by
  rw [pair_comm]
  have e := pair_linInv hu k h
  rwa [linInv, linInv, neg_pair, neg_pair, neg_inj] at e

end Raise

variable [Algebra ℚ R]

section Rev

variable (g u h k : Matrix ι ι R) (r : R)

lemma rev_add : rev g u (h + k) = rev g u h + rev g u k := by
  simp only [rev, pair_add, mul_add, add_smul, add_sub_add_comm]

lemma rev_zero : rev g u 0 = 0 := by
  rw [rev, pair_zero, mul_zero, zero_smul, sub_zero]

lemma rev_neg : rev g u (-h) = -rev g u h := by
  rw [rev, pair_neg, mul_neg, neg_smul, rev, neg_sub_neg, neg_sub]

lemma rev_sub : rev g u (h - k) = rev g u h - rev g u k := by
  rw [sub_eq_add_neg, rev_add, rev_neg, sub_eq_add_neg]

lemma rev_smul : rev g u (r • h) = r • rev g u h := by
  rw [rev, pair_smul, mul_left_comm, mul_smul, ← smul_sub]; rfl

lemma rev_isSymm {g : Matrix ι ι R} (hg : g.IsSymm) (u : Matrix ι ι R)
    {h : Matrix ι ι R} (hh : h.IsSymm) : (rev g u h).IsSymm :=
  hh.sub (hg.smul _)

end Rev

lemma linVol_linear (μ : R) (u : Matrix ι ι R) : IsLinearMap R (linVol μ u) := by
  constructor
  · intro h k
    rw [linVol, pair_add, mul_add]; rfl
  · intro r h
    rw [linVol, pair_smul, mul_left_comm]; rfl

lemma christ_linear (u : Matrix ι ι R) : IsLinearMap R (christ u) := by
  constructor
  · intro a b
    funext i j k
    simp only [Pi.add_apply, christ, Matrix.add_apply]
    tensor_ring over ℚ
  · intro r a
    funext i j k
    simp only [Pi.smul_apply, christ, Matrix.smul_apply]
    tensor_ring over ℚ

lemma christ_linear_left (dg : ι → Matrix ι ι R) :
    IsLinearMap R (fun u => christ u dg) := by
  constructor
  · intro a b
    funext i j k
    simp only [Pi.add_apply, christ, Matrix.add_apply]
    tensor_ring over ℚ
  · intro r a
    funext i j k
    simp only [Pi.smul_apply, christ, Matrix.smul_apply]
    tensor_ring over ℚ

lemma linChrist_linear (u : Matrix ι ι R) (dg : ι → Matrix ι ι R) :
    JointLinear2 R (linChrist u dg) := by
  constructor
  · intro h dh k dk
    simp only [linChrist, (christ_linear ..).map_add, (linInv_linear ..).map_add,
      (christ_linear_left ..).map_add]
    rw [add_add_add_comm]
  · intro r h dh
    simp only [linChrist, (christ_linear ..).map_smul, (linInv_linear ..).map_smul,
      (christ_linear_left ..).map_smul, smul_add]

lemma boundary_linear (μ : R) (u : Matrix ι ι R) (dg : ι → Matrix ι ι R) :
    JointLinear2 R (boundary μ u dg) := by
  constructor
  · intro h dh k dk
    funext i
    simp only [boundary, (linChrist_linear ..).add, Pi.add_apply]
    tensor_ring over ℚ
  · intro r h dh
    funext i
    simp only [boundary, (linChrist_linear ..).smul, Pi.smul_apply]
    tensor_ring over ℚ

omit [Algebra ℚ R] in
lemma linRaise_linear (u t : Matrix ι ι R) :
    JointLinear2 R (fun h s => linRaise u h t s) := by
  constructor
  · intro h s h' s'
    simp only [linRaise, raise_add, (linInv_linear ..).map_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_add_add_comm (raise _ s), add_add_add_comm]
  · intro r h s
    simp only [linRaise, raise_smul, (linInv_linear ..).map_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_add]

section Curvature

variable (Λ μ : R) (g u : Matrix ι ι R)
  (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)

lemma linDChrist_linear : JointLinear3 R (linDChrist u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    funext i
    simp only [linDChrist, Pi.add_apply, (linChrist_linear ..).add,
      (christ_linear ..).map_add, (linRaise_linear ..).add, neg_add,
      (christ_linear_left ..).map_add]
    rw [add_add_add_comm (linChrist _ _ h _), add_add_add_comm]
  · intro r h dh ddh
    funext i
    simp only [linDChrist, Pi.smul_apply, (linChrist_linear ..).smul,
      (christ_linear ..).map_smul, (linRaise_linear ..).smul, ← smul_neg,
      (christ_linear_left ..).map_smul, smul_add]

lemma linRiemannUp_linear : JointLinear3 R (linRiemannUp u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    funext i j a b
    simp only [linRiemannUp, curl, wedge, (linDChrist_linear ..).add,
      (linChrist_linear ..).add, Pi.add_apply]
    tensor_ring over ℚ
  · intro r h dh ddh
    funext i j a b
    simp only [linRiemannUp, curl, wedge, (linDChrist_linear ..).smul,
      (linChrist_linear ..).smul, Pi.add_apply, Pi.smul_apply]
    tensor_ring over ℚ

lemma linRiemann_linear : JointLinear3 R (linRiemann g u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    funext i j a b
    simp only [linRiemann, (linRiemannUp_linear ..).add, Pi.add_apply, Matrix.add_apply]
    tensor_ring over ℚ
  · intro r h dh ddh
    funext i j a b
    simp only [linRiemann, (linRiemannUp_linear ..).smul, Pi.smul_apply, Matrix.smul_apply]
    tensor_ring over ℚ

lemma linRicci_linear : JointLinear3 R (linRicci u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    ext
    simp only [linRicci, (linRiemannUp_linear ..).add, contract, Matrix.of_apply, Pi.add_apply,
      Matrix.add_apply, Finset.sum_add_distrib]
  · intro r h dh ddh
    ext
    simp only [linRicci, (linRiemannUp_linear ..).smul, contract, Matrix.of_apply, Pi.smul_apply,
      Matrix.smul_apply, Finset.smul_sum]

lemma linScalar_linear : JointLinear3 R (linScalar u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    simp only [linScalar, (linRicci_linear ..).add, pair_add, (linInv_linear ..).map_add, add_pair]
    exact add_add_add_comm ..
  · intro r h dh ddh
    simp only [linScalar, (linRicci_linear ..).smul, pair_smul, (linInv_linear ..).map_smul,
      smul_pair, smul_eq_mul, mul_add]

lemma linEinstein_linear : JointLinear3 R (linEinstein Λ g u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    simp only [linEinstein, (linRicci_linear ..).add, smul_add, (linScalar_linear ..).add,
      mul_add, add_smul]
    rw [add_add_add_comm, add_sub_add_comm]
  · intro r h dh ddh
    simp only [linEinstein, (linRicci_linear ..).smul, (linScalar_linear ..).smul,
      smul_eq_mul, mul_left_comm half r, mul_smul r, smul_sub, smul_add]
    rw [smul_comm _ r]

lemma density_linear_vol : IsLinearMap R (fun μ => density Λ μ g u dg ddg) := by
  unfold density
  constructor
  · intro a b
    rw [mul_add, add_smul]
  · intro r a
    rw [smul_eq_mul, mul_left_comm, mul_smul]

lemma linDensity_linear : JointLinear3 R (linDensity Λ μ g u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    simp only [linDensity, (linEinstein_linear ..).add, (linRaise_linear ..).add, smul_add,
      (linVol_linear ..).map_add, (density_linear_vol ..).map_add]
    exact add_add_add_comm ..
  · intro r h dh ddh
    simp only [linDensity, (linEinstein_linear ..).smul, (linRaise_linear ..).smul,
      (linVol_linear ..).map_smul, (density_linear_vol ..).map_smul, smul_add]
    rw [smul_comm _ r]

lemma linLagr_linear : JointLinear3 R (linLagr Λ μ u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    simp only [linLagr, (linScalar_linear ..).add, lagr, (linVol_linear ..).map_add,
      mul_add, add_mul]
    exact add_add_add_comm ..
  · intro r h dh ddh
    simp only [linLagr, (linScalar_linear ..).smul, lagr, (linVol_linear ..).map_smul,
      smul_eq_mul, mul_left_comm _ r, mul_assoc, mul_add]

lemma linSchouten_linear : JointLinear3 R (linSchouten g u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    simp only [linSchouten, (linRicci_linear ..).add, smul_add, (linScalar_linear ..).add,
      mul_add, add_smul, add_sub_add_comm]
  · intro r h dh ddh
    simp only [linSchouten, (linRicci_linear ..).smul, (linScalar_linear ..).smul,
      smul_eq_mul, mul_left_comm _ r, mul_smul r, smul_comm _ r, smul_sub]

lemma linWeyl_linear : JointLinear3 R (linWeyl g u dg ddg) := by
  constructor
  · intro h dh ddh k dk ddk
    funext i j a b
    simp only [linWeyl, (linRiemann_linear ..).add, (linSchouten_linear ..).add,
      kul, Pi.sub_apply, Pi.add_apply, Matrix.add_apply]
    tensor_ring over ℚ
  · intro r h dh ddh
    funext i j a b
    simp only [linWeyl, (linRiemann_linear ..).smul, (linSchouten_linear ..).smul,
      kul, Pi.sub_apply, Pi.smul_apply, Matrix.smul_apply]
    tensor_ring over ℚ

end Curvature

section Differential

variable (u : Matrix ι ι R) (Γ : ι → ι → ι → R)

lemma nabla_linear : JointLinear2 R (nabla Γ) := by
  constructor
  · intro h dh k dk
    ext
    simp only [nabla, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    tensor_ring over ℚ
  · intro r h dh
    ext
    simp only [nabla, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply]
    tensor_ring over ℚ

lemma divCov_linear : JointLinear2 R (divCov u Γ) := by
  constructor
  · intro h dh k dk
    funext i
    simp only [divCov, (nabla_linear ..).add, Pi.add_apply, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib]
  · intro r h dh
    funext i
    simp only [divCov, (nabla_linear ..).smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm _ r, Finset.mul_sum]

lemma divDen_linear : JointLinear2 R (divDen Γ) := by
  constructor
  · intro h dh k dk
    funext i
    simp only [divDen, Pi.add_apply, Matrix.add_apply]
    tensor_ring over ℚ
  · intro r h dh
    funext i
    simp only [divDen, Pi.smul_apply, Matrix.smul_apply]
    tensor_ring over ℚ

end Differential

/-! ## Terms of second derivative order

Adding a tensor to the second derivative data adds precisely the linearization there.
And these top terms have simple formulas. This lets us calculate the symbol. -/

section SecondDerivative

variable (Λ μ : R) (g u : Matrix ι ι R)
  (dg : ι → Matrix ι ι R) (ddg ddh : ι → ι → Matrix ι ι R)

lemma linDChrist_dd :
    linDChrist u dg ddg 0 0 ddh = fun i => christ u (ddh i) := by
  funext i
  rw [linDChrist, Pi.zero_apply, (linRaise_linear ..).zero, neg_zero, linChrist,
    (linInv_linear ..).map_zero, (christ_linear_left ..).map_zero,
    (christ_linear ..).map_zero, (christ_linear_left ..).map_zero,
    add_zero, add_zero, add_zero]

lemma linRiemannUp_dd :
    linRiemannUp u dg ddg 0 0 ddh = curl (fun i => christ u (ddh i)) := by
  rw [linRiemannUp, linDChrist_dd, (linChrist_linear ..).zero]
  funext i j k l
  simp only [wedge, Pi.add_apply, Pi.zero_apply, zero_mul, mul_zero, sub_zero,
    Finset.sum_const_zero, add_zero]

lemma linRicci_dd :
    linRicci u dg ddg 0 0 ddh = contract (curl (fun i => christ u (ddh i))) := by
  rw [linRicci, linRiemannUp_dd]

lemma linScalar_dd :
    linScalar u dg ddg 0 0 ddh = pair u (linRicci u dg ddg 0 0 ddh) := by
  rw [linScalar, (linInv_linear ..).map_zero, zero_pair, add_zero]

lemma linEinstein_dd :
    linEinstein Λ g u dg ddg 0 0 ddh = rev g u (linRicci u dg ddg 0 0 ddh) := by
  rw [linEinstein, linScalar_dd, smul_zero, add_zero]; rfl

omit [Algebra ℚ R] in
lemma linRaise_zero (t s : Matrix ι ι R) :
    linRaise u 0 t s = raise u s := by
  rw [linRaise, (linInv_linear ..).map_zero, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, add_zero]

lemma linDensity_dd :
    linDensity Λ μ g u dg ddg 0 0 ddh =
      (2 * μ) • raise u (linEinstein Λ g u dg ddg 0 0 ddh) := by
  rw [linDensity, linRaise_zero, (linVol_linear ..).map_zero,
    (density_linear_vol ..).map_zero, add_zero]

lemma dChrist_dd_add :
    dChrist u dg (ddg + ddh) = dChrist u dg ddg + linDChrist u dg ddg 0 0 ddh := by
  rw [linDChrist_dd]
  funext i
  simp only [Pi.add_apply, dChrist, linChrist, (christ_linear ..).map_add]
  exact add_right_comm ..

lemma riemannUp_dd_add :
    riemannUp u dg (ddg + ddh) = riemannUp u dg ddg + linRiemannUp u dg ddg 0 0 ddh := by
  rw [riemannUp, dChrist_dd_add, linDChrist_dd, linRiemannUp_dd, riemannUp]
  funext i j k l
  simp only [Pi.add_apply, curl, add_sub_add_comm]
  exact add_right_comm ..

lemma ricci_dd_add :
    ricci u dg (ddg + ddh) = ricci u dg ddg + linRicci u dg ddg 0 0 ddh := by
  ext
  simp only [ricci, riemannUp_dd_add, linRicci, contract, Matrix.of_apply, Pi.add_apply,
    Matrix.add_apply, Finset.sum_add_distrib]

lemma scalar_dd_add :
    scalar u dg (ddg + ddh) = scalar u dg ddg + linScalar u dg ddg 0 0 ddh := by
  rw [scalar, ricci_dd_add, pair_add, linScalar_dd]; rfl

lemma einstein_dd_add :
    einstein Λ g u dg (ddg + ddh) =
      einstein Λ g u dg ddg + linEinstein Λ g u dg ddg 0 0 ddh := by
  rw [einstein, scalar_dd_add, ricci_dd_add, mul_add, ← sub_sub, sub_smul]
  rw [← add_sub_assoc, add_right_comm, add_sub_assoc,
    linEinstein, smul_zero, add_zero]
  rfl

lemma density_dd_add :
    density Λ μ g u dg (ddg + ddh) =
      density Λ μ g u dg ddg + linDensity Λ μ g u dg ddg 0 0 ddh := by
  rw [density, einstein_dd_add, raise_add, smul_add, linDensity_dd]; rfl

end SecondDerivative

/-! ## Symbol (F Sec. A2) -/

section Symbol

variable (u : Matrix ι ι R) (p : ι → R)

lemma gaugeSymbol_linear : IsLinearMap R (gaugeSymbol u p) := by
  constructor
  · intro h k
    rw [gaugeSymbol, Matrix.add_mulVec, pair_add, mul_add, add_smul, add_sub_add_comm]; rfl
  · intro r h
    rw [gaugeSymbol, Matrix.smul_mulVec, pair_smul, mul_left_comm, mul_smul, ← smul_sub]; rfl

omit [Fintype ι] [Algebra ℚ R] in
lemma sym_linear : IsLinearMap R (sym p) := by
  constructor
  · intro h k
    ext
    simp only [sym, Matrix.of_apply, Pi.add_apply, mul_add, add_mul, Matrix.add_apply]
    exact add_add_add_comm ..
  · intro r h
    ext
    simp only [sym, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm _ r, mul_assoc, mul_add]

lemma ricciSymbol_linear : IsLinearMap R (ricciSymbol u p) := by
  constructor
  · intro h k
    rw [ricciSymbol, smul_add, (gaugeSymbol_linear ..).map_add, (sym_linear ..).map_add,
      add_sub_add_comm]; rfl
  · intro r h
    rw [ricciSymbol, smul_comm, (gaugeSymbol_linear ..).map_smul, (sym_linear ..).map_smul,
      ← smul_sub]; rfl

end Symbol

lemma symbol_linear (g u : Matrix ι ι R) (p : ι → R) : IsLinearMap R (symbol g u p) := by
  constructor
  · intro h k
    rw [symbol, (ricciSymbol_linear ..).map_add, rev_add, raise_add]; rfl
  · intro r h
    rw [symbol, (ricciSymbol_linear ..).map_smul, rev_smul, raise_smul]; rfl

section Plane

variable (Λ μ : R) (g : Matrix ι ι R) {u : Matrix ι ι R} (hu : u.IsSymm)
  (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
  (p : ι → R) {h : Matrix ι ι R} (hh : h.IsSymm)
include hu hh

lemma linRicci_plane :
    linRicci u dg ddg 0 0 (plane p h) = (half : R) • ricciSymbol u p h := by
  rw [linRicci_dd]
  ext
  simp only [contract, curl, christ, plane, ricciSymbol, sym, gaugeSymbol, Matrix.mulVec,
    dotProduct, pair, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Pi.sub_apply,
    Pi.smul_apply, half]
  tensor_ring over ℚ [hu.apply, hh.apply]

lemma linEinstein_plane :
    linEinstein Λ g u dg ddg 0 0 (plane p h) =
      (half : R) • rev g u (ricciSymbol u p h) := by
  rw [linEinstein_dd, linRicci_plane hu dg ddg p hh, rev_smul]

lemma linDensity_plane :
    linDensity Λ μ g u dg ddg 0 0 (plane p h) = μ • symbol g u p h := by
  rw [linDensity_dd, linEinstein_plane Λ g hu dg ddg p hh, raise_smul, smul_smul,
    mul_comm 2, mul_assoc, two_mul_half, mul_one]; rfl

end Plane

/-! ## Raising, lowering and traces -/

variable [DecidableEq ι]

namespace IsMetric

variable {g : Matrix ι ι R} (hg : IsMetric g)
include hg

section Inverse
omit [Algebra ℚ R]

lemma mul_inv : g * g⁻¹ = 1 := g.mul_nonsing_inv hg.isUnit_det

lemma inv_mul : g⁻¹ * g = 1 := g.nonsing_inv_mul hg.isUnit_det

lemma inv_inv : g⁻¹⁻¹ = g := g.nonsing_inv_nonsing_inv hg.isUnit_det

lemma inv : IsMetric g⁻¹ :=
  ⟨hg.inv_isSymm, Matrix.isUnit_det_of_left_inverse hg.mul_inv⟩

-- Entrywise versions suitable as tensor_ring reductions

lemma mul_inv' (i j : ι) : ∑ k, g i k * g⁻¹ k j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, hg.mul_inv, Matrix.one_apply]

lemma inv_mul' (i j : ι) : ∑ k, g⁻¹ i k * g k j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, hg.inv_mul, Matrix.one_apply]

lemma pair_inv_self : pair g⁻¹ g = Fintype.card ι := by
  rw [hg.pair_inv, hg.inv_mul, Matrix.trace_one]

lemma raise_lower (h : Matrix ι ι R) : raise g⁻¹ (raise g h) = h := by
  rw [raise, raise, ← mul_assoc, ← mul_assoc, hg.inv_mul, one_mul, mul_assoc, hg.mul_inv,
    mul_one]

lemma lower_raise (h : Matrix ι ι R) : raise g (raise g⁻¹ h) = h := by
  have e := hg.inv.raise_lower h
  rwa [hg.inv_inv] at e

lemma raise_self : raise g⁻¹ g = g⁻¹ := by rw [raise, hg.inv_mul, one_mul]

lemma lower_inv : raise g g⁻¹ = g := by rw [raise, hg.mul_inv, one_mul]

lemma raise_injective : Function.Injective (raise g⁻¹) :=
  Function.LeftInverse.injective hg.lower_raise

lemma lower_injective : Function.Injective (raise g) :=
  Function.LeftInverse.injective hg.raise_lower

lemma raise_zero_iff (h : Matrix ι ι R) : raise g⁻¹ h = 0 ↔ h = 0 := by
  simpa only [raise_zero] using hg.raise_injective.eq_iff (a := h) (b := 0)

lemma pair_raise_self (h : Matrix ι ι R) : pair g (raise g⁻¹ h) = pair g⁻¹ h := by
  rw [pair_raise hg.inv_isSymm, hg.raise_self]

lemma pair_linInv_self (h : Matrix ι ι R) :
    pair (linInv g⁻¹ h) g = -pair g⁻¹ h := by
  rw [linInv, neg_pair, pair_comm, hg.pair_raise_self]

end Inverse

lemma rev_raise (h : Matrix ι ι R) :
    rev g⁻¹ g (raise g⁻¹ h) = raise g⁻¹ (rev g g⁻¹ h) := by
  rw [rev, hg.pair_raise_self, rev, raise_sub, raise_smul, hg.raise_self]

lemma gaugeSymbol_rev (p : ι → R) (h : Matrix ι ι R) :
    gaugeSymbol g⁻¹ p h = rev g g⁻¹ h *ᵥ (g⁻¹ *ᵥ p) := by
  rw [rev, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec _ g, hg.mul_inv,
    Matrix.one_mulVec]
  rfl

lemma density_zero_iff (Λ : R) {μ : R} (hμ : IsUnit μ)
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R) :
    density Λ μ g g⁻¹ dg ddg = 0 ↔ einstein Λ g g⁻¹ dg ddg = 0 := by
  rw [density, (isUnit_two.mul hμ).smul_eq_zero, hg.raise_zero_iff]

section Four

variable (hd : Fintype.card ι = 4)
include hd

lemma pair_rev (h : Matrix ι ι R) : pair g⁻¹ (rev g g⁻¹ h) = -pair g⁻¹ h := by
  rw [rev, pair_sub, pair_smul, hg.pair_inv_self, hd, Nat.cast_ofNat]
  unfold half
  tensor_ring over ℚ

lemma rev_rev (h : Matrix ι ι R) : rev g g⁻¹ (rev g g⁻¹ h) = h := by
  rw [rev, hg.pair_rev hd, rev, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma rev_self : rev g g⁻¹ g = -g := by
  rw [rev, hg.pair_inv_self, hd, Nat.cast_ofNat]
  ext
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, half]
  tensor_ring over ℚ

lemma rev_injective : Function.Injective (rev g g⁻¹) :=
  Function.LeftInverse.injective (hg.rev_rev hd)

lemma rev_zero_iff (h : Matrix ι ι R) : rev g g⁻¹ h = 0 ↔ h = 0 := by
  simpa only [rev_zero] using (hg.rev_injective hd).eq_iff (a := h) (b := 0)

variable (Λ : R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)

lemma einstein_eq :
    einstein Λ g g⁻¹ dg ddg = rev g g⁻¹ (ricci g⁻¹ dg ddg - Λ • g) := by
  rw [rev_sub, rev_smul, hg.rev_self hd, smul_neg, sub_neg_eq_add,
    rev, sub_add, ← sub_smul, sub_eq_add_neg, ← neg_smul, neg_sub]
  rfl

lemma rev_einstein :
    rev g g⁻¹ (einstein Λ g g⁻¹ dg ddg) = ricci g⁻¹ dg ddg - Λ • g := by
  rw [hg.einstein_eq hd, hg.rev_rev hd]

lemma einstein_zero_iff :
    einstein Λ g g⁻¹ dg ddg = 0 ↔ ricci g⁻¹ dg ddg = Λ • g := by
  rw [hg.einstein_eq hd, hg.rev_zero_iff hd, sub_eq_zero]

lemma linEinstein_eq (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R) :
    linEinstein Λ g g⁻¹ dg ddg h dh ddh =
      rev g g⁻¹ (linRicci g⁻¹ dg ddg h dh ddh - Λ • h) -
        (half * pair (linInv g⁻¹ h) (ricci g⁻¹ dg ddg - Λ • g)) • g -
        (half * pair g⁻¹ (ricci g⁻¹ dg ddg - Λ • g)) • h := by
  ext
  simp only [linEinstein, scalar, linScalar, rev, pair_sub, pair_smul, hg.pair_linInv_self,
    hg.pair_inv_self, hd, Nat.cast_ofNat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    half]
  tensor_ring over ℚ

end Four

section Vacuum

variable (hd : Fintype.card ι = 4)
  {Λ : R} {dg : ι → Matrix ι ι R} {ddg : ι → ι → Matrix ι ι R}
  (hv : ricci g⁻¹ dg ddg = Λ • g)
include hd hv

lemma linEinstein_vac (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R) :
    linEinstein Λ g g⁻¹ dg ddg h dh ddh =
      rev g g⁻¹ (linRicci g⁻¹ dg ddg h dh ddh - Λ • h) := by
  rw [hg.linEinstein_eq hd, hv, sub_self, pair_zero, pair_zero, mul_zero, zero_smul, zero_smul,
    sub_zero, sub_zero]

lemma linDensity_vac (μ : R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R)
    (ddh : ι → ι → Matrix ι ι R) :
    linDensity Λ μ g g⁻¹ dg ddg h dh ddh =
      (2 * μ) • raise g⁻¹ (rev g g⁻¹ (linRicci g⁻¹ dg ddg h dh ddh - Λ • h)) := by
  rw [linDensity, linRaise, density, hg.linEinstein_vac hd hv,
    (hg.einstein_zero_iff hd ..).mpr hv, mul_zero, zero_mul, add_zero, mul_zero, zero_mul,
    add_zero, raise_zero, smul_zero, add_zero]

end Vacuum

end IsMetric

/-! ## Scaling

Allow independent rescaling of the metric and its inverse (parameters $a$ and
$b=a^{-1}$), the differentiation scale ($c$), and the volume ($r$).
-/

section Scale

variable {a b : R} (hab : a * b = 1)

omit [Algebra ℚ R] in
lemma IsMetric.smul (ha : IsUnit a) {g : Matrix ι ι R} (hg : IsMetric g) :
    IsMetric (a • g) := by
  refine ⟨hg.isSymm.smul a, ?_⟩
  rw [Matrix.det_smul]
  exact (ha.pow _).mul hg.isUnit_det

include hab

omit [Algebra ℚ R] in
lemma smul_inv_eq {g : Matrix ι ι R} (hg : IsUnit g.det) :
    (a • g)⁻¹ = b • g⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hab, one_smul, g.mul_nonsing_inv hg]

omit [DecidableEq ι]

variable (c r Λ μ : R) (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
  (ddg : ι → ι → Matrix ι ι R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R)
  (ddh : ι → ι → Matrix ι ι R)

omit [Algebra ℚ R] in
lemma linInv_rescale : linInv (b • u) (a • h) = b • linInv u h := by
  simp only [linInv, raise]
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul b, smul_smul a b, hab, one_smul, smul_neg]

lemma linVol_rescale : linVol (r * μ) (b • u) (a • h) = r * linVol μ u h := by
  rw [linVol, pair_smul, smul_pair, ← mul_assoc a, hab, one_mul, mul_left_comm, mul_assoc r]
  rfl

lemma christ_rescale : christ (b • u) ((a * c) • dg) = c • christ u dg := by
  rw [(christ_linear_left ..).map_smul, (christ_linear ..).map_smul, smul_smul,
    ← mul_assoc, mul_comm b a, hab, one_mul]

lemma linChrist_rescale :
    linChrist (b • u) ((a * c) • dg) (a • h) ((a * c) • dh) = c • linChrist u dg h dh := by
  rw [linChrist, christ_rescale hab, linInv_rescale hab, christ_rescale hab, ← smul_add]
  rfl

lemma dChrist_rescale :
    dChrist (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) = c ^ 2 • dChrist u dg ddg := by
  funext i
  simp only [Pi.smul_apply, dChrist]
  rw [show a * c ^ 2 = c * (a * c) from by tensor_ring over ℚ, mul_smul c,
    show (a * c) • dg i = c • (a • dg i) by rw [smul_smul, mul_comm],
    (linChrist_linear ..).smul, linChrist_rescale hab, smul_smul, sq]

lemma riemannUp_rescale :
    riemannUp (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) = c ^ 2 • riemannUp u dg ddg := by
  funext i j k l
  simp only [riemannUp, dChrist_rescale hab, christ_rescale hab, Pi.add_apply,
    curl, wedge, Pi.smul_apply]
  tensor_ring over ℚ

lemma riemann_rescale :
    riemann (a • g) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) =
      (a * c ^ 2) • riemann g u dg ddg := by
  funext i j k l
  simp only [riemann, riemannUp_rescale hab, Pi.smul_apply, Matrix.smul_apply]
  tensor_ring over ℚ

lemma ricci_rescale :
    ricci (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) = c ^ 2 • ricci u dg ddg := by
  ext
  simp only [ricci, riemannUp_rescale hab, contract, Matrix.of_apply, Pi.smul_apply,
    Matrix.smul_apply, Finset.smul_sum]

lemma scalar_rescale :
    scalar (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) = b * c ^ 2 * scalar u dg ddg := by
  rw [scalar, ricci_rescale hab, smul_pair, pair_smul, ← mul_assoc]; rfl

lemma einstein_rescale :
    einstein (b * c ^ 2 * Λ) (a • g) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) =
      c ^ 2 • einstein Λ g u dg ddg := by
  ext
  simp only [einstein, scalar_rescale hab, ricci_rescale hab, Matrix.add_apply, Matrix.smul_apply]
  tensor_ring over ℚ [hab]

lemma density_rescale :
    density (b * c ^ 2 * Λ) (r * μ) (a • g) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) =
      (r * b ^ 2 * c ^ 2) • density Λ μ g u dg ddg := by
  simp only [density, einstein_rescale hab, raise, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  tensor_ring over ℚ

lemma lagr_rescale :
    lagr (b * c ^ 2 * Λ) (r * μ) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) =
      r * b * c ^ 2 * lagr Λ μ u dg ddg := by
  rw [lagr, lagr, scalar_rescale hab]
  tensor_ring over ℚ

lemma schouten_rescale :
    schouten (a • g) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) =
      c ^ 2 • schouten g u dg ddg := by
  ext
  simp only [schouten, scalar_rescale hab, ricci_rescale hab, Matrix.sub_apply, Matrix.smul_apply]
  tensor_ring over ℚ [hab]

lemma weyl_rescale :
    weyl (a • g) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg) =
      (a * c ^ 2) • weyl g u dg ddg := by
  funext i j k l
  simp only [weyl, riemann_rescale hab, schouten_rescale hab, Pi.sub_apply, Pi.smul_apply,
    kul, Matrix.smul_apply]
  tensor_ring over ℚ

lemma boundary_rescale :
    boundary (r * μ) (b • u) ((a * c) • dg) (a • h) ((a * c) • dh) =
      (r * b * c) • boundary μ u dg h dh := by
  funext i
  simp only [boundary, linChrist_rescale hab, Pi.smul_apply, Matrix.smul_apply]
  tensor_ring over ℚ

section

omit hab [Algebra ℚ R] [Fintype ι]

lemma duo_pow (x : R) (n : ℕ) : duo x 0 ^ n = duo (x ^ n) 0 := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, ih, duo_mul, mul_zero, zero_mul, add_zero]

lemma duo_smul_d (x : R) :
    duo x 0 • (fun i => duoM (dg i) (dh i)) = fun i => duoM ((x • dg) i) ((x • dh) i) := by
  funext i
  simp only [Pi.smul_apply, duoM_smul, zero_smul, add_zero]

lemma duo_smul_dd (x : R) :
    duo x 0 • (fun i j => duoM (ddg i j) (ddh i j)) =
      fun i j => duoM ((x • ddg) i j) ((x • ddh) i j) := by
  funext i j
  simp only [Pi.smul_apply, duoM_smul, zero_smul, add_zero]

end

omit [Algebra ℚ R] [Fintype ι] in
lemma duo_mul_eq_one : duo a 0 * duo b 0 = 1 := by
  rw [duo_mul, hab, mul_zero, zero_mul, add_zero]; rfl

lemma linDensity_rescale :
    linDensity (b * c ^ 2 * Λ) (r * μ) (a • g) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg)
      (a • h) ((a * c) • dh) ((a * c ^ 2) • ddh) =
      (r * b ^ 2 * c ^ 2) • linDensity Λ μ g u dg ddg h dh ddh := by
  have e := density_rescale (duo_mul_eq_one hab) (duo c 0) (duo r 0)
    (duo Λ 0) (duo μ (linVol μ u h)) (duoM g h) (duoM u (linInv u h))
    (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j))
  simp only [duo_pow, duo_mul, zero_mul, add_zero, mul_zero, duoM_smul, zero_smul,
    duo_smul_d, duo_smul_dd, ← linInv_rescale hab, ← linVol_rescale hab, density_duo] at e
  exact congrArg (Matrix.map · TrivSqZeroExt.snd) e

lemma linRicci_rescale :
    linRicci (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg)
      (a • h) ((a * c) • dh) ((a * c ^ 2) • ddh) =
      c ^ 2 • linRicci u dg ddg h dh ddh := by
  have e := ricci_rescale (duo_mul_eq_one hab) (duo c 0) (duoM u (linInv u h))
    (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j))
  simp only [duo_pow, duo_mul, zero_mul, add_zero, mul_zero, duoM_smul, zero_smul,
    duo_smul_d, duo_smul_dd, ← linInv_rescale hab, ricci_duo] at e
  exact congrArg (Matrix.map · TrivSqZeroExt.snd) e

lemma linEinstein_rescale :
    linEinstein (b * c ^ 2 * Λ) (a • g) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg)
      (a • h) ((a * c) • dh) ((a * c ^ 2) • ddh) =
      c ^ 2 • linEinstein Λ g u dg ddg h dh ddh := by
  have e := einstein_rescale (duo_mul_eq_one hab) (duo c 0)
    (duo Λ 0) (duoM g h) (duoM u (linInv u h))
    (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j))
  simp only [duo_pow, duo_mul, zero_mul, add_zero, mul_zero, duoM_smul, zero_smul,
    duo_smul_d, duo_smul_dd, ← linInv_rescale hab, einstein_duo] at e
  exact congrArg (Matrix.map · TrivSqZeroExt.snd) e

end Scale

/-! ## Linearity over the constants -/

namespace CoordD

section

omit [Fintype ι] [DecidableEq ι]

/-- Linearity over the subring of `D`-constants. -/
structure ConstLinear (D : CoordD ι R) {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (f : A → B) : Prop where
  add (a b : A) : f (a + b) = f a + f b
  smul {r} (hr : D.IsConst r) (a : A) : f (r • a) = r • f a

namespace ConstLinear

variable {D : CoordD ι R} {A B : Type} [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B] {f : A → B}

lemma zero (hf : D.ConstLinear f) : f 0 = 0 :=
  (add_left_cancel (a := f 0) <| by rw [← hf.add, zero_add, add_zero])

def toAddMonoidHom (hf : D.ConstLinear f) : A →+ B :=
  ⟨⟨f, hf.zero⟩, hf.add⟩

lemma neg (hf : D.ConstLinear f) (a : A) : f (-a) = -f a :=
  map_neg hf.toAddMonoidHom a

lemma sub (hf : D.ConstLinear f) (a b : A) : f (a - b) = f a - f b :=
  map_sub hf.toAddMonoidHom a b

lemma sum (hf : D.ConstLinear f) {σ : Type*} (s : Finset σ) (a : σ → A) :
    f (∑ i ∈ s, a i) = ∑ i ∈ s, f (a i) :=
  map_sum hf.toAddMonoidHom a s

end ConstLinear

variable (D : CoordD ι R)

lemma dm_smul (r : R) (g : Matrix ι ι R) (i : ι) :
    D.dm (r • g) i = D i r • g + r • D.dm g i := by
  ext j k
  simp only [dm_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz]
  rw [add_comm, mul_comm _ (D i r)]

lemma dm_linear : D.ConstLinear D.dm where
  add g h := by ext i j k; exact map_add (D i) (g j k) (h j k)
  smul hr g := by
    funext i
    rw [Pi.smul_apply, dm_smul, hr, zero_smul, zero_add]

lemma ddm_linear : D.ConstLinear D.ddm where
  add g h := by
    funext i j
    simp only [ddm, D.dm_linear.add, Pi.add_apply]
  smul hr g := by
    funext i j
    simp only [ddm, D.dm_linear.smul hr, Pi.smul_apply]

lemma dv_smul (r : R) (X : ι → R) (i : ι) :
    D.dv (r • X) i = D i r • X + r • D.dv X i := by
  funext j
  simp only [dv_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
  rw [add_comm, mul_comm _ (D i r)]

lemma dv_linear : D.ConstLinear D.dv where
  add v w := by funext i j; exact map_add (D i) (v j) (w j)
  smul hr g := by
    funext i
    rw [Pi.smul_apply, dv_smul, hr, zero_smul, zero_add]

variable {A : Type} [AddCommGroup A] [Module R A]

lemma linear_dm {f : Matrix ι ι R → (ι → Matrix ι ι R) → A} (hf : JointLinear2 R f) :
    D.ConstLinear (fun h => f h (D.dm h)) where
  add h k := by rw [D.dm_linear.add, hf.add]
  smul hr h := by rw [D.dm_linear.smul hr, hf.smul]

lemma linear_ddm {f : Matrix ι ι R → (ι → Matrix ι ι R) → (ι → ι → Matrix ι ι R) → A}
    (hf : JointLinear3 R f) :
    D.ConstLinear (fun h => f h (D.dm h) (D.ddm h)) where
  add h k := by rw [D.dm_linear.add, D.ddm_linear.add, hf.add]
  smul hr h := by rw [D.dm_linear.smul hr, D.ddm_linear.smul hr, hf.smul]

end

variable (D : CoordD ι R) (Λ μ : R) (g : Matrix ι ι R)

lemma linChrist_linear : D.ConstLinear (D.linChrist g) :=
  D.linear_dm (EE.linChrist_linear g⁻¹ (D.dm g))

lemma boundary_linear : D.ConstLinear (D.boundary μ g) :=
  D.linear_dm (EE.boundary_linear μ g⁻¹ (D.dm g))

lemma linDChrist_linear : D.ConstLinear (D.linDChrist g) :=
  D.linear_ddm (EE.linDChrist_linear g⁻¹ (D.dm g) (D.ddm g))

lemma linRiemannUp_linear : D.ConstLinear (D.linRiemannUp g) :=
  D.linear_ddm (EE.linRiemannUp_linear g⁻¹ (D.dm g) (D.ddm g))

lemma linRiemann_linear : D.ConstLinear (D.linRiemann g) :=
  D.linear_ddm (EE.linRiemann_linear g g⁻¹ (D.dm g) (D.ddm g))

lemma linRicci_linear : D.ConstLinear (D.linRicci g) :=
  D.linear_ddm (EE.linRicci_linear g⁻¹ (D.dm g) (D.ddm g))

lemma linScalar_linear : D.ConstLinear (D.linScalar g) :=
  D.linear_ddm (EE.linScalar_linear g⁻¹ (D.dm g) (D.ddm g))

lemma linSchouten_linear : D.ConstLinear (D.linSchouten g) :=
  D.linear_ddm (EE.linSchouten_linear g g⁻¹ (D.dm g) (D.ddm g))

lemma linWeyl_linear : D.ConstLinear (D.linWeyl g) :=
  D.linear_ddm (EE.linWeyl_linear g g⁻¹ (D.dm g) (D.ddm g))

lemma linEinstein_linear : D.ConstLinear (D.linEinstein Λ g) :=
  D.linear_ddm (EE.linEinstein_linear Λ g g⁻¹ (D.dm g) (D.ddm g))

lemma linDensity_linear : D.ConstLinear (D.linDensity Λ μ g) :=
  D.linear_ddm (EE.linDensity_linear Λ μ g g⁻¹ (D.dm g) (D.ddm g))

lemma linLagr_linear : D.ConstLinear (D.linLagr Λ μ g) :=
  D.linear_ddm (EE.linLagr_linear Λ μ g⁻¹ (D.dm g) (D.ddm g))

lemma nabla_linear : D.ConstLinear (D.nabla g) :=
  D.linear_dm (EE.nabla_linear (D.christ g))

lemma divCov_linear : D.ConstLinear (D.divCov g) :=
  D.linear_dm (EE.divCov_linear g⁻¹ (D.christ g))

lemma divDen_linear : D.ConstLinear (D.divDen g) :=
  D.linear_dm (EE.divDen_linear (D.christ g))

end CoordD

/-! ## Curvature symmetries

We give the argument also without assuming that $u$ is inverse to $g$.
The fully lowered expression (`riemannLow`) is still available: raising one index
gives the usual curvature polynomial, and we see the symmetries.
-/

/-- Christoffel symbol of the first kind. -/
def christLow (dg : ι → Matrix ι ι R) (i j k : ι) : R :=
  half * (dg j k i + dg k j i - dg i j k)

/-- Lowered curvature, using only $u$ and the derivatives of $g$. -/
def riemannLow (u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (ddg : ι → ι → Matrix ι ι R) (i j k l : ι) : R :=
  half * (ddg k j i l - ddg k i j l - ddg l j i k + ddg l i j k) +
    ∑ a, (christLow dg a l i * christ u dg a k j -
      christLow dg a k i * christ u dg a l j)

section Christ

omit [DecidableEq ι]

lemma christ_eq (u : Matrix ι ι R) (dg : ι → Matrix ι ι R) (i j k : ι) :
    christ u dg i j k = ∑ a, u i a * christLow dg a j k := by
  simp only [christ, christLow, Finset.mul_sum, mul_left_comm _ half]

variable (u : Matrix ι ι R) {dg : ι → Matrix ι ι R} (hs : ∀ i, (dg i).IsSymm)
include hs

omit [Fintype ι] in
lemma christLow_symm (i j k : ι) : christLow dg i j k = christLow dg i k j := by
  rw [christLow, christLow, add_comm, (hs i).apply j k]

omit [Fintype ι] in
lemma eq_christLow_add (i j k : ι) :
    dg i j k = christLow dg k i j + christLow dg j i k := by
  unfold christLow half
  tensor_ring over ℚ [fun i => (hs i).apply]

lemma christ_symm (i j k : ι) : christ u dg i j k = christ u dg i k j := by
  rw [christ_eq, christ_eq]
  simp_rw [christLow_symm hs _ j k]

lemma linChrist_symm (h : Matrix ι ι R) {dh : ι → Matrix ι ι R} (ht : ∀ i, (dh i).IsSymm)
    (i j k : ι) : linChrist u dg h dh i j k = linChrist u dg h dh i k j := by
  simp only [linChrist, Pi.add_apply]
  rw [christ_symm u ht, christ_symm _ hs]

end Christ

omit [DecidableEq ι] in
lemma christ_trace {u : Matrix ι ι R} (hu : u.IsSymm)
    (dg : ι → Matrix ι ι R) (i : ι) :
    ∑ a, christ u dg a i a = half * pair u (dg i) := by
  unfold christ pair
  tensor_ring over ℚ [hu.apply]

namespace IsMetric

variable {g : Matrix ι ι R} (hg : IsMetric g)
include hg

lemma christLow_eq (dg : ι → Matrix ι ι R) (i j k : ι) :
    christLow dg i j k = ∑ a, g i a * christ g⁻¹ dg a j k := by
  simp only [christ_eq]
  tensor_ring over ℚ [hg.mul_inv']

lemma eq_sum_christ {dg : ι → Matrix ι ι R} (hs : ∀ i, (dg i).IsSymm) (i j k : ι) :
    dg i j k = ∑ a, (christ g⁻¹ dg a i j * g a k + christ g⁻¹ dg a i k * g j a) := by
  rw [eq_christLow_add hs, hg.christLow_eq, hg.christLow_eq]
  tensor_ring over ℚ [hg.isSymm.apply]

lemma nabla_self {dg : ι → Matrix ι ι R} (hs : ∀ i, (dg i).IsSymm) :
    nabla (christ g⁻¹ dg) g dg = 0 := by
  ext i j k
  exact sub_eq_zero.mpr (hg.eq_sum_christ hs i j k)

lemma christ_eq_of {dg : ι → Matrix ι ι R} {Γ : ι → ι → ι → R}
    (hs : ∀ i j k, Γ i j k = Γ i k j)
    (hm : ∀ i j k, dg i j k = ∑ a, (Γ a i j * g a k + Γ a i k * g j a)) :
    christ g⁻¹ dg = Γ := by
  ext i j k
  simp only [christ, hm, half]
  tensor_ring over ℚ [hs, hg.isSymm.apply, hg.mul_inv', hg.inv_isSymm.apply]

end IsMetric

namespace IsSymmJet

omit [DecidableEq ι]

variable {g : Matrix ι ι R} {dg : ι → Matrix ι ι R} {ddg : ι → ι → Matrix ι ι R}
  (hg : IsSymmJet g dg ddg)
include hg

omit [Fintype ι] [Algebra ℚ R] [CommRing R] in
lemma comm_apply (i j k l : ι) : ddg i j k l = ddg j i k l := by rw [hg.comm]

lemma riemannUp_eq (u : Matrix ι ι R) (i j k l : ι) :
    riemannUp u dg ddg i j k l = ∑ a, u i a * riemannLow u dg ddg a j k l := by
  have e (a b c d : ι) : christLow (ddg a) b c d =
      half * (ddg a c d b + ddg a d c b - ddg a b c d) := rfl
  simp only [riemannUp, Pi.add_apply, curl, dChrist, linChrist, wedge, riemannLow,
    christ_eq, linInv, raise, Matrix.neg_apply, Matrix.mul_apply, eq_christLow_add hg.d_symm, e]
  tensor_ring over ℚ [hg.comm_apply, fun i j => (hg.dd_symm i j).apply]

variable {u : Matrix ι ι R} (hu : u.IsSymm)
include hu

lemma riemannLow_isCurv : IsCurv (riemannLow u dg ddg) := by
  constructor <;> intros <;>
    simp only [riemannLow, christ_eq] <;>
    tensor_ring over ℚ [hg.comm_apply, fun i j => (hg.dd_symm i j).apply,
      christLow_symm hg.d_symm, hu.apply]

lemma ricci_isSymm : (ricci u dg ddg).IsSymm := by
  ext
  simp only [Matrix.transpose_apply, ricci, contract, Matrix.of_apply, hg.riemannUp_eq]
  tensor_ring over ℚ [(hg.riemannLow_isCurv hu).swap, hu.apply]

lemma einstein_isSymm (Λ : R) : (einstein Λ g u dg ddg).IsSymm :=
  (hg.ricci_isSymm hu).add (hg.isSymm.smul _)

lemma density_isSymm (Λ μ : R) : (density Λ μ g u dg ddg).IsSymm :=
  (raise_isSymm hu (hg.einstein_isSymm hu Λ)).smul _

end IsSymmJet

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ R] in
lemma IsCurv.sub {W W' : ι → ι → ι → ι → R} (hW : IsCurv W) (hW' : IsCurv W') :
    IsCurv (W - W') := by
  constructor <;> intros <;> simp only [Pi.sub_apply]
  · rw [hW.skew_left, hW'.skew_left, neg_sub_neg, neg_sub]
  · rw [hW.skew_right, hW'.skew_right, neg_sub_neg, neg_sub]
  · rw [hW.swap, hW'.swap]
  · rw [sub_add_sub_comm, sub_add_sub_comm, hW.cyclic, hW'.cyclic, sub_self]

omit [Fintype ι] [DecidableEq ι] in
lemma kul_isCurv {g h : Matrix ι ι R} (hg : g.IsSymm) (hh : h.IsSymm) :
    IsCurv (kul g h) := by
  constructor <;> intros <;> unfold kul <;> tensor_ring over ℚ [hg.apply, hh.apply]

lemma IsMetric.contract_kul {g : Matrix ι ι R} (hg : IsMetric g)
    (h : Matrix ι ι R) (j l : ι) :
    ∑ a, ∑ b, g⁻¹ a b * kul g h a j b l =
      ((Fintype.card ι : R) - 2) * h j l + pair g⁻¹ h * g j l := by
  unfold kul pair
  tensor_ring over ℚ [hg.isSymm.apply, hg.inv_isSymm.apply, hg.mul_inv']

lemma IsMetric.raise_riemann {g : Matrix ι ι R} (hg : IsMetric g)
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R) (i j k l : ι) :
    ∑ a, g⁻¹ i a * riemann g g⁻¹ dg ddg a j k l = riemannUp g⁻¹ dg ddg i j k l := by
  unfold riemann
  tensor_ring over ℚ [hg.inv_mul']

lemma IsMetric.contract_riemann {g : Matrix ι ι R} (hg : IsMetric g)
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R) (j l : ι) :
    ∑ a, ∑ b, g⁻¹ a b * riemann g g⁻¹ dg ddg a j b l = ricci g⁻¹ dg ddg j l := by
  simp only [ricci, contract, Matrix.of_apply, ← hg.raise_riemann]
  tensor_ring over ℚ [hg.inv_isSymm.apply]

lemma IsMetric.weyl_trace {g : Matrix ι ι R} (hg : IsMetric g) (hd : Fintype.card ι = 4)
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R) (j l : ι) :
    ∑ a, ∑ b, g⁻¹ a b * weyl g g⁻¹ dg ddg a j b l = 0 := by
  simp only [weyl, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hg.contract_riemann,
    hg.contract_kul]
  simp only [schouten, scalar, pair_sub, pair_smul, hg.pair_inv_self, hd, Nat.cast_ofNat,
    Matrix.sub_apply, Matrix.smul_apply, half]
  tensor_ring over ℚ

namespace IsMetricJet

variable {g : Matrix ι ι R} {dg : ι → Matrix ι ι R} {ddg : ι → ι → Matrix ι ι R}
  (hg : IsMetricJet g dg ddg)
include hg

lemma riemann_eq : riemann g g⁻¹ dg ddg = riemannLow g⁻¹ dg ddg := by
  funext i j k l
  simp only [riemann, hg.toIsSymmJet.riemannUp_eq]
  tensor_ring over ℚ [hg.isMetric.mul_inv']

lemma riemann_formula (i j k l : ι) :
    riemann g g⁻¹ dg ddg i j k l =
      half * (ddg k j i l - ddg k i j l - ddg l j i k + ddg l i j k) +
      ∑ a, ∑ b, g a b *
        (christ g⁻¹ dg a i l * christ g⁻¹ dg b j k -
          christ g⁻¹ dg a i k * christ g⁻¹ dg b j l) := by
  simp only [hg.riemann_eq, riemannLow, hg.isMetric.christLow_eq]
  tensor_ring over ℚ [hg.isSymm.apply, christ_symm g⁻¹ hg.d_symm]

lemma riemann_isCurv : IsCurv (riemann g g⁻¹ dg ddg) := by
  rw [hg.riemann_eq]
  exact hg.toIsSymmJet.riemannLow_isCurv hg.isMetric.inv_isSymm

lemma weyl_isCurv : IsCurv (weyl g g⁻¹ dg ddg) :=
  hg.riemann_isCurv.sub (kul_isCurv hg.isSymm
    (((hg.toIsSymmJet.ricci_isSymm hg.isMetric.inv_isSymm).smul _).sub (hg.isSymm.smul _)))

end IsMetricJet

/-! ## Linearized symmetries -/

section Dual

omit [DecidableEq ι]

variable (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
  (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R)

lemma riemann_duo :
    riemann (duoM g h) (duoM u (linInv u h))
      (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) =
      fun i j k l => duo (riemann g u dg ddg i j k l)
        (linRiemann g u dg ddg h dh ddh i j k l) := by
  funext i j k l
  simp only [riemann, riemannUp_duo, duoM_apply, duo_mul, sum_duo, linRiemann]

lemma schouten_duo :
    schouten (duoM g h) (duoM u (linInv u h))
      (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) =
      duoM (schouten g u dg ddg) (linSchouten g u dg ddg h dh ddh) := by
  have e : algebraMap ℚ (DualNumber R) 12⁻¹ = duo (algebraMap ℚ R 12⁻¹) 0 := rfl
  rw [schouten, ricci_duo, scalar_duo, e, half_duo, duo_mul, zero_mul, add_zero, duoM_smul,
    zero_smul, add_zero, duoM_smul, duoM_sub, add_comm (_ • h), ← sub_sub]
  rfl

omit [Fintype ι] [Algebra ℚ R] in
lemma kul_duo (t s : Matrix ι ι R) :
    kul (duoM g h) (duoM t s) =
      fun i j k l => duo (kul g t i j k l) (kul g s i j k l + kul h t i j k l) := by
  funext i j k l
  simp only [kul, duoM_apply, duo_mul, duo_sub, duo_add, add_sub_add_comm]
  rw [add_add_add_comm (_ - _)]

lemma weyl_duo :
    weyl (duoM g h) (duoM u (linInv u h))
      (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) =
      fun i j k l => duo (weyl g u dg ddg i j k l)
        (linWeyl g u dg ddg h dh ddh i j k l) := by
  funext i j k l
  simp only [weyl, riemann_duo, schouten_duo, kul_duo, linWeyl, Pi.sub_apply, duo_sub, sub_sub]

end Dual

variable {g u h : Matrix ι ι R} {dg dh : ι → Matrix ι ι R} {ddg ddh : ι → ι → Matrix ι ι R}

namespace IsSymmJet

omit [DecidableEq ι]

variable (hg : IsSymmJet g dg ddg)
include hg

omit [Fintype ι] [CommRing R] [Algebra ℚ R] in
lemma duo (hh : IsSymmJet h dh ddh) :
    IsSymmJet (duoM g h) (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) :=
  ⟨duoM_isSymm hg.isSymm hh.isSymm, fun i => duoM_isSymm (hg.d_symm i) (hh.d_symm i),
    fun i j => duoM_isSymm (hg.dd_symm i j) (hh.dd_symm i j),
    fun i j => congrArg₂ duoM (hg.comm i j) (hh.comm i j)⟩

variable (hu : u.IsSymm) (hh : IsSymmJet h dh ddh)
include hu hh

lemma linRicci_isSymm : (linRicci u dg ddg h dh ddh).IsSymm := by
  have hul : (linInv u h).IsSymm := (raise_isSymm hu hh.isSymm).neg
  have H := (hg.duo hh).ricci_isSymm (duoM_isSymm hu hul)
  rw [ricci_duo] at H
  exact H.map TrivSqZeroExt.snd

lemma linEinstein_isSymm (Λ : R) : (linEinstein Λ g u dg ddg h dh ddh).IsSymm :=
  ((hg.linRicci_isSymm hu hh).add (hh.isSymm.smul _)).sub (hg.isSymm.smul _)

lemma linDensity_isSymm (Λ μ : R) : (linDensity Λ μ g u dg ddg h dh ddh).IsSymm := by
  have hul : (linInv u h).IsSymm := (raise_isSymm hu hh.isSymm).neg
  have H := (hg.duo hh).density_isSymm (duoM_isSymm hu hul)
    (EE.duo Λ 0) (EE.duo μ (linVol μ u h))
  rw [density_duo] at H
  exact H.map TrivSqZeroExt.snd

end IsSymmJet

omit [Fintype ι] [Algebra ℚ R] [DecidableEq ι] in
lemma IsCurv.snd {W : ι → ι → ι → ι → DualNumber R} (h : IsCurv W) :
    IsCurv (fun i j k l => (W i j k l).snd) where
  skew_left i j k l := congrArg TrivSqZeroExt.snd (h.skew_left i j k l)
  skew_right i j k l := congrArg TrivSqZeroExt.snd (h.skew_right i j k l)
  swap i j k l := congrArg TrivSqZeroExt.snd (h.swap i j k l)
  cyclic i j k l := congrArg TrivSqZeroExt.snd (h.cyclic i j k l)

namespace IsMetricJet

variable (hg : IsMetricJet g dg ddg) (hh : IsSymmJet h dh ddh)
include hg hh

omit [Algebra ℚ R] in
lemma duo :
    IsMetricJet (duoM g h) (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) :=
  ⟨hg.toIsSymmJet.duo hh, isUnit_det_duoM hg.isUnit_det h⟩

lemma linRiemann_isCurv : IsCurv (linRiemann g g⁻¹ dg ddg h dh ddh) := by
  have H := (hg.duo hh).riemann_isCurv
  rw [inv_duoM hg.isUnit_det, riemann_duo] at H
  exact H.snd

lemma linWeyl_isCurv : IsCurv (linWeyl g g⁻¹ dg ddg h dh ddh) := by
  have H := (hg.duo hh).weyl_isCurv
  rw [inv_duoM hg.isUnit_det, weyl_duo] at H
  exact H.snd

end IsMetricJet

end

/-! ## Compatibility with relations

As in `Rel`, here including Weyl expressions (which use also $1/12$).
-/

section

variable {ι R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

namespace Rel

section

variable (P : Rel R S) {p q : ℕ}

/-- Compatibility also for twelfths. -/
def Twelfths : Prop :=
  P.r 0 (algebraMap ℚ R 12⁻¹) (algebraMap ℚ S 12⁻¹)

theorem twelfths_graph {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) :
    (graph f).Twelfths :=
  RingHom.congr_fun (Subsingleton.elim
    ((RingHomClass.toRingHom f).comp (algebraMap ℚ R)) (algebraMap ℚ S)) _

variable {g u h : Matrix ι ι R} {g' u' h' : Matrix ι ι S}

theorem kul (hg : P.mat p g g') (hh : P.mat q h h') (i j k l : ι) :
    P.r (p + q) (EE.kul g h i j k l) (EE.kul g' h' i j k l) :=
  P.add (P.sub (P.sub (P.mul (hg i k) (hh j l)) (P.mul (hg j k) (hh i l)))
    (P.mul (hg i l) (hh j k))) (P.mul (hg j l) (hh i k))

variable [Fintype ι]

theorem komar {μ : R} {μ' : S} {A : ι → ι → R} {A' : ι → ι → S}
    (hμ : P.r p μ μ') (hu : P.mat p u u')
    (hA : ∀ i j, P.r p (A i j) (A' i j)) :
    P.mat (3 * p) (EE.komar μ u A) (EE.komar μ' u' A') := by
  have he : P.mat p (Matrix.of A) (Matrix.of A') := hA
  have h := P.mul_mat hu he
  unfold EE.komar
  intro i j
  exact P.mono (P.mul (P.mul_left (P.neg P.two) hμ) (P.sub (h i j) (h j i))) (by omega)

variable {dg dh : ι → Matrix ι ι R} {dg' dh' : ι → Matrix ι ι S}
variable {ddg ddh : ι → ι → Matrix ι ι R} {ddg' ddh' : ι → ι → Matrix ι ι S}
variable (ht : P.Twelfths)
variable (hg : P.mat p g g') (hu : P.mat p u u')
  (hdg : ∀ i, P.mat p (dg i) (dg' i))
  (hddg : ∀ i j, P.mat p (ddg i j) (ddg' i j))
include hg hu hdg hddg

include ht in
theorem schouten :
    P.mat (6 * p) (EE.schouten g u dg ddg) (EE.schouten g' u' dg' ddg') :=
  P.sub_mat (P.mono_mat (P.smul_mat P.half (P.ricci hu hdg hddg)) (by omega))
    (P.mono_mat (P.smul_mat (P.mul_left ht (P.scalar hu hdg hddg)) hg) (by omega))

include ht in
theorem weyl (i j k l : ι) :
    P.r (7 * p) (EE.weyl g u dg ddg i j k l) (EE.weyl g' u' dg' ddg' i j k l) :=
  P.sub (P.mono (P.riemann hg hu hdg hddg i j k l) (by omega))
    (P.mono (P.kul hg (P.schouten ht hg hu hdg hddg) i j k l) (by omega))

variable (hh : P.mat p h h')
  (hdh : ∀ i, P.mat p (dh i) (dh' i))
  (hddh : ∀ i j, P.mat p (ddh i j) (ddh' i j))
include hh hdh hddh

theorem linRiemann (i j k l : ι) :
    P.r (7 * p) (EE.linRiemann g u dg ddg h dh ddh i j k l)
      (EE.linRiemann g' u' dg' ddg' h' dh' ddh' i j k l) :=
  P.sum fun a =>
    P.add (P.mono (P.mul (hg i a) (P.linRiemannUp hu hdg hddg hh hdh hddh a j k l)) (by omega))
      (P.mono (P.mul (hh i a) (P.riemannUp hu hdg hddg a j k l)) (by omega))

include ht

theorem linSchouten :
    P.mat (8 * p) (EE.linSchouten g u dg ddg h dh ddh)
      (EE.linSchouten g' u' dg' ddg' h' dh' ddh') :=
  P.sub_mat (P.sub_mat
      (P.mono_mat (P.smul_mat P.half (P.linRicci hu hdg hddg hh hdh hddh)) (by omega))
      (P.mono_mat (P.smul_mat (P.mul_left ht (P.linScalar hu hdg hddg hh hdh hddh)) hg) (by omega)))
    (P.mono_mat (P.smul_mat (P.mul_left ht (P.scalar hu hdg hddg)) hh) (by omega))

theorem linWeyl (i j k l : ι) :
    P.r (9 * p) (EE.linWeyl g u dg ddg h dh ddh i j k l)
      (EE.linWeyl g' u' dg' ddg' h' dh' ddh' i j k l) :=
  P.sub (P.sub
      (P.mono (P.linRiemann hg hu hdg hddg hh hdh hddh i j k l) (by omega))
      (P.mono (P.kul hg (P.linSchouten ht hg hu hdg hddg hh hdh hddh) i j k l) (by omega)))
    (P.mono (P.kul hh (P.schouten ht hg hu hdg hddg) i j k l) (by omega))

end

variable {X : Type} (P : Rel R (X → S)) {p : ℕ}

theorem twelfths_eval (x : X) : (eval (S := S) x).Twelfths :=
  twelfths_graph _

variable [Fintype ι]
variable {g u h : Matrix ι ι R} {g' u' h' : X → Matrix ι ι S}
variable {dg dh : ι → Matrix ι ι R} {dg' dh' : X → ι → Matrix ι ι S}
variable {ddg ddh : ι → ι → Matrix ι ι R} {ddg' ddh' : X → ι → ι → Matrix ι ι S}

theorem komar_pi {μ : R} {μ' : X → S} {A : ι → ι → R} {A' : X → ι → ι → S}
    (hμ : P.r p μ μ') (hu : P.mat_pi p u u')
    (hA : ∀ i j, P.r p (A i j) (fun x => A' x i j)) :
    P.mat_pi (3 * p) (EE.komar μ u A) (fun x => EE.komar (μ' x) (u' x) (A' x)) := by
  intro i j
  refine P.family (P.komar hμ hu hA i j) fun x => ?_
  apply (eval x).komar (p := p) <;> (repeat' intro) <;> rfl

variable (ht : P.Twelfths)
variable (hg : P.mat_pi p g g') (hu : P.mat_pi p u u')
  (hdg : ∀ i, P.mat_pi p (dg i) (fun x => dg' x i))
  (hddg : ∀ i j, P.mat_pi p (ddg i j) (fun x => ddg' x i j))
  (hh : P.mat_pi p h h')
  (hdh : ∀ i, P.mat_pi p (dh i) (fun x => dh' x i))
  (hddh : ∀ i j, P.mat_pi p (ddh i j) (fun x => ddh' x i j))
include hg hu hdg hddg

include hh hdh hddh in
theorem linRiemann_pi (i j k l : ι) :
    P.r (7 * p) (EE.linRiemann g u dg ddg h dh ddh i j k l)
      (fun x => EE.linRiemann (g' x) (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x) i j k l) := by
  refine P.family (P.linRiemann hg hu hdg hddg hh hdh hddh i j k l) fun x => ?_
  apply (eval x).linRiemann (p := p) <;> (repeat' intro) <;> rfl

include ht in
theorem schouten_pi :
    P.mat_pi (6 * p) (EE.schouten g u dg ddg)
      (fun x => EE.schouten (g' x) (u' x) (dg' x) (ddg' x)) := by
  intro i j
  refine P.family (P.schouten ht hg hu hdg hddg i j) fun x => ?_
  apply (eval x).schouten (p := p) (twelfths_eval x) <;> (repeat' intro) <;> rfl

include ht hh hdh hddh in
theorem linSchouten_pi :
    P.mat_pi (8 * p) (EE.linSchouten g u dg ddg h dh ddh)
      (fun x => EE.linSchouten (g' x) (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x)) := by
  intro i j
  refine P.family (P.linSchouten ht hg hu hdg hddg hh hdh hddh i j) fun x => ?_
  apply (eval x).linSchouten (p := p) (twelfths_eval x) <;> (repeat' intro) <;> rfl

include ht in
theorem weyl_pi (i j k l : ι) :
    P.r (7 * p) (EE.weyl g u dg ddg i j k l)
      (fun x => EE.weyl (g' x) (u' x) (dg' x) (ddg' x) i j k l) := by
  refine P.family (P.weyl ht hg hu hdg hddg i j k l) fun x => ?_
  apply (eval x).weyl (p := p) (twelfths_eval x) <;> (repeat' intro) <;> rfl

include ht hh hdh hddh in
theorem linWeyl_pi (i j k l : ι) :
    P.r (9 * p) (EE.linWeyl g u dg ddg h dh ddh i j k l)
      (fun x => EE.linWeyl (g' x) (u' x) (dg' x) (ddg' x) (h' x) (dh' x) (ddh' x) i j k l) := by
  refine P.family (P.linWeyl ht hg hu hdg hddg hh hdh hddh i j k l) fun x => ?_
  apply (eval x).linWeyl (p := p) (twelfths_eval x) <;> (repeat' intro) <;> rfl

end Rel

variable [Fintype ι]
variable {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F)
variable (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
  (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R)

theorem map_linRiemann (i j k l : ι) :
    f (linRiemann g u dg ddg h dh ddh i j k l) =
      linRiemann (g.map f) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) i j k l := by
  apply (Rel.graph f).linRiemann (p := 0) <;> (repeat' intro) <;> rfl

theorem map_schouten :
    (schouten g u dg ddg).map f =
      schouten (g.map f) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) := by
  ext i j
  apply (Rel.graph f).schouten (p := 0) (Rel.twelfths_graph f) <;> (repeat' intro) <;> rfl

theorem map_linSchouten :
    (linSchouten g u dg ddg h dh ddh).map f =
      linSchouten (g.map f) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) := by
  ext i j
  apply (Rel.graph f).linSchouten (p := 0) (Rel.twelfths_graph f) <;> (repeat' intro) <;> rfl

theorem map_weyl (i j k l : ι) :
    f (weyl g u dg ddg i j k l) =
      weyl (g.map f) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f) i j k l := by
  apply (Rel.graph f).weyl (p := 0) (Rel.twelfths_graph f) <;> (repeat' intro) <;> rfl

theorem map_linWeyl (i j k l : ι) :
    f (linWeyl g u dg ddg h dh ddh i j k l) =
      linWeyl (g.map f) (u.map f) (fun i => (dg i).map f) (fun i j => (ddg i j).map f)
        (h.map f) (fun i => (dh i).map f) (fun i j => (ddh i j).map f) i j k l := by
  apply (Rel.graph f).linWeyl (p := 0) (Rel.twelfths_graph f) <;> (repeat' intro) <;> rfl

end

/-! ## Weighted derivative formulas -/

namespace CoordD

variable {ι R : Type} [CommRing R] [Algebra ℚ R] (D : CoordD ι R)
variable {z w : R} (hz : z * w = 1)
include hz

lemma deriv_inv (i : ι) : D i w = -w ^ 2 * D i z := by
  have e := (D i).leibniz z w
  rw [hz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
  calc
    D i w = w * (z * D i w) := by rw [← mul_assoc, mul_comm w z, hz, one_mul]
    _ = -w ^ 2 * D i z := by rw [eq_neg_of_add_eq_zero_left e.symm, sq, neg_mul, mul_neg, mul_assoc]

lemma dm_scale (g : Matrix ι ι R) :
    D.dm (w ^ 2 • g) = w ^ 3 • D.weightOne z g := by
  ext i j k
  simp only [weightOne, EE.weightOne, ds, dm_apply, Pi.smul_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, sq, Derivation.leibniz, D.deriv_inv hz]
  tensor_ring over ℚ [hz]

lemma ddm_scale (g : Matrix ι ι R) :
    D.ddm (w ^ 2 • g) = w ^ 4 • D.weightTwo z g := by
  ext i j k l
  rw [ddm, D.dm_scale hz]
  have two : D i 2 = 0 := (D i).map_natCast 2
  simp only [weightOne, EE.weightOne, weightTwo, EE.weightTwo, dds, ds, dv, ddm, dm_apply,
    Pi.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    smul_eq_mul, pow_succ, pow_zero, one_mul, Derivation.leibniz, map_sub, D.deriv_inv hz, two]
  tensor_ring over ℚ [hz]

end CoordD

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
