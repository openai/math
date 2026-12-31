module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Mill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Slot covariance and extraction at a harmonic

Using the algebra proved in `Plane.Mill` for the `gfast` calculation.

* The slot algebra with square-zero letters is an honest
  commutative ring; on this ring the formula used there is
  exactly Einstein with no cosmological constant, provided
  the (root) background value is Minkowski in null coordinates.
* We need to change basis and rescale to get this normalization.
  We prove covariance on jets under a **linear** frame change,
  not requiring even metric jet symmetry (simplifies the transfer),
  over a general coefficient algebra. Specialize to slots.
* We develop specifics for a harmonic and the type of basis
  change we'll use.
* Finally `Panel` gives the pointwise constraint-solving method
  in normalized coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix

variable {R : Type}

/-! ## Slot ring -/

namespace Slot
variable [CommRing R]

attribute [local simp] root_mul leaf_mul pair_mul tip_mul sum3

lemma law_assoc (x y z : Slot R) : x * y * z = x * (y * z) := by
  ext <;> simp
  all_goals ring

instance : CommRing (Slot R) where
  add := (· + ·)
  zero := 0
  one := 1
  mul := (· * ·)
  neg := (- ·)
  sub := (· - ·)
  natCast := NatCast.natCast
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel _ := by ext <;> simp
  mul_assoc := law_assoc
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by change base ((0 : ℕ) : R) = _; ext <;> simp
  natCast_succ n := by change base (n.succ : R) = base (n : R) + 1; ext <;> simp

def rootHom : Slot R →+* R where
  toFun := root
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def baseHom : R →+* Slot R where
  toFun := base
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

instance [Algebra ℚ R] : Algebra ℚ (Slot R) :=
  (baseHom.comp (algebraMap ℚ R)).toAlgebra

/-- Weighting the three formal parameters. -/
def weight (w : Fin 3 → R) : Slot R →+* Slot R where
  toFun x :=
    ⟨x.root, fun i => w i * x.leaf i,
      fun i => (w (i + 1) * w (i + 2)) * x.pair i,
      w 0 * w 1 * w 2 * x.tip⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [mul_add]
  map_mul' _ _ := by ext <;> simp <;> ring

/-- Four factors with vanishing constant term multiply to zero. -/
lemma nil_four (x y z t : Slot R)
    (hx : x.root = 0) (hy : y.root = 0) (hz : z.root = 0) (ht : t.root = 0) :
    x * (y * (z * t)) = 0 := by
  ext <;> simp [hx, hy, hz, ht]

lemma matrix_nil (m : Sq 4 (Slot R)) (h : ∀ i j, (m i j).root = 0) :
    m * (m * (m * m)) = 0 := by
  ext i j : 1
  simp [Matrix.mul_apply, Finset.mul_sum, nil_four, h]

end Slot

/-! ## Comparing unrolled formula to raw Einstein -/

lemma forall_four (p : Fin 4 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  simp [Fin.forall_fin_succ]

namespace Unroll

lemma sum4_eq [AddCommMonoid R] (f : Fin 4 → R) : sum4 f = ∑ i, f i := by
  rw [Fin.sum_univ_four, sum4, ← add_assoc]

variable [CommRing R]

lemma mm_eq (A B : Sq 4 R) : mm A B = A * B := by
  ext; simp [mm, sum4_eq, Matrix.mul_apply]

lemma mink_sq : (mink : Sq 4 R) * mink = 1 := by
  apply Matrix.ext
  simp [↓forall_four, mink, Matrix.mul_apply, Fin.sum_univ_four]

lemma inverse_mul (g : Sq 4 (Slot R)) (hg : g.map Slot.rootHom = mink) :
    inverse g * g = 1 := by
  let d := mink * (g - mink)
  have r : d.map Slot.rootHom = 0 := by
    have u : (mink : Sq 4 (Slot R)).map Slot.rootHom = mink := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    simp [d, Matrix.map_mul, Matrix.map_sub, hg, u]
  have n := Slot.matrix_nil d (fun i j => congrArg (fun x => x i j) r)
  have a : mink * g = d + 1 := by simp [d, mul_sub, mink_sq]
  simp only [inverse, mm_eq]
  change (mink - d * (mink - d * (mink - d * mink))) * g = _
  simp only [sub_mul, mul_assoc, a]
  simp only [mul_sub, mul_add, mul_one, n]
  abel

lemma inverse_eq (g : Sq 4 (Slot R)) (hg : g.map Slot.rootHom = mink) :
    inverse g = g⁻¹ :=
  (Matrix.inv_eq_left_inv (inverse_mul g hg)).symm

variable [Algebra ℚ R]

lemma gamma_eq (u : Sq 4 R) (d) : gamma EE.half u d = EE.christ u d := by
  funext i j k
  simp [gamma, EE.christ, sum4_eq]

lemma ricci_eq (g : RJet R) (u) : ricci EE.half g u = EE.ricci u g.d g.dd := by
  simp only [ricci, gamma_eq, sum4_eq, mm_eq]
  rfl

lemma ein_eq (g : RJet R) :
    ein EE.half g = EE.einstein 0 g.g (inverse g.g) g.d g.dd := by
  ext i j
  simp [ein, ricci_eq, sum4_eq, EE.einstein, EE.scalar, EE.pair, sub_eq_add_neg]

end Unroll

section
variable [CommRing R] [Algebra ℚ R]

/-- Einstein, assuming inverse via `Matrix.inv`. -/
def RJet.ein (g : RJet R) : Sq 4 R :=
  EE.einstein 0 g.g g.g⁻¹ g.d g.dd

def Patch.ein (p : Patch R) := p.bundle.ein

lemma Patch.response_eq (p : Patch R) (hp : p.root.g = Unroll.mink) :
    p.response EE.half = p.ein := by
  have e : p.bundle.g.map Slot.rootHom = Unroll.mink := hp
  have a : Slot.base (EE.half : R) = EE.half := EE.map_half Slot.baseHom
  rw [response, a, Unroll.ein_eq, Unroll.inverse_eq _ e]
  rfl

end

/-! ## Raw covariance for linear changes of frame -/

section
variable [CommRing R]

/-- Pullback on covariant pairs. -/
def pull (A X : Sq 4 R) := Aᵀ * X * A

def RJet.act (A : Sq 4 R) (c : R) (g : RJet R) : RJet R :=
  let f x := c • pull A x
  ⟨f g.g,
   fun i => f (∑ j, A j i • g.d j),
   fun i j => f (∑ a, A a i • ∑ b, A b j • g.dd a b)⟩

namespace Affine
open scoped TensorRing.Gen
variable {A B : Sq 4 R} {c d : R}
variable (hA : A * B = 1) (hc : c * d = 1)
variable (g : RJet R) (u : Sq 4 R)
local notation "g'" => g.act A c
local notation "u'" => d • (B * u * Bᵀ)

include hA in
lemma contraction (i j : Fin 4) :
    ∑ a, A i a * B a j = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun x => x i j) hA

include hA hc
lemma inverse (hu : u * g.g = 1) : (g').g⁻¹ = u' := by
  apply Matrix.inv_eq_left_inv
  change _ * (c • (Aᵀ * g.g * A)) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc, one_smul]
  rw [mul_assoc, ← mul_assoc Bᵀ, ← mul_assoc Bᵀ,
    ← Matrix.transpose_mul, hA, Matrix.transpose_one, one_mul]
  rw [mul_assoc, ← mul_assoc u, hu, one_mul, mul_eq_one_comm.mp hA]

variable [Algebra ℚ R]
lemma christ (i j k : Fin 4) :
    EE.christ u' (g').d i j k =
      ∑ a, ∑ b, ∑ s, B i a * A b j * A s k * EE.christ u g.d a b s := by
  simp only [EE.christ, RJet.act, pull, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Matrix.transpose_apply]
  tensor_ring over ℚ [hc, contraction hA]

lemma dChrist (i j k l : Fin 4) :
    EE.dChrist u' (g').d (g').dd i j k l =
      ∑ a, ∑ b, ∑ s, ∑ t, A a i * B j b * A s k * A t l * EE.dChrist u g.d g.dd a b s t := by
  simp only [EE.dChrist, EE.linChrist, EE.christ, EE.linInv, EE.raise, Pi.add_apply,
    RJet.act, pull, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.neg_apply, smul_eq_mul, Matrix.transpose_apply]
  tensor_ring over ℚ [hc, contraction hA]

lemma ricci : EE.ricci u' (g').d (g').dd = pull A (EE.ricci u g.d g.dd) := by
  ext j l
  simp only [EE.ricci, EE.contract, EE.riemannUp, EE.curl, EE.wedge, Pi.add_apply,
    christ hA hc g u, dChrist hA hc g u,
    pull, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  tensor_ring over ℚ [contraction hA]

lemma ein :
    EE.einstein 0 (g').g u' (g').d (g').dd =
      pull A (EE.einstein 0 g.g u g.d g.dd) := by
  ext i j
  rw [EE.einstein, EE.scalar, ricci hA hc]
  simp only [EE.einstein, EE.scalar, EE.pair, pull, RJet.act, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  tensor_ring over ℚ [hc, contraction hA]
end Affine

variable [Algebra ℚ R]

lemma RJet.act_ein {A B : Sq 4 R} {c d : R}
    (hA : A * B = 1) (hc : c * d = 1) (g : RJet R) (hg : IsUnit g.g.det) :
    (g.act A c).ein = pull A g.ein := by
  rw [ein, Affine.inverse hA hc g g.g⁻¹ (Matrix.nonsing_inv_mul _ hg)]
  exact Affine.ein hA hc g _

def RJet.map {S : Type} (f : R → S) (p : RJet R) : RJet S :=
  ⟨p.g.map f, fun i => (p.d i).map f, fun i j => (p.dd i j).map f⟩

variable {S : Type} [CommRing S] [Algebra ℚ S]

lemma RJet.map_ein (p : RJet R) (f : R →+* S) (hp : IsUnit p.g.det) :
    (p.map f).ein = p.ein.map f := by
  have inv : (p.map f).g⁻¹ = (p.g⁻¹).map f := by
    apply Matrix.inv_eq_left_inv
    dsimp only [RJet.map]
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hp, Matrix.map_one]
    · exact map_zero f
    · exact map_one f
  rw [ein, ein, EE.map_einstein, map_zero, inv]
  rfl

end

/-! ## Extracting coefficients of a slot -/

inductive Tile
  | root
  | row (r : Row)
  | tip

def Row.factor [Mul R] (w : Fin 3 → R) : Row → R
  | .leaf i => w i
  | .pair i => w (i + 1) * w (i + 2)

def Tile.factor [Mul R] [One R] (w : Fin 3 → R) : Tile → R
  | .root => 1
  | .row r => r.factor w
  | .tip => w 0 * w 1 * w 2

section
variable [CommRing R]

def Tile.coeff : Tile → Slot R →+ R
  | .root => ⟨⟨Slot.root, rfl⟩, fun _ _ => rfl⟩
  | .tip => ⟨⟨Slot.tip, rfl⟩, fun _ _ => rfl⟩
  | .row r => ⟨⟨Slot.row r, by cases r <;> rfl⟩, fun _ _ => by cases r <;> rfl⟩

lemma Slot.coeff_ext {a b : Slot R}
    (h : ∀ t : Tile, t.coeff a = t.coeff b) : a = b :=
  Slot.ext (h .root) (fun i => h (.row (.leaf i))) (fun i => h (.row (.pair i))) (h .tip)

lemma RJet.coeff_ext {p q : RJet (Slot R)}
    (h : ∀ t : Tile, p.map t.coeff = q.map t.coeff) : p = q := by
  refine RJet.ext ?_ ?_ ?_
  · ext i j : 1
    exact Slot.coeff_ext fun t => congrArg (fun x => x.g i j) (h t)
  · funext a; ext i j : 1
    exact Slot.coeff_ext fun t => congrArg (fun x => x.d a i j) (h t)
  · funext a b; ext i j : 1
    exact Slot.coeff_ext fun t => congrArg (fun x => x.dd a b i j) (h t)

namespace Tile
variable (t : Tile) (a : R) (x : Slot R)

lemma coeff_weight (w) :
    t.coeff (Slot.weight w x) = t.factor w * t.coeff x := by
  cases t with
  | root => exact (one_mul _).symm
  | tip => rfl
  | row r => cases r <;> rfl

lemma coeff_mul : t.coeff (Slot.base a * x) = a * t.coeff x := by
  cases t with
  | root => rfl
  | tip =>
    change (_ * _ : Slot R).tip = _ * x.tip
    simp [Slot.tip_mul, sum3]
  | row r =>
    cases r with
    | leaf i =>
      change (_ * _ : Slot R).leaf i = _ * x.leaf i
      simp [Slot.leaf_mul]
    | pair i =>
      change (_ * _ : Slot R).pair i = _ * x.pair i
      simp [Slot.pair_mul]

lemma coeff_mul' : t.coeff (x * Slot.base a) = t.coeff x * a := by
  rw [mul_comm, coeff_mul, mul_comm]

lemma pull_coeff (A : Sq 4 R) (X : Sq 4 (Slot R)) :
    (pull (A.map Slot.base) X).map t.coeff = pull A (X.map t.coeff) := by
  ext i j; simp [pull, Matrix.mul_apply, map_sum, coeff_mul, coeff_mul']

lemma weight_coeff (w : Fin 3 → R) (X : Sq 4 (Slot R)) :
    (X.map (Slot.weight w)).map t.coeff = t.factor w • (X.map t.coeff) := by
  ext i j; simp [coeff_weight]

lemma act_coeff (A : Sq 4 R) (c : R) (p : RJet (Slot R)) :
    (p.act (A.map Slot.base) (.base c)).map t.coeff = (p.map t.coeff).act A c := by
  simp only [RJet.act, RJet.map]
  congr 1
  all_goals ext; simp [pull, Matrix.mul_apply, Matrix.sum_apply, map_sum, coeff_mul, coeff_mul']

end Tile

lemma pull_smul (A X : Sq 4 R) (c : R) : pull A (c • X) = c • pull A X := by
  simp [pull]

instance : SMul R (RJet R) :=
  ⟨fun c p => ⟨c • p.g, fun i => c • p.d i, fun i j => c • p.dd i j⟩⟩

lemma RJet.act_smul (A : Sq 4 R) (c d : R) (p : RJet R) :
    (d • p).act A c = p.act A (c * d) := by
  rw [show d • p = RJet.mk (d • p.g) (fun i => d • p.d i) (fun i j => d • p.dd i j) from rfl]
  simp only [act, smul_comm _ d, ← Finset.smul_sum, pull_smul, mul_smul]

instance : Zero (RJet R) := ⟨⟨0, 0, 0⟩⟩

lemma RJet.act_zero (A : Sq 4 R) (c : R) : RJet.act A c 0 = 0 := by
  change RJet.act _ _ ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩
  simp [act, pull]; rfl

lemma Tile.weight_jet (t : Tile) (w : Fin 3 → R) (p : RJet (Slot R)) :
    (p.map (Slot.weight w)).map t.coeff = t.factor w • (p.map t.coeff) :=
  RJet.ext (t.weight_coeff ..)
    (funext fun _ => t.weight_coeff ..)
    (funext fun _ => funext fun _ => t.weight_coeff ..)

namespace Patch

def act (A : Sq 4 R) (c : R) (w : Fin 3 → R) (p : Patch R) : Patch R :=
  ⟨p.root.act A c,
   fun i => (p.leaf i).act A (c * w i),
   fun i => (p.pair i).act A (c * Row.factor w (.pair i))⟩

lemma act_bundle (A : Sq 4 R) (c : R) (w : Fin 3 → R) (p : Patch R) :
    (p.act A c w).bundle =
      (p.bundle.map (Slot.weight w)).act (A.map Slot.base) (Slot.base c) := by
  apply RJet.coeff_ext; intro t
  rw [Tile.act_coeff, Tile.weight_jet, RJet.act_smul]
  cases t with
  | root => rw [Tile.factor, mul_one]; rfl
  | row r => cases r <;> rfl
  | tip => exact (RJet.act_zero ..).symm

variable [Algebra ℚ R] {A B : Sq 4 R} {c d : R}
variable (hA : A * B = 1) (hc : c * d = 1) (w : Fin 3 → R)

include hA hc

lemma ein_act (p : Patch R) (hp : IsUnit p.bundle.g.det) :
    (p.act A c w).ein = pull (A.map Slot.base) (p.ein.map (Slot.weight w)) := by
  have a : A.map Slot.base * B.map Slot.base = 1 := by
    exact (map_mul Slot.baseHom.mapMatrix A B).symm.trans
      ((congrArg _ hA).trans (map_one _))
  have b : Slot.base c * Slot.base d = 1 :=
    (map_mul Slot.baseHom c d).symm.trans ((congrArg _ hc).trans (map_one _))
  have u := hp.map (Slot.weight w)
  rw [RingHom.map_det] at u
  rw [ein, act_bundle, RJet.act_ein a b (p.bundle.map (Slot.weight w)) u, RJet.map_ein p.bundle (Slot.weight w) hp]
  rfl

lemma ein_act_coeff (p : Patch R) (hp : IsUnit p.bundle.g.det) (t : Tile) :
    (p.act A c w).ein.map t.coeff = t.factor w • pull A (p.ein.map t.coeff) := by
  rw [ein_act hA hc _ _ hp, Tile.pull_coeff, Tile.weight_coeff, pull_smul]

lemma ein_act_rows (p : Patch R) (hp : IsUnit p.bundle.g.det) (r : Row) :
    rows r (p.act A c w).ein = r.factor w • pull A (rows r p.ein) :=
  ein_act_coeff hA hc w p hp (.row r)

lemma ein_act_cubic (p : Patch R) (hp : IsUnit p.bundle.g.det) :
    cubic (p.act A c w).ein = (w 0 * w 1 * w 2) • pull A (cubic p.ein) :=
  ein_act_coeff hA hc w p hp .tip
end Patch

end

/-! ## Linear change at a harmonic -/

section
variable [CommRing R]

lemma yy_smul (c : R) (p : Sq 4 R) : yy (c • p) = c • yy p := rfl

/-- Block diagonal matrix (changes of frame used below). -/
def diag (a d : R) (Y : Sq 2 R) : Sq 4 R :=
  !![a, 0, 0, 0; 0, d, 0, 0; 0, 0, Y 0 0, Y 0 1; 0, 0, Y 1 0, Y 1 1]

section
variable (a d : R) (Y : Sq 2 R)
local notation "D" => diag a d Y

lemma diag_left (i) : D i 0 = if i = 0 then a else 0 := by fin_cases i <;> simp [diag]
lemma diag_second (i) : D i 1 = if i = 1 then d else 0 := by fin_cases i <;> simp [diag]
lemma diag_right (j) : D 1 j = if j = 1 then d else 0 := by fin_cases j <;> simp [diag]

lemma diag_mul (s t : R) (Z : Sq 2 R) :
    D * diag s t Z = diag (a * s) (d * t) (Y * Z) := by
  apply Matrix.ext
  simp [↓forall_four, diag, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

lemma diag_one : diag 1 1 (1 : Sq 2 R) = 1 := by
  apply Matrix.ext
  simp [↓forall_four, diag]

lemma diag_transpose : (D)ᵀ = diag a d Yᵀ := by
  apply Matrix.ext
  simp [↓forall_four, diag]

omit [CommRing R] in
lemma point_vec (u v : R) (w : Col 2 R) : point u v w = ![u, v, w 0, w 1] := by
  funext i; fin_cases i <;> rfl

lemma diag_vecMul (u v : R) (w : Col 2 R) :
    point u v w ᵥ* D = point (u * a) (v * d) (w ᵥ* Y) := by
  apply funext
  simp [↓forall_four, Matrix.vecMul, dotProduct, point_vec, diag, Fin.sum_univ_four, Fin.sum_univ_two]

lemma yy_diag (X : Sq 4 R) :
    yy (pull D X) = Yᵀ * yy X * Y := by
  apply Matrix.ext
  simp [↓Fin.forall_fin_two, yy, yyIx, pull, diag, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

lemma uu_diag (X : Sq 4 R) :
    pull D X 0 0 = a * X 0 0 * a := by simp [pull, Matrix.mul_apply, diag_left]

lemma slice_diag (X : Sq 4 R) (h : ∀ j, X 0 j = 0) (j) :
    pull D X 0 j = 0 := by simp [pull, Matrix.mul_apply, diag_left, h]

end

/-- Restriction to the U,Y block vanishes. -/
def HH (X : Sq 4 R) : Prop := ∀ i, i ≠ 1 → ∀ j, j ≠ 1 → X i j = 0

lemma HH.pull {X} (h : HH X) (a d : R) (Y : Sq 2 R) :
    HH (Score.pull (diag a d Y) X) := by
  intro i hi j hj
  rw [Score.pull, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p = 1
  · simp [hp, diag_right, hj]
  rw [Matrix.mul_apply]
  apply mul_eq_zero_of_left
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : q = 1
  · simp [hq, diag_right, hi]
  rw [h q hq p hp, mul_zero]

lemma HH.smul {X : Sq 4 R} (h : HH X) (c : R) : HH (c • X) :=
  fun i hi j hj => by simp [h i hi j hj]

lemma HH.null {X : Sq 4 R} (h : HH X) : Null X where
  uu := h _ (by decide) _ (by decide)
  uy := Prod.ext (h _ (by decide) _ (by decide)) (h _ (by decide) _ (by decide))
  yy := by
    have n (i) : yyIx i ≠ 1 := by fin_cases i <;> decide
    ext i j
    exact h _ (n i) _ (n j)

structure RJet.Osc (q : RJet R) (p : Col 4 R) : Prop where
  d {i} : i ≠ 1 → q.d i = p i • q.g
  left {i} (j) : i ≠ 1 → q.dd i j = p i • q.d j
  right {j} (i) : j ≠ 1 → q.dd i j = p j • q.d i
  uu : q.dd 1 1 0 0 = 0

section
variable (a d : R) (Y : Sq 2 R) (c : R)
local notation "D" => diag a d Y

lemma RJet.act_v (q : RJet R) : (q.act D c).d 1 = (c * d) • pull D (q.d 1) := by
  simp [act, diag_second, pull_smul, mul_smul]

lemma RJet.act_vv (q : RJet R) :
    (q.act D c).dd 1 1 = (c * d * d) • pull D (q.dd 1 1) := by
  simp [act, diag_second, pull_smul, mul_smul]

private lemma osc_sum (p : Col 4 R) {i} (hi : i ≠ 1) (x : Sq 4 R) (f : Fin 4 → Sq 4 R)
    (h : ∀ j, j ≠ 1 → f j = p j • x) :
    ∑ j, D j i • f j = (p ᵥ* D) i • x := by
  simp only [Matrix.vecMul, dotProduct, Finset.sum_smul]
  apply Finset.sum_congr rfl; intro j _
  by_cases e : j = 1
  · simp [e, diag_right, hi]
  rw [h _ e, smul_smul, mul_comm]

lemma osc_act {p} {q : RJet R} (h : q.Osc p) :
    (q.act D c).Osc (p ᵥ* D) where
  d {i} hi := by
    dsimp only [RJet.act]
    rw [osc_sum a d Y p hi q.g q.d (fun _ => h.d), pull_smul, smul_comm]
  left {i} j hi := by
    dsimp only [RJet.act]
    have e (m) (hm : m ≠ 1) :
        ∑ n, D n j • q.dd m n = p m • ∑ n, D n j • q.d n := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [h.left n hm, smul_comm]
    rw [osc_sum a d Y p hi _ _ e, pull_smul, smul_comm]
  right {j} i hj := by
    have e (m) := osc_sum a d Y p hj (q.d m) (q.dd m) (fun _ => h.right m)
    dsimp only [RJet.act]
    rw [smul_comm _ c, ← pull_smul _ _ ((p ᵥ* D) j), Finset.smul_sum]
    congr 2
    apply Finset.sum_congr rfl; intro m _
    rw [e, smul_comm]
  uu := by simp [RJet.act_vv, uu_diag, h.uu]

end

lemma osc_mode {r t : R} {q : RJet R}
    (h : q.Osc ![r, 0, t, 0]) :
    q = mode r t q.g (q.d 1) (q.dd 1 1) := by
  let p := mode r t q.g (q.d 1) (q.dd 1 1)
  have d (i) : q.d i = p.d i := by
    ext k l
    by_cases hi : i = 1
    · simp [hi, p, mode]
    · rw [h.d hi]; simp [hi, p, mode]
  refine RJet.ext rfl (funext d) ?_
  funext i j; ext k l
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 1
    · subst j; simp [mode]
      intro hk hl; simp [hk, hl, h.uu]
    · rw [h.right _ hj]
      simp [mode, hj]
  · rw [h.left j hi, d j]
    simp [p, mode, hi]

def spread (x : Sq 4 R) : Mixed R := ⟨x 1 1, x 1 2, x 1 3⟩
def RJet.face (p : RJet R) : Face R := ⟨spread p.g, yy p.g, yy (p.d 1)⟩
def RJet.tail (p : RJet R) : Tail R := ⟨spread (p.d 1), p.dd 1 1⟩

/-- Symmetry and zeros in U gauge. -/
structure Clean (x : Sq 4 R) : Prop where
  sym : x.IsSymm
  slice (j) : x 0 j = 0

lemma Clean.block_eq {x : Sq 4 R} (h : Clean x) :
    block 0 (spread x) (yy x) = x := by
  ext i j
  have col (i) : x i 0 = 0 := (h.sym.apply ..).trans (h.slice _)
  fin_cases i <;> fin_cases j <;> simp [block, spread, yy, yyIx, h.slice, col]
  all_goals exact h.sym.apply ..

lemma Clean.yy_sym {x : Sq 4 R} (h : Clean x) : (yy x).IsSymm := by
  ext i j; exact h.sym.apply ..

lemma Clean.smul {x : Sq 4 R} (h : Clean x) (c : R) : Clean (c • x) :=
  ⟨h.sym.smul _, fun i => by simp [h.slice]⟩

lemma Clean.diag_pull {x : Sq 4 R} (h : Clean x) (a d : R) (Y : Sq 2 R) :
    Clean (pull (diag a d Y) x) := by
  refine ⟨?_, slice_diag _ _ _ _ h.slice⟩
  simp [pull, Matrix.IsSymm, Matrix.transpose_mul, h.sym.eq, mul_assoc]

lemma Clean.zero_of {x : Sq 4 R} (h : Clean x) (hs : spread x = 0) (hy : yy x = 0) :
    x = 0 := by
  rw [← h.block_eq, hs, hy]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]
  all_goals rfl

lemma RJet.face_jet {r t : R} {p : RJet R} (h : p.Osc ![r, 0, t, 0])
    (hg : Clean p.g) (hd : Clean (p.d 1)) :
    p = p.face.jet r t p.tail := by
  dsimp only [Face.jet, face, tail]
  rw [hg.block_eq, hd.block_eq]
  exact osc_mode h

/-- Rosen form. -/
def rosen (d : R) (X : Sq 2 R) := block d 0 X

lemma yy_rosen (d : R) (X : Sq 2 R) : yy (rosen d X) = X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yy, yyIx, rosen, block]

lemma uv_rosen (d : R) (X : Sq 2 R) : rosen d X 0 1 = d := rfl

lemma rosen_eq (d : R) (X : Sq 2 R) :
    rosen d X = !![0, d, 0, 0; d, 0, 0, 0; 0, 0, X 0 0, X 0 1; 0, 0, X 1 0, X 1 1] := rfl

lemma mink_eq : (Unroll.mink : Sq 4 R) = rosen (-1) 1 := by
  simp [Unroll.mink, rosen_eq]

lemma diag_rosen (a d k : R) (Y X : Sq 2 R) :
    pull (diag a d Y) (rosen k X) = rosen (a * k * d) (Yᵀ * X * Y) := by
  apply Matrix.ext
  simp [↓forall_four, pull, diag, rosen_eq, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

lemma rosen_smul (c k : R) (X : Sq 2 R) :
    c • rosen k X = rosen (c * k) (c • X) := by
  apply Matrix.ext
  simp [↓forall_four, rosen_eq]

lemma rosen_det (d : R) (X : Sq 2 R) :
    (rosen d X).det = -(d * d) * X.det := by
  rw [rosen_eq, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_two]
  rw [show (1 : Fin 4).succAbove 2 = 3 by decide]
  simp; ring

lemma zero_symbol : (0 : Col 4 R) = ![0, 0, 0, 0] := by funext i; fin_cases i <;> simp

lemma RJet.ground {q : RJet R} {d : R} {x}
    (h : q.Osc 0) (hg : q.g = Unroll.mink) (hd : q.d 1 = rosen d x) :
    q = Ground.jet ⟨x, d, q.dd 1 1⟩ := by
  rw [zero_symbol] at h
  exact (osc_mode h).trans (by rw [hg, hd]; rfl)

/-- Invertible frame: recover zeros. -/
lemma zero_of_pull {A B : Sq 4 R} (hA : A * B = 1) {x}
    (hx : pull A x = 0) : x = 0 := by
  have : pull B (pull A x) = x := by
    simp only [pull]
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, hA,
      Matrix.transpose_one, one_mul, mul_assoc, hA, mul_one]
  rwa [hx, pull, mul_zero, zero_mul, eq_comm] at this

end

/-! ## Pointwise comparison to the normalized candidate

This is how we'll apply `Plane.Mill`. Given a normalized patch
(`Panel`), we **extract** the polarizations `u` and pair remainders
`q` from actual YY values. We solve for the remaining fields of
the faces by comparing `p` to the candidate patch with these u,q.
At each proper word:

* First we obtain the full screen value (including trace).
* Thus its dot derivative can be expressed also by differentiating
  u (or q, taking into account also the formulas already obtained
  for the dot derivatives of u).
* From that expression we get the face completely and identify the
  dot derivative of u (or q): the transport equations.

Here we work at a point; we have separate lemmas for the two
steps, the second taking as hypothesis that expression for velocity.

Once all proper slots are known, the computation of `Mill` applies
verbatim to give also the cubic stress.
-/

structure Panel (R : Type) where
  k : Ink R
  e : Scale R
  t : R
  p : Patch R

section
variable [Field R]

omit [Field R] in
lemma form_symm (x y z : R) : (form x y z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [form]

lemma hat_trace (x : Vec R) : (hat x).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, hat, form]

lemma pol_sub (x y : Sq 2 R) : pol (x - y) = pol x - pol y := by
  ext <;> simp [pol]; ring
lemma pol_zero : pol (0 : Sq 2 R) = 0 := by ext <;> simp [pol]

lemma vel_gap (e : Scale R) (x y z : Sq 2 R) (g : R) :
    e.vel x y g - e.vel x z g = y - z := by
  unfold Scale.vel; abel

lemma Ink.pedestal_symm (k : Ink R) (i) (x y) : (k.pedestal i x y).IsSymm :=
  Matrix.IsSymm.add (form_symm ..) (form_symm ..)

variable [CharZero R]

lemma pol_hat (x : Vec R) : pol (hat x) = x := by
  ext <;> simp [pol, hat, form]

lemma hat_pol {x : Sq 2 R} (h : x.IsSymm) (ht : x.trace = 0) :
    hat (pol x) = x := by
  simp [Matrix.trace, Fin.sum_univ_two] at ht
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat, pol, form, h.apply 0 1]
  · field_simp; linear_combination -ht
  · field_simp; linear_combination -ht

lemma Ink.Ok.r_ri {k : Ink R} (h : k.Ok) (i) : k.r i * k.ri i = 1 := by
  fin_cases i <;> simp [Ink.r, Ink.ri, h.half]
  · field_simp
    exact h.sq
  · linear_combination h.sq

end

namespace Panel
variable [Field R] (P : Panel R)

def carrier (r : Row) := r.pick P.k.r (fun i => -P.k.r i)
def beam (r : Row) := r.pick (side P.t) (fun i => -side P.t i)
def phase (r : Row) := r.pick (fun i => P.e.l + P.k.phase P.t i)
  (fun i => P.k.drift P.t - P.k.phase P.t i)

def row (r : Row) := P.p.row r
def face (r : Row) := (P.row r).face
def u (i : Fin 3) := pol (P.face (.leaf i)).yy
def pedestal (i) := P.k.pedestal i (P.u (i + 1)) (P.u (i + 2))
def q (i : Fin 3) := pol ((P.face (.pair i)).yy - P.pedestal i)

/-- Expected derivatives. -/
def du (i : Fin 3) := P.k.spin P.e (P.u i)

def dq (i) := P.k.rhs P.e P.t i (P.u (i + 1)) (P.u (i + 2)) (P.q i)
def dp (i) := P.k.pedestal i (P.du (i + 1)) (P.u (i + 2)) +
  P.k.pedestal i (P.u (i + 1)) (P.du (i + 2))

def goal (r : Row) :=
  r.pick (fun i => P.k.leaf P.e P.t i (P.u i))
    (fun i => P.k.pair P.e P.t i (P.u (i + 1)) (P.u (i + 2)) (P.q i))
def bg : Ground R :=
  ⟨P.e.step, P.p.root.d 1 0 1, P.p.root.dd 1 1⟩

def candidate := P.k.board P.e P.t P.u P.q P.bg.uv P.bg.acc
  (fun i => (P.p.leaf i).tail) (fun i => (P.p.pair i).tail)

lemma candidate_row (r) :
    P.candidate.row r =
      (P.goal r).jet (P.carrier r) (P.beam r) (P.row r).tail := by cases r <;> rfl

variable [CharZero R]

structure SetUp : Prop where
  ok : P.k.Ok
  root : P.p.root = P.bg.jet

structure Ready (r : Row) : Prop extends P.SetUp where
  osc : (P.row r).Osc ![P.carrier r, 0, P.beam r, 0]
  g : Clean (P.row r).g
  v : Clean ((P.row r).d 1)
  null : Null (rows r P.p.ein)

structure Done (r : Row) : Prop extends P.Ready r where
  face : P.face r = P.goal r

variable {P} {r : Row}

lemma Ready.jet (h : P.Ready r) :
    P.row r = (P.face r).jet (P.carrier r) (P.beam r) (P.row r).tail :=
  RJet.face_jet h.osc h.g h.v

lemma Done.row (h : P.Done r) : P.row r = P.candidate.row r := by
  rw [candidate_row, ← h.face]; exact h.jet

lemma SetUp.response (h : P.SetUp) : P.p.response P.k.h = P.p.ein := by
  have c : P.k.h = EE.half := by simp [h.ok.half, EE.half]
  rw [c, Patch.response_eq]
  rw [h.root]; rfl

lemma SetUp.solved (h : P.SetUp) :
    (∀ r, Null (rows r (P.candidate.response P.k.h))) ∧
    yy (cubic (P.candidate.response P.k.h)) = P.k.force P.e P.t P.u P.q :=
  board_solution h.ok P.e P.t P.u P.q P.bg.uv P.bg.acc
    (fun i => (P.p.leaf i).tail) (fun i => (P.p.pair i).tail)

lemma SetUp.carrier_ne (h : P.SetUp) (r : Row) : P.carrier r ≠ 0 := by
  have a i : P.k.r i ≠ 0 := left_ne_zero_of_mul_eq_one (h.ok.r_ri i)
  cases r
  exact a _
  exact neg_ne_zero.mpr (a _)

namespace Ready

variable (h : P.Ready r) (l : r.isPair → ∀ i, P.Done (.leaf i))
include h l

lemma gap :
    Null (waveLinear P.k.h P.bg (P.carrier r) (P.beam r) (P.face r - P.goal r)) := by
  refine difference (q := P.candidate) h.root rfl ?_ h.jet (P.candidate_row r) ?_ (h.solved.1 r)
  · intro e; funext i
    exact (l e i).row
  · rw [h.response]
    exact h.null

lemma trace : ((P.face r).yy - (P.goal r).yy).trace = 0 :=
  (gap h l).trace_zero h.ok (h.carrier_ne r)

lemma screen : (P.face r).yy = (P.goal r).yy := by
  have t := trace h l
  have s : (P.face r).yy.IsSymm := h.g.yy_sym
  cases r with
  | leaf i =>
    change (_ - hat (P.u i)).trace = 0 at t
    rw [Matrix.trace_sub, hat_trace, sub_zero] at t
    exact (hat_pol s t).symm
  | pair i =>
    change (_ - (P.pedestal i + hat (P.q i))).trace = 0 at t
    rw [← sub_sub, Matrix.trace_sub, hat_trace, sub_zero] at t
    exact (sub_eq_iff_eq_add'.mp (hat_pol (s.sub (P.k.pedestal_symm ..)) t).symm)

lemma finish {x y : Vec R}
    (hv : (P.face r).vel - (P.goal r).vel = hat x - hat y) :
    P.Done r ∧ x = y := by
  have hy := screen h l
  have tv : ((P.face r).vel - (P.goal r).vel).trace = 0 := by
    rw [hv, Matrix.trace_sub, hat_trace, hat_trace, sub_zero]
  obtain ⟨a, b⟩ := (gap h l).rigid h.ok (h.carrier_ne r) (sub_eq_zero.mpr hy) tv
  have he : P.face r = P.goal r :=
    Face.ext (Mixed.ext (sub_eq_zero.mp (congrArg Mixed.vv a))
      (sub_eq_zero.mp (congrArg Mixed.vy a))) hy (sub_eq_zero.mp b)
  refine ⟨⟨h, he⟩, ?_⟩
  rw [he, sub_self] at hv
  simpa [pol_hat] using congrArg pol (sub_eq_zero.mp hv.symm)

end Ready

namespace Ready

variable {i : Fin 3}

lemma leaf_screen (h : P.Ready (.leaf i)) :
    (P.face (.leaf i)).yy = hat (P.u i) :=
  h.screen fun f => False.elim f

lemma leaf_done (h : P.Ready (.leaf i)) {x}
    (hv : (P.face (.leaf i)).vel =
      P.e.vel (P.face (.leaf i)).yy (hat x) (P.phase (.leaf i))) :
    P.Done (.leaf i) ∧ x = P.du i := by
  apply h.finish (fun f => False.elim f)
  rw [hv, h.leaf_screen]
  exact vel_gap ..

lemma pair_screen (h : P.Ready (.pair i)) (l : ∀ j, P.Done (.leaf j)) :
    (P.face (.pair i)).yy = P.pedestal i + hat (P.q i) :=
  h.screen fun _ => l

lemma pair_done (h : P.Ready (.pair i)) (l : ∀ j, P.Done (.leaf j)) {x}
    (hv : (P.face (.pair i)).vel =
      P.e.vel (P.face (.pair i)).yy (P.dp i + hat x) (P.phase (.pair i))) :
    P.Done (.pair i) ∧ x = P.dq i := by
  apply h.finish (fun _ => l)
  rw [hv, h.pair_screen l, ← add_sub_add_left_eq_sub (hat x) _ (P.dp i)]
  exact vel_gap ..

end Ready

lemma Done.leaf_zero {i} (h : P.Done (.leaf i)) (hu : P.u i = 0) :
    (P.row (.leaf i)).g = 0 := by
  refine h.g.zero_of ?_ ?_
  · change (P.face (.leaf i)).mixed = 0
    rw [h.face]
    simp [goal, Row.pick, Ink.leaf, hu, Ink.homogeneous, sc]; rfl
  · change (P.face (.leaf i)).yy = 0
    rw [h.leaf_screen, hu]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hat, form]

theorem force (l : ∀ i, P.Done (.leaf i)) (m : ∀ i, P.Done (.pair i)) :
    yy (cubic P.p.ein) = P.k.force P.e P.t P.u P.q := by
  have h := (l 0).toReady.toSetUp
  have hp : P.p = P.candidate := by
    have a : P.p.root = P.candidate.root := h.root
    have b : P.p.leaf = P.candidate.leaf := funext fun i => (l i).row
    have c : P.p.pair = P.candidate.pair := funext fun i => (m i).row
    have e := congr (congr (congrArg Patch.mk a) b) c
    exact e
  rw [← h.response, hp]
  exact h.solved.2
end Panel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score
