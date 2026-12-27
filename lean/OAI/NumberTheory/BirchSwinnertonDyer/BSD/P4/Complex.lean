module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HodgePeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Col
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaShows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log P3.Vol
open scoped _root_.Matrix

namespace Pool

variable {C : Context} (P : Pool C)

section Scalar

/-- A complex scalar in real operators. -/
def cMass (x : ℂ) : (Raw.unit C.R.A).real ⟶ (Raw.unit C.R.A).real :=
  P.thetaHom (.const _ x)

lemma cMass_add (x y) : P.cMass (x + y) = P.cMass x + P.cMass y :=
  P.thetaHom_add (.const _ x) (.const _ y)

lemma cMass_smul (r : ℝ) (x) : P.cMass (r • x) = r • P.cMass x :=
  P.thetaHom_smul r (.const _ x)

def cMassLinear : ℂ →ₗ[ℝ] ((Raw.unit C.R.A).real ⟶ (Raw.unit C.R.A).real) where
  toFun := P.cMass
  map_add' := P.cMass_add
  map_smul' := P.cMass_smul

lemma cMass_sum {ι : Type*} (s : Finset ι) (x : ι → ℂ) :
    P.cMass (∑ i ∈ s, x i) = ∑ i ∈ s, P.cMass (x i) :=
  map_sum P.cMassLinear x s

lemma cMass_one : P.cMass 1 = 𝟙 _ := P.thetaHom_one
lemma cMass_zero : P.cMass 0 = 0 := map_zero P.cMassLinear

lemma cMass_real (r : ℝ) : P.cMass r = r • (𝟙 _) := by
  rw [← cMass_one, ← cMass_smul, Complex.real_smul, mul_one]

@[reassoc] lemma cMass_mul (x y) : P.cMass x ≫ P.cMass y = P.cMass (x * y) := by
  rw [mul_comm]
  exact (P.thetaHom_mul _ _).symm

end Scalar

variable (V : Primary)

/-- Complex Betti vector. -/
def cCol (x : V.obj.ι → ℂ) :
    (Raw.unit C.R.A).real ⟶ (P.D V).real :=
  P.pathCol V (fun i => .const _ (x i))

/-- Complex Betti row. -/
def cRow (r : V.obj.ι → ℂ) :
    (P.D V).real ⟶ (Raw.unit C.R.A).real :=
  ∑ i, P.psi V i ≫ P.cMass (r i)

@[reassoc] lemma cCol_psi (x : V.obj.ι → ℂ) (i) :
    P.cCol V x ≫ P.psi V i = P.cMass (x i) :=
  P.pathCol_psi _ _ _

@[reassoc] lemma psiInv_cRow (r : V.obj.ι → ℂ) (i) :
    P.psiInv V i ≫ P.cRow V r = P.cMass (r i) :=
  P.psiInv_through V (fun i => P.cMass (r i)) i

@[reassoc] lemma cCol_cRow (x r : V.obj.ι → ℂ) :
    P.cCol V x ≫ P.cRow V r = P.cMass (r ⬝ᵥ x) := by
  rw [dotProduct_comm]
  simp only [cRow, Preadditive.comp_sum, cCol_psi_assoc, cMass_mul, dotProduct, cMass_sum]

lemma cCol_add (x y) : P.cCol V (x + y) = P.cCol V x + P.cCol V y :=
  P.psi_ext V fun i => by rw [Preadditive.add_comp, cCol_psi, cCol_psi, cCol_psi, Pi.add_apply, cMass_add]

lemma cCol_smul (r : ℝ) (x) : P.cCol V (r • x) = r • P.cCol V x :=
  P.psi_ext V fun i => by rw [Linear.smul_comp, cCol_psi, cCol_psi, Pi.smul_apply, cMass_smul]

def cColLinear : (V.obj.ι → ℂ) →ₗ[ℝ] ((Raw.unit C.R.A).real ⟶ (P.D V).real) where
  toFun := P.cCol V
  map_add' := P.cCol_add V
  map_smul' := P.cCol_smul V

lemma cCol_sum {ι : Type*} (s : Finset ι) (x : ι → V.obj.ι → ℂ) :
    P.cCol V (∑ i ∈ s, x i) = ∑ i ∈ s, P.cCol V (x i) :=
  map_sum (P.cColLinear V) x s

lemma cCol_zero : P.cCol V 0 = 0 := map_zero (P.cColLinear V)

lemma cCol_sub (x y) : P.cCol V (x - y) = P.cCol V x - P.cCol V y :=
  map_sub (P.cColLinear V) x y

lemma cCol_mapD {V W : Primary} (f : V ⟶ W) (x : V.obj.ι → ℂ) :
    P.cCol V x ≫ (P.mapD f).real = P.cCol W (f.hom.matrix.castInt ℂ *ᵥ x) := by
  rw [mapD, cCol, pathCol_dmap]
  refine congrArg (P.pathCol W) ?_
  funext i
  ext γ
  exact congrFun (labelAct_apply f.hom.geo (fun i => .const _ (x i)) γ) i

variable (C) in
lemma shows_cCol (x : V.obj.ι → ℂ) : ArchShows C (fun P => P.cCol V x) :=
  shows_pathCol C V _

variable (C) in
lemma shows_cRow (r : V.obj.ι → ℂ) : ArchShows C (fun P => P.cRow V r) := by
  unfold ArchShows cRow
  apply Plot.Shows.sum_of_fits
  · exact (showsD C V).fits
  · exact .const _ _
  exact fun i _ => (shows_psi C V i).comp (shows_thetaHom C _)

lemma cCol_over (x : V.obj.ι → ℂ) :
    (P.cCol V x).over (C.R.paletteReal.live P.supp) :=
  (shows_cCol C V x).over P

lemma cRow_over (r : V.obj.ι → ℂ) :
    (P.cRow V r).over (C.R.paletteReal.live P.supp) :=
  (shows_cRow C V r).over P

/-! ### Spanning -/

lemma sum_cRow_cCol {ι : Type*} [Fintype ι] (A : Matrix V.obj.ι ι ℂ)
    (B : Matrix ι V.obj.ι ℂ) (h : A * B = 1) :
    ∑ i, P.cRow V (B i) ≫ P.cCol V (A.col i) = 𝟙 _ := by
  refine P.psi_ext V fun j => P.psiInv_ext V fun k => ?_
  simp only [Category.id_comp, Preadditive.sum_comp, Category.assoc, cCol_psi,
    Preadditive.comp_sum, psiInv_cRow_assoc, cMass_mul, ← cMass_sum, psiInv_psi]
  have e : ∑ i, B i k * A.col i j = if k = j then 1 else 0 := by
    simp only [mul_comm (B _ _), Matrix.col, Matrix.transpose_apply,
      ← Matrix.mul_apply, h, Matrix.one_apply, eq_comm]
  rw [e]
  split
  · exact P.cMass_one
  · exact P.cMass_zero

/-- Columns of any complex Betti basis split-generate the realization. -/
lemma cCol_complete (A : Matrix V.obj.ι V.obj.ι ℂ) (h : A.det ≠ 0) :
    ∑ i, P.cRow V (A⁻¹ i) ≫ P.cCol V (A.col i) = 𝟙 _ :=
  P.sum_cRow_cCol V A A⁻¹ (A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h))

lemma cCol_dual (A : Matrix V.obj.ι V.obj.ι ℂ) (h : A.det ≠ 0) (i j) :
    P.cCol V (A.col i) ≫ P.cRow V (A⁻¹ j) = if i = j then (𝟙 _) else 0 := by
  rw [cCol_cRow]
  change P.cMass ((A⁻¹ * A) j i) = _
  rw [A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h), Matrix.one_apply, eq_comm]
  split <;> simp_all [cMass_one, cMass_zero, eq_comm]

end Pool

namespace Bead

variable {C : Context} (B : Bead C)

section Scalar

/-- Complex scalar. Generally used only at simple or double thickness. -/
def cMass (x : ℂ) (τ : ℕ := 1) : (B.S τ).real ⟶ (B.S τ).real :=
  B.theta (.const _ x) τ

lemma cMass_add (x y τ) : B.cMass (x + y) τ = B.cMass x τ + B.cMass y τ :=
  B.theta_add (.const _ x) (.const _ y) τ

lemma cMass_smul (r : ℝ) (x τ) : B.cMass (r • x) τ = r • B.cMass x τ :=
  B.theta_smul r (.const _ x) τ

def cMassLinear (τ : ℕ) : ℂ →ₗ[ℝ] ((B.S τ).real ⟶ (B.S τ).real) where
  toFun x := B.cMass x τ
  map_add' _ _ := B.cMass_add ..
  map_smul' _ _ := B.cMass_smul ..

lemma cMass_sum {ι : Type*} (s : Finset ι) (x : ι → ℂ) (τ) :
    B.cMass (∑ i ∈ s, x i) τ = ∑ i ∈ s, B.cMass (x i) τ :=
  map_sum (B.cMassLinear τ) x s

lemma cMass_zero (τ) : B.cMass 0 τ = 0 := map_zero (B.cMassLinear τ)

lemma cMass_sub (x y τ) : B.cMass (x - y) τ = B.cMass x τ - B.cMass y τ :=
  map_sub (B.cMassLinear τ) x y

@[reassoc] lemma cMass_mul (x y τ) :
    B.cMass x τ ≫ B.cMass y τ = B.cMass (x * y) τ :=
  (B.theta_mul _ _ _).symm

variable {τ : ℕ}

lemma cMass_one (h : τ = 1 ∨ τ = 2) : B.cMass 1 τ = 𝟙 _ := B.theta_one h

lemma cMass_real (h : τ = 1 ∨ τ = 2) (r : ℝ) : B.cMass r τ = r • (𝟙 _) := by
  rw [← cMass_one B h, ← cMass_smul, Complex.real_smul, mul_one]

lemma cMass_int (h : τ = 1 ∨ τ = 2) (z : ℤ) : B.cMass z τ = z • (𝟙 _) := by
  rw [← cMass_one B h, ← zsmul_one]
  exact map_zsmul (B.cMassLinear τ) _ _

variable (C) in
lemma shows_cMass (s : Spec) (z : ℂ) (h : τ = 1 ∨ τ = 2) :
    ArchShows C (fun x => (s.on C x).cMass z τ) :=
  s.shows_theta C _ h

lemma cMass_over (z : ℂ) (h : τ = 1 ∨ τ = 2) :
    (B.cMass z τ).over (C.R.paletteReal.live B.support) :=
  (shows_cMass C B.toSpec z h).over B.x

end Scalar

variable (V : Primary)

/-- Complex column. -/
def cCol (x : V.obj.ι → ℂ) (τ : ℕ := 1) :
    (B.S τ).real ⟶ (B.D V τ).real :=
  ∑ i, B.cMass (x i) τ ≫ B.psiInv V i τ

/-- Complex row. -/
def cRow (r : V.obj.ι → ℂ) (τ : ℕ := 1) :
    (B.D V τ).real ⟶ (B.S τ).real :=
  ∑ i, B.psi V i τ ≫ B.cMass (r i) τ

@[reassoc] lemma cCol_psi (x : V.obj.ι → ℂ) (i τ) :
    B.cCol V x τ ≫ B.psi V i τ = B.cMass (x i) τ :=
  B.through_psi V (fun i => B.cMass (x i) τ) i

@[reassoc] lemma psiInv_cRow (r : V.obj.ι → ℂ) (i τ) :
    B.psiInv V i τ ≫ B.cRow V r τ = B.cMass (r i) τ :=
  B.psiInv_through V (fun i => B.cMass (r i) τ) i

@[reassoc] lemma cCol_cRow (x r : V.obj.ι → ℂ) (τ) :
    B.cCol V x τ ≫ B.cRow V r τ = B.cMass (r ⬝ᵥ x) τ := by
  rw [dotProduct_comm]
  simp only [cRow, Preadditive.comp_sum, cCol_psi_assoc, cMass_mul, dotProduct, cMass_sum]

lemma cCol_map {V W : Primary} (f : V.obj ⟶ W.obj) (x : V.obj.ι → ℂ) (τ) :
    B.cCol V x τ ≫ (B.dmap V W f.geo τ).real =
      B.cCol W (f.matrix.castInt ℂ *ᵥ x) τ := by
  refine B.psi_ext W fun i => ?_
  simp only [Category.assoc, hom_psi, Preadditive.comp_sum, Preadditive.comp_zsmul, cCol_psi]
  rw [Matrix.mulVec, dotProduct, cMass_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = B.cMass ((f.matrix i j : ℂ) * x j) τ
  rw [← zsmul_eq_mul]
  exact (map_zsmul (B.cMassLinear τ) _ _).symm

variable {τ : ℕ}

@[reassoc] lemma cCol_unit (x) (i) :
    B.cCol .unit x τ ≫ (B.Dunit τ).hom.real = B.cMass (x i) τ := by
  rw [← psi_unit B i]
  exact B.cCol_psi ..

variable (C) in
lemma shows_cCol (s : Spec) (x : V.obj.ι → ℂ) (h : τ = 1 ∨ τ = 2) :
    ArchShows C (fun j => (s.on C j).cCol V x τ) := by
  unfold ArchShows cCol
  apply Plot.Shows.sum_of_fits
  · exact (s.shows_S C τ).fits
  · exact (s.shows_D C V τ).fits
  · exact fun i _ => (shows_cMass C s _ h).comp (shows_psiInv C s V i τ)

variable (C) in
lemma shows_cRow (s : Spec) (r : V.obj.ι → ℂ) (h : τ = 1 ∨ τ = 2) :
    ArchShows C (fun j => (s.on C j).cRow V r τ) := by
  unfold ArchShows cRow
  apply Plot.Shows.sum_of_fits
  · exact (s.shows_D C V τ).fits
  · exact (s.shows_S C τ).fits
  · exact fun i _ => (shows_psi C s V i τ).comp (shows_cMass C s _ h)

lemma cCol_over (x : V.obj.ι → ℂ) (h : τ = 1 ∨ τ = 2) :
    (B.cCol V x τ).over (C.R.paletteReal.live B.support) :=
  (shows_cCol C V B.toSpec x h).over B.x

lemma cRow_over (r : V.obj.ι → ℂ) (h : τ = 1 ∨ τ = 2) :
    (B.cRow V r τ).over (C.R.paletteReal.live B.support) :=
  (shows_cRow C V B.toSpec r h).over B.x

end Bead

namespace Pool

open Pack

variable {C : Context} (P : Pool C) (V : Primary)

/-! ## Packing -/

lemma has_cMass (x : ℂ) :
    P.patchS.real.Has P.patchS.real
      (fun n => (P.trial n).cMass x) (P.cMass x) :=
  P.has_thetaHom (.const _ x)

lemma has_cCol (x : V.obj.ι → ℂ) :
    P.patchS.real.Has (P.patchD V).real
      (fun n => (P.trial n).cCol V x) (P.cCol V x) :=
  Patch.Has.sum Finset.univ (fun i _ => (P.has_cMass (x i)).comp (P.has_psiInv V i))

lemma has_cRow (r : V.obj.ι → ℂ) :
    (P.patchD V).real.Has P.patchS.real
      (fun n => (P.trial n).cRow V r) (P.cRow V r) :=
  Patch.Has.sum Finset.univ (fun i _ => (P.has_psi V i).comp (P.has_cMass (r i)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
