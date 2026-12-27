module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.FormalDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaImpl.AlphaImpl


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log P5.Lie
local notation "Ω" => AlgebraicClosure ℚ
local notation "Sect" => LocallyConstant ArchSector ℂ

variable {C : Context} (B : Bead C)

/-- Formal ring action. Preserves unit for the relevant multiplicities. -/
public noncomputable def formalMap (τ : ℕ) : Formal →ₙₐ[ℚ] End (B.S τ).rational := by
  exact AlphaImpl.formalMap B τ

public theorem formalMap_one {τ} (h : τ = 1 ∨ τ = 2) :
    B.formalMap τ 1 = 1 := by
  exact AlphaImpl.formalMap_one B h

@[expose] public section

/-- Action by a formal scalar (e.g., a formal lift for interpolation).
Convention throughout: multiplicity one or two. -/
def formal (z : Formal) (τ : ℕ := 1) : (B.S τ).rational ⟶ (B.S τ).rational :=
  (B.formalMap τ z).coeHom

@[reassoc] lemma formal_short (z) :
    B.formal z 2 ≫ B.shortS.rational = B.shortS.rational ≫ B.formal z := by
  exact AlphaImpl.formal_short B z

def alphaMap (τ : ℕ) : Ω →ₙₐ[ℚ] End (B.S τ).rational :=
  (B.formalMap τ).comp (Formal.canon : Ω →ₙₐ[ℚ] Formal)

/-- Arithmetic action of algebraic numbers. -/
def alpha (z : Ω) (τ : ℕ := 1) : (B.S τ).rational ⟶ (B.S τ).rational :=
  (B.alphaMap τ z).coeHom


lemma alpha_eq (z τ) : B.alpha z τ = B.formal (Formal.canon z) τ := rfl

@[reassoc] lemma alpha_short (z) :
    B.alpha z 2 ≫ B.shortS.rational = B.shortS.rational ≫ B.alpha z :=
  B.formal_short (Formal.canon z)

def realAlphaMap (τ : ℕ) : Ω →ₙₐ[ℚ] End (B.S τ).real :=
  let Φ := (Raw.baseChange C.R.W.archAQ).mapEndRingHom (B.S τ).rational
  (Φ.toRatAlgHom : End (B.S τ).rational →ₙₐ[ℚ] End (B.S τ).real).comp (B.alphaMap τ)

def thetaMap (τ : ℕ) : Sect →ₙₐ[ℝ] End (B.S τ).real :=
  ArchSector.extendAction (B.realAlphaMap τ)

/-- Sector scalar action in real realization. -/
def theta (φ : Sect) (τ : ℕ := 1) : (B.S τ).real ⟶ (B.S τ).real :=
  (B.thetaMap τ φ).coeHom

lemma theta_eval (x τ) :
    B.theta (ArchSector.eval x) τ =
      (Raw.baseChange C.R.W.archAQ).map (B.alpha x τ) :=
  congrArg End.coeHom (ArchSector.extendAction_eval (B.realAlphaMap τ) x)


@[simp] lemma formal_zero (τ) : B.formal 0 τ = 0 :=
  congrArg End.coeHom (map_zero (B.formalMap τ))

lemma formal_add (x y τ) :
    B.formal (x+y) τ = B.formal x τ + B.formal y τ :=
  congrArg End.coeHom (map_add (B.formalMap τ) x y)

lemma formal_smul (r : ℚ) (x : Formal) (τ) :
    B.formal (r • x) τ = r • B.formal x τ :=
  congrArg End.coeHom (map_smul (B.formalMap τ) r x)

lemma formal_mul (x y τ) :
    B.formal (x*y) τ = B.formal x τ ≫ B.formal y τ := by
  rw [mul_comm]
  exact congrArg End.coeHom (map_mul (B.formalMap τ) y x)

lemma formal_one {τ} (h : τ = 1 ∨ τ = 2) : B.formal 1 τ = 𝟙 _ :=
  congrArg End.coeHom (B.formalMap_one h)

@[simp] lemma alpha_zero (τ) : B.alpha 0 τ = 0 :=
  congrArg End.coeHom (map_zero (B.alphaMap τ))

lemma alpha_add (x y τ) :
    B.alpha (x+y) τ = B.alpha x τ + B.alpha y τ :=
  congrArg End.coeHom (map_add (B.alphaMap τ) x y)

lemma alpha_smul (r : ℚ) (x : Ω) (τ) :
    B.alpha (r • x) τ = r • B.alpha x τ :=
  congrArg End.coeHom (map_smul (B.alphaMap τ) r x)

lemma alpha_mul (x y τ) :
    B.alpha (x*y) τ = B.alpha x τ ≫ B.alpha y τ := by
  rw [mul_comm]
  exact congrArg End.coeHom (map_mul (B.alphaMap τ) y x)

lemma alpha_one {τ} (h : τ = 1 ∨ τ = 2) : B.alpha 1 τ = 𝟙 _ := by
  rw [alpha_eq, map_one, formal_one _ h]

@[simp] lemma theta_zero (τ) : B.theta 0 τ = 0 :=
  congrArg End.coeHom (map_zero (B.thetaMap τ))

lemma theta_add (x y τ) :
    B.theta (x+y) τ = B.theta x τ + B.theta y τ :=
  congrArg End.coeHom (map_add (B.thetaMap τ) x y)

lemma theta_smul (r : ℝ) (x : Sect) (τ) :
    B.theta (r • x) τ = r • B.theta x τ :=
  congrArg End.coeHom (map_smul (B.thetaMap τ) r x)

lemma theta_mul (x y τ) :
    B.theta (x*y) τ = B.theta x τ ≫ B.theta y τ := by
  rw [mul_comm]
  exact congrArg End.coeHom (map_mul (B.thetaMap τ) y x)

lemma theta_one {τ} (h : τ = 1 ∨ τ = 2) : B.theta 1 τ = 𝟙 _ := by
  rw [← map_one ArchSector.eval, theta_eval, alpha_one _ h]
  exact (Raw.baseChange _).map_id _

/-- To intertwine the action, it suffices to do so over algebraic scalars. -/
lemma theta_intertwine (B' : Bead C) {τ τ'}
    (f : (B.S τ).real ⟶ (B'.S τ').real)
    (h : ∀ x, (Raw.baseChange C.R.W.archAQ).map (B.alpha x τ) ≫ f =
      f ≫ (Raw.baseChange C.R.W.archAQ).map (B'.alpha x τ'))
    (φ : Sect) : B.theta φ τ ≫ f = f ≫ B'.theta φ τ' := by
  induction φ using ArchSector.eval_induction with
  | eval => rw [theta_eval, theta_eval]; exact h _
  | add _ _ k l =>
    rw [theta_add, theta_add, Preadditive.add_comp, Preadditive.comp_add, k, l]
  | smul _ _ k => rw [theta_smul, theta_smul, Linear.smul_comp, Linear.comp_smul, k]

@[reassoc] lemma theta_short (φ) :
    B.theta φ 2 ≫ B.shortS.real = B.shortS.real ≫ B.theta φ := by
  refine B.theta_intertwine B _ (fun x => ?_) φ
  change _ ≫ (Raw.baseChange C.R.W.archAQ).map B.shortS.rational =
    (Raw.baseChange C.R.W.archAQ).map B.shortS.rational ≫ _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, alpha_short]

@[reassoc] lemma alpha_formal (x z τ) :
    B.alpha x τ ≫ B.formal z τ = B.formal z τ ≫ B.alpha x τ := by
  rw [alpha_eq, ← formal_mul, ← formal_mul, mul_comm]

@[reassoc] lemma theta_formal (φ z τ) :
    B.theta φ τ ≫ (Raw.baseChange C.R.W.archAQ).map (B.formal z τ) =
      (Raw.baseChange C.R.W.archAQ).map (B.formal z τ) ≫ B.theta φ τ := by
  refine B.theta_intertwine B _ (fun x => ?_) φ
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, alpha_formal]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
