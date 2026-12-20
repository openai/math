module

public import OAI.ArithmeticGeometry.FunctionField.NeronModel
public import OAI.ArithmeticGeometry.FunctionField.LFunction

/-!
# Statement: Birch and Swinnerton-Dyer

Order, finiteness, and exact leading coefficient.
See also OAI.AlgebraicGeometry.FunctionFieldBSD.TheoremA in internal notation.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
namespace OAI.ArithmeticGeometry.FunctionField

open MonoidalCategory MonObj

/-! ## Tate–Shafarevich group, via étale cohomology -/

variable {B : Curve} [B.Generic] [B.Completions] (A : AV B.K)

abbrev Curve.Place.map (v : B.Place) : Spec (.of v.K) ⟶ Spec (.of B.K) :=
  Spec.map (CommRingCat.ofHom v.localization)

/-- The sheaf on the small étale site represented by A after base change. -/
structure Represented {S : Scheme.{0}} (i : S ⟶ Spec (.of B.K)) where
  sheaf : EtSh S
  sections (U : S.Etale) :
    sheaf.obj.obj (op U) ≃+ Additive (Over.mk (U.hom ≫ i) ⟶ A.obj)
  res {U V : S.Etale} (f : U ⟶ V) (s : sheaf.obj.obj (op V)) :
    (sections U (sheaf.obj.map f.op s)).toMul.left =
      f.left ≫ (sections V s).toMul.left

/-- Set up restriction maps. -/
structure Restrictions where
  globalA : Represented A (𝟙 _)
  localA (v : B.Place) : Represented A v.map
  inverseImage (v : B.Place) : InverseImage v.map
  coeff (v : B.Place) :
    (inverseImage v).star.obj globalA.sheaf ⟶ (localA v).sheaf
  canonical (v : B.Place) (U : (Spec (.of B.K)).Etale)
      (s : globalA.sheaf.obj.obj (op U)) :
    ((localA v).sections _ ((inverseImage v).onSections (coeff v) U s)).toMul.left =
      pullback.fst U.hom v.map ≫ (globalA.sections U s).toMul.left

  restriction (v : B.Place) : H globalA.sheaf 1 →+ H (localA v).sheaf 1
  pull (v : B.Place) (x : H globalA.sheaf 1) :
    restriction v x = (inverseImage v).pull (coeff v) 1 x

/-- Kernel of global to local. -/
abbrev Sha (R : Restrictions A) : AddSubgroup (H R.globalA.sheaf 1) :=
  ⨅ v, (R.restriction v).ker

/-! ## The theorem -/

def formula (R : Restrictions A) (D : AV B.K) (reg : ℝ)
    (M : Neron A) (V : VolumeData M) : ℝ :=
  (((Nat.card (Sha A R) : ℝ) * reg) /
    ((Nat.card A.tor : ℝ) * (Nat.card D.tor : ℝ))) *
    (B.q : ℝ) ^ V.χ *
    ∏ᶠ v : B.Place, (M.c v : ℝ)

/-- Birch and Swinnerton-Dyer for A. -/
structure Result (P : Picard) (d : B.Degrees P) (T : AllPrimes)
    (R : Restrictions A) (V : ∀ M : Neron A, VolumeData M) : Prop where
  sha : Finite (Sha A R)
  mw : Module.Finite ℤ A.points
  torsion : Finite A.tor

  dual : ∃ D F, Dual P A D F
  heights (D F) (e : Dual P A D F) :
    A.rank = D.rank ∧
    (∃! h, NT d A D F h) ∧
    (∀ h, NT d A D F h → ∃! reg, Regulator A D h reg)
  neron : Nonempty (Neron A)
  polynomials : ∃! pol, LocalPolynomials T A pol
  rational (pol) (e : LocalPolynomials T A pol) :
    ∃ n d, Continuation pol n d

  leading :
    ∀ D F, Dual P A D F →
    ∀ h, NT d A D F h →
    ∀ reg, Regulator A D h reg →
    ∀ pol, LocalPolynomials T A pol →
    ∀ num den, Continuation pol num den →
    ∀ M,
      Leading (L B num den) A.rank (formula A R D reg M (V M) : ℂ)

/-- For fixed base. -/
def ForBase (P : Picard) (T : AllPrimes) (B : Curve) [B.Generic] : Prop :=
  ∃ (_ : B.Completions) (d : B.Degrees P),
    (∀ v : B.Place, v.Setup) ∧
    ∀ A : AV B.K, ∃ R V, Result A P d T R V

def Birch : Prop :=
  ∃ (P : Picard) (T : AllPrimes),
    ∀ B : Curve,
    ∃ _ : B.Good,
      @ForBase P T B B.canonical

end OAI.ArithmeticGeometry.FunctionField
