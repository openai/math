module

public import OAI.ArithmeticGeometry.FunctionField.EtaleCohomology
public import OAI.ArithmeticGeometry.FunctionField.LineBundles
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# OAI.ArithmeticGeometry.FunctionField: Tate for divisors

Surjectivity of the rational cycle class map in dimension at most two.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
namespace OAI.ArithmeticGeometry.FunctionField

open Abelian
open scoped TensorProduct

variable {X Y : Scheme.{0}}

def unitMap (f : X ⟶ Y) : Γ(Y, ⊤)ˣ →* Γ(X, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

def et (U : X.Opens) : X.Etale :=
  MorphismProperty.Over.mk _ U.ι inferInstance

def leEt {U V : X.Opens} (h : U ≤ V) : et U ⟶ et V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

def etUnit {U : X.Opens} : Γ(X, U)ˣ →* Γ((et U).left, ⊤)ˣ :=
  Units.map (U.ι.appLE U ⊤ (by simp)).hom.toMonoidHom

structure Gm (X : Scheme.{0}) where
  sheaf : EtSh X
  sections (U : X.Etale) :
    sheaf.obj.obj (op U) ≃+ Additive Γ(U.left, ⊤)ˣ
  res {U V : X.Etale} (f : U ⟶ V) (s : sheaf.obj.obj (op V)) :
    (sections U (sheaf.obj.map f.op s)).toMul = unitMap f.left (sections V s).toMul

/-- An extension representing the line in H¹(G_m).
Lifts of 1 differ by the transition functions. -/
structure Extension (g : Gm X) (L : Line X) where
  E : EtSh X
  incl : g.sheaf ⟶ E
  proj : E ⟶ (Const X).obj (small ℤ)
  zero : incl ≫ proj = 0
  ses : (ShortComplex.mk incl proj zero).ShortExact
  lift (i : X) : E.obj.obj (op (et (L.U i)))
  one (i : X) : proj.hom.app _ (lift i) = generator (small ℤ) _ ⟨1⟩
  diff (i j : X) :
    E.obj.map (leEt (inf_le_right (a := L.U i))).op (lift j) -
      E.obj.map (leEt inf_le_left).op (lift i) =
    incl.hom.app _ ((g.sections _).symm (.ofMul (etUnit (L.g i j))))

/-- Adic H² with Tate twist 1, and divisor cycle class (first Chern
class) defined using Kummer short exact sequences. -/
structure Kummer (P : Picard) (ℓ : ℕ) [Fact ℓ.Prime] extends Adic ℓ 2 where
  g (X : Scheme.{0}) : Gm X
  incl (X : Scheme.{0}) (n : ℕ) : F X n ⟶ (g X).sheaf
  zero (X : Scheme.{0}) (n : ℕ) :
    incl X n ≫ (ℓ^n • 𝟙 _) = 0
  mono (X : Scheme.{0}) (n : ℕ) : Mono (incl X n)
  kernel (X : Scheme.{0}) (n : ℕ) :
    (ShortComplex.mk _ _ (zero X n)).Exact
  ses {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) (n : ℕ) :
    (ShortComplex.mk _ _ (zero X n)).ShortExact
  transition (X : Scheme.{0}) (n : ℕ) :
    lower X n ≫ incl X n = ℓ • incl X (n+1)
  canonical {X Y : Scheme} (f : X ⟶ Y) (n : ℕ) (U : Y.Etale)
      (s : (F Y n).obj.obj (op U)) :
    ((g X).sections _ ((incl X n).hom.app _
        ((invImage f).onSections (coeff f n) U s))).toMul =
      unitMap (pullback.fst U.hom f)
        ((g Y).sections U ((incl Y n).hom.app _ s)).toMul

  picIso (X : Scheme.{0}) : P.Pic X ≃+ H (g X).sheaf 1
  picIso_cl {X : Scheme} (L : Line X) :
    ∃ e : Extension (g X) L, picIso X (P.cl L) = e.ses.extClass

  c1 {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) : P.Pic X →+ HZ X
  c1_proj {X : Scheme} (h : IsUnit (ℓ : Γ(X, ⊤))) (x : P.Pic X) (n : ℕ) :
    proj n (c1 h x) = (picIso X x).comp (ses h n).extClass rfl

-- Geometric base change and Galois action

variable {k : Type} [Field k] (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω] [Algebra k Ω]

abbrev bar :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))

variable {Ω}

/-- id × Spec σ -/
def galMap (σ : Gal(Ω/k)) : bar f Ω ⟶ bar f Ω :=
  pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (𝟙 _)
    (by simp)
    (by rw [Category.comp_id, ← Spec.map_comp]
        congr 1
        ext x
        exact (σ.commutes x).symm)

/-- Geometric Frobenius: inverse q-power. -/
def geometric (k Ω : Type) [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] :
    Gal(Ω/k) :=
  letI := Fintype.ofFinite k
  (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω).symm

variable {ℓ : ℕ} [Fact ℓ.Prime] {P : Picard}

include f in
omit [Fact ℓ.Prime] in
lemma unit (h : (ℓ : k) ≠ 0) : IsUnit (ℓ : Γ(X, ⊤)) := by
  simpa using (isUnit_iff_ne_zero.mpr h).map
    (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom)

def Kummer.c1Q (T : Kummer P ℓ) (h : IsUnit (ℓ : Γ(X, ⊤))) :
    P.Pic X →+ T.HQ X :=
  (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] _ 1).toAddMonoidHom.comp (T.c1 h)

variable (Ω)

/-- Integral cycle class map to geometric cohomology. -/
def cycleZ (T : Kummer P ℓ) (h : (ℓ : k) ≠ 0) :
    ℤ_[ℓ] ⊗[ℤ] P.Pic X →ₗ[ℤ_[ℓ]] T.HZ (bar f Ω) :=
  T.pullZ (pullback.fst _ _) ∘ₗ LinearMap.liftBaseChange ℤ_[ℓ] (T.c1 (unit f h)).toIntLinearMap

/-- Rational cycle class map to geometric cohomology. -/
def cycleQ (T : Kummer P ℓ) (h : (ℓ : k) ≠ 0) :
    ℚ_[ℓ] ⊗[ℤ] P.Pic X →ₗ[ℚ_[ℓ]] T.HQ (bar f Ω) :=
  T.pullQ (pullback.fst _ _) ∘ₗ LinearMap.liftBaseChange ℚ_[ℓ] (T.c1Q (unit f h)).toIntLinearMap

/-! ## OAI.ArithmeticGeometry.FunctionField -/

def Surface : Prop :=
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleQ f Ω T h) =
      {x | T.pullQ (galMap f (geometric k Ω)) x = x}

end OAI.ArithmeticGeometry.FunctionField
