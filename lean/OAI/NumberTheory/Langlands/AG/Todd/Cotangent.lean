module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic
public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
Test for cotangent modules by the functor-of-points characterization. We work relative to a
field (everything here also works over other bases). As usual, the cotangent module at an
A-point means pullback of the cotangent sheaf to Spec A.
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

variable {k : Type} [CommRing k]
variable (A B C : CommAlgCat.{0} k)
  (M N P : Type)
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [AddCommGroup P] [Module C P]

/-- Square-zero extension (commutative). -/
def Sq : CommAlgCat.{0} k :=
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ ↦ rfl⟩
  letI := ((TrivSqZeroExt.inlHom A M).comp (algebraMap k A)).toAlgebra
  CommAlgCat.of k (TrivSqZeroExt A M)

namespace Sq

variable {A M}

def pair (a : A) (m : M) : Sq A M := (a, m)
def fst (v : Sq A M) : A := TrivSqZeroExt.fst (M := M) v
def snd (v : Sq A M) : M := TrivSqZeroExt.snd (R := A) v

lemma ext {x y : Sq A M} (h : fst x = fst y) (e : snd x = snd y) : x = y :=
  Prod.ext h e

@[simp] lemma fst_pair (a : A) (m : M) : fst (pair a m) = a := rfl
@[simp] lemma snd_pair (a : A) (m : M) : snd (pair a m) = m := rfl
@[simp] lemma fst_zero : fst (0 : Sq A M) = 0 := rfl
@[simp] lemma snd_zero : snd (0 : Sq A M) = 0 := rfl
@[simp] lemma fst_one : fst (1 : Sq A M) = 1 := rfl
@[simp] lemma snd_one : snd (1 : Sq A M) = 0 := rfl
@[simp] lemma fst_add (x y : Sq A M) : fst (x + y) = fst x + fst y := rfl
@[simp] lemma snd_add (x y : Sq A M) : snd (x + y) = snd x + snd y := rfl
@[simp] lemma fst_mul (x y : Sq A M) : fst (x * y) = fst x * fst y := rfl
@[simp] lemma snd_mul (x y : Sq A M) : snd (x * y) = fst x • snd y + fst y • snd x := rfl
@[simp] lemma fst_algebraMap (a : k) : fst (algebraMap k (Sq A M) a) = algebraMap k A a := rfl
@[simp] lemma snd_algebraMap (a : k) : snd (algebraMap k (Sq A M) a) = 0 := rfl

variable (A M)

def π : Sq A M ⟶ A := ConcreteCategory.ofHom
  { toFun := fst
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    commutes' _ := rfl }

def ι : A ⟶ Sq A M := ConcreteCategory.ofHom
  { toFun := fun a ↦ pair a 0
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := by apply ext <;> simp
    map_mul' _ _ := by apply ext <;> simp
    commutes' _ := rfl }

@[simp] lemma π_apply (v : Sq A M) : π A M v = fst v := rfl
@[simp] lemma ι_apply (v : A) : ι A M v = pair v 0 := rfl

variable {A B M N}

variable (φ : A ⟶ B) (g : M →ₛₗ[(φ.hom : A →+* B)] N)

def map : Sq A M ⟶ Sq B N := ConcreteCategory.ofHom
  { toFun := fun x ↦ pair ((φ.hom : A →+* B) (fst x)) (g (snd x))
    map_zero' := by apply ext <;> simp
    map_one' := by apply ext <;> simp
    map_add' _ _ := by apply ext <;> simp
    map_mul' _ _ := by apply ext <;> simp [g.map_smulₛₗ]
    commutes' _ := by apply ext; exact φ.hom.commutes _; simp }

lemma map_π : map φ g ≫ π _ _ = π _ _ ≫ φ := by ext; rfl

lemma map_ι : ι _ _ ≫ map φ g = φ ≫ ι _ _ := by
  ext a
  exact ext rfl (g.map_zero)

@[simp] lemma fst_map (v : Sq A M) : fst (map φ g v) = φ (fst v) := rfl
@[simp] lemma snd_map (v : Sq A M) : snd (map φ g v) = g (snd v) := rfl

variable {C P}
lemma map_comp
    (ψ : B ⟶ C) (h : N →ₛₗ[(ψ.hom : B →+* C)] P) (ρ : A ⟶ C) (hρ : φ ≫ ψ = ρ)
    (e : M →ₛₗ[(ρ.hom : A →+* C)] P) (he : ∀ x, h (g x) = e x) :
    map φ g ≫ map ψ h = map ρ e := by
  subst hρ
  ext v
  exact ext rfl (he _)

end Sq

variable {A B C M N P} {X : Space k} {x : X A}

/-- `M` corepresents tangent vectors at x, universally. -/
def IsCotangent (x : X A) (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ dx : X (Sq A M), X.map (Sq.π _ _) dx = x ∧
    ∀ {B} (φ : A ⟶ B) {N : Type} [AddCommGroup N] [Module B N] (y : X (Sq B N)),
      X.map (Sq.π _ _) y = X.map φ x →
      ∃! g : M →ₛₗ[(φ.hom : A →+* B)] N, X.map (Sq.map φ g) dx = y

namespace IsCotangent

lemma bc (hx : IsCotangent x M) (φ : A ⟶ B) {f : M →ₛₗ[(φ.hom : A →+* B)] N}
    (hf : IsBC f) : IsCotangent (X.map φ x) N := by
  obtain ⟨dx, hd, h⟩ := hx
  refine ⟨X.map (Sq.map φ f) dx, ?_, ?_⟩
  · rw [← X.map_comp, Sq.map_π, X.map_comp, hd]
  intro C ψ P _ _ y hy
  rw [← X.map_comp] at hy
  obtain ⟨g, hg, un⟩ := h (φ ≫ ψ) y hy
  let : RingHomCompTriple (φ.hom : A →+* B) (ψ.hom : B →+* C)
    ((φ ≫ ψ).hom : A →+* C) := ⟨rfl⟩
  obtain ⟨l, hl⟩ := hf.exists_liftₛₗ (ψ.hom : B →+* C) g
  refine ⟨l, ?_, fun l' hl' ↦ ?_⟩
  · dsimp only
    rw [← X.map_comp, Sq.map_comp φ f ψ l _ rfl g hl]
    exact hg
  · have : l'.comp f = g := by
      apply un
      rw [← Sq.map_comp φ f ψ l' _ rfl _ (fun _ ↦ rfl), X.map_comp]
      exact hl'
    apply hf.ext
    intro m
    rw [hl, ← this]
    rfl

variable {W : Type} [AddCommGroup W] [Module A W]

lemma equiv (hx : IsCotangent x M) (e : M ≃ₗ[A] W) : IsCotangent x W := by
  rw [← X.map_id x]
  exact hx.bc (𝟙 A) (IsBC.equiv e)

lemma unique (hx : IsCotangent x M) (hw : IsCotangent x W) : Nonempty (M ≃ₗ[A] W) := by
  obtain ⟨dx, hd, h⟩ := hx
  obtain ⟨dy, he, e⟩ := hw
  rw [← X.map_id x] at hd he
  obtain ⟨(f : M →ₗ[A] W), hf, -⟩ := h _ _ he
  obtain ⟨(g : W →ₗ[A] M), hg, -⟩ := e _ _ hd
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩
  · apply (e _ _ he).unique
    · change X.map (Sq.map (𝟙 A) g ≫ Sq.map (𝟙 A) f) _ = _
      rw [X.map_comp, hg, hf]
    · exact X.map_id dy
  · apply (h _ _ hd).unique
    · change X.map (Sq.map (𝟙 A) f ≫ Sq.map (𝟙 A) g) _ = _
      rw [X.map_comp, hf, hg]
    · exact X.map_id dx

end IsCotangent
end OAI.NumberTheory.Langlands.AG.Todd
