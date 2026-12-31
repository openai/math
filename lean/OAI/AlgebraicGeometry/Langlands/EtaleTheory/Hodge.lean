module
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HodgeTrace
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
# Filtered Hodge cohomology: API

`Hodge` is a placeholder for the functorial data needed here from
algebraic de Rham cohomology with its Hodge filtration on smooth proper
varieties in characteristic zero. Includes (filtered) base change
but not yet any finiteness. Provides an instance `HodgeTrace` by
literal trace on the graded piece; we will establish finiteness
for the fields of application.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Function
open scoped TensorProduct

structure Layers (K : Type) [Field K] where
  V : ModuleCat.{1} K
  fil : ℤ → Submodule K V
  anti : Antitone fil
  zero : fil 0 = ⊤

namespace Layers

variable {K L : Type} [Field K] [Field L] (D : Layers K)

def incl (a : ℤ) : D.fil (a+1) →ₗ[K] D.fil a := Submodule.inclusion (D.anti (by omega))

abbrev grade (a : ℤ) := D.fil a ⧸ LinearMap.range (D.incl a)

lemma finite (h : FiniteDimensional K (D.fil 0)) : FiniteDimensional K D.V := by
  rw [D.zero] at h
  exact Module.Finite.equiv (Submodule.topEquiv)

structure Arrow (τ : K →+* L) (E : Layers L) where
  fn : D.V →ₛₗ[τ] E.V
  mem : ∀ a x, x ∈ D.fil a → fn x ∈ E.fil a

abbrev Op := D.Arrow (RingHom.id _) D

variable {D} {E : Layers L} {τ : K →+* L}

namespace Arrow

def part (f : D.Arrow τ E) (a : ℤ) : D.fil a →ₛₗ[τ] E.fil a :=
  f.fn.restrict (fun _ => f.mem a _)

def Cartesian (f : D.Arrow τ E) : Prop :=
  letI := τ.toAlgebra
  ∀ a, ∃ e : L ⊗[K] (D.fil a) ≃ₗ[L] E.fil a,
    ∀ x, e (1 ⊗ₜ[K] x) = f.part a x

lemma Cartesian.span {f : D.Arrow τ E} (h : f.Cartesian) (a : ℤ) :
    E.fil a ≤ Submodule.span L (f.fn '' (D.fil a : Set D.V)) := by
  let := τ.toAlgebra
  obtain ⟨e,he⟩ := h a
  suffices ∀ z, (e z).val ∈ Submodule.span L (f.fn '' (D.fil a : Set D.V)) from
    fun x hx => by simpa using this (e.symm ⟨x,hx⟩)
  intro z
  induction z with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul u x =>
    rw [← mul_one u, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,x.property,rfl⟩)

end Arrow

namespace Op

variable (g : D.Op)

def onGrade (a : ℤ) : Module.End K (D.grade a) :=
  (LinearMap.range (D.incl a)).mapQ _ (g.part a) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨g.part _ x, rfl⟩)

def tr (a : ℤ) : K := LinearMap.trace K _ (g.onGrade a)

def trFil (a : ℤ) : K := LinearMap.trace K _ (g.part a)

lemma tr_eq [FiniteDimensional K D.V] (a : ℤ) :
    g.tr a = g.trFil a - g.trFil (a+1) := by
  obtain ⟨q,hq⟩ := (D.incl a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let p := g.part (a+1) ∘ₗ q
  have hp : p ∘ₗ D.incl a = g.part (a+1) := by
    rw [LinearMap.comp_assoc, hq]
    rfl
  let s := LinearMap.range (D.incl a)
  let r := s.liftQ (g.part a - D.incl a ∘ₗ p) (by
    rintro _ ⟨x,rfl⟩
    have hx := LinearMap.congr_fun hp x
    rw [LinearMap.comp_apply] at hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, hx]
    exact sub_self _)
  have hr : g.onGrade a = s.mkQ ∘ₗ r := by
    apply LinearMap.ext
    rintro x
    obtain ⟨x,rfl⟩ := s.mkQ_surjective x
    change s.mkQ _ = s.mkQ (g.part a x - D.incl a (p x))
    rw [map_sub, show s.mkQ (D.incl a (p x)) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩, sub_zero]
  unfold tr trFil
  rw [hr, LinearMap.trace_comp_comm']
  change LinearMap.trace K _ (g.part a - D.incl a ∘ₗ p) = _
  rw [map_sub, LinearMap.trace_comp_comm', hp]

lemma tr_zero {a : ℤ} (h : D.fil a ≤ D.fil (a+1)) : g.tr a = 0 := by
  have : Subsingleton (D.grade a) :=
    Submodule.Quotient.subsingleton_iff.mpr (top_unique (fun x _ => ⟨⟨_,h x.property⟩,rfl⟩))
  rw [tr, show g.onGrade a = 0 from Subsingleton.elim .., map_zero]

end Op

namespace Arrow.Cartesian

variable [FiniteDimensional L E.V] {f : D.Arrow τ E} (h : f.Cartesian)

include h

lemma fd : FiniteDimensional K D.V := by
  let := τ.toAlgebra
  obtain ⟨e,_⟩ := h 0
  let b := Module.Free.chooseBasis K (D.fil 0)
  have := Module.Finite.finite_basis ((b.baseChange L).map e)
  exact D.finite (.of_basis b)

lemma tr (u : D.Op) (v : E.Op)
    (g : ∀ x, f.fn (u.fn x) = v.fn (f.fn x)) (a : ℤ) :
    τ (u.tr a) = v.tr a := by
  have := h.fd
  rw [u.tr_eq, v.tr_eq, map_sub]
  suffices ∀ i, τ (u.trFil i) = v.trFil i by rw [this, this]
  intro i
  let := τ.toAlgebra
  obtain ⟨e,he⟩ := h i
  change algebraMap K L (LinearMap.trace _ _ (u.part i)) = LinearMap.trace _ _ (v.part i)
  rw [← LinearMap.trace_baseChange, ← LinearMap.trace_conj' _ e]
  apply congrArg
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  change e ((u.part i).baseChange L (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      map_smul, map_smul, LinearMap.baseChange_tmul, map_smul, map_smul, he, he]
    congr 1
    exact Subtype.ext (g x)

end Arrow.Cartesian

end Layers

/-- Data from filtered algebraic de Rham cohomology used here. -/
class Hodge where
  dR {K : Type} [Field K] [CharZero K] (X : Var K) (i : ℕ) : Layers K
  bound {K : Type} [Field K] [CharZero K] (X : Var K) (i : ℕ) :
    (dR X i).fil ((i : ℤ) + 1) = ⊥
  pull {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (X : Var K) (Y : Var L) (i : ℕ)
    (τ : K →+* L) (f : Y.obj.left ⟶ X.obj.left)
    (e : f ≫ X.obj.hom = Y.obj.hom ≫ sp τ) :
    (dR X i).Arrow τ (dR Y i)
  base {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (X : Var K) (Y : Var L) (i : ℕ)
    (τ : K →+* L) (f : Y.obj.left ⟶ X.obj.left)
    (sq : IsPullback f Y.obj.hom X.obj.hom (sp τ)) :
    (pull X Y i τ f sq.w).Cartesian
  comp {K L M : Type} [Field K] [Field L] [Field M] [CharZero K] [CharZero L] [CharZero M]
    (X : Var K) (Y : Var L) (Z : Var M) (i : ℕ)
    (τ : K →+* L) (f) (e) (υ : L →+* M) (g) (d) (r : K →+* M) (h) (b)
    (he : υ.comp τ = r) (hf : g ≫ f = h) (x) :
    (pull Y Z i υ g d).fn ((pull X Y i τ f e).fn x) = (pull X Z i r h b).fn x

namespace Hodge

variable [Hodge] {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]

def pullEnd (X : Var K) (i : ℕ) (g : End X.obj) : (dR X i).Op :=
  pull X X i (RingHom.id _) g.left (Over.w g)

lemma pullEnd_map (X : Var K) (Y : Var L) (i : ℕ)
    (τ : K →+* L) (f : Y.obj.left ⟶ X.obj.left)
    (e : f ≫ X.obj.hom = Y.obj.hom ≫ sp τ)
    (g : End X.obj) (h : End Y.obj) (hg : h.left ≫ f = f ≫ g.left)
    (x) :
    (pull X Y i τ f e).fn ((pullEnd X i g).fn x) =
      (pullEnd Y i h).fn ((pull X Y i τ f e).fn x) := by
  have d : (f ≫ g.left) ≫ X.obj.hom = Y.obj.hom ≫ sp τ := by
    rw [Category.assoc, Over.w, e]
  refine Eq.trans (comp X X Y i _ _ _ _ _ _ τ _ d rfl rfl x)
    (comp X Y Y i τ f e (RingHom.id _) h.left (Over.w h) τ _ d rfl hg x).symm

end Hodge

/-- Trace on the associated graded quotient. -/
abbrev hodgeTrace [Hodge] : HodgeTrace where
  grTrace X i a g := (Hodge.pullEnd X i g).tr a

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
