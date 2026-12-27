module

public import OAI.NumberTheory.BirchSwinnertonDyer.Represent
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Finite étale algebras and represented webs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

structure Bark (R : Type) [CommRing R] where
  S : Type
  [ring : CommRing S]
  [alg : Algebra R S]
  [finite : Module.Finite R S]
  [et : Algebra.Etale R S]

namespace Bark
attribute [instance] ring alg finite et
open Plate CategoryTheory

variable {R T : Type} [CommRing R] [CommRing T]
variable (X Y : Bark R)

abbrev A := algebraMap R X.S
lemma cov : X.A.IsEtCover := .algebra_map
abbrev web := X.cov.web
lemma rep : X.web.Representable := X.cov.representable

abbrev Leaf := X.web.F

instance (a) : Fintype (X.Leaf a) :=
  @Fintype.ofFinite _ (X.rep.finite a)

lemma leaf_A {a} (x : X.Leaf a) (r : R) : x.1 (X.A r) = a r :=
  DFunLike.congr_fun x.2 r

lemma leaf_smul {a} (x : X.Leaf a) (r : R) (s : X.S) : x.1 (r • s) = a r * x.1 s := by
  rw [Algebra.smul_def, map_mul, X.leaf_A]

lemma cast_val {a b} (h : a = b) (x : X.Leaf a) : (X.web.cast h x).1 = x.1 := by cases h; rfl

abbrev ofCover {f : R →+* T} (hf : f.IsEtCover) : Bark R where
  S := T
  alg := f.toAlgebra
  finite := hf.1
  et := hf.2

lemma exists_iso {E : Web R} (he : E.Representable) :
    ∃ X : Bark R, Nonempty (E ≅ X.web) :=
  let ⟨_,_,_,hf,e⟩ := he
  ⟨ofCover hf,e⟩

def hom (f : X.S →ₐ[R] Y.S) : Y.web ⟶ X.web :=
  X.cov.webHom Y.cov f.toRingHom f.comp_algebraMap

lemma hom_full (hr : Ardy R) (u : Y.web ⟶ X.web) : ∃ f, u = X.hom Y f := by
  obtain ⟨i,hi,h⟩ := X.cov.webHom_full hr Y.cov u
  exact ⟨{ i with commutes' := DFunLike.congr_fun hi }, h⟩

open Common
structure Push (i : R →+* T) (X : Bark R) (Y : Bark T) where
  j : X.S →+* Y.S
  sq : RingPushout X.A i j Y.A

lemma exists_push (i : R →+* T) : ∃ Y, Nonempty (Push i X Y) := by
  obtain ⟨_,_,j,_,sq⟩ := RingPushout.exists_ET X.A i
  exact ⟨ofCover (sq.isEtCover X.cov),⟨⟨j,sq⟩⟩⟩

namespace Push
variable {i : R →+* T} {X : Bark R} {Y : Bark T} (p : Push i X Y)

lemma j_A (r : R) : p.j (X.A r) = Y.A (i r) := DFunLike.congr_fun p.sq.comm r

def iso : Y.web ≅ X.web.bc i := X.cov.webPushout p.sq

/-- Restrict sheet points. -/
def pull {b : T →+* ℂ} {a : R →+* ℂ} (e : b.comp i = a) : Y.Leaf b ≃ X.Leaf a :=
  (Web.isoApp p.iso b).trans (X.web.cast e)

lemma pull_val {b : T →+* ℂ} {a : R →+* ℂ} (e : b.comp i = a) (y : Y.Leaf b) :
    (p.pull e y).1 = y.1.comp p.j := by cases e; rfl

end Push

open TensorProduct Module
private lemma interp {V : Type} [CommRing V] [Algebra ℂ V]
    {I : Type} [Fintype I] (h : I → V →ₐ[ℂ] ℂ) (hi : Function.Injective h)
    (c : I → ℂ) : ∃ x, ∀ i, h i x = c i := by
  classical
  have pair (i j : I) : ∃ x, h i x = 1 ∧ (i ≠ j → h j x = 0) := by
    by_cases e : i = j
    · exact ⟨1,map_one _,fun ne => (ne e).elim⟩
    obtain ⟨y,hy⟩ : ∃ y, h i y ≠ h j y := by
      by_contra! con; exact e (hi (AlgHom.ext con))
    refine ⟨(h i y - h j y)⁻¹ • (y - algebraMap ℂ V (h j y)), ?_, fun _ => ?_⟩
    · simp [sub_ne_zero.mpr hy]
    · simp
  choose x hd hx using pair
  refine ⟨∑ i, c i • ∏ j, x i j, fun k => ?_⟩
  rw [map_sum, Finset.sum_eq_single k _ (by simp)]
  · simp [hd]
  · intro i _ ne
    rw [map_smul, map_prod, Finset.prod_eq_zero (Finset.mem_univ k) (hx i k ne), smul_zero]

lemma fiber_eval (a : R →+* ℂ) :
    letI := a.toAlgebra
    ∃ e : (ℂ ⊗[R] X.S) ≃ₐ[ℂ] (X.Leaf a → ℂ),
      ∀ s (x : X.Leaf a), e (1 ⊗ₜ[R] s) x = x.1 s := by
  let := a.toAlgebra
  let V := ℂ ⊗[R] X.S
  let h (x : X.Leaf a) : V →ₐ[ℂ] ℂ := Algebra.TensorProduct.lift (.id ..)
    { x.1 with commutes' := X.leaf_A x } fun _ _ => .all ..
  have he x s : h x (1 ⊗ₜ[R] s) = x.1 s := by
    unfold h; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hi : Function.Injective h := by
    rintro x y eq
    exact Subtype.ext (RingHom.ext fun s => by rw [← he, ← he, eq])
  have hs : Function.Surjective h := by
    intro f
    let f' := (f.restrictScalars R).comp Algebra.TensorProduct.includeRight
    refine ⟨⟨f'.toRingHom,f'.comp_algebraMap⟩,?_⟩
    ext s
    exact he _ s
  let φ := AlgHom.pi h
  have bij : Function.Bijective φ := by
    constructor
    · let g := Algebra.FormallyEtale.equivPiOfIsSepClosed ℂ V
      intro x y e
      refine g.injective (funext fun i => ?_)
      obtain ⟨s,ei⟩ := hs ((Pi.evalAlgHom ℂ _ i).comp g.toAlgHom)
      have ex : h s x = h s y := congrFun e s
      rw [ei] at ex; exact ex
    · intro c
      obtain ⟨x,hx⟩ := interp h hi c
      exact ⟨x,funext hx⟩
  exact ⟨AlgEquiv.ofBijective φ bij, fun s x => he x s⟩

variable {I : Type*} (d : Basis I R X.S) (a : R →+* ℂ)

lemma fiber_basis : ∃ b : Basis I ℂ (X.Leaf a → ℂ),
    ∀ i (x : X.Leaf a), b i x = x.1 (d i) := by
  let := a.toAlgebra
  obtain ⟨e,he⟩ := X.fiber_eval a
  refine ⟨(d.baseChange ℂ).map e.toLinearEquiv, fun i x => ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply]
  exact he _ _

def crown : Basis I ℂ (X.Leaf a → ℂ) := (X.fiber_basis d a).choose

lemma crown_apply (i : I) (x : X.Leaf a) : X.crown d a i x = x.1 (d i) :=
  (X.fiber_basis d a).choose_spec i x

variable [Fintype I]

lemma eval_eq_sum (s : X.S) (x : X.Leaf a) :
    x.1 s = ∑ i, a (d.repr s i) * x.1 (d i) := by
  simpa only [map_sum,X.leaf_smul] using (congrArg x.1 (d.sum_repr s)).symm

lemma crown_repr (s : X.S) (i : I) :
    (X.crown d a).repr (fun x => x.1 s) i = a (d.repr s i) := by
  have e : (fun x : X.Leaf a => x.1 s) = ∑ i, a (d.repr s i) • X.crown d a i := by
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, X.crown_apply, smul_eq_mul] using X.eval_eq_sum d a s x
  rw [e, (X.crown d a).repr_sum_self]

def traceFn : X.S →ₗ[R] R := ∑ i, (d.coord i).comp (LinearMap.mulLeft R (d i))

lemma trace_apply (s : X.S) : X.traceFn d s = ∑ i, d.repr (d i * s) i := by
  rw [traceFn, LinearMap.sum_apply]; rfl

private lemma diag_trace {J : Type*} [Fintype J] (b : Basis I ℂ (J → ℂ)) (v : J → ℂ) :
    ∑ i, b.coord i (b i * v) = ∑ j, v j := by
  classical
  let δ (j : J) : J → ℂ := Pi.single j 1
  have row i : b.coord i (b i * v) = ∑ j, b.repr (δ j) i * b i j * v j := by
    have e : b i * v = ∑ j, (b i j * v j) • δ j := by
      funext k
      simp [δ, Pi.single_apply]
    rw [e,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,Basis.coord_apply]
    ring
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h : ∑ i, b.repr (δ j) i * b i j = δ j j := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (b.sum_repr (δ j)) j
  rw [← Finset.sum_mul, h]
  simp [δ]

lemma trace_eval (s : X.S) :
    a (X.traceFn d s) = ∑ x : X.Leaf a, x.1 s := by
  let v : X.Leaf a → ℂ := fun x => x.1 s
  rw [X.trace_apply,map_sum]
  refine Eq.trans ?_ (diag_trace (X.crown d a) v)
  apply Finset.sum_congr rfl
  intro i _
  rw [← X.crown_repr, Basis.coord_apply]
  congr 2
  funext x
  rw [Pi.mul_apply, map_mul, X.crown_apply]

lemma leaf_zero_of_trace (s : X.S) (h : ∀ y, X.traceFn d (y*s) = 0)
    (x : X.Leaf a) : x.1 s = 0 := by
  classical
  have row (i : I) : ∑ y : X.Leaf a, y.1 (d i) * y.1 s = 0 := by
    simpa only [map_mul,h,map_zero] using (X.trace_eval d a (d i * s)).symm
  let δ : X.Leaf a → ℂ := Pi.single x 1
  have e y : δ y = ∑ i, (X.crown d a).repr δ i * y.1 (d i) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, X.crown_apply] using
      congrFun ((X.crown d a).sum_repr δ).symm y
  calc
    x.1 s = ∑ y, δ y * y.1 s := by simp [δ, Pi.single_apply]
    _ = 0 := by
      simp_rw [e, Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, row, mul_zero, Finset.sum_const_zero]

variable {J : Type*} (v : J → R →+* ℂ) (hv : ∀ r, (∀ j, v j r = 0) → r = 0)

include d hv in
lemma zero_of_eval (s : X.S) (h : ∀ j (x : X.Leaf (v j)), x.1 s = 0) : s = 0 := by
  refine d.repr.injective (Finsupp.ext fun i => ?_)
  rw [map_zero,Finsupp.zero_apply]
  refine hv _ fun j => ?_
  rw [← X.crown_repr, show (fun x : X.Leaf (v j) => x.1 s) = 0 from funext (h j)]
  simp

include hv in
lemma zero_of_trace (s : X.S) (h : ∀ y, X.traceFn d (y*s) = 0) : s = 0 :=
  X.zero_of_eval d v hv s fun _ => X.leaf_zero_of_trace d _ s h

lemma leaf_ext (x y : X.Leaf a) (h : ∀ i, x.1 (d i) = y.1 (d i)) : x = y :=
  Subtype.ext (RingHom.ext fun s => by rw [X.eval_eq_sum d a s x,X.eval_eq_sum d a s y]; simp_rw [h])

end Bark
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
