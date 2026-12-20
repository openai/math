module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.KernelRank
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Primitive
/-!
# A criterion for identifying an Artin–Schreier kernel
-/

noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.VectorKernel
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.AGp.UVE

open UVBase

variable {k l K R : Type} [CommRing k] [CommRing l] [Field K]
    {A : AGp (Sp k)} {B : AGp (Sp l)} {s : k →+* K} {t : l →+* K}
    (U : A.UVE) (g : HomOver B t U.E s)
    [CommRing R] [Algebra K R]
    {p : ℕ} {a : Fin U.n → Fin U.n → K}

/-!
Writing f for p g, g restricts to a map from ker f into the vector part. A weakly
universal point for this map.
-/

private structure Solution (x : B.atPt ((algebraMap K R).comp t))
    (w : Fin U.n → R) : Prop where
  eq : g.pt (algebraMap K R) x = U.i _ w
  universal {T : Type} [CommRing T] [Algebra K T] y v :
    g.pt (algebraMap K T) y = U.i _ v →
      ∃ φ : R →ₐ[K] T, B.mapPt _ (over t φ.comp_algebraMap) x = y

private lemma exists_solution {d : ℕ} (hr : ((U.p.atOver s).comp g).KernelRank d) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Module.Finite K R),
      Module.finrank K R = d ∧ ∃ x, ∃ w : Fin U.n → R, Solution U g x w := by
  obtain ⟨R,_,_,hf,hd,x,hx,hun⟩ := hr
  obtain ⟨w,hw⟩ := (U.exact _ (g.pt _ x)).mp hx
  refine ⟨R,_,_,hf,hd,x,w,hw.symm,?_⟩
  intro T _ _ y v hy
  exact (hun y ((U.exact _ _).mpr ⟨v,hy.symm⟩)).exists

namespace Solution

variable {T : Type} [CommRing T] [Algebra K T]
    {U} {g}
    {x : B.atPt ((algebraMap K R).comp t)} {w : Fin U.n → R} (sol : Solution U g x w)

include sol

private lemma natural (φ : R →ₐ[K] T) :
    g.pt (algebraMap K T) (B.mapPt _ (over t φ.comp_algebraMap) x) =
      U.i _ (φ ∘ w) := by
  rw [g.naturality' _ φ.comp_algebraMap, sol.eq, mapPt_i]
  rfl

private lemma univ (y) (v) (h : g.pt (algebraMap K T) y = U.i _ v) :
    ∃ φ : R →ₐ[K] T, B.mapPt _ (over t φ.comp_algebraMap) x = y ∧ φ ∘ w = v := by
  obtain ⟨φ,rfl⟩ := sol.universal y v h
  rw [sol.natural] at h
  exact ⟨φ,rfl,U.inj _ h⟩

private lemma augmented : ∃ e : R →ₐ[K] K, ∀ i, e (w i) = 0 := by
  obtain ⟨e,_,he⟩ := sol.univ (T := K) 0 0 (by simp)
  exact ⟨e,congrFun he⟩

private lemma comul : ∃ d : R →ₐ[K] R ⊗[K] R, ∀ i,
    d (w i) = w i ⊗ₜ 1 + 1 ⊗ₜ w i := by
  let l : R →ₐ[K] R ⊗[K] R := Algebra.TensorProduct.includeLeft
  let r : R →ₐ[K] R ⊗[K] R := Algebra.TensorProduct.includeRight
  have h := congr_arg₂ (· + ·) (sol.natural l) (sol.natural r)
  rw [← map_add, ← map_add] at h
  obtain ⟨d,_,hd⟩ := sol.univ _ _ h
  exact ⟨d,congrFun hd⟩

private lemma independent (hg : ((U.p.atOver s).comp g).FPSurj) :
    LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  suffices v = 0 by exact congrFun this
  refine U.restriction_faithful g hg v ?_
  intro D _ i y z hy
  let := i.toAlgebra
  obtain ⟨φ,_,rfl⟩ := sol.univ y z hy
  have e := congrArg φ hv
  rw [map_sum,map_zero] at e
  simp only [map_mul,AlgHom.commutes,Algebra.smul_def] at e
  exact e

end Solution

/-- The map on kernels solves the given Artin–Schreier system.
If the degree is right, then every solution comes from a unique
point of the kernel. -/
public lemma unique_solution [CharP K p] (hp : 1 < p)
    (hr : ((U.p.atOver s).comp g).KernelRank (p ^ U.n))
    (hg : ((U.p.atOver s).comp g).FPSurj)
    (solves : ∀ {D : Type} [CommRing D] [Algebra K D] y v,
      g.pt (algebraMap K D) y = U.i _ v → Solves p a v)
    {T : Type} [CommRing T] [Algebra K T]
    (v : Fin U.n → T) (hv : Solves p a v) :
    ∃! y, g.pt (algebraMap K T) y = U.i _ v := by
  obtain ⟨R,_,_,_,hd,y,w,sol⟩ := exists_solution U g hr
  obtain ⟨d,hΔ⟩ := sol.comul
  obtain ⟨e,he⟩ := sol.augmented
  obtain ⟨f,hf⟩ := primitive_equiv d w hΔ (sol.independent hg) e he hp (by simpa) a
    (solves y w sol.eq)
  obtain ⟨φ,hφ⟩ := exists_map a v hv
  let ψ := φ.comp f.symm.toAlgHom
  have hψ : ψ ∘ w = v := by
    funext i
    simp [← hf, ψ, hφ]
  refine ⟨B.mapPt _ (over t ψ.comp_algebraMap) y, ?_, fun z h => ?_⟩
  · dsimp only
    rw [sol.natural,hψ]
  · obtain ⟨η,rfl,hη⟩ := sol.univ z v h
    suffices η = ψ by subst η; rfl
    apply (AlgHom.cancel_right (f := f.toAlgHom) f.surjective).mp
    apply OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.VectorKernel.ext
    intro i
    change η (f _) = ψ (f _)
    rw [hf]
    exact congrFun (hη.trans hψ.symm) i

end OAI.NumberTheory.Transcendence.AGp.UVE
