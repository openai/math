module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Smooth.IntegralClosure
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Normalizing along an étale map, algebra

For an étale algebra B over a normal Noetherian domain A, its
subalgebra C of integral elements is finite and a product of normal
domains. Indeed C can also be computed in B ⊗ K (relative integral
closure commutes with étale base change applied to A ⊂ K).
Then use separability.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open TensorProduct Function

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

def Pieces (C : Type u) [CommRing C] : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (D : ι → Type u)
    (_ : ∀ i, CommRing (D i)) (_ : ∀ i, IsDomain (D i)) (_ : ∀ i, IsIntegrallyClosed (D i)),
    Nonempty (C ≃+* ∀ i, D i)


private def Sat [Algebra A B] [Algebra A C] (f : C →ₐ[A] B) :=
  Injective f ∧ ∀ b, IsIntegral A b → ∃ c, f c = b

private lemma sat_map [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
    [IsIntegrallyClosedIn C B] :
    Sat (IsScalarTower.toAlgHom A C B) :=
  ⟨IsIntegralClosure.algebraMap_injective C C B,
    fun _ h => IsIntegrallyClosedIn.isIntegral_iff.mp h.tower_top⟩

private lemma Sat.comp {D : Type u} [CommRing D] [Algebra A D]
    [Algebra A B] [Algebra A C] {f : C →ₐ[A] B} {g : B →ₐ[A] D}
    (hg : Sat g) (hf : Sat f) : Sat (g.comp f) := by
  refine ⟨hg.1.comp hf.1, fun d hd => ?_⟩
  obtain ⟨b,rfl⟩ := hg.2 d hd
  obtain ⟨c,rfl⟩ := hf.2 b ((isIntegral_algHom_iff g hg.1).mp hd)
  exact ⟨c,rfl⟩

private lemma pi_aux [Algebra A C] [Algebra.IsIntegral A C]
    {ι : Type u} [Finite ι] (L : ι → Type u) [∀ i, Field (L i)] [∀ i, Algebra A (L i)]
    [∀ i, Module.Finite A (integralClosure A (L i))]
    (hn : ∀ i, IsIntegrallyClosed (integralClosure A (L i)))
    (f : C →ₐ[A] ∀ i, L i) (h : Sat f) :
    Module.Finite A C ∧ Pieces C := by
  let D (i : ι) := integralClosure A (L i)
  let q := AlgHom.pi (A := fun i => D i) fun i =>
    let a := (Pi.evalAlgHom A L i).comp f
    a.codRestrict (D i) fun x => (Algebra.IsIntegral.isIntegral (R := A) x).map a
  let v : (∀ i, D i) →ₐ[A] (∀ i, L i) := AlgHom.pi fun i =>
    (D i).val.comp (Pi.evalAlgHom A _ i)
  have inj : Injective q := fun _ _ eq => h.1 (congrArg v eq)
  have surj : Surjective q := by
    intro x
    obtain ⟨c,hc⟩ := h.2 (v x) ((Algebra.IsIntegral.isIntegral (R := A) x).map v)
    exact ⟨c,funext fun i => Subtype.ext (congrFun hc i)⟩
  let z := AlgEquiv.ofBijective q ⟨inj,surj⟩
  exact ⟨.equiv z.symm.toLinearEquiv, ι, inferInstance, fun i => D i,
    inferInstance, inferInstance, hn, ⟨z.toRingEquiv⟩⟩

variable [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

private lemma et_aux [Algebra A C] [Algebra.IsIntegral A C]
    [Algebra A B] [Algebra.Etale A B]
    [Algebra C B] [IsScalarTower A C B] [IsIntegrallyClosedIn C B] :
    Module.Finite A C ∧ Pieces C := by
  let K := FractionRing A
  have := OAI.NumberTheory.Transcendence.Shared.isIntegrallyClosedIn_baseChange_of_smooth A B K
  obtain ⟨ι,_,L,_,_,e,h⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K (K ⊗[A] B)).mp
    inferInstance
  let (i : ι) : Algebra A (L i) := ((algebraMap K (L i)).comp (algebraMap A K)).toAlgebra
  have (i : ι) : IsScalarTower A K (L i) := .of_algebraMap_eq' rfl
  have (i : ι) := (h i).1
  have (i : ι) := (h i).2
  have (i : ι) := IsIntegralClosure.finite A K (L i) (integralClosure A (L i))
  let v := (Algebra.TensorProduct.comm A B K).trans (e.restrictScalars A)
  have hv : Sat v.toAlgHom := ⟨v.injective, fun x _ => v.surjective x⟩
  exact pi_aux L (fun i => integralClosure.isIntegrallyClosedOfFiniteExtension K) _
    ((hv.comp (sat_map (C := B))).comp sat_map)

/-- Finiteness and normality, with the normalization characterized by
integrality and relative integral closedness. -/
lemma etale_pieces (f : A →+* C) (g : C →+* B)
    (hf : f.IsIntegral) (het : (g.comp f).Etale)
    (hi : letI := g.toAlgebra; IsIntegrallyClosedIn C B) :
    f.Finite ∧ Pieces C := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : Algebra.IsIntegral A C := ⟨hf⟩
  have : Algebra.Etale A B := het
  have : IsScalarTower A C B := .of_algebraMap_eq' rfl
  change IsIntegrallyClosedIn C B at hi
  exact et_aux (B := B)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
