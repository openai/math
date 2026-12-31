module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.Polynomial.Splits

import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import OAI.AlgebraicGeometry.Langlands.Berk.Gauss
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateFactorial
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateSplit
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Spectrally integral elements have bounded integral equations

Control the values of the minimal polynomial over a normal base by realizing
its roots over any point. Use the Gauss point of a Noether normalization to
deduce the result in the domain case; this suffices by prime ideal avoidance
for multiplicative sets.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands

open Polynomial

variable {A : Type*} [NormedCommRing A]

def PolyBound (p : A[X]) : Prop := ∀ i, ‖p.coeff i‖ ≤ 1

namespace PolyBound

lemma of_norm_le {p : A[X]} (h : ∀ i, ‖p.coeff i‖ ≤ 1) : PolyBound p := h

lemma map {B : Type*} [NormedCommRing B] {p : A[X]} (hp : PolyBound p)
    (f : A →+* B) (hf : ∀ a, ‖a‖ ≤ 1 → ‖f a‖ ≤ 1) : PolyBound (p.map f) := by
  intro i
  rw [coeff_map]
  exact hf _ (hp i)

lemma mul [IsUltrametricDist A] {p q : A[X]} (hp : PolyBound p) (hq : PolyBound q) :
    PolyBound (p * q) := by
  intro i
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ =>
    (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (hp _)).trans (hq _))

variable [NormOneClass A]

lemma one : PolyBound (1 : A[X]) := by
  intro i
  rw [coeff_one]
  split <;> simp

lemma X_sub_C {a : A} (ha : ‖a‖ ≤ 1) : PolyBound (X - C a) := by
  rintro (_ | _ | i)
  · simpa
  · simp
  · simp [coeff_X]

lemma of_roots {L : Type*} [NormedField L] [IsUltrametricDist L]
    {p : L[X]} (hp : p.Monic) (hs : p.Splits) (h : ∀ x, p.eval x = 0 → ‖x‖ ≤ 1) :
    PolyBound p := by
  rw [hs.eq_prod_roots, hp.leadingCoeff, map_one, one_mul]
  have he (x) (hx : x ∈ p.roots) : ‖x‖ ≤ 1 := h x ((mem_roots hp.ne_zero).mp hx)
  generalize p.roots = s at *
  induction s using Multiset.induction with
  | empty => simpa using (one (A := L))
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (X_sub_C (he x (by simp))).mul (ih fun y hy => he y (by simp [hy]))

end PolyBound
end OAI.AlgebraicGeometry.Langlands

namespace OAI.AlgebraicGeometry.Langlands.Berk

open Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

variable [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [Algebra A B]
  [IsScalarTower K A B] [Module.Finite A B] [FaithfulSMul A B]

lemma minpoly_coeff_le (x : Berk A) (b : B)
    (h : ∀ y, Berk.map (IsScalarTower.toAlgHom K A B) y = x → y b ≤ 1)
    (i : ℕ) : x ((minpoly A b).coeff i) ≤ 1 := by
  obtain ⟨L,_,_,_,_,g,hg,eq⟩ := x.exists_closed K
  let := g.toAlgebra
  rw [← eq, show g ((minpoly A b).coeff i) =
    ((minpoly A b).map (algebraMap A L)).coeff i by rw [coeff_map]; rfl]
  have hb : IsIntegral A b := Algebra.IsIntegral.isIntegral _
  refine PolyBound.of_roots ((minpoly.monic hb).map _) (IsAlgClosed.splits _) ?_ i
  intro z hz
  rw [eval_map, ← aeval_def] at hz
  obtain ⟨k,rfl⟩ := extend_eval (A := A) b z (by
    intro p hp
    obtain ⟨q,rfl⟩ := minpoly.isIntegrallyClosed_dvd hb hp
    rw [map_mul, hz, zero_mul])
  have : IsScalarTower K A L := .of_algebraMap_eq (fun c => (g.commutes c).symm)
  let f := IsScalarTower.toAlgHom K A B
  let j := k.restrictScalars K
  have je : j.comp f = g := DFunLike.ext _ _ (k.commutes)
  have jc : Continuous j := Affinoid.continuous_finite f
    (RingHom.finite_algebraMap.mpr inferInstance) j (by rwa [je])
  apply h (mapCont j jc (ofField L))
  ext a
  change ‖j.comp f a‖ = x a
  rw [je, eq]

end OAI.AlgebraicGeometry.Langlands.Berk

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]

private lemma bound_poly_inj {σ : Type*} [Finite σ] [IsDomain A]
    (f : TateAlg σ K →ₐ[K] A) (hf : f.Finite) (hi : Function.Injective f)
    (a : A) (ha : ∀ x : Berk A, x a ≤ 1) :
    ∃ p : (TateAlg σ K)[X], p.Monic ∧ PolyBound p ∧ p.eval₂ f.toRingHom a = 0 := by
  let := f.toAlgebra
  have : Module.Finite (TateAlg σ K) A := hf
  have : FaithfulSMul (TateAlg σ K) A := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  have : IsScalarTower K (TateAlg σ K) A := .of_algebraMap_eq (fun k => (f.commutes k).symm)
  refine ⟨minpoly (TateAlg σ K) a, minpoly.monic (Algebra.IsIntegral.isIntegral _), ?_, ?_⟩
  · exact Berk.minpoly_coeff_le (K := K) (Berk.gauss σ K) a (fun x _ => ha x)
  · exact minpoly.aeval _ _

lemma bound_poly {σ : Type*} [Finite σ]
    (f : TateAlg σ K →ₐ[K] A) (hf : f.Finite)
    (a : A) (ha : ∀ x : Berk A, x a ≤ 1) :
    ∃ p : (TateAlg σ K)[X], p.Monic ∧ PolyBound p ∧ p.eval₂ f.toRingHom a = 0 := by
  let S : Submonoid A :=
    { carrier := {b | ∃ p : (TateAlg σ K)[X],
        p.Monic ∧ PolyBound p ∧ p.eval₂ f.toRingHom a = b}
      one_mem' := ⟨1, monic_one, PolyBound.one, eval₂_one ..⟩
      mul_mem' := by
        rintro _ _ ⟨p,hp,h,rfl⟩ ⟨q,hq,k,rfl⟩
        exact ⟨_, hp.mul hq, h.mul k, eval₂_mul ..⟩ }
  change 0 ∈ S
  by_contra hn
  obtain ⟨I,hI,-,hd⟩ := Ideal.exists_le_prime_disjoint ⊥ S
    (Set.disjoint_left.mpr fun b he => (show b = 0 from he).symm ▸ hn)
  have := isClosed K I
  let q := Ideal.Quotient.mkₐ K I
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let r := TateAlg.renameEquiv K e.symm
  obtain ⟨d,g,-,-,hg,hfin,hi⟩ := TateAlg.normalization ((q.comp f).comp r.toAlgHom)
    (((AlgHom.Finite.of_surjective q Ideal.Quotient.mk_surjective).comp hf).comp
      (.of_surjective _ r.surjective))
  obtain ⟨p,hp,hb,he⟩ := bound_poly_inj _ hfin hi (q a) (fun x => ha (Berk.map q x))
  let k := (r.toAlgHom.comp g).toRingHom
  let p' := p.map k
  have h' : p'.eval₂ f.toRingHom a ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [hom_eval₂]
    dsimp only [p']
    rw [eval₂_map]
    exact he
  refine Set.disjoint_left.mp hd h' ⟨p', hp.map _, hb.map k ?_, rfl⟩
  intro x hx
  simpa [k,r,hg]

end OAI.AlgebraicGeometry.Langlands.Affinoid
