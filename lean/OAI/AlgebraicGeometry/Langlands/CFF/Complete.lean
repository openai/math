module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Generates
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients

/-! # Universal affinoid over a finite type algebra with strict bounds -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]

variable {R : Type} [CommRing R] [Algebra k R] {ι : Type} [Finite ι]

variable (k) in
structure Completes (x : ι → R) (c : ι → K) (e : R →+* A) : Prop where
  commutes a : e (algebraMap k R a) = algebraMap K A (algebraMap k K a)
  generates : Affinoid.Generates (Algebra.ofId K A) (fun i => c i • e (x i))
  lift {B : Type} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B] (f : R →+* B)
    (hc : ∀ a, f (algebraMap k R a) = algebraMap K B (algebraMap k K a))
    (hb : ∀ i, PowerBounded (c i • f (x i))) :
    ∃ g : A →ₐ[K] B, ∀ r, g (e r) = f r

open MvPolynomial

theorem completes (x : ι → R) (hx : Algebra.adjoin k (range x) = ⊤)
    (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    ∃ (B : AffinoidAlg K) (e : R →+* B), Completes k x c e := by
  let p := (aeval x : MvPolynomial ι k →ₐ[k] R).toRingHom
  have pC a : p (C a) = algebraMap k R a := by simp [p]
  have pX i : p (X i) = x i := by simp [p]
  have ps : Function.Surjective p := by
    change Function.Surjective (aeval (R := k) x)
    rwa [← AlgHom.range_eq_top, Algebra.adjoin_range_eq_range_aeval (R := k) x |>.symm]
  let g : MvPolynomial ι k →+* TateAlg ι K :=
    eval₂Hom ((algebraMap K _).comp (algebraMap k K))
      (fun i => (c i)⁻¹ • TateAlg.X i)
  have gC a : g (C a) = algebraMap K _ (algebraMap k K a) := by simp [g]
  have gX i : g (X i) = (c i)⁻¹ • TateAlg.X i := by simp [g]
  let I := Ideal.map g (RingHom.ker p)
  have := Affinoid.isClosed K I
  let q := Ideal.Quotient.mkₐ K I
  have eq : RingHom.ker p ≤ RingHom.ker (q.toRingHom.comp g) :=
    fun _ hu => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem g hu)
  let e := p.liftOfSurjective ps ⟨_, eq⟩
  have eap u : e (p u) = q (g u) := RingHom.liftOfSurjective_comp_apply ..

  suffices Completes k x c e from ⟨.of K _, e, this⟩
  constructor
  · intro a
    rw [← pC, eap, gC, q.commutes]
  · refine ⟨q, Ideal.Quotient.mk_surjective, q.commutes, fun i => ?_⟩
    dsimp only
    rw [← pX, eap, gX, map_smul, smul_inv_smul₀ (hc i)]
  intro B _ _ _ _ f fc fb
  let l := TateAlg.eval K _ fb
  have hl : l.toRingHom.comp g = f.comp p := by
    refine ringHom_ext (fun a => ?_) (fun i => ?_)
    · change l (g _) = f (p _)
      rw [gC, pC, fc, l.commutes]
    · change l (g _) = f (p _)
      rw [gX, pX, map_smul, TateAlg.eval_X, inv_smul_smul₀ (hc i)]
  have hl' u : l (g u) = f (p u) := DFunLike.congr_fun hl u
  have hi : I ≤ RingHom.ker l := by
    refine Ideal.map_le_iff_le_comap.mpr (fun u (hu : p u = 0) => ?_)
    change l (g u) = 0
    rw [hl', hu, map_zero]
  refine ⟨Ideal.Quotient.liftₐ I l hi, ?_⟩
  intro r
  obtain ⟨u, rfl⟩ := ps r
  rw [eap]
  exact hl' _

end OAI.AlgebraicGeometry.Langlands.CFF
