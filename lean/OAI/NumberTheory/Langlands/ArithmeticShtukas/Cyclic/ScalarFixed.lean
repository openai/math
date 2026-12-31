module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Equivariance
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Fixed scalars on the scheme fiber

Elementary proof of the needed linear reductivity. Every function
lies in the image of a finite-dimensional representation modeled
on an inner product space where adjoints stay in the group.
Invariant functions lift from that image, by orthogonality.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step WithLp
open scoped Matrix InnerProductSpace

variable {n : ℕ} {E : Type} (O : Coordinate n E)
  (θ : Equiv.Perm E) (s : D n E ℂ)

private def dagger (g : D n E ℂ) := transD (mapD (starRingEnd ℂ) g)

/-- Belongs to a finite-dimensional piece with adjoints. -/
private def Small (a : O) : Prop :=
  ∃ (V : Type) (_inst : NormedAddCommGroup V) (_inst : InnerProductSpace ℂ V)
    (_inst : FiniteDimensional ℂ V)
    (T : D n E ℂ → V → V)
    (L : V →ₗ[ℂ] O)
    (x : V),
    (∀ g y z, ⟪y, T g z⟫_ℂ = ⟪T (dagger g) y, z⟫_ℂ) ∧
    (∀ g y, L (T g y) = changeArg O θ g⁻¹ (L y)) ∧
    L x = a

private lemma small_add {a b : O} (ha : Small O θ a) (hb : Small O θ b) :
    Small O θ (a + b) := by
  obtain ⟨V,_,_,_,T,L,x,hT,hL,rfl⟩ := ha
  obtain ⟨U,_,_,_,T',L',x',hT',hL',rfl⟩ := hb
  refine ⟨WithLp 2 (V × U),inferInstance,inferInstance,inferInstance,
    fun g y => toLp 2 (T g y.fst,T' g y.snd),
    (L.coprod L').comp (WithLp.linearEquiv 2 ℂ _).toLinearMap,
    toLp 2 (x,x'),fun g y z => ?_,fun g y => ?_, rfl⟩
  · exact congrArg₂ (·+·) (hT ..) (hT' ..)
  · exact (congrArg₂ (·+·) (hL ..) (hL' ..)).trans (map_add ..).symm

private def row (A : Word n E) : EuclideanSpace ℂ (Idxs A) →ₗ[ℂ] Mat A [] ℂ where
  toFun x := Matrix.of fun _ j => x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma small_term (i j : Idxs ([] : Word n E)) (W) (f : Mat (loopWord θ W) [] ℂ) :
    Small O θ (term O θ W f i j) := by
  let A := loopWord θ W
  let T (g) (x : EuclideanSpace ℂ (Idxs A)) := toLp 2 (x.ofLp ᵥ* rho A g)
  refine ⟨_,_,_,inferInstance,T,(Matrix.entryLinearMap ℂ O i j).comp
    ((term O θ W).comp (row A)), toLp 2 (f i), fun g x y => ?_,fun g x => ?_,?_⟩
  · have e : rho A (dagger g) = (rho A g)ᴴ := by
      rw [dagger,rho_transD]
      exact congrArg Matrix.transpose (map_rho _ _ (starRingEnd ℂ)).symm
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
    unfold T
    rw [ofLp_toLp,ofLp_toLp,e,Matrix.star_vecMul,Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec]
  · have e := gauge_term O θ g⁻¹ W (row A x)
    rw [gauge,rho_nil,inv_inv,extend_one,Matrix.one_mul,Matrix.one_mul] at e
    exact Matrix.ext_iff.mpr e.symm i j
  · change term O θ W (row A _) i j = _
    rw [show row A (toLp 2 (f i)) = f from
      Matrix.ext fun p _ => by rw [p.eq_empty.trans i.eq_empty.symm]; rfl]

private lemma small_all [NeZero n] (a : O) : Small O θ a := by
  suffices ∀ u : Vec ([] : Word n E) O, Small O θ (u .empty .empty) from
    this (Matrix.of fun _ _ => a)
  exact term_induction O θ (fun _ _ => small_add _ _) (small_term _ _ _ _)

public theorem Coordinate.constant [NeZero n] (a : O.Fiber θ s)
    (ha : ∀ g, O.move θ s g a = a) :
    a = algebraMap ℂ _ (O.value θ s a) := by
  obtain ⟨b,hb⟩ : ∃ b, O.specialize θ s b = a := Ideal.Quotient.mk_surjective _
  obtain ⟨V,_,_,_,T,L,x,d,h,rfl⟩ := small_all O θ b
  let P := (O.specialize θ s).toLinearMap.comp L
  have moveP g y : P (T g y) = O.move θ s g (P y) := congrArg (O.specialize θ s) (h g y)
  have hx : x ∈ LinearMap.ker P ⊔ (LinearMap.ker P)ᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have e : P z = a := by
    rw [← zero_add (P z), ← LinearMap.mem_ker.mp hy,← map_add]
    exact hb
  have hz' (g) : T g z = z := by
    have k : T g z - z ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker,map_sub,moveP,e,ha,sub_self]
    have k' : T (dagger g) (T g z - z) ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker,moveP,LinearMap.mem_ker.mp k,map_zero]
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℂ),inner_sub_right,d,hz _ k',hz _ k,sub_self]

  have inv : O.Invariant θ (L z) := by
    intro g u
    have eq := eval_changeArg O θ g⁻¹ u (L z)
    rw [← h,hz',inv_inv] at eq
    exact eq.symm
  change O.specialize θ s (L z) = a at e
  rw [← e,O.value_specialize,O.specialize_eq θ s inv]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
