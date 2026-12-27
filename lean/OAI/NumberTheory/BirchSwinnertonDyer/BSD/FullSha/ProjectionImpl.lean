module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Geo.Coefficients

/-!
# Regular integer projection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter



open AlgebraicGeometry CategoryTheory

namespace Surface

lemma exists_model_regular (X : Surface) {J : Type} {A : J → X.I → ℤ}
    (h : PS.Regular X.emb A) :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* X.K) (M : X.Model f),
      Algebra.FiniteType ℤ R ∧ PS.Regular M.emb A := by
  let D := RingNet.finStageNet ℤ X.K
  obtain ⟨i,⟨M⟩⟩ := (X.eventually_model D).exists
  have : PS.Regular (M.emb.bc _) A := M.comm ▸ h.pull M.e.hom.space
  have : QuasiCompact M.G.space.scheme.hom := show QuasiCompact M.G.scheme.hom from inferInstance
  obtain ⟨j,hj⟩ := ((D.tailBase i).eventually_regular ‹_›).exists
  exact ⟨_,_,_, M.bc (D.map j.le) (D.ι_map _),
    j.val.subalg.fg_iff_finiteType.mp j.val.fg,hj⟩

end Surface


namespace Seed

open AlgebraicGeometry CategoryTheory Geo MvPolynomial

variable (X : Surface)

private lemma coord_unit {ι : Type} {S : Type} [CommRing S] [IsLocalRing S]
    {x : PS.Point ι S} {v} (h : x.Coords v) : ∃ i, IsUnit (v i) :=
  let ⟨i,hi⟩ := x.exists_inChart
  ⟨i,(h.inChart_iff i).mp hi⟩

lemma projection_impl : ∃ p : Projection X, ∀ᶠ q in cofinite, p.Good q := by
  have : IsClosedImmersion X.emb.scheme.left := X.closed
  obtain ⟨A,h⟩ : ∃ A : Fin (X.g+1) → X.I → ℤ, PS.Regular X.emb A :=
    PS.exists_regular X.emb
  let p := fun i => ∑ j, C (A i j) * MvPolynomial.X j
  let P := fun i => map (Int.castRingHom Qbar) (p i)
  have pe (i) (z) : (P i).eval z = (fun j => (A i j : Qbar)) ⬝ᵥ z := by
    simp [P,p,dotProduct]
  refine ⟨⟨P,?_,?_,?_,?_⟩,?_⟩
  · intro i
    exact IsHomogeneous.map (show (p i).IsHomogeneous 1 from
      (homogeneousSubmodule _ _ _).sum_mem (fun _ _ => isHomogeneous_C_mul_X ..)) _
  · intro i m
    unfold P
    rw [coeff_map]
    exact intCast_mem _ _
  · exact fun i => small_of_integral _ (fun m => by
      unfold P
      rw [coeff_map]
      exact isIntegral_algebraMap)
  · intro x z hz
    obtain ⟨i,hi⟩ := coord_unit (h.coords hz)
    exact ⟨i, by rw [pe]; exact hi.ne_zero⟩

  · obtain ⟨_,_,_,M,_,g⟩ := X.exists_model_regular h
    filter_upwards [M.eventually_pod] with q h u x z hz
    obtain ⟨D⟩ := h u
    obtain ⟨_,w,_,c,rfl⟩ := D.exists_coords _ hz
    obtain ⟨i,hi⟩ := coord_unit (g.coords c)
    refine ⟨i,?_⟩
    change u.abs ((P i).eval _) = _
    rw [pe]
    simpa only [dotProduct,map_sum,map_mul,map_intCast,Function.comp_apply] using (u.unit_VR _).mp hi

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
