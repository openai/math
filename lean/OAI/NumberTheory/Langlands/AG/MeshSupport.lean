module

public import OAI.NumberTheory.Langlands.AG.Net
public import OAI.NumberTheory.Langlands.AG.BComplex.Nakayama
import OAI.NumberTheory.Langlands.AG.StalkFlat
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.Locally

/-!
# Support via the net
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open BComplex Space Mesh

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {A B : CommAlgCat.{0} k}


private lemma detect_zero {R S : Type} [Field R] [CommRing S] [Nontrivial S]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {f : M →ₛₗ[σ] N} (hf : IsBC f) {m} (h : f m = 0) : m = 0 := by
  let b := Module.Free.chooseBasis R M
  apply b.repr.injective
  rw [map_zero]
  ext i
  apply σ.injective
  exact (hf.lift_apply (σ.toSemilinearMap.comp (b.coord i)) m).symm.trans (by simp [h])

namespace WPerf

variable (P : WPerf X G.steps)

lemma zero_local [IsLocalRing A] {s : Set X.Pt} (hp : P.Supp s) (x : X A)
    (hx : point x (IsLocalRing.closedPoint A) ∉ s) : (P.obj x).IsZero := by
  let R := IsLocalRing.ResidueField A
  let ψ : A ⟶ CommAlgCat.of k R :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A R)
  have e : primeMap ψ ⊥ = IsLocalRing.closedPoint A :=
    PrimeSpectrum.ext IsLocalRing.ker_residue
  have hy : (P.obj (X.map ψ x)).IsZero :=
    hp (Field.toIsField R) _ ⊥ (by rwa [point_map,e])
  exact (P.perf x).zero_of_residue (P.cart (G.step (x := x) (φ := ψ) rfl)) hy

variable [MeshFlatAPI k]

lemma zero_field (ha : IsField A) {x : X A} {p} {y : X B} {q}
    (e : point x p = point y q) (hy : (P.obj y).IsZero) : (P.obj x).IsZero := by
  let := ha.toField
  obtain ⟨K,_,_,φ,ψ,-,-,w⟩ := (point_eq_iff_field ..).mp e
  have hz := (P.cart (G.step w.symm)).target_zero hy
  have fl : (ring φ).Flat := by
    let := (ring φ).toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat A K))
  exact (P.perf x).zero_of_acyclic fun n a =>
    detect_zero (MeshFlatAPI.h_bc fl (P.cart (G.step rfl)) n) (hz.acyclic n _)

theorem mesh_support (h : G.CanNet) (s : Set X.Pt) :
    P.Supp s ↔ ∀ n, (P.net.H n).NetSupp s := by
  constructor
  · intro hp n A _ x hx
    exact ⟨fun a b =>
      ((P.zero_local hp x.val hx).acyclic n a).trans ((P.zero_local hp x.val hx).acyclic n b).symm⟩
  · intro hp A ha x p hx
    obtain ⟨_,y,hf,hs⟩ := h.atlas
    obtain ⟨t,ht⟩ := hs.pt (point x p)
    let z := (ofPoint y).app (stalkPoint t)
    have hz : Flat (ofPoint z) := by
      rw [← ofPoint_comp]
      exact (flat_ofStalk t).comp hf
    have e : point z (IsLocalRing.closedPoint _) = point x p := by
      rw [← ptMap_point,point_stalkPoint_closed,ht]
    apply P.zero_field ha e.symm
    exact (P.perf z).zero_of_acyclic fun n _ => (hp n ⟨z,hz⟩ (by rwa [e])).allEq ..

end WPerf
end OAI.NumberTheory.Langlands.AG
