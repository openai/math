module
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import Mathlib.LinearAlgebra.Determinant

/-! Tangent frames under scalar changes. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open Module

lemma det_semi {R S M N ι : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Fintype ι] [DecidableEq ι] {φ : R →+* S}
    (b : Basis ι R M) (c : Basis ι S N) (σ : M →ₛₗ[φ] N) (v : ι → M) :
    c.det (σ ∘ v) = c.det (σ ∘ b) * φ (b.det v) := by
  simp only [Basis.det_apply, RingHom.map_det, ← Matrix.det_mul]
  congr 1
  ext i j
  conv_lhs => rw [Basis.toMatrix_apply, Function.comp_apply, ← b.sum_repr (v j), map_sum]
  simp [map_sum, map_smulₛₗ, Matrix.mul_apply, Basis.toMatrix_apply, mul_comm]

open Scheme.Hom

variable {X S : Scheme.{0}} {R T : Type} [CommRing R] [CommRing T]
  [IsLocalRing R] [IsLocalRing T] {f : X ⟶ S} {x : X.pt R} {y : X.pt T} {n : ℕ}

def Frame (b : Basis (Fin n) R (f.Tangent x)) : Prop :=
  ∀ {T : Type} [CommRing T] [IsLocalRing T] {y : X.pt T}
    (φ : R →+* T) (e : x.map φ = y),
    ∃ c : Basis (Fin n) T (f.Tangent y), ∀ i, f.tangentMap φ e (b i) = c i

lemma Frame.map {b : Basis (Fin n) R (f.Tangent x)} (hb : Frame b)
    (φ : R →+* T) (e : x.map φ = y) :
    ∃ c : Basis (Fin n) T (f.Tangent y), Frame c ∧ ∀ i, f.tangentMap φ e (b i) = c i := by
  obtain ⟨c,hc⟩ := hb φ e
  refine ⟨c,?_,hc⟩
  intro _ _ _ z ψ e'
  obtain ⟨d,hd⟩ := hb (ψ.comp φ) ((x.map_map ..).symm.trans
    (show (x.map φ).map ψ = z by rw [e,e']))
  exact ⟨d, fun i => by rw [← hc, tangentMap_tangentMap, hd]⟩

lemma exists_frame (h : f.SmoothAt x.support) :
    ∃ (n : ℕ) (b : Basis (Fin n) R (f.Tangent x)), Frame b := by
  obtain ⟨z,r,c⟩ := h.exists_chart_raw
  let l := LinearEquiv.ofBijective (f.tangentEval x _) c.bijective_tangentEval
  refine ⟨_, (Pi.basisFun ..).map l.symm, ?_⟩
  intro T _ _ y φ e
  have sp : y.support ⤳ x.support := e ▸ x.specializes_support_map φ
  have c' := ((c.eventually z r).filter_mono sp).self_of_nhds
  let l' := LinearEquiv.ofBijective (f.tangentEval y _) c'.bijective_tangentEval
  refine ⟨(Pi.basisFun ..).map l'.symm, fun i => ?_⟩
  rw [Basis.map_apply, Basis.map_apply]
  apply l'.injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  have u (v) : l' (f.tangentMap φ e v) j = φ (l v j) :=
    tangentMap_raw_of_reg φ e v _ (r j)
  rw [u, LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
