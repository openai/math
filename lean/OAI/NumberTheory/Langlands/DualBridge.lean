module

public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.PeterWeyl
import OAI.NumberTheory.Langlands.URep.UnitBasis
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Unitary dual

For compact groups `UDual G` parametrizes exactly the irreducible continuous
Hilbert-space unitary representations, up to unitary equivalence.
-/

open scoped InnerProductSpace
open ContinuousLinearMap

namespace OAI.NumberTheory.Langlands

variable {G E F : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma polar [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (σ : G →* F ≃ₗᵢ[ℂ] F)
    (e : E ≃ₗ[ℂ] F) (h : ∀ g x, e (ρ g x) = σ g (e x)) :
    ∃ f : E ≃ₗᵢ[ℂ] F, ∀ g x, f (ρ g x) = σ g (f x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let T := e.toLinearMap.toContinuousLinearMap
  let A := (adjoint T).comp T
  have hA : 0 ≤ A := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self T)
  have inner_A (x y) : ⟪A x, y⟫_ℂ = ⟪e x, e y⟫_ℂ := adjoint_inner_left ..
  let R g := (ρ g).toLinearEquiv.toLinearMap.toContinuousLinearMap
  have comm g : Commute A (R g) := by
    unfold Commute SemiconjBy
    ext x
    change A (ρ g x) = ρ g (A x)
    apply ext_inner_right ℂ
    intro z
    obtain ⟨y, rfl⟩ := (ρ g).surjective z
    rw [inner_A, h, h, (σ g).inner_map_map, (ρ g).inner_map_map, inner_A]
  let B := CFC.sqrt A
  have sq : B * B = A := CFC.sqrt_mul_sqrt_self _ hA
  have hb : adjoint B = B := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hn (x) : ‖B x‖ = ‖e x‖ := by
    have i : ⟪B x, B x⟫_ℂ = ⟪e x, e x⟫_ℂ := by
      rw [← adjoint_inner_left, hb, ← inner_A, ← sq]
      rfl
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, i]
  have hi : Function.Injective B := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    have := hn x
    rw [hx, norm_zero, eq_comm, norm_eq_zero] at this
    exact e.injective (by simpa)
  let k := LinearEquiv.ofInjectiveEndo B.toLinearMap hi
  have nk (x) : ‖(k.symm.trans e) x‖ = ‖x‖ := by
    obtain ⟨x, rfl⟩ := k.surjective x
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact (hn x).symm
  refine ⟨⟨_, nk⟩, fun g x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := k.surjective x
  have c : Commute B (R g) := (comm g).cfcₙ_nnreal _
  have ck : k (ρ g x) = ρ g (k x) := DFunLike.congr_fun c.eq x
  change e (k.symm (ρ g (k x))) = σ g (e (k.symm (k x)))
  rw [← ck, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

variable [TopologicalSpace G]

public lemma URep.cl_eq_iff_isometric (X Y : URep G) :
    X.cl = Y.cl ↔ ∃ e : X.Space ≃ₗᵢ[ℂ] Y.Space, ∀ g x, e (X.act g x) = Y.act g (e x) := by
  rw [URep.cl_eq_iff]
  constructor
  · rintro ⟨e⟩
    exact polar X.isom Y.isom e.toLinearEquiv
      (fun g x ↦ DFunLike.congr_fun (e.isIntertwining' g) x)
  · rintro ⟨e, h⟩
    exact ⟨.mk e.toLinearEquiv (fun g ↦ LinearMap.ext (h g))⟩

namespace UDual

/-- Irreducibility on a Hilbert space. -/
@[expose] public def Irred (ρ : G →* E ≃ₗᵢ[ℂ] E) : Prop :=
  Nontrivial E ∧ ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
    (∀ g x, x ∈ S → ρ g x ∈ S) → S = ⊥ ∨ S = ⊤

omit [TopologicalSpace G] in
private lemma transfer {ρ : G →* E ≃ₗᵢ[ℂ] E} {σ : G →* F ≃ₗᵢ[ℂ] F} (h : Irred ρ)
    (e : E ≃ₗᵢ[ℂ] F) (he : ∀ g x, e (ρ g x) = σ g (e x)) : Irred σ := by
  have := h.1
  refine ⟨e.injective.nontrivial, fun S hc hm ↦ ?_⟩
  let f := e.toLinearEquiv.toLinearMap
  have ho := h.2 (S.comap f) (hc.preimage e.continuous) (by
    intro g x hx
    change e (ρ g x) ∈ S
    rw [he]
    exact hm g _ hx)
  have hf : Function.Surjective f := e.surjective
  rcases ho with ho|ho
  · left
    rw [← Submodule.map_comap_eq_of_surjective hf S, ho, Submodule.map_bot]
  right
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  change x ∈ S.comap f
  rw [ho]; trivial

public lemma irred_urep (X : URep G) : Irred X.isom ↔ X.Simple := by
  unfold URep.Simple
  rw [X.rep.simple_iff]
  constructor
  · intro h
    refine ⟨Module.finrank_pos_iff.mpr h.1, fun S ↦ ?_⟩
    let T : Submodule ℂ X.Space := S.toSubmodule
    exact (h.2 T T.closed_of_finiteDimensional (fun g _ hx ↦ S.apply_mem_toSubmodule g hx)).imp
      (fun e ↦ Subrepresentation.toSubmodule_injective e)
      (fun e ↦ Subrepresentation.toSubmodule_injective e)
  · rintro ⟨hp, h⟩
    refine ⟨show Nontrivial X.rep from Module.finrank_pos_iff.mp hp, fun S _ hm ↦ ?_⟩
    let T : X.rep.Subrep := ⟨S, fun g {x} ↦ hm g x⟩
    exact (h T).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)

public lemma unitary_irred (X : UDual G) :
    Irred X.isom ∧ ∀ x, Continuous (fun g ↦ X.isom g x) :=
  ⟨(irred_urep _).mpr X.simple, X.urep.continuous_act⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompleteSpace E]
  (ρ : G →* E ≃ₗᵢ[ℂ] E)

private lemma finite (hc : ∀ x, Continuous (fun g ↦ ρ g x)) (h : Irred ρ) :
    FiniteDimensional ℂ E := by
  have := h.1
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  obtain ⟨x, hx, hn⟩ := mem_closure_iff.mp (dense_finite_orbit ρ hc y) {0}ᶜ
    isClosed_singleton.isOpen_compl hy
  let S := Submodule.span ℂ (Set.range (fun g ↦ ρ g x))
  have : FiniteDimensional ℂ S := hn
  have mem g : ρ g x ∈ S := Submodule.subset_span (Set.mem_range_self _)
  have sub g : S ≤ S.comap (ρ g).toLinearEquiv.toLinearMap := by
    rw [show S = _ from rfl, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have := mem (g * k)
    rw [map_mul] at this
    exact this
  rcases h.2 S S.closed_of_finiteDimensional (fun g _ hx ↦ sub g hx) with e|e
  · exact (hx (by simpa [e] using mem 1)).elim
  exact FiniteDimensional.of_surjective S.subtype
    (fun z ↦ ⟨⟨z, by simp [e]⟩, rfl⟩)

public theorem exists_unique_of_irred
    (hc : ∀ x, Continuous (fun g ↦ ρ g x)) (h : Irred ρ) :
    ∃! X : UDual G, ∃ e : E ≃ₗᵢ[ℂ] X.Space,
      ∀ g x, e (ρ g x) = X.isom g (e x) := by
  have := finite ρ hc h
  let r : G →* Module.End ℂ E :=
    { toFun := fun g ↦ (ρ g).toLinearEquiv.toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intros; rw [map_mul]; rfl }
  obtain ⟨Y, e, he⟩ := URep.exists_isometry r hc (fun g x ↦ (ρ g).norm_map x)
  change ∀ g x, e (ρ g x) = Y.act g (e x) at he
  have hs := (irred_urep Y).mp (transfer h e he)
  let X : UDual G := ⟨Y.cl, Y.cl_iso.simple.mpr hs⟩
  have cl : X.urep.cl = Y.cl := X.val.urep_cl
  obtain ⟨f, hf⟩ := (URep.cl_eq_iff_isometric ..).mp cl.symm
  refine ⟨X, ⟨e.trans f, fun g x ↦ (congrArg f (he g x)).trans (hf g _)⟩, ?_⟩
  rintro Z ⟨d, hd⟩
  have eq : Y.cl = Z.urep.cl := by
    rw [URep.cl_eq_iff_isometric]
    refine ⟨e.symm.trans d, fun g x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [← he, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    exact hd g _
  exact UDual.ext ((eq.trans Z.val.urep_cl).symm)

end UDual

end OAI.NumberTheory.Langlands
