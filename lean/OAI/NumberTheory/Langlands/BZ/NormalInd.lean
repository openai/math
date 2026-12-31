module

public import OAI.NumberTheory.Langlands.SmRep.MackeyBasic
public import OAI.NumberTheory.Langlands.SmRep.IsCoinv
import OAI.NumberTheory.Langlands.SmRep.Mackey
import OAI.NumberTheory.Langlands.SmRep.InductionExact

/-!
# Compact induction and coinvariants by a normal subgroup

Auxiliary to the geometric lemma. We use patching, so no ind-compactness hypothesis
is needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open SmRep _root_.Topology

variable {G S V : Type} [Group G] [TopologicalSpace G] [Group S] [TopologicalSpace S]
  [Group V] [TopologicalSpace V]
variable {u : V →ₜ* G}

lemma isIso_coinv {π : SmRep G} {χ : V →ₜ* ℂˣ} {j : S →ₜ* G} {σ τ : SmRep S}
    {p : π →ₗ[ℂ] σ} {q : π →ₗ[ℂ] τ} (hp : π.IsCoinv u χ p) (hq : π.IsCoinv u χ q)
    (ep : ∀ s x, p (π.ρ (j s) x) = σ.ρ s (p x))
    (eq : ∀ s x, q (π.ρ (j s) x) = τ.ρ s (q x)) :
    σ.IsIso τ :=
  ⟨⟨hp.equiv hq, fun s w ↦ by
    obtain ⟨x, rfl⟩ := hp.surjective w
    rw [← ep, hp.equiv_apply, hp.equiv_apply, eq]⟩⟩

private def rel (π : SmRep G) (u : V →ₜ* G) : Submodule ℂ π :=
  Submodule.span ℂ {x | ∃ v y, x = π.ρ (u v) y - y}

private lemma rel_mem (π : SmRep G) (u : V →ₜ* G) (v : V) (y : π) :
    π.ρ (u v) y - y ∈ rel π u := Submodule.subset_span ⟨v,y,rfl⟩

private lemma rel_le {π : SmRep G} {P : Submodule ℂ π}
    (h : ∀ v y, π.ρ (u v) y - y ∈ P) : rel π u ≤ P :=
  Submodule.span_le.mpr (by rintro _ ⟨v,y,rfl⟩; exact h v y)

private lemma of_rel {π : SmRep G} {T : Type} [AddCommGroup T] [Module ℂ T]
    {p : π →ₗ[ℂ] T} (hs : Function.Surjective p) (he : ∀ v y, p (π.ρ (u v) y) = p y)
    (hk : ∀ x, p x = 0 → x ∈ rel π u) :
    π.IsCoinv u 1 p := by
  refine ⟨hs, fun v y ↦ by simpa using he v y, ?_⟩
  intro W _ _ q hq
  have h : rel π u ≤ LinearMap.ker q :=
    rel_le fun v y ↦ by rw [LinearMap.mem_ker, map_sub, hq]; simp
  obtain ⟨s, es⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨q.comp s, fun x ↦ sub_eq_zero.mp ?_⟩
  rw [LinearMap.comp_apply, ← map_sub, ← LinearMap.mem_ker]
  apply h
  apply hk
  rw [map_sub, ← LinearMap.comp_apply, es]
  simp

structure NormalInd (f : S →ₜ* G) (u : V →ₜ* G) (a : V →ₜ* S) : Prop where
  isClosedEmbedding : IsClosedEmbedding f
  comm (v : V) : f (a v) = u v
  normal (g : G) (v : V) : ∃ w, g * u v = u w * g

namespace NormalInd

open Topology.Langlands

variable {f : S →ₜ* G} {a : V →ₜ* S} (h : NormalInd f u a)
include h

private lemma normal' (g : G) (w : V) : ∃ v, g * u v = u w * g := by
  obtain ⟨v, e⟩ := h.normal g⁻¹ w
  exact ⟨v, by simpa [mul_assoc] using congrArg (fun x ↦ g * x * g) e.symm⟩

variable [IsTopologicalGroup G] {σ τ : SmRep S}

private lemma eval_act {g : G} {v w : V} (e : g * u v = u w * g) (x : σ.cind f) :
    σ.evalCind f g ((σ.cind f).ρ (u v) x) = σ.ρ (a w) (σ.evalCind f g x) := by
  rw [evalCind_ρ, e, ← h.comm, evalCind_mul]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

private lemma patchable : Patchable (rel (σ.cind f) u) := by
  intro N hN
  obtain ⟨K,hK,hle⟩ := exists_isCO_le hN
  refine ⟨K,hK.isOpen,hle, fun x ↦ ?_⟩
  let p := σ.cutCell f x hK.isOpen
  suffices rel (σ.cind f) u ≤ Submodule.comap p (rel (σ.cind f) u) from fun _ hw ↦ this hw
  apply rel_le
  intro v y
  rw [Submodule.mem_comap, map_sub]
  have e : p ((σ.cind f).ρ (u v) y) = (σ.cind f).ρ (u v) (p y) := by
    apply σ.ext_cind
    intro g
    obtain ⟨w,ew⟩ := h.normal g v
    unfold p
    rw [h.eval_act ew, evalCind_cutCell, evalCind_cutCell, h.eval_act ew]
    split
    · rfl
    exact (map_zero _).symm
  rw [e]
  exact rel_mem _ _ _ _

variable [IsTopologicalGroup S]

lemma cind {p : σ.Hom τ} (hp : σ.IsCoinv a 1 p.toLinearMap) :
    (σ.cind f).IsCoinv u 1 (p.cind f).toLinearMap := by
  refine of_rel (p.surjective_cind h.isClosedEmbedding hp.surjective) ?_ ?_
  · intro v y
    apply τ.ext_cind
    intro g
    obtain ⟨w,e⟩ := h.normal g v
    change p.toLinearMap (σ.evalCind f g ((σ.cind f).ρ (u v) y)) =
        p.toLinearMap (σ.evalCind f g y)
    rw [h.eval_act e, hp.apply_ρ]
    simp
  intro x hx
  apply mem_of_patchable h.patchable
  intro g
  have hz : p.toLinearMap (σ.evalCind f g x) = 0 :=
    (congrArg (τ.evalCind f g) hx).trans (map_zero _)
  have le : rel σ a ≤ Submodule.map (σ.evalCind f g) (rel (σ.cind f) u) := by
    apply rel_le
    intro w y
    obtain ⟨z, rfl⟩ := σ.evalCind_surjective h.isClosedEmbedding.isInducing g y
    obtain ⟨v,e⟩ := h.normal' g w
    exact ⟨_, rel_mem _ u v z, by rw [map_sub, h.eval_act e]⟩
  apply le
  simpa [rel] using hp.mem_span hz


variable {R M : Type} [Group R] [TopologicalSpace R] [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [LocallyCompactSpace S] [SigmaCompactSpace S]
  [LocallyCompactSpace M] [SigmaCompactSpace M]

/-- Coinvariants of compact induction in a cartesian diagram
`S ×_G M = R`, with the group of coinvariants normal and contained in `S`,
and `S M = G`. -/
lemma baseChange {j : M →ₜ* G} {r : R →ₜ* S} {k : R →ₜ* M}
    (sq : MackeySquare f j 1 r k) (hall : doubleCoset f 1 j = Set.univ)
    {δ : SmRep R} {p : σ →ₗ[ℂ] δ} (hp : σ.IsCoinv a 1 p)
    (ep : ∀ y x, p (σ.ρ (r y) x) = δ.ρ y (p x)) :
    ((σ.cind f).coinv u 1 j).IsIso (δ.cind k) := by
  let i := ContinuousMonoidHom.id S
  have hn : Normalizes a 1 i := by
    intro s v
    obtain ⟨w,e⟩ := h.normal (f s) v
    refine ⟨w, h.isClosedEmbedding.injective ?_, rfl⟩
    rw [map_mul, map_mul, h.comm, h.comm]
    exact e
  have hm : Normalizes u 1 j := by
    intro m v
    obtain ⟨w,e⟩ := h.normal (j m) v
    exact ⟨w,e,rfl⟩
  let τ := σ.coinv a 1 i
  let q : σ.Hom τ := ⟨(σ.coinvProj a 1 i).toLinearMap, (σ.coinvProj a 1 i).comm⟩
  have hq : σ.IsCoinv a 1 q.toLinearMap := σ.coinv_isCoinv hn
  have h₁ : ((σ.cind f).coinv u 1 j).IsIso ((τ.cind f).pull j) := by
    exact isIso_coinv (j := j) (p := ((σ.cind f).coinvProj u 1 j).toLinearMap)
      (q := (q.cind f).toLinearMap)
      ((σ.cind f).coinv_isCoinv hm) (h.cind (p := q) hq)
      ((σ.cind f).coinvProj u 1 j).comm (fun m ↦ (q.cind f).comm (j m))
  have h₂ : (τ.pull r).IsIso δ :=
    isIso_coinv (j := r) (p := q.toLinearMap) hq hp (fun y ↦ q.comm (r y)) ep
  exact h₁.trans ((sq.baseChange hall τ).isIso.trans (h₂.cind k))

end NormalInd

end OAI.NumberTheory.Langlands.BZ
