module

public import OAI.NumberTheory.Langlands.AG.PerfectionStage
public import OAI.NumberTheory.Langlands.AG.Projective

/-! # Quasi-projectivity along the root tower -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable (X : Space k)

private lemma lft_spec (A : CommAlgCat.{0} k) :
    LocallyFiniteType (toPt (Spec A)) ↔ (algebraMap k A).FiniteType := by
  have h : LocallyFiniteType (Spec.map (fromBase A)) ↔ (algebraMap k A).FiniteType :=
    locally_spec
  rw [← h, spec_fromBase]
  exact ⟨fun h => h.comp ((OpenImm.of_isIso _).locally _),
    fun h => h.comp ((OpenImm.of_isIso (ptIso k).inv).locally _)⟩

private lemma lft₀ (A : CommAlgCat.{0} k) (h : LocallyFiniteType (toPt (Spec A))) :
    LocallyFiniteType (toPt ((Spec A).baseChange (rootTwist p))) := by
  have h₁ : LocallyFiniteType (toPt (Spec (restrictAlg (pfrob k p) A))) :=
    (lft_spec _).mpr (((lft_spec _).mp h).comp
      (.of_surjective (pfrob k p) (pfrobEquiv k p).surjective))
  exact ((OpenImm.of_isIso (rootSpec p A).hom).locally _).comp h₁

variable [TargetLocal (k := k) Affine]

lemma lft_roots [IsScheme X] (h : LocallyFiniteType (toPt X)) :
    LocallyFiniteType (toPt (X.baseChange (rootTwist p))) := by
  have := (affine_rootProjHom p X).representable.scheme
  refine Locally.of_local (representable _) (fun x => ?_)
  obtain ⟨c, hc⟩ := Chart.cover (ptMap (X.rootProjHom p) x)
  have sq := c.openImm.rootProj p
  refine ⟨_, _, c.openImm.base sq.flip, ?_, lft₀ p c.A ((c.openImm.locally _).comp h)⟩
  rw [sq.range_ptMap, c.range_ptMap]
  exact hc

lemma QP.roots [AmpleAPI] [QP X] : QP (X.baseChange (rootTwist p)) := by
  have hf := QP.finiteType X
  obtain ⟨_, ha⟩ := QP.exists_ample X
  have ha' := ha.pull_affine (affine_rootProjHom p X)
  refine QuasiProjMap.qp ⟨⟨lft_roots p X hf.locallyFiniteType, ?_⟩, _,
    ha'.relAmple QcSepScheme.separated⟩
  exact (affine_rootProjHom p X).quasiCompact.comp hf.quasiCompact

lemma QP.rootStage [AmpleAPI] [QP X] (n : ℕ) : QP (X.rootStage p n) := by
  induction n with
  | zero => assumption
  | succ n ih => exact QP.roots p (X.rootStage p n)

end OAI.NumberTheory.Langlands.AG
