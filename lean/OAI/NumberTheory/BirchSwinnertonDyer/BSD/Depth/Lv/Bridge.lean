module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Curvature
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Old

/-! # Specialization to `Depth.growth` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P3 Vol Germ Paired Potential Precision TopologicalSpace

namespace BSD.Depth.Lv

variable {S : Probe} [S.Saturated] {Q : Pair (EntCat (Ban ℂ S)) ℤ}
  {s t : ℤ → Speed}
  {U : Opens ℂ} {g : ℂ → ℂ} (hg : Substitution U g)
  (i : Index) (D : Disk) (hD : D.set ⊆ U)

theorem substitutionId : Substitution ⊤ id :=
  .of_preconnected analyticOnNhd_id isPreconnected_univ ⟨0,trivial,1,trivial,zero_ne_one⟩

theorem plain_eq :
    O (S := S) i D = substitution substitutionId i D (fun _ _ => trivial) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact (arcSelf i f).symm)

abbrev via : Channel (onto hg D hD) i S := Channel.canonical _ _

variable (Q) in
@[instance_reducible] def union :
    Taken (Q.map ((onto hg D hD).coneCat _)) (fun j => (via hg i D hD).nursery (Q.R j)) where
  blocks := Q.blocks.map (growth (substitution hg i D hD))
  pools _ _ := by
    erw [Pair.map_blocks,Blocks.map_get,Blocks.map_get]
    exact Channel.pools ..

variable {F : Entire (Ban ℂ S) ⥤ (i.site S).RAb} [F.Additive]
  (e : F = substitution hg i D hD)
include e

theorem Picture.bridgeUp (x : Picture Q half t) (ht : Plan Q half t) (hs : Plan Q linear s) :
    ∃ a : x.pair.map F ⟶ Q.map (growth F),
      (∀ j, a.f j = growthι F (Q.R j) (t j)) ∧
      HE a ∧ Recount g D x.pair (x.pair.map F) (Q.map (growth F)) := by
  subst F
  exact ⟨_, fun _ => rfl, x.slow hg i D hD (union Q hg i D hD) ht hs⟩

theorem Picture.bridgeDown (x : Picture Q linear s) (hs : Plan Q linear s) :
    ∃ a : Q.map (growth F) ⟶ x.pair.map F,
      (∀ j u, ∃ b, Shows (𝟙 (Q.R j)) (geo half u) (geo linear (s j)) b ∧
        growthι F (Q.R j) u ≫ a.f j = F.map b) ∧
      HE a ∧ Recount g D x.pair (x.pair.map F) (Q.map (growth F)) := by
  subst F
  refine ⟨_, ?_, x.fast hg i D hD (union Q hg i D hD) hs⟩
  intro j u
  obtain ⟨b,hb⟩ := shows_jump (hs.nonneg j) half u (s j)
  refine ⟨b, hb, (((via hg i D hD).nursery (Q.R j)).leg_send (hs.nonneg j) u (s j)).trans
    (congrArg (reader i D).map ?_)⟩
  exact (Room.operates _).unique_of_eq (hb.focus _) (CategoryTheory.Functor.map_id ..).symm

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
