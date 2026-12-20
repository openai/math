module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart


@[expose] public section
open CategoryTheory Limits _root_.AlgebraicGeometry

variable {R : Type} [CommRing R] [Finite R] [IsLocalRing R] {S X : Scheme.{0}}

namespace AlgebraicGeometry

lemma Scheme.Hom.finite_section_local (f : X ⟶ Sp R)
    [LocallyOfFiniteType f] [QuasiCompact f] :
    Finite {x : X.pt R // x.hom ≫ f = 𝟙 _} := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have h (x : X) : ∃ c : AChart f, x ∈ c.U := by
    obtain ⟨_, ⟨U,hU,rfl⟩, hx, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    obtain ⟨c,rfl⟩ := AChart.exists_chart f hU
    exact ⟨c,hx⟩
  choose c hc using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => (c x).U)
    (fun x _ => (c x).U.isOpen.mem_nhds (hc _))
  let Q (x : t) := {z : X.pt R // z.support ∈ (c x).U ∧ z.hom ≫ f = 𝟙 _}
  have (x : t) : Finite (Q x) :=
    Finite.of_injective (fun z => (c x).ev z.val) fun z w he =>
      Subtype.ext ((c x).pt_ext z.2.1 w.2.1
        (Scheme.pt.ext (z.2.2.trans w.2.2.symm)) he)
  refine Finite.of_surjective (fun z : Σ x : t, Q x => ⟨z.2.val,z.2.2.2⟩) ?_
  intro z
  obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z.val.support))
  exact ⟨⟨⟨x,hx⟩, z.val,hz,z.property⟩, rfl⟩

lemma Scheme.Hom.finite_pt_fiber (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] (s : S.pt R) :
    Finite {x : X.pt R // f.pt x = s} := by
  have := (pullback.snd f s.hom).finite_section_local
  let F (x : X.pt R) (h : f.pt x = s) : Sp R ⟶ pullback f s.hom :=
    pullback.lift x.hom (𝟙 _) ((congrArg Scheme.pt.hom h).trans (Category.id_comp _).symm)
  refine Finite.of_injective
    (β := {x : (pullback f s.hom : Scheme).pt R // x.hom ≫ pullback.snd f s.hom = 𝟙 _})
    (fun x => ⟨⟨F x.val x.property⟩,pullback.lift_snd ..⟩) ?_
  intro x y e
  exact Subtype.ext (Scheme.pt.ext ((pullback.lift_fst ..).symm.trans
    ((congrArg (·.val.hom ≫ pullback.fst f s.hom) e).trans (pullback.lift_fst ..))))

lemma SFT.finite_pt (Y : SFT S) (s : S.pt R) : Finite (Y.pt s) :=
  Y.π.finite_pt_fiber s

end AlgebraicGeometry

lemma OAI.NumberTheory.Transcendence.AGp.finite_pt (A : AGp S) (s : S.pt R) : Finite (A.pt s) :=
  A.alg.finite_pt s
