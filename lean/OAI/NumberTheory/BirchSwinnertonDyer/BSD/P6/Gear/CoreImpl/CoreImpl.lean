module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Represent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AdditiveExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fast13.DelayedTransfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AbelianJoin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FKar.Realize

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P6.Gear

variable {I G : Type} [LinearOrder I] [Group G] {u : Aster I G → Prop}
  {d : Base I G} {ℓ : ℝ} {bw : I → ℝ}
  {C D : Type*} [Category* C] [Preadditive C]
  [FDel C] [HasFastSums C]
  [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]
  {X : Subtype u ⥤ C} {A : Sample u} {K : CochainComplex C ℤ}

namespace CoreImpl

attribute [local instance] HasFastSums.hasFiniteBiproducts


theorem productive (hp : Stage d ℓ u) (hx : Fast12 X ℓ bw) :
    ∃ s : Scene d X, s.Productive ℓ bw := by
  have h := hx.map (FKar.of C)
  obtain ⟨E⟩ := h.exists_extension hp
  let s : Scene d X := ⟨hp.domain, E.wide, E.placid, ⟨E.iso.symm⟩⟩
  refine ⟨s, Scene.productive_of_split ?_⟩
  have hs : Fast13 s.wide ℓ bw :=
    hp.span.fast13 E (h.fast13 hp.domain.habitat)
  intro k A B ha t
  obtain ⟨S,hS⟩ := hs.split (s.up A) ha.1 0 k (by rw [sub_zero]; exact ha.2)
  exact ⟨S,hS _ t⟩


open HomologicalComplex

private lemma iso_leg {D : Type*} [Category* D] [Abelian D] {B W Z : D}
    (w : W ⟶ W) (r : W ≅ Z) (p q : Z ⟶ Z)
    (e : B ⟶ Z) (b : Z ⟶ B)
    (sec : e ≫ b = 𝟙 B)
    (align : p = r.inv ≫ w ≫ r.hom)
    (proj : b ≫ e = q)
    (fp : q ≫ p = q) (fq : p ≫ q = p) :
    Nonempty (image w ≅ B) := by
  have he : e ≫ p = e := by
    calc
      _ = e ≫ q ≫ p := by rw [← proj, Category.assoc, ← Category.assoc, sec, Category.id_comp]
      _ = _ := by rw [fp, ← proj, ← Category.assoc, sec, Category.id_comp]
  have k : (e ≫ r.inv) ≫ (r.hom ≫ p ≫ b) = 𝟙 B := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, he, sec]
  have : Mono (e ≫ r.inv) := mono_of_mono_fac k
  have : Epi (r.hom ≫ p ≫ b) := epi_of_epi_fac k
  have := strongEpi_of_epi (r.hom ≫ p ≫ b)
  refine ⟨(image.isoStrongEpiMono (r.hom ≫ p ≫ b) (e ≫ r.inv) ?_).symm⟩
  rw [Category.assoc, Category.assoc, ← Category.assoc b, proj,
    ← Category.assoc p, fq, align]
  simp

private lemma anchored_long
    {Y : Subtype d.Valid ⥤ D} {A : Sample d.Valid} {K : CochainComplex D ℤ}
    {k i : ℤ} (hi : i ≤ k) (firm : Firm ℓ bw k A)
    (hx : Tests13 Y ℓ bw)
    {a : Gear Y A K} {p : PMor k K K}
    (hp : a.Local a p) (stay : a.Stays a p)
    (F : FaceLimit Y) :
    Nonempty (image (p.H hi) ≅ ((faceCochain 0 A.block).obj F.diagram).homology i) := by
  have size : i - 0 + 2 ≤ A.block.card := by have := firm.2; omega
  obtain ⟨σ⟩ := Station.nonempty_long A firm.1
  have x := hx.largeIso (A := A) (.long d) 0 i size
  let S := σ.split x

  let H := HPartial.homology (C := D) hi
  let P := H.map (a.arrow a p)
  have test {R} (f : R ⟶ A) :
      (tower k Y ⋙ H).map f = (Sample.tower 0 Y ⋙ homologyFunctor D _ i).map f :=
    PMor.H_ofHom _ hi
  have pers : Persistent (Sample.tower 0 Y ⋙ homologyFunctor D _ i) (A:=A) P := by
    intro W v small
    obtain ⟨w,e⟩ := Persistent.post stay H W v small
    exact ⟨w, (congrArg (w ≫ ·) (test v).symm).trans e⟩
  have loc : LocalIntertwines (Sample.tower 0 Y ⋙ homologyFunctor D _ i) (A:=A) (B:=A) P := by
    obtain ⟨W,v,v',e,small⟩ := LocalIntertwines.post hp H
    exact ⟨W,v,v',((congrArg (· ≫ P) (test v).symm).trans e).trans (test v'),small⟩

  refine iso_leg _ (H.mapIso (a.node k)) P (S.run A) _ _
    (F.back_section _ _ σ x) ?_ (F.back_eval _ _ σ x A.test)
    ((S.persistent A).fixed loc) (pers.fixed (S.localIntertwines A))

  unfold P arrow
  rw [H.map_comp,H.map_comp]
  rfl

theorem detect (hp : Stage d ℓ u) (hx : Fast12 X ℓ bw)
    {k i : ℤ} (hi : i ≤ k) (firm : Firm ℓ bw k A)
    {s : Scene d X} {a : Gear X A K} {p : PMor k K K}
    (localP : s.Local a a p) (stay : s.Stays a a p)
    (U : C ⥤ D) [U.Additive]
    (F : FaceLimit (X ⋙ U)) :
    Nonempty (image ((p.map U).H hi) ≅
      ((faceCochain 0 A.block).obj F.diagram).homology i) := by
  have hu := hx.abs12.map U
  have hs := hu.tests12.stable hp
  obtain ⟨E⟩ := hu.toSubdivision.exists_extension hp.domain
  let v : Move s.dom.valid U X E.wide := ⟨E.iso.symm⟩
  obtain ⟨V,_,η⟩ := FKar.exists_extend U
  have fac := s.factors v le_rfl E.subdiv V η.some
  exact anchored_long hi (firm.relax _) (hs.extend E) (localP.escape fac)
    (stay.escape fac (fun _ z _ => z)) (F.wide hp.domain E)

end CoreImpl
end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
