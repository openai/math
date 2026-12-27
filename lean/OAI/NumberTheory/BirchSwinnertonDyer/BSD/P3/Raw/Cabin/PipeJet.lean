module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Sprout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.PipeNote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Engrave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect

/-! # Phasewise column from the seed -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite _root_.MeasureTheory MeasureTheory
open scoped _root_.Matrix

namespace BSD.P3.Raw.Cabin
open P4 Pin Surf Wide Band.Hom

variable {C : Context} (D : Sheet C) (a : Spokes)
variable (p : Nat.Primes) (n : ℕ)

abbrev glow : D.paper p n ≅ bud D p n := D.litAt _

abbrev flower : D.paper p n ⟶ (cord D a 1 p n).L :=
  (glow D p n).hom ≫ sprout D a p n ≫ (cord D a 1 p n).jetι 0

variable {n} in
lemma flower_drip (ha : Valid C a) {m} (u : op n ⟶ op m) :
    flower D a p n ≫ (drip D a 1 p u).mapL =
      D.W.map ((powerTower p).map u) ≫ flower D a p m := by
  rw [flower,flower,Category.assoc,Category.assoc,
    jetι_mapL _ ((drip_fits D a 1 p u).refl 0),
    ← Category.assoc (sprout ..), sprout_drip D a p ha]
  erw [D.lit_natural_assoc, Category.assoc]

namespace Covers

variable {D a} {b : Cabin C}
variable (h : b.Covers D a)
variable (A : Primary) (c : ℝ)

set_option maxHeartbeats 30000

lemma pipe_allows (x t) : (h.pipeNote p n A c x).Allows t t :=
  (h.tunes_pipeNote p n A c x).fits.refl _

abbrev blossom (x : A.obj.ι → Spume p n) :
    D.paper p n ⟶ (cord D a (A.pitch c) p n).J 0 :=
  (glow D p n).hom ≫ sprout D a p n ≫ (h.pipeNote p n A c x).mapJ (h.pipe_allows p n A c x 0)

lemma blossom_ι (x) :
    h.blossom p n A c x ≫ (cord D a (A.pitch c) p n).jetι 0 =
      flower D a p n ≫ (h.pipeNote p n A c x).mapL := by
  rw [blossom,flower,Category.assoc,Category.assoc,← jetι_mapL,Category.assoc, Category.assoc]

def pipeJet :
    (A.obj.ι → Spume p n) →+ (D.paper p n ⟶ (cord D a (A.pitch c) p n).J 0) :=
  AddMonoidHom.mk' (h.blossom p n A c) fun x y => by
    rw [← cancel_mono ((cord D a (A.pitch c) p n).jetι 0), Preadditive.add_comp,
      blossom_ι, blossom_ι, blossom_ι, map_add,mapL_add,Preadditive.comp_add]

lemma pipeJet_ι (x) :
    h.pipeJet p n A c x ≫ (cord D a (A.pitch c) p n).jetι 0 =
      flower D a p n ≫ (h.pipeNote p n A c x).mapL :=
  h.blossom_ι p n A c x

abbrev pipeL (x) :=
  h.pipeJet p n A c x ≫ (cord D a (A.pitch c) p n).jetι 0

lemma pipeJet_ae {x y : A.obj.ι → Spume p n}
    (e : ∀ᵐ θ : Phase p, ∀ i, x i θ = y i θ) :
    h.pipeJet p n A c x = h.pipeJet p n A c y := by
  rw [← cancel_mono ((cord D a (A.pitch c) p n).jetι 0), pipeJet_ι, pipeJet_ι,
    h.pipe_ae _ _ _ _ e]

lemma pipeL_raise {d} (le : c ≤ d) (x) :
    h.pipeL p n A c x ≫ (patch D D a a A c d p n).mapL =
      h.pipeL p n A d (((A.obj.localRep p).phaseTau c d).map (Mist.red p n) *ᵥ x) := by
  rw [pipeL,pipeL, pipeJet_ι,pipeJet_ι,Category.assoc, ← mapL_comp,
    h.pipe_raise p n A c le x]

lemma pipeL_capstan (x k) :
    h.pipeL p n A c x ≫ (h.capstan p n (A.pitch c) k).hom.mapL =
      h.pipeL p n A c ((Mist.red p n (Mist.z p ^ k)) • x) := by
  rw [pipeL,pipeL, pipeJet_ι,pipeJet_ι,Category.assoc, ← mapL_comp, h.pipe_capstan]

variable {n} in
lemma pipeL_drip {m} (u : op n ⟶ op m) (x) :
    h.pipeL p n A c x ≫ (drip D a (A.pitch c) p u).mapL =
      D.W.map ((powerTower p).map u) ≫
        h.pipeL p m A c (SimpleFunc.mapRingHom (WInt.reduce (leOfHom u.unop)) ∘ x) := by
  rw [pipeL,pipeL, pipeJet_ι,pipeJet_ι,Category.assoc, ← mapL_comp, h.pipe_drip,mapL_comp,
    ← Category.assoc, flower_drip D a p h.valid,Category.assoc]

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
