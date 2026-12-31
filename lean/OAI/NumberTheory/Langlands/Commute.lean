module

public import OAI.NumberTheory.Langlands.WireSys.Loader.Splice
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# When two batteries commute
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {S T U : WireSys C} {X Y Z H K : C}

/-- Swap first two wires. -/
def tSlide (H K X : C) : IsoA (H ⊗ₒ K ⊗ₒ X) (K ⊗ₒ H ⊗ₒ X) :=
  (tAssoc ..).symm.trans (((tRight X).iso (tBraid H K)).trans (tAssoc ..))

lemma slide_hom (H K X : C) :
    (tSlide H K X).hom =
      (tAssoc H K X).inv ≫ₐ (tBraid H K).hom ▷ₐ X ≫ₐ (tAssoc K H X).hom :=
  rfl

lemma slide_slide (H K X : C) :
    (tSlide H K X).hom ≫ₐ (tSlide K H X).hom = aid _ := by
  rw [slide_hom, slide_hom, Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv_seq,
    ← Mor.seq_assoc (_ ▷ₐ X), ← wr_seq, tSymmetry, tMap_aid, Mor.aid_seq, IsoA.inv_hom]

lemma slide_then (H K X : C) :
    (tSlide H K X).hom ≫ₐ K ◁ₐ (tBraid H X).hom =
      (tBraid H (K ⊗ₒ X)).hom ≫ₐ (tAssoc ..).hom := by
  rw [slide_hom, Mor.seq_assoc, Mor.seq_assoc, ← tHexagon, IsoA.inv_hom_seq]

lemma braid_slide (H K X : C) :
    (tBraid (K ⊗ₒ X) H).hom ≫ₐ (tSlide H K X).hom =
      (tAssoc K X H).hom ≫ₐ K ◁ₐ (tBraid X H).hom := by
  have w : K ◁ₐ (tBraid H X).hom ≫ₐ K ◁ₐ (tBraid X H).hom = aid _ := by
    rw [← wl_seq, tSymmetry, tMap_aid]
  rw [← Mor.seq_aid (tSlide H K X).hom, ← w, ← Mor.seq_assoc (tSlide ..).hom,
    slide_then, Mor.seq_assoc, ← Mor.seq_assoc, tSymmetry, Mor.aid_seq]

namespace WireSys.Loader

lemma lcyl (L : S.Loader T K) (H) (p : S.pred X) :
    L.cut (S.ten.lcyl H p) = T.map (tSlide H K X).hom (T.ten.lcyl H (L.cut p)) := by
  unfold TensorPP.lcyl
  rw [L.map, L.cyl, ← T.map_seq, braid_slide, T.map_seq]
  rfl

variable (L : S.Loader S H) (M : S.Loader S K)

/-- Commute on a cut: apply K battery, then H, slide H over K. -/
def Braid (p : S.pred X) : Prop :=
  S.map (tSlide H K X).hom (L.cut (M.cut p)) = M.cut (L.cut p)

def Commute : Prop :=
  ∀ {X} (p : S.pred X), L.Braid M p

theorem Braid.symm {L : S.Loader S H} {M : S.Loader S K} {p : S.pred X} (h : L.Braid M p) : M.Braid L p := by
  unfold Braid
  rw [← h, ← S.map_seq, slide_slide, S.map_aid]

theorem braid_iff (p : S.pred X) :
    L.Braid M p ↔
      (L.splice M (.refl _)).cut p = (M.splice L (tBraid H K)).cut p := by
  unfold Braid
  have e : (fork (.refl (H ⊗ₒ K)) X).hom ≫ₐ (tSlide H K X).hom =
      (fork (tBraid H K) X).hom := by
    change (aid _ ▷ₐ X ≫ₐ _) ≫ₐ _ = _
    rw [tMap_aid, Mor.aid_seq, slide_hom, IsoA.hom_inv_seq]; rfl
  rw [← splice_cut L M (.refl _) p, ← splice_cut M L (tBraid H K) p,
    ← S.map_seq, e]
  exact (S.iso _).injective.eq_iff

theorem braid_lcyl (p : S.pred X)
    (hp : L.cut p = S.ten.lcyl H p)
    (hq : L.cut (M.cut p) = S.ten.lcyl H (M.cut p)) :
    L.Braid M p := by
  rw [Braid, hp, lcyl, hq]

theorem commute_of_generate {ι : Type*} (f : ι → U.Emb S)
    (g : (⨆ i, (f i).range).attain = ⊤)
    (h : ∀ i {X} (p : U.pred X), L.Braid M (f i p)) :
    L.Commute M := by
  intro X p
  rw [braid_iff]
  exact ext_of_generate _ _ f g (fun i _ q => (braid_iff ..).mp (h i q)) p

end WireSys.Loader

end OAI.NumberTheory.Langlands
