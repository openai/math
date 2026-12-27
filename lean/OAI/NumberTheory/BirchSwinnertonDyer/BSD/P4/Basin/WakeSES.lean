module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Wake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Rigging
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seam.SeamNine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortExposure

/-!
# Short exact sequence on bundled complexes via seam dévissage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} (D : B.Stitching J p) {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

variable {U : Primary} (u : p.Admits U) {f : Y ⟶ Z} {g : Z ⟶ U}
variable (h : Coeff.Designated f.hom g.hom)

section
variable [fl : Flooring p.cfg]

lemma wake_i_loom : (B.wake J y).i =
    loom (B.foamX J y) (B.foamB J y) (B.rimI J y) := rfl

lemma wake_j_loom : (B.wake J y).j =
    loom (B.foamX J y) (B.foamN J y) (B.rimJ J y) := rfl

lemma wake_X_loom (f : Y ⟶ Z) : (B.wakeMap J y z f).X =
    loom (B.foamX J y) (B.foamX J z) (B.rimXMap J y z f) := rfl

lemma wake_B_loom (f : Y ⟶ Z) : (B.wakeMap J y z f).B =
    loom (B.foamB J y) (B.foamB J z) (B.rimBMap J y z f) := rfl

lemma wake_N_loom (f : Y ⟶ Z) : (B.wakeMap J y z f).N =
    loom (B.foamN J y) (B.foamN J z) (B.rimNMap J y z f) := rfl

end

open scoped TopWeight in
lemma loom_wi (f : Y ⟶ Z) :
    loom (B.foamX J y) (B.foamB J y) (B.rimI J y) ≫
        loom (B.foamB J y) (B.foamB J z) (B.rimBMap J y z f) =
      loom (B.foamX J y) (B.foamX J z) (B.rimXMap J y z f) ≫
        loom (B.foamX J z) (B.foamB J z) (B.rimI J z) := by
  have e := (B.wakeMap J y z f).wi
  rw [wake_i_loom, wake_i_loom, wake_X_loom, wake_B_loom] at e
  exact e

include h

lemma loomG_ses :
    IsSES (loom (B.foamG J y) (B.foamG J z) (B.rimGMap J y z f))
      (loom (B.foamG J z) (B.foamG J u) (B.rimGMap J z u g)) := by
  rw [← Ghom_loom, ← Ghom_loom]
  exact (B.rawSeq J y z u h).GMap

lemma loomL_ses :
    IsSES (loom (B.foamL J y) (B.foamL J z) (B.rimLMap J y z f))
      (loom (B.foamL J z) (B.foamL J u) (B.rimLMap J z u g)) := by
  rw [← Lhom_loom, ← Lhom_loom]
  exact (B.rawSeq J y z u h).LMap

namespace Stitching
variable {B J}
include D

lemma loomB_ses :
    IsSES (loom (B.foamB J y) (B.foamB J z) (B.rimBMap J y z f))
      (loom (B.foamB J z) (B.foamB J u) (B.rimBMap J z u g)) :=
  loom_ses _ _ _ (D.line y).regular_b
    (D.line z).regular_b.subdiv (D.line u).regular_b.subdiv (D.B_SES y z u h)

lemma loomN_ses :
    IsSES (loom (B.foamN J y) (B.foamN J z) (B.rimNMap J y z f))
      (loom (B.foamN J z) (B.foamN J u) (B.rimNMap J z u g)) :=
  Retract.Comm.isSES (p := (D.line y).NL_retract) (q := (D.line z).NL_retract)
    (r := (D.line u).NL_retract)
    ⟨(D.map y z f).loom_NL, (D.map y z f).loom_LN.symm⟩
    ⟨(D.map z u g).loom_NL, (D.map z u g).loom_LN.symm⟩ (B.loomL_ses J y z u h)

lemma loomX_ses :
    IsSES (loom (B.foamX J y) (B.foamX J z) (B.rimXMap J y z f))
      (loom (B.foamX J z) (B.foamX J u) (B.rimXMap J z u g)) := by
  have : Mono (D.line u).SB := loom_mono _ _ _ (D.line u).mono_sb
  exact (D.line y).loom_sections.nine (D.line z).loom_sections (D.line u).loom_sections
    (B.loomG_ses J y z u h) (D.loomB_ses y z u h)
    (loom_mono _ _ _ (B.rimI_mono J u)) inferInstance
    (D.map y z f).loom_GX (D.map y z f).loom_GS (B.loom_wi J y z f)
    (by rw [Preadditive.neg_comp, Preadditive.comp_neg, (D.map y z f).loom_SB])
    (D.map z u g).loom_GX (D.map z u g).loom_GS (B.loom_wi J z u g)
    (by rw [Preadditive.neg_comp, Preadditive.comp_neg, (D.map z u g).loom_SB])

lemma wake_ses [fl : Flooring p.cfg] : Trine.SES (B.wakeMap J y z f) (B.wakeMap J z u g) where
  X := by
    rewrite [wake_X_loom, wake_X_loom]
    exact D.loomX_ses y z u h
  B := by
    rewrite [wake_B_loom, wake_B_loom]
    exact D.loomB_ses y z u h
  N := by
    rewrite [wake_N_loom, wake_N_loom]
    exact D.loomN_ses y z u h
  R := (B.rawSeq J y z u h).RMap

attribute [local instance] Abelian.hasFiniteBiproducts

open scoped TopWeight in
lemma bundle_ses : Trine.SES (B.bundleMap J y z f) (B.bundleMap J z u g) :=
  have : AB4StarOfSize.{0} (PIP C) := AB4Star.of_AB5Star _
  (D.wake_ses y z u h).post B.reel

end Stitching
end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
