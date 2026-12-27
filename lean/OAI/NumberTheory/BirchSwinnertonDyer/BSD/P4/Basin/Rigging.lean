module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Shoals

/-!
# Lifting rim seams to formal faces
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
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

section

variable {B} {X Y Z W : B.Rim ⥤ IP C}
variable (F : FaceLimit (X ⋙ Pro.const)) (G : FaceLimit (Y ⋙ Pro.const))
  (H : FaceLimit (Z ⋙ Pro.const)) (E : FaceLimit (W ⋙ Pro.const))

private abbrev PF (B : Basin) (C : Type*) [Category* C] [Abelian C] :=
  (Functor.whiskeringRight B.Rim (IP C) (PIP C)).obj Pro.const

@[instance_reducible] def loom (f : X ⟶ Y) : F.diagram ⟶ G.diagram :=
  F.map G (Functor.whiskerRight f Pro.const)

lemma loom_id : loom F F (𝟙 X) = 𝟙 _ :=
  (congrArg (F.map F) ((PF B C).map_id X)).trans F.map_id

lemma loom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    loom F H (f ≫ g) = loom F G f ≫ loom G H g :=
  (congrArg (F.map H) ((PF B C).map_comp f g)).trans (F.map_comp G H _ _)

lemma loom_add (f g : X ⟶ Y) :
    loom F G (f + g) = loom F G f + loom F G g :=
  (congrArg (F.map G) ((PF B C).map_add (f := f) (g := g))).trans (F.map_add G _ _)

lemma loom_zero : loom F G 0 = 0 := by
  simpa using (loom_add F G 0 0).symm

lemma loom_neg (f : X ⟶ Y) : loom F G (-f) = -loom F G f := by
  rw [← add_eq_zero_iff_eq_neg, ← loom_add, neg_add_cancel, loom_zero]

lemma loom_ses (rx : Regular (X ⋙ Pro.const) B.stars) (sy : Subdivision (Y ⋙ Pro.const))
    (sz : Subdivision (Z ⋙ Pro.const)) {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    IsSES (loom F G f) (loom G H g) :=
  F.isSES G H rx sy sz (.of_app (fun s => (h.app s).map Pro.const))

lemma loom_seam (rx : Regular (X ⋙ Pro.const) B.stars) (sy : Subdivision (Y ⋙ Pro.const))
    (sz : Subdivision (Z ⋙ Pro.const)) (sw : Subdivision (W ⋙ Pro.const))
    {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ W} {j : Z ⟶ W} (h : Seam f g i j) :
    Seam (loom F G f) (loom F H g) (loom G E i) (loom H E j) :=
  Seam.formal (.of_app (fun s => (h.app s).map Pro.const)) F G H E rx sy sz sw

@[reassoc] lemma loom_proj (f : X ⟶ Y) (i s h) :
    (loom F G f).app i ≫ G.proj s h = F.proj s h ≫ Pro.const.map (f.app s) :=
  F.map_app_proj ..

lemma loom_mono (f : X ⟶ Y) (h : Mono f) : Mono (loom F G f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro i
  constructor
  intro U x y e
  refine F.hom_ext fun s hs => ?_
  let := (NatTrans.mono_iff_mono_app f).mp h s
  rw [← cancel_mono (Pro.const.map (f.app s)), assoc, assoc, ← loom_proj F G, ← assoc, e, assoc]
end

lemma rimX_subdivision : Subdivision (B.rimX J y ⋙ Pro.const) :=
  B.fringe_subdivision p.guard y.good (B.tideX J p ⋙ Pro.const)

lemma rimN_subdivision : Subdivision (B.rimN J y ⋙ Pro.const) :=
  B.fringe_subdivision p.guard y.good (B.tideN J p ⋙ Pro.const)

omit [J.Additive] in
lemma rimI_mono : Mono (B.rimI J y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro s
  exact inferInstanceAs (Mono (((B.coast y).obj s).merBetti (Air.lee J) p.S))

lemma Ghom_loom (f : Y ⟶ Z) :
    (B.raw J y).Ghom (B.raw J z) (B.rawMap J y z f) =
      loom (B.foamG J y) (B.foamG J z) (B.rimGMap J y z f) := B.Ghom_eq ..

lemma Lhom_loom (f : Y ⟶ Z) :
    (B.raw J y).Lhom (B.raw J z) (B.rawMap J y z f) =
      loom (B.foamL J y) (B.foamL J z) (B.rimLMap J y z f) := B.Lhom_eq ..

variable {B J y z}
namespace Stitch
variable (d : B.Stitch J y)

def foamS : FaceLimit (d.S ⋙ Pro.const) :=
  FaceLimit.chosen B.rim_domain d.regular_s.subdiv

def foamK : FaceLimit (d.K ⋙ Pro.const) :=
  FaceLimit.chosen B.rim_domain d.regular_k.subdiv

abbrev GX := loom (B.foamG J y) (B.foamX J y) d.gx
abbrev GS := loom (B.foamG J y) d.foamS d.gs
abbrev SB := loom d.foamS (B.foamB J y) d.sb
abbrev SL := loom d.foamS (B.foamL J y) d.sl
abbrev NL := loom (B.foamN J y) (B.foamL J y) d.nl
abbrev KS := loom d.foamK d.foamS d.ks
abbrev LN := loom (B.foamL J y) (B.foamN J y) d.ln

lemma loom_sections :
    Seam d.GX d.GS (loom (B.foamX J y) (B.foamB J y) (B.rimI J y)) (-d.SB) := by
  rw [SB, ← loom_neg]
  exact loom_seam _ _ _ _ (B.rimG_regular J y) (B.rimX_subdivision J y)
    d.regular_s.subdiv d.regular_b.subdiv d.sections

lemma loom_bands : Seam d.KS (0 : d.foamK.diagram ⟶ (B.foamN J y).diagram) d.SL d.NL := by
  rw [← loom_zero]
  exact loom_seam _ _ _ _ d.regular_k d.regular_s.subdiv (B.rimN_subdivision J y)
    (B.rimL_regular J y).subdiv d.bands

lemma loom_GL :
    (B.raw J y).GL = d.GS ≫ d.SL +
      d.GX ≫ loom (B.foamX J y) (B.foamN J y) (B.rimJ J y) ≫ d.NL := by
  rw [B.GL_eq]
  change loom (B.foamG J y) (B.foamL J y) _ = _
  rw [GS, SL, GX, NL, ← loom_comp, ← loom_comp, ← loom_comp, ← loom_add, ← d.gl_eq]

lemma NL_LN : d.NL ≫ d.LN = 𝟙 _ := by rw [NL, LN, ← loom_comp, d.nl_ln, loom_id]

def NL_retract : Retract (B.foamN J y).diagram (B.foamL J y).diagram :=
  ⟨d.NL, d.LN, d.NL_LN⟩

end Stitch

namespace Stitch.Map

variable {d : B.Stitch J y} {d' : B.Stitch J z} {f : Y ⟶ Z}
    (m : Stitch.Map d d' f)

abbrev foam := loom d.foamS d'.foamS m.S

include m

lemma loom_GX :
    d.GX ≫ loom (B.foamX J y) (B.foamX J z) (B.rimXMap J y z f) =
      loom (B.foamG J y) (B.foamG J z) (B.rimGMap J y z f) ≫ d'.GX := by
  rw [Stitch.GX, Stitch.GX, ← loom_comp, ← loom_comp, m.gx]

lemma loom_GS :
    d.GS ≫ m.foam =
      loom (B.foamG J y) (B.foamG J z) (B.rimGMap J y z f) ≫ d'.GS := by
  rw [Stitch.GS, Stitch.GS, foam, ← loom_comp, ← loom_comp, m.gs]

lemma loom_SB :
    d.SB ≫ loom (B.foamB J y) (B.foamB J z) (B.rimBMap J y z f) =
      m.foam ≫ d'.SB := by
  rw [Stitch.SB, Stitch.SB, foam, ← loom_comp, ← loom_comp, m.sb]

lemma loom_SL :
    d.SL ≫ loom (B.foamL J y) (B.foamL J z) (B.rimLMap J y z f) =
      m.foam ≫ d'.SL := by
  rw [Stitch.SL, Stitch.SL, foam, ← loom_comp, ← loom_comp, m.sl]

lemma loom_NL :
    d.NL ≫ loom (B.foamL J y) (B.foamL J z) (B.rimLMap J y z f) =
      loom (B.foamN J y) (B.foamN J z) (B.rimNMap J y z f) ≫ d'.NL := by
  rw [Stitch.NL, Stitch.NL, ← loom_comp, ← loom_comp, m.nl]

lemma loom_LN :
    d.LN ≫ loom (B.foamN J y) (B.foamN J z) (B.rimNMap J y z f) =
      loom (B.foamL J y) (B.foamL J z) (B.rimLMap J y z f) ≫ d'.LN := by
  rw [Stitch.LN, Stitch.LN, ← loom_comp, ← loom_comp, m.ln]

end Stitch.Map
end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
