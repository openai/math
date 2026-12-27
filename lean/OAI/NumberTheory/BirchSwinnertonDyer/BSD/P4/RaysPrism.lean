module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Assembly


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Depth Time Rays

lemma Rays.available (C : Context) : Nonempty (Prism C) := by
  exact Ribbon.assembled C

/-- The canonical sector action. -/
noncomputable def Rays.sky (C : Context) : Prism C :=
  Classical.choice (available C)

namespace Ribbon.Valid

variable {C : Context} {X Y Z : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
  {s : Times}

/-- Integral sector action on the arithmetic Laurent diagrams. -/
def prism : SectorProj X.star.face hx.atl :=
  (sky C).proj hx

lemma prism_junk (h : ¬ IsSector X.star.face s) : hx.prism.cut s = 0 :=
  (sky C).junk hx h

lemma prism_supported : hx.prism.SupportedOn X.times :=
  (sky C).supported hx

lemma prism_free : hx.prism.Free :=
  (sky C).free hx

lemma prism_tight : hx.prism.Tight :=
  (sky C).tight hx

/-- No charge at a prime where every spoke is short (`span < log p`). -/
lemma prism_strict {p} (h : X.ShortAt p) (s) :
    (atFinite (hx.prism.cut s) p).Fits 1 :=
  (sky C).strict hx h s

@[reassoc] lemma prism_trim (g : X.Shrink Y) (hs : IsSector X.star.face s) :
    hx.prism.cut s ≫ hx.trim hy g = hx.trim hy g ≫ hy.prism.cut s :=
  (sky C).natural hx hy g hs

@[reassoc] lemma prism_trim_of_times (g : X.Shrink Y)
    (hs : IsSector X.star.face s) (e : Y.times ⊆ s) :
    hx.prism.cut s ≫ hx.trim hy g = hx.trim hy g :=
  (sky C).cut_trim_of_times hx hy g hs e

/-- Reverse a shrink preserving the windows on `s`:
inverse on the sector and zero elsewhere. -/
def unclip (g : X.Clip Y s) : hy.atl ⟶ hx.atl :=
  (sky C).back hx hy g

lemma unclip_strict (g : X.Clip Y s) {p} (h : X.ShortAt p) :
    (atFinite (hx.unclip hy g) p).Fits 1 :=
  (sky C).back_strict hx hy g h

@[reassoc] lemma trim_unclip (g : X.Clip Y s) :
    hx.trim hy g.toShrink ≫ hx.unclip hy g = hx.prism.cut s :=
  (sky C).forward hx hy g

@[reassoc] lemma unclip_trim (g : X.Clip Y s) :
    hx.unclip hy g ≫ hx.trim hy g.toShrink = hy.prism.cut s :=
  (sky C).backward hx hy g

@[reassoc] lemma unclip_prism (g : X.Clip Y s) :
    hx.unclip hy g ≫ hx.prism.cut s = hx.unclip hy g :=
  (sky C).backed hx hy g

@[reassoc] lemma prism_unclip (g : X.Clip Y s) :
    hy.prism.cut s ≫ hx.unclip hy g = hx.unclip hy g :=
  (sky C).backed' hx hy g

/-- Action on individual systems `L_v`. -/
abbrev prismAt (v : Place ℚ) : SectorProj X.star.face (hx.atl.LA v) :=
  hx.prism.image (atPlace C v)

variable (v : Place ℚ)

lemma prismAt_cut (s) :
    (hx.prismAt v).cut s = (hx.prism.cut s).localMap v := rfl

lemma prismAt_free : (hx.prismAt v).Free :=
  (sky C).local_free hx v

lemma prismAt_supported : (hx.prismAt v).SupportedOn X.times :=
  SectorProj.image_supported _ hx.prism_supported

lemma prismAt_tight : (hx.prismAt v).Tight :=
  hx.prism_tight.image _

end Ribbon.Valid

namespace Rays

open Ribbon

variable {C C' : Context} {D : Type*} [Category* D] [Preadditive D]
    (F : Ocean C ⥤ D) [F.Additive] (G : Ocean C' ⥤ D) [G.Additive]
    {X Y X' Y' : Ribbon}
    (hx : X.Valid C) (hy : Y.Valid C')
    {K : Finset ℝ}

-- keep additive hypotheses uniform

/-- Locality test: focus by restriction on both source and target,
making a square with `f`. The source focus supported where retained
times are `ε`-close to `t`; the target focus preserving near `t`.
Usually built via window focusing (`FocusTest.via`). -/
def FocusTest (f : F.obj hx.atl ⟶ G.obj hy.atl) (K : Finset ℝ) (t : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ δ > 0, ∃ X' Y' : Ribbon, ∃ (a : X'.Valid C) (b : Y'.Valid C'),
    ∃ r : X.Shrink X', (X'.times ⊆ ball K t ε) ∧
    ∃ c : Y.Clip Y' (ball Y.star.face t δ),
    ∃ g : F.obj a.atl ⟶ G.obj b.atl,
      f ≫ G.map (hy.trim b c.toShrink) = F.map (hx.trim a r) ≫ g

/-- Restriction arrow when focusing on the axes `I`. -/
abbrev spot (I : Finset ℝ) (t : ℝ → ℝ) (r : ℝ) :=
  hx.trim (hx.focus_stays I t r) (X.shrink_focus ..)

omit [Preadditive D] [F.Additive] [G.Additive] in
lemma FocusTest.via [Preadditive D]
    (F : Ocean C ⥤ D) [F.Additive] (G : Ocean C' ⥤ D) [G.Additive]
    {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C')
    {K : Finset ℝ}
    {t : ℝ → ℝ} {ε : ℝ} {f : F.obj hx.atl ⟶ G.obj hy.atl}
    (hε : 0 < ε) (hK : K ⊆ X.star.face) {r : ℝ} (hr : 0 < r)
    (g : F.obj (hx.focus_stays K t ε).atl ⟶ G.obj (hy.focus_stays Y.star.face t r).atl)
    (sq : f ≫ G.map (spot hy Y.star.face t r) = F.map (spot hx K t ε) ≫ g) :
    FocusTest F G hx hy f K t ε :=
  ⟨_, div_pos hr (by norm_num), _, _, hx.focus_stays K t ε, hy.focus_stays Y.star.face t r,
    X.shrink_focus .., X.times_focus t hK hε, Y.clip_focus .., g, sq⟩

/-- Naturality on retained sectors by locality test. -/
lemma local_prism {s : Times}
    (f : F.obj hx.atl ⟶ G.obj hy.atl)
    (free : (hy.prism.image G).FreeFrom (F.obj hx.atl))
    (hxK : K ⊆ X.star.face) (hyK : K ⊆ Y.star.face)
    (hs : IsSector K s)
    (test : ∀ t ε, 0 < ε → FocusTest F G hx hy f K t ε) :
    F.map (hx.prism.cut s) ≫ f = f ≫ G.map (hy.prism.cut s) := by
  refine SectorProj.locality (f:=f) (hx.prism.image F) _ (hy.prism_tight.image G)
    free hxK hyK ?_ hs
  intro t ε hε
  obtain ⟨δ, pos, _, _, a, b, r, times, c, g, sq⟩ := test t ε hε
  refine ⟨δ, pos, SectorProj.locality_test _ _ _ _ (G.map (hy.unclip b c)) g ?_ ?_ sq⟩
  · rw [SectorProj.image_cut, ← F.map_comp, hx.prism_trim_of_times _ _ _ times]
    exact IsSector.ball.mono hxK
  · rw [SectorProj.image_cut, ← G.map_comp, hy.trim_unclip]

omit [Preadditive D] [F.Additive] [G.Additive] in
/-- Given an intertwining square with the restrictions, if the horizontal
arrows respect the sector, there is also an intertwining square with the
clip inverses. -/
lemma unclip_square [Preadditive D]
    (F : Ocean C ⥤ D) [F.Additive] (G : Ocean C' ⥤ D) [G.Additive]
    {X Y X' Y' : Ribbon} (hx : X.Valid C) (hy : Y.Valid C')
    {s : Times}
    (a : X'.Valid C) (b : Y'.Valid C')
    (r : X.Clip X' s) (c : Y.Clip Y' s)
    {f : F.obj hx.atl ⟶ G.obj hy.atl} {g : F.obj a.atl ⟶ G.obj b.atl}
    (hf : F.map (hx.prism.cut s) ≫ f = f ≫ G.map (hy.prism.cut s))
    (hg : F.map (a.prism.cut s) ≫ g = g ≫ G.map (b.prism.cut s))
    (sq : f ≫ G.map (hy.trim b c.toShrink) = F.map (hx.trim a r.toShrink) ≫ g) :
    F.map (hx.unclip a r) ≫ f = g ≫ G.map (hy.unclip b c) := by
  rw [← hx.unclip_prism, F.map_comp, Category.assoc, hf,
    ← hy.trim_unclip b c, G.map_comp, ← Category.assoc f, sq,
    Category.assoc _ g, ← Category.assoc, ← F.map_comp, hx.unclip_trim,
    ← Category.assoc, hg, Category.assoc, ← G.map_comp, hy.prism_unclip]

end Rays

namespace Ribbon.Valid

variable {C : Context} {X Y : Ribbon} {K : Finset ℝ} {s : Times}
  (hx : X.Valid C) (hy : Y.Valid C)

lemma local_prism (f : hx.atl ⟶ hy.atl)
    (hxK : K ⊆ X.star.face) (hyK : K ⊆ Y.star.face)
    (hs : IsSector K s)
    (test : ∀ t ε, 0 < ε → FocusTest (𝟭 _) (𝟭 _) hx hy f K t ε) :
    hx.prism.cut s ≫ f = f ≫ hy.prism.cut s :=
  Rays.local_prism (𝟭 _) (𝟭 _) hx hy f (@prism_free _ _ hy _) hxK hyK hs test

lemma local_prismAt (v : Place ℚ)
    (f : hx.atl.LA v ⟶ hy.atl.LA v)
    (hxK : K ⊆ X.star.face) (hyK : K ⊆ Y.star.face)
    (hs : IsSector K s)
    (test : ∀ t ε, 0 < ε → FocusTest (atPlace C v) (atPlace C v) hx hy f K t ε) :
    (hx.prism.cut s).localMap v ≫ f = f ≫ (hy.prism.cut s).localMap v :=
  Rays.local_prism (atPlace C v) (atPlace C v) hx hy f (@prismAt_free _ _ hy v _) hxK hyK hs test

end Ribbon.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
