module

public import OAI.NumberTheory.Langlands.Arrows.Scene.PackCuts
public import OAI.NumberTheory.Langlands.Arrows.Atlas.AtlasHom

/-!
# Score coordinates of morphisms
-/

@[expose] public section
noncomputable section

open OAI.Geometry.Langlands

namespace OAI.NumberTheory.Langlands.Arrows.Scene
variable {C D : Ac.{0}} {S : Scene C} {T : Scene D} {F : AF C D} {r : ℝ}

namespace Hom
variable (h : S.Hom T F r) (i : S.Indicators) (j : T.Indicators) {X : C}

/-- Action on indicators. -/
def mapInd (u : Sb (i.gen X)) : Sb (j.gen (F X)) :=
  (j.lamp _).symm ⟨_, h.isLamp (i.isLamp u)⟩

theorem read_mapInd (u : Sb (i.gen X)) :
    j.lens.read (h.mapInd i j u) = h (i.lens.read u) :=
  j.read_symm_lamp _

/-- The rank-scaling map at indicator level. -/
def onIndicators (X : C) : RankHom (Sb (i.gen X)) (Sb (j.gen (F X))) where
  toFun := h.mapInd i j
  map_sup' u v := j.lens.read_injective (by simp only [Lens.read_sup, read_mapInd, h.map_sup])
  map_inf' u v := j.lens.read_injective (by simp only [Lens.read_inf, read_mapInd, h.map_inf])
  map_top' := j.lens.read_injective (by rw [read_mapInd, i.lens.read_top,
    j.lens.read_top, map_anchor])
  map_bot' := j.lens.read_injective (by rw [read_mapInd, i.lens.read_bot,
    j.lens.read_bot, map_anchor])
  scale := r
  scale_nonneg := h.nonneg
  rk_apply' u := by
    rw [Sb.rk_eq, Sb.rk_eq, ← i.rk_read, ← j.rk_read, read_mapInd, h.rk_map]

@[simp] theorem onIndicators_scale (X : C) : (h.onIndicators i j X).scale = r := rfl

theorem read_onIndicators (u : Sb (i.gen X)) :
    j.lens.read (h.onIndicators i j X u) = h (i.lens.read u) :=
  h.read_mapInd i j u

end Hom

theorem Indicators.pack_eq_of_squeeze [RecognitionAPI.{0}] [S.IsCone]
    (i : S.Indicators) {X : C} {x : S.P X} {G : Score (Sb (i.gen X))}
    (lo : ∀ ⦃s t⦄, s < t → i.lens.read (G.ge t) ≤ S.ramp x s t)
    (hi : ∀ ⦃s t⦄, s < t → S.ramp x s t ≤ i.lens.read (G.gt s)) :
    (i.pack x).toScore = G := by
  apply Score.ext
  funext t
  apply le_antisymm
  · rw [G.ge_eq_iInf_gt]
    exact le_iInf₂ fun s hs => i.lens.read_le_read.mp
      ((i.read_ge_le_ramp x hs).trans (hi hs))
  · rw [(i.pack x).ge_eq_iInf_gt]
    exact le_iInf₂ fun s hs => i.lens.read_le_read.mp
      ((lo hs).trans (i.ramp_le_read_gt x hs))

namespace Hom
variable [S.IsCone] [T.IsCone]
variable (h : S.Hom T F r) (i : S.Indicators) (j : T.Indicators) {X : C}

theorem map_ramp (x : S.P X) (s t : ℝ) :
    h (S.ramp x s t) = T.ramp (h x) s t := by
  rw [ramp, ramp, h.map_sup, h.map_inf, h.map_dilate, h.map_shift, h.map_anchor, h.map_anchor]

variable [RecognitionAPI.{0}]

theorem pack_map (x : S.P X) :
    j.pack (h x) = (h.onIndicators i j X).mapScore2 (i.pack x) := by
  apply Score2.toScore_injective
  rw [RankHom.toScore_mapScore2]
  refine j.pack_eq_of_squeeze (fun _ _ p => ?_) (fun _ _ p => ?_)
  · rw [RankHom.ge_mapScore, read_onIndicators, ← h.map_ramp]
    exact h.monotone (i.read_ge_le_ramp x p)
  · rw [RankHom.gt_mapScore, read_onIndicators, ← h.map_ramp]
    exact h.monotone (i.ramp_le_read_gt x p)

theorem ge_pack_map (x : S.P X) (t : ℝ) :
    (j.pack (h x)).ge t = h.mapInd i j ((i.pack x).ge t) := by
  rw [h.pack_map i]; rfl

theorem gt_pack_map (x : S.P X) (t : ℝ) :
    (j.pack (h x)).gt t = h.mapInd i j ((i.pack x).gt t) := by
  rw [h.pack_map i]; exact RankHom.gt_mapScore (h.onIndicators i j X) _ t

end Hom
end OAI.NumberTheory.Langlands.Arrows.Scene

namespace OAI.NumberTheory.Langlands.Arrows.Atlas.Tracks

variable {I : Type} {n : I → ℝ} {C D : Ac.{0}} {A : Atlas n C} {B : Atlas n D}
  {g : A.gen.Indicators} {w : ∀ v, (A.loc v).Windows}
  {g' : B.gen.Indicators} {w' : ∀ v, (B.loc v).Windows}
variable [AtlasTheorem] {q : AR.Hom (A.present g w) (B.present g' w')}
  {r : ℝ} {h : A.Hom B q.row r} {X : C}

theorem genSub_eq_mapInd (p : Tracks q h) (u : Sb (g.gen X)) :
    q.genSub u = h.gen.mapInd g g' u :=
  g'.lens.read_injective ((p.read_genSub u).trans (h.gen.read_mapInd ..).symm)

variable [RecognitionAPI.{0}]

theorem ge_pack_gen (p : Tracks q h) (x : A.gen.P X) (t : ℝ) :
    (g'.pack (h.gen x)).ge t = q.genSub ((g.pack x).ge t) := by
  rw [h.gen.ge_pack_map g, p.genSub_eq_mapInd]

theorem gt_pack_gen (p : Tracks q h) (x : A.gen.P X) (t : ℝ) :
    (g'.pack (h.gen x)).gt t = q.genSub ((g.pack x).gt t) := by
  rw [h.gen.gt_pack_map g, p.genSub_eq_mapInd]

end OAI.NumberTheory.Langlands.Arrows.Atlas.Tracks
