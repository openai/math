module
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Basic
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Algebra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}

lemma wave_sum (a b : t.stock.Table) :
    t.wave w (a+b) f = t.wave w a f + t.wave w b f := by
  funext u
  apply (t.see _).injective
  apply funext
  rintro ⟨i,z,k⟩
  change t.ear _ _ _ u = t.ear _ (i,z,k) (t.wave w a f + t.wave w b f) u
  rw [ear_add,wave_note,wave_note,wave_note]
  simp only [Pi.add_apply,add_smul,fin_add]

lemma wave_sub (h : t.Tune _ f) (j : t.Tune _ g) :
    Agree (t.wave w a (f-g)) (t.wave w a f - t.wave w a g) := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [ear_sub,wave_note,wave_note,wave_note,← fin_sub]
  refine agree_fin fun y => ?_
  rw [← fin_sub]
  refine agree_fin fun x => ?_
  rw [← smul_sub,ear_sub]
  refine agree_smul _ ?_
  rw [beam,sub_mul]
  have c := color_lamp t.k (t.mic_typed w i y).color
  exact proj_sub _ ((h.color _).mul c) ((j.color _).mul c)

lemma wave_nil : Agree (t.wave w a 0) 0 := by
  simpa using wave_sub w (a := a) .zero .zero

abbrev chime (f : t.Note r) (i : t.RowLabel r) (j : Sector (Axis t.d)) (k : t.D) (y x) :=
  beam j (t.ear _ (i,x,k) f) (t.mic w i y)

lemma chime_color (h : t.Tune _ f) (i j k y x) :
    Colorful (chime w f i j k y x) :=
  (beam.typed j (h.color _) (t.mic_typed w _ _).color).color

lemma wave_proj (h : t.Tune _ f) (i z k) {j} (e : j ≤ t.hall i z) :
    Agree (proj j (t.ear _ (i,z,k) (t.wave w a f)))
      (∑ᶠ y, ∑ᶠ x, a z x y • chime w f i j k y x) := by
  rw [wave_note]
  have c y x := color_smul (a z x y) (chime_color w h i (t.hall i z) k y x)
  refine (proj_fin j (fun y => color_fin (c y))).trans (agree_fin fun y => ?_)
  refine (proj_fin j (c y)).trans (agree_fin fun x => ?_)
  exact (proj_smul _ _ (chime_color w h ..)).trans
    (agree_smul _ (proj_beam _ e (h.color _) (t.mic_typed w _ _).color))

lemma wave_after (h : t.Tune _ f) (i z k) {b} (hb : Colorful b) (j) :
    Agree (beam j (t.ear _ (i,z,k) (t.wave w a f)) b)
      (∑ᶠ y, ∑ᶠ x, a z x y • beam j (chime w f i (t.hall i z) k y x) b) := by
  rw [wave_note]
  have c y x := color_smul (a z x y) (chime_color w h i (t.hall i z) k y x)
  refine (beam.fin j (fun y => color_fin (c y)) hb).trans (agree_fin fun y => ?_)
  refine (beam.fin j (c y) hb).trans (agree_fin fun x => ?_)
  exact beam_smul _ _ (chime_color w h ..) hb

abbrev dais (t : Theater) (i : t.RowLabel r) (z) := t.trimSite i.2 (t.stock.color z)

lemma burner_disjoint (t : Theater) (i : t.RowLabel r) (z v) :
    DisjointSlope (t.burner v) (t.dais i z) :=
  ((t.fits.bricks v).disjoint t.valid (t.goodNode ..)).mono_right (t.trim_le ..)
