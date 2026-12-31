module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryChange
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintGain

/-!
# Lower solar earnings for the loaded modification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}
  {x : Score2 F.Generic}

private lemma bounds (hx : F.Trial x) :
    x.FiniteStep ∧ (∀ t, F.Regular (x.ge t)) := by
  obtain ⟨n,C,s,hc,-,rfl⟩ := hx
  exact ⟨C.finiteStep_point _,fun t => hc _⟩

variable [F.Sound] [BasicAPI]

lemma paint_glue (hm : On f M) (hg : 0 ≤ g) (hx : F.Trial x) :
    Glue (B.rel f) (B.rel g) M (F.free.paint (B.rel g) x)
      (M.paint (B.rel g) x) :=
  ⟨M.near_paint (B.rel_nonneg.mpr hg) (bounds hx).1.bounded,
   Model.near_paint_of_near (B.rel_nonneg.mpr hg) (bounds hx).1.bounded hm.near⟩

lemma paint_sum (hf : 0 ≤ f) (hg : 0 ≤ g) (hx : F.Trial x) :
    M.paint (B.rel (f+g)) x = (M.paint (B.rel f) x).paint (B.rel g) x := by
  rw [map_add, Model.paint_twice _ (B.rel_nonneg.mpr hf) (B.rel_nonneg.mpr hg)
    (bounds hx).1.bounded]

namespace Valid

variable (h : S.Valid) [AxisAPI] [OrdinaryAPI] [RRAPI]

include h

lemma sunlight (hg : 0 ≤ g) (hx : F.Trial x) :
    On g (F.free.paint (B.rel g) x) :=
  ⟨⟨F.free.near_paint (B.rel_nonneg.mpr hg) (bounds hx).1.bounded,
    h.radar.affine.free.paint h.radar.affine (B.rel_nonneg.mpr hg)
      (bounds hx).1 (bounds hx).2⟩,hg⟩

lemma painted (hm : On f M) (hg : 0 ≤ g) (hx : F.Trial x) :
    On (f+g) (M.paint (B.rel g) x) := by
  have ne := (paint_glue hm hg hx).near hm.nonneg (B.rel_nonneg.mpr hg) hm.near
  rw [← map_add] at ne
  exact ⟨⟨ne, hm.adm.paint h.radar.affine (B.rel_nonneg.mpr hg)
      (bounds hx).1 (bounds hx).2⟩,add_nonneg hm.age hg⟩

lemma loaded_painted (hm : On f M) (hg : 0 ≤ g) (hx : F.Trial x) (k) :
    (S.loaded (M.paint (B.rel g) x)).model k = ((S.loaded M).model k).paint (B.rel g) x := by
  refine h.eq_of_glue (h.painted hm hg hx) ?_
  rw [map_add]
  have hn := B.rel_nonneg.mpr hg
  have e := h.load hm k
  exact ⟨Model.near_paint_of_near hn (bounds hx).1.bounded e.1,
    (e.2.mono (le_add_of_nonneg_right hn)).trans
      ((Model.near_paint _ hn (bounds hx).1.bounded).mono (le_add_of_nonneg_left hm.nonneg))⟩

variable [PaintAPI]

omit [BasicAPI] [AxisAPI] [OrdinaryAPI] in
lemma spot_solar (hg : 0 ≤ g) (hx : F.Trial x) :
    ∀ᵐ z ∂kappa G, S.spot (F.free.paint (B.rel g) x) z = S.mint.solar g x z := by
  filter_upwards [h.radar.rel_val (B.rel g)] with z e
  change _ = (S.R.rel z).scope.sun (dilate (g z) x)
  rw [Surface.age_rel] at e
  rw [Score2.dilate_eq, ← e]
  exact F.pf.global_paint (h.reads z) (B.rel_nonneg.mpr hg) (bounds hx).1.bounded
    (fun t => (F.rr.regular_good ((bounds hx).2 t)).1)

variable [Scope.RoomAPI] [Scope.SunAPI] [Scope.MeasAPI] [Radar.BlendAPI]
  [Slate.API] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

lemma solar_gain (hm : On f M) (hc : f.Compact)
    (hg : Paper B.score g) (hx : F.Trial x) :
    S.price M + S.mint.fare g x + S.mint.update (B.score.r g) (S.spot M) x +
      B.score.I g g * halfDist x 0 ≤ S.price (M.paint (B.rel g) x) := by
  have mx := hx.mem
  have mem : x ∈ S.mint.d.dom := S.base.projection.dom.symm ▸ mx
  rw [add_assoc (S.price M), ← (h.reissue hm hc).fare mem hg, add_assoc, ← le_sub_iff_add_le']
  let μ := Slate.keys L
  let T := S.loaded M
  let I := dist x 0 ^ 2 * B.form (B.rel g)
  have hi : B.score.I g g * halfDist x 0 = I := by
    dsimp [I, halfDist]
    rw [Age.Score.I_self, Surface.form_rel]
    ring
  rw [hi]
  change Age.V g * (T.axis false).potential x + Age.H g * (T.axis true).potential x -
    ⟪B.score.vec g,M.field x⟫ + I ≤ _
  rw [T.projection.pot_eq false mx.1, T.projection.pot_eq true mx.2,
      ← μ.avg_const I, ← μ.avg_const ⟪B.score.vec g,M.field x⟫,
      ← Lottery.avg_mul_left, ← Lottery.avg_mul_left, ← Lottery.avg_add,
      ← Lottery.avg_sub, ← Lottery.avg_add]
  unfold price Slate.chi
  rw [← Lottery.avg_sub]
  refine Lottery.avg_le _ (fun k => ?_)
  rw [h.loaded_painted hm hg.nonneg hx, real_inner_comm]
  have ha := h.loaded_adm hm k
  have w := (h.pull hm hc).response.congr (fun hy => (h.loaded_spectral hm k hy).symm)
  obtain ⟨n,C,s,he,hs,rfl⟩ := hx
  have p := ha.gain_paint_chain h.radar.affine (B.rel_nonneg.mpr hg.nonneg) C he hs
  rw [← w.point C he hs, Surface.deg_rel, Surface.cls_rel, polar] at p
  rw [mul_comm (Age.V g), mul_comm (Age.H g)]
  exact p

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
