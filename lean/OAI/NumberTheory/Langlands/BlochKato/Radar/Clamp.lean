module

public import OAI.NumberTheory.Langlands.BlochKato.CoreAPI
import OAI.Analysis.Langlands.Age.Support
public import OAI.NumberTheory.Langlands.BlochKato.Radar.AnchorLaws.AnchorAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.ClampEdge
import OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads.GaugeTop
import OAI.NumberTheory.Langlands.BlochKato.Radar.Core.PullScale
import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Tame
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Ray norm bound on a single positive change

A paint along a compact divisor with a nonnegative score gives an
anchor whose norm is bounded by the footprint times the generic
score norm. Proof: for every strike, anchor the *clamped* model.
Its rank is known via gauge readings; this bounds the call relative
to the free rail.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Radar

open Section Fam _root_.MeasureTheory _root_.Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
    [F.Sound] [OrdinaryAPI] [PaintAPI] [Scope.SunAPI]
variable {d : B.D} (hd : 0 ≤ d) {X : Score2 F.Generic} (hx : X.Bounded)
  (ha : ∀ t, F.Actual (X.ge t))

local notation "M" => F.free.paint d X

include hd hx ha

omit [OrdinaryAPI] [Scope.SunAPI] in
private theorem pt_paint {g : Gauge F} (hg : g.Reads) :
    g.scope.pt M = g.scope.sun (X.scale (g.val d)) :=
  F.pf.global_paint hg hd hx ha

private theorem start (g : Gauge F) (hg : g.Reads) :
    g.J ⊤ M = X.mean * g.val d := by
  rw [hg.J_top, pt_paint hd hx ha hg, hg.valid.sf.sun_rk, Score2.toScore_scale,
    Score.mean_scale _ (g.val.nonneg hd), mul_comm]

variable [Scope.RoomAPI] [BasicAPI]

private theorem cell (t : ℝ) (g : Gauge F) (hg : g.Reads) :
    g.J ⊤ (M ⊓ F.line (t • d)) = (X.mean - ∫ v, max (v - t) 0 ∂X.law) * g.val d := by
  rw [sub_mul, ← start hd hx ha g hg, hg.J_top, hg.J_top,
    hg.valid.fm.pt_inf trivial trivial, pt_paint hd hx ha hg, hg.pt_line,
    map_smul, smul_eq_mul, mul_comm t]
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← gap]
  rw [hg.valid.sun_call X (g.val.nonneg hd), mul_comm]

variable [SecondCountableTopology G]
variable {R : Radar F} (h : R.AnchorLaws) (k : R.Core)
  (hc : (B.age d).Compact) (hm : (F.free.paint d X).Tame)
  {p : Nat.Primes} (hp : p ∈ B.good) {s : ℝ} (hs : 0 < s)

include h k hc hm hp hs

private theorem test (hm0 : F.free ≤ M) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ z ∂legMeasure G p,
      gap (R.moor p s z M) (shift 0 (B.foot z s d * t)) ≤
        B.foot z s d * ∫ v, max (v - t) 0 ∂X.law := by
  let a := k.affine.toAdmFacts
  let L := F.line (t • d)
  have htd := smul_nonneg ht hd
  have htc : (B.age (t • d)).Compact := by rw [map_smul]; exact hc.smul t
  have hl : L.Tame := by
    simpa only [free, F.basic.twist_line, add_zero] using (Model.Tame.free a).twist a htc
  have hl0 : F.free ≤ L := F.line_mono htd
  have hn := hm.inf a hl
  have hn0 := le_inf hm0 hl0
  filter_upwards [h.moor_le hp hs hn hm hn0 inf_le_left,
    h.moor_le hp hs hn hl hn0 inf_le_right,
    h.moor_line hp hs htd htc, h.moor_rk hp hs hn hn0, h.moor_rk hp hs hm hm0,
    k.pull_scale (start hd hx ha) hp, k.pull_scale (cell hd hx ha t) hp]
    with z hl hr hi hk he hs ht
  rw [B.foot_smul] at hi
  rw [mul_comm _ t, ← hi, gap]
  refine (sub_le_sub_left (rk_mono (le_inf hl hr)) _).trans_eq ?_
  rw [he, hk, hs, ht]
  ring

/-- Anchored norm bound (whole ray). -/
theorem AnchorLaws.moor_norm_paint (hx0 : 0 ≤ X) :
    ∀ᵐ z ∂legMeasure G p, dist (R.moor p s z M) 0 ≤ B.foot z s d * dist X 0 := by
  have hm0 : F.free ≤ M := by simpa using F.free.paint_lower hd hx (a := 0) hx0
  let J := {t : ℚ // (0 : ℝ) ≤ t}
  filter_upwards [h.moor_free hp hs, h.moor_le hp hs (Model.Tame.free k.affine.toAdmFacts)
    hm le_rfl hm0,
    ae_all_iff.mpr (fun t : J => test hd hx ha h k hc hm hp hs hm0 t.val t.property)]
    with z hf hy ht
  rw [hf] at hy
  exact (k.ray_valid hp hs z).dist_le_of_call (B.foot_nonneg _ hs.le hd) hy
    (fun t h => ht ⟨t,h⟩)

end OAI.NumberTheory.Langlands.BlochKato.Radar
