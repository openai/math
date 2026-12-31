module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer.LayerUL
public import OAI.NumberTheory.Langlands.RankPP.Window.WindowRescale
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic

/-!
# Windows corroborated by layers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open Filter Topology
open scoped Ac NNReal

variable {S : RankPP Mat}

/-- Identical gap and scale. -/
structure Same (W V : S.Window) : Prop where
  scale : W.scale = V.scale
  gap {a} (p q : S.pred a) : W.gap p q = V.gap p q

theorem Same.bonus {W V : S.Window} (h : Same W V) {a} (p q : S.pred a) :
    W.bonus p q = V.bonus p q :=
  add_left_cancel (a := W.gap p q) (by
    rw [W.gap_add_bonus, h.gap, V.gap_add_bonus, h.scale])

theorem Same.inc {W V : S.Window} (h : Same W V) {a} (p q : S.pred a) :
    W.sp p ≤ W.sp q ↔ V.sp p ≤ V.sp q := by
  rw [← W.gap_eq_zero, ← V.gap_eq_zero, h.gap]

/-- Gaps at all depths corroborated by layers. -/
def Backed (W : ℝ≥0 → S.Window) : Prop :=
  ∃ L : Layer S, ∀ d, Same (L d) (W d)

theorem Backed.ul [RankQuotients.{0}]
    {I : Type} {U : UFrame I} {P : I → RankPP Mat} {Q : RankPP.UL U P S}
    {W : ∀ i, ℝ≥0 → (P i).Window} {V : ℝ≥0 → S.Window}
    (H : ∀ d, Q.WindowUL (fun i => W i d) (V d))
    (hb : ∀ i, Backed (W i)) : Backed V := by
  choose L h using hb
  have t (d) : Tendsto (fun i => (L i d).scale) U.f (𝓝 (V d).scale) :=
    (H d).tendsto_scale.congr' (.of_forall fun i => (h i d).scale.symm)
  obtain ⟨M, ⟨m⟩⟩ := Layer.exists_ul Q L fun d => ⟨_, t d⟩
  refine ⟨M, fun d => ⟨tendsto_nhds_unique (m.wnd d).tendsto_scale (t d), ?_⟩⟩
  intro a p q
  obtain ⟨p, rfl⟩ := Q.surj p
  obtain ⟨q, rfl⟩ := Q.surj q
  exact tendsto_nhds_unique_of_eventuallyEq ((m.wnd d).tendsto_wgap p q)
    ((H d).tendsto_wgap p q) (.of_forall fun i => (h i d).gap _ _)

private theorem scaleGap (W : S.Window) (r hr) {a} (p q : W.dst.pred a) :
    (W.rescale r hr).dst.len.gap (W.rescaleMap r hr p) (W.rescaleMap r hr q) =
      r * W.dst.len.gap p q := by
  unfold RawPP.Length.gap
  rw [← RawPP.Hom.app_inf, W.len_rescaleMap, W.len_rescaleMap, mul_sub]

def Layer.rescaling (L : Layer S) (r : ℝ) (hr : 0 < r) :
    Layer.Assemble (fun _ : Unit => L) (fun d => (L d).rescale r hr) where
  cls d _ p := (L d).rescaleMap r hr (p ())
  surj d _ p := by
    obtain ⟨q, h⟩ := ((L d).dst.rescaleQuot r hr).surj p
    exact ⟨fun _ => q, h⟩
  cls_top _ := RawPP.Hom.app_top _
  cls_bot _ := RawPP.Hom.app_bot _
  cls_sup _ _ _ _ := RawPP.Hom.app_sup _ _ _
  cls_inf _ _ _ _ := RawPP.Hom.app_inf _ _ _
  cls_map _ _ _ _ _ := RawPP.Hom.app_map _ _ _
  sp_repr p := ⟨fun _ => p, fun _ => rfl⟩
  gap t h _ p q := by rw [scaleGap, scaleGap, L.lift_gap]

theorem Backed.rescale {W : ℝ≥0 → S.Window} (h : Backed W) (r : ℝ) (hr : 0 < r) :
    Backed (fun d => (W d).rescale r hr) := by
  obtain ⟨L, h⟩ := h
  refine ⟨(L.rescaling r hr).layer, fun d => ?_⟩
  change Same ((L d).rescale r hr) ((W d).rescale r hr)
  exact ⟨by simp [(h d).scale], fun _ _ => by simp [(h d).gap]⟩

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
