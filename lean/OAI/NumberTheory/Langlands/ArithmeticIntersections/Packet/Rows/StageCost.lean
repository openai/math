module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Cost
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.CutGauge
import OAI.NumberTheory.Langlands.CopiesCost

/-!
# Unary price data instantiated in stages
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

open Langlands

variable {S : Space} {T : Stage G ℝ S} (t : T.Priced) (i : ℝ)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma pair_sup_inf {X : MP G ℝ} (hx : X.Fresh i) (f g : Profile G) :
    Finsupp.single i f ⊔ (X + Finsupp.single i g) = X + Finsupp.single i (f ⊔ g) ∧
    Finsupp.single i f ⊓ (X + Finsupp.single i g) = Finsupp.single i (f ⊓ g) := by
  constructor <;> ext j <;> by_cases h : i = j
  · subst j; simp [hx.zero]
  · simp [h]
  · subst j; simp [hx.zero]
  · simp [h]

include t in
public theorem stage_cost :
    ∃ h : ℝ → Profile G → ℝ≥0∞, CostData T.slots.number h ∧
      ∀ P : Chart G ℝ, P.Fresh i → ∀ f,
        (T.gauge i).cut (T.slots.slot P (.single i f)) = h P.width f := by
  choose P hp fr using Chart.exists_width_fresh G i
  let h d (f : Profile G) := (T.gauge i).cut (T.slots.slot (P d) (.single i f))
  have read (Q : Chart G ℝ) (hq : Q.Fresh i) {d} (hd : Q.width = d) (f : Profile G) :
      (T.gauge i).cut (T.slots.slot Q (.single i f)) = h d f := by
    simpa using t.zoom hq (fr d) 1 (by rw [hd,hp]; simp) (.single i f)
  refine ⟨h, ⟨?_,?_,?_,?_,?_⟩, fun Q hq => read Q hq rfl⟩
  · intro d
    have hc : Continuous (Finsupp.single i : Profile G → MP G ℝ) :=
      (isometry_iff_dist_eq.mpr (MP.dist_single i)).continuous
    exact (T.gauge i).lsc_cut.comp
      ((t.seams.mds.slot_interp (P d)).continuous.comp hc)
  · intro d f hf
    unfold h
    rw [(t.seams.mds.slot_full _).mpr (by rw [MP.mass_single, hp]; exact hf)]
    exact ((T.period i).flat_obj (fr d)).2
  · intro d e hd f g hf
    obtain ⟨X,hx,hfX,-⟩ := MP.exists_fresh_mass_sup (G := G) i 0 (sub_nonneg.mpr hd)
    have R := read _ ((fr e).cut hfX) (d := d) (by rw [Chart.width_cut,hp,hx]; abel)
    simp_rw [Slots.slot_cut] at R
    have H := (T.gauge i).cut_submod (T.slots.slot (P e) (.single i f))
      (T.slots.slot (P e) (X + .single i g))
    obtain ⟨hs,hi⟩ := pair_sup_inf i hfX f g
    rw [← t.seams.mds.slot_sup, ← t.seams.mds.slot_inf, hs, hi, R, R] at H
    · exact H
    · rw [hs, MP.mass_add, MP.mass_single, hp, hx]
      linarith
  · intro d f z
    have H := t.zoom (fr d) (fr (d / scale z)) z (by
      rw [hp,hp,mul_div_cancel₀ _ (scale_pos z).ne']) (.single i f)
    rw [MP.zoom_single] at H
    exact H
  · intro d f hf
    convert t.tendsto_height (fr d) hf using 1
    rw [hp]

include t in
public theorem results_of_rows
    (hr : ∀ f g : Profile G, f.Jordan → g.Jordan →
      ∃ u, Bound T.slots.number f g u ∧
        Pays T.slots.number f g u) :
    Results T := by
  refine ⟨fun i => ?_,hr⟩
  obtain ⟨h,hd,hc⟩ := stage_cost t i
  refine ⟨h,hd,fun p b hb f => ?_⟩
  have H := hc ⟨p,b⟩ hb f
  rw [Slots.slot_eq, Slots.atPack, (T.gauge i).cut_copies, Pack.card_keys] at H
  simpa [Pack.size] using! H

end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
