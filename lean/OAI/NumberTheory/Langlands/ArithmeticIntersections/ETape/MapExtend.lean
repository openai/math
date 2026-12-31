module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.TapeFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Frame.Descent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.SbFactor

/-!
## Extension of a carrying arrow to an emitter tape map
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

open Filter Offset

private theorem slot_extension {t' : ETape P L}
    (hp : P.Valid) (ht : t.Laws) (ht' : t'.Laws)
    {g : TArrow t t'} (hg : g.Carries) :
    ∃ a, Map.Valid (t := t) (t' := t') ⟨g, a⟩ := by
  -- Lift on a tail.
  have lifts (B) : ∀ᶠ w in atTop, ∃ f, t.ev B w ≫ₐ g w = f ≫ₐ t'.ev B w := by
    filter_upwards [hg.ev B, eventually_gt_atTop B.mass] with w he hw
    have sat := ht'.ev_sat hw
    have hsat : (t'.T w).IsSat (t'.evG B w).range (t'.ev B w).range :=
      ⟨Bundle.fiber_range (t'.S B w) _ _, sat.bundle⟩
    obtain ⟨f, hf⟩ := sat.monic.exists_lift (t.ev B w ≫ₐ g w) (by
      rw [hsat.le_iff, Bundle.fiber_range (t.S B w), Bundle.map_seq _ (t.T w), Mor.range_seq]
      exact he)
    exact ⟨f, hf.symm⟩
  have lifted (B) : ∃ f : ∀ w, Mor (t.S B w).obj (t'.S B w).obj, ∀ᶠ w in atTop, t.ev B w ≫ₐ g w = f w ≫ₐ t'.ev B w := by
    classical
    exact ⟨fun w => if h : ∃ f, t.ev B w ≫ₐ g w = f ≫ₐ t'.ev B w then h.choose else 0,
      (lifts B).mono fun w h => by simp only [dite_eq_left h]; exact h.choose_spec⟩
  choose f hf using lifted
  have rad (B) : ∀ᶠ u in atTop, ∀ w, u ≤ w → ∀ p,
      t.radS p B u w ≫ₐ f B u = f B w ≫ₐ t'.radS p B u w := by
    obtain ⟨x,hx⟩ := eventually_atTop.mp (hf B)
    filter_upwards [eventually_gt_atTop B.mass, eventually_ge_atTop 0, eventually_ge_atTop x]
      with u hu hu0 hxu w hw p
    apply (ht'.ev_sat hu).monic.cancel.mp
    rw [Mor.seq_assoc, ← hx _ hxu, ← Mor.seq_assoc, ← ht.ev_radT _ _ hu0 hw,
      Mor.seq_assoc, hg.respects p hu0 hw, ← Mor.seq_assoc, hx _ (hxu.trans hw), Mor.seq_assoc,
      ht'.ev_radT _ _ hu0 hw, Mor.seq_assoc]
  -- Descend.
  let a : SArrow t t' := fun B w =>
    (t.frameS B w).descend (t'.frameS B w) (fun b => f B (w+b))
  have ma B w : (t.frameS B w).Maps (t'.frameS B w) (fun b => f B (w+b)) (a B w) := by
    refine (ht.good hp B w).descend (ht'.good hp B w).toFits ?_
    filter_upwards [large_prop w (rad B)] with b hb c hc i
    exact hb _ (add_le_add_right hc _) _
  refine ⟨a, hg.respects, ?_, ?_, ?_⟩
  · intro p B u w h
    refine (ht.good hp B w).eq ((ht.maps_rad p B h).seq (ma B u))
      ((ma B w).seq (ht'.maps_rad p B h)) ?_
    filter_upwards [large_prop u (rad B)] with b hb
    exact hb _ (add_le_add_left h _) _
  · intro B w hw
    have mg : (t.frameT w).Maps (t'.frameT w) (fun b => g (w+b)) (g w) :=
      (eventually_ge_atTop 0).mono fun _ h _ => hg.respects _ hw (le_add_of_nonneg_right h)
    exact (ht.good hp B w).eq ((ht.maps_ev B hw).seq mg) ((ma B w).seq (ht'.maps_ev B hw))
      (large_prop w (hf B))
  · intro B C w h
    refine (ht.good hp C w).eq ((ht.maps_res w h).seq (ma B w))
      ((ma C w).seq (ht'.maps_res w h)) ?_
    filter_upwards [large_prop w (hf B), large_prop w (hf C), large w B.mass, large w 0]
      with b hB hC hb hb0
    apply (ht'.ev_sat hb).monic.cancel.mp
    rw [Mor.seq_assoc, ← hB, ← Mor.seq_assoc, ht.res_ev h hb0.le, hC, Mor.seq_assoc,
      ht'.res_ev h hb0.le]

theorem extendMap_valid {t' : ETape P L} {g : TArrow t t'}
    (hp : P.Valid) (ht : t.Laws) (ht' : t'.Laws) (hg : g.Carries) :
    (extendMap t t' g).Valid := by
  have h := slot_extension hp ht ht' hg
  rw [extendMap, extendSlot, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
