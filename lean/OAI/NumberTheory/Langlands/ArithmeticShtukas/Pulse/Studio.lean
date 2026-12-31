module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Booth
import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.HeatTwo
import OAI.NumberTheory.Langlands.EN.HeatSplitClosure

/-!
# Assembling the single-sector APIs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

theorem duets : Duets where
  laws {G _ _ _ _ p q r} h x := by
    obtain ⟨e,h⟩ := h
    have a := heatTwo p q (r.relabel e) h x
    have k (x y) : r x = r y ↔ r.relabel e x = r.relabel e y := e.injective.eq_iff.symm
    constructor
    · rw [entropy_eq _ _ k]; exact a.subadd
    · intro t
      rcases le_total 0 t with ht | ht
      · exact a.decrease ht
      rw [heat_nonpos _ _ ht]
    · rw [entropy_eq _ _ k]
      intro hj t
      rcases le_total 0 t with ht | ht
      · exact a.decrease_eq ht hj
      rw [heat_nonpos _ _ ht]
    · intro t ht
      rw [heat_eq _ _ k]; exact a.two ht

theorem studio (p : _root_.OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI) (l : PlaceTower.LensAPI)
    (f : ∀ p [Fact p.Prime], FoldAPI p) : Studio :=
  ⟨p,l,duets,heatSplitAPI,f⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
