module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Sector.Landing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Ask

/-!
# Literal cost of full requests, step requests and records
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

def postBit (P : Page s p N L) (x : Book N) (a : Set L) : Page s p N L :=
  { P with recs := P.recs ++ [.bit x a] }

lemma postBit_kit (f : Frame s) (P : Page s p N L) (x : Book N) (a : Set L) :
    (postBit P x a).kit f = (P.kit f).add {Offer.record x a} := by
  simp only [postBit, Page.kit, Kit.add, allStock_append, allStock_cons, allStock_nil,
    Icon.stock, Set.empty_union]
  rw [Set.union_right_comm]

lemma postBit_good {P : Page s p N L} (hp : P.Good) (x : Book N) (a : Set L) :
    (postBit P x a).Good :=
  ⟨hp.valid.mono (fun h r hr => h r (List.mem_append_left _ hr)), hp.legit⟩

open scoped NNRat

namespace Sector

variable {c : LocalScene p N} {P : Page c.s p N L} {S : Sale o c.s p N L} [Process] [Helpers]
variable {K : Kit c.s p N L}

theorem bit_expense (h : Landing c S K P)
    (x : Book N) (a : Set L) :
    Expense c S K P {Offer.record x a}
      (fun u => postBit u.H x (u.g ⁻¹' a)) := by
  apply expense h (.bit x a) Kit.legal_record
  · exact fun u => postBit_good u.good ..
  · exact fun _ => ⟨.refl _, ⟨_, rfl⟩, List.prefix_rfl⟩
  · exact fun _ => rfl
  · intro u
    rw [postBit_kit, Set.image_singleton]
    simp

private theorem request_expense (h : Landing c S K P)
    (d : Demand c.s p N L) (hd : d.Legit K.osc)
    (hp : Program c K (d.stock c.frame)) (hl : K.Legal (d.stock c.frame)) :
    Expense c S K P (d.stock c.frame) (fun u => ask u.H (d.pull u.g)) := by
  apply expense h hp hl
  · exact fun u => dock_good u h.good (by rw [h.osc]; exact hd)
  · exact fun _ => sub_ask
  · exact fun _ => rfl
  · intro u
    rw [kit_ask, ← Demand.pull_stock]

theorem step_expense (h : Landing c S K P)
    (x : Book N) {Z : Signal p L} (hZ : K.Open Z) (b : ℝ) (q : ℚ≥0) :
    let d := Demand.whole x (power c.frame q Z) (q * b)
    Expense c S K P {Offer.step c.frame x Z b q} (fun u => ask u.H (d.pull u.g)) := by
  intro d
  refine request_expense h d ?_ (.step x hZ b q) hZ.legal_step
  obtain ⟨t, ht⟩ := hZ
  exact ⟨t, fits_power _ ht _⟩

theorem full_expense (h : Landing c S K P)
    (x : Book N) {Z : Signal p L} (hZ : K.Open Z) (b : ℝ) :
    Expense c S K P (full c.frame x Z b) (fun u => ask u.H (.span x (Z ∘ u.g) b)) :=
  request_expense h (.span x Z b) hZ (.span x hZ b) hZ.legal_full

end Sector

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
