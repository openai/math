module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Valid.Jump

/-!
# Upper price for masks

Assume the padded print. Jump strips, then remainder in each wing.
The upgrade integral is exactly the mask fee.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical World Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L I J W : Type}

namespace Canvas

variable [Engine] [Nontrivial N] [Finite L] {D : Stage p N (.fixed L)}
variable {w v : World D} {a : Apt N} {B : ℝ}
variable {r : Config I J W} {hr : r.Valid}
variable [Fintype J] {m : Canvas p L I J}

variable [Fintype W] [Nonempty J] [Fintype I]

omit [Engine] in
private lemma fee (hr : r.Valid) :
    r.maskFee =
      (∑ i, ∑ s, ∑ j, r.jump s (r.F i s j) (fun _ => r.d i s j)) +
      ∑ i, ∑ s, r.jump s (r.head i) (r.low i s) := by
  unfold Config.maskFee Config.jump
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  have hi (j) : IntegrableOn (fun q => (r.F i s j q - r.d i s j)⁺) (r.band s) (Λ Plane) :=
    ((hr.int_F ..).sub (hr.int_const ..)).pos_part
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_add]
  · congr 1
    funext q
    have eq (b c : ℝ) : (b-c)⁺ = (b - min b c)⁺ := by
      rcases le_total b c with h|h
      · simp [min_eq_left h, posPart_eq_zero.mpr (sub_nonpos.mpr h)]
      · rw [min_eq_right h]
    rw [Config.tax, Config.low, ← eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (posPart_eq_self.mpr (sub_nonneg.mpr (hr.le_F ..))).symm
  · exact integrable_finsetSum _ fun j _ => hi j
  · exact ((hr.int_head ..).sub (hr.tLow ..).int).pos_part

lemma upper (h : m.Ready hr a 0 w) (hp : m.Print r a w) :
    w.Bid r.maskFee (fun v _ => m.Paint r a 0 v) := by
  have hu (i s j) := hr.jumping_on (hr.tF i s j) (hr.tConst (r.d i s j))
    (h.u i s j) (h.side i s j)
    (.of_forall fun _ _ => layer_of_grade (by simpa using h.gu i s j))
  rw [fee hr]
  refine (ladder_sum fun i => ladder_sum fun s => ladder_sum (hu i s)).bid.bind fun v hv ht => ?_
  have ht : m.Tint r a 0 v := fun i s j => by simpa using ht i s j
  have hv' := (ht.print_iff (h.extend hv)).mp (hp.extend h hv)
  have hk (i s) := hr.jumping (hr.tHead i) (hr.tLow i s) (h.extend hv |>.cv i)
    ((hv' i).layers.le fun _ hq => (hr.peak_band i hq).ge)
  refine (ladder_sum fun i => ladder_sum (hk i)).bid.map fun u hu hk =>
    ⟨ht.extend (h.extend hv) hu, fun i => ?_⟩
  filter_upwards [(hv' i).extend (h.extend hv |>.cv i) hu, eventually_all.mpr (hk i)] with q hp hk
  rw [sub_zero]
  by_cases hm : ∃ s, q ∈ r.band s
  · obtain ⟨s,hs⟩ := hm
    exact hk s hs
  rwa [← r.peak_head i (not_exists.mp hm)]

end Canvas

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
