module

public import OAI.NumberTheory.Beal.Sensor.Phase
public import OAI.NumberTheory.Beal.Sensor.Bounded
import OAI.NumberTheory.Beal.Sensor.Toll

/-! Accounting for pages in the sensor transmission. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open MeasureTheory

variable [Finite X] [Nonempty X] [Fintype D]

private theorem at_target (s : J) :
    R.pageRead S.target s = if R.live then P.read L S.δ s else ⊥ := by
  by_cases h : R.live
  · unfold pageRead bare sig
    simp only [h, ite_true]
    rfl
  rw [ite_eq_right h, pageRead, bare, ite_eq_right h, TapList.read_zero, bot_sup_eq]
  refine le_bot_iff.mp (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
  split
  · refine Read.le_iff.mpr fun W x hx => (World.sees_read (R.sig_typed i)).mpr ⟨hx.assigns, ?_⟩
    simp only [sig, ite_eq_right h]
    exact W.has_const _ _
  · exact le_rfl

variable [Fintype J]

private theorem sum_price_le (lower : Bool) {f g : D → Fin N → ℝ → ℝ}
    (h : ∀ i j,
      (L.view (P.win i).cut .id 0 (f i j)).defect (L.view (P.win i).cut .id 0 (g i j)) ≤
        const L.U (S.slotErr T lower i j)) :
    ∑ s, (R.pageRead f s).cost ≤ ∑ s, (R.pageRead g s).cost + const L.U (S.error T lower) := by
  rw [error, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => Read.UB.cost ?_
  rw [pageRead, pageRead, map_sum]
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => ?_) _
  rw [map_sum]
  refine Read.ub_finset_sup fun j _ => ?_
  split
  · exact (Probe.read_ub (R.sig_typed i) _ _).weaken (h i j)
  · exact (Read.ub_refl _).weaken ((Probe.defect_nonneg ..).trans (h i j))

/-- Page floor cost. -/
def pageBill (_R : S.Run T L) :=
  ∑ s, const L.U (A.drift (up (S.raiseBy T s)))

variable [Costs] [Profiles]

private theorem sum_target :
    ∑ s, (R.pageRead S.target s).cost = const L.U R.protocol := by
  simp only [R.at_target, protocol]
  split
  · rw [P.cost_eq]
  · simp

/-- Cost of shifted pages, with error. -/
theorem pages_cost (lower : Bool) :
    |(R.pages lower).cost - R.pageBill - const L.U R.protocol| ≤
      const L.U (S.error T lower) := by
  rw [pages, Read.pi_cost]
  simp only [Read.cost_raise _ (R.raise_nonneg _),
    Read.cost_tap_drift (R.raise_nonneg _), onPage, mk_const]
  rw [Finset.sum_add_distrib, pageBill, add_sub_cancel_right, ← R.sum_target,
    abs_sub_le_iff]
  have ht i j : Window 0 (S.target i j) := (P.band i j).window_lid ..
  constructor
  · exact sub_le_iff_le_add'.mpr (R.sum_price_le lower fun i j =>
      slot_defect L _ (R.ok.window lower i j) (ht i j))
  · refine sub_le_iff_le_add'.mpr (R.sum_price_le lower fun i j => ?_)
    rw [slotErr]
    simpa only [abs_sub_comm (S.target i j _)] using
      slot_defect L (P.win i).cut (ht i j) (R.ok.window lower i j)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
