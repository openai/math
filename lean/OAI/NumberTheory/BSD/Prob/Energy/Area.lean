module

public import OAI.NumberTheory.BSD.Prob.Energy.Probe
public import OAI.NumberTheory.BSD.Prob.Law.Displ
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.BSD.Prob.Law.Square
import OAI.NumberTheory.BSD.Prob.Degree.Law
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Energy area theorem

No closedness. Comparison without sorting:

* By integrating on cuts, the energy (sup over simple flags) ≤ area.
* When the energy is finite, the probe supports, so the score law of
  the probe has calls at least those of D; but its area is the energy.
* Hence equality throughout, D's calls are exactly those of the probe
  (even if there is no optimizer). Any optimizer has optimal cuts a.e.

All in total-mass units.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open MeasureTheory Set Filter HeckeWeil.AR ShaFiniteness
open scoped unitInterval Topology

variable {L : Type*} [RankLat L] (D : Degree L)
variable {P Q : F L} {b : ℝ} {x : L}
private lemma fold {f g : ℝ → ℝ} (hm : Measurable f) (hp : ∀ t, 0 ≤ f t)
    (he : ∀ t, 0 < t → g t = f t + f (-t)) (h : IntegrableOn g (Ioi 0)) :
    Integrable f ∧ (∫ t, f t) = ∫ t in Ioi 0, g t := by
  have h1 : IntegrableOn f (Ioi 0) := h.mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [he t ht, Real.norm_of_nonneg (hp _)]
      exact le_add_of_nonneg_right (hp _))
  have h2 : IntegrableOn (fun t => f (-t)) (Ioi 0) :=
    h.mono' (hm.comp measurable_neg).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [he t ht, Real.norm_of_nonneg (hp _)]
        exact le_add_of_nonneg_left (hp _))
  have h3 : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have m : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
    rwa [m.integrableOn_map_iff, neg_preimage, neg_Iic, neg_zero, integrableOn_Ici_iff_integrableOn_Ioi]
  constructor
  · simpa using h3.union h1
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => f t + f (-t)) (fun t => he t),
    integral_add h1 h2, integral_comp_neg_Ioi, neg_zero, add_comm,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h3 h1,
    Iic_union_Ioi, Measure.restrict_univ]

/-- Area density on whole line: calls to right, puts to left. -/
def density (t : ℝ) := if t ≤ 0 then D.put t else D.call t

lemma density_nonneg (t : ℝ) : 0 ≤ D.density t := by
  rw [density]; split
  · exact D.put_nonneg t
  · exact D.call_nonneg t

lemma measurable_density : Measurable D.density :=
  .ite measurableSet_Iic D.continuous_put.measurable D.continuous_call.measurable

private lemma density_integral
    (h : IntegrableOn (fun t => D.call t + D.put (-t)) (Ioi 0)) :
    Integrable D.density ∧
    (∫ t, D.density t) = ∫ t in Ioi 0, D.call t + D.put (-t) :=
  fold D.measurable_density D.density_nonneg
    (fun t ht => by simp [density, ht.not_ge, ht.le]) h

private def dens (m : Law) (t : ℝ) := if t ≤ 0 then m.put t else m.call t

private lemma dens_integral {m : Law} (h : m.Sq) :
    Integrable (dens m) ∧ (∫ t, dens m t) = m.second / 2 := by
  rw [Law.second_area, mul_div_cancel_left₀ _ (two_ne_zero)]
  refine fold (.ite measurableSet_Iic m.continuous_put.measurable m.continuous_call.measurable)
    (fun t => ?_) (fun t ht => by simp [dens, ht.not_ge, ht.le])
    (Law.sq_area.mp h)
  rw [dens]
  split <;> simp

private lemma dens_flag (P : F L) :
    Integrable (dens (displLaw 0 P)) ∧
    (∫ t, dens (displLaw 0 P) t) = size P ^ 2 / 2 := by
  simpa [dist_origin_left] using dens_integral (sq_displLaw 0 P)

/-! ## Layer formulas -/

lemma size_sq_layer (P : F L) :
    Integrable (fun t => t * tailLen (cut P) t) ∧
    (∫ t, t * tailLen (cut P) t) = size P ^ 2 / 2 := by
  have e : (fun t => t * tailLen (cut P) t) =
      fun t => layer (fun U => pair (ind U) P) P t - dens (displLaw 0 P) t := by
    ext t
    rw [tailLen, layer, (total_obj (X := F L)), dens, Law.put_eq, call_displLaw,
      ← pair_ind_cut_sub, mass_displLaw, mean_displLaw, HeckeWeil.AR.pair_comm P,
      ind_top, pair_anchor_left, len_zero]
    split <;> ring
  rw [e, integral_sub (integrable_layer_pair ..) (dens_flag P).1,
    (dens_flag P).2, integral_layer_pair, pair_self]
  exact ⟨(integrable_layer_pair ..).sub (dens_flag P).1, by ring⟩

def deficit (P : F L) (t : ℝ) : ℝ := D.lossBetween ⊥ ⊤ t (cut P t)

lemma deficit_eq (P : F L) (t : ℝ) :
    D.deficit P t = D.density t - (layer D.d P t - t * tailLen (cut P) t) := by
  simp only [deficit, lossBetween, d_bot, len_bot, callBetween_bot, callOn_top]
  rw [density, put_eq, tailLen, layer]
  split <;> ring!

lemma deficit_nonneg {t : ℝ} (h : D.reg (cut P t)) : 0 ≤ D.deficit P t :=
  D.lossBetween_nonneg h bot_le le_top t

variable {D}

private lemma deficit_integral (h : Integrable D.density) (hp : D.Regular P) :
    Integrable (D.deficit P) ∧
    (∫ t, D.deficit P t) = (∫ t, D.density t) - D.obj P := by
  rw [funext (D.deficit_eq P),
    integral_sub h (hp.int.sub' (size_sq_layer P).1),
    integral_sub hp.int (size_sq_layer P).1, (size_sq_layer P).2]
  exact ⟨h.sub (hp.int.sub (size_sq_layer P).1),rfl⟩

lemma bound_density (h : Integrable D.density) :
    D.Bound (∫ t, D.density t) := by
  intro P hp
  rw [← sub_nonneg, ← (deficit_integral h hp.regular).2]
  exact integral_nonneg fun t => D.deficit_nonneg (hp.reg t)

lemma bound_area (h : IntegrableOn (fun t => D.call t + D.put (-t)) (Ioi 0)) :
    D.Bound (∫ t in Ioi 0, D.call t + D.put (-t)) := by
  obtain ⟨hi,he⟩ := D.density_integral h
  rw [← he]
  exact bound_density hi

/-! ## Other direction of the area theorem -/

lemma Supports.call_le (h : D.Supports P) (t : ℝ) :
    D.call t ≤ (displLaw 0 P).call t := by
  rw [call_displLaw]
  exact D.call_le fun _ hx => (sub_le_sub (h.d_le hx) le_rfl).trans (pair_ind_le_call ..)

lemma Supports.put_gap (h : D.Supports P) (t : ℝ) :
    (displLaw 0 P).put t - D.put t = (displLaw 0 P).call t - D.call t := by
  rw [Law.put_eq, put_eq, mass_displLaw, mean_displLaw, len_zero, h.len_eq, rate_F]
  ring

lemma Supports.put_le (h : D.Supports P) (t : ℝ) :
    D.put t ≤ (displLaw 0 P).put t := by
  rw [← sub_nonneg, h.put_gap]; exact sub_nonneg.mpr (h.call_le t)

private lemma Supports.density_le (h : D.Supports P) :
    D.density ≤ dens (displLaw 0 P) := by
  intro t
  rw [density, dens]
  split
  · exact h.put_le t
  · exact h.call_le t

lemma Finite.integrable_density (h : D.Finite) : Integrable D.density :=
  (dens_flag D.probe).1.mono' D.measurable_density.aestronglyMeasurable
    (.of_forall fun t => by
      rw [Real.norm_of_nonneg (D.density_nonneg _)]
      exact h.supports.density_le t)

lemma Finite.energy_density (h : D.Finite) :
    D.energy = ∫ t, D.density t := by
  apply le_antisymm (bound_density h.integrable_density).energy_le
  calc
    _ ≤ ∫ t, dens (displLaw 0 D.probe) t :=
      integral_mono h.integrable_density (dens_flag _).1 h.supports.density_le
    _ = _ := by rw [(dens_flag _).2, h.size_sq]; ring

private lemma probeCall (h : D.Finite) : (displLaw 0 D.probe).call = D.call := by
  have e : D.density =ᵐ[volume] dens (displLaw 0 D.probe) :=
    (integral_eq_iff_of_ae_le h.integrable_density (dens_flag _).1
      (.of_forall h.supports.density_le)).mp (by
        rw [← h.energy_density, (dens_flag _).2, h.size_sq]; ring)
  refine Measure.eq_of_ae_eq (μ := volume) ?_ (Law.continuous_call _) D.continuous_call
  filter_upwards [e] with t ht
  rw [density, dens] at ht
  split at ht
  · rw [← sub_eq_zero, ← h.supports.put_gap, ht, sub_self]
  · exact ht.symm

lemma Finite.law_probe (h : D.Finite) : D.law = displLaw 0 D.probe :=
  law_eq_of_call (probeCall h)

lemma Finite.call_law (h : D.Finite) : D.law.call = D.call := by
  rw [h.law_probe, probeCall h]

lemma Finite.mass_law (h : D.Finite) : D.law.mass = total L := by
  rw [h.law_probe, mass_displLaw, rate_F]

lemma Finite.mean_law (h : D.Finite) : D.law.mean = D.d ⊤ := by
  rw [h.law_probe, mean_displLaw, h.len_probe, len_zero, sub_zero]

lemma Finite.put_law (h : D.Finite) : D.law.put = D.put := by
  ext t; rw [Law.put_eq, put_eq, h.call_law, h.mass_law, h.mean_law]

lemma Finite.sq_law (h : D.Finite) : D.law.Sq := by
  rw [h.law_probe]; exact sq_displLaw ..

lemma Finite.second_law (h : D.Finite) : D.law.second = 2 * D.energy := by
  rw [h.law_probe, second_displLaw, dist_origin_left, h.size_sq]

lemma Finite.integrable_area (h : D.Finite) :
    IntegrableOn (fun t => D.call t + D.put (-t)) (Ioi 0) := by
  rw [← h.call_law, ← h.put_law]
  exact Law.sq_area.mp h.sq_law

lemma Finite.energy_area (h : D.Finite) :
    D.energy = ∫ t in Ioi 0, D.call t + D.put (-t) := by
  rw [h.energy_density, (D.density_integral h.integrable_area).2]

lemma finite_iff_area :
    D.Finite ↔ IntegrableOn (fun t => D.call t + D.put (-t)) (Ioi 0) :=
  ⟨Finite.integrable_area, fun h => (bound_area h).finite⟩

lemma RegularUSC.finite_iff (h : D.RegularUSC) : D.Finite ↔ D.law.Sq := by
  rw [finite_iff_area, Law.sq_area, h.call_law, h.put_law]

lemma Closed.finite_iff (h : D.Closed) : D.Finite ↔ D.law.Sq :=
  h.regularUSC.finite_iff

lemma Finite.call_probe (h : D.Finite) (t : ℝ) :
    HeckeWeil.AR.call 0 D.probe t = D.call t := by
  rw [← call_displLaw, probeCall h]

lemma Finite.pair_sub (h : D.Finite) (t : ℝ) :
    pair D.probe (indic (cut D.probe t)) - t * len (cut D.probe t) = D.call t :=
  (pair_ind_cut_sub ..).trans (h.call_probe t)

lemma Finite.tail'_law (h : D.Finite) (t : ℝ) :
    D.law.tail' t = len (cut D.probe t) := by
  rw [h.law_probe, tail'_displLaw]

/-! ## Optimizer criterion -/

lemma Finite.deficit_int (h : D.Finite) (hp : D.Regular P) :
    Integrable (D.deficit P) :=
  (deficit_integral h.integrable_density hp).1

lemma Finite.deficit_integral (h : D.Finite) (hp : D.Regular P) :
    (∫ t, D.deficit P t) = D.energy - D.obj P := by
  rw [h.energy_density]
  exact (Degree.deficit_integral h.integrable_density hp).2

lemma Finite.regular_iff (h : D.Finite) :
    D.Regular P ↔ (∀ᵐ t ∂volume, D.reg (cut P t)) ∧ Integrable (D.deficit P) := by
  refine ⟨fun hp => ⟨hp.reg,h.deficit_int hp⟩, fun hp => ⟨hp.1,?_⟩⟩
  have e : layer D.d P = fun t => D.density t - D.deficit P t + t * tailLen (cut P) t := by
    ext t; rw [deficit_eq]; ring
  rw [e]
  exact (h.integrable_density.sub hp.2).add (size_sq_layer P).1

lemma Maximizer.opt_ae (hp : D.Maximizer P) :
    ∀ᵐ t ∂volume, D.Opt t (cut P t) := by
  filter_upwards [hp.regular.reg, hp.d_tight] with t ht he
  refine D.opt_iff.mpr ⟨ht,?_⟩
  rw [he, hp.eq_probe, hp.finite.pair_sub]

lemma Finite.maximizer_iff (h : D.Finite) :
    D.Maximizer P ↔ ∀ᵐ t ∂volume, D.Opt t (cut P t) := by
  refine ⟨Maximizer.opt_ae, fun hopt => ?_⟩
  have hz : D.deficit P =ᵐ[volume] fun _ => 0 :=
    hopt.mono fun _ ht => ht.loss_eq_zero
  have hr : D.Regular P :=
    h.regular_iff.mpr ⟨hopt.mono (fun _ ht => ht.reg), integrable_zero .. |>.congr hz.symm⟩
  refine ⟨hr, bound_iff.mpr ⟨h,?_⟩⟩
  rw [← sub_nonpos, ← h.deficit_integral hr, integral_congr_ae hz, integral_zero]

lemma Finite.tight_of_opt (h : D.Finite) {t : ℝ} (hx : D.Opt t x) :
    D.d x = pair D.probe (indic x) := by
  apply le_antisymm (h.supports.d_le hx.reg)
  rw [← sub_le_sub_iff_right (t * len x), hx.eq, ← h.call_probe]
  exact pair_ind_le_call ..

/-! ## Transfer by calls -/

section transfer

variable {M : Type*} [RankLat M] {E : Degree M}

lemma density_mono (hc : D.call ≤ E.call) (hp : D.put ≤ E.put) :
    D.density ≤ E.density := by
  intro t; rw [density,density]
  split
  · exact hp t
  · exact hc t

lemma Bound.of_call_le {b : ℝ} (h : E.Bound b) (hc : D.call ≤ E.call) (hp : D.put ≤ E.put) :
    D.Bound b := by
  have hi := h.finite.integrable_density
  have hm := density_mono hc hp
  have hd : Integrable D.density :=
    hi.mono' D.measurable_density.aestronglyMeasurable (.of_forall fun t => by
      rw [Real.norm_of_nonneg (D.density_nonneg _)]
      exact hm t)
  intro P hP
  calc
    _ ≤ ∫ t, D.density t := bound_density hd _ hP
    _ ≤ ∫ t, E.density t := integral_mono hd hi hm
    _ = E.energy := h.finite.energy_density.symm
    _ ≤ _ := h.energy_le

lemma Finite.of_call_le (h : E.Finite) (hc : D.call ≤ E.call) (hp : D.put ≤ E.put) :
    D.Finite := (h.bound.of_call_le hc hp).finite

lemma Finite.energy_le_of_call_le (h : E.Finite) (hc : D.call ≤ E.call) (hp : D.put ≤ E.put) :
    D.energy ≤ E.energy := (h.bound.of_call_le hc hp).energy_le

lemma finite_iff_of_call_eq (hc : D.call = E.call) (hp : D.put = E.put) :
    D.Finite ↔ E.Finite := by
  rw [finite_iff_area, finite_iff_area, hc, hp]

lemma Finite.energy_eq (h : E.Finite) (hc : D.call = E.call) (hp : D.put = E.put) :
    D.energy = E.energy := by
  rw [h.energy_area, ((finite_iff_of_call_eq hc hp).mpr h).energy_area, hc, hp]

lemma Finite.call_eq_of_le (h : E.Finite)
    (hm : total L = total M) (ht : D.d ⊤ = E.d ⊤)
    (hc : D.call ≤ E.call) (he : E.energy ≤ D.energy) :
    D.call = E.call := by
  have hp : D.put ≤ E.put := fun t => by
    rw [put_eq, put_eq, hm, ht]
    gcongr
    exact hc t
  have hd := h.of_call_le hc hp
  rw [← hd.call_law, ← h.call_law]
  congr 1
  apply Law.eq_of_second_le h.sq_law
  · rw [hd.mass_law, h.mass_law, hm]
  · rw [hd.mean_law, h.mean_law, ht]
  · rwa [hd.call_law, h.call_law]
  · rw [hd.second_law, h.second_law]; gcongr

end transfer

end OAI.NumberTheory.BSD.Degree
