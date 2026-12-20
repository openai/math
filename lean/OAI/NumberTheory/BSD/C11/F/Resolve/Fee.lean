module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Add
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee

/-!
Closure of resolutions under charging at events.
-/

set_option autoImplicit false

public section
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L] {D : Degree L}
variable {α : Type*} [MeasurableSpace α] {x : Label L α} {f : α → ℝ}

lemma resolved_feeOne (x : Label L α) {s : Set α} (hs : MeasurableSet s) :
    ((0 : Degree L).feeOne (x.ev s)).Resolved x (s.indicator (fun _ => 1)) := by
  let F := (0 : Degree L).feeOne (x.ev s)
  have fd u : F.d u = len (u ⊓ x.ev s) := by
    unfold F
    rw [d_feeOne _ _ (reg_zero u), d_zero, zero_add]
  have h : F.EventDensity x (s.indicator (fun _ => 1)) := by
    refine ⟨(integrable_const _).indicator hs, fun s => reg_zero (x.ev s), ?_⟩
    intro t _
    rw [fd, ← x.ev_inter hs, x.len_ev, integral_indicator hs,
      Measure.restrict_restrict hs, inter_comm, setIntegral_const, smul_eq_mul, mul_one]
  refine h.resolved fun r => F.call_le fun u _ => ?_
  rw [fd, ← integral_add_compl hs (integrableCall h.integrable r)]
  let v := (x.cell s)ᶜ.image u
  have hv : v ≤ x.ev sᶜ := (Cell.image_le_yes _ _).trans_eq (x.no_cell hs)
  have he : len (u ⊓ x.ev s) - r * len u =
      len (u ⊓ x.ev s) * (1 - r) + len v * (0 - r) := by
    rw [show len v = len u - len (u ⊓ x.ev s) from Cell.len_image _ _]
    ring
  let k a := max (s.indicator (fun _ => (1 : ℝ)) a - r) 0
  have aux {t : Set α} (ht : MeasurableSet t) {w : L} (hw : w ≤ x.ev t)
      {c : ℝ} (hc : ∀ a ∈ t, k a = max c 0) :
      len w * c ≤ ∫ a in t, k a ∂x.mass := by
    rw [setIntegral_congr_fun (g := fun _ => max c 0) ht hc,
      setIntegral_const, smul_eq_mul, ← x.len_ev]
    rw [mul_comm, mul_comm _ (max _ _)]
    exact mul_le_mul (le_max_left _ _) (len_mono hw) (len_nonneg _) (le_max_right _ _)
  refine he.trans_le (add_le_add (aux hs inf_le_right ?_) (aux hs.compl hv ?_))
  · exact fun _ ha => by simp only [k, indicator_of_mem ha]
  · exact fun _ ha => by simp only [k, indicator_of_notMem (show _ ∉ s from ha)]

lemma Resolved.feeOne (h : D.Resolved x f) {s : Set α} (hs : MeasurableSet s) :
    (D.feeOne (x.ev s)).Resolved x (f + s.indicator (fun _ => 1)) := by
  refine h.add' (resolved_feeOne x hs) (by simp) fun u hu => ?_
  rw [d_feeOne D _ hu, d_feeOne _ _ (reg_zero u), d_zero, zero_add]

variable {ι : Type*} [Fintype ι]

lemma Resolved.fee (h : D.Resolved x f) {S : ι → Set α} (hS : ∀ i, MeasurableSet (S i))
    {w : ι → ℝ} (hw : 0 ≤ w) :
    (D.fee (fun i => x.ev (S i)) w).Resolved x
      (fun a => f a + ∑ i, (S i).indicator (fun _ => w i) a) := by
  classical
  let w' (T : Finset ι) (i : ι) := if i ∈ T then w i else 0
  have hw' T : 0 ≤ w' T := fun i => by
    change 0 ≤ if i ∈ T then w i else 0
    split
    · exact hw i
    · exact le_rfl
  let F T := D.fee (fun i => x.ev (S i)) (w' T)
  have fd T u (hu : D.reg u) :
      (F T).d u = D.d u + ∑ i ∈ T, w i * len (u ⊓ x.ev (S i)) := by
    unfold F
    rw [d_fee D _ (hw' T) hu]
    simp [w', ite_mul]
  have aux (T : Finset ι) :
      (F T).Resolved x (fun a => f a + ∑ i ∈ T, (S i).indicator (fun _ => w i) a) := by
    induction T using Finset.induction_on with
    | empty =>
      have : w' ∅ = 0 := by ext; simp [w']
      simpa [F, this] using h
    | @insert i T hi ih =>
      have k := (resolved_feeOne x (hS i)).scale (hw i)
      refine (ih.add' k (by simp [F]) ?_).congr ?_
      · intro u hu
        rw [fd _ _ hu, fd _ _ hu, d_scale _ (hw i), d_feeOne _ _ (reg_zero u),
          d_zero, zero_add, Finset.sum_insert hi, add_assoc, add_comm (w i * _)]
      · filter_upwards with a
        have he : w i * (S i).indicator (fun _ => 1) a =
            (S i).indicator (fun _ => w i) a := by
          by_cases ha : a ∈ S i <;> simp [ha]
        rw [Pi.add_apply, Finset.sum_insert hi, he, add_assoc]
        exact congrArg _ (add_comm _ _)
  have : w' Finset.univ = w := by ext; simp [w']
  simpa only [F, this] using aux Finset.univ

end OAI.NumberTheory.BSD.Degree
