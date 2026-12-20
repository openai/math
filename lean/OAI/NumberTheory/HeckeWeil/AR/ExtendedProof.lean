module

public import OAI.NumberTheory.HeckeWeil.AR.AreaCat
public import OAI.NumberTheory.HeckeWeil.AR.ECall

/-!
# Extended distance geometry

Proof of ExtendedAPI. See ECall for extended-distance estimates;
we pass to components, then apply Area and AreaCat.

We use local *concrete* instances on components, whereas the final API via
`ExtendedAPI` uses choice (the desired compatibility results are made available
as lemmas).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ELat.Raw

variable {X : Type*} [ELat X]

lemma compare' (x y z w : X)
    (h : ∀ s, 0 ≤ s → eCall x y s ≤ eCall z w s)
    (k : ∀ s, 0 ≤ s → eCall y x s ≤ eCall w z s) :
    eD x y ≤ eD z w := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_density, sq_density]
  exact setLIntegral_mono' measurableSet_Ioi fun s hs =>
    mul_le_mul_right (add_le_add (h s (le_of_lt hs)) (k s (le_of_lt hs))) _

lemma self_le_move (x : X) {s : ℝ} (hs : 0 ≤ s) : x ≤ move x s :=
  (move_zero _).symm.trans_le (monotone_move _ hs)

lemma inf_le (x y z : X) : eD (x ⊓ z) (y ⊓ z) ≤ eD x y := by
  apply compare' <;> intro s hs <;> rw [eCall, eCall, move_inf] <;>
    exact (eGap_anti_right _ (inf_le_inf le_rfl (self_le_move z hs))).trans (eGap_inf_right_le ..)

lemma sup_le' (x y z : X) : eD (x ⊔ z) (y ⊔ z) ≤ eD x y := by
  apply compare' <;> intro s hs <;> rw [eCall, eCall, move_sup] <;>
    exact (eGap_anti_right _ (sup_le_sup le_rfl (self_le_move z hs))).trans (eGap_sup_right_le ..)

lemma move_both (x y : X) (t : ℝ) : eD (move x t) (move y t) = eD x y := by
  have h (x y : X) (s : ℝ) : eCall (move x t) (move y t) s = eCall x y s := by
    rw [eCall, eCall, move_move, add_comm, ← move_move, eGap_move]
  simp only [eD, eDsq, h]

lemma near_move_pos (x : X) {t : ℝ} (ht : 0 ≤ t) : eD x (move x t) < ⊤ := by
  let c := eGap (move x t) x
  have hc : c < ⊤ := (eGap_move_self_eq x t).trans_lt ENNReal.ofReal_lt_top
  classical
  let f := (Ioc 0 t).indicator (fun _ => c)
  have k : ∫⁻ s, f s < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top
  suffices h : eD x (move x t) ^ 2 < ⊤ by
    by_contra! g
    simp [top_unique g] at h
  rw [sq_eD, eDsq]
  apply ENNReal.mul_lt_top (by simp)
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (setLIntegral_le_lintegral (Ioi 0) _) k)
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  simp only [eCall, eGap_zero.mpr ((self_le_move x ht).trans
    (self_le_move _ (le_of_lt hs))), add_zero]
  rcases le_total s t with h | h
  · rw [show f s = c from Set.indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs, h⟩) _]
    exact eGap_anti_right _ (self_le_move x (le_of_lt hs))
  · rw [eGap_zero.mpr (monotone_move x h)]
    exact bot_le

lemma near_move (x : X) (s : ℝ) : eD (move x s) x < ⊤ := by
  rcases le_total 0 s with h | h
  · rw [eD_comm]
    exact near_move_pos x h
  · rw [← move_both _ _ (-s), move_move_neg]
    exact near_move_pos x (neg_nonneg.mpr h)

lemma trans {x y z : X} (h : eD x y < ⊤) (k : eD y z < ⊤) : eD x z < ⊤ :=
  (triangle x y z).trans_lt (ENNReal.add_lt_top.mpr ⟨h, k⟩)

/-! ## Finite-distance components -/

variable {o : X}

lemma near (x y : Part o) : eD x.val y.val < ⊤ :=
  trans x.near ((eD_comm ..).trans_lt y.near)

lemma val_inj : Function.Injective (Part.val (o := o)) := fun _ _ => Part.ext

local instance metric : MetricSpace (Part o) where
  dist x y := (eD x.val y.val).toReal
  dist_self x := by simp
  dist_comm x y := by rw [eD_comm]
  dist_triangle x y z := by
    rw [← ENNReal.toReal_add (near ..).ne (near ..).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(near ..).ne, (near ..).ne⟩) (triangle ..)
  edist x y := eD x.val y.val
  edist_dist x y := (ENNReal.ofReal_toReal (near ..).ne).symm
  eq_of_dist_eq_zero h := val_inj (zero_iff.mp ((ENNReal.toReal_eq_zero_iff ..).mp h
    |>.resolve_right (near ..).ne))

lemma ed (x y : Part o) : ENNReal.ofReal (dist x y) = eD x.val y.val :=
  ENNReal.ofReal_toReal (near ..).ne

local instance : Zero (Part o) := ⟨⟨o, by simp⟩⟩

local instance : LE (Part o) := ⟨fun x y => x.val ≤ y.val⟩
local instance : LT (Part o) := ⟨fun x y => x.val < y.val⟩

local instance : Min (Part o) := ⟨fun x y => ⟨x.val ⊓ y.val, by
  refine trans ?_ y.near
  simpa using (inf_le x.val y.val y.val).trans_lt (near ..)⟩⟩
local instance : Max (Part o) := ⟨fun x y => ⟨x.val ⊔ y.val, by
  refine trans ?_ y.near
  simpa using (sup_le' x.val y.val y.val).trans_lt (near ..)⟩⟩

local instance : Lattice (Part o) :=
  Function.Injective.lattice Part.val val_inj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- Real value of the gap on this component (finite by `eGap_lt`). -/
def g (x y : Part o) : ℝ := (eGap x.val y.val).toReal

lemma g_inf (x y : Part o) : g x (x ⊓ y) = g x y :=
  congrArg ENNReal.toReal (eGap_inf ..)

lemma g_sup (x y : Part o) : g (x ⊔ y) y = g x y :=
  congrArg ENNReal.toReal (eGap_sup ..)

lemma g_chain {x y z : Part o} (h : x ≤ y) (k : y ≤ z) :
    g z x = g z y + g y x := by
  unfold g
  rw [eGap_chain h k, ENNReal.toReal_add (eGap_lt (near ..)).ne (eGap_lt (near ..)).ne]

local instance : Len (Part o) := ⟨fun x => g x 0 - g 0 x⟩

lemma len_via {x z : Part o} (h : z ≤ x) (k : z ≤ 0) :
    len x = g x z - g 0 z := by
  change g x 0 - g 0 x = _
  rw [g_chain (le_inf h k) inf_le_left, g_chain (le_inf h k) inf_le_right,
    g_inf, inf_comm x, g_inf]
  ring

lemma g_of_le {x y : Part o} (h : x ≤ y) :
    g y x = len y - len x := by
  rw [len_via ((@inf_le_left _ _ x 0).trans h) inf_le_right,
    len_via inf_le_left inf_le_right, g_chain inf_le_left h]
  ring

local instance : ValLat (Part o) where
  len_mono _ _ h := sub_nonneg.mp ((g_of_le h).symm ▸ ENNReal.toReal_nonneg)
  len_val x y := by
    have k := (g_inf x y).trans (g_sup x y).symm
    rw [g_of_le inf_le_left, g_of_le le_sup_right] at k
    linarith

lemma g_gap (x y : Part o) : g x y = gap x y :=
  (g_inf ..).symm.trans (g_of_le inf_le_left)

lemma eg (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y) := by
  rw [← g_gap, g, ENNReal.ofReal_toReal (eGap_lt (near ..)).ne]

local instance : Shift (Part o) where
  shift x s := ⟨move x.val s, trans (near_move ..) x.near⟩
  rate := mass X

local instance : ShiftLat (Part o) where
  shift_zero _ := val_inj (move_zero _)
  shift_shift _ _ _ := val_inj (move_move ..)
  rate_nonneg := mass_nonneg
  len_zero := sub_self _
  len_shift x s := by
    rw [← sub_eq_iff_eq_add', ← gap_sub_rev, ← g_gap, ← g_gap]
    change (eGap (move x.val s) x.val).toReal - (eGap x.val (move x.val s)).toReal = mass X * s
    rw [eGap_move_self_eq, ← eGap_move _ _ (-s), move_move_neg, eGap_move_self_eq, mul_neg]
    simp only [ENNReal.toReal_ofReal']
    cases le_total 0 (mass X * s) with
    | inl h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    | inr h => rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  shift_mono s _ _ h := move_mono s h
  monotone_shift x := monotone_move x.val

lemma ec (x y : Part o) (s : ℝ) :
    ENNReal.ofReal (call x y s) = eCall x.val y.val s :=
  (eg y (shift x s)).symm

/-- Thus can now view the metric on the component as a regular area metric,
even before imposing completeness. Gives the exact translation formula
and `eD1` ≤ (square root mass) × `eD`. -/
lemma area (o : X) : AreaMetric (Part o) := AreaMetric.of_ennreal fun x y => by
  simp only [ENNReal.ofReal_pow dist_nonneg, ed, sq_eD, eDsq, ec]

lemma move_self (x : X) (s : ℝ) :
    eD (move x s) x = ENNReal.ofReal (Real.sqrt (mass X) * |s|) :=
  (ed (shift (0 : Part x) s) 0).symm.trans
    (congrArg ENNReal.ofReal ((area x).dist_moved ..))

lemma linear_bound {x y : X} (h : eD x y < ⊤) :
    eD1 x y ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD x y := by
  have aux (p q : Part y) :
      eD1 p.val q.val ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD p.val q.val := by
    rw [eD1, eg, eg, ← ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..),
      ← ed, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((area y).d1_bound p q)
  exact aux ⟨x, h⟩ 0

/-- `eD1` completeness suffices by lower semicontinuity. -/
lemma full1 (h : Full1 X) : Full X := by
  refine ⟨fun u hu => ?_⟩
  have hu₁ : Tendsto (fun p : ℕ × ℕ => eD1 (u p.1) (u p.2)) atTop (𝓝 0) := by
    have k := ((ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top
      (r := Real.sqrt (mass X)))).tendsto _).comp hu
    rw [mul_zero] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
      (.of_forall fun _ => bot_le) ((hu.eventually_lt_const ENNReal.zero_lt_top).mono
        fun _ => linear_bound)
  obtain ⟨x, hx⟩ := h u hu₁
  refine ⟨x, ENNReal.tendsto_nhds_zero.mpr (fun ε hε => ?_)⟩
  obtain ⟨⟨a, b⟩, k⟩ := eventually_atTop.mp (hu.eventually_lt_const hε)
  filter_upwards [eventually_ge_atTop a] with n hn
  apply (liminf_bound (u := fun _ => u n) (by simp) hx).trans
  exact liminf_le_of_frequently_le ((eventually_ge_atTop b).mono fun m hm =>
    (k (n, m) ⟨hn, hm⟩).le).frequently

local instance [Full X] : CompleteSpace (Part o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hu
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hu
  simp only [Function.comp_def, ed, ENNReal.ofReal_zero] at h
  obtain ⟨x, hx⟩ := Full.complete (fun n => (u n).val) h
  obtain ⟨n, hn⟩ := (hx.eventually_lt_const ENNReal.zero_lt_top).exists
  refine ⟨⟨x, trans ((eD_comm ..).trans_lt hn) (u n).near⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  rw [ENNReal.toReal_zero] at hh
  exact hh

lemma geometry [Full X] (o : X) : ∃ _ : BT (Part o), PartSpec o :=
  letI inst := (area o).bt
  ⟨inst,
    { le_iff_val := Iff.rfl
      val_inf := fun _ _ => rfl
      val_sup := fun _ _ => rfl
      val_zero := rfl
      val_shift := fun _ _ => rfl
      rate := rfl
      eGap_val := eg
      eD_val := fun _ _ => rfl }⟩

lemma theory (X : Type*) [ELat X] : Theory X where
  eD_triangle := triangle
  eD_zero := zero_iff
  eD1_le := linear_bound
  eD_inf_right_le := inf_le
  eD_sup_right_le := sup_le'
  eD_move := move_both
  eD_move_self := move_self
  continuous_eCall := eCall_cont
  eD_le_of_calls := compare
  eD_le_liminf := liminf_bound
  full_of_full1 := full1

end ELat.Raw

theorem extendedAPI : ExtendedAPI where
  theory := ELat.Raw.theory
  geometry := ELat.Raw.geometry

end OAI.NumberTheory.HeckeWeil.AR
