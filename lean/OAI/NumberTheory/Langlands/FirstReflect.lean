module
import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EntropyGeoMetric

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Rated.Dynamo
import OAI.NumberTheory.Langlands.EN.HeatBudget
import OAI.NumberTheory.Langlands.EN.ErrorProof

/-!
# Reflecting emitters

If the ray readings of a generic finite-height shot are emitters
bounded by 0 and the ray depth, then the shot itself is a generic
bounded emitter. For the local test, it suffices for the reading
to emit to a strict window of the required size.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.EN.World

variable {K : LabelKit} {V : Type} (W : World K V) [WorldLaw W] {v : V}

lemma ray_inj {A : Lab K} {x y : State W.gen A} (hv : 0 < W.wt v)
    (hx : W.height x < ⊤) (hy : W.height y < ⊤)
    (e : ∀ t : ℝ, 0 < t → W.sun v (dilate t x) = W.sun v (dilate t y)) : x = y := by
  obtain ⟨a,ha,-⟩ := EReal.exists_between_coe_real hx
  obtain ⟨b,hb,-⟩ := EReal.exists_between_coe_real hy
  by_contra hn
  have hp := dist_pos.mpr hn
  let c := 32 * (dist x 0 ^ 2 + dist y 0 ^ 2) * (a + b)
  obtain ⟨t,ht⟩ := exists_gt (max 0 (c / (W.wt v * (dist x y ^ 2)^2)))
  obtain ⟨ht,ht'⟩ := max_lt_iff.mp ht
  rw [div_lt_iff₀ (by positivity), ← mul_assoc,mul_comm t] at ht'
  have h := W.recession_bound (s:={v}) (T:=fun _ => t) ha.le hb.le (fun _ _ => ht)
  rw [Finset.sum_singleton,SunMap.defect] at h
  change W.wt v * t * (dist x y ^ 2 - (dist (W.sun v _) (W.sun v _) / t)^2)^2 ≤ c at h
  apply not_lt_of_ge _ ht'
  simpa [e t ht] using h

variable {A : ALab K} {x y : State W.gen A.lab}

lemma ray_emits (hv : 0 < W.wt v) (hx : W.height x < ⊤) (hy : W.height y < ⊤)
    (h : ∀ t : ℝ, 0 < t → Emits A (W.sun v (dilate t x)) (W.sun v (dilate t y))) :
    Emits A x y := by
  have hh : W.height (x ⊗ₑ y) < ⊤ := by
    rw [WorldLaw.height_tens]; exact EReal.add_lt_top hx.ne hy.ne
  apply W.ray_inj hv _ hh
  · intro t ht
    rw [← push_dilate,dilate_tens,Solar.map_push,Solar.map_tens]
    exact h t ht
  · rwa [WorldLaw.height_push]

lemma ray_em (hv : 0 < W.wt v) (hx : W.height x < ⊤)
    (h : ∀ t : ℝ, 0 < t → ∃ y : Em (W.loc v) A,
      0 ≤ y ∧ y ≤ Em.c _ _ t ∧ W.sun v (dilate t x) = y.state) :
    ∃ z : Em W.gen A, 0 ≤ z ∧ z ≤ Em.c _ _ 1 ∧ x = z.state := by
  have fin (a : ℝ) : W.height (anchor _ A.lab a) < ⊤ := by
    simp [anchor,WorldLaw.height_warm,WorldLaw.height_zero]
  have he : Emits A x x := by
    refine W.ray_emits hv hx hx (fun t ht => ?_)
    obtain ⟨y,_,_,e⟩ := h t ht
    rw [e]
    exact y.emits
  have hl : Emits A x (anchor _ _ 0) := by
    refine W.ray_emits hv hx (fin _) (fun t ht => ?_)
    obtain ⟨y,hy,_,e⟩ := h t ht
    rw [dilate_anchor _ _ _ ht.le,Solar.map_anchor,mul_zero,anchor_zero,e]
    exact Em.le_def.mp hy
  have hu : Emits A (anchor _ _ 1) x := by
    refine W.ray_emits hv (fin _) hx (fun t ht => ?_)
    obtain ⟨y,_,hy,e⟩ := h t ht
    rw [dilate_anchor _ _ _ ht.le,Solar.map_anchor,mul_one,e]
    exact Em.le_def.mp hy
  have hc : Caps A x 0 1 := ⟨zero_le_one,hl,hu⟩
  rw [anchor_zero] at hl
  exact ⟨⟨x,hc.capped,he⟩,Em.le_def.mpr hl,Em.le_def.mpr hu,rfl⟩

end OAI.NumberTheory.Langlands.EN.World

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows
open EN

open _root_.MeasureTheory

variable {K : LabelKit} {G : Geo K} [EmSceneTheorem] [Control G] [Split G]
  {P : ALab.Plan K} {hr : RatesOK G P.N} (W : (emScene G P hr).Windows)
  {A : ALab K} (w : P.Wire A) {r t : ℝ}

lemma strict_norm {S} (h : Win.Strict (W.win w.row) S r) (ht : 0 ≤ t) :
    t^2 * r ≤ dist ((W.lens 0 t).readWire w (S 0 t)) 0 ^ 2 := by
  let x := (W.lens 0 t).readWire w (S 0 t)
  have e (s) (hs : s ∈ Set.Ioc 0 t) :
      gap x (BT.shift 0 s) = (t-s)*r := by
    change gap _ (Em.c _ _ s) = _
    rw [gap_eq,← W.readWire_ch_push w hs.1.le le_rfl, h.push hs.1.le hs.2,
      Lens.rk_readWire,h.len hs.2,Em.rk_c,add_sub_cancel_right]
  change _ ≤ dist x 0 ^ 2
  rw [BTMetric.dist_sq]
  refine le_trans ?_ (le_add_of_nonneg_right (sqGap_nonneg ..))
  rw [sqGap]
  calc
    _ = 2 * ∫ s in (0:ℝ)..t, (t-s)*r := by
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
        (intervalIntegrable_const) (continuous_id'.intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_id,smul_eq_mul]
      ring
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le ht, ← setIntegral_congr_fun measurableSet_Ioc e]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (integrableOn_gap_shift ..)
        (.of_forall fun _ => gap_nonneg ..) (.of_forall fun _ hs => hs.1)) (by norm_num)

lemma strict_em {S} (h : Win.Strict (W.win w.row) S r) (ht : 0 ≤ t) {z : State G A.lab}
    (he : Emits A z ((W.lens 0 t).readWire w (S 0 t)).state) (hz : dist z 0^2 ≤ t^2 * r) :
    ∃ y : Em G A, 0 ≤ y ∧ y ≤ Em.c _ _ t ∧ z = y.state := by
  let y := (W.lens 0 t).readWire w (S 0 t)
  have l := (W.lens 0 t).c_le_readWire w (S 0 t)
  have p := he.pythagoras y.capped (a:=0) (Em.le_def.mp l)
  rw [EN.anchor_zero] at p
  change _ + dist y 0^2 ≤ _ at p
  have u : y ≤ _ := (W.lens 0 t).readWire_le_c w (S 0 t)
  rw [max_eq_right ht] at u
  rw [Em.c_zero] at l
  refine ⟨y,l,u,dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _)))⟩
  linarith [W.strict_norm w h ht]

end OAI.NumberTheory.Langlands.Arrows.Scene.Windows
