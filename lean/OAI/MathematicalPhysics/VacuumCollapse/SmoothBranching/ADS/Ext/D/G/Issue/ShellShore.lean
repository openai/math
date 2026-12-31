module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Shutter thresholds for G waves
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide

open scoped KArith

open StageCut

variable [Zoom] [Request] [Design] [Forecast]

omit [Request] [Design] [Forecast] in
theorem real_sci (n b m) :
    K.real (OfScientific.ofScientific n b m) = OfScientific.ofScientific n b m :=
  map_nnratCast K.real (OfScientific.ofScientific n b m)

variable (i : Issue)

def floorFee (wide : Bool) : ℝ :=
  if wide then 2 * (i.y.f * db i.menu) else Depth.W i.y.x

theorem floorFee_le (w) : i.floorFee w ≤ 2 * (i.y.f * db i.menu) := by
  cases w
  · change Depth.W i.y.x ≤ _
    eprice [i.y.pos]
  · exact le_rfl

theorem bar_ratio (w) :
    bar w i.d = K.real (if w then 1e-34 else 1e-8) * scale w i.d := by
  cases w
  · change _ = K.real 1e-8 * _
    rw [real_sci]; rfl
  · simp only [bar, scale, ite_true, Dial.Ldiam, Dial.Odiam, real_sci]
    karith

theorem W_pos : 0 < i.d.W := mon_pos _

theorem W_exact : ExactPrice (Depth.W i.y.x) i.d.W := .mon _

theorem scale_pos (w) : 0 < scale w i.d := by
  cases w
  · exact i.W_pos
  · exact pow_pos (mon_pos _) _

theorem bar_pos (w) : 0 < bar w i.d := by
  rw [bar_ratio]
  apply mul_pos _ (i.scale_pos w)
  cases w
  · change 0 < K.real 1e-8
    rw [real_sci]
    karith
  · change 0 < K.real 1e-34
    rw [real_sci]
    karith

theorem bar_le (w) : bar w i.d ≤ 1e-5 * scale w i.d := by
  rw [bar_ratio]
  apply mul_le_mul_of_nonneg_right _ (i.scale_pos w).le
  split <;> rw [real_sci] <;> karith

theorem bar_exact (w) : ExactPrice (i.floorFee w) (bar w i.d) := by
  rw [bar_ratio]
  have hc : ExactPrice (i.floorFee w) (scale w i.d) := by
    cases w
    · exact i.W_exact
    · change ExactPrice (2 * (i.y.f * db i.menu)) (mon (i.y.f * db i.menu) ^ 2)
      rw [two_mul, sq]; exact (ExactPrice.mon _).mul (.mon _)
  split <;> rw [real_sci] <;> zprice [hc]

theorem bar_base : bar false i.d = 1e-8 * i.d.W := rfl

theorem alt_small : bar true i.d ≤ 5e-9 * i.d.W := by
  have hi := (i.bar_exact true).price.high (show Depth.W i.y.x < 2 * (i.y.f * db i.menu) by
    eprice [i.y.pos])
  ezprice +sign [hi, i.W_pos, i.W_exact]

private theorem shore_of_le (w) {x} (hx : bar w i.d ≤ i.h.level x) :
    shore w i.d (i.h.level x) := by
  intro ε hε
  have hp : 0 < K.real ε := by rw [← map_zero K.real]; exact K.real_strictMono hε
  exact (sub_le_self _ (mul_pos hp (i.scale_pos w)).le).trans hx

variable [Head.Flute]

theorem shutter_base (e : EChi) :
    i.base.shutter ⊆ (i.alter e).shutter := by
  rintro x ⟨hx, ht⟩
  change shore false i.d (i.h.level x) at ht
  refine ⟨hx, i.shore_of_le true (i.alt_small.trans ?_)⟩
  have h := ht 5e-9 (by karith)
  rw [real_sci] at h
  change 1e-8 * i.d.W - 5e-9 * i.d.W ≤ i.h.level x at h
  karith [h]

variable (o : Option EChi)

theorem shutter_cut {x} (hx : x ∈ i.area) (h : (i.skin o).kit.cut x ≠ 0) :
    x ∈ (i.skin o).shutter := by
  refine ⟨hx, i.shore_of_le o.isSome ?_⟩
  by_contra! hh
  apply h
  apply K.smoothTransition.zero_of_nonpos
  show _ / bar o.isSome i.d - 2 ≤ 0
  have H := i.bar_pos o.isSome
  rw [sub_nonpos, div_le_iff₀ H]
  karith [hh, H]

private theorem cut_of_level {x} (h : 3 * bar o.isSome i.d ≤ i.h.level x) :
    (i.skin o).kit.cut x = 1 := by
  apply K.smoothTransition.one_of_one_le
  unfold step
  rw [le_sub_iff_add_le, le_div_iff₀ (i.bar_pos _)]
  karith [h]

theorem plateau {x} (h : 5e-20 * i.d.Ldiam ≤ i.h.level x) (e : EChi) :
    (i.alter e).kit.cut x = 1 := by
  apply i.cut_of_level (some e)
  change 3 * (1e-20 * i.d.Ldiam) ≤ _
  have h₂ : 0 < 1e-20 * i.d.Ldiam := i.bar_pos true
  karith [h, h₂]

theorem cold_cut : ∀ x ∈ i.cold, (i.skin o).kit.cut x = 1 := by
  intro x hx
  apply cut_of_level
  have h := hx 1e-8 (by karith)
  rw [real_sci] at h
  change (1e-7 - 1e-8) * i.d.W ≤ i.h.level x at h
  cases o.isSome
  · rw [bar_base]
    karith [h, i.W_pos]
  · karith [h, i.W_pos, i.alt_small]

theorem cold_shutter {x} (hx : x ∈ i.cold) :
    x ∈ (i.skin o).shutter ↔ x ∈ i.area :=
  ⟨fun h => h.1, fun h => i.shutter_cut o h (by rw [i.cold_cut _ _ hx]; exact one_ne_zero)⟩

theorem cut_price (x) : Price 0 ((i.skin o).kit.cut x) :=
  Price.smoothTransition _

theorem Credible.cut_lifts {i : Issue} (h : i.Credible) : Lifts (i.skin o).kit.cut := by
  have hp : Lifts i.h.level :=
    (LiftsOn.const _).mul (h.regular.pitch_lifts.sub (.const _))
  show Lifts (fun x => K.smoothTransition (i.h.level x / _ - 2))
  simp_rw [div_eq_mul_inv]
  exact ((hp.mul (.const _)).sub (.const _)).smoothTransition

omit [Request] [Design] [Forecast] [Head.Flute] in
private theorem step_arc [ElemTheory] {v : K → K} {r : ℝ} {b}
    (bv : 0 < b) (br : ExactPrice r b) (hv : Arc v)
    (mv : ∀ t ∈ delta, ∀ p ≤ r, Price p (v 0) → High p (v t - v 0)) :
    Arc (fun t => K.smoothTransition (v t / b - 2)) := by
  by_cases h : Price r (v 0)
  · refine Arc.smoothTransition ?_ fun t ht => ?_
    · simp_rw [div_eq_mul_inv]
      exact (hv.mul (.const _)).sub (.const _)
    rw [sub_sub_sub_cancel_right, ← sub_div]
    zprice [mv t ht _ le_rfl h, br]
  obtain ⟨p, hp⟩ := exists_exact (show v 0 ≠ 0 from fun e => h (by rw [e]; exact Price.zero))
  have pl : p < r := by zprice [hp, h]
  rcases le_total (v 0) 0 with hn|hp'
  · refine (Arc.const 0).congr fun t ht => Eq.symm ?_
    apply K.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, div_le_iff₀ bv]
    zprice +sign [mv t ht p pl.le hp.price, hn, hp, bv]
  refine (Arc.const 1).congr fun t ht => Eq.symm ?_
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ bv]
  zprice +sign [mv t ht p pl.le hp.price, hp', hp, pl, br]

theorem cut_arc [ElemTheory] {x : K → K4}
    (h : Arc (fun t => i.h.level (x t)))
    (w : ∀ t ∈ delta, ∀ p ≤ i.floorFee o.isSome, Price p (i.h.level (x 0)) →
      High p (i.h.level (x t) - i.h.level (x 0))) :
    Arc (fun t => (i.skin o).kit.cut (x t)) :=
  step_arc (i.bar_pos _) (i.bar_exact _) h w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue
