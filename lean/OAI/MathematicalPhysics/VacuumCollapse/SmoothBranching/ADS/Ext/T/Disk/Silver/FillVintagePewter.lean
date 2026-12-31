module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver.Silver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Shore-band arithmetic

Distances and widths for crossing from sharp private-disk probes to
the final sleeve probes of the birth-year calibration (ADS `tprivate`).
This API concentrates on the varying radial width; pocket coordinates
are used for points of the collar down to just above the emission scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Glide
variable [Request] [Design]
abbrev pewter [Block] : ℝ := 1e50 * (s 476 : ℝ)
abbrev brass [Block] : ℝ := s 477

section
variable [Block]

lemma pewter_pos : 0 < pewter := by price []
lemma pewter_zVal : 1e5 * pewter ≤ zVal := by price []
lemma zVal_pos : 0 < zVal := by price []
lemma zVal_brass : 1e5 * zVal ≤ brass := by price []
lemma brass_pos : 0 < brass := by price []

variable [Zoom]
lemma Z_pos : 0 < Z := mon_pos _
lemma Z_exact : ExactPrice zVal Z := by zprice []

end

variable [Forecast] [Block] [Zoom]

/-- Scales and one-dimensional geometry for a private-birth sleeve. -/
structure Weight (b : Silver) : Prop where
  regular : b.ann.Regular pewter
  orient : b.ann.orient = 1
  a_pos : 0 < b.dial.a
  a_exact : ExactPrice (10 * b.y.x) b.dial.a
  fee_pos : 0 < b.dial.Hdiam
  fee_exact : ExactPrice b.fee b.dial.Hdiam
  brass_fee : 1e10 * brass ≤ b.fee
  fee_a : b.fee < 10 * b.y.x

omit [Block] in
lemma x_width (b : Silver) : 1e5 * b.y.x ≤ b.width := by price [b.y.pos]
omit [Block] in
lemma width_pos (b : Silver) : 0 < b.width := by price [b.y.pos]

section
omit [Request] [Design] [Forecast] [Block]
variable {x y : K} {r s p : ℝ}

lemma price_exact (h : x ≠ 0) : ExactPrice (price x) x :=
  Classical.epsilon_spec (p := fun p => ExactPrice p x) (exists_exact h)

lemma price_eq (h : ExactPrice p x) : price x = p :=
  (price_exact h.ne_zero).uniq h

lemma price_same (hx : x ≠ 0) (hy : High (price x) (y - x)) : price y = price x :=
  price_eq (by simpa only [add_sub_cancel] using (price_exact hx).add hy)

lemma realLT (h : r < s) : K.real r < K.real s := K.real_strictMono h

lemma realMul_gap {d : K} (h : r < s) (hd : 0 < d) (he : Low p d) (hx : High p x) :
    x < K.real s * d - K.real r * d := by
  rw [← sub_mul, ← map_sub]
  have hp : 0 < K.real (s - r) := by rw [map_sub]; exact sub_pos.mpr (realLT h)
  have l : Low p (K.real (s - r) * d) := by zprice [he, sub_pos.mpr h]
  exact (le_abs_self _).trans_lt ((hx.abs_lt l).trans_eq (abs_of_pos (mul_pos hp hd)))

lemma realMul_lt {d : K} (h : r < s) (hd : 0 < d) (he : Low p d) (hx : K.real s * d ≤ x)
    (hy : High p (y - x)) : K.real r * d < y := by
  karith [realMul_gap h hd he hy.sub_symm, hx]
end

variable {b : Silver} {x y : K} {X Y : KV 4}

omit [Forecast] in
lemma deep.shift (hx : deep x) (hy : High zVal (y - x)) : deep y := by
  obtain ⟨s, h, hs⟩ := hx
  obtain ⟨r, g, gr⟩ := exists_between h
  exact ⟨r, g, (realMul_lt gr Z_pos Z_exact.low hs hy).le⟩

namespace Weight
variable (H : Weight b)
include H

lemma ann_a : b.ann.a = 1 := H.regular.a_one H.orient

lemma fee_val_pos : 0 < b.fee := by karith [H.brass_fee, brass_pos]

lemma brass_width : brass ≤ b.width := by karith [H.brass_fee, H.fee_a, b.x_width, b.y.pos]

/-! ### Shore -/

omit H in
lemma a_le (hx : b.shore x) : b.dial.a ≤ x := by
  simpa only [map_one, one_mul] using hx.1 1 (by karith)

lemma pos (hx : b.shore x) : 0 < x := H.a_pos.trans_le (a_le hx)

lemma exact (hx : b.shore x) : ExactPrice (price x) x := price_exact (H.pos hx).ne'

lemma priceZ (hx : b.shore x) : Price zVal x :=
  (show Price zVal (K.real 4 * Z) by zprice []).of_le (H.pos hx).le (hx.2 4 (by karith))

lemma z_le (hx : b.shore x) : zVal ≤ price x :=
  (H.priceZ hx).le (H.exact hx).low

lemma price_pos (hx : b.shore x) : 0 < price x := zVal_pos.trans_le (H.z_le hx)

lemma price_le (hx : b.shore x) : price x ≤ 10 * b.y.x := by
  apply (H.exact hx).price.le
  exact H.a_exact.low.of_abs_le (by rw [abs_of_pos H.a_pos]; exact (a_le hx).trans (le_abs_self _))

lemma shore_same (hx : b.shore x) (hy : High (price x) (y - x)) : b.shore y := by
  constructor
  · intro r hr
    rcases (H.price_le hx).lt_or_eq with h | h
    · have hd : High (price x) (K.real r * b.dial.a - (y - x)) := by zprice [H.a_exact, h, hy]
      have := (hd.abs_lt (H.exact hx).low).trans_eq (abs_of_pos (H.pos hx))
      karith [(le_abs_self _).trans this.le]
    · rw [h] at hy
      obtain ⟨s, hrs, hs⟩ := exists_between hr
      exact (realMul_lt hrs H.a_pos H.a_exact.low (hx.1 s hs) hy).le
  · intro r hr
    obtain ⟨s, hs, hsr⟩ := exists_between hr
    have t := realMul_gap hsr Z_pos Z_exact.low (hy.mono (H.z_le hx))
    karith [t, hx.2 s hs]

lemma price_xWidth (hx : b.shore x) : price x < b.xWidth x :=
  lt_of_lt_of_le (by karith [H.price_pos hx]) (le_max_left _ _)

lemma yWidth_le (hx : b.shore x) : b.yWidth x ≤ b.xWidth x := by
  rw [yWidth, d, xWidth]
  rcases le_total b.fee (price x) with h | h
  · rw [max_eq_right h]
    exact le_trans (by karith [H.price_pos hx]) (le_max_left _ _)
  · rw [max_eq_left h]
    exact le_max_right _ _

lemma brass_le (x : K) : brass ≤ b.yWidth x := by
  rw [yWidth, d]
  karith [H.brass_fee, brass_pos, le_max_left b.fee (price x)]

lemma xWidth_le (hx : b.shore x) : b.xWidth x ≤ 11 * b.y.x := by
  exact max_le (by karith [H.price_le hx, b.y.pos]) (by karith [H.fee_a, b.y.pos])

/-! ### Stability in cartesian coordinates -/

lemma level_high {p : ℝ} (h : High (p + pewter) (Y - X)) :
    High p (b.ann.level Y - b.ann.level X) := by
  rw [Ann.level, Ann.level, Ann.x, Ann.x, H.ann_a, one_mul, one_mul, sub_sub_sub_cancel_right]
  obtain ⟨q, hq, g⟩ := h
  obtain ⟨r, hr, hr'⟩ := exists_between hq
  have hl := H.regular.pitch_lip Y X (mon r)
    (fun i => ((g.high hr').apply i).abs_lt_mon.le)
  have : High p (100 * mon r / b.ann.len) := by zprice [hr, H.regular.len.inv]
  exact this.of_abs_le (hl.trans (le_abs_self _))

lemma level_brass (h : High brass (Y - X)) :
    High zVal (b.ann.level Y - b.ann.level X) :=
  H.level_high (h.mono (by price []))

lemma deep_keep (hx : deep (b.ann.level X)) (hy : High brass (Y - X)) :
    deep (b.ann.level Y) :=
  hx.shift (H.level_brass hy)

lemma level_width (h : High b.width (Y - X)) :
    High (20 * b.y.x) (b.ann.level Y - b.ann.level X) :=
  H.level_high (h.mono (by price [H.brass_fee, H.fee_a, b.x_width]))

lemma tieZone_keep (hx : b.tieZone X) (hy : High b.width (Y - X)) :
    b.tieZone Y := by
  intro r hr
  obtain ⟨s, g, gs⟩ := exists_between hr
  exact (realMul_lt g H.fee_pos H.fee_exact.low (hx _ gs)
    ((H.level_width hy).mono (by karith [H.fee_a, b.y.pos]))).le

lemma shore_keep (hx : b.shore (b.ann.level X)) (hy : High b.width (Y - X)) :
    b.shore (b.ann.level Y) :=
  H.shore_same hx ((H.level_width hy).mono (by karith [H.price_le hx, b.y.pos]))

/-! ### Passing to pockets -/

lemma low_quiet : Low pewter b.ann.quiet := by
  zprice [H.regular.quiet.inv, H.regular.quiet.pos]

lemma atDepth_quiet (hx : Price zVal x) : b.ann.Quiet (b.ann.atDepth x) := by
  have h1 : High pewter (2 * x) := by zprice [hx]
  have g := (h1.abs_lt H.low_quiet).trans_eq (abs_of_pos H.regular.quiet.pos)
  rw [Ann.atDepth, H.ann_a, div_one]
  obtain ⟨a, c⟩ := abs_le.mp H.regular.pdag
  obtain ⟨d, e⟩ := abs_lt.mp g
  exact abs_lt.mpr ⟨by karith [a, d, H.regular.quiet.pos], by karith [c, e, H.regular.quiet.pos]⟩

lemma atDepth_wide (hx : Price zVal x) : b.ann.Wide (b.ann.atDepth x) :=
  H.regular.near_wide (H.regular.quiet_near (H.atDepth_quiet hx))

lemma tube (hx : Price zVal (b.ann.level X)) : X ∈ b.ann.tube :=
  let g : b.ann.atDepth (b.ann.level X) = b.ann.pitch X :=
    b.ann.atDepth_x H.regular.a.pos.ne' _
  show b.ann.Wide (b.ann.pitch X) from g ▸ H.atDepth_wide hx

lemma pocketBand (hx : b.shore (X 2)) : X ∈ b.ann.pocketBand :=
  H.atDepth_wide (H.priceZ hx)

lemma pocket_band (hx : b.shore (X 2)) : b.ann.pocket X ∈ b.ann.band :=
  H.pocketBand hx

lemma pocket_level (hx : b.shore (X 2)) : b.ann.level (b.ann.pocketChart X) = X 2 := by
  rw [Ann.level, Ann.pocketChart, Function.comp_apply, H.regular.pitch_chart (H.pocket_band hx)]
  exact b.ann.x_atDepth H.regular.a.pos.ne' _

lemma onto (hx : b.shore (b.ann.level X)) :
    ∃ u, b.shore (u 2) ∧ b.ann.pocketChart u = X := by
  obtain ⟨q, hq, rfl⟩ := H.regular.onto (H.tube (H.priceZ hx))
  rw [Ann.level, H.regular.pitch_chart hq] at hx
  exact ⟨b.ann.unpocket q, hx, congrArg _ (H.regular.pocket_unpocket q)⟩

/-! ### Shapes -/

variable {u : K → KV 4}

lemma shore_at (hu : b.Shape u) {t} (ht : t ∈ delta) : b.shore (u t 2) :=
  H.shore_same hu.shore ((hu.rx ht).mono (H.price_xWidth hu.shore).le)

lemma band_at (hu : b.Shape u) {t} (ht : t ∈ delta) : u t ∈ b.ann.pocketBand :=
  H.pocketBand (H.shore_at hu ht)

lemma level_at (hu : b.Shape u) {t} (ht : t ∈ delta) :
    b.ann.level (b.ann.pocketChart (u t)) = u t 2 :=
  H.pocket_level (H.shore_at hu ht)

lemma price_at (hu : b.Shape u) {t} (ht : t ∈ delta) : price (u t 2) = price (u 0 2) :=
  price_same (H.pos hu.shore).ne' ((hu.rx ht).mono (H.price_xWidth hu.shore).le)

/-- Build a shape, measuring distances from an arbitrary pocket point. -/
lemma shape {v : KV 4} (hv : b.shore (v 2)) (ha : Arc u)
    (rx : ∀ t ∈ delta, High (b.xWidth (v 2)) (u t 2 - v 2))
    (ry : ∀ t ∈ delta, High (b.yWidth (v 2)) (u t 3 - v 3))
    (z : ∀ t ∈ delta, High 0 (b.ann.pocketUnit * (u t 1 - v 1))) :
    b.Shape u := by
  have rx' := (rx _ zero_mem_delta).mono (H.price_xWidth hv).le
  have pe := price_same (H.pos hv).ne' rx'
  refine ⟨ha, H.shore_same hv rx', ?_, ?_, ?_⟩
  · intro t ht
    rw [xWidth, pe]
    exact (rx t ht).sub_trans (rx _ zero_mem_delta).sub_symm
  · intro t ht
    rw [yWidth, d, pe]
    exact (ry t ht).sub_trans (ry _ zero_mem_delta).sub_symm
  · intro t ht
    have e := (z t ht).sub (z _ zero_mem_delta)
    rwa [← mul_sub, sub_sub_sub_cancel_right] at e

lemma shape_at (hu : b.Shape u) {t} (ht : t ∈ delta) {s} (hs : s ∈ delta) :
    High (b.xWidth (u s 2)) (u t 2 - u s 2) ∧
    High (b.yWidth (u s 2)) (u t 3 - u s 3) ∧
    High 0 (b.ann.pocketUnit * (u t 1 - u s 1)) := by
  rw [xWidth, yWidth, d, H.price_at hu hs]
  refine ⟨(hu.rx ht).sub_trans (hu.rx hs).sub_symm, (hu.ry ht).sub_trans (hu.ry hs).sub_symm, ?_⟩
  have e := (hu.z ht).sub (hu.z hs)
  rwa [← mul_sub, sub_sub_sub_cancel_right] at e

/-- Lift an axial orbit in the collar to a pocket probe. -/
lemma shape_rotate (hx : b.shore (b.ann.level X))
    {t z : K → K} (ht : Arc t) (hz : Arc z) (hz' : ∀ s ∈ delta, High 0 (z s - z 0)) :
    ∃ u, b.Shape u ∧ ∀ s, b.ann.pocketChart (u s) = AxK.shiftT (t s) (AxK.rot (z s) X) := by
  obtain ⟨v, hv, rfl⟩ := H.onto hx
  set p := b.ann.pocketUnit
  have hp : p ≠ 0 := H.regular.pocketUnit_pos.ne'
  let u (s : K) : KV 4 :=
    ![v 0 + t s * (p⁻¹ * b.ann.red⁻¹), v 1 + z s * (3 * p⁻¹), v 2, v 3]
  refine ⟨u, ⟨?_, hv, fun {s} _ => ?_, fun {s} _ => ?_, fun {s} hs => ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact (.add (.const _) (ht.mul (.const _)))
    · exact (.add (.const _) (hz.mul (.const _)))
    · exact .const _
    · exact .const _
  · change High _ (v 2 - v 2)
    rw [sub_self]; exact .zero
  · change High _ (v 3 - v 3)
    rw [sub_self]; exact .zero
  · have e : p * (u s 1 - u 0 1) = 3 * (z s - z 0) := by
      change p * ((v 1 + z s * _) - (v 1 + z 0 * _)) = _
      karith [congrArg ((3 * (z s - z 0)) * ·) (mul_inv_cancel₀ hp)]
    rw [e]
    zprice [hz' s hs]
  · intro s
    change _ = AxK.shiftT _ (AxK.rot _ (b.ann.chart _))
    rw [← H.regular.chart_slide (H.pocket_band hv)]
    apply congrArg b.ann.chart
    funext i
    fin_cases i
    · change (v 0 + t s * (p⁻¹ * _)) * p * b.ann.red = v 0 * p * _ + t s
      have hr := H.regular.red_pos.ne'
      field_simp
    · change (v 1 + z s * (3 * p⁻¹)) * p / 3 = v 1 * p / 3 + z s
      field_simp
    · exact (add_zero _).symm
    · exact (add_zero _).symm

end Weight

/-! ## Reading gauges -/

open Silo.Tabs

variable {P : Weather (Fin 3)} {f : State (Fin 3) → KC}

omit [Block] in
lemma valid_PAx (b : Silver) : Weather.Valid b.PAx := by
  refine (iso_valid _).union ?_
  rintro _ ⟨X, φ, ψ, ζ, _, rfl⟩
  exact arc_legal

omit [Block] in
lemma cue_PAx : Cue b.PAx f ↔ UniformZ b.width f ∧
    ∀ X, b.tieZone X → ∀ φ ψ (ζ : K → K), Arc (fun t => f (![φ, ψ, ζ t], X)) := by
  rw [PAx, cue_union, cue_iso]
  constructor
  · exact fun ⟨h, g⟩ => ⟨h, fun X hx φ ψ ζ => g.ray ⟨X, φ, ψ, ζ, hx, rfl⟩⟩
  · rintro ⟨h, g⟩
    refine ⟨h, h.1, ?_⟩
    rintro _ ⟨X, φ, ψ, ζ, hx, rfl⟩
    exact g _ hx φ ψ ζ

lemma Weight.translate_PAx (H : Weight b) (hf : Cue b.PAx f) {h : KV 4} (hh : High b.width h) :
    Cue b.PAx (fun p => f (p.1, p.2 + h)) := by
  obtain ⟨u, tie⟩ := cue_PAx.mp hf
  refine cue_PAx.mpr ⟨?_, ?_⟩
  · have e : (fun p : State (Fin 3) => f (p.1, p.2 + h)) = (fun p => f (p + (0, h))) := by
      funext p
      change _ = f (p.1 + 0, p.2 + h)
      rw [add_zero]
    rw [e]
    exact u.translate _
  · intro X hx
    exact tie (X + h) (H.tieZone_keep hx (by rwa [add_sub_cancel_left]))

lemma valid_PShore (b : Silver) (h : Weather.Valid P) : Weather.Valid (b.PShore P) := by
  refine (h.sub (Set.sep_subset _ _)).union ?_
  rintro _ ⟨u, a, _, rfl⟩
  exact arc_legal

lemma valid_PF (b : Silver) (h : Weather.Valid P) : Weather.Valid (b.PF P) :=
  (iso_valid _).union (valid_PShore b h)

/-- Arc part of the shore condition. -/
def Hear (b : Silver) (f : State (Fin 3) → KC) : Prop :=
  ∀ ⦃u⦄, b.Shape u → ∀ a : K → KV 3, Arc (fun t => f (a t, b.ann.pocketChart (u t)))

abbrev plumb (b : Silver) (P : Weather (Fin 3)) : Weather (Fin 3) :=
  {p ∈ P | ∀ i ∈ p.scale.dom, deep (b.ann.level (p.visit i).2)}

lemma cue_PShore : Cue (b.PShore P) f ↔ Cue (b.plumb P) f ∧ b.Hear f := by
  rw [PShore, cue_union]
  constructor
  · exact fun ⟨h, g⟩ => ⟨h, fun _ hu a => g.ray ⟨_, _, hu, rfl⟩⟩
  · rintro ⟨h, g⟩
    refine ⟨h, h.1, ?_⟩
    rintro _ ⟨u, a, k, rfl⟩
    exact g k _

lemma cue_PF : Cue (b.PF P) f ↔ UniformZ (1000 * b.width) f ∧ Cue (b.PShore P) f := by
  rw [PF, cue_union, cue_iso]

lemma Hear.rotate (hf : b.Hear f) (H : Weight b) (hx : b.shore (b.ann.level X))
    {t z : K → K} (ht : Arc t) (hz : Arc z) (hz' : ∀ s ∈ delta, High 0 (z s - z 0)) (a : K → KV 3) :
    Arc (fun s => f (a s, AxK.shiftT (t s) (AxK.rot (z s) X))) := by
  obtain ⟨u, hu, e⟩ := H.shape_rotate hx ht hz hz'
  simpa only [e] using hf hu a

lemma Hear.congr (hf : b.Hear f) (H : Weight b) {g}
    (eq : ∀ p, b.shore (b.ann.level p.2) → f p = g p) : b.Hear g := by
  intro u hu a
  apply (hf hu a).congr
  intro t ht
  apply eq
  rw [H.level_at hu ht]
  exact H.shore_at hu ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver
