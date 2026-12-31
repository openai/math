module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Flight.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.MPZoomBasic

/-!
# Varying-width seam: single kernel via varying-width thin formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}
variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
variable {A : Slots G ι S}

namespace Flight

open Langlands

variable (F : Flight A l z f m)

variable {u v : α → ℝ} {d e c : ℝ}

lemma clears_of_le (hm : ∀ᶠ a in l, 0 < m a) (h : ∀ᶠ a in l, c * m a ≤ u a) :
    Clears l m u c := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hm, h] with a ha h
  exact (min_eq_right ((le_div_iff₀ ha).mpr h)).symm

lemma clears_of_pos (b : Band l z f m) (tu : Tendsto u l (𝓝 d)) (h : 0 < d) :
    Clears l m u c := by
  have h₁ := (tendsto_const_nhds (x := c)).mul b.tendsto
  rw [mul_zero] at h₁
  exact clears_of_le b.pos (h₁.eventually_lt tu h |>.mono fun _ h => h.le)

private lemma pos (h : Clears l m u c) (hc : 0 < c) (hm : ∀ᶠ a in l, 0 < m a) :
    ∀ᶠ a in l, 0 < u a := by
  filter_upwards [Tendsto.eventually_const_lt hc h, hm] with a ha ma
  exact (div_pos_iff_of_pos_right ma).mp (lt_min_iff.mp ha).1

private lemma tendsto_cutoff (hm : ∀ᶠ a in l, 0 < m a) (h : Clears l m u c)
    (t : Tendsto (fun a => v a / m a) l (𝓝 c)) :
    Tendsto (fun a => min (u a) (v a) / m a) l (𝓝 c) := by
  unfold Clears at h
  have lo := h.min t
  rw [min_self] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo t
  · filter_upwards [hm] with a ha
    rcases le_total (u a) (v a) with h | h
    · rw [min_eq_left h]
      exact min_le_of_left_le (min_le_left ..)
    · rw [min_eq_right h]
      exact min_le_right ..
  · filter_upwards [hm] with a ha
    exact div_le_div_of_nonneg_right (min_le_right ..) ha.le

lemma exists_pair [Nonempty ι] (d e : ℝ) :
    ∃ P Q : Chart G ι, P.width = d ∧ Q.width = e ∧ P.wire ≠ Q.wire := by
  obtain ⟨Q, q⟩ := Chart.exists_width G ι e
  obtain ⟨P, p, h⟩ := (Local.singleton Q.wire).exists_width G ι d
  exact ⟨P, Q, p, q, h⟩

variable [Infinite ι]

/-- Allow even widths tending to zero, if clearing. -/
lemma thin (s : A.Seams) (b : Band l z f m) (d0 : 0 ≤ d) (e0 : 0 ≤ e)
    (du : Tendsto u l (𝓝 d)) (ev : Tendsto v l (𝓝 e))
    (hu : Clears l m u (scale z)) (hv : Clears l m v 1) :
    Tendsto (fun a => A.number (f a) (u a) (v a) / m a) l (𝓝 (d + scale z * e)) := by
  have pu := pos hu (scale_pos _) b.pos
  have pv := pos hv zero_lt_one b.pos
  have U := tendsto_cutoff b.pos hu b.moment
  have V := tendsto_cutoff b.pos hv b.mass
  apply tendsto_order.2
  constructor
  · intro r hr
    have lo := ((du.mul V).add (U.mul ev)).sub ((U.mul V).mul b.tendsto)
    rw [mul_one, mul_zero, sub_zero] at lo
    filter_upwards [lo.eventually_const_lt hr, b.jordan, pu, pv, b.pos] with a h j p q ha
    refine h.trans_le ?_
    have sub_min_eq_max (a b : ℝ) : a - min a b = max (a - b) 0 := by
      rcases le_total a b with l | l
      · rw [min_eq_left l, sub_self, max_eq_right (by linarith)]
      · rw [min_eq_right l, max_eq_left (by linarith)]
    have h₀ := s.market.lower j (u a) (v a)
    rw [max_eq_left p.le, max_eq_left q.le, ← sub_min_eq_max, ← sub_min_eq_max] at h₀
    rw [le_div_iff₀ ha]
    refine le_of_eq_of_le ?_ h₀
    field_simp
    ring
  · intro r hr
    have t (w : ℝ) : Tendsto (fun δ : ℝ => w + δ) (𝓝[>] 0) (𝓝 w) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := w)).add
          (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    obtain ⟨δ, lt, pos⟩ :=
      (((t d).add (tendsto_const_nhds.mul (t e))).eventually_lt_const hr).and
        self_mem_nhdsWithin |>.exists
    obtain ⟨P, Q, p, q, sep⟩ := exists_pair (G := G) (ι := ι) (d + δ) (e + δ)
    have d' : d < P.width := p.symm ▸ lt_add_of_pos_right _ pos
    have e' : e < Q.width := q.symm ▸ lt_add_of_pos_right _ pos
    rw [← p, ← q] at lt
    have s₀ := s.band_size b sep (d0.trans_lt d') (e0.trans_lt e')
    filter_upwards [s₀.eventually_lt_const lt, du.eventually_lt_const d',
      ev.eventually_lt_const e', b.pos] with a h x y ha
    rw [s.size sep] at h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right ((s.market.mono_left _ x.le _).trans
      (s.market.mono_right _ y.le _)) ha.le) h

lemma total :
    Tendsto (fun a => (F.box a).size (F.seam a) / m a) l (𝓝 (F.d + scale z * F.e)) := by
  apply (thin F.seams F.band F.pos_d.le F.pos_e.le F.left F.right
    (clears_of_pos F.band F.left F.pos_d) (clears_of_pos F.band F.right F.pos_e)).congr'
  filter_upwards [F.apart] with a ha
  exact congrArg (· / m a) (F.seams.size ha _).symm

lemma single {p : F.Leg} (h : p.Reaches) :
    Tendsto (fun a => (F.box a).size (p.ker a) / m a) l (𝓝 p.sum.mass) := by
  have t := F.total.sub (thin F.seams F.band (sub_nonneg.mpr p.fits_x)
    (sub_nonneg.mpr p.fits_y)
    (F.left.sub ((MP.continuous_mass.tendsto _).comp p.left))
    (F.right.sub ((MP.continuous_mass.tendsto _).comp p.right)) h.left h.right)
  convert (t.congr' _ : Tendsto (fun a => (F.box a).size (p.ker a) / m a) _ _) using 2
  · rw [Leg.sum, MP.mass_add, MP.mass_zoom, scale_inv, div_inv_eq_mul]
    ring
  · filter_upwards [F.apart] with a ha
    have g := F.seams.tri_cut_gap ha (f a) (p.X a) (p.Y a)
    have he : p.ker a ≤ F.seam a := inf_le_left
    rw [F.seams.size (by exact ha), Chart.width_cut, Chart.width_cut,
      (F.box a).gap_eq_size_sub_size] at g
    change _ = (F.box a).size (F.seam a) - (F.box a).size (F.seam a ⊓ p.ker a) at g
    simp only [Function.comp_apply]
    rw [inf_of_le_right he] at g
    rw [← sub_div, g, sub_sub_cancel]

lemma swap (hz : z = 1) (common : Band l z (fun a => f a ⊓ (f a).dual) m) :
    Tendsto (fun a => dist (F.seam a) (A.tri (F.Q a) (F.P a) (f a)) / m a) l (𝓝 0) := by
  let R : Flight A l z f m := ⟨F.seams, F.band, F.Q, F.P,
    F.apart.mono fun _ h => h.symm, _, _, F.right, F.left, F.pos_e, F.pos_d⟩
  let C : Flight A l z _ m := { F with band := common }
  have ts : Tendsto (fun a => (F.box a).size (R.seam a) / m a) l (𝓝 (F.d + scale z * F.e)) := by
    rw [show F.d + scale z * F.e = R.d + scale z * R.e by
      subst z; simp [add_comm, R]]
    convert R.total using 1
    ext a
    rw [show F.box a = R.box a from A.box_comm ..]
  have cs : Tendsto (fun a => (F.box a).size (C.seam a) / m a) l (𝓝 (F.d + scale z * F.e)) :=
    C.total
  have t := (F.total.sub cs).add (ts.sub cs)
  rw [sub_self, add_zero] at t
  change Tendsto (fun a => dist (F.seam a) (R.seam a) / m a) _ _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · filter_upwards [F.band.pos] with _ h using div_nonneg dist_nonneg h.le
  filter_upwards [F.band.pos] with a ha
  have clu : C.seam a ≤ F.seam a := A.tri_mono _ _ inf_le_left
  have clv : C.seam a ≤ R.seam a := by
    unfold seam
    rw [← A.tri_dual (R.Q a) (R.P a)]
    exact A.tri_mono _ _ inf_le_right
  rw [← sub_div, ← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ ha.le
  have h (x y : Cut S) (hy : y ≤ x) :
      dist x y = (F.box a).size x - (F.box a).size y := by
    rw [Cut.dist_eq_gap, Cut.gap_eq_zero.mpr hy, add_zero,
      (F.box a).gap_eq_size_sub_size, inf_of_le_right hy]
  rw [← h _ _ clu, ← h _ _ clv]
  exact dist_triangle_right _ _ _

end Flight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
