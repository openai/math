module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# More chart geometry

Jacobian bounds and symmetries on the glider annulus (ADS `tglide`, `dann`).
In particular for transforming homogeneous Hamiltonians and conserved
quantities by the chart (ADS `roptic`).

Assume regularity with cost w. At a center in band:

* room in a single inverse branch, lookup with `invert_close`;
* Jacobian and inverse are holomorphic on the disc of cost 2w,
  even if the center is very close to the edge. Jacobian bounded
  at center; both have price −w throughout that disc;
* Jacobian lifts on band;
* deck and toric identities including the axis column.

Interface `Spine.Regular` (takes h explicitly for most lemmas).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Regular

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Set Filter
open scoped Matrix

variable [Zoom] {b : Spine K} {w : ℝ}

open scoped RealArith

variable (h : b.Regular w)

/-! ## Spatial clearance -/

variable {q : KV 4}

theorem slide_mem (hq : q ∈ b.band) (t z : K) : slide t z q ∈ b.band := by
  change b.Wide (q 2 + 0)
  rwa [add_zero]

theorem deck_mem (hq : q ∈ b.band) {v} (hv : Deck v) : q + v ∈ b.band := by
  change b.Wide (q 2 + v 2)
  rwa [hv.2.2.1, add_zero]

theorem keep_pitch {p p' : K} (hp : b.Wide p) {d}
    (hm : Low d (b.wide - |p - b.p₀|)) (hd : High d (p' - p)) : b.Wide p' := by
  have hs := hd.abs_lt hm
  rw [abs_of_pos (sub_pos.mpr hp)] at hs
  exact lt_of_le_of_lt (abs_sub_le p' p b.p₀) (lt_sub_iff_add_lt.mp hs)

theorem band_nhds (hq : q ∈ b.band) : b.band ∈ nhdsZ q := by
  obtain ⟨d, hm⟩ := exists_low (sub_pos.mpr hq).ne'
  filter_upwards [disc_mem_nhdsZ d] with p hp
  exact keep_pitch hq hm ((show High d (p-q) from hp).apply 2)

private theorem low_pos {r} {x} (p : Pos r x) : Low r x := by
  simpa using p.inv.inv (inv_ne_zero p.pos.ne')

private theorem vec_clear {x y : KV 4} {d} (e : High d (x-y)) :
    ∃ r, High d r ∧ (∀ i, |x i - y i| ≤ r) := by
  obtain ⟨t, dt, p⟩ := e
  obtain ⟨r, dr, rt⟩ := exists_between dt
  exact ⟨mon r, (Price.mon _).high dr, fun i => (((p.apply i).high rt).abs_lt_mon).le⟩

include h

theorem deck_chart (hq : q ∈ b.band) {v} (hv : Deck v) :
    b.chart (q + v) = b.chart q := by
  apply (h.chart_eq (deck_mem hq hv) hq).mpr
  rwa [add_sub_cancel_left]

/-- Global modulus of pitch, even beyond the annulus. -/
theorem pitch_high {x x' : KV 4} {d} (e : High d (x - x')) :
    High (d-w) (b.pitch x - b.pitch x') := by
  obtain ⟨r, hr, hr'⟩ := vec_clear e
  have ht : High d (100*r) := by simpa using (Price.ofNat 100).mul_high hr
  exact (ht.div (low_pos h.len)).of_abs_le ((h.pitch_lip _ _ _ hr').trans (le_abs_self _))

theorem half_margin {p : K} (hp : |p - b.p₀| ≤ b.wide/2) : b.Wide p ∧
    Low 0 (b.wide - |p - b.p₀|) := by
  have hw := h.wide.pos
  refine ⟨lt_of_le_of_lt hp (half_lt_self hw), ?_⟩
  have hl := low_pos h.wide
  intro ht
  have ha := ht.add ht
  apply hl
  apply ha.of_abs_le
  rw [abs_of_pos hw]
  exact le_trans (by linarith only [hp]) (le_abs_self _)

theorem near_half {p} (hp : b.Near p) : |p - b.p₀| ≤ b.wide/2 :=
  le_trans hp.le (by linarith only [h.near.pos, h.near_small])

theorem room_band {q : KV 4} (hq : |q 2 - b.p₀| ≤ b.wide/2) :
    disc 0 q ⊆ b.band :=
  fun p e => let ⟨hw, hl⟩ := h.half_margin hq
             keep_pitch hw hl ((show High 0 (p-q) from e).apply 2)

theorem room_tube {x} (hx : |b.pitch x - b.p₀| ≤ b.wide/2) :
    disc w x ⊆ b.tube := by
  obtain ⟨hw, hl⟩ := h.half_margin hx
  intro y e
  exact keep_pitch hw hl (by simpa using h.pitch_high (show High w (y-x) from e))

/-! ## Inverting in an anchored branch -/

omit h in
private theorem tiny {x : K} (e : High 0 x) : |x| < 2 :=
  lt_trans e.abs_lt_mon (by simp)

theorem unchart_self (hq : q ∈ b.band) : b.unchart (q 1, q 3) (b.chart q) = q :=
  h.unchart_chart hq (tiny (by simp)) (tiny (by simp))

theorem unchart_germ (hq : q ∈ b.band) :
    b.unchart (q 1, q 3) ∘ b.chart =ᶠ[nhdsZ q] id := by
  filter_upwards [band_nhds hq, disc_mem_nhdsZ 0] with p hp e
  change High 0 (p-q) at e
  exact h.unchart_chart hp (tiny (e.apply 1)) (tiny (e.apply 3))

theorem hol_unchart (hq : q ∈ b.band) :
    Hol (b.unchart (q 1, q 3)) (disc w (b.chart q)) :=
  (h.unchart_reg.hol ((q 1, q 3), _) ⟨q, hq, tiny (by simp), tiny (by simp), rfl⟩).comp
    ((Hol.const _).pair Hol.id) (by rw [disc_prod]; exact fun _ e => ⟨by simp, e⟩)

theorem invert_close (hq : q ∈ b.band) {y} (hy : y ∈ b.tube)
    {d} (hwd : w ≤ d) (e : y ∈ disc d (b.chart q)) :
    b.unchart (q 1, q 3) y ∈ b.band ∧ b.chart (b.unchart (q 1, q 3) y) = y ∧
    b.unchart (q 1, q 3) y ∈ disc (d-w) q := by
  obtain ⟨r, hr, hr'⟩ := vec_clear e
  have ht : High d (100*r) := by simpa using (Price.ofNat 100).mul_high hr
  have hl := low_pos h.len
  have hei : 100*r < b.len := by
    simpa only [abs_of_pos h.len.pos] using
      lt_of_le_of_lt (le_abs_self _) ((ht.mono hwd).abs_lt hl)
  obtain ⟨p, hp, rfl, hb⟩ := h.branch_near r hq hy hr' hei
  have hw : High (d-w) (p-q) := high_pi_iff.mpr fun i =>
    (ht.div hl).of_abs_le ((hb i).trans (le_abs_self _))
  have h0 := hw.mono (sub_nonneg_of_le hwd)
  rw [h.unchart_chart (c := (q 1, q 3)) hp (tiny (h0.apply 1)) (tiny (h0.apply 3))]
  exact ⟨hp, rfl, hw⟩

/-! ## Adaptive-scale rendering

Spacetime Jacobian on **all** of the wide band. At points near the edge,
use a smaller scale to read derivatives.
-/

section
local notation "V" => Fin 4 → ℝ

/-- Given scale, render the Jacobian from a raw spine chart. -/
def jacStencil (s : ℝ) (f : (V) → V) (p₀ width : ℝ) (q : V) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    Render.difZ (s * (width - |q 2 - p₀|)) (fun q => f q i) q (Pi.single j 1)

variable [TransferTheory] [FilterTheory]
    {σ : K} {s : Hy ℝ} {d : ℝ}

theorem model_jac {f : Hy ((V) → V)} (hf : ModelsOn b.chart f b.band)
    {u v : Hy ℝ} (hu : Reads b.p₀ u) (hv : Reads b.wide v)
    (hs : Reads σ s) (he : ExactPrice d σ) (hd : 0 < d) (hw : w ≤ d) :
    ModelsOn (jac b.chart) (jacStencil s f u v) b.band := by
  intro q hq z hz i j
  have hm := sub_pos.mpr hq
  obtain ⟨p, hp⟩ := exists_exact hm.ne'
  have hp0 : 0 ≤ p :=
    ((show Price 0 b.wide from by simpa using h.wide.val).of_le hm.le
      (sub_le_self _ (abs_nonneg _))).le hp.low
  have hi : ModelsOn (fun x => b.chart x i) (fun x => f x i) (disc (d+p) q) :=
    fun x e _ r => (hf (keep_pitch hq hp.low
      (((show High (d+p) (x-q) from e).apply 2).mono (by rarith [hd]))) r).apply i
  refine hi.render_difZ (((h.chart_reg.hol _ hq).apply i).mono (disc_anti (by rarith [hw, hp0])))
    (hs.mul (hv.sub ((hz.apply 2).sub hu).abs)) (he.mul hp) (by rarith [hd, hp0]) le_rfl hz ?_
  intro k
  by_cases e : k = j
  · simp only [e, Pi.single_eq_same]
    exact Reads.one
  · simp only [Pi.single_eq_of_ne e]
    exact Reads.zero

/-- Joint lifting differentiated chart geometry right up to the open edge. -/
theorem lift_jac : LiftsOn (jac b.chart) b.band := by
  obtain ⟨f, hf⟩ := h.chart_reg.lifts
  obtain ⟨e, he⟩ := exists_gt w
  exact ⟨_, h.model_jac hf (.rep _) (.rep _) (.mon _) (.mon _)
    (lt_of_le_of_lt h.width he) he.le⟩

end

/-! ## Jacobian -/

theorem chart_at (hq : q ∈ b.band) : HolAt b.chart q :=
  ⟨_, h.chart_reg.hol _ hq⟩

variable [ArcTheory]

omit h in
private theorem price_jac_via {x : KV 4} {F : KV 4 → KV 4} (hf : Hol F (disc w x))
    (hb : ∀ y ∈ disc w x, High 0 (F y - F x))
    (y) (hy : y ∈ disc w x) : Price (-w) (jac F y) := by
  intro i j
  have he : Price 0 (Pi.single j 1 : KV 4) := by
    intro k
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have p := ((hf.apply i).sub (Hol.const (F x i))).price_difZ_disc
    (fun y hy => (hb y hy).price.apply i) hy he
  rw [((hf.apply i).at_disc hy).difZ_sub (HolAt.const _),
    (HasDifZ.const _).difZ, sub_zero, zero_add, zero_sub] at p
  exact p

theorem price_jac_disc (hq : q ∈ b.band) :
    ∀ x ∈ disc w q, Price (-w) (jac b.chart x) :=
  price_jac_via (h.chart_reg.hol _ hq) (h.chart_reg.diff _ hq)

theorem hol_jac (hq : q ∈ b.band) : Hol (jac b.chart) (disc w q) :=
  hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun _ =>
    ((h.chart_reg.hol _ hq).apply i).hol_difZ_const (.disc ..) _

theorem jac_close (hq : q ∈ b.band) {d} (hd : w ≤ d) {x} (e : x ∈ disc d q) :
    High (d - 2*w) (jac b.chart x - jac b.chart q) :=
  ((h.hol_jac hq).high_sub_disc (h.price_jac_disc hq) (disc_anti hd e) (by simp)
    (show High d (x-q) from e)).mono (by rarith)

/-- At the center, a sharper bound. -/
theorem jac_bound (hq : q ∈ b.band) (i j) : |jac b.chart q i j| ≤ 100 := by
  -- Differentiate using a step small even compared with putative strict gap.
  by_contra! a
  obtain ⟨c, hc⟩ := exists_low (sub_pos.mpr a).ne'
  obtain ⟨u, hu⟩ := exists_gt c
  let v := (Pi.single j 1 : KV 4)
  obtain ⟨r, hr⟩ := ((h.chart_at hq).apply i).hasDifZ v u
  obtain ⟨d, hd⟩ := exists_low (sub_pos.mpr hq).ne'
  obtain ⟨e, he⟩ := exists_gt (max r d)
  let t := mon e
  have pos : 0 < t := mon_pos _
  have dist (k) : |(q + t • v) k - q k| ≤ |t| := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, v,
      Pi.single_apply]
    split
    · rw [mul_one]
    · rw [mul_zero, abs_zero]
      exact abs_nonneg _
  have hq' : q + t • v ∈ b.band := keep_pitch hq hd
    (((Price.mon _).high (max_lt_iff.mp he).2).of_abs_le (dist _))
  let quot := t⁻¹ * (b.chart (q + t • v) i - b.chart q i)
  have hz : |quot| ≤ 100 := by
    unfold quot
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr pos.ne'),
      mul_comm]
    exact h.chart_lip _ hq' hq dist i
  have p : Price u (quot - jac b.chart q i j) :=
    hr t ((Price.mon _).mono (max_lt_iff.mp he).1.le) pos.ne'
  have contra := (p.sub_symm.high hu).abs_lt hc
  rw [abs_of_pos (sub_pos.mpr a)] at contra
  have triangle := abs_sub_abs_le_abs_sub (jac b.chart q i j) quot
  exact (sub_le_sub_left hz _).not_gt (lt_of_le_of_lt triangle contra)

theorem price_jac (hq : q ∈ b.band) : Price 0 (jac b.chart q) :=
  fun i j => (Price.ofNat 100).of_abs_le ((h.jac_bound hq i j).trans (le_abs_self _))

/-! ## Symmetries -/

omit [ArcTheory] in
theorem jac_time_row (hq : q ∈ b.band) :
    jac b.chart q 0 = Pi.single 0 1 := by
  funext j
  have e : (fun x => b.chart x 0) =ᶠ[nhdsZ q] fun x => x 0 :=
    (band_nhds hq).mono fun _ hw => h.time hw
  rw [jac, Matrix.of_apply, difZ_congr e, ((HasDifZ.id (x := q) (v := Pi.single j 1)).apply 0).difZ]
  simp only [Pi.single_apply, eq_comm]

omit [ArcTheory] h in
private theorem shift_add (t : K) (x : KV 4) :
    AxK.shiftT t x = x + t • Pi.single 0 1 := by
  funext i
  cases i using Fin.cases <;> simp [AxK.shiftT, ksp]

omit [ArcTheory] in
theorem jac_time_col (hq : q ∈ b.band) (i) :
    jac b.chart q i 0 = (Pi.single 0 1 : KV 4) i := by
  rw [jac, Matrix.of_apply]
  have eqn : HasDifZ (fun x : KV 4 => x i) (b.chart q) (Pi.single 0 1)
      ((Pi.single 0 1 : KV 4) i) := HasDifZ.id.apply i
  rw [← eqn.difZ]
  apply difZ_congr_line
  exact Eventually.of_forall fun t => by
    have e : q + t • Pi.single 0 1 = slide t 0 q :=
      congrArg (q + ·) (by ext k; fin_cases k <;> simp)
    rw [e, h.chart_slide hq]
    rw [shift_add]
    simp [AxK.rot]

omit [ArcTheory] h in
private theorem rot_has [ElemTheory] (x : KV 4) (i) :
    HasDifZ (fun z => AxK.rot z x i) 0 1 (AxK.axis x i) := by
  have hc : HasDifZ K.cos 0 1 0 := by simpa using (HasDifZ.id (x := (0:K)) (v := 1)).cos
  have hs : HasDifZ K.sin 0 1 1 := by simpa using (HasDifZ.id (x := (0:K)) (v := 1)).sin
  fin_cases i
  · exact HasDifZ.const (x 0)
  · have h := (hc.mul (.const (x 1))).sub (hs.mul (.const (x 2)))
    simp only [zero_mul, mul_zero, add_zero, one_mul, zero_sub] at h
    exact h
  · have h := (hs.mul (.const (x 1))).add (hc.mul (.const (x 2)))
    simp only [zero_mul, mul_zero, add_zero, one_mul] at h
    exact h
  · exact HasDifZ.const (x 3)

omit [ArcTheory] in
theorem jac_axis_col [ElemTheory] (hq : q ∈ b.band) (i) :
    jac b.chart q i 1 = AxK.axis (b.chart q) i := by
  rw [jac, Matrix.of_apply, ← (rot_has (b.chart q) i).difZ]
  apply difZ_congr_line
  exact Eventually.of_forall fun z => by
    have e : q + z • Pi.single 1 1 = slide 0 z q :=
      congrArg (q + ·) (by ext k; fin_cases k <;> simp)
    rw [e, h.chart_slide hq, shift_add, zero_smul, add_zero, zero_add, smul_eq_mul, mul_one]

omit [ArcTheory] h in
private theorem rot_mat (z : K) (x : KV 4) :
    AxK.rot z x = AxK.rotM z *ᵥ x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> simp [AxK.rot, AxK.rotM, sub_eq_add_neg]

/-- Translating on the two sides. -/
private theorem jac_translate (hq : q ∈ b.band) (u v) (A : KMat 4 4)
    (hq' : q + u ∈ b.band) (e : ∀ x ∈ b.band, b.chart (x+u) = v + A *ᵥ b.chart x) :
    jac b.chart (q+u) = A * jac b.chart q := by
  have germ : b.chart ∘ (· + u) =ᶠ[nhdsZ q] (fun y => v + A *ᵥ y) ∘ b.chart :=
    (band_nhds hq).mono e
  have hi : HolAt (fun x => x + u) q := HolAt.id.add (.const _)
  have hj : jac (fun x => x + u) q = 1 := jac_eq_of_hasDifZ fun x => by
    rw [Matrix.one_mulVec]
    simpa only [add_zero] using (HasDifZ.id (x := q) (v := x)).add (.const u)
  have hk : HolAt (fun y => v + A *ᵥ y) (b.chart q) :=
    (HolAt.const _).add (HolAt.id.linear (Matrix.toLin' A))
  have hh : HolAt b.chart ((· + u) q) := h.chart_at hq'
  simpa only [jac_comp (G := (· + u)) hh hi, jac_comp hk (h.chart_at hq), hj, jac_affine, mul_one]
    using jac_congr germ

theorem jac_slide (hq : q ∈ b.band) (t z : K) :
    jac b.chart (slide t z q) = AxK.rotM z * jac b.chart q :=
  h.jac_translate hq _ (t • Pi.single 0 1) _ (slide_mem hq _ _) fun x hx => by
    rw [← rot_mat, add_comm (_ • _), ← shift_add]; exact h.chart_slide hx _ _

theorem jac_deck (hq : q ∈ b.band) {v} (hv : Deck v) :
    jac b.chart (q + v) = jac b.chart q := by
  rw [h.jac_translate hq v 0 1 (deck_mem hq hv), one_mul]
  exact fun x hx => by rw [zero_add, Matrix.one_mulVec]; exact h.deck_chart hx hv

/-! ## Inverse Jacobian

Even on a disc at a point in the open band but arbitrarily near
its edge, by analytic continuation of the inversion identity.
-/

/-- Modulus of chart, beyond the edge. -/
theorem chart_close (hq : q ∈ b.band) {d} (hd : w ≤ d) {p} (e : p ∈ disc d q) :
    b.chart p ∈ disc (d-w) (b.chart q) := by
  let hg := (h.chart_reg.hol _ hq).sub (Hol.const (b.chart q))
  have hc := hg.high_sub_disc (fun y hy => (h.chart_reg.diff _ hq y hy).price)
    (disc_anti hd e) (by simp) (show High d (p-q) from e)
  apply mem_disc.mpr
  simpa only [sub_self, sub_zero, zero_add] using hc

private theorem charts_to (hq : q ∈ b.band) :
    MapsTo b.chart (disc (2*w) q) (disc w (b.chart q)) :=
  fun _ e => disc_anti (by rarith) (h.chart_close hq (by rarith [h.width]) e)

theorem unchart_disc (hq : q ∈ b.band) :
    EqOn (b.unchart (q 1, q 3) ∘ b.chart) id (disc (2*w) q) :=
  ((h.hol_unchart hq).comp
    ((h.chart_reg.hol _ hq).mono (disc_anti (by rarith [h.width])))
    (h.charts_to hq)).eqOn_disc_of_eventuallyEq Hol.id (h.unchart_germ hq)

theorem inv_jac_disc (hq : q ∈ b.band) :
    EqOn (fun x => (jac b.chart x)⁻¹) (fun x => jac (b.unchart (q 1, q 3)) (b.chart x))
      (disc (2*w) q) := by
  intro x hx
  have iw := disc_anti (by rarith [h.width] : w ≤ 2*w) hx
  have hc : disc (2*w) q ∈ nhdsZ x := by
    rw [← disc_eq hx]
    exact disc_mem_nhdsZ _
  have h' := jac_congr ((h.unchart_disc hq).eventuallyEq_of_mem hc)
  rw [jac_comp ((h.hol_unchart hq).at_disc (h.charts_to hq hx))
    ((h.chart_reg.hol _ hq).at_disc iw), show jac id x = 1 from jac_id x] at h'
  exact Matrix.inv_eq_left_inv h'

theorem hol_inv_jac (hq : q ∈ b.band) :
    Hol (fun x => (jac b.chart x)⁻¹) (disc (2*w) q) := by
  have hj : Hol (jac (b.unchart (q 1, q 3))) (disc w (b.chart q)) :=
    hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun _ =>
      ((h.hol_unchart hq).apply i).hol_difZ_const (.disc ..) _
  exact (hj.comp
    ((h.chart_reg.hol _ hq).mono (disc_anti (by rarith [h.width])))
    (h.charts_to hq)).congr (h.inv_jac_disc hq).symm

theorem price_inv_jac_disc (hq : q ∈ b.band) (x) (hx : x ∈ disc (2*w) q) :
    Price (-w) (jac b.chart x)⁻¹ := by
  have e : (jac b.chart x)⁻¹ = _ := h.inv_jac_disc hq hx
  rw [e]
  refine price_jac_via (h.hol_unchart hq) ?_ _ (h.charts_to hq hx)
  intro y hy
  exact h.unchart_reg.diff ((q 1, q 3), _) ⟨q, hq, tiny (by simp), tiny (by simp), rfl⟩
    ((q 1, q 3), y) (by rw [disc_prod]; exact ⟨by simp, hy⟩)

theorem price_inv_jac (hq : q ∈ b.band) : Price (-w) (jac b.chart q)⁻¹ :=
  h.price_inv_jac_disc hq q (by simp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Regular
