module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnClaspPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Pocket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The Penrose coordinate change of frame

Proof of `PaneTheory`. This consumes the frame and metric control of
`Atlas.Record`. Use determinant costs from the unit calibration and
flatness (rather than from separately costing all columns of the
Jacobian wedge). Combine pocket width with `Glass.Lit`'s widths;
then contract to get a strong relative cost on determinant variation
and justify using both absolute value and inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false

noncomputable section

section

open ZoomCalc T.Glide
open scoped Matrix

variable [Request] [Design] [Forecast] [FrameTheory] [Zoom] {b : Book}
  {a : Atlas b} {r} {s : Sprite b r} {o tests} (h : a.Record s o tests)

namespace Atlas.Record
open scoped RealArith

variable {c : a.Cell} {p : KV 4}

/-! ## Prices of units -/

include h

theorem ratioPane (c : a.Cell) :
    0 < (a.lensAt c).tc.ratio ∧ ExactPrice 0 (a.lensAt c).tc.ratio := by
  obtain ⟨lo, hi⟩ := abs_le.mp (h.lit c).fair.ratio
  have pos : 0 < (a.lensAt c).tc.ratio := by linarith
  refine ⟨pos, (Price.ofNat 2).of_abs_le ?_, fun bad => ?_⟩
  · rw [abs_of_pos pos, show |(2 : K)| = 2 by norm_num]
    linarith
  · have z := ((Price.ofNat 2).mul_high bad).abs_lt_mon
    simp only [zero_add, mon_zero] at z
    linarith [le_abs_self (2*(a.lensAt c).tc.ratio)]

theorem unitPane (c : a.Cell) : 0 < a.paneUnit c :=
  mul_pos (mul_pos (h.ratioPane c).1 h.ready.regular.pocketUnit_pos)
    (sq_pos_of_ne_zero h.tariff.dilation.ne_zero)

theorem unitPrice (c : a.Cell) : Price (2*b.d - 2*b.w) (a.paneUnit c) :=
  (((h.ratioPane c).2.price.mul h.tariff.unit_price).mul
    (h.tariff.dilation.pow 2).price).mono (by push_cast; rarith)

theorem unitLow (c : a.Cell) : Low (2*b.d + 2*b.w) (a.paneUnit c) :=
  (((h.ratioPane c).2.low.mul h.tariff.unit_low).mul
    (h.tariff.dilation.pow 2).low).mono (by push_cast; rarith)

theorem unitLifts : Lifts a.paneUnit := (h.view.ratio.mul (.const _)).mul (.const _)

/-! ## Chain rule -/

omit h [Request] [Design] [Forecast] [FrameTheory] in
theorem discPatch (hp : p ∈ Glass.patch) : disc 0 p ⊆ Glass.patch := by
  intro q hq
  rw [← sub_add_cancel q p]
  exact ⟨((mem_disc.mp hq).apply 2).price.add hp.1, ((mem_disc.mp hq).apply 3).price.add hp.2⟩

theorem win_eq (c : a.Cell) : a.window c = Glass.window b.d (a.lensAt c).y :=
  by rw [h.y_eq]

theorem back_patch (hp : p ∈ a.window c) : (a.lensAt c).back p ∈ Glass.patch :=
  (h.lit c).into_back (h.win_eq c ▸ hp)

theorem back_right (hp : p ∈ a.window c) : (a.lensAt c).port ((a.lensAt c).back p) = p :=
  (h.lit c).right (h.win_eq c ▸ hp)

theorem paneBand (hp : p ∈ a.window c) : p ∈ b.ann.pocketBand :=
  (h.lit c).band (h.win_eq c ▸ hp)

theorem portHolAt (c : a.Cell) (hp : p ∈ Glass.patch) : HolAt (a.lensAt c).port p :=
  ⟨_, (h.lit c).hol.mono (discPatch hp)⟩

theorem paneChain [ArcTheory] (hp : p ∈ a.window c) :
    a.paneJac c p =
      T.Glide.jac b.ann.pocketChart p * T.Glide.jac (a.lensAt c).port ((a.lensAt c).back p) := by
  rw [paneJac, jac_comp _ (h.portHolAt c (h.back_patch hp)), h.back_right hp]
  rw [h.back_right hp]
  exact Pocket.chart_hol h.ready.regular (h.paneBand hp)

theorem paneMetric [ArcTheory] [PocketTheory] (hp : p ∈ a.window c) :
    (a.lensAt c).metric b.ann a.lamp ((a.lensAt c).back p) =
      (a.paneUnit c ^ 2)⁻¹ •
        ((a.paneJac c p)ᵀ * b.ann.gCart (b.ann.pocketChart p) * a.paneJac c p) := by
  rw [Glass.metric, T.Glide.pull, h.back_right hp,
    PocketTheory.pocket_pull h.ready.regular (h.paneBand hp), T.Glide.pull, h.paneChain hp,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_inv, ← mul_pow, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc, paneUnit, Glass.unit, Touch.Chart.scale, mul_right_comm]

/-! ## Tangential translation -/

section
omit h [Request] [Design] [Forecast] [FrameTheory]

theorem slidePatch (hp : p ∈ Glass.patch) (t z : K) : slide t z p ∈ Glass.patch := by
  simpa only [slide, Glass.patch, Set.mem_ofPred_eq, Pi.add_apply, Matrix.cons_val, add_zero]
    using hp

theorem holSlide (t z : K) : HolAt (slide t z) p := .add .id (.const _)

theorem jacSlide (t z : K) (p : KV 4) : T.Glide.jac (slide t z) p = 1 :=
  jac_eq_of_hasDifZ fun v => by
    rw [Matrix.one_mulVec]
    nth_rw 2 [← add_zero v]
    exact HasDifZ.id.add (.const _)

end

variable [ArcTheory]

theorem portSlide (c : a.Cell) (hp : p ∈ Glass.patch) (t z : K) :
    T.Glide.jac (a.lensAt c).port (slide t z p) = T.Glide.jac (a.lensAt c).port p := by
  let g := a.lensAt c
  have eq : g.port ∘ slide t z = slide (g.stepT a.lamp t z) (g.stepZ a.lamp t z) ∘ g.port :=
    funext fun q => (h.lit c).slide_eq q t z
  have E := congrArg (T.Glide.jac · p) eq
  dsimp only [g] at E
  rwa [jac_comp (h.portHolAt c (slidePatch hp t z)) (holSlide t z),
    jac_comp (holSlide ..) (h.portHolAt c hp), jacSlide, jacSlide, mul_one, one_mul] at E

theorem costPort (c : a.Cell) (hp : p ∈ Glass.patch) :
    Price (0.9*b.d) (T.Glide.jac (a.lensAt c).port p) := by
  let q := slide (-p 0) (-p 1) p
  have hq := slidePatch hp (-p 0) (-p 1)
  have pq : Price 0 q := price_pi_iff.mpr fun i => by
    fin_cases i
    · change Price 0 (p 0 + -p 0)
      simp
    · change Price 0 (p 1 + -p 1)
      simp
    · exact hq.1
    · exact hq.2
  rw [← h.portSlide c hp (-p 0) (-p 1)]
  refine price_matrix_iff.mpr fun i j => ?_
  let o := Glass.center (a.lensAt c).y i
  let v : KV 4 := Pi.single j 1
  have pv : Price 0 v := price_pi_iff.mpr fun k => by
    obtain rfl | hne := eq_or_ne k j
    · simpa [v] using (Price.one : Price 0 (1 : K))
    · simp [v, hne]
  have z := ((((h.lit c).hol.mono (discPatch hq)).apply i).sub (.const o)).price_difZ_disc
    (fun r hr => ((h.lit c).drift
      (by rw [← sub_add_cancel r q]; exact (mem_disc.mp hr).price.add pq)).apply i)
    mem_disc_self pv
  rw [((((h.portHolAt c hq).apply i).hasDifZ v).sub (.const o)).difZ,
    sub_zero, add_zero, sub_zero] at z
  exact z

theorem costPane (hp : p ∈ a.window c) :
    Price (-b.d) (a.paneJac c p) := by
  rw [h.paneChain hp]
  have pj : Price (0 + -(2*b.w)) (T.Glide.jac b.ann.pocketChart p) :=
    price_matrix_iff.mpr fun i j =>
      ((Price.ofNat 2).mul h.tariff.unit_price).of_abs_le
        ((h.ready.regular.pocket_jac (h.paneBand hp) i j).trans (le_abs_self _))
  exact (pj.matMul (h.costPort c (h.back_patch hp))).mono
    (by linarith only [h.clear.small, h.tariff.d])

omit [ArcTheory] in
theorem backSlide (hp : p ∈ a.window c) (t z : K) :
    ∃ t' z', (a.lensAt c).back (slide t z p) = slide t' z' ((a.lensAt c).back p) := by
  let g := a.lensAt c
  have hA := (h.tariff.A c).ne_zero
  have hC := (h.tariff.C c).ne_zero
  have hτ := h.clear.pos.ne'
  let z' := (z - g.B * (t/g.A)) / (g.C * a.lamp.τ^10)
  let t' := (t/g.A + a.lamp.τ^12 * z') / a.lamp.τ^15
  refine ⟨t', z', ?_⟩
  have e : a.lamp.τ^15*t' - a.lamp.τ^12*z' = t/(a.lensAt c).A := by
    rw [show a.lamp.τ^15*t' = _ from mul_div_cancel₀ _ (pow_ne_zero _ hτ), add_sub_cancel_right]
  have e' : (a.lensAt c).C * a.lamp.τ^10*z' =
      z - (a.lensAt c).B * (t/(a.lensAt c).A) :=
    mul_div_cancel₀ _ (mul_ne_zero hC (pow_ne_zero _ hτ))
  have l := (h.lit c).left (slidePatch (h.back_patch hp) t' z')
  rwa [(h.lit c).slide_eq, h.back_right hp, Glass.stepT, Glass.stepZ,
    e, e', add_sub_cancel, mul_div_cancel₀ _ hA] at l

open Filter Geo

theorem paneSlide (hp : p ∈ a.window c) (t z : K) :
    a.paneJac c (slide t z p) = AxK.rotM (z*b.ann.pocketUnit/3) * a.paneJac c p := by
  have hp' : slide t z p ∈ a.window c := by
    simpa only [window, Glass.window, Set.mem_ofPred_eq, slide, Pi.add_apply, Matrix.cons_val,
      add_zero] using hp
  obtain ⟨t', z', e⟩ := h.backSlide hp t z
  let w := wheel b.ann t z
  let rot := fun x => w.a + w.m *ᵥ x
  have r := h.ready.regular
  have f : b.ann.pocketChart ∘ slide t z =ᶠ[nhdsZ p] rot ∘ b.ann.pocketChart :=
    (mem_nhdsZ.mpr (Pocket.pocketBand_near (h.paneBand hp))).mono fun _ hx =>
      (Spring.slide_chart r hx t z).trans (add_comm ..)
  have j := jac_congr f
  have hol : HolAt rot (b.ann.pocketChart p) :=
    .add (.const _) (HolAt.id.linear (Matrix.toLin' w.m))
  rw [jac_comp (Pocket.chart_hol r (h.paneBand hp')) (holSlide t z), jacSlide, mul_one,
    jac_comp hol (Pocket.chart_hol r (h.paneBand hp)), jac_affine] at j
  rw [h.paneChain hp', h.paneChain hp, e, h.portSlide c (h.back_patch hp), j,
    ← Spring.wheel_m t, mul_assoc]

/-! ## Determinant -/

section
omit h [Request] [Design] [Forecast] [FrameTheory]

omit [ArcTheory] in
theorem detPlane : (Glass.plane : KMat 4 4).det = -1 := by
  let m : KMat 4 4 := Glass.plane
  rw [Matrix.det_succ_row_zero m, Fin.sum_univ_four]
  rw [show m 0 0 = 0 from rfl, show m 0 1 = 0 from rfl, show m 0 2 = 0 from rfl,
    show m 0 3 = -1 from rfl]
  simp only [mul_zero, zero_mul, zero_add]
  rw [Matrix.det_fin_three]
  change (-1)^3 * -1 * _ = (-1 : K)
  simp [m, Glass.plane, Fin.succAbove]
  norm_num

theorem detFlat {m : KMat 4 4} (e : High 0 (m - Glass.plane)) : ExactPrice 0 m.det := by
  have pd : ∀ g : KMat 4 4, g ∈ disc 0 Glass.plane → Price 0 g.det := by
    intro g hg
    have pg : Price 0 g := by
      rw [← sub_add_cancel g Glass.plane]
      refine (mem_disc.mp hg).price.add (price_matrix_iff.mpr fun i j => ?_)
      fin_cases i <;> fin_cases j <;> first | exact .zero | exact .one | exact Price.one.neg
    simpa only [mul_zero] using pg.detZ
  refine ⟨pd m e, ?_⟩
  have z := Hol.id.detZ.high_sub_disc pd mem_disc_self e e.sub_symm
  rw [add_zero, sub_zero, detPlane] at z
  simpa only [sub_sub_cancel] using ExactPrice.one.neg.low.sub z

end

theorem detPane [PocketTheory] (hp : p ∈ a.window c) :
    Price (8*b.d - 100*b.w) (a.paneJac c p).det ∧ Low (8*b.d + 100*b.w) (a.paneJac c p).det := by
  let g := b.ann.gCart (b.ann.pocketChart p)
  let m := (a.lensAt c).metric b.ann a.lamp ((a.lensAt c).back p)
  have pm : ExactPrice 0 m.det :=
    detFlat (((h.lit c).flat (h.back_patch hp)).high (by linarith only [h.tariff.d]))
  have r := h.ready.regular
  have tube : b.ann.pocketChart p ∈ b.ann.tube :=
    r.toCharted.into (show b.ann.pocket p ∈ b.ann.band from h.paneBand hp)
  have ng : g.det ≠ 0 := (r.cart_det tube).ne
  have pg : Price (4*(-b.w)) g.det⁻¹ := by
    have z := (r.cart_inv_reg.val _ tube _ mem_disc_self).detZ
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin] at z
    push_cast at z
    exact z
  have lg : Low (-(4*(-b.w))) g.det⁻¹ := by
    have z := (r.cart_reg.val _ tube _ mem_disc_self).detZ.inv ng
    rw [Fintype.card_fin] at z
    push_cast at z
    exact z
  have E : (a.paneJac c p).det ^ 2 = a.paneUnit c ^ 8 * g.det⁻¹ * m.det := by
    have nz := (h.unitPane c).ne'
    dsimp only [g, m] at *
    rw [h.paneMetric hp, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, Fintype.card_fin]
    field_simp
  have hw := h.tariff.w
  constructor
  · have z := (((h.unitPrice c).pow 8).mul pg).mul pm.price
    rw [← E] at z
    rw [← price_abs_iff, ← K.sqrt_sq_eq_abs]
    exact z.sqrt.mono (by push_cast; rarith [hw])
  · have z := (((h.unitLow c).pow 8).mul lg).mul pm.low
    rw [← E] at z
    rw [← low_abs_iff, ← K.sqrt_sq_eq_abs]
    exact (z.sqrt (sq_nonneg _)).mono (by push_cast; rarith [hw])

/-! ## Width on full window -/

def broad (b : Book) : Fin 4 → ℝ := ![3*b.w, 3*b.w, 2*b.d, b.d]

omit [ArcTheory] in
theorem broadLower (i : Fin 4) : 3*b.w ≤ broad b i := by
  have e : 3*b.w ≤ b.d := by linarith only [h.clear.small, h.tariff.d]
  fin_cases i
  · exact le_rfl
  · exact le_rfl
  · exact e.trans (by show b.d ≤ 2*b.d; rarith [h.tariff.d])
  · exact e

omit h [FrameTheory] [ArcTheory] in
theorem broadWindow (hp : p ∈ a.window c) : box (broad b) p ⊆ a.window c := by
  intro q hq
  refine ⟨?_, ?_⟩
  · rw [← sub_add_cancel (q 2) (p 2)]
    exact ((mem_box.mp hq) 2).price.add hp.1
  · rw [← sub_add_sub_cancel (q 3) (p 3)]
    exact ((mem_box.mp hq) 3).price.add hp.2

variable [TransferTheory] [FilterTheory]

theorem chartJac :
    Adapted (3*b.w) {p | ∃ c, p ∈ a.window c} (T.Glide.jac b.ann.pocketChart) := by
  have g := (Spring.chart h.ready.regular).toAdapted
  refine (g.restrict ?_).jac ⟨2*b.d, ?_⟩
  · rintro p ⟨c, hp⟩
    exact h.paneBand hp
  · rintro p ⟨c, hp⟩ q hq
    refine ⟨c, broadWindow hp (mem_box.mpr fun i => ((mem_disc.mp hq).apply i).mono ?_)⟩
    have e : 3*b.w ≤ 2*b.d := by linarith only [h.clear.small, h.tariff.d]
    fin_cases i
    · exact e
    · exact e
    · exact le_rfl
    · show b.d ≤ _
      rarith [h.tariff.d]

theorem paneLifts : LiftsOn (Function.uncurry a.paneJac) {z | z.2 ∈ a.window z.1} := by
  let U := {z : a.Cell × KV 4 | z.2 ∈ a.window z.1}
  have l : LiftsOn
      (fun z => T.Glide.jac (a.lensAt z.1).port ((a.lensAt z.1).back z.2)) U := by
    refine .matrix fun i j => ?_
    refine LiftsOn.difZ_family (A := KV 4) (B := K) (P := a.Cell × KV 4) (r := 0) (U := U)
      (a := fun z => (a.lensAt z.1).back z.2) (v := fun _ => Pi.single j 1)
      (f := fun z q => (a.lensAt z.1).port q i) ?_ ?_ h.view.back (.const _)
    · exact (h.view.port.apply i).comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
        fun _ hz => ⟨trivial, discPatch (h.back_patch hz.1) hz.2⟩
    · exact fun z hz => ((h.lit z.1).hol.mono (discPatch (h.back_patch hz))).apply i
  exact ((h.chartJac.lifts.comp LiftsOn.id.snd (fun z hz => ⟨z.1, hz⟩)).matMul l).congr
    fun z hz => (h.paneChain hz).symm

theorem paneHol (hp : p ∈ a.window c) : Hol (a.paneJac c) (box (broad b) p) := by
  have hg : Hol (T.Glide.jac (a.lensAt c).port) Glass.patch :=
    fun _ he hm => arc_matrix_iff.mpr fun i j =>
      ((h.lit c).hol.apply i).hol_difZ_const ⟨_, fun _ => discPatch⟩ _ he hm
  have hr : Hol (a.lensAt c).back (a.window c) := by
    rw [h.win_eq]
    exact (h.lit c).hol_back
  have hpj := h.chartJac.hol p ⟨c, hp⟩
  refine (((hpj.mono ?_).mul ((hg.comp hr (fun _ => h.back_patch)).mono
    (broadWindow hp)))).congr fun q hq => (h.paneChain (broadWindow hp hq)).symm
  exact fun q hq => mem_disc.mpr (high_pi_iff.mpr fun i => (hq i).mono (h.broadLower i))

/-! ## Invertibility on the target width

Use determinant variation on a slightly broader box.
-/

variable [PocketTheory]

theorem paneAt (hp : p ∈ a.window c) : PaneAt a c p := by
  obtain ⟨pd, ld⟩ := h.detPane hp
  have hw := h.tariff.w
  have narrow (i) : broad b i + 500*b.w ≤ paneWidth b i := by
    fin_cases i <;> simp [broad, paneWidth] <;> rarith [hw]
  let target := box (paneWidth b) p
  let d := fun q => (a.paneJac c q).det
  have sub : target ⊆ box (broad b) p := fun q hq => mem_box.mpr fun i =>
    (hq i).mono (by rarith [narrow i, hw])
  have hm := h.paneHol hp
  have hd : Hol d target := (hm.mono sub).detZ
  let val := 8*b.d + 100*b.w
  have diff : ∀ q ∈ target, High val (d q - d p) := fun q hq =>
    (hm.detZ.price_sub_box (fun _ hz => (h.detPane (broadWindow hp hz)).1)
      (sub hq) mem_box_self (fun i => (hq i).price.mono (narrow i))).high
        (by dsimp only [val]; rarith [hw])
  have hinv : Hol (fun q => (d q)⁻¹) target := by
    intro x hx ht
    have z := ht zero_mem_delta
    have arc := hd.arc hx ht
    exact arc.inv_of_price_sub
      (fun _ hy => ((diff _ (ht hy)).sub_trans (diff _ z).sub_symm).price)
      (h.detPane (broadWindow hp (sub z))).2
  obtain ⟨ha, hi⟩ : Hol (fun q => |d q|) target ∧ Hol (fun q => |d q|⁻¹) target := by
    change Low val (d p) at ld
    rcases lt_or_gt_of_ne ld.ne_zero with neg|pos
    · have eq q (hq : q ∈ target) : |d q| = -d q := by
        have e := (diff q hq).abs_lt ld
        rw [abs_of_neg neg] at e
        exact abs_of_neg (by linarith only [(abs_lt.mp e).2])
      exact ⟨hd.neg.congr fun _ hq => (eq _ hq).symm,
        hinv.neg.congr fun q hq => by rw [eq _ hq, inv_neg]⟩
    · have eq q (hq : q ∈ target) : |d q| = d q := by
        have e := (diff q hq).abs_lt ld
        rw [abs_of_pos pos] at e
        exact abs_of_pos (by linarith only [(abs_lt.mp e).1])
      exact ⟨hd.congr fun _ hq => (eq _ hq).symm,
        hinv.congr fun q hq => by rw [eq _ hq]⟩
  refine ⟨h.paneChain hp, h.paneMetric hp, h.paneSlide hp, ld.ne_zero, pd, ld,
    h.costPane hp, ((h.costPane hp).matrix_invZ ld).mono ?_,
    hm.mono sub, (hm.mono sub).matrix_inv_of_holZ hinv, ha, hi⟩
  rw [Fintype.card_fin]
  push_cast
  linarith only [h.clear.small, h.tariff.d]

end Atlas.Record

omit [Zoom] in
public theorem providePane [ArcTheory] [TransferTheory] [FilterTheory] [PocketTheory] :
    PaneTheory where
  pane g := ⟨fun hp => g.paneAt hp, g.paneLifts, g.unitPane, g.unitPrice, g.unitLow, g.unitLifts⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.providePane

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
