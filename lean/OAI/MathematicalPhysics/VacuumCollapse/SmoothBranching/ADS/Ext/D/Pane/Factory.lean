module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# From Penrose plates to calibrated windows
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc T.Glide E.Place Axis Raw
open E.Elastic.Taylor.Oven (Bench)
open scoped Matrix

variable [Zoom]

namespace Plate
open scoped ZoomCalc.FPrice
namespace Ink

variable {P : Plate} {z z' : KV 4} {r : ℝ}

/-! ## Patch -/

lemma zero : (0 : KV 4) ∈ Glass.patch := ⟨Price.zero, Price.zero⟩

lemma patch (hz : z ∈ Glass.patch) : disc 0 z ⊆ Glass.patch := by
  intro y hy
  obtain ⟨a,b⟩ := hz
  have d : Price 0 (y-z) := (show High _ _ from hy).price
  rw [← sub_add_cancel y z]
  exact ⟨(d 2).add a, (d 3).add b⟩

lemma slide_patch (hz : z ∈ Glass.patch) (u v) : slide u v z ∈ Glass.patch := by
  change Price 0 (z 2 + 0) ∧ Price 0 (z 3 + 0)
  rw [add_zero, add_zero]; exact hz

lemma ranges (h : P.Ink) : 0 ≤ P.w ∧ 10^8 * P.w < P.d :=
  ⟨h.lamp.nonneg,h.lamp.small⟩

lemma d (h : P.Ink) : 0 < P.d := by price [h.ranges]

lemma planar (h : P.Ink) (hz : z ∈ Glass.patch) : Planar (P.M z) :=
  ⟨(h.lit.flat hz).high (by price [h.d])⟩

lemma band (h : P.Ink) (hz : z ∈ Glass.patch) : P.g.port z ∈ P.a.pocketBand :=
  h.lit.band (h.lit.into hz)

lemma glide (h : P.Ink) (hz : z ∈ Glass.patch) : P.a.pocket (P.g.port z) ∈ P.a.band :=
  h.band hz

lemma into (h : P.Ink) : Set.MapsTo P.chart Glass.patch P.a.tube :=
  fun _ hz => h.regular.toCharted.into (h.glide hz)

lemma pocketunit (h : P.Ink) :
    Price (-2*P.w) P.a.pocketUnit ∧ Low (2*P.w) P.a.pocketUnit := by
  unfold Spine.pocketUnit
  have L := h.regular.len
  have a := h.regular.a
  zprice [L.pos,L.val,L.inv,a.pos,a.val,a.inv]

lemma units (h : P.Ink) :
    0 < P.unit ∧ Price (1.9*P.d) P.unit ∧ Low (2.1*P.d) P.unit := by
  have b := abs_le.mp h.lit.fair.ratio
  have lo : (1/2:K) ≤ P.g.tc.ratio := by linarith only [b.1]
  have up : P.g.tc.ratio ≤ 2 := by linarith only [b.2]
  have r : 0 < P.g.tc.ratio := (by norm_num : (0:K) < 1/2).trans_le lo
  have v : ExactPrice 0 P.g.tc.ratio := by zprice +sign [lo, up]
  unfold unit Glass.unit Lamp.D E.Touch.Chart.scale
  refine ⟨mul_pos (mul_pos r h.regular.pocketUnit_pos) (pow_pos (pow_pos h.lamp.pos _) _), ?_⟩
  zprice [v, h.pocketunit, h.lamp.price, h.ranges]

lemma pocket_hol (a : Ann K) {D} : Hol a.pocket D := by
  intro f g _ i
  unfold Ann.pocket Ann.atDepth
  simp only [div_eq_mul_inv]
  fin_cases i
  · exact ((g.apply 0).mul (.const _)).mul (.const _)
  · exact ((g.apply 1).mul (.const _)).mul (.const _)
  · exact .add (.const _) ((g.apply 2).mul (.const _))
  · exact (g.apply 3).mul (.const _)

lemma chart_lifts (h : P.Ink) : LiftsOn P.chart Glass.patch := by
  have p : LiftsOn (P.a.pocket ∘ P.g.port) Glass.patch := by
    have g := h.lifts
    refine .pi fun i => ?_
    simp only [Function.comp_apply, Ann.pocket, Ann.atDepth, div_eq_mul_inv]
    fin_cases i
    · exact ((g.apply 0).mul (.const _)).mul (.const _)
    · exact ((g.apply 1).mul (.const _)).mul (.const _)
    · exact .add (.const _) ((g.apply 2).mul (.const _))
    · exact (g.apply 3).mul (.const _)
  exact h.regular.chart_reg.lifts.comp p fun _ => h.glide

lemma pocket_price (h : P.Ink) (e : Price r (z'-z)) :
    Price (r-2*P.w) (P.a.pocket z' - P.a.pocket z) := by
  have c : Price (-2*P.w) P.a.pocketUnit := h.pocketunit.1
  have red : Price 0 P.a.red := by rw [h.regular.red]; zprice []
  have a : Price (-P.w) P.a.a⁻¹ := h.regular.a.inv
  have w := h.ranges.1
  have sub (i) : Price r (z' i - z i) := e i
  intro i
  fin_cases i <;>
    simp [Ann.pocket, Ann.atDepth, div_eq_mul_inv, ← sub_mul] <;>
    fprice [sub, c, red, a] with [w]

lemma slide_chart (h : P.Ink) (hz : z ∈ Glass.patch) (u v) :
    P.chart (slide u v z) =
      AxK.shiftT (P.time u v) (AxK.rot (P.angle u v) (P.chart z)) := by
  simp only [chart, Ann.pocketChart, Function.comp_apply]
  rw [h.lit.slide_eq, ← h.regular.chart_slide (h.glide hz)]
  congr 1
  funext i; fin_cases i <;> simp [Ann.pocket, slide, angle, time, add_mul, add_div]

variable [ArcTheory]

lemma port_price (h : P.Ink) (hz : z ∈ Glass.patch) (hz' : z' ∈ disc 0 z)
    (e : Price r (z'-z)) :
    Price (r + 0.99*P.d) (P.g.port z' - P.g.port z) := by
  -- Translate both points to the bounded-fiber region, to
  -- exploit the chart's wide bound.
  let s := slide (-(z 0)) (-(z 1))
  have p : Price 0 (s z) := by
    intro i
    fin_cases i
    · change Price _ (z 0 + -(z 0)); rw [add_neg_cancel]; exact .zero
    · change Price _ (z 1 + -(z 1)); rw [add_neg_cancel]; exact .zero
    · change Price _ (z 2 + 0); rw [add_zero]; exact hz.1
    · change Price _ (z 3 + 0); rw [add_zero]; exact hz.2
  have eq : s z' - s z = z'-z := add_sub_add_right_eq_sub _ _ _
  have p' : Price 0 (s z') := by zprice [eq, hz', p]
  have mem (y : KV 4) (hy : Price 0 y) : y ∈ disc (-0.8 * P.d) 0 := by zprice [hy, h.d]
  have b := (h.lit.wide.sub (.const _)).price_sub_disc (fun _ hx => h.lit.wide_val hx)
    (mem _ p') (mem _ p) (show Price r (s z' - s z) from eq ▸ e)
  rw [sub_sub_sub_cancel_right] at b
  unfold s at b
  rw [h.lit.slide_eq, h.lit.slide_eq, slide, slide, add_sub_add_right_eq_sub] at b
  exact b.mono (by price [])

lemma map_pocket (h : P.Ink) (hz : z ∈ Glass.patch) :
    Set.MapsTo (P.a.pocket ∘ P.g.port) (disc 0 z) (disc P.w (P.a.pocket (P.g.port z))) :=
  fun _ hx => (h.pocket_price (h.port_price hz hx (High.price hx))).high (by price [h.ranges])

lemma adapted (h : P.Ink) : Adapted 0 Glass.patch P.chart :=
  ⟨h.chart_lifts, fun _ hz =>
    (h.regular.chart_reg.hol _ (h.glide hz)).comp
      ((pocket_hol P.a).comp (h.lit.hol.mono (patch hz)) (Set.mapsTo_univ _ _))
      (h.map_pocket hz)⟩

lemma lip (h : P.Ink) (hz : z ∈ Glass.patch) (hz' : z' ∈ disc 0 z)
    (e : Price r (z'-z)) :
    Price (r + 0.9*P.d) (P.chart z' - P.chart z) :=
  (h.regular.chart_reg.price_diff_disc (h.glide hz) (h.map_pocket hz hz') mem_disc_self
    (h.pocket_price (h.port_price hz hz' e))).mono (by price [h.ranges])

lemma jac_price (h : P.Ink) (hz : z ∈ Glass.patch) :
    Price (0.9*P.d) (P.jac z) := by
  intro i j
  have g := (h.adapted.hol _ hz).apply i
  have p : Price 0 (Pi.single j 1 : KV 4) := by intro k; rw [Pi.single_apply]; split <;> fprice
  have b := (g.sub (.const _)).price_difZ_disc
    (fun _ hx => (h.lip hz hx (High.price hx)).apply i) mem_disc_self p
  rw [zero_add, add_zero, sub_zero, (g.at_disc mem_disc_self).difZ_sub (.const _), difZ_const,
      sub_zero] at b
  exact b

local notation "J" => T.Glide.jac

omit [ArcTheory] in
lemma affine (a θ : K) (x) :
    AxK.shiftT a (AxK.rot θ x) = Pi.single 0 a + AxK.rotM θ *ᵥ x := by
  funext i
  fin_cases i <;>
    simp [AxK.shiftT, AxK.rot, AxK.rotM, ktx, ksp, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, sub_eq_add_neg, add_comm] <;> rfl

lemma jac_slide (h : P.Ink) (hz : z ∈ Glass.patch) (u v) :
    P.jac (slide u v z) = AxK.rotM (P.angle u v) * P.jac z := by
  let A := AxK.rotM (P.angle u v)
  let f := fun x => Pi.single 0 (P.time u v) + A *ᵥ x
  have e : J (P.chart ∘ slide u v) z = J (f ∘ P.chart) z :=
    jac_congr ⟨0, fun _ hx => (h.slide_chart (patch hz hx) u v).trans (affine ..)⟩
  have s : HolAt (slide u v) z := HolAt.id.add (.const _)
  have js : J (slide u v) z = 1 := by
    apply jac_eq_of_hasDifZ
    intro x
    rw [Matrix.one_mulVec]
    nth_rw 2 [← add_zero x]
    exact HasDifZ.id.add (.const _)
  have hf : HolAt f (P.chart z) :=
    .add (.const _) (HolAt.id.linear (Matrix.toLin' A))
  rw [jac_comp (h.adapted.atZ (slide_patch hz u v)) s, js, mul_one,
    jac_comp hf (h.adapted.atZ hz)] at e
  dsimp [f] at e
  rw [jac_affine] at e
  exact e

lemma cart_metric (h : P.Ink) : Adapted 0 Glass.patch (fun z => P.a.gCart (P.chart z)) :=
  h.regular.cart_reg.toAdapted.comp_of_disc h.adapted h.into
    fun _ hx _ hy => (h.lip hx hy (High.price hy)).high (by price [h.ranges])

variable [PocketTheory]

local notation "Pull" => T.Glide.pull

lemma ae (h : P.Ink) (hz : z ∈ Glass.patch) :
    P.M z = (P.unit ^ 2)⁻¹ • Pull P.a.gCart P.chart z := by
  have port : HolAt P.g.port z := ⟨0,h.lit.hol.mono (patch hz)⟩
  have pocket : HolAt P.a.pocketChart (P.g.port z) :=
    ((h.regular.chart_reg.toAdapted.atZ (h.glide hz))).comp ⟨0,pocket_hol _⟩
  rw [chart, pull_comp _ pocket port]
  unfold M Glass.metric
  rw [T.Glide.pull, h.regular.pocket_pull (h.band hz),
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have u : P.unit = (P.g.tc.ratio * P.l.D^2) * P.a.pocketUnit := by
    rw [unit, Glass.unit, E.Touch.Chart.scale]; ring
  rw [u, mul_pow _ P.a.pocketUnit, ← mul_inv]
  rfl

lemma metric (h : P.Ink) (hz : z ∈ Glass.patch) :
    P.M z = (P.unit ^ 2)⁻¹ • ((P.jac z)ᵀ * P.a.gCart (P.chart z) * P.jac z) :=
  h.ae hz

lemma symm (h : P.Ink) (hz : z ∈ Glass.patch) : (P.M z).IsSymm := by
  unfold Matrix.IsSymm
  rw [h.metric hz, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (h.regular.cart_symm (h.into hz)).eq, mul_assoc]

lemma jac_ne (h : P.Ink) (hz : z ∈ Glass.patch) : (P.jac z).det ≠ 0 := by
  intro e
  apply (h.planar hz).det.ne_zero
  rw [h.metric hz, Matrix.det_smul, Matrix.det_mul, e, mul_zero, mul_zero]

lemma jac_inv (h : P.Ink) (hz : z ∈ Glass.patch) :
    (P.jac z)⁻¹ =
    (P.M z)⁻¹ * ((P.unit^2)⁻¹ • ((P.jac z)ᵀ * P.a.gCart (P.chart z))) := by
  apply Matrix.inv_eq_left_inv
  rw [mul_assoc, Matrix.smul_mul, ← h.metric hz,
    Matrix.nonsing_inv_mul _ (h.planar hz).det.ne_zero.isUnit]

lemma inv_price (h : P.Ink) (hz : z ∈ Glass.patch) :
    Price (-(100*P.d)) (P.jac z)⁻¹ := by
  rw [h.jac_inv hz]
  zprice [(h.planar hz).inv, h.units, h.jac_price hz,
    h.regular.cart_reg.val _ (h.into hz) _ mem_disc_self, h.ranges]

variable [TransferTheory] [FilterTheory]

omit [PocketTheory] in
lemma jac_reg (h : P.Ink) : Adapted 0 Glass.patch P.jac :=
  h.adapted.jac ⟨0,fun _ => patch⟩

lemma metric_reg (h : P.Ink) : Adapted 0 Glass.patch P.M :=
  ((Adapted.const ((P.unit^2)⁻¹)).smul
    ((h.jac_reg.transpose.mul h.cart_metric).mul h.jac_reg)).congr
    (fun _ hz _ hx => (h.metric (patch hz hx)).symm)

lemma inv_metric_reg (h : P.Ink) : Adapted 0 Glass.patch (fun z => (P.M z)⁻¹) := by
  have l := h.metric_reg.lifts
  exact ⟨⟨fun x => (l.model x)⁻¹,
      fun _ hx _ i => (l.models hx i).inv_mat (h.planar hx).det.ne_zero⟩,
    fun z hz => (h.metric_reg.hol z hz).matrix_invZ
      (fun _ hx => (h.planar (patch hz hx)).det)⟩

lemma jac_inv_reg (h : P.Ink) : Adapted 0 Glass.patch (fun z => (P.jac z)⁻¹) :=
  (h.inv_metric_reg.mul ((Adapted.const ((P.unit^2)⁻¹)).smul
    (h.jac_reg.transpose.mul h.cart_metric))).congr
    fun _ hz _ hx => (h.jac_inv (patch hz hx)).symm

variable [IntegrationTheory]

lemma sign_pos (h : P.Ink) (hz : z ∈ Glass.patch) :
    0 < P.sign * (P.jac z).det := by
  have line (t : K) (ht : t ∈ Set.uIcc 0 1) : t • z ∈ Glass.patch := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have p : Price 0 t := by zprice +sign [ht.1,ht.2]
    change Price 0 (t * z 2) ∧ Price 0 (t * z 3)
    zprice [p, hz.1, hz.2]
  have j : LiftsOn (fun t : K => P.jac (t • z)) (Set.uIcc 0 1) :=
    h.jac_reg.lifts.comp (LiftsOn.id.smul (.const _)) fun {_} => line _
  have l : LiftsOn (fun t : K => P.sign * (P.jac (t • z)).det) (Set.uIcc 0 1) :=
    (LiftsOn.const _).mul
      ⟨fun x => (j.model x).det, fun _ hx _ i => (j.models hx i).det⟩
  by_contra! b
  have a : 0 ≤ P.sign * (P.jac 0).det := by
    unfold sign; split
    · rw [one_mul]; exact le_of_lt (by assumption)
    · rw [neg_one_mul]; exact neg_nonneg.mpr (le_of_not_gt (by assumption))
  obtain ⟨t,ht,e⟩ := intermediate_valueZ l (y := 0) (by
      rw [zero_smul,one_smul]; exact Set.mem_uIcc.mpr (.inr ⟨b,a⟩))
  exact mul_ne_zero (by unfold sign; split <;> simp) (h.jac_ne (line t ht)) e

lemma vol (h : P.Ink) (hz : z ∈ Glass.patch) :
    P.vol z = P.sign * K.sqrt (-(P.M z).det) := by
  have s : P.sign^2 = 1 := by unfold sign; split <;> ring
  have n := neg_pos.mpr (h.regular.cart_det (h.into hz))
  have a : 0 < P.sign * P.vol z := by
    rw [Plate.vol, ← mul_assoc, mul_left_comm P.sign]
    exact mul_pos (mul_pos (inv_pos.mpr (pow_pos h.units.1 _)) (h.sign_pos hz))
      (K.sqrt_pos.mpr n)
  have e : (P.sign * P.vol z)^2 = -(P.M z).det := by
    rw [mul_pow, s, one_mul, Plate.vol, mul_pow, K.sq_sqrt n.le, h.metric hz,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [← e, K.sqrt_sq a.le, ← mul_assoc, ← pow_two, s, one_mul]

lemma vol_price (h : P.Ink) (hz : z ∈ Glass.patch) : ExactPrice 0 (P.vol z) := by
  rw [h.vol hz]
  have s : ExactPrice 0 P.sign := by unfold sign; split <;> zprice []
  have p := h.planar hz
  zprice +sign [p.det,p.neg,s]

lemma vol_lift (h : P.Ink) : LiftsOn P.vol Glass.patch := by
  have l := h.metric_reg.lifts
  have d : LiftsOn (fun z => (P.M z).det) Glass.patch :=
    ⟨fun x => (l.model x).det, fun _ hx _ i => (l.models hx i).det⟩
  exact ((LiftsOn.const _).mul d.neg.sqrt).congr fun _ hx => (h.vol hx).symm

lemma vol_hol [ElemTheory] (h : P.Ink) : Hol P.vol Glass.patch := by
  have m : Hol P.M Glass.patch := h.lit.hol_metric
  refine ((Hol.const P.sign).mul (show Hol (fun z => K.sqrt (-(P.M z).det)) _ from
    fun _ g hg => ?_)).congr fun _ hx => (h.vol hx).symm
  have b := (h.planar (hg zero_mem_delta)).det.neg
  exact (m g hg).detZ.neg.sqrt b.low fun _ ht =>
    (h.planar (hg ht)).det.price.neg.sub b.price

lemma law [ElemTheory] (h : P.Ink) : P.Law where
  into := h.into
  unit_pos := h.units.1
  unit := h.units.2.1
  unit_low := h.units.2.2
  chart := h.adapted
  lip := h.lip
  slide := h.slide_chart
  jac := h.jac_reg
  jac_slide := h.jac_slide
  inv_jac := h.jac_inv_reg
  price_jac := fun _ => h.jac_price
  price_inv_jac := fun _ => h.inv_price
  det := h.jac_ne
  lifts_M := h.metric_reg.lifts
  symm := h.symm
  det_M hz := (h.planar hz).neg
  metric := h.ae
  lifts_vol := h.vol_lift
  hol_vol := h.vol_hol
  price_vol := h.vol_price
  vol := h.vol

end Ink

variable {P : Plate} {s : Scene} {z : KV 4}

/-! ## The scene -/

/-- Information to retain from the plate analysis and the user's hypotheses. -/
structure Play (P : Plate) (s : Scene) : Prop where
  ink : P.Ink
  law : P.Law
  metric : Adapted 0 Glass.patch P.M
  inv : Adapted 0 Glass.patch (fun z => (P.M z)⁻¹)
  ready : P.Ready s

lemma ad_cm {f} (g : Adapted 0 Glass.patch f) :
    Adapted 0 Glass.patch (fun z => cm (f z)) :=
  .matrix fun i j => ⟨(g.lifts.entry i j).ofK, fun _ hx _ a b =>
    ((g.entry i j).hol _ hx a b).ofK⟩

local notation "W" => P.window s
local notation "B" => P.bench s

lemma wjac (z) : (W).jac z = cm (P.jac z) := rfl

namespace Play

lemma wmetric (h : Play P s) (hz : z ∈ Glass.patch) :
    (W).metric P.cart z = cm (P.M z) := by
  rw [Window.metric, wjac, h.law.metric hz, cm_smul, T.Glide.pull, cm_mul, cm_mul]
  rfl

lemma wvolume (h : Play P s) (hz : z ∈ Glass.patch) :
    (W).volume P.cart z = ↑(P.vol z) := by
  rw [Window.volume, wjac, cm_det, show (W).chart = P.chart from rfl,
    Raw.vol, cart, cm_det, ← KC.ofK_neg,
    KC.sqrt_ofK (neg_pos.mpr (h.ink.regular.cart_det (h.law.into hz))), vol]
  change (((P.unit^2)⁻¹ : K) : KC)^2 * _ * _ = _
  rw [← KC.ofK_pow, inv_pow, ← pow_mul, ← KC.ofK_mul, ← KC.ofK_mul]

lemma fluid (h : Play P s) {A R : Type} [Reps A R] [Arcs A] {f : KV 4 → A}
    (g : Adapted 0 Glass.patch f) : (W).Fluid f :=
  ⟨fun z hz => (g.hol z (h.ready.sub hz)).mono (disc_anti h.ready.rate),
    g.lifts.mono h.ready.sub⟩

lemma wdet (h : Play P s) (hz : z ∈ Glass.patch) : ((W).jac z).det ≠ 0 := by
  rw [wjac, cm_det]
  simpa using h.law.det hz

lemma wji (h : Play P s) (hz : z ∈ Glass.patch) :
    ((W).jac z)⁻¹ = cm (P.jac z)⁻¹ := by
  rw [wjac, cm_inverse (h.law.det hz)]

lemma scale (h : Play P s) :
    Price (-5*P.d) (W).scale ∧ Low 0 (W).scale := by
  change _ ∧ Low 0 (((P.unit^2)⁻¹ : K) : KC)
  unfold window; dsimp only
  zprice [h.law.unit, h.law.unit_low, h.ink.d]

lemma bounds (h : Play P s) {c} (hs : s.speed ≤ c) (hc : 100*P.d ≤ c) : (W).Bounds c where
  speed := hs
  scale := h.scale.1.mono (by price [hc,h.ink.d])
  scale_inv := h.scale.2.inv.mono (by price [hc,h.ink.d])
  e _ _ := (Price.phase _).mono (by price [hc,h.ink.d])
  e_inv _ _ := (ExactPrice.phase _).low.inv.mono (by price [hc,h.ink.d])
  jac _ hz := (price_cm (h.law.price_jac _ (h.ready.sub hz))).mono (by price [hc,h.ink.d])
  jac_inv _ hz := by
    dsimp only
    rw [h.wji (h.ready.sub hz)]
    exact (price_cm (h.law.price_inv_jac _ (h.ready.sub hz))).mono (by price [hc])

lemma target (h : Play P s) : 0 < (W).target := by
  have a : 0 < (W).slack := mul_pos (by norm_num) h.ready.fee
  have p := h.ready.speed
  rw [Window.target]
  change 0 < if s.sec then s.speed + _ else _
  split
  · rename_i e; rw [ite_eq_left e] at p
    price [p, a, h.ready.rate]
  · exact a

lemma bq (h : Play P s) (sec : s.sec = true) (hz : z ∈ Glass.patch) :
    (B z).q = s.k z := by
  change (s.k z 0)⁻¹ • s.k z = _
  rw [(h.ready.secular sec z hz).2.1, inv_one, one_smul]

lemma straight (h : Play P s) (sec : s.sec = true) (hz : z ∈ Glass.patch) :
    Straight (B z) where
  symm := h.law.symm hz
  flat := (h.ink.planar hz).close
  ne := ((h.ready.secular sec z hz).2.1.symm ▸ one_ne_zero : s.k z 0 ≠ 0)
  q := h.bq sec hz ▸ (h.ready.secular sec z hz).1
  sq := by rw [h.bq sec hz]; exact (h.ready.secular sec z hz).2.2.high h.target

lemma ak (h : Play P s) : Adapted 0 Glass.patch (W).p :=
  .pi fun i =>
    ⟨(h.ready.k.lifts.apply i).ofK,
      fun _ hx _ a b => ((h.ready.k.hol _ hx a b).apply i).ofK⟩

lemma vir (nv : s.sec = false) (z) :
    (W).m z = cm (P.M z) ∧ (W).u z = cm (P.M z)⁻¹ ∧
    (W).v z = cv (s.gauge z) ∧ (W).q z = ↑(P.sq s z) := by
  simp [Window.q, window, nv, cm_sq, sq]

lemma q_low (h : Play P s) (nv : s.sec = false) (hz : z ∈ s.S) :
    Low s.fee ((W).q z) := by
  rw [(vir nv z).2.2.2]; exact (h.ready.virtual nv z hz).2.2.2.ofK

open E.Elastic.Taylor.Oven (axis)

lemma sec (se : s.sec = true) (z) :
    (W).m z = cm (B z).u⁻¹ ∧ (W).u z = (B z).complexU ∧
    (W).h z = (B z).h ∧ (W).v z = axis := by
  simp only [window, ite_eq_left se]
  exact ⟨trivial,rfl,trivial,rfl⟩

variable [ArcTheory]

lemma adapted [ElemTheory] (h : Play P s) :
    Adapted 0 Glass.patch (W).m ∧ Adapted 0 Glass.patch (W).u ∧
    Adapted 0 Glass.patch (W).h := by
  cases se : s.sec
  · simp only [window, se, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ad_cm h.metric, ad_cm h.inv, .const _⟩
  have q : Adapted 0 Glass.patch (fun x => (B x).q) :=
    h.ready.k.congr fun _ hx _ hy => (h.bq se (Ink.patch hx hy)).symm
  obtain ⟨lu,lm,_,lh⟩ := Straight.lifts (fun _ => h.straight se) h.metric.lifts q.lifts
  have a (z) (hz : z ∈ Glass.patch) (f : K → KV 4) (e : Arc f)
      (m : Set.MapsTo f delta (disc 0 z)) :=
    Straight.arc (fun _ ht => h.straight se (Ink.patch hz (m ht)))
      (h.metric.hol z hz e m) (q.hol z hz e m)
  simp only [window, se, ↓reduceIte]
  exact ⟨ad_cm ⟨lm, fun z hz f e m => (a z hz f e m).2.1⟩,
    ad_cm ⟨lu, fun z hz f e m => (a z hz f e m).1⟩,
    ⟨lh, fun z hz f e m => (a z hz f e m).2.2.2⟩⟩

omit [ArcTheory] in
structure Site (P : Plate) (s : Scene) (z : KV 4) : Prop where
  m : Price 0 ((P.window s).m z)
  u : Price 0 ((P.window s).u z)
  h : Price 0 ((P.window s).h z)
  err : Price (P.window s).target (cm (P.M z) - (P.window s).m z)
  frame : s.sec = true → SW.Frame
       ((P.window s).u z) ((P.window s).p z) ((P.window s).v z) ((P.window s).h z)
  null : s.sec = true → (P.window s).q z = 0
  p : z ∈ s.S → Price (-s.fee) ((P.window s).p z)
  v : z ∈ s.S → Price (-s.fee) ((P.window s).v z)
  setup : z ∈ s.S → SW.Setup
       ((P.window s).m z) ((P.window s).u z) ((P.window s).p z) ((P.window s).v z)

lemma site [SW.Theory] (h : Play P s) (hz : z ∈ Glass.patch) : Site P s z := by
  cases se : s.sec
  · obtain ⟨m,u,v,_⟩ := vir (P:=P) se z
    have p := h.ink.planar hz
    exact {
      m := m ▸ price_cm p.price
      u := u ▸ price_cm p.inv
      h := by simp [window, se]
      err := by rw [m, sub_self]; exact .zero
      frame := by simp [se]
      null := by simp [se]
      p := fun hs => price_cv (h.ready.virtual se _ hs).1
      v := fun hs => v ▸ price_cv (h.ready.virtual se _ hs).2.1
      setup := fun hs => by
        rw [m,u,v]
        refine ⟨(h.law.symm hz).map _, ?_, ?_⟩
        · rw [← cm_mul, Matrix.mul_nonsing_inv _ p.det.ne_zero.isUnit]
          exact map_one (algebraMap K KC).mapMatrix
        · change cv _ ⬝ᵥ _ = _
          rw [cv_dot, (h.ready.virtual se z hs).2.2.1]; simp
    }
  obtain ⟨m,u,pol,v⟩ := sec (P:=P) se z
  obtain ⟨pk,_,sq⟩ := h.ready.secular se _ hz
  have p : (W).p z = (B z).complexQ := by
    change cv _ = cv _; rw [h.bq se hz]
  have s' := h.straight se hz
  have l := s'.law
  have neg := neg_nonpos.mpr h.ready.fee.le
  exact {
    m := m ▸ price_cm l.m
    u := u ▸ price_cm l.u
    h := pol ▸ l.h
    err := by
      rw [m]; apply err_cm
      exact (l.near (by rw [h.bq se hz]; exact sq)).2.sub_symm
    frame := fun _ => by rw [u,p,v,pol]; exact l.setup.frame
    null := fun _ => by rw [Window.q,u,p]; exact l.setup.null
    p := fun _ => (price_cv pk).mono neg
    v := fun _ => by
      rw [v]; apply Price.mono _ neg
      intro i; rw [axis,Pi.single_apply]; split <;> fprice
    setup := fun _ => by
      rw [m,u,p,v,cm_inverse s'.planar.det.ne_zero]; exact l.setup.rules
  }

lemma de [ElemTheory] (h : Play P s) (hz : z ∈ Glass.patch) (i) :
    Cal.D i (W).e z = KC.I * (W).n * (W).k z i * (W).e z := by
  change difZ (fun t => KC.phase (s.φ t)) z (Pi.single i 1) =
    KC.I * (s.n : KC) * (s.k z i : KC) * KC.phase (s.φ z)
  rw [((h.ready.φ.atZ hz).hasDifZ _).phase.difZ, h.ready.grad z hz, KC.ofK_mul]
  ring

omit [ArcTheory] in
lemma volcost (h : Play P s) (hz : z ∈ Glass.patch) : ExactPrice 0 ((W).vol z) :=
  (h.law.price_vol hz).ofK

lemma good [ElemTheory] [SW.Theory] (h : Play P s) : (W).Good := by
  have r := h.ready
  have n : ExactPrice (-(W).speed) (W).n := r.n.ofK
  obtain ⟨m,u,pol⟩ := h.adapted
  have neg : -(W).fee ≤ 0 := neg_nonpos.mpr r.fee.le
  have site {z} (hz : z ∈ (W).S) := h.site (r.sub hz)
  have volp {z} (hz : z ∈ (W).S) := h.volcost (r.sub hz)
  exact {
    fee := r.fee
    rate := r.rate
    speed := r.speed
    wide := r.wide
    chart := h.fluid h.law.chart
    jac_good := fun _ hz => h.wdet (r.sub hz)
    jac := h.fluid (ad_cm h.law.jac)
    jac_inv := h.fluid ((ad_cm h.law.inv_jac).congr fun _ hz _ hx =>
      (h.wji (Ink.patch hz hx)).symm)
    scale := h.scale.2.ne_zero
    n := n.ne_zero
    price_n := n.price
    price_inv_n := by simpa using n.low.inv
    e := fun _ _ => KC.phase_ne_zero _
    lifts_inv_e := (r.φ.lifts.phase.mono r.sub).inv fun _ _ => KC.phase_ne_zero _
    hol_e := fun z hz =>
      (show HolAt KC.phase (s.φ z) from ⟨_,hol_phase _⟩).comp (r.φ.atZ (r.sub hz))
    d_e := fun _ hz => h.de (r.sub hz)
    k := (h.fluid h.ak).thick
    close_k := by rw [show (W).k = (W).p from rfl, sub_self]; exact .zero
    setup := fun _ hz => (site hz).setup hz
    m := (h.fluid m).thick
    u := (h.fluid u).thick
    p := (h.fluid h.ak).thick
    light_m := fun _ hz => (site hz).m.mono neg
    light_u := fun _ hz => (site hz).u.mono neg
    light_p := fun _ hz => (site hz).p hz
    light_v := fun _ hz => (site hz).v hz
    vol := fun _ hz => (volp hz).ne_zero
    light_vol := fun _ hz => (volp hz).price.mono neg
    light_inv_vol := fun _ hz => (volp hz).low.inv.mono (by rw [neg_zero]; exact neg)
    fine := fun _ _ => by change Price _ ((1:KC)-1); rw [sub_self]; exact .zero
    light_taper := r.taper
    virtual := fun v _ hz => (h.q_low v hz).ne_zero
    light_inv_q := fun v _ hz => (h.q_low v hz).inv
    null := fun se _ hz => (site hz).null se
    frame := fun se _ hz => (site hz).frame se
    h := fun _ => h.fluid pol
    amp := fun _ _ _ => .const _
    inv_amp := fun _ => h.fluid (.const ((1:KC)⁻¹))
    amp_ne := fun _ _ _ => one_ne_zero
    b_ne := fun _ _ _ => neg_ne_zero.mpr one_ne_zero
    lifts_u := fun _ => (h.fluid u).lifts
    lifts_inv_vol := fun _ =>
      (h.law.lifts_vol.ofK.mono r.sub).inv fun _ hz => (volp hz).ne_zero
    lifts_b := fun _ => .const _
    light_amp := fun _ _ _ => Price.one.mono neg
    light_inv_amp := fun _ _ _ => by
      change Price _ ((1:KC)⁻¹)
      rw [inv_one]; exact Price.one.mono neg
    light_b := fun _ _ _ => Price.one.neg.mono neg
    light_h := fun _ _ hz => (site hz).h.mono neg
    fineTT := fun _ _ _ => by change Price _ ((1:KC)-1); rw [sub_self]; exact .zero
    lifts_fineTT := fun _ => .const _
    socket := r.socket
    rail := r.rail
  }

/-! ## Fits -/

section
variable {f g : MF} {r p : ℝ}

lemma dm_reg (a : Hol f (disc r z)) (i) :
    Hol (fun x => EE.Spot.dm f x i) (disc r z) :=
  fun _ b bb j k => (a.entryZ j k).hol_difZ_const (.disc ..) (Pi.single i 1) b bb

omit [ArcTheory] in
lemma dir_price (i) : Price 0 (Pi.single i 1 : KV 4) := by
  intro k; rw [Pi.single_apply]; split <;> fprice

lemma dm_price (a : Hol f (disc r z)) (pa : PriceOn (disc r z) p f) :
    PriceOn (disc r z) (p-r) (EE.Spot.dm f) := by
  intro x hx i j k
  change Price _ (difZ _ _ _)
  apply Price.mono ((a.entryZ j k).price_difZ_disc (fun _ hy => pa _ hy j k) hx (dir_price i))
  rw [add_zero]

lemma dm_diff (a : Hol f (disc r z)) (b : Hol g (disc r z)) (d : PriceOn (disc r z) p (f-g)) :
    PriceOn (disc r z) (p-r) (EE.Spot.dm f - EE.Spot.dm g) := by
  intro x hx i j k
  change Price _ (difZ (fun x => f x j k) x (Pi.single i 1) -
    difZ (fun x => g x j k) x (Pi.single i 1))
  rw [← ((a.entryZ j k).at_disc hx).difZ_sub ((b.entryZ j k).at_disc hx)]
  exact dm_price (a.sub b) d x hx i j k

lemma ddm_price (a : Hol f (disc r z)) (pa : PriceOn (disc r z) p f) :
    Price (p-r-r) (EE.Spot.ddm f z) := by
  intro i j
  exact dm_price (dm_reg a j) (fun _ hy => dm_price a pa _ hy j) z mem_disc_self i

lemma ddm_diff (a : Hol f (disc r z)) (b : Hol g (disc r z)) (d : PriceOn (disc r z) p (f-g)) :
    Price (p-r-r) (EE.Spot.ddm f z - EE.Spot.ddm g z) :=
  fun i j => dm_diff (dm_reg a j) (dm_reg b j) (fun _ hy => dm_diff a b d _ hy j)
    z mem_disc_self i

end

variable [ElemTheory]

lemma root_diff {d p : ℝ} {a b : KC} (d0 : 0 ≤ d) (pos : 0 < a.re)
    (lo : Low d a.re) (pa : Price (-d) a) (e : d < p) (err : Price p (b-a)) :
    Price (p-2*d) (b.sqrt - a.sqrt) := by
  have l : Low d a := by zprice [lo]
  have n {x} (hx : x ∈ disc d a) : 0 < x.re := by
    have u : High d (x.re - a.re) := by
      rw [← KC.sub_re]; zprice [hx]
    zprice +sign [u,pos,lo]
  have hol : Hol KC.sqrt (disc d a) := (hol_csqrt l).mono fun _ hx => ⟨hx, n hx⟩
  have price (x) (hx : x ∈ disc d a) : Price (-d) x.sqrt := by
    have p : Price (-d) x := by zprice [hx,pa,d0]
    exact (p.csqrt (n hx)).mono (by price [d0])
  exact (hol.price_sub_disc price (err.high e) mem_disc_self err).mono (by price [])

lemma cart_root_diff (h : Play P s) {x} (hx : x ∈ P.a.tube) {g : MF} {p : ℝ} (p0 : 0 ≤ p)
    (e : Price (p + 100*P.d) (g x - P.cart x)) :
    Price (p+50*P.d) (Raw.vol g x - Raw.vol P.cart x) := by
  have r := h.ink.regular
  have d := h.ink.d
  have ranges := h.ink.ranges
  have pr := r.cart_reg.val x hx x mem_disc_self
  have ip := (r.cart_inv_reg.val x hx x mem_disc_self).detZ
  rw [Fintype.card_fin] at ip
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at ip
  have n := r.cart_det hx
  have c := cm_det (P.a.gCart x)
  change (P.cart x).det = _ at c
  have pos : 0 < (-(P.cart x).det).re := by simpa [c] using n
  have low : Low P.d (-(P.cart x).det).re := by
    rw [c, KC.neg_re, KC.ofK_re]
    zprice [ranges, ip, n.ne]
  have m : Hol Matrix.det (disc 0 (P.cart x)) := Hol.id.detZ
  have b (v) (hv : v ∈ disc 0 (P.cart x)) : Price (-P.d) v.det := by
    have z : Price (-P.w) (P.cart x) := price_cm pr
    have pv : Price (-P.w) v := by zprice [hv,z,ranges]
    exact pv.detZ.mono (by rw [Fintype.card_fin]; price [ranges])
  have err := m.price_sub_disc b (e.high (by price [d,p0])) mem_disc_self e
  exact (root_diff (p := -P.d + (p+100*P.d) - 0) d.le pos low ((b _ mem_disc_self).neg)
    (by price [d,p0]) (by
    rw [← neg_sub']; exact err.neg)).mono (by price [d])

variable {Λ : KC} {g : MF} {r : ℝ}

lemma perturb (h : Play P s) (hz : z ∈ Glass.patch) {p : ℝ} (p0 : 0 ≤ p)
    (e : Price (p+100*P.d) (g (P.chart z) - P.cart (P.chart z))) :
    Price p ((W).metric g z - cm (P.M z)) ∧ Price p ((W).volume g z - (W).vol z) := by
  have j : Price (0.9*P.d) ((W).jac z) := price_cm (h.law.price_jac _ hz)
  have det := j.detZ
  rw [Fintype.card_fin] at det
  have root := h.cart_root_diff (h.law.into hz) p0 e
  constructor
  · rw [← h.wmetric hz, Window.metric, Window.metric, ← smul_sub, ← sub_mul, ← mul_sub,
      show (W).chart = P.chart from rfl]
    fprice [h.scale.1, j, e] with [h.ink.d]
  · rw [show (W).vol z = _ from (h.wvolume hz).symm, Window.volume, Window.volume,
      ← mul_sub, show (W).chart = P.chart from rfl]
    zprice [h.scale.1, det, root, h.ink.d]

lemma jets [SW.Theory] (h : Play P s) (hz : z ∈ (W).S) (hr : 0 ≤ r)
    (hol : Hol ((W).metric g) (disc (max (W).rate r) z))
    (err : PriceOn (W).S ((W).target+2*r) ((W).metric g - fun x => cm (P.M x))) :
    Price (-(W).rate - (W).fee) (EE.Spot.dm ((W).metric g) z) ∧
    Price (-2*(W).rate - (W).fee) (EE.Spot.ddm ((W).metric g) z) ∧
    ((W).secular = true → Price (W).slack (EE.Spot.dm ((W).metric g) z - EE.Spot.dm (W).m z)) := by
  let m := fun x => cm (P.M x)
  have z0 := h.ready.sub hz
  have a : Hol m (disc 0 z) := (ad_cm h.metric).hol z z0
  have b : PriceOn (disc 0 z) 0 m :=
    fun _ hx => price_cm (h.ink.planar (Ink.patch z0 hx)).price
  have a' := a.mono (disc_anti (show 0 ≤ max (W).rate r from le_max_of_le_right hr))
  have e := err.subset ((disc_anti (le_max_left (W).rate r)).trans (h.ready.wide z hz))
  have d := dm_diff hol a' e z mem_disc_self
  have dd := ddm_diff hol a' e
  rw [Pi.sub_apply] at d
  have fee := h.good.fee
  have rate := h.good.rate
  refine ⟨?_, ?_, fun sec => ?_⟩
  · zprice [d, dm_price a b z mem_disc_self, h.target, hr, fee, rate]
  · zprice [dd, ddm_price a b, h.target, hr, fee, rate]
  · have g' := dm_diff a (h.adapted.1.hol z z0)
      (fun _ hx => (h.site (Ink.patch z0 hx)).err) z mem_disc_self
    have t : (W).target = (W).speed + (W).slack := ite_eq_left sec
    have sp := h.good.speed_ge
    have l : 0 < (W).slack := mul_pos (by norm_num) fee
    exact (d.mono (by price [sp,t,l,rate,hr])).sub_trans (g'.mono (by price [t,sp,l,rate]))

lemma fits_of [SW.Theory] (h : Play P s)
    (b : Price (-2*(W).rate - (W).fee) (Λ / (W).scale))
    (hr : 0 ≤ r)
    (hol : ∀ z ∈ (W).S, Hol ((W).metric g) (disc (max (W).rate r) z))
    (err : ∀ z ∈ (W).S, Price ((W).target + 2*r + 100*P.d)
      (g (P.chart z) - P.cart (P.chart z))) :
    (W).Fits Λ g := by
  have p : 0 ≤ (W).target + 2*r := by price [hr,h.target]
  have le : (W).target ≤ (W).target + 2*r := by price [hr]
  have e (z) (hz : z ∈ (W).S) := h.perturb (h.ready.sub hz) p (err _ hz)
  have j (z) (hz) := h.jets hz hr (hol z hz) (fun _ hx => (e _ hx).1)
  exact {
    value := fun _ hz => ((e _ hz).1.mono le).sub_trans (h.site (h.ready.sub hz)).err
    volume := fun _ hz => (e _ hz).2.mono le
    first := fun _ hz => (j _ hz).1
    second := fun _ hz => (j _ hz).2.1
    lambda := b
    dg := fun sec _ hz => (j _ hz).2.2 sec
  }

lemma fits_exact [SW.Theory] (h : Play P s)
    (b : Price (-2*(W).rate - (W).fee) (Λ / (W).scale))
    (e : ∀ z ∈ s.S, g (P.chart z) = P.cart (P.chart z)) : (W).Fits Λ g := by
  apply h.fits_of b le_rfl
  · intro z hz
    refine (((ad_cm h.metric).hol z (h.ready.sub hz)).mono (disc_anti (le_max_right _ _))).congr
      fun x hx => ?_
    have xs := h.ready.wide z hz (disc_anti (le_max_left _ _) hx)
    dsimp only
    rw [← h.wmetric (h.ready.sub xs), Window.metric, Window.metric,
      show (W).chart = P.chart from rfl, e x xs]
  · intro z hz; rw [e z hz, sub_self]; exact .zero

lemma fits [SW.Theory] (h : Play P s)
    (b : Price (-2*(W).rate - (W).fee) (Λ / (W).scale))
    (hr : 0 ≤ r) (hol : ∀ z ∈ s.S, Hol g (disc r (P.chart z)))
    (err : ∀ z ∈ (W).S, Price ((W).target + 2*r + 100*P.d)
      (g (P.chart z) - P.cart (P.chart z))) : (W).Fits Λ g := by
  refine h.fits_of b hr (fun z hz => ?_) err
  have le : disc (max (W).rate r) z ⊆ disc 0 z := disc_anti (le_max_of_le_right hr)
  have z0 := h.ready.sub hz
  have j : Hol (W).jac _ := ((ad_cm h.law.jac).hol z z0).mono le
  apply Hol.linear _ (DistribSMul.toLinearMap K KM (W).scale)
  exact ((j.transposeZ.mul ((hol z hz).comp
    ((h.law.chart.hol z z0).mono le) fun _ hx =>
      (h.law.lip z0 (le hx) (High.price hx)).high (by price [h.ink.d]))).mul j)

/-! ## Plane accuracy -/

omit [ArcTheory] [ElemTheory] in
lemma conn_price {u : KM} {p : SW.Vec KC} {h : Fin 2 → KM} {e : ℝ}
    {dg : Fin 4 → KM} {dp : Fin 4 → SW.Vec KC} {dh : Fin 4 → Fin 2 → KM}
    (pu : Price 0 u) (pp : Price 0 p) (ph : Price 0 h)
    (g' : Price e dg) (p' : Price e dp) (h' : Price e dh) :
    Price e (SW.conn u dg p dp h dh 1 0 1⁻¹ (-1)) := by
  have half : Price 0 (EE.half : KC) := by
    norm_num [EE.half]; fprice
  have ch : Price e (EE.christ u dg) := by
    intro i j k
    unfold EE.christ
    fprice [pu,g',half]
  intro i j
  simp only [SW.conn, Matrix.of_apply, inv_one, one_smul, Pi.zero_apply, zero_smul, zero_add]
  have t : Price e (SW.transport u dg p dp (h j) (fun k => dh k j)) := by
    simp only [SW.transport, EE.nabla, EE.nablaCov]
    fprice [pu,pp,ph,ch,h',p']
  unfold SW.readTT EE.raise EE.pair
  fprice [pu,ph,half,t]

omit [ElemTheory] in
lemma flatD {f : Scalar} {c : KC} {e : ℝ}
    (a : Hol f (disc 0 z)) (err : ∀ x ∈ disc 0 z, Price e (f x - c)) (i) :
    Price e (Cal.D i f z) := by
  have b := (a.sub (.const _)).price_difZ_disc err mem_disc_self (dir_price i)
  rw [add_zero, sub_zero, (a.at_disc mem_disc_self).difZ_sub (.const _), difZ_const,
    sub_zero] at b
  exact b

lemma aligned [SW.Theory] (h : Play P s) (se : s.sec = true) : P.Aligned s := by
  unfold Aligned
  dsimp only
  intro e he hd ht q eq
  have flat (z) (hz : z ∈ Glass.patch) :
      Price e ((W).h z - purePol q) ∧
      Price e ((W).u z - cm Glass.plane) ∧
      Price e ((W).m z - cm Glass.plane) := by
    have sq : Price e (SW.sq (B z).g⁻¹ (B z).q) := by
      rw [h.bq se hz]; exact (h.ready.secular se _ hz).2.2.mono ht
    have g : Price e (P.M z - Glass.plane) := (h.ink.lit.flat hz).mono hd
    have qd : Price e ((B z).q - q) := by rw [h.bq se hz]; exact eq z hz
    have law := (h.straight se hz).law
    obtain ⟨m,u,pol,_⟩ := sec (P:=P) se z
    obtain ⟨d,k⟩ := law.near sq
    rw [pol,m,u]
    exact ⟨(law.polar he.le sq g qd).2,
      err_cm (d.sub_trans ((h.ink.planar hz).inv_err g)), err_cm (k.sub_trans g)⟩
  have ep (x) (hx : x ∈ Glass.patch) : Price e ((W).p x - cv q) := err_cv (eq _ hx)
  intro z hz
  have p : Price 0 ((W).p z) := price_cv (h.ready.secular se _ hz).1
  refine ⟨(flat z hz).1, ?_, ?_⟩
  · rw [Window.conn]
    have dd : (fun i => Cal.D i (W).amp z) = 0 := funext fun _ => difZ_const (1 : KC) z _
    rw [dd]
    obtain ⟨m,_,a⟩ := h.adapted
    apply conn_price (h.site hz).u p (h.site hz).h
    · exact fun i j k => flatD ((m.entry j k).hol z hz)
        (fun _ hx => (flat _ (Ink.patch hz hx)).2.2 j k) i
    · exact fun i j => flatD ((h.ak.apply j).hol z hz)
        (fun _ hx => ep _ (Ink.patch hz hx) j) i
    · exact fun i j k l => flatD (((a.apply j).entry k l).hol z hz)
        (fun _ hx => (flat _ (Ink.patch hz hx)).1 j k l) i
  · rw [cm_vec]
    apply Price.sub_trans (b := cm Glass.plane *ᵥ (W).p z)
    · rw [← Matrix.sub_mulVec]
      zprice [(flat z hz).2.1,p]
    · rw [← Matrix.mulVec_sub]
      zprice [price_cm price_plane,ep z hz]

end Play
end Plate

/-! ## Intrinsic principal term

At a point, write covariant pullback and contravariant pullback separately.
The tensorial virtual numerator takes the latter into the former (with
two powers of the constant metric scale).
-/

namespace Boost

def lo (J y : KM) := Jᵀ * y * J
def hi (J f : KM) := J⁻¹ * f * (J⁻¹)ᵀ

variable {J : KM} {p r v w : SW.Vec KC}

structure Rel (J : KM) (p v r w : SW.Vec KC) : Prop where
  det : J.det ≠ 0
  proj : J * SW.proj p v = SW.proj r w * J

lemma symm_lo (A y) : SW.symm (lo A y) = lo A (SW.symm y) := by
  simp [lo, SW.symm, mul_add, add_mul, mul_assoc]

lemma symm_hi (A y) : SW.symm (hi A y) = hi A (SW.symm y) := by
  simp [hi, SW.symm, mul_add, add_mul, mul_assoc]

lemma lo_smul (A) (t : KC) (y) : lo A (t • y) = t • lo A y := by simp [lo]

lemma Rel.cut (b : Rel J p v r w) (y) :
    SW.cut p v (lo J y) = lo J (SW.cut r w y) := by
  have e := congrArg Matrix.transpose b.proj
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at e
  rw [SW.cut, symm_lo, lo, ← mul_assoc, ← mul_assoc, e, mul_assoc, b.proj]
  simp only [lo, SW.cut, mul_assoc]

lemma Rel.test (b : Rel J p v r w) (f) :
    SW.test p v (hi J f) = hi J (SW.test r w f) := by
  have i := b.det.isUnit
  have g : SW.proj p v * J⁻¹ = J⁻¹ * SW.proj r w := by
    have e := congrArg (fun x => J⁻¹ * x * J⁻¹) b.proj
    rwa [← mul_assoc, Matrix.nonsing_inv_mul _ i, one_mul, mul_assoc, mul_assoc,
      Matrix.mul_nonsing_inv _ i, mul_one] at e
  have t := congrArg Matrix.transpose g
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at t
  rw [SW.test, symm_hi, hi, ← mul_assoc, ← mul_assoc, g, mul_assoc, t]
  simp only [hi, SW.test, mul_assoc]

lemma lo_hi (d : J.det ≠ 0) (x y) :
    lo J x * hi J y = Jᵀ * x * y * (J⁻¹)ᵀ := by
  unfold lo hi
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ J J⁻¹,
    Matrix.mul_nonsing_inv _ d.isUnit, mul_one]

lemma it (d : J.det ≠ 0) : (J⁻¹)ᵀ * Jᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ d.isUnit, Matrix.transpose_one]

lemma pairing (d : J.det ≠ 0) (x y) : EE.pair (lo J x) (hi J y) = EE.pair x y := by
  have pair (u v : KM) : EE.pair u v = (u * vᵀ).trace := rfl
  have f : (hi J y)ᵀ = hi J yᵀ := by simp [hi,mul_assoc]
  rw [pair, pair, f, lo_hi d, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, it d, one_mul]

lemma raise (d : J.det ≠ 0) (x y) :
    EE.raise (lo J x) (hi J y) = lo J (EE.raise x y) := by
  rw [EE.raise, lo_hi d, lo, ← mul_assoc, ← mul_assoc, mul_assoc _ _ Jᵀ, it d]
  simp [lo, EE.raise, mul_assoc]

lemma pair_smul (t : KC) (x y : KM) : EE.pair (t • x) y = t * EE.pair x y := by
  simp [EE.pair, Finset.mul_sum, mul_assoc]

lemma Rel.top (b : Rel J p v r w) (c : KC) (g f) :
    SW.virtualTop (c • lo J g) p v (hi J f) =
      c^2 • lo J (SW.virtualTop g r w f) := by
  simp only [SW.virtualTop, b.test, pair_smul, pairing b.det]
  rw [← b.cut, ← (SW.lin_cut p v).map_smul]
  congr 1
  rw [EE.raise, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← EE.raise, raise b.det]
  have sub (x y) : lo J (x-y) = lo J x - lo J y := by simp [lo, mul_sub, sub_mul]
  rw [sub, smul_sub, lo_smul, sq, smul_smul, smul_smul, smul_smul]
  congr 2
  ring

lemma rel {n : KC} (d : J.det ≠ 0) (mom : n • p = Jᵀ *ᵥ r) (gauge : J *ᵥ v = n • w) :
    Rel J p v r w := by
  refine ⟨d,?_⟩
  rw [SW.proj, SW.proj, mul_sub, sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, gauge, ← mom, mul_one, one_mul]
  congr 1
  ext i j : 1
  simp [Matrix.vecMulVec]
  ring

lemma sq_gauge {g m u : KM} {c n : KC} (d : J.det ≠ 0) (met : m = c • lo J g)
    (mu : m * u = 1) (mom : n • p = Jᵀ *ᵥ r)
    (cn : c ≠ 0) (nn : n ≠ 0) :
    SW.sq g⁻¹ r = c * n^2 * SW.sq u p ∧
      J *ᵥ ((SW.sq u p)⁻¹ • (u *ᵥ p)) = n • ((SW.sq g⁻¹ r)⁻¹ • (g⁻¹ *ᵥ r)) := by
  have inv : g⁻¹ = c • (J * u * Jᵀ) := by
    apply Matrix.inv_eq_right_inv
    have e := congrArg (fun x => (J⁻¹)ᵀ * x * Jᵀ) mu
    rw [mul_one, it d, met, lo, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, it d, one_mul] at e
    simpa [mul_assoc] using e
  have mv : g⁻¹ *ᵥ r = c • n • (J *ᵥ u *ᵥ p) := by
    rw [inv, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← mom, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
  have sq : SW.sq g⁻¹ r = c * n^2 * SW.sq u p := by
    rw [SW.sq, mv, dotProduct_smul, dotProduct_smul, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← mom, smul_dotProduct, SW.sq]
    simp only [smul_eq_mul]; ring
  refine ⟨sq,?_⟩
  rw [Matrix.mulVec_smul, sq, mv, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_inv]; field_simp

/-- Combine the tensor covariance and scalar factors in the principal term. -/
lemma Rel.response (b : Rel J p v r w) {g : KM} {n c a μ q : KC}
    (nn : n ≠ 0) (cn : c ≠ 0) (f) :
    (n^2 * (c^2 * J.det * μ))⁻¹ •
        SW.virtual (c • lo J g) p v q⁻¹ ((a * J.det) • hi J f) =
      a • c • lo J (μ⁻¹ • SW.virtual g r w (c*n^2*q)⁻¹ f) := by
  rw [(SW.lin_virtual ..).map_smul, SW.virtual, b.top, SW.virtual, lo_smul, lo_smul]
  simp only [smul_smul]
  congr 1
  have := b.det
  simp only [mul_inv]
  field_simp

end Boost

namespace Plate

open Boost
variable {P : Plate} {s : Scene} {z : KV 4}
local notation "W" => P.window s

lemma Play.intrinsic [ArcTheory] [ElemTheory] [SW.Theory] (h : Play P s)
    (nv : s.sec = false) (hz : z ∈ s.S) :
    P.Intrinsic s z := by
  unfold Intrinsic
  dsimp only
  intro gauge r mom
  obtain ⟨m,u,v,q⟩ := Play.vir (P:=P) nv z
  have z0 := h.ready.sub hz
  have met : (W).m z = (W).scale • lo ((W).jac z) (P.cart (P.chart z)) :=
    m.trans (h.wmetric z0).symm
  have d := h.wdet z0
  have n := h.good.n
  have c := h.good.scale
  obtain ⟨sq,ray⟩ := sq_gauge d met (h.good.setup z hz).inv mom c n
  have v_eq : (W).v z = ((W).q z)⁻¹ • ((W).u z *ᵥ (W).p z) := by
    rw [v,gauge,q,u,← KC.ofK_inv]
    change cv _ = _ • (_ *ᵥ cv _)
    rw [← cm_vec]
    funext i
    exact map_mul (algebraMap K KC) _ _
  change _ *ᵥ (((W).q z)⁻¹ • _) = _ at ray
  rw [← v_eq] at ray
  have rel := Boost.rel d mom ray
  refine ⟨?_, sq, ?_, ?_⟩
  · rw [sq]
    exact mul_ne_zero (mul_ne_zero c (pow_ne_zero _ n)) (h.good.virtual nv z hz)
  · intro y
    rw [Window.slice, Window.Y, Window.metric, (SW.lin_cut _ _).map_smul,
      (SW.lin_cut _ _).map_smul]
    change _ • _ • SW.cut _ _ (lo ((W).jac z) _) = _
    rw [rel.cut]
    rfl
  · intro f
    have vol : (W).vol z = (W).scale^2 * ((W).jac z).det * Raw.vol P.cart (P.chart z) :=
      (h.wvolume z0).symm
    rw [Window.principal, ite_eq_right (show (W).secular ≠ true from
      fun e => Bool.false_ne_true (nv.symm.trans e)), show (W).fine z = 1 from rfl,
      one_mul, vol, met, sq]
    rw [sq] at rel
    exact rel.response (a := ((W).e z)⁻¹) (μ := Raw.vol P.cart (P.chart z))
      (g := P.cart (P.chart z)) (q := (W).q z) n c (f (P.chart z))

lemma Play.ticket [ArcTheory] [ElemTheory] [SW.Theory] (h : Play P s) : Ticket P s where
  jac := wjac
  metric := fun _ => h.wmetric
  volume := fun _ => h.wvolume
  good := h.good
  bounds := h.bounds
  fits_exact := h.fits_exact
  fits := fun b => h.fits b
  aligned := h.aligned
  intrinsic := fun nv _ => h.intrinsic nv

end Plate

/-! ## Provider -/

omit [Zoom] in
public theorem makeFactory
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [PocketTheory] [SW.Theory] : Factory where
  bench := Straight.law
  arc_bench := Straight.arc
  lifts_bench := Straight.lifts
  plate := Plate.Ink.law
  ticket h _ r := Plate.Play.ticket ⟨h, h.law, h.metric_reg, h.inv_metric_reg, r⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Pane.makeFactory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane
