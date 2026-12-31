module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.PatchCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Grade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The frozen first order term

Algebraic estimates for the reduced metric operator in the torus chart,
at a point (before using meridian dependence of fields). For the
compact solver approximation, ADS `ttorus` §6, “The mean equation”,
and `tglide`, “Linear response to an interior source”.

On changing the metric, the Hessian term can be taken at the
background metric up to admissible error. And we need only the
first order term frozen at the chart origin. Rather than explicitly
compute the latter we use zoom differentials.

Internal to Mer. Import `API` for the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix
open ZoomCalc hiding thin
open AxK T Filter
open Cal (D)
open T.Atlas.Geometry

variable [Request] [Design] [Block]

open scoped KArith RealArith
open Reduced

abbrev M := KMat 4 4
abbrev I := Fin 4
abbrev Grad := I → M
abbrev Hess := I → Grad
abbrev StateM := MS I K

variable {p q r t : ℝ}

/-! ## Two-point Taylor -/

section
variable {X A : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x y z : X} {f : X → A}

lemma fair_id (hx : Price 0 x) : FairZ 0 x (fun y => y) :=
  .id le_rfl (by rwa [neg_zero])

omit [Cart A] [Module K A] [AddCommGroup A] in
lemma at_zero_fee (h : FairZ 0 x f) : Price 0 (f x) := by simpa using h.price

variable [ArcTheory]

lemma fair_sub (h : FairZ 0 x f) (g : FairZ 0 y f) (d : Price q (y-x)) :
    Price q (f y - f x) := by
  rcases lt_or_ge 0 q with hp|hp
  · simpa only [mul_zero, sub_zero] using h.price_sub (mem_disc.mpr (d.high hp)) d
  · exact ((at_zero_fee g).sub (at_zero_fee h)).mono hp

omit [ArcTheory] in
lemma rescale (L : X → A) (hL : ∀ (s : K) x, L (s • x) = s • L x)
    (h : ∀ x, Price 0 x → Price q (L x)) (d : Price t x) :
    Price (q+t) (L x) := by
  let c := mon t
  have m : ExactPrice t c := .mon _
  have hs := m.price.smul (h (c⁻¹ • x) ((m.low.inv.smul d).mono (by rarith)))
  rwa [hL, smul_inv_smul₀ m.low.ne_zero, add_comm] at hs

lemma fair_dif (h : FairZ 0 x f) (g : FairZ 0 y f) (d : Price q (y-x)) {v} (hv : Price t v) :
    Price (q+t) (difZ f y v - difZ f x v) :=
  rescale (fun v => difZ f y v - difZ f x v)
    (by intros; rw [g.holAt.difZ_dir_smul, h.holAt.difZ_dir_smul, smul_sub])
    (fun _ h₀ => without_expected_type fair_sub ((h.dif h₀).mono (by rarith))
      ((g.dif h₀).mono (by rarith)) d) hv

/-- Freeze the differential at z even when estimating a very small step
from x to y. Here d is the step to leading order. -/
lemma fair_step (h : FairZ 0 z f) (g : FairZ 0 x f)
    (ds : Price q (x-z)) (dd : Price t (y-x)) {d}
    (de : Price r (y-x-d)) (ht : 0 < t) (hr : r ≤ 2*t) (hq : r ≤ q+t) :
    Price r (f y - f x - difZ f z d) := by
  have a := g.taylor (dd.high ht) dd
  rw [add_sub_cancel] at a
  refine (a.mono (by rarith [hr])).sub_trans
    (((fair_dif h g ds dd).mono hq).sub_trans ?_)
  rw [← h.holAt.difZ_dir_sub]
  exact (h.price_difZ de).mono (by rarith)

end

/-! ## The change to/from density -/

def dens (g T : M) : M :=
  (2 * Cal.rt g.det) • EE.raise g⁻¹ (EE.rev g g⁻¹ T)

lemma dens_sub (g u v : M) : dens g (u-v) = dens g u - dens g v := by
  simp only [dens, EE.rev_sub, EE.raise_sub, smul_sub]

lemma dens_smul (g : M) (s : K) (u : M) : dens g (s • u) = s • dens g u := by
  simp only [dens, EE.rev_smul, EE.raise_smul]
  exact smul_comm _ _ _

lemma two_unit : ExactPrice 0 (2 : K) :=
  (Shadows.ofNat 2).exactPrice (by norm_num)

lemma half_eq : (EE.half : K) = 2⁻¹ := by simp [EE.half, eq_ratCast]

lemma half_price : Price 0 (EE.half : K) := by
  simpa only [half_eq, neg_zero] using two_unit.low.inv

structure Solid (g : M) : Prop where
  price : Price 0 g
  low : Low 0 g.det

variable {g g' : M}

lemma det_price (h : Price 0 g) : Price 0 g.det := by
  simpa only [mul_zero] using h.detZ

lemma Solid.inv (h : Solid g) : Price 0 g⁻¹ := by
  simpa using h.price.matrix_invZ h.low

lemma Solid.rt (h : Solid g) : ExactPrice 0 (Cal.rt g.det) := by
  have m : ExactPrice 0 g.det := ⟨det_price h.price, h.low⟩
  simpa only [zero_div] using! m.abs.sqrt (abs_nonneg _)

lemma det_fair (h : Price 0 g) : FairZ 0 g Matrix.det :=
  (fair_id h).det.mono (by rw [mul_zero])

section
variable [ArcTheory]

lemma Solid.move (h : Solid g) (d : High 0 (g' - g)) : Solid g' where
  price := at_zero_fee ((fair_id h.price).center (mem_disc.mpr d))
  low := (det_fair h.price).low h.low (by simpa [mem_disc] using d)

lemma Solid.fair_inv (h : Solid g) : FairZ 0 g (fun m => m⁻¹) :=
  ((fair_id h.price).matrix_inv h.low).mono (by simp)

lemma Solid.fair_rt [ElemTheory] (h : Solid g) : FairZ 0 g (fun m => Cal.rt m.det) := by
  have hd := det_fair h.price
  have small {m} (hm : m ∈ disc 0 g) : |m.det - g.det| < |g.det| :=
    (mem_disc.mp (hd.mapsTo (show -(0:ℝ) ≤ 0 by simp) (by simpa using hm))).abs_lt h.low
  have ha : FairZ 0 g (fun m => |m.det|) := by
    rcases le_total 0 g.det with hs|hs
    · refine hd.congr fun m hm => (abs_of_nonneg ?_).symm
      have z := (abs_lt.mp (small hm)).1
      rw [abs_of_nonneg hs, lt_sub_iff_add_lt, neg_add_cancel] at z
      exact z.le
    · refine hd.neg.congr fun m hm => (abs_of_nonpos ?_).symm
      have z := (abs_lt.mp (small hm)).2
      rw [abs_of_nonpos hs, sub_lt_iff_lt_add, neg_add_cancel] at z
      exact z.le
  exact (ha.sqrt h.low.abs).mono (by simp)

variable [ElemTheory] {u : M}

lemma Solid.fair_dens (h : Solid g) (d : Price 0 u) :
    FairZ 0 g (fun m => dens m u) := by
  have hp : FairZ 0 g (fun m => EE.pair m⁻¹ u) :=
    .sum le_rfl fun i _ => .sum le_rfl fun j _ =>
      ((h.fair_inv.entry i j).mul (.const₀ (d.entry i j))).mono (by rarith)
  have hr : FairZ 0 g (fun m => EE.rev m m⁻¹ u) :=
    .sub (.const₀ d)
      ((((FairZ.const₀ half_price).mul hp).smul (fair_id h.price)).mono (by rarith))
  exact (((FairZ.const₀ two_unit.price).mul h.fair_rt).smul
    ((h.fair_inv.matMul hr).matMul h.fair_inv)).mono (by rarith)

lemma Solid.dens_price (h : Solid g) (d : Price q u) : Price q (dens g u) :=
  (rescale _ (dens_smul g) (fun _ k => without_expected_type at_zero_fee (h.fair_dens k)) d).mono (by rarith)

lemma Solid.dens_step (h : Solid g) (h' : Solid g') (ds : Price q (g' - g)) (d : Price r u) :
    Price (q+r) (dens g' u - dens g u) :=
  rescale (fun u => dens g' u - dens g u) (by simp only [dens_smul, smul_sub, implies_true])
    (fun _ k => fair_sub (h.fair_dens k) (h'.fair_dens k) ds) d

end

/-! ## Background chart metric and jet -/

def jet (f : KFieldM) (a : KV 4) : StateM :=
  (f a, fun i => D i f a, fun i j => D i (D j f) a)

def base (x : KV 2) : StateM :=
  jet Atlas.metric (atX x)

open PatchCalc

variable {x : KV 2}

section
variable {y a : KV 4}

lemma half_spin : |Atlas.spin| ≤ 1/2 :=
  (Atlas.spin_sh.abs.lt (Shadows.one.div (.ofNat 2) (by norm_num)) (by norm_num)).le

lemma tube_rad (hy : y ∈ tube) : 2.1 ≤ srad y := le_trans (by norm_num) (tube_ann hy).1

variable [KerrK.Theory]

lemma outer (hy : 2.1 ≤ srad y) : (Atlas.spin, y) ∈ KerrK.outer :=
  ⟨half_spin.trans_lt (by norm_num), (KerrK.rplus_le _).trans_lt (lt_of_lt_of_le (by norm_num) hy)⟩

lemma ref_solid (hy : 2.1 ≤ srad y) : Solid (refG y) where
  price := KerrK.price_bl half_spin hy
  low := by
    have hm : (refG y).det ≠ 0 := (KerrK.metric_bl (outer hy)).det_ne
    have hu : Price 0 (refG y)⁻¹ := KerrK.price_inv_bl half_spin hy
    have hi := det_price hu
    rw [det_inv] at hi
    simpa using hi.inv (inv_ne_zero hm)

lemma ref_hol (hy : 2.1 ≤ srad y) : Hol refG (disc 0 y) := by
  change Hol (fun z => Function.uncurry KerrK.bl (Atlas.spin,z)) _
  refine (KerrK.hol_bl half_spin hy).comp ((Hol.const Atlas.spin).pair .id) ?_
  exact fun z hz => mem_disc.mpr ((show High 0 (Atlas.spin - Atlas.spin) from by rw [sub_self]; exact .zero).pair
    (mem_disc.mp hz))

variable [Atlas.Geometry]

lemma metric_matrix (h : a ∈ Atlas.domain) : (Atlas.metric a).IsSymm := by
  rw [← metric_chart h]
  have hr := KerrK.metric_bl (outer (tube_rad (chart_maps h)))
  exact conj_symm (without_expected_type of_eventually_nhdsZ hr.eventually_isSymm) _

lemma metric_solid (h : a ∈ Atlas.domain) : Solid (Atlas.metric a) := by
  have hg := ref_solid (tube_rad (chart_maps h))
  have hj := (chartJac_limited h).price
  have hd := (chartJac_det_exact h).low
  rw [← metric_chart h]
  refine ⟨((hj.transposeZ.matMul hg.price).matMul hj).mono (by rarith), ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact ((hd.mul hg.low).mul hd).mono (by rarith)

lemma metric_fair (h : a ∈ Atlas.domain) : FairZ 0 a Atlas.metric := by
  have hr := (ref_hol (tube_rad (chart_maps h))).comp (chart_hol h)
    (chart_disc le_rfl h).mapsTo
  exact ⟨le_rfl, (((chartJac_hol h).transposeZ.matMulZ hr).matMulZ (chartJac_hol h)).congr
    (fun _ hz => metric_chart (domain_open h hz)),
    fun _ hz => (metric_solid (domain_open h hz)).price.mono (by rarith)⟩

lemma base_solid (hx : x ∈ thin) : Solid (base x).1 :=
  metric_solid (atX_domain hx)

lemma base_metric (hx : x ∈ thin) : EE.IsMetric (base x).1 :=
  ⟨metric_matrix (atX_domain hx), isUnit_iff_ne_zero.mpr (base_solid hx).low.ne_zero⟩

variable [ArcTheory]

lemma jet_fair (h : a ∈ Atlas.domain) : FairZ 0 a (jet Atlas.metric) := by
  have hd {f : KFieldM} (hf : FairZ 0 a f) (i : I) : FairZ 0 a (D i f) := by
    have hp : Price 0 (Pi.single i 1 : KV 4) := by
      intro j
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    exact (hf.dif hp).mono (by simp)
  unfold jet
  exact (metric_fair h).pair ((FairZ.pi' (hd (metric_fair h))).pair
    (.pi' fun i => .pi' fun j => hd (hd (metric_fair h) j) i))

lemma base_price (hx : x ∈ thin) : Price 0 (base x) :=
  without_expected_type at_zero_fee (jet_fair (atX_domain hx))

lemma base_dist (hx : x ∈ thin) (hp : Price q x) :
    Price q (base x - base 0) := by
  unfold base
  refine fair_sub (jet_fair (atX_domain Shadows.zero)) (jet_fair (atX_domain hx)) ?_
  intro i
  rw [Pi.sub_apply, show atX 0 = 0 from ext4 rfl rfl rfl rfl, Pi.zero_apply, sub_zero]
  fin_cases i
  · exact Price.zero
  · exact Price.zero
  · exact hp.apply 0
  · exact hp.apply 1

end

lemma block (x : KV 2) :
    (base x).1 = diag2 (Atlas.fiber x) (Matrix.diagonal (fun _ => Atlas.factor x)) := by
  change Atlas.metric (atX x) = _
  rw [Atlas.metric, atX, bot2_stack2]

lemma factor_entry (x : KV 2) : (base x).1 2 2 = Atlas.factor x := by
  rw [block]; rfl

section
variable [KerrK.Theory] [Atlas.Geometry]

lemma inv_row (hx : x ∈ thin) {i : I} (hi : i = 2 ∨ i = 3) (j : I) :
    Atlas.factor x * (base x).1⁻¹ i j = if i = j then 1 else 0 := by
  have hi' (k : I) : (base x).1 i k = if i = k then Atlas.factor x else 0 := by
    rw [block]
    rcases hi with rfl|rfl <;> fin_cases k <;> rfl
  rw [← Matrix.one_apply, ← (base_metric hx).mul_inv, Matrix.mul_apply]
  simp only [hi', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma factor_price (hx : x ∈ thin) : ExactPrice 0 (Atlas.factor x) := by
  have b := base_solid hx
  refine ⟨factor_entry x ▸ b.price.entry 2 2, fun h => ?_⟩
  have m := h.mul_price (b.inv.entry 2 2)
  rw [inv_row hx (.inl rfl), ite_eq_left rfl, add_zero] at m
  exact ExactPrice.one.low m

lemma factor_dist [ArcTheory] (hx : x ∈ thin) (hp : Price q x) :
    Price q (Atlas.factor x - 1) := by
  rw [← Atlas.factor_zero, ← factor_entry, ← factor_entry]
  exact (base_dist hx hp).fst.entry 2 2

end

lemma rhs_recipe (x : KV 2) (s : M) :
    toRhs x s =
      (-Atlas.factor x / Cal.rt (base x).1.det) •
      EE.rev (base x).1 (base x).1⁻¹ (EE.raise (base x).1 s) := rfl

lemma rhs_sub (x : KV 2) (u v : M) :
    toRhs x (u-v) = toRhs x u - toRhs x v := by
  simp only [rhs_recipe, EE.raise_sub, EE.rev_sub, smul_sub]

section
variable [KerrK.Theory] [Atlas.Geometry]

lemma rhs_cancel (hx : x ∈ thin) (v : M) :
    toRhs x (dens (base x).1 v) = (-Atlas.factor x * 2) • v := by
  have b := base_metric hx
  rw [rhs_recipe, dens, EE.raise_smul, b.lower_raise, EE.rev_smul, b.rev_rev (Fintype.card_fin _),
    smul_smul, mul_comm 2 _, ← mul_assoc, div_mul_cancel₀ _ (base_solid hx).rt.low.ne_zero]

lemma cancel_rhs (hx : x ∈ thin) (v : M) :
    dens (base x).1 (toRhs x v) = (-Atlas.factor x * 2) • v := by
  have b := base_metric hx
  rw [rhs_recipe, dens_smul, dens, b.rev_rev (Fintype.card_fin _), b.raise_lower,
    smul_smul, mul_comm 2 _, ← mul_assoc, div_mul_cancel₀ _ (base_solid hx).rt.low.ne_zero]

lemma rhs_bound (hx : x ∈ thin) {v} (hv : Price q v) : Price q (toRhs x v) := by
  have b := base_solid hx
  have hk : Price q (EE.raise (base x).1 v) :=
    ((b.price.matMul hv).matMul b.price).mono (by rarith)
  have hp : Price q (EE.pair (base x).1⁻¹ (EE.raise (base x).1 v)) :=
    .sum fun i _ => .sum fun j _ => ((b.inv.entry i j).mul (hk.entry i j)).mono (by rarith)
  rw [rhs_recipe]
  exact (((factor_price hx).neg.div b.rt).price.smul
    (hk.sub (((half_price.mul hp).smul b.price).mono (by rarith)))).mono (by rarith)

lemma bound_of_rhs [ArcTheory] [ElemTheory]
    (hx : x ∈ thin) {v} (hv : Price q (toRhs x v)) : Price q v := by
  have h := (base_solid hx).dens_price hv
  rw [cancel_rhs hx] at h
  have u := (factor_price hx).neg.mul two_unit
  have r := (u.low.inv.smul h).mono (show q ≤ _ by rarith)
  rwa [inv_smul_smul₀ u.low.ne_zero] at r

end

/-! ## Lower terms and the frozen coefficient -/

abbrev Data := M × Grad × StateM × KV 4

def lower (d : Data) : M :=
  redLower d.1 d.2.1 d.2.2.1 + sym (EE.christ d.1⁻¹ d.2.1) d.2.2.2 0

def grade (d : Data) : Grade (fun _ : Data => K) where
  ok _ := FairZ 0 d
  zero _ := .zero
  one := .one
  half := .const₀ half_price
  add := FairZ.add
  neg := FairZ.neg
  mul h k := (h.mul k).mono (by rarith)

lemma lower_fair [ArcTheory] {d : Data} (hp : Price 0 d)
    (hg : Low 0 d.1.det) (hb : Low 0 d.2.2.1.1.det) :
    FairZ 0 d lower := by
  let P := grade d
  have m := fair_id hp
  have u : P.mx 0 (fun c => c.1⁻¹) :=
    fun i j => ((m.fst.matrix_inv hg).entry i j).mono (by simp)
  have v : P.dm 0 (fun c => c.2.1) := fun i => (m.snd.fst.apply i).entry
  have b := m.snd.snd.fst
  have t : P.OnMetric 0 (fun c => c.2.2.1) :=
    ⟨⟨b.fst.entry, fun i => (b.snd.fst.apply i).entry,
      fun i j => ((b.snd.snd.apply i).apply j).entry⟩,
      fun i j => ((b.fst.matrix_inv hb).entry i j).mono (by simp)⟩
  have w : P.vec 0 (fun c => c.2.2.2) := m.snd.snd.snd.apply
  have z : P.dv 0 (fun _ => (0 : I → KV 4)) := fun _ _ => P.zero _
  exact .add (.matrix le_rfl (P.redLower m.fst.entry u v t))
    (.matrix le_rfl (P.sym (P.christ u v) w z))

def center : Data := ((base 0).1, (base 0).2.1, base 0, 0)

lemma lower_center [KerrK.Theory] [Atlas.Geometry] [ArcTheory] :
    FairZ 0 center lower := by
  have p := base_price Shadows.zero
  have m := base_solid Shadows.zero
  exact lower_fair (p.fst.pair (p.snd.fst.pair (p.pair .zero))) m.low m.low

/-- Half the leading first-order term after normalization (`Atlas.factor 0 = 1`). -/
def first (dg : Grad) : M :=
  -difZ lower center (0, dg, 0, 0)

section
variable [KerrK.Theory] [Atlas.Geometry] [ArcTheory]

lemma first_add (a b : Grad) : first (a + b) = first a + first b := by
  unfold first
  rw [← neg_add, ← lower_center.holAt.difZ_dir_add]
  simp

lemma first_smul (s : K) (a : Grad) : first (s • a) = s • first a := by
  unfold first
  rw [smul_neg, ← lower_center.holAt.difZ_dir_smul]
  simp

lemma first_price {a} (h : Price q a) : Price q (first a) :=
  ((lower_center.price_difZ (.pair .zero (h.pair (.pair .zero .zero)))).mono (by rarith)).neg

end

/-! ## Reduced curvature -/

abbrev GaugeGrad := I → KV 4

/-- Reduced Ricci minus Λ g; give as input a gauge covector and its partials. -/
def op (b : StateM) (Λ : K) (v : KV 4) (dv : GaugeGrad) (G : StateM) : M :=
  redForm G b + sym (gamma G) v dv - Λ • G.1

def principal (g : M) (H : Hess) : M :=
  (-EE.half : K) • tr g⁻¹ H

def gaugePart (dv : GaugeGrad) : M :=
  Matrix.of fun i j => EE.half * (dv i j + dv j i)

lemma op_parts (b Λ v dv G) :
    op b Λ v dv G =
      principal G.1 G.2.2 + lower (G.1, G.2.1, b, v) + gaugePart dv - Λ • G.1 := by
  have e : sym (gamma G) v dv = sym (gamma G) v 0 + gaugePart dv := by
    ext i j
    simp only [sym, EE.nablaCov, gaugePart, Matrix.add_apply, Matrix.of_apply, Pi.zero_apply,
      ← mul_add]
    congr 1
    abel
  unfold op redForm
  rw [e]
  simp only [principal, lower, neg_smul, gamma]
  abel

lemma gauge_price {dv} (h : Price q dv) : Price q (gaugePart dv) :=
  fun i j => (half_price.mul (((h.apply i).apply j).add ((h.apply j).apply i))).mono (by rarith)

lemma tr_price {H : Hess} (h : Price q g) (d : Price t H) : Price (q+t) (tr g H) :=
  .sum fun i _ => .sum fun j _ => (h.entry i j).smul ((d.apply i).apply j)

lemma Solid.principal_price (h : Solid g) {H} (d : Price q H) : Price q (principal g H) :=
  (half_price.neg.smul (tr_price h.inv d)).mono (by rarith)

lemma principal_sub (g H H') : principal g (H-H') = principal g H - principal g H' := by
  simp only [principal, tr, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma Solid.principal_step [ArcTheory] (h : Solid g) (h' : Solid g')
    (d : Price q (g' - g)) {H} (k : Price t H) :
    Price (q+t) (principal g' H - principal g H) := by
  have e : tr g'⁻¹ H - tr g⁻¹ H = tr (g'⁻¹-g⁻¹) H := by
    simp only [tr, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [principal, principal, ← smul_sub, e]
  exact (half_price.neg.smul (tr_price (fair_sub h.fair_inv h'.fair_inv d) k)).mono (by rarith)

/-! ## Comparing two states -/

/-- Common price side conditions. -/
structure Rates (p q : ℝ) : Prop where
  nonneg : 0 ≤ q
  le : q ≤ hVal
  target : 1.9*hVal ≤ p

lemma Rates.fee_le (h : Rates p q) : fee p q ≤ p - 0.45*q := by
  have d : 0.9*q ≤ min q (0.9*hVal) :=
    le_min (by karith [h.nonneg]) (by karith [h.le])
  unfold fee; karith [d]

lemma Rates.le_fee (_h : Rates p q) : p - q/2 ≤ fee p q := by
  unfold fee; karith [min_le_left q (0.9*hVal)]

scoped macro "rates" h:term : tactic =>
  `(tactic| karith [Rates.nonneg $h, Rates.le $h, Rates.target $h,
    Rates.fee_le $h, Rates.le_fee $h, PatchCalc.h_pos])

/-- Inputs for comparing two states at a point. -/
structure Step (p q : ℝ) (x : KV 2) (Λ : K) (v : KV 4) (dv : GaugeGrad)
    (G G' : StateM) : Prop extends Rates p q where
  thin_mem : x ∈ thin
  coord : Price q x
  cosmo : Price 0 Λ
  gauge : Price (0.8*hVal) v
  gaugeD : Price (-(0.3*q)) dv
  metric : Price (1.8*hVal) (G.1 - (base x).1)
  metricD : Price (0.8*hVal) (G.2.1 - (base x).2.1)
  metricDD : Price (-(0.3*q)) G.2.2
  change₀ : Price (p - 0.12*q) (G'.1 - G.1)
  change₁ : Price (p - 1.12*q) (G'.2.1 - G.2.1)
  change₂ : Price (p - 2.12*q) (G'.2.2 - G.2.2)

def data (x : KV 2) (v : KV 4) (G : StateM) : Data :=
  (G.1, G.2.1, base x, v)

namespace Step
variable [ArcTheory] [KerrK.Theory] [Atlas.Geometry]
  {Λ : K} {v : KV 4} {dv : GaugeGrad} {G G' : StateM}
  (h : Step p q x Λ v dv G G')

include h

lemma solid : Solid G.1 :=
  (base_solid h.thin_mem).move (h.metric.high (by rates h.toRates))

lemma solid' : Solid G'.1 :=
  h.solid.move (h.change₀.high (by rates h.toRates))

omit [ArcTheory] [KerrK.Theory] [Atlas.Geometry] in
lemma solid_step : Price (1.78*q) (G'.1 - (base x).1) :=
  (h.change₀.mono (by rates h.toRates)).sub_trans
    (h.metric.mono (by rates h.toRates))

lemma dist : Price (0.8*q) (data x v G - center) := by
  have m := (base_dist h.thin_mem h.coord).mono (show 0.8*q ≤ _ by rates h.toRates)
  have s := h.gauge.mono (show 0.8*q ≤ _ by rates h.toRates)
  rw [← sub_zero v] at s
  exact ((h.metric.mono (by rates h.toRates)).sub_trans m.fst).pair
    (((h.metricD.mono (by rates h.toRates)).sub_trans m.snd.fst).pair (m.pair s))

lemma lower_bound : FairZ 0 (data x v G) lower := by
  have b := base_price h.thin_mem
  have k : Price 0 G.2.1 := by
    simpa using (h.metricD.mono (by rates h.toRates)).add b.snd.fst
  exact lower_fair (h.solid.price.pair (k.pair (b.pair (h.gauge.mono (by rates h.toRates)))))
    h.solid.low (base_solid h.thin_mem).low

lemma lower_change :
    Price (fee p q)
      (lower (data x v G') - lower (data x v G) - -first (G'.2.1 - G.2.1)) := by
  rw [first, neg_neg]
  refine fair_step lower_center h.lower_bound h.dist (t := p - 1.12*q) ?_ ?_ ?_ ?_ ?_
  · simp only [data, Prod.mk_sub_mk, sub_self]
    exact (h.change₀.mono (by rates h.toRates)).pair (h.change₁.pair (.pair .zero .zero))
  · simp only [data, Prod.mk_sub_mk, sub_self, sub_zero]
    exact (h.change₀.mono (by rates h.toRates)).pair (.pair .zero (.sub .zero .zero))
  all_goals rates h.toRates

lemma principal_change :
    Price (fee p q) (principal G'.1 G'.2.2 - principal G.1 G.2.2 -
      principal (base x).1 (G'.2.2 - G.2.2)) := by
  have m := h.solid.principal_step h.solid' h.change₀ h.metricDD
  have n := (base_solid h.thin_mem).principal_step h.solid' h.solid_step h.change₂
  refine Price.sub_trans ?_ (n.mono (by rates h.toRates))
  rw [principal_sub, sub_sub_sub_cancel_left]
  exact m.mono (by rates h.toRates)

lemma op_bound : Price (-(0.3*q)) (op (base x) Λ v dv G) := by
  rw [op_parts]
  exact (((h.solid.principal_price h.metricDD).add
    ((at_zero_fee h.lower_bound).mono (by rates h.toRates))).add
    (gauge_price h.gaugeD)).sub ((h.cosmo.smul h.solid.price).mono (by rates h.toRates))

lemma op_change :
    Price (fee p q) (op (base x) Λ v dv G' - op (base x) Λ v dv G -
      (principal (base x).1 (G'.2.2 - G.2.2) + -first (G'.2.1 - G.2.1))) := by
  rw [op_parts, op_parts, sub_sub_sub_comm, add_sub_add_right_eq_sub,
    ← smul_sub, sub_right_comm, add_sub_add_comm, add_sub_add_comm]
  exact (h.principal_change.add h.lower_change).sub ((h.cosmo.smul h.change₀).mono
    (by rates h.toRates))

lemma op_delta :
    Price (p - 2.12*q) (op (base x) Λ v dv G' - op (base x) Λ v dv G) := by
  have m := (base_solid h.thin_mem).principal_price h.change₂
  simpa using (h.op_change.mono (by rates h.toRates)).add
    (m.add ((first_price h.change₁).neg.mono (by rates h.toRates)))

variable [ElemTheory]

lemma dens_change :
    let L := op (base x) Λ v dv
    Price (fee p q) (dens G'.1 (L G') - dens G.1 (L G) -
      dens (base x).1 (L G' - L G)) := by
  have m := h.solid.dens_step h.solid' h.change₀ h.op_bound
  have n := (base_solid h.thin_mem).dens_step h.solid' h.solid_step h.op_delta
  refine Price.sub_trans ?_ (n.mono (by rates h.toRates))
  rw [dens_sub, sub_sub_sub_cancel_left]
  exact m.mono (by rates h.toRates)

/-- Density response after conversion using the reference metric. -/
lemma response :
    let L := op (base x) Λ v dv
    Price (fee p q) (toRhs x (dens G'.1 (L G') - dens G.1 (L G)) -
      (Atlas.factor x • tr (base x).1⁻¹ (G'.2.2 - G.2.2) +
        (2 : K) • first (G'.2.1 - G.2.1))) := by
  have m := rhs_bound h.thin_mem h.dens_change
  rw [rhs_sub, rhs_cancel h.thin_mem] at m
  have n := ((factor_price h.thin_mem).neg.mul two_unit).price.smul h.op_change
  rw [smul_sub, smul_add, principal, smul_smul, half_eq,
    show -Atlas.factor x * 2 * -2⁻¹ = Atlas.factor x by karith] at n
  refine m.sub_trans ((n.mono (by rarith)).sub_trans ?_)
  rw [add_sub_add_left_eq_sub, smul_neg, ← neg_smul, ← sub_smul,
    show -(-Atlas.factor x * 2) - 2 = (Atlas.factor x - 1)*2 by karith]
  exact (((factor_dist h.thin_mem h.coord).mul two_unit.price).smul (first_price h.change₁)).mono
    (by rates h.toRates)

end Step

/-! ## From fields to states -/

def gaugeJet (v : KFieldV) (a : KV 4) : GaugeGrad := fun i => D i v a

lemma jet_congr {f f' : KFieldM} {a} (h : f =ᶠ[nhdsZ a] f') : jet f a = jet f' a :=
  Prod.ext (without_expected_type of_eventually_nhdsZ h) (Prod.ext (funext (D_congr h))
    (funext fun i => funext fun j => D_congr (D_germ h j) i))

section
open EE.Spot hiding jac

variable [Cal.ZoomTheory] {f b : KFieldM} {v : KFieldV} {a : KV 4}

lemma dm_eq (hf : HolAt f a) (i) : dm f a i = D i f a :=
  Matrix.ext fun j k => ((Cal.niceM_zoom.mpr hf).difZ_D i j k).symm

lemma dv_eq (hv : HolAt v a) : dv v a = gaugeJet v a :=
  funext fun i => funext fun j => ((Cal.niceV_zoom.mpr hv).difZ_D i j).symm

variable [ArcTheory]

lemma ms_eq (hf : IsMetricAt f a) : ms f a = jet f a := by
  have h := Cal.niceM_zoom.mp hf.nice
  refine Prod.ext rfl (Prod.ext (funext (dm_eq h)) (funext fun i => funext fun j => ?_))
  have e : (fun z => dm f z j) =ᶠ[nhdsZ a] D j f :=
    h.eventually.mono fun _ u => dm_eq u _
  exact (dm_eq ((holAt_D h _).congr e.symm) i).trans (D_congr e _)

lemma density_formula [GaugeTheory] (hf : IsMetricAt f a) (hb : IsMetricAt b a)
    (hv : HolAt v a) (Λ) :
    DeT.redDen Λ (vol f) f b v a =
      dens (jet f a).1 (op (jet b a) Λ (v a) (gaugeJet v a) (jet f a)) := by
  have he : EE.rev (f a) (f a)⁻¹ (DeT.red f b v a) + Λ • f a =
      EE.rev (f a) (f a)⁻¹ (DeT.red f b v a - Λ • f a) := by
    rw [EE.rev_sub, EE.rev_smul, hf.isMetric.rev_self (Fintype.card_fin _), smul_neg,
      sub_neg_eq_add]
  rw [hf.reduced.redDen_eq, he, hf.reduced.red_eq hb (Cal.niceV_zoom.mpr hv),
    ms_eq hf, ms_eq hb, symForm, vs, dv_eq hv]
  rfl

end

/-! ## Passing to the torus chart -/

def up {E : Type} (f : KV 2 → E) (z : KV 4) := f (bot2 z)

lemma bot_at (x : KV 2) : bot2 (atX x) = x := bot2_stack2 _ _

lemma pullG_sub (f g) : pullG (f-g) = pullG f - pullG g := by
  funext z
  simp only [pullG, Pi.sub_apply, mul_sub, sub_mul]

lemma pullS_sub (f g) : pullS (f-g) = pullS f - pullS g := by
  funext z
  simp only [pullS, Pi.sub_apply, mul_sub, sub_mul, smul_sub]

lemma bot_at_hol (a : KV 4) : HolAt bot2 a := ⟨_, (bot_steady a).hol⟩

section

open EE.Spot hiding jac
variable [Atlas.Geometry]

lemma pull_ref (hx : x ∈ thin) : pullG refG x = Atlas.metric (atX x) :=
  metric_chart (atX_domain hx)

lemma up_ref {a} (ha : a ∈ Atlas.domain) : up (pullG refG) a = Atlas.metric a := by
  rw [up, pull_ref ha, Atlas.metric, Atlas.metric, bot_at]

lemma ev_domain {a} (ha : a ∈ Atlas.domain) : ∀ᶠ z in nhdsZ a, z ∈ Atlas.domain :=
  (eventually_high_nhdsZ 0).mono fun _ h => domain_open ha h

lemma chart_nice {a} (ha : a ∈ Atlas.domain) : Cal.niceV Atlas.chart a :=
  Cal.niceV_zoom.mpr ⟨_, chart_hol ha⟩

variable [Cal.ZoomTheory]

lemma chart_jac {a} (ha : a ∈ Atlas.domain) : Cal.Jac Atlas.chart a = Atlas.chartJac a := by
  ext i j
  symm
  refine Eq.trans ?_ ((chart_nice ha).difZ_D j i)
  rw [(chart_hasDifZ ha _).difZ]
  simp

lemma good_chart {a} (ha : a ∈ Atlas.domain) : IsChartAt Atlas.chart a :=
  ⟨chart_nice ha, by rw [chart_jac ha]; exact (chartJac_det_exact ha).low.ne_zero⟩

lemma pull_base {a} (ha : a ∈ Atlas.domain) :
    Atlas.metric =ᶠ[Cal.hood a] EE.Spot.pull Atlas.chart refG := by
  refine (ev_domain ha).mono fun _ hz => ?_
  rw [EE.Spot.pull, jac_self, chart_jac hz]
  exact (metric_chart hz).symm

variable [AxK.Theory]

lemma pull_f {f} (ht : ToricM f) {a} (ha : a ∈ Atlas.domain) :
    up (pullG f) =ᶠ[Cal.hood a] EE.Spot.pull Atlas.chart f := by
  refine (ev_domain ha).mono fun _ hz => ?_
  rw [EE.Spot.pull, jac_self, chart_jac hz]
  exact (G.full_eq (equiv_G.toric ht) hz).symm

lemma pull_v {w v} (hv : KSourceV w v) {a} (ha : a ∈ Atlas.domain) :
    up (pullH v) =ᶠ[Cal.hood a] pullOne Atlas.chart v := by
  have ht : ToricV v := fun y _ => ⟨hv.time y, fun z => hv.axial z y⟩
  refine (ev_domain ha).mono fun _ hz => ?_
  rw [pullOne, jac_self, chart_jac hz]
  exact (H.full_eq (toric_H ht) hz).symm

end

section
variable [Atlas.Geometry] [ArcTheory]
  {w : ℝ} {f s : KFieldM} {Λ : K} {v : KFieldV}

omit [Atlas.Geometry] in
lemma up_hol {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {k : KV 2 → E} (hk : HolAt k x) : HolAt (up k) (atX x) :=
  ((bot_at x).symm ▸ hk : HolAt k (bot2 (atX x))).comp (bot_at_hol _)

omit [ArcTheory] in
lemma pull_sol_hol (hf : KSol w Atlas.spin Λ s v f) (hx : x ∈ thin) :
    HolAt (pullG f) x :=
  G.get_at hx ⟨_, hf.hol _ (tube_belt (point_tube hx))⟩

omit [ArcTheory] in
lemma pull_v_hol (hv : KSourceV w v) (hx : x ∈ thin) : HolAt (pullH v) x :=
  H.get_at hx ⟨_, hv.hol _⟩

omit [ArcTheory] in
lemma pull_ref_hol [KerrK.Theory] (hx : x ∈ thin) : HolAt (pullG refG) x :=
  G.get_at hx ⟨_, ref_hol (tube_rad (point_tube hx))⟩

omit [ArcTheory] [Atlas.Geometry] in
lemma unpush {J A B : M} (hu : IsUnit J.det)
    (e : J * A * Jᵀ = |J.det| • B) : |J.det| • (J⁻¹ * B * J⁻¹ᵀ) = A := by
  rw [← smul_mul_assoc, ← mul_smul_comm, ← e,
    ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul, mul_assoc,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one, mul_one]

open EE.Spot hiding jac
variable [Cal.ZoomTheory] [GaugeTheory] [KerrK.Theory] [AxK.Theory]

lemma chart_density (hf : KSol w Atlas.spin Λ s v f) (hv : KSourceV w v) (hx : x ∈ thin) :
    let V := up (pullH v)
    let u := jet (up (pullG f)) (atX x)
    pullS s x = dens u.1 (op (base x) Λ (V (atX x)) (gaugeJet V (atX x)) u) := by
  have ha := atX_domain hx
  have hc := good_chart ha
  have hb := tube_belt (chart_maps ha)
  have hm := hf.metric _ hb
  have eb := pull_base ha
  have ef := pull_f (fun y hy => hf.toric y (tube_belt hy)) ha
  have m := (hm.pull hc).congr ef.symm
  have r := KerrK.metric_bl (outer (tube_rad (chart_maps ha)))
  have b := (r.pull hc).congr eb.symm
  have vh := up_hol (pull_v_hol hv hx)
  have nv := Cal.niceV_zoom.mpr (show HolAt v (Atlas.chart _) from ⟨_, hv.hol (Atlas.chart (atX x))⟩)
  have volume :
      vol (up (pullG f)) (atX x) = |(jac x).det| * vol f (Atlas.chart (atX x)) := by
    conv_lhs =>
      rw [vol, of_eventually_nhdsZ ef]
      change vol (EE.Spot.pull _ _) _
      rw [vol_pull, chart_jac ha]
    rfl
  have e := (hc.reduced hm ef).redDen_push r nv eb (pull_v hv ha) Λ _ _ volume
  rw [jac_self, chart_jac ha, density_formula m b vh, hf.solves hb] at e
  exact unpush (isUnit_iff_ne_zero.mpr (chartJac_det_exact ha).low.ne_zero) e

end

/-! ## Suppressed variables -/

abbrev Grad₂ := Fin 2 → M

def pad (d : Grad₂) : Grad := stack2 0 d

def grad (u : ProfileM) (x : KV 2) : Grad₂ := fun i => D i u x

def partials (u : ProfileM) : I → ProfileM := stack2 0 (fun i => D i u)

lemma bot_dif (a v : KV 4) : difZ bot2 a v = bot2 v := by
  have h : HasDifZ (fun z => z) a v v := .id
  apply HasDifZ.difZ
  rw [hasDifZ_pi_iff]
  intro i
  fin_cases i
  · exact h.apply 2
  · exact h.apply 3

section
variable [ArcTheory] {u : ProfileM}

lemma D_up {a} (hu : HolAt u (bot2 a)) (i) :
    D i (up u) a = partials u i (bot2 a) := by
  unfold up
  rw [Cal.D_zoom, hu.difZ_comp (bot_at_hol _), bot_dif]
  fin_cases i
  · erw [show bot2 (Pi.single 0 1 : KV 4) = 0 from ext2 rfl rfl]
    exact difZ_dir_zero ..
  · erw [show bot2 (Pi.single 1 1 : KV 4) = 0 from ext2 rfl rfl]
    exact difZ_dir_zero ..
  · erw [show bot2 (Pi.single 2 1 : KV 4) = Pi.single 0 1 from ext2 rfl rfl]; rfl
  · erw [show bot2 (Pi.single 3 1 : KV 4) = Pi.single 1 1 from ext2 rfl rfl]; rfl

lemma DD_up (hu : HolAt u x) (i j) :
    (jet (up u) (atX x)).2.2 i j = partials (partials u j) i x := by
  let a := atX x
  have h : HolAt u (bot2 a) := by rwa [bot_at]
  have e : D j (up u) =ᶠ[nhdsZ a] up (partials u j) :=
    ((bot_at_hol a).contAtZ.tendsto.eventually h.eventually).mono fun _ hz => D_up hz j
  have hj : HolAt (partials u j) (bot2 a) := by
    fin_cases j
    · exact .const _
    · exact .const _
    · exact holAt_D h _
    · exact holAt_D h _
  exact ((D_congr e i).trans (D_up hj i)).trans (congrArg _ (bot_at x))

lemma grad_up (hu : HolAt u x) :
    (jet (up u) (atX x)).2.1 = pad (grad u x) := by
  funext i
  refine (D_up (show HolAt u (bot2 (atX x)) by rwa [bot_at]) i).trans ?_
  rw [bot_at]
  fin_cases i <;> rfl

lemma lap_up [Atlas.Geometry] [KerrK.Theory] (hx : x ∈ thin) (hu : HolAt u x) :
    Atlas.factor x • tr (base x).1⁻¹ (jet (up u) (atX x)).2.2 = lap u x := by
  let row (i : I) := ∑ j, (Atlas.factor x * (base x).1⁻¹ i j) • partials (partials u j) i x
  have r₀ : row 0 = 0 := Finset.sum_eq_zero fun _ _ => smul_zero _
  have r₁ : row 1 = 0 := Finset.sum_eq_zero fun _ _ => smul_zero _
  have ri {i} (hi : i = 2 ∨ i = 3) : row i = partials (partials u i) i x := by
    simp [row, inv_row hx hi]
  simp only [tr, Finset.smul_sum, smul_smul, DD_up hu]
  change ∑ i, row i = _
  rw [Fin.sum_univ_four, r₀, r₁, zero_add, zero_add, ri (.inl rfl), ri (.inr rfl)]
  rfl

lemma jet_sub {f g : KFieldM} {a} (hf : HolAt f a) (hg : HolAt g a) :
    jet f a - jet g a = jet (f-g) a := by
  have h (i) (z) (u : HolAt f z) (v : HolAt g z) :
      D i (f-g) z = D i f z - D i g z := u.difZ_sub v _
  refine Prod.ext rfl (Prod.ext (funext fun i => (h i _ hf hg).symm)
    (funext fun i => funext fun j => Eq.symm ?_))
  have e : D j (f-g) =ᶠ[nhdsZ a] fun z => D j f z - D j g z := by
    filter_upwards [hf.eventually, hg.eventually] with z u v using h j z u v
  exact (D_congr e i).trans ((holAt_D hf j).difZ_sub (holAt_D hg j) _)

end

/-! ## Local formula on an edit of the metric -/

def state (f : KFieldM) (x : KV 2) := jet (up (pullG f)) (atX x)

structure JetPrice (a b c : ℝ) (G : StateM) : Prop where
  val : Price a G.1
  der : Price b G.2.1
  der₂ : Price c G.2.2

variable [ArcTheory]

lemma state_sub {f g} (hf : HolAt (pullG f) x) (hg : HolAt (pullG g) x) :
    state f x - state g x = state (f-g) x := by
  unfold state
  rw [jet_sub (up_hol hf) (up_hol hg), pullG_sub]
  rfl

lemma up_price [Cal.ZoomTheory] {k : ProfileM} {a b c} (hk : Tuned₂ a b c k x)
    (h : c ≤ b) : JetPrice a b c (jet (up k) (atX x)) := by
  have z : Tuned₂ a b c k (bot2 (atX x)) := by rwa [bot_at]
  have m := z.comp (bot_steady _) h
  exact ⟨m.bound, m.der, m.der₂⟩

/-- Usual prices on Poisson profiles and meridian edits. -/
abbrev ProfilePrice (p q : ℝ) (k : ProfileM) (x : KV 2) : Prop :=
  Tuned₂ (p - 0.12*q) (p - 1.12*q) (p - 2.12*q) k x

variable [Atlas.Geometry] [Cal.ZoomTheory] [KerrK.Theory]
  {w : ℝ} {f f' s s' : KFieldM} {Λ : K} {v : KFieldV} {k : ProfileM}

lemma old_price (hx : x ∈ thin) (d : Depth x q) (hf : HolAt (pullG f) x)
    (h : Close (f - refG) v) :
    JetPrice (1.8*hVal) (0.8*hVal) (fee (0.2*hVal) q) (state f x - base x) := by
  have r := pull_ref_hol hx
  have e : state refG x = base x :=
    jet_congr ((ev_domain (atX_domain hx)).mono fun _ ha => up_ref ha)
  rw [← e, state_sub hf r]
  refine up_price ⟨h.metric x hx q d, ?_⟩ ?_
  · rw [pullG_sub]; exact hf.sub r
  · unfold fee
    have m : 0 ≤ min q (0.9*hVal) := le_min (depth_nonneg hx d) (by karith [PatchCalc.h_pos])
    karith [m, PatchCalc.h_pos]

lemma expansion [ElemTheory] [AxK.Theory] [GaugeTheory]
    (hx : x ∈ thin) (d : Depth x q) (hp : 1.9*hVal ≤ p) (hc : Price 0 Λ)
    (hv : KSourceV w v)
    (hf : KSol w Atlas.spin Λ s v f) (hf' : KSol w Atlas.spin Λ s' v f')
    (h : Close (f - refG) v)
    (he : Set.EqOn (pullG (f' - f)) k thin)
    (hk : ProfilePrice p q k x) :
    Price (fee p q)
      (toRhs x (pullS (s'-s) x) - (lap k x + (2 : K) • first (pad (grad k x)))) := by
  have hr : Rates p q := ⟨depth_nonneg hx d, d.2.1, hp⟩
  have ho := old_price hx d (pull_sol_hol hf hx) h
  have e : state f' x - state f x = jet (up k) (atX x) :=
    (state_sub (pull_sol_hol hf' hx) (pull_sol_hol hf hx)).trans
      (jet_congr ((ev_domain (atX_domain hx)).mono fun _ ha => he ha))
  have ht := up_price hk (by rates hr)
  rw [← e] at ht
  let V := up (pullH v)
  have lo : -(0.3*q) ≤ fee (0.2*hVal) q := by
    unfold fee; karith [hr.le, min_le_left q (0.9*hVal)]
  have hg : Tuned (0.8*hVal) (fee (0.2*hVal) q) V (atX x) := by
    apply Tuned.comp _ (bot_steady _)
    rw [bot_at]
    exact ⟨h.gauge x hx q d, pull_v_hol hv hx⟩
  have hess : Price (-(0.3*q)) (state f x).2.2 := by
    have k₀ := (base_price hx).snd.snd
    have m : Price _ ((state f x).2.2 - (base x).2.2) := ho.der₂
    simpa using (m.mono lo).add (k₀.mono (by rates hr))
  have step : Step p q x Λ (V (atX x)) (gaugeJet V (atX x)) (state f x) (state f' x) :=
    ⟨hr, hx, d.1, hc, hg.bound, fun i => (hg.der i).mono lo,
      ho.val, ho.der, hess, ht.val, ht.der, ht.der₂⟩
  rw [pullS_sub, Pi.sub_apply, chart_density hf hv hx, chart_density hf' hv hx,
    ← grad_up hk.hol, ← lap_up hx hk.hol, ← e]
  exact step.response

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Point
