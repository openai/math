module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin.Fingers

/-!
# Weather and window estimates

* Weather: Stability of background tests in a window
* Strings: Geometry and leading phase for calibration
* Socket: Modulation and the socket multiplier
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Weather: Stability of background tests in a window

Given nominal pointwise accuracy, volume and widths, the
WKB background conditions persist under weather perturbations.
Their different widths are treated individually for jet bounds.
-/

section

open Raw Axis ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Nominal tests in a window and cost assumptions. -/
structure Temperate (w : Window) (c : ℝ) (Λ : KC) (f : MF) : Prop where
  good : w.Good
  bounds : w.Bounds c
  value : PriceOn w.S w.target (w.metric f - w.m)
  volume : Set.EqOn (w.volume f) w.vol w.S
  det (z) : z ∈ w.S →
    (f (w.chart z)).det.re < 0 ∧ (f (w.chart z)).det.im = 0
  thick : w.Thick (w.metric f)
  lambda : Price (-2 * w.rate - w.fee) (Λ / w.scale)

namespace Temperate

variable {z : K4} {u v f : MF}

section
open EE.Spot

/-- Matrix jet prices through order two. -/
structure Estimates (z : K4) (u : MF) (p q r : ℝ) : Prop where
  hol (i j) : HolAt (fun x => u x i j) z
  price : Price p (u z)
  first : Price q (dm u z)
  second : Price r (ddm u z)

variable {p q r : ℝ}

theorem Estimates.mono (h : Estimates z u p q r) {s t b}
    (l : s ≤ p) (m : t ≤ q) (n : b ≤ r) : Estimates z u s t b :=
  ⟨h.hol, h.price.mono l, h.first.mono m, h.second.mono n⟩

private abbrev e (a : Fin 4) : K4 := Pi.single a 1

private theorem pe (a) : Price 0 (e a) := by
  intro b; unfold e
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

private theorem dm_iter (a i j) :
    dm u z a i j = iterZ 1 (fun x => u x i j) z (fun _ => e a) := rfl

private theorem ddm_iter (a b i j) :
    ddm u z a b i j = iterZ 2 (fun x => u x i j) z ![e a, e b] := rfl

variable [ArcTheory]

theorem dm_add (hu : ∀ i j, HolAt (fun x => u x i j) z) (hv : ∀ i j, HolAt (fun x => v x i j) z) :
    dm (u + v) z = dm u z + dm v z := by
  funext a
  apply Matrix.ext; intro i j
  rw [Pi.add_apply, Matrix.add_apply, dm_iter, dm_iter, dm_iter]
  exact (hu i j).iterZ_add (hv i j) ..

theorem Estimates.add (h : Estimates z u p q r) (k : Estimates z v p q r) :
    Estimates z (u + v) p q r := by
  have d : ddm (u + v) z = ddm u z + ddm v z := by
    funext a b
    apply Matrix.ext; intro i j
    rw [Pi.add_apply, Pi.add_apply, Matrix.add_apply, ddm_iter, ddm_iter, ddm_iter]
    exact (h.hol i j).iterZ_add (k.hol i j) ..
  exact ⟨fun i j => (h.hol i j).add (k.hol i j), h.price.add k.price,
    (dm_add h.hol k.hol).symm ▸ h.first.add k.first, d.symm ▸ h.second.add k.second⟩

theorem estimates (h : Hol u (disc r z)) (k : ∀ y ∈ disc r z, Price p (u y)) :
    Estimates z u p (p - r) (p - 2 * r) := by
  refine ⟨fun i j => (h.entryZ i j).atZ ⟨_, .rfl⟩, k z mem_disc_self, ?_, ?_⟩
  · intro a i j
    rw [dm_iter]
    exact ((h.entryZ i j).price_iterZ_disc' (fun y hy => (k y hy).entry i j)
      mem_disc_self 1 (fun _ => pe a)).mono (by push_cast; linarith)
  · intro a b i j
    rw [ddm_iter]
    have d : Price 0 ![e a, e b] := by intro i; fin_cases i <;> exact pe _
    exact ((h.entryZ i j).price_iterZ_disc' (fun y hy => (k y hy).entry i j)
      mem_disc_self 2 d).mono (by push_cast; linarith)

theorem dif_sum (f : K4 → K4) (a : HolAt f z) (v : K4) :
    difZ f z v = ∑ j, v j • difZ f z (Pi.single j 1) := by
  have s : ∑ j, v j • e j = v := by
    funext i
    simp [Finset.sum_apply, e, Pi.single_apply]
  have e := congrArg a.difZLinear s
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e.symm

end

variable {w : Window} {c : ℝ} {Λ : KC} (h : Temperate w c Λ f)

include h

theorem rate_speed : w.rate + w.slack ≤ w.speed := by
  have a := h.good.speed
  split at a
  · linarith only [a, h.good.rate]
  · exact a

theorem slack_fee : w.fee ≤ w.slack := by
  unfold Window.slack; linarith only [h.good.fee]

theorem fee_le : w.fee ≤ c := by
  linarith only [h.slack_fee, h.rate_speed, h.good.rate, h.bounds.speed]

theorem cost_pos : 0 < c := h.good.fee.trans_le h.fee_le

theorem rate_le : w.rate ≤ c := by
  linarith only [h.rate_speed, h.slack_fee, h.good.fee, h.bounds.speed]

theorem target_limits : 0 ≤ w.target ∧ w.target ≤ 2 * c := by
  unfold Window.target
  split <;> constructor <;>
    linarith only [h.rate_speed, h.slack_fee, h.good.rate, h.good.fee, h.bounds.speed]

variable [ArcTheory]

variable (hz : z ∈ w.S)
include hz

theorem jac_price (v : K4) (a : Price 0 v) : Price (-c) (difZ w.chart z v) := by
  have d := (h.good.chart.thick _ hz).atZ ⟨_, .rfl⟩
  rw [dif_sum _ d]
  apply Price.sum
  intro j _
  have p : Price (-c) (difZ w.chart z (e j)) := by
    intro i
    rw [← ((d.hasDifZ _).apply i).difZ]
    exact price_ofK_iff.mp ((h.bounds.jac _ hz).entry i j)
  simpa only [zero_add] using (a.apply j).smul p

/-- Pulling a narrow disturbance to the boosted window, and
pricing its jets just from width and pointwise price. -/
theorem shock (t : ℝ) (big : 1000 * c ≤ t) (a : Hol u (disc t (w.chart z)))
    (b : ∀ y ∈ disc t (w.chart z), Price (10 * t) (u y)) :
    Estimates z (w.metric u) (1000 * c) (1000 * c) (1000 * c) := by
  have p := h.cost_pos
  have d := disc_anti (x := z)
    (show w.rate ≤ t + c by linarith only [big, p, h.rate_le])
  have r := (h.good.chart.thick _ hz).mono d
  have j := (h.good.jac.thick _ hz).mono d
  have stays := Set.Subset.trans d (h.good.wide z hz)
  have move : Set.MapsTo w.chart (disc (t + c) z) (disc t (w.chart z)) := by
    intro y hy
    have m := r.high_sub_of_difZ (fun y hy => h.jac_price (stays hy))
      hy mem_disc_self (mem_disc.mp hy)
    rw [show -c + (t + c) = t by ring] at m
    exact m
  have hol : Hol (w.metric u) (disc (t + c) z) :=
    (Hol.const w.scale).smul' ((j.transposeZ.matMulZ (a.comp r move)).matMulZ j)
  have jet := estimates hol (fun y hy =>
    let l := h.bounds.jac _ (stays hy)
    h.bounds.scale.smul ((l.transposeZ.matMul (b _ (move hy))).matMul l))
  apply jet.mono <;> linarith only [big, p]

omit h hz [ArcTheory] in
theorem metric_add (u v) : w.metric (u + v) = w.metric u + w.metric v := by
  funext z
  simp only [Window.metric, Pi.add_apply, mul_add, add_mul, smul_add]

theorem shift [Request] [Design] [Forecast] {m : Menu} {s : Skin m}
    (cost : c ≤ s.cost) (d : s.Shift (w.chart z) u) :
    Estimates z (w.metric u) (1000 * c) (1000 * c) (1000 * c) := by
  induction d with
  | @localZero g l =>
    obtain ⟨t, ht⟩ := l
    have n := (disc_anti (le_max_left t (1000 * c))).trans ht
    refine h.shock hz _ (le_max_right ..) ((Hol.const 0).congr fun _ hy => Eq.symm (n hy)) ?_
    intro y hy
    have e : g y = 0 := n hy
    rw [e]; exact .zero
  | shock t a b p =>
    exact h.shock hz t (by linarith only [a, cost]) b p
  | add _ _ i j => rw [metric_add]; exact i.add j

variable {g : MF}
variable (d : Estimates z (w.metric (g - f)) (1000 * c) (1000 * c) (1000 * c))

include d

/-- Difference of actual boosted metric and model. -/
theorem delta : Estimates z (w.metric g - w.m) w.target
    (w.target - w.rate) (w.target - 2 * w.rate) := by
  have h₀ := estimates ((h.thick z hz).sub (h.good.m z hz))
    (fun y hy => h.value y (h.good.wide z hz hy))
  have e : w.metric g - w.m = w.metric (g - f) + (w.metric f - w.m) := by
    rw [← add_sub_assoc, ← metric_add, sub_add_cancel]
  rw [e]
  apply Estimates.add _ h₀
  apply d.mono <;> linarith only [h.target_limits.2, h.cost_pos, h.good.rate]

omit d in
theorem model : Estimates z w.m (-w.fee) (-w.fee - w.rate) (-w.fee - 2 * w.rate) :=
  estimates (h.good.m z hz) (fun y hy => h.good.light_m y (h.good.wide z hz hy))

theorem full : Estimates z (w.metric g) (-w.fee) (-w.rate - w.fee) (-2 * w.rate - w.fee) := by
  rw [← sub_add_cancel (w.metric g) w.m]
  apply Estimates.add
  · apply (h.delta hz d).mono <;> linarith only [h.target_limits.1, h.good.fee]
  · apply (h.model hz).mono <;> linarith only

theorem first (q : w.secular) :
    Price w.slack (EE.Spot.dm (w.metric g) z - EE.Spot.dm w.m z) := by
  have k := h.delta hz d
  have e := dm_add k.hol (h.model hz).hol
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]
  apply k.first.mono
  rw [Window.target, ite_eq_left q]
  linarith only [h.rate_speed, h.good.fee, h.slack_fee]

/-! ### Volumes -/

omit h hz d [ArcTheory] in
private theorem volume_sq (a : (g (w.chart z)).det.re < 0) :
    w.volume g z ^ 2 = -(w.metric g z).det := by
  have p : 0 < (-(g (w.chart z)).det).re := by simpa
  simp only [Window.volume, vol, mul_pow, KC.sq_sqrt p, Window.metric, Matrix.det_smul,
    Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin]
  ring

/-- Square comparison by determinant Lipschitz on a disc. -/
private theorem det_delta :
    Price (900 * c) ((w.metric g z).det - (w.metric f z).det) := by
  let x := w.metric g z
  let y := w.metric f z
  have cx : Price (-c) x := (h.full hz d).price.mono (neg_le_neg h.fee_le)
  have e : Price (1000 * c) (x - y) := by
    have E := metric_add (w := w) (g - f) f
    rw [sub_add_cancel] at E
    unfold x y
    rw [E, Pi.add_apply, add_sub_cancel_right]
    exact d.price
  have b : y ∈ disc (-c) x :=
    mem_disc.mpr (e.sub_symm.high (by linarith only [h.cost_pos]))
  have t (a) (ha : a ∈ disc (-c) x) : Price (-c) a := by
    rw [← sub_add_cancel a x]
    exact (mem_disc.mp ha).price.add cx
  have q := Hol.id.detZ.price_sub_disc (fun a ha => (t a ha).detZ) mem_disc_self b e
  exact q.mono (by simp only [Fintype.card_fin]; push_cast; linarith only [h.cost_pos])

omit d [ArcTheory] in
/-- Both determinants are on the negative-real side; before multiplying
by common boost factors, the nominal volume is positive real. -/
private theorem vol_sum (a : (g (w.chart z)).det.re < 0) :
    Low w.fee (w.volume g z + w.volume f z) := by
  let u := vol g (w.chart z)
  let v := vol f (w.chart z)
  have p : 0 < u.re := KC.sqrt_re_pos (by simpa)
  have q : 0 < v.re := KC.sqrt_re_pos (by simpa using (h.det _ hz).1)
  have m : v.im = 0 := by
    unfold v
    rw [vol, KC.sqrt_im]
    simp [(h.det _ hz).2]
  have e : (v.re : KC) = v := KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans m.symm)
  have b : v.abs = v.re := by
    rw [← e, KC.abs_ofK, KC.ofK_re, abs_of_pos q]
  have d : v.abs ≤ (u + v).abs :=
    b.trans_le ((show v.re ≤ (u + v).re by rw [KC.add_re]; exact le_add_of_nonneg_left p.le).trans
      ((le_abs_self _).trans (KC.abs_re_le_abs _)))
  have t := (h.good.light_inv_vol _ hz).inv (inv_ne_zero (h.good.vol z hz))
  rw [neg_neg, inv_inv, ← h.volume hz] at t
  apply low_norm_iff.mp
  refine t.norm.of_abs_le ?_
  rw [abs_of_nonneg (KC.abs_nonneg _), abs_of_nonneg (KC.abs_nonneg _)]
  unfold Window.volume
  rw [← mul_add, KC.abs_mul, KC.abs_mul (_ ^ 2 * _) (_ + _)]
  exact mul_le_mul_of_nonneg_left d (KC.abs_nonneg _)

theorem volume_price (a : (g (w.chart z)).det.re < 0) :
    Price w.target (w.volume g z - w.vol z) := by
  rw [← h.volume hz]
  have r := h.vol_sum hz a
  have s := (h.det_delta hz d).neg
  rw [neg_sub, ← neg_sub_neg, ← volume_sq a, ← volume_sq (h.det _ hz).1,
    sq_sub_sq] at s
  have t := s.div r
  rw [mul_div_cancel_left₀ _ r.ne_zero] at t
  exact t.mono (by linarith only [h.target_limits.2, h.cost_pos, h.fee_le])

end Temperate

open T.Glide

/-- The window tests survive weather perturbations. -/
theorem Temperate.weather [Request] [Design] [Forecast] [ArcTheory]
    {m : Menu} {s : Skin m} {a : Ann K} {w : Window} {Λ : KC} {g : MF}
    (h : Temperate w s.cost Λ (nominal a)) (e : s.Weather a g)
    (hs : Set.MapsTo w.chart w.S s.site) : w.Fits Λ g := by
  have d := fun z (hz : z ∈ w.S) => h.shift hz le_rfl (e.shift (hs hz))
  exact {
    value := fun z hz => (h.delta hz (d z hz)).price
    volume := fun z hz => h.volume_price hz (d z hz) (e.negative _)
    first := fun z hz => (h.full hz (d z hz)).first
    second := fun z hz => (h.full hz (d z hz)).second
    lambda := h.lambda
    dg := fun q z hz => h.first hz (d z hz) q
  }

end

/-!
## Strings: Geometry and leading phase for calibration

Model, carrier, pullbacks of the actual metric, and cost estimates.
For a complete good-window check, one needs additional socket and
rail tests.
-/

section
namespace Skin

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

variable [Pen.Press] [Camera] [E.Size]
variable {s : Skin m} {p : Concert m} {i : Mode m K} {z : K4}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i
local notation "v" => s.view r
local notation "a" => s.boost r z
local notation "payload₀" => s.palm i z
local notation "reading₀" => s.finger i z
local notation "readFee" => s.reading i

namespace Act

omit [E.Size]
variable (g : s.Act p)
include g

theorem podium_cost (h) : s.podium h ≤ s.cost :=
  (g.podium_le h).trans (by eprice [g.pos])

theorem focus : s.kit.Focus s.cost where
  pos h := ⟨(g.rack h).pos.lifts, fun x => ((g.rack h).pos.hol x).mono
    (fun _ hx => (mem_disc.mp hx).mono (g.podium_cost h))⟩
  hinge h := ⟨(g.rack h).hinge.lifts, fun x => ((g.rack h).hinge.hol x).mono
    (fun _ hx => (mem_disc.mp hx).mono (g.podium_cost h))⟩

theorem project [TransferTheory] [FilterTheory] : s.kit.Lace :=
  g.copy.elim fun _ c' => g.lace c' g.focus

end Act

namespace Playing
open Ultra
variable (g : s.Playing p i)
include g

/-- Raw liftability, here only the remaining pointwise fields.
These are before any window-entry test. -/
theorem lift_cell [TransferTheory] [FilterTheory] :
    Lifts (w).h ∧ Lifts (w).u ∧ Lifts (w).amp ∧ Lifts (w).b := by
  obtain ⟨u, t, p⟩ := g.project
  obtain ⟨d, hd⟩ := Reps.exists_reads i
  let q : Hy (Score m ℝ) := score (Clock.freqR (Clock.labelsR d))
  have rk : (r).Key q := (Kit.Project.key (Clock.latticeReads_labelsR g.int hd)).1
  obtain ⟨b, hb⟩ := (v).warp_lifts
  let f : Hy (K4R → Axis.Pixel ℂ) := fun x => u.cellR t q (b x)
  exact ⟨⟨fun x => (f x).h, fun _ _ _ hx => (p.cell rk (hb trivial hx)).h⟩,
    ⟨fun x => (f x).u, fun _ _ _ hx => (p.cell rk (hb trivial hx)).u⟩,
    ⟨fun x => (f x).amp, fun _ _ _ hx => (p.cell rk (hb trivial hx)).amp⟩,
    ⟨fun x => (f x).b, fun _ _ _ hx => (p.cell rk (hb trivial hx)).b⟩⟩

theorem age_cost : 4 * s.age r + 6 * s.fineFee ≤ s.cost ∧
    5 * s.age r ≤ s.cost := by
  constructor
  · exact (add_le_add_left (mul_le_mul_of_nonneg_left (g.age_hi r) (by norm_num)) _).trans
      (by eprice [g.pos])
  · exact (mul_le_mul_of_nonneg_left (g.age_hi r) (by norm_num)).trans (by eprice [g.pos])

theorem age_target : (w).target ≤ s.age r - 5 * s.fineFee :=
  le_sub_iff_add_le.mpr ((add_le_add_right (by eprice [g.pos]) _).trans
    ((g.age_exact r).price_iff.mp g.beta_target))

theorem size_price : Price 0 (v).size :=
  (((g.age_exact r).price.mul g.unit_price).pow 2).mono (by
    push_cast
    linarith only [(g.setup r).gap, (g.setup r).fee])

theorem size_low : Low s.cost (v).size :=
  (((g.age_exact r).low.mul g.unit_low).pow 2).mono (by
    push_cast
    linarith only [(g.setup r).gap, (g.setup r).fee, g.age_cost.1])

end Playing

open ZoomCalc.KC

omit [Request] [Design] [Forecast] [Pen.Press] [Camera] [E.Size] in section

theorem phasor {u : KC} (h : u * star u = 1) : ExactPrice 0 u := by
  have t : u.normSq = 1 := by simpa using congrArg KC.re ((mul_conj u).symm.trans h)
  have e : u.abs = 1 := by rw [KC.abs, t, K.sqrt_one]
  exact ⟨price_norm_iff.mp (e.symm ▸ Price.one), low_norm_iff.mp (e.symm ▸ ExactPrice.one.low)⟩

private theorem map_lifts {f : K4 → Geo.Mat K} {U} (h : LiftsOn f U) :
    LiftsOn (fun x => cmat (f x)) U :=
  .matrix fun j k => (h.entry j k).ofK

end

omit [Pen.Press] [Camera] in
theorem scale_eq : (w).scale = ofK (v).size⁻¹ := rfl

namespace Playing

variable (g : s.Playing p i)
include g

theorem inv_scale_price : Price 0 (w).scale⁻¹ := by
  rw [scale_eq, ofK_inv, inv_inv]
  exact g.size_price.ofK

theorem fluid_chart : (w).Fluid (w).chart where
  thick := g.thick (fun _ q => q.chart)
  lifts := (g.setup r).hit.lifts.mono (Set.subset_univ _)

variable [ArcTheory]

theorem jac_eq : (w).jac = fun z => cmat ((v).jac z) := by
  funext z
  apply Matrix.ext
  intro j k
  simp only [cmat, Matrix.map_apply, (g.setup r).derivative]
  rfl

theorem pull_nominal : (w).metric (nominal p.A) = fun z => cmat ((v).metric p.A.gCart z) := by
  funext z
  simp only [Window.metric, View.metric, g.jac_eq, scale_eq, cmat_smul, cmat_mul]
  rfl

end Playing

namespace Local

variable (g : s.Local p i z)
include g

theorem vol_exact : ExactPrice 0 ((w).vol z) := g.seen.signed_exact.ofK

theorem det_low : Low s.cost ((v).jac z).det := g.seen.det.mono g.age_cost.1

theorem negative : (nominal p.A ((w).chart z)).det.re < 0 ∧
    (nominal p.A ((w).chart z)).det.im = 0 := by
  change (cmat _).det.re < 0 ∧ (cmat _).det.im = 0
  rw [← c_det, ofK_re, ofK_im]
  exact ⟨g.seen.facet.negative, rfl⟩

variable [ArcTheory]

theorem close_metric : Price (w).target (((w).metric (nominal p.A) - (w).m) z) := by
  rw [Pi.sub_apply, g.pull_nominal]
  have h := (g.seen.error.mono g.age_target).cmat
  rw [cmat_sub] at h
  exact h

theorem jac_ne : ((w).jac z).det ≠ 0 := by
  rw [g.jac_eq, ← c_det]
  exact g.det_low.ofK.ne_zero

theorem volume : (w).volume (nominal p.A) z = (w).vol z := by
  rw [Window.volume, Raw.vol, g.jac_eq, ← c_det, scale_eq]
  change _ * (-(cmat _).det).sqrt = ofK ((v).signed z)
  rw [← c_det, ← ofK_neg, sqrt_ofK (by exact neg_pos.mpr g.seen.facet.negative)]
  rw [g.seen.vol, ofK_mul, ofK_mul, ofK_pow]
  rfl

variable [TransferTheory] [FilterTheory]

theorem jac_width : Hol (w).jac payload₀ := by
  rw [g.jac_eq]
  exact g.patch.jac_width.cmat

theorem nominal_width : Hol ((w).metric (nominal p.A)) payload₀ := by
  rw [g.pull_nominal]
  exact g.patch.metric.cmat

end Local

/-! ## Leading tone -/

omit [Pen.Press] [Camera] in
theorem k_eq : (w).k z = cvec ((s.b.freq r)⁻¹ •
    (((v).jac z)ᵀ *ᵥ s.b.mom r (r).leading ((w).chart z))) := rfl

namespace Local

variable (g : s.Local p i z)
include g

theorem close_k : Price (w).target (((w).k - (w).p) z) := by
  have h := ((g.holds.boosts _ g.lit (g.live _)).mono g.target_tol).cvec
  rw [cvec_sub] at h
  exact h

theorem unit_tone (d) :
    s.b.tone r d ((w).chart z) * star (s.b.tone r d ((w).chart z)) = 1 :=
  (g.tone d).live_unit _ (g.live d)

theorem e_exact : ExactPrice 0 ((w).e z) := phasor (g.unit_tone _)

theorem phase (q : (r).sec) :
    (w).e z = s.b.sing r true (r).anchor a := by
  change s.b.tone r (r).leading _ = _
  rw [leading_of_sec q, Roll.tone, show (r).active true = _ from single_of_sec q,
    Finset.prod_singleton]
  exact (g.tone true).voice _ _ g.lit

theorem tone_hol (d) : HolAt (s.b.tone r d) ((w).chart z) :=
  ⟨_, (g.tone _).live_width _ (g.live d)⟩

theorem chart_hol : HolAt (w).chart z := ⟨_, g.fluid_chart.thick z g.here⟩

variable [ArcTheory]

theorem e_hol : HolAt (w).e z := (g.tone_hol _).comp g.chart_hol

theorem chart_col (j) : HasDifZ (w).chart z (Pi.single j 1) (((v).jac z).col j) := by
  refine (g.chart_hol.hasDifZ _).congr_value (funext fun n => ?_)
  rw [Matrix.col_apply, (g.setup r).derivative]
  exact (g.chart_hol.difZ_apply n _).symm

theorem d_e (j) : Cal.D j (w).e z = I * (w).n * (w).k z j * (w).e z := by
  refine ((g.chart_col j).comp (g.tone_hol (r).leading)).difZ.trans ?_
  rw [(g.tone _).live_diff _ (g.live _), dotProduct_comm, k_eq]
  rw [cvec_apply, Pi.smul_apply, smul_eq_mul, ofK_mul, ofK_inv]
  change _ = _ * ((w).n⁻¹ * _) * _
  rw [mul_assoc _ (w).n, mul_inv_cancel_left₀ g.n_exact.ne_zero]
  rfl

theorem mom_width (d) : Hol (fun y => s.b.mom r d ((w).chart y)) reading₀ :=
  ((g.tone d).live_hol _ (g.live d)).comp (g.chart.mono g.finger_palm)
    (g.finger_maps g.reading_breadth)

theorem k_width [TransferTheory] [FilterTheory] : Hol (w).k reading₀ := by
  have j := g.patch.jac_width.mono g.finger_palm
  rw [show (w).k = _ from funext fun _ => k_eq]
  exact ((Hol.const _).smul (j.transposeZ.mulVecZ (g.mom_width _))).cvec

end Local

/-! ## Good window -/

namespace Playing

variable (g : s.Playing p i)
include g

theorem lifts_e : LiftsOn (fun z => ((w).e z)⁻¹) (w).S :=
  ((g.tone _).lifts.comp g.fluid_chart.lifts (fun _ _ => trivial)).inv
    (fun _ hz => (g.point hz).e_exact.ne_zero)

theorem lambda_price {Λ} (h : Λ ∈ s.Λ) :
    Price (-2 * (w).rate - (w).fee) (Λ / (w).scale) := by
  rw [div_eq_mul_inv]
  exact ((g.lambda.2 _ h).mul g.inv_scale_price).mono (by
    change -2 * (w).rate - s.fee ≤ _
    linarith only [g.rate_pos])

variable [ArcTheory]

theorem bounds : (w).Bounds s.cost where
  speed := g.speed_le
  scale := g.size_low.inv.ofK
  scale_inv := g.inv_scale_price.mono (neg_nonpos.mpr g.cost_pos.le)
  e _ hz := (g.point hz).e_exact.price.mono (neg_nonpos.mpr g.cost_pos.le)
  e_inv _ hz := (g.point hz).e_exact.low.inv.mono (neg_le_neg g.cost_pos.le)
  jac _ hz := by
    rw [g.jac_eq]
    exact (g.point hz).seen.jac.cmat.mono (by eprice [g.pos])
  jac_inv z hz := by
    simp only [g.jac_eq, ← cmat_inv]
    exact (g.point hz).seen.inv_jac.cmat.mono (by linarith only [g.age_cost.2])

variable [TransferTheory] [FilterTheory]

theorem fluid_jac : (w).Fluid (w).jac where
  thick := g.thick (fun _ l => l.jac_width)
  lifts := by
    rw [g.jac_eq]
    exact (map_lifts (g.setup r).jac.lifts).mono (Set.subset_univ _)

theorem fluid_jac_inv : (w).Fluid (fun z => ((w).jac z)⁻¹) := by
  simp only [g.jac_eq, ← cmat_inv]
  exact ⟨g.thick (fun _ l => l.patch.jac_inv_width.cmat),
    (map_lifts (g.setup r).jac_inv_lifts).mono g.in_dome⟩

theorem lifts_inv_vol : LiftsOn (fun z => ((w).vol z)⁻¹) (w).S :=
  ((g.setup r).signed_lifts.ofK.mono g.in_dome).inv
    (fun _ hz => (g.point hz).vol_exact.ne_zero)

theorem weather_of (good : (w).Good) {G} (e : s.Weather p.A G)
    {Λ} (h : Λ ∈ s.Λ) : (w).Fits Λ G :=
  Temperate.weather {
    good := good
    bounds := g.bounds
    value _ hz := (g.point hz).close_metric
    volume _ hz := (g.point hz).volume
    det _ hz := (g.point hz).negative
    thick := g.thick (fun _ l => l.nominal_width)
    lambda := g.lambda_price h
  } e (fun _ hz => (g.point hz).site)

omit [ArcTheory] [TransferTheory] [FilterTheory] in
private theorem light {Y : Type} [Prices Y] {f : K4 → Y}
    (h : ∀ z, s.Local p i z → Price 0 (f z)) : (w).Light f :=
  fun _ hz => (h _ (g.point hz)).mono (neg_nonpos.mpr g.fee_pos.le)

omit [ArcTheory] [TransferTheory] [FilterTheory] in
private theorem light_inv {f : K4 → KC} (h : ∀ z, s.Local p i z → Low 0 (f z)) :
    (w).Light (fun z => (f z)⁻¹) :=
  fun _ hz => (h _ (g.point hz)).inv.mono (neg_le_neg g.fee_pos.le)

/-- Good except socket and rail tests, taken as hypotheses here. -/
theorem good_of [ElemTheory] [SW.Theory]
    (socket : (w).secular → ∀ z ∈ (w).S, (w).rail z = none →
      (w).socket z ≠ 0 ∧ Price (-(w).fee) ((w).socket z))
    (rail : (w).secular → ∀ z ∈ (w).S, ∀ b, (w).rail z = some b →
      b.Good (w).fee (w).S z) :
    (w).Good where
  fee := g.fee_pos
  rate := g.rate_pos.le
  speed := g.le_speed
  wide := g.wide_window
  chart := g.fluid_chart
  jac_good _ hz := (g.point hz).jac_ne
  jac := g.fluid_jac
  jac_inv := g.fluid_jac_inv
  scale := by rw [scale_eq, ofK_inv]; exact inv_ne_zero g.size_low.ofK.ne_zero
  n := g.n_exact.ne_zero
  price_n := g.n_exact.price
  price_inv_n := by simpa only [neg_neg] using g.n_exact.low.inv
  e _ hz := (g.point hz).e_exact.ne_zero
  lifts_inv_e := g.lifts_e
  hol_e _ hz := (g.point hz).e_hol
  d_e _ hz := (g.point hz).d_e
  k _ hz := (g.point hz).k_width.mono g.disc_finger
  close_k _ hz := (g.point hz).close_k
  setup _ hz := (g.point hz).gauge_setup
  m := g.thick (fun _ l => l.sight.m_form)
  u := g.thick (fun _ l => l.sight.u)
  p := g.thick (fun _ l => l.sight.momentum)
  light_m := g.light (fun _ l => l.m_price)
  light_u := g.light (fun _ l => l.u_price)
  light_p := g.light (fun _ l => l.p_price)
  light_v := g.light (fun _ l => l.v_price)
  vol _ hz := (g.point hz).vol_exact.ne_zero
  light_vol := g.light (fun _ l => l.vol_exact.price)
  light_inv_vol := g.light_inv (fun _ l => l.vol_exact.low)
  fine _ _ := g.fine _
  light_taper := g.light (fun _ _ => (g.cut _).ofK)
  virtual q _ hz := ((g.point hz).virtual q).ne_zero
  light_inv_q q := g.light_inv (fun _ l => l.virtual q)
  null q _ _ := g.null q
  frame q _ hz := (g.point hz).frame q
  h _ := ⟨g.thick (fun _ l => l.sight.h), g.lift_cell.1.mono (Set.subset_univ _)⟩
  amp _ := g.thick (fun _ l => l.sight.amp)
  inv_amp _ := ⟨g.thick (fun _ l => l.sight.inv_amp),
    (g.lift_cell.2.2.1.mono (Set.subset_univ _)).inv (fun _ hz => (g.point hz).amp_exact.ne_zero)⟩
  amp_ne _ _ hz := (g.point hz).amp_exact.ne_zero
  b_ne q _ hz := ((g.point hz).b_exact q).ne_zero
  lifts_u _ := g.lift_cell.2.1.mono (Set.subset_univ _)
  lifts_inv_vol _ := g.lifts_inv_vol
  lifts_b _ := g.lift_cell.2.2.2.mono (Set.subset_univ _)
  light_amp _ := g.light (fun _ l => l.amp_exact.price)
  light_inv_amp _ := g.light_inv (fun _ l => l.amp_exact.low)
  light_b q := g.light (fun _ l => (l.b_exact q).price)
  light_h _ := g.light (fun _ l => l.h_price)
  fineTT _ _ _ := g.fineTT _
  lifts_fineTT _ := .const _
  socket := socket
  rail := rail

end Playing
end Skin
end

/-!
## Socket: Modulation and the socket multiplier

We strip a second carrier ('modulation') after the leading tone.
In plugged cases:

* the modulation frequency along the ruling drives TT;
* the preprogrammed frequency (`Kit.drive`) is a sufficiently precise
  approximation;
* this driver dominates the final remaining costs, including payload width.

We assume the xi clock plays correctly in the extra-clock case,
encoded here in a criterion: width, and differential precision
relative to the preprogrammed frequency along the ruling.
-/

namespace Skin

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

/-- Nominal inverse for motion at frequency `Ω`. -/
def mute (Ω : K) : KC := -KC.I * (Ω : KC)⁻¹

section
variable (s : Skin m)

/-- Tests on the extra clock when in use through a ruling. -/
structure Whistles (η : K) (h : Hue m) (a : Coord K) : Prop where
  unit :
    let u := s.xi η ((s.b.chart h).pos a)
    u * star u = 1
  hol : Hol (s.xi η) (disc s.baseWidth ((s.b.chart h).pos a))
  low : η ≠ 0 → Low (-(s.f * (db m * 2.2))) (η * s.kit.torque h a)
  along : η ≠ 0 →
    let x := (s.b.chart h).pos a
    Price (10^9 * s.fee) (mute (η * s.kit.torque h a) *
      difZ (s.xi η) x ((s.b.jac h a).col 3) - s.xi η x)

/-- Extra clock criterion. -/
def WhistleOK : Prop :=
  ∀ η, IntK η → s.band η → ∀ h, s.enjoys h →
    ∀ a ∈ (s.perch h).tent, (η ≠ 0 → (s.b.chart h).pos a ∈ s.apron) →
      s.Whistles η h a

variable [E.Size] (i : Mode m K)

/-- The other carriers besides the leading tone. -/
def modulation (x : K4) :=
  s.b.tone (score i) (!(score i).leading) x * s.xi (whistle i) x

abbrev bend (z : K4) := s.modulation i ((s.window i).chart z)

abbrev drive (z : K4) := s.kit.drive (score i) (whistle i) (s.boost (score i) z)

end

open ZoomCalc.KC

variable [Pen.Press] [Camera] [E.Size]
variable {s : Skin m} {p : Concert m} {i : Mode m K} {z : K4}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i
local notation "v" => s.view r
local notation "a" => s.boost r z
local notation "payload₀" => s.palm i z
local notation "reading₀" => s.finger i z
local notation "readFee" => s.reading i

local notation "x₀" => Window.chart w z
local notation "Ω" => s.drive i z

omit [Request] [Design] [Forecast] [E.Size] [Camera] [Pen.Press] in section

theorem mute_price {y t} (h : Low (-t) y) : Price t (mute y) :=
  (Price.I.neg.mul h.ofK.inv).mono (by simp)

theorem mute_ne {y : K} (h : y ≠ 0) : mute y ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (inv_ne_zero (by simpa using h))

theorem mute_I (y) : mute y * I = (y : KC)⁻¹ := by
  rw [mute, mul_right_comm, neg_mul, I_mul_I, neg_neg, one_mul]

end

namespace Local

variable (g : s.Local p i z) (b : s.WhistleOK)
include g b

theorem whistles : s.Whistles η (r).anchor a :=
  b _ g.whistle_int g.band _ g.anchor_e _ g.tent g.on_face.2.1

theorem xi_exact : ExactPrice 0 (s.xi η x₀) := phasor (g.whistles b).unit

theorem xi_at : HolAt (s.xi η) x₀ := ⟨_, (g.whistles b).hol⟩

theorem phase_bend : s.bend i z * star (s.bend i z) = 1 := by
  rw [bend, modulation, star_mul', mul_mul_mul_comm, g.unit_tone]
  exact (one_mul _).trans (g.whistles b).unit

theorem bend_exact : ExactPrice 0 (s.bend i z) := phasor (g.phase_bend b)

theorem mod_width : Hol (s.modulation i) (disc readFee x₀) := by
  have x : Hol (s.xi η) (disc readFee x₀) :=
    (g.whistles b).hol.mono (fun _ hx => (mem_disc.mp hx).mono g.reading_base)
  refine Hol.mul ?_ x
  cases h : (r).leading with
  | true =>
    exact (g.well.bite.masquerade _ g.range _ (g.live false)).mono
      (fun _ hx => (mem_disc.mp hx).mono (g.reading_mask h))
  | false =>
    have e : (r).active (!false) = ∅ := Score.soft_iff.mp (by simpa [Score.leading] using h)
    unfold Roll.tone
    simp only [e, Finset.prod_empty]
    exact .const 1

theorem bend_width [ArcTheory] : Hol (s.bend i) reading₀ :=
  (g.mod_width b).comp (g.chart.mono g.finger_palm) (g.finger_maps le_rfl)

theorem bend_mul_strip (y : K4 → KC) :
    s.bend i z * s.strip r η y x₀ = ((w).e z)⁻¹ * y x₀ := by
  have e : s.b.tone r true x₀ * s.b.tone r false x₀ * s.xi η x₀ = (w).e z * s.bend i z := by
    change _ = s.b.tone r (r).leading x₀ * (s.b.tone r (!(r).leading) x₀ * s.xi η x₀)
    cases (r).leading
    · exact (mul_assoc ..).trans (mul_left_comm ..)
    · exact mul_assoc ..
  rw [strip, e, star_mul, ← mul_assoc, ← mul_assoc, g.phase_bend b, one_mul]
  rw [← inv_eq_of_mul_eq_one_right (show (w).e z * star ((w).e z) = 1 from g.unit_tone _)]

omit b in
theorem strip_width [ArcTheory] {y} (h : s.breadth r η y) :
    Hol (fun t => s.strip r η y ((w).chart t)) payload₀ :=
  (h _ g.on_face).comp g.chart g.palm_maps

theorem soft_finger [ArcTheory] {y} (h : s.breadth r η y) :
    Hol (fun t => ((w).e t)⁻¹ * y ((w).chart t)) reading₀ :=
  ((g.bend_width b).mul ((g.strip_width h).mono g.finger_palm)).congr
    (fun _ ht => (g.palm (g.finger_palm ht)).bend_mul_strip b y)

end Local

theorem Playing.soft [ArcTheory] (g : s.Playing p i) (b : s.WhistleOK)
    {y} (h : s.breadth r η y) : (w).Soft y :=
  fun _ hz => ((g.point hz).soft_finger b h).mono g.disc_finger

/-! ## Plugged cases -/

namespace Local

variable (g : s.Local p i z) (b : s.WhistleOK)
variable (q : (score i).sec) (j : Kit.pure (score i) (whistle i) = false)

omit [Pen.Press] [Camera] in section

theorem drive_a (n : (r).driver = none) :
    Ω = η * s.kit.torque (r).anchor a := by simp [drive, Kit.drive, n]

theorem drive_b (n : (r).driver ≠ none) : Ω = s.b.driver r := by
  unfold drive Kit.drive
  rw [ite_eq_left (Option.isSome_iff_ne_none.mpr n)]

include q j in
theorem plug_extra (n : (r).driver = none) : η ≠ 0 :=
  fun h => Bool.false_ne_true (j.symm.trans (pure_iff.mpr ⟨q, n, h⟩))

end

include g b q j

theorem drive_low : Low (-(s.payload i + s.fineFee + (w).slack)) Ω := by
  rw [Playing.slack_eq, payload, width]
  have e : 10^13 * s.fee ≤ s.f * db m := by eprice [g.pos]
  by_cases n : (r).driver = none
  · rw [drive_a n, ite_eq_left ⟨q, n, plug_extra q j n⟩]
    refine ((g.whistles b).low (plug_extra q j n)).mono (neg_le_neg ?_)
    unfold fineFee; linarith only [e, g.fee_pos]
  · rw [drive_b n, ite_eq_right (fun h => n h.2.1)]
    refine (g.holds.driver n).1.mono (neg_le_neg ?_)
    have l : 2 * s.baseWidth ≤ s.f * (db m * c 7) := by eprice [g.pos]
    apply le_trans _ l
    unfold baseWidth fineFee
    linarith only [e, g.fee_pos]

theorem drive_low' : Low (-0) Ω :=
  (g.drive_low b q j).mono (neg_le_neg (by
    rw [Playing.slack_eq, payload, width]
    split <;> eprice [g.pos]))

theorem socket_eq : (w).socket z = mute Ω := by
  have t := g.drive_low' b q j
  rw [neg_zero] at t
  change -I * ofK (clipInv s.kit.tiny Ω) = _
  rw [clipInv_of_le (g.tiny_zero.abs_lt t).le, ofK_inv]
  rfl

theorem socket_price :
    Price (s.payload i + s.fineFee + (w).slack) ((w).socket z) :=
  g.socket_eq b q j ▸ mute_price (g.drive_low b q j)

theorem socket_price' : Price 0 ((w).socket z) :=
  g.socket_eq b q j ▸ mute_price (g.drive_low' b q j)

theorem socket_ne : (w).socket z ≠ 0 :=
  g.socket_eq b q j ▸ mute_ne (g.drive_low' b q j).ne_zero

local notation "J₃" => Matrix.col (Roll.jac s.b (Score.anchor r) a) 3
local notation "Ωₘ" => (s.b.mom r false x₀ ⬝ᵥ J₃)
local notation "ξ" => s.xi η

omit q j in
private theorem xi_d_price [ArcTheory] :
    Price (-(s.baseWidth + s.fineFee)) (difZ ξ x₀ J₃) := by
  have h : Price (-s.fineFee) J₃ := fun k => g.seen.facet.J k _
  refine (((g.whistles b).hol.price_difZ_disc (p := 0) ?_ mem_disc_self h)).mono (by linarith)
  intro y hy
  have t := g.face g.on_face ((mem_disc.mp hy).mono (g.width_le ..))
  obtain ⟨t₀, t₁, t₂⟩ := t
  obtain ⟨c₀, attach, rfl⟩ := t₂ _ g.anchor
  exact (phasor (b η g.whistle_int g.band _ g.anchor_e c₀ ⟨attach, t₀⟩ t₁).unit).price

/-- The slow derivative error, after multiplication by the socket,
is small compared with the amplitude. -/
private theorem chord [ArcTheory] :
    Price (w).slack (ofK (Ωₘ / Ω - 1) * ξ x₀ + mute Ω * difZ ξ x₀ J₃) := by
  by_cases n : (r).driver = none
  · have e : Ωₘ = 0 := g.holds.lull _ g.lit n
    rw [drive_a n, e, zero_div, zero_sub, ofK_neg, ofK_one, neg_one_mul, neg_add_eq_sub]
    exact (g.whistles b).along (plug_extra q j n)
  · have f := g.holds.drives _ g.lit (g.live false) n
    have h : Price (w).slack (Ωₘ / Ω - 1) := by
      rw [drive_b n, Playing.slack_eq]
      exact f.mono (by eprice [g.pos])
    have u := (mute_price (g.drive_low b q j)).mul (g.xi_d_price b)
    rw [payload, width, ite_eq_right (fun h => n h.2.1)] at u
    exact ((h.ofK.mul (g.xi_exact b).price).mono (by simp)).add (u.mono (by linarith))

theorem socket_bend [ArcTheory] :
    Price (w).slack
      ((w).socket z * difZ (s.bend i) z (Pi.single 3 1) - s.bend i z) := by
  have c₃ : HasDifZ (w).chart z (Pi.single 3 1) J₃ := by
    refine (g.chart_col 3).congr_value (funext fun j => ?_)
    rw [View.jac, Matrix.col_apply, Matrix.mul_diagonal, show (v).stretch 3 = 1 by rfl, mul_one]
    rfl
  unfold bend modulation
  rw [leading_of_sec q, Bool.not_true]
  have e := ((c₃.comp (g.tone_hol false)).mul (c₃.comp (g.xi_at b))).difZ
  rw [g.socket_eq b q j, e, (g.tone false).live_diff _ (g.live _)]
  have h := (g.chord b q j).mul (phasor (g.unit_tone false)).price
  rw [add_zero, ofK_sub, ofK_one, ofK_div, div_eq_mul_inv, ← mute_I] at h
  convert h using 1
  ring

end Local

omit [Pen.Press] [Camera] in
theorem rail_none : (w).rail z = none ↔ Kit.pure r η = false := by
  change (if Kit.pure r η then some _ else none) = none ↔ _
  cases Kit.pure r η <;> simp

omit [Pen.Press] [Camera] in
theorem rail_some {u} (e : (w).rail z = some u) :
    Kit.pure r η ∧ u = s.rail r η z := by
  change (if Kit.pure r η then some _ else none) = some u at e
  split at e
  · exact ⟨by assumption, Option.some.inj e.symm⟩
  · contradiction

namespace Playing
variable (g : s.Playing p i) (b : s.WhistleOK)
include g b

theorem socket (q : (w).secular) (z) (hz : z ∈ (w).S) (t : (w).rail z = none) :
    (w).socket z ≠ 0 ∧ Price (-(w).fee) ((w).socket z) :=
  let j := rail_none.mp t
  ⟨(g.point hz).socket_ne b q j,
    ((g.point hz).socket_price' b q j).mono (neg_nonpos.mpr g.fee_pos.le)⟩

variable [ArcTheory] [SW.Theory]

theorem free (c) (h : c ∈ s.patches r η) :
    s.kit.Free r η c s.fee := by
  obtain ⟨z, rfl⟩ := g.boost.2 c
  have l := g.point h
  exact l.free_of g.size_low l.det_low (l.seen.signed_exact.low.mono g.cost_pos.le)
    (fun q j => (l.drive_low' b q j).mono (by simpa using g.cost_pos.le))

theorem pixel_eq (h : z ∈ (w).S) : s.cell r z = (w).pixel z :=
  g.pixel (g.free b _ h) (congrFun g.jac_eq z)

end Playing
end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
