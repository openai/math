module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula.Splice.Cylinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRSiloPlateMoire

/-!
# Splicing densities in annular corridors
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Coordinates and widths on a renewal window

Transfer between two ways of seeing fields on the level window.

* Cartesian, with sharp widths in pocket coordinates.
* Glider cylinder, with widths adjusted by the exact valuations
  of the changes of unit.

We include the optional joint shift (spectator shift and time
translation), and axial symmetry. Densities use signed Jacobians.

-/

section

open ZoomCalc Ultra

open Campaign Campaign.Smear T.Glide Course Set
open scoped Matrix

variable [Zoom]

variable (w : Window) (s : K → K → Prop)

structure Rig : Prop extends w.Good where
  gap (d) : d ∈ w.range → w.mt d + w.fee ≤ w.my d
  zero : s 0 0

def levels : Set K := {x | Fuzzy w.l x ∧ Fuzzy x w.u}

def cost (x : K) : ℝ := Classical.epsilon (fun r => ExactPrice r x)

theorem cost_exact {x : K} (h : x ≠ 0) : ExactPrice (cost x) x :=
  Classical.epsilon_spec (exists_exact h)

def bias : Fin 4 → ℝ :=
  let a := cost w.b.a
  let t := cost w.b.len - a
  ![t, t, -a, -a]

/-- Associate the cylinder at exact rates. -/
def drum : Cylinder where
  b := w.b.toSpine
  pitches := {p | w.b.x p ∈ levels w}
  m p i := w.widths (cost (w.b.x p)) i + bias w i
  mv := w.mv
  w := w.fee/10000
  k := w.width
  shifts := {d | Sym d.2 ∧ s d.1 (d.2 0)}

variable {w s}
local notation "c" => drum w s

namespace Rig
variable (h : Rig w s) {x : K}
include h

theorem span : w.du ≤ w.dl :=
  h.price_u.price.le ((Fuzzy.of_le h.order).low h.pos.le h.price_l.low)

theorem lo_du : 10*w.fee < w.du := by
  obtain ⟨a, b, d, -⟩ := h.chain w.du ⟨le_rfl, h.span⟩
  linarith only [a, b, d, h.fee_pos]

theorem width : 10*w.fee < w.width := by
  obtain ⟨_, _, _, d, e⟩ := h.chain w.du ⟨le_rfl, h.span⟩
  linarith only [d, e, h.lo_du, h.fee_pos]

theorem level_cost (hx : x ∈ levels w) :
    ExactPrice (cost x) x ∧ cost x ∈ w.range := by
  have hp := hx.1.pos h.pos
  have g := cost_exact hp.ne'
  exact ⟨g, (hx.2.price hp.le h.price_u.price).le g.low,
    g.price.le (hx.1.low h.pos.le h.price_l.low)⟩

omit h in
theorem low_pos {r} (g : Pos r x) : Low r x := by
  simpa only [neg_neg, inv_inv] using g.inv.inv (inv_ne_zero g.pos.ne')

omit h in
theorem cost_bound {r} (g : Pos r x) : -r ≤ cost x ∧ cost x ≤ r :=
  ⟨g.val.le (cost_exact g.pos.ne').low,
    (cost_exact g.pos.ne').price.le (low_pos g)⟩

theorem quiet (hx : x ∈ levels w) : |x| ≤ w.b.a * w.b.quiet / 2 := by
  have p := (low_pos h.regular.a).mul (low_pos h.regular.quiet)
  have r := p.div (Price.ofNat 2) (by norm_num)
  have l := h.level_cost hx
  have b := (l.1.price.high (by linarith only [l.2.1, h.lo_du, h.fee_pos])).abs_lt r
  rw [abs_of_pos (half_pos (mul_pos h.regular.a.pos h.regular.quiet.pos))] at b
  exact b.le

theorem band {q} (hq : q ∈ (c).region) : q ∈ w.b.band :=
  h.regular.near_wide (h.regular.quiet_near (Door.quiet h.regular (h.quiet hq)))

variable {p q : K4}

theorem cartesian (hq : q ∈ w.b.band) :
    w.b.level (w.b.chart q) = w.b.x (q 2) := by
  rw [Ann.level, h.regular.pitch_chart hq]

theorem forward (hq : q ∈ (c).region) : w.b.chart q ∈ w.zone := by
  change w.b.level _ ∈ levels w
  rw [h.cartesian (h.band hq)]
  exact hq

theorem backward (hq : q ∈ w.b.band) (g : w.b.chart q ∈ w.zone) :
    q ∈ (c).region := by
  change w.b.x _ ∈ levels w
  rw [← h.cartesian hq]; exact g

theorem tube (hp : p ∈ w.zone) : p ∈ w.b.tube :=
  Door.tube h.regular (h.quiet hp)

theorem onto (hp : p ∈ w.zone) : ∃ q ∈ (c).region, w.b.chart q = p := by
  obtain ⟨q, hq, rfl⟩ := h.regular.onto (h.tube hp)
  exact ⟨_, h.backward hq hp, rfl⟩

theorem pocket_level (p : K4) : w.b.x (w.b.pocket p 2) = p 2 :=
  Ann.x_atDepth _ h.regular.a.pos.ne' _

theorem in_band (hq : q ∈ (c).region) : w.b.unpocket q ∈ w.b.pocketBand :=
  Door.band h.regular (h.quiet hq)

theorem unpocket_cart (q : K4) :
    w.b.pocketChart (w.b.unpocket q) = w.b.chart q :=
  congrArg w.b.chart (h.regular.pocket_unpocket q)

-- Box conversion

private def scale (w : Window) : K4 :=
  ![w.b.pocketUnit * w.b.red, w.b.pocketUnit / 3, w.b.a⁻¹, w.b.a⁻¹]

private theorem scale_exact (i) : ExactPrice (bias w i) (scale w i) := by
  have a := cost_exact h.regular.a.pos.ne'
  have u := (cost_exact h.regular.len.pos.ne').div a
  have t : ExactPrice 0 (3:K) := by
    simpa only [map_ofNat] using ExactPrice.real (show (3:ℝ) ≠ 0 by norm_num)
  have r : ExactPrice 0 w.b.red := h.regular.red.symm ▸ (zero_div (2:ℝ)) ▸ t.sqrt (by norm_num)
  fin_cases i
  · simpa only [add_zero] using! u.mul r
  · simpa only [sub_zero] using! u.div t
  · exact a.inv
  · exact a.inv

omit h in
private theorem pocket_scale (p q : K4) (i) :
    w.b.pocket p i - w.b.pocket q i = (p i - q i) * scale w i := by
  fin_cases i <;> simp [Ann.pocket, scale, Ann.atDepth] <;> ring

theorem pocket_box {p r : K4} :
    w.b.pocket p ∈ (c).bin (w.b.pocket r) ↔
      p ∈ box (w.widths (cost (r 2))) r := by
  unfold Cylinder.bin
  rw [mem_box, mem_box]
  apply forall_congr'
  intro i
  change High (w.widths (cost (w.b.x _)) i + _) _ ↔ _
  rw [h.pocket_level, pocket_scale]
  have a := h.scale_exact i
  refine ⟨fun hp => ?_, fun hp => hp.mul_price a.price⟩
  have r := hp.mul_price a.low.inv
  rwa [mul_inv_cancel_right₀ a.low.ne_zero, add_neg_cancel_right] at r

theorem unpocket_box {q r : K4} :
    q ∈ (c).bin r ↔ w.b.unpocket q ∈
      box (w.widths (cost (w.b.x (r 2)))) (w.b.unpocket r) := by
  simpa only [h.regular.pocket_unpocket] using!
    h.pocket_box (p := w.b.unpocket q) (r := w.b.unpocket r)

theorem bias_bound (i) :
    -(w.fee/1000) ≤ bias w i ∧ bias w i ≤ w.fee/1000 := by
  obtain ⟨a, b⟩ := cost_bound h.regular.a
  obtain ⟨d, e⟩ := cost_bound h.regular.len
  have tz : -(w.fee/1000) ≤ cost w.b.len - cost w.b.a ∧
      cost w.b.len - cost w.b.a ≤ w.fee/1000 := by
    constructor <;> linarith only [a, b, d, e]
  have xy : -(w.fee/1000) ≤ -cost w.b.a ∧ -cost w.b.a ≤ w.fee/1000 := by
    constructor <;> linarith only [a, b]
  fin_cases i <;> first | exact tz | exact xy

theorem widths_bounds {d} (hd : d ∈ w.range) (i) :
    10*w.fee ≤ w.widths d i ∧ w.widths d i ≤ w.width - w.fee := by
  obtain ⟨a, b, l, n, o⟩ := h.chain d hd
  have t : w.my d ≤ w.mx d := by linarith only [l, n, h.fee_pos]
  fin_cases i
  · exact ⟨a, b.trans (t.trans o)⟩
  · exact ⟨a, b.trans (t.trans o)⟩
  · exact ⟨(a.trans b).trans t, o⟩
  · exact ⟨a.trans b, t.trans o⟩

theorem drum_bounds {p} (hp : p ∈ (c).pitches) (i) :
    2 * (c).w ≤ (c).m p i ∧ (c).m p i ≤ (c).k := by
  obtain ⟨a, b⟩ := h.bias_bound i
  obtain ⟨l, r⟩ := h.widths_bounds (h.level_cost hp).2 i
  simp only [drum]
  constructor <;> linarith only [a, b, l, r]

theorem drum_good [SmearTheory] : (c).Good where
  reg := h.regular.toRegular
  band := fun _ => h.band
  inside q hq p hp := by
    obtain ⟨a, b⟩ := SmearTheory.box_inside h.toGood (h.in_band hq)
      ((h.unpocket_cart q).symm ▸ h.forward hq) (h.level_cost hq).1
      (w.b.unpocket p) (h.unpocket_box.mp hp)
    rw [h.unpocket_cart] at b
    exact h.backward
      (h.regular.pocket_unpocket p ▸
        show w.b.pocket (w.b.unpocket p) ∈ w.b.band from a) b
  lo _ hp i := (le_mul_of_one_le_left h.regular.width (by norm_num)).trans
    (h.drum_bounds hp i).1
  hi _ hp i := (h.drum_bounds hp i).2
  mv := h.mv
  shifts _ hd := hd.1
  shear p hp := by
    have r := (h.level_cost hp).2
    have g := h.gap _ r
    obtain ⟨_, _, a, b, _⟩ := h.chain _ r
    have i := (cost_bound h.regular.len).2
    simp [drum, bias, Window.widths]
    constructor <;> linarith only [i, a, b, g, h.fee_pos]

end Rig

variable (w s)

def panel (z : Dom) := (z.1, w.b.chart z.2)
def shop := univ (α := K) ×ˢ w.zone

variable {A R : Type}

def Wrapped [Arcs A] (f : Dom → A) : Prop :=
  ∀ v p, p ∈ w.b.pocketBand → w.b.pocketChart p ∈ w.zone →
    ∀ d, ExactPrice d (p 2) →
      Hol (fun z : K × K4 => f (z.1, w.b.pocketChart z.2))
        (disc w.mv v ×ˢ box (w.widths d) p)

theorem hol_wind {X : Type} [Arcs X] {f : X → K4} {U} (g : Hol f U) :
    Hol (w.b.pocket ∘ f) U := by
  apply hol_pi_iff.mpr; intro i
  fin_cases i <;> simp only [Function.comp, Ann.pocket, Ann.atDepth, div_eq_mul_inv]
  · exact ((g.apply 0).mul (.const _)).mul (.const _)
  · exact ((g.apply 1).mul (.const _)).mul (.const _)
  · exact (Hol.const _).add ((g.apply 2).mul (.const _))
  · exact (g.apply 3).mul (.const _)

theorem hol_unwind {X : Type} [Arcs X] {f : X → K4} {U} (g : Hol f U) :
    Hol (w.b.unpocket ∘ f) U := by
  apply hol_pi_iff.mpr; intro i
  fin_cases i <;> simp only [Function.comp, Ann.unpocket, div_eq_mul_inv]
  · exact ((g.apply 0).mul (.const _)).mul (.const _)
  · exact ((g.apply 1).mul (.const _)).mul (.const _)
  · exact (Hol.const _).mul ((g.apply 2).sub (.const _))
  · exact (g.apply 3).mul (.const _)

variable {w s}

namespace Rig
variable (h : Rig w s) {z : Dom} {f : Dom → A}
include h

theorem panel_maps : MapsTo (panel w) (c).arena (shop w) :=
  fun _ hz => ⟨trivial, h.forward hz.2⟩

theorem panel_lifts : LiftsOn (panel w) (c).arena :=
  LiftsOn.id.fst.pair
    (h.regular.chart_reg.lifts.comp LiftsOn.id.snd (fun _ hz => h.band hz.2))

theorem wrapped [Arcs A] :
    Wrapped w f ↔ ∀ z ∈ (c).arena, Hol (f ∘ panel w) ((c).pen z) := by
  constructor
  · intro g z hz
    have a := g z.1 _ (h.in_band hz.2)
      (by rw [h.unpocket_cart]; exact h.forward hz.2) _ (h.level_cost hz.2).1
    refine (a.comp (Hol.id.fst.pair (hol_unwind w Hol.id.snd))
      (fun _ hu => ⟨hu.1, h.unpocket_box.mp hu.2⟩)).congr ?_
    intro u _
    simp only [panel, Function.comp, h.unpocket_cart]

  · intro g v p hp ha d hd
    rw [hd.uniq (cost_exact hd.low.ne_zero)]
    exact (g (v, w.b.pocket p) ⟨trivial, h.backward hp ha⟩).comp
      (Hol.id.fst.pair (hol_wind w Hol.id.snd))
      (fun _ hu => ⟨hu.1, h.pocket_box.mpr hu.2⟩)

theorem via_lifts [Geo.Locate] [Reps A R]
    (g : LiftsOn (f ∘ panel w) (c).arena) :
    LiftsOn f (shop w) := by
  obtain ⟨r, t⟩ := h.regular.toRegular.exists_reader
  obtain ⟨b, m⟩ := g
  refine ⟨(fun u => b (u.1, r u.2)), ?_⟩
  rintro ⟨v, x⟩ hx raw hr
  obtain ⟨q, hq, rfl, rq⟩ := t x (h.tube hx.2) hr.snd
  exact m (show (v, q) ∈ (c).arena from ⟨trivial, h.backward hq hx.2⟩) (hr.fst.pair rq)

end Rig

/-! ## Density correspondence -/

local notation "M" => KMat 4 4

def roll (a b X : M) : M :=
  b.det • (a * X * aᵀ)

theorem roll_roll (a b e f X : M) :
    roll a b (roll e f X) = roll (a * e) (f * b) X := by
  simp only [roll, Matrix.det_mul, Matrix.transpose_mul, mul_assoc, mul_smul_comm,
    smul_smul, smul_mul_assoc]
  rw [mul_comm b.det]

theorem roll_cancel {a b : M} (h : a * b = 1) (X : M) :
    roll a b (roll b a X) = X := by rw [roll_roll, h]; simp [roll]

theorem roll_sym {X : M} (h : X.IsSymm) (a b) : (roll a b X).IsSymm := by
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    mul_assoc]

theorem roll_price {r p} {a b X : M} (ha : Price (-r) a) (hb : Price (-r) b)
    (h : Price p X) : Price (p-6*r) (roll a b X) := by
  rw [show p-6*r = (Fintype.card (Fin 4) : ℝ) * (-r) + (-r+p+ -r) by
    simp only [Fintype.card_fin, Nat.cast_ofNat]; ring]
  exact hb.detZ.smul ((ha.mul h).mul ha.transposeZ)

variable (w s)

def axle (z : Dom) := T.Glide.jac w.b.chart z.2
def pin (z : Dom) := (axle w z)⁻¹

def sheet (P : Bed) (z : Dom) :=
  roll (pin w z) (axle w z) (Function.uncurry P (panel w z))

def cart (Q : Dom → M) (z : Dom) :=
  roll (axle w z) (pin w z) (Q z)

def branch (z : Dom) : Dom :=
  Classical.epsilon (fun u => u ∈ (c).arena ∧ panel w u = z)

def out (Q : Dom → M) : Bed := fun v x => cart w Q (branch w s (v, x))

structure Jacket (p : ℝ) (F : Dom → M) : Prop where
  lifts : LiftsOn F (c).arena
  hol : ∀ z ∈ (c).arena, Hol F ((c).pen z)
  price : ∀ z ∈ (c).arena, Price p (F z)

structure Crate (p : ℝ) (P : Bed) : Prop where
  reg : w.Reg P
  deck : Smear.Deck s w.zone P
  price : ∀ v x, x ∈ w.zone → Price p (P v x)

structure Spin (p : ℝ) (Q : Dom → M) : Prop where
  air : (c).Air p Q
  symm : ∀ z ∈ (c).arena, (Q z).IsSymm

variable {w s} {p : ℝ} {P : Bed} {Q : Dom → M}

theorem Spin.jacket (g : Spin w s p Q) : Jacket w s p Q :=
  ⟨g.air.lifts, g.air.hol, g.air.price⟩

theorem Jacket.apply_roll [ArcTheory] {a b : Dom → M} {r : ℝ}
    (ha : Jacket w s (-r) a) (hb : Jacket w s (-r) b) (g : Jacket w s p Q) :
    Jacket w s (p-6*r) (fun z => roll (a z) (b z) (Q z)) where
  lifts := (hb.lifts.post Hol.id.detZ.lifts_univ).smul
    ((ha.lifts.mul g.lifts).mul (ha.lifts.post Hol.id.transposeZ.lifts_univ))
  hol z hz := (hb.hol z hz).detZ.smul
    (((ha.hol z hz).matMulZ (g.hol z hz)).matMulZ (ha.hol z hz).transposeZ)
  price _ hz := roll_price (ha.price _ hz) (hb.price _ hz) (g.price _ hz)

namespace Rig
variable (h : Rig w s) {z d : Dom}
include h

theorem toJacket (g : Crate w s p P) :
    Jacket w s p (Function.uncurry P ∘ panel w) :=
  ⟨g.reg.lifts.comp h.panel_lifts h.panel_maps, h.wrapped.mp g.reg.wx,
    fun _ hz => g.price _ _ (h.forward hz.2)⟩

theorem branch_ok (hz : z ∈ shop w) :
    branch w s z ∈ (c).arena ∧ panel w (branch w s z) = z := by
  obtain ⟨q, hq, e⟩ := h.onto hz.2
  exact Classical.epsilon_spec (p := fun u => u ∈ (c).arena ∧ panel w u = z)
    ⟨(z.1, q), ⟨trivial, hq⟩, Prod.ext rfl e⟩

theorem axle_nonzero (hz : z ∈ (c).arena) :
    (axle w z).det ≠ 0 :=
  h.regular.chart_det (h.band hz.2)

theorem cancel (hz : z ∈ (c).arena) : axle w z * pin w z = 1 :=
  Matrix.mul_nonsing_inv _ (h.axle_nonzero hz).isUnit

theorem cancel' (hz : z ∈ (c).arena) : pin w z * axle w z = 1 :=
  Matrix.nonsing_inv_mul _ (h.axle_nonzero hz).isUnit

theorem snd_maps (hz : z ∈ (c).arena) :
    MapsTo Prod.snd ((c).pen z) (disc (2*(c).w) z.2) :=
  fun _ hu => mem_disc.mpr (high_pi_iff.mpr
    fun i => (mem_box.mp hu.2 i).mono (h.drum_bounds hz.2 i).1)

section
variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem axle_jacket : Jacket w s (-(c).w) (axle w) where
  lifts := h.regular.toRegular.lift_jac.comp LiftsOn.id.snd (fun _ hz => h.band hz.2)
  hol z hz := (h.regular.toRegular.hol_jac (h.band hz.2)).comp Hol.id.snd
    ((h.snd_maps hz).mono_right (disc_anti (le_mul_of_one_le_left h.regular.width (by norm_num))))
  price _ hz := (h.regular.toRegular.price_jac (h.band hz.2)).mono
    (neg_nonpos.mpr h.regular.width)

theorem pin_jacket : Jacket w s (-(c).w) (pin w) where
  lifts := by
    unfold pin
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    have j := h.axle_jacket.lifts
    exact ((j.post Hol.id.detZ.lifts_univ).inv (fun _ => h.axle_nonzero)).smul
      (j.post Hol.id.adjugateZ.lifts_univ)
  hol _ hz := (h.regular.toRegular.hol_inv_jac (h.band hz.2)).comp Hol.id.snd (h.snd_maps hz)
  price _ hz := h.regular.toRegular.price_inv_jac (h.band hz.2)

end

omit h in
theorem add_d (hd : d ∈ (c).shifts) (hz : z ∈ (c).arena) : z+d ∈ (c).arena := by
  refine ⟨trivial, ?_⟩
  change ((z+d).2 2 ∈ (c).pitches)
  simpa only [Prod.snd_add, Pi.add_apply, hd.1.1, add_zero] using
    (show z.2 2 ∈ (c).pitches from hz.2)

theorem point_add (hd : d ∈ (c).shifts) (hz : z ∈ (c).arena) :
    w.b.chart (z+d).2 = AxK.shiftT (d.2 0) (AxK.rot (d.2 1) (w.b.chart z.2)) := by
  have m := h.band hz.2
  rw [Prod.snd_add, hd.1.form,
    h.regular.chart_slide (Spine.Regular.deck_mem m hd.1.deck),
    h.regular.toRegular.deck_chart m hd.1.deck]

theorem d0 {u : Dom} (hu : u ∈ (c).arena)
    (hz : z ∈ (c).arena) (e : panel w u = panel w z) :
    u - z ∈ (c).shifts ∧ T.Glide.Deck (u-z).2 := by
  have q := (h.regular.chart_eq (h.band hu.2) (h.band hz.2)).mp (congrArg Prod.snd e)
  have i : (u-z).1 = 0 := sub_eq_zero.mpr (Prod.mk.inj e).1
  refine ⟨⟨q.2.2, ?_⟩, q⟩
  rw [i, Prod.snd_sub, q.1]
  exact h.zero

theorem zone_rot {x : K4} (hx : x ∈ w.zone) (t : K) : AxK.rot t x ∈ w.zone := by
  change w.b.level _ ∈ levels w
  rw [Ann.level, h.regular.pitch_rot]
  exact hx

variable [ArcTheory]

theorem cart_fiber (g : Spin w s p Q) {u} (hu : u ∈ (c).arena)
    (hz : z ∈ (c).arena) (e : panel w u = panel w z) :
    cart w Q u = cart w Q z := by
  obtain ⟨m, n⟩ := h.d0 hu hz e
  rw [← add_sub_cancel z u]
  unfold cart pin axle
  rw [g.air.sym _ m _ hz, Prod.snd_add, h.regular.toRegular.jac_deck (h.band hz.2) n]

theorem seam (g : Spin w s p Q) (hz : z ∈ (c).arena) :
    Function.uncurry (out w s Q) (panel w z) = cart w Q z := by
  obtain ⟨b, t⟩ := h.branch_ok (h.panel_maps hz)
  exact h.cart_fiber g b hz t

theorem seam_sheet (g : Spin w s p Q) (hz : z ∈ (c).arena) :
    sheet w (out w s Q) z = Q z := by
  rw [sheet, h.seam g hz, cart, roll_cancel (h.cancel' hz)]

theorem axle_add (hd : d ∈ (c).shifts) (hz : z ∈ (c).arena) :
    axle w (z+d) = AxK.rotM (d.2 1) * axle w z := by
  have m := h.band hz.2
  unfold axle
  rw [Prod.snd_add, hd.1.form, h.regular.toRegular.jac_slide
    (Spine.Regular.deck_mem m hd.1.deck), h.regular.toRegular.jac_deck m hd.1.deck]

theorem pin_add (hd : d ∈ (c).shifts) (hz : z ∈ (c).arena) :
    pin w (z+d) = pin w z * (AxK.rotM (d.2 1))⁻¹ := by
  rw [pin, h.axle_add hd hz, Matrix.mul_inv_rev]; rfl

variable [AxK.Theory]

omit h [ArcTheory] in
theorem roll_rot (t : K) (X : M) :
    roll (AxK.rotM t) (AxK.rotM t)⁻¹ X =
    AxK.rotM t * X * (AxK.rotM t)ᵀ := by
  rw [roll, Matrix.det_nonsing_inv, AxK.det_rotM, Ring.inverse_eq_inv, inv_one, one_smul]

theorem sheet_sym (g : Crate w s p P) (hd : d ∈ (c).shifts) (hz : z ∈ (c).arena) :
    sheet w P (z+d) = sheet w P z := by
  unfold sheet panel Function.uncurry
  rw [h.pin_add hd hz, h.axle_add hd hz, h.point_add hd hz, Prod.fst_add,
    g.deck.period _ _ (h.zone_rot (h.forward hz.2) _) _ _ hd.2,
    g.deck.axial _ _ (h.forward hz.2), ← roll_rot, ← roll_roll,
    roll_cancel (Matrix.nonsing_inv_mul _ (by rw [AxK.det_rotM]; exact isUnit_one))]

theorem congr_out (g : Spin w s p Q) (v : K) {x} (hx : x ∈ w.zone)
    {dv t} (ht : s dv t) (a : K) :
    out w s Q (v+dv) (AxK.shiftT t (AxK.rot a x)) =
      AxK.rotM a * out w s Q v x * (AxK.rotM a)ᵀ := by
  obtain ⟨q, hq, rfl⟩ := h.onto hx
  let d : Dom := (dv, ![t, a, 0, 0])
  have hd : d ∈ (c).shifts := ⟨⟨rfl, show Turn 0 by simp [Turn]⟩, ht⟩
  have hz : (v, q) ∈ (c).arena := ⟨trivial, hq⟩
  have r := h.seam g (add_d hd hz)
  unfold panel cart at r
  rw [h.point_add hd hz, h.axle_add hd hz, h.pin_add hd hz, g.air.sym d hd _ hz,
    ← roll_roll, roll_rot] at r
  change _ = _ * cart w Q (v, q) * _ at r
  rw [← h.seam g hz] at r
  exact r

theorem out_deck (g : Spin w s p Q) : Smear.Deck s w.zone (out w s Q) where
  period v x hx _ _ ht := by
    simpa only [AxK.rot_zero, AxK.rotM_zero, Matrix.transpose_one, one_mul, mul_one]
      using h.congr_out g v hx ht 0
  axial v x hx a := by
    simpa only [AxK.shiftT_zero, add_zero] using h.congr_out g v hx h.zero a

variable [TransferTheory] [FilterTheory]

theorem up (g : Crate w s p P) : Spin w s (p - 6*(c).w) (sheet w P) := by
  have t := h.pin_jacket.apply_roll h.axle_jacket (h.toJacket g)
  exact {
    air := ⟨t.lifts, t.hol, t.price, fun _ hd _ hz => h.sheet_sym g hd hz⟩
    symm := fun _ hz => roll_sym (g.reg.symm _ _ (h.forward hz.2)) _ _ }

theorem down [SmearTheory] [Geo.Locate] (g : Spin w s p Q) :
    Crate w s (p - 6*(c).w) (out w s Q) := by
  have t := h.axle_jacket.apply_roll h.pin_jacket g.jacket
  exact {
    reg := {
      lifts := h.via_lifts (t.lifts.congr (fun _ hz => (h.seam g hz).symm))
      symm := by
        intro v x hx
        have r := (h.branch_ok (z := (v, x)) ⟨trivial, hx⟩).1
        exact roll_sym (g.symm _ r) _ _
      wx := (h.wrapped (f := Function.uncurry (out w s Q))).mpr fun _ hz => (t.hol _ hz).congr
        (fun _ hu => (h.seam g (h.drum_good.stay hz hu)).symm) }
    deck := h.out_deck g
    price := fun _ _ hx => t.price _ (h.branch_ok ⟨trivial, hx⟩).1 }

end Rig

end

/-!
# Density splice against a level cut

The cut itself costs a divergence. Pay it on an angular exterior
by solving a Jacobi transport on the level sets, on each level
where the cut is running. This only needs one slit per circle. Here
we abstract the cut and the clock (a periodic sawtooth) as inputs.

-/

open ZoomCalc Ultra

open Campaign Campaign.Smear T.Glide Course Set
open EE.Spot
open scoped Matrix

variable [Zoom]

variable {w : Window} {s : K → K → Prop}
local notation "c" => drum w s
local notation "M" => KMat 4 4
local notation "V" => KV 4

theorem reg_hol [SmearTheory] (h : w.Good) {P : Bed} (g : w.Reg P)
    (v) {x} (hx : x ∈ w.zone) : HolAt (P v) x := by
  have a := SmearTheory.hol h g.wx hx v
  exact ((a.comp (Hol.const v |>.pair Hol.id)
    (fun _ hy => (mem_disc.mp mem_disc_self).pair (mem_disc.mp hy))).atZ (.disc ..))

theorem zone_near [SmearTheory] (h : w.Good) {x} (hx : x ∈ w.zone) :
    NearZ x w.zone :=
  ((WideZ.disc ..).near mem_disc_self).mono (SmearTheory.wide h hx)

private theorem den_sheet (P : Bed) (v) :
    (fun u => sheet w P (v, u)) = pullDen w.b.chart (P v) := rfl

private theorem met_chart (w : Window) :
    w.b.toSpine.g = (fun u => (w.b.len ^ 2)⁻¹ • EE.Spot.pull w.b.chart w.b.gCart u) := rfl

private theorem jac_chart (w : Window) :
    T.Glide.jac w.b.chart = EE.Spot.jac K w.b.chart := rfl

theorem Rig.div [Cal.ZoomTheory] [SmearTheory] [EE.Theory]
    (h : Rig w s) {P : Bed} (g : w.Reg P) (v) {q} (hq : q ∈ (c).region) :
    T.Glide.jac w.b.chart q *ᵥ
        divDen w.b.toSpine.g (fun u => sheet w P (v, u)) q =
      (T.Glide.jac w.b.chart q).det • divDen w.b.gCart (P v) (w.b.chart q) := by
  have m := h.band hq
  have a : IsChartAt w.b.chart q :=
    ⟨Cal.niceV_zoom.mpr (h.regular.toRegular.chart_at m), h.regular.chart_det m⟩
  have hx := h.forward hq
  have u := h.tube hx
  have met : IsMetricAt w.b.gCart (w.b.chart q) :=
    ⟨Cal.niceM_zoom.mpr ((h.regular.cart_reg.hol _ u).atZ (.disc ..)),
      (zone_near h.toGood hx).mono (fun _ hy => h.regular.cart_symm (h.tube hy)),
      (h.regular.cart_det u).ne⟩
  rw [den_sheet, met_chart, jac_chart]
  rw [divDen_smul_metric (inv_ne_zero (pow_ne_zero _ h.regular.len.pos.ne')) (met.pull a).nice]
  exact a.divDen_push met (Cal.niceM_zoom.mpr (reg_hol h.toGood g v hx))

def feather (f : V → K) (P : V → M) (q : V) : V :=
  fun i => ∑ a, difZ f q (Pi.single a 1) * P q a i

theorem div_modulate [Cal.ZoomTheory] {f : V → K} {P : V → M} {q}
    (g : V → M) (hf : HolAt f q) (hp : HolAt P q) :
    divDen g (fun u => f u • P u) q =
      feather f P q + f q • divDen g P q := by
  have part (a i) :
      dm (fun u => f u • P u) q a a i =
      difZ f q (Pi.single a 1) * P q a i + f q * dm P q a a i :=
    Cal.D_mul (Cal.nice_zoom.mpr hf) (Cal.niceM_zoom.mpr hp a i) a
  funext i
  simp only [divDen, EE.divDen, feather, part, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply, Finset.sum_add_distrib, add_assoc, mul_add, Finset.mul_sum]
  simp only [mul_left_comm (f q)]

/-- Mutual comparison including infinitesimal endpoint changes. -/
def Peer (a b : K) : Prop := Fuzzy a b ∧ Fuzzy b a

theorem Peer.refl (a : K) : Peer a a := ⟨.refl _, .refl _⟩

theorem Peer.trans {a b d : K} (h : Peer a b) (g : Peer b d) : Peer a d :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

theorem Rig.bin_level (h : Rig w s) {q r} (hq : q ∈ (c).region)
    (hr : r ∈ (c).bin q) :
    Peer (w.b.x (q 2)) (w.b.x (r 2)) := by
  obtain ⟨a, d⟩ := h.level_cost hq
  have b := (mem_box.mp (h.unpocket_box.mp hr) 2).mono (h.chain _ d).2.2.2.1
  exact ⟨(Fuzzy.refl _).perturb_right a.low b, (Fuzzy.refl _).perturb a.low b⟩

def probe (w : Window) (β : K → K) (z : Dom) := β (w.b.x (z.2 2))

/-- Splicing resources: boosted frame and slit clock.
`R` is the angular exterior where a good clock is requested. -/
structure Loom (w : Window) (s : K → K → Prop) (R : Set V) : Prop extends Rig w s where
  boost : w.b.Boosted (drum w s).w
  clock : ∃ e : Dom → K, (drum w s).Air 0 e ∧
    (∀ z ∈ (drum w s).arena, e z ∈ Icc 0 10) ∧
    (∀ z ∈ (drum w s).arena, w.b.chart z.2 ∈ R → (drum w s).Shear e z)

variable {P : Bed} {p : ℝ} {R : Set V} {β : K → K}

def FlatCut (β : K → K) (a : K) : Prop :=
  ∀ b, Peer a b → β b = β a

section
variable [SmearTheory] [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [GenericTheory] [SolveTheory] [ElemTheory]

/-- Jacobi construction in chart coordinates. -/
theorem Loom.within (h : Loom w s R) {A : Dom → M} (g : Spin w s p A)
    (j : (c).Air 0 (probe w β)) :
    ∃ B : Dom → M, Spin w s (p - 3 * w.width) B ∧
      (∀ z ∈ (c).arena, FlatCut β (w.b.x (z.2 2)) → B z = probe w β z • A z) ∧
      (∀ z ∈ (c).arena, w.b.chart z.2 ∈ R →
        divDen (c).b.g (fun q => B (z.1, q)) z.2 =
        probe w β z • divDen (c).b.g (fun q => A (z.1, q)) z.2) := by
  obtain ⟨e, b, v, r⟩ := h.clock
  let f := probe w β
  let S (z : Dom) := feather (fun q => f (z.1, q)) (fun q => A (z.1, q)) z.2
  have m := h.drum_good
  have u : (c).Jacobi ((0-(c).k)+p) S e :=
    ⟨m, h.boost, le_of_lt ((by linarith only [h.fee_pos] : (0:ℝ) < 10*w.fee).trans h.width),
      .pi fun i => .sum fun a => (j.part m a).mul (g.air.entry a i),
      b, v⟩
  let Y := (c).response S e
  have a := u.air

  refine ⟨fun z => f z • A z - Y z, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine .matrix fun i k => .sub (((j.mul (g.air.entry i k))).mono ?_)
      ((a.entry i k).mono ?_)
    · linarith only [h.width, h.fee_pos]
    · simp only [drum]; linarith only [h.width, h.fee_pos]
  · exact fun z hz => ((g.symm _ hz).smul _).sub ((c).symm_response S e z)
  · intro z hz hzF
    let L := {p | Peer (w.b.x (z.2 2)) (w.b.x p)}
    change _ - Y z = _
    rw [show Y z = 0 from u.dead (P := L) ?_ ?_ hz (.refl _), sub_zero]
    · exact fun _ ha l _ hb => Peer.trans l (h.bin_level ha.2 hb.2)
    · intro t ht l
      have ev : ∀ᶠ q in nhdsZ t.2, f (t.1, q) = f z :=
        ((WideZ.box ..).near mem_box_self).mono fun _ hq =>
          hzF _ (Peer.trans l (h.bin_level ht.2 hq))
      funext i
      unfold S feather
      exact Finset.sum_eq_zero fun k _ => by
        rw [difZ_congr ev, difZ_const, zero_mul]
  · intro z hz n
    rw [(divDen_linear _).sub (Cal.niceM_zoom.mpr ((j.slice hz).smul (g.air.slice hz)))
       (Cal.niceM_zoom.mpr (a.slice hz)), div_modulate _ (j.slice hz) (g.air.slice hz),
       u.divergence hz (r z hz n)]
    exact add_sub_cancel_left (S z) _

/-- Replace a sharp density by its cutoff without paying the product
term in divergence (throughout the good aperture region). -/
theorem Loom.cut [AxK.Theory] [Geo.Locate] [EE.Theory]
    (h : Loom w s R) (g : Crate w s p P)
    (j : (c).Air 0 (probe w β)) :
    ∃ Q : Bed, Crate w s (p - 4*w.width) Q ∧
      (∀ v x, x ∈ w.zone → FlatCut β (w.b.level x) →
        Q v x = β (w.b.level x) • P v x) ∧
      (∀ v x, x ∈ w.zone → x ∈ R →
        divDen w.b.gCart (Q v) x = β (w.b.level x) • divDen w.b.gCart (P v) x) := by
  obtain ⟨B, b, e, d⟩ := h.within (h.up g) j
  have u := h.down b
  refine ⟨_, { u with price := fun _ _ hx => (u.price _ _ hx).mono ?_ }, ?_, ?_⟩
  · simp only [drum]
    linarith only [h.width, h.fee_pos]
  · intro v x hx k
    obtain ⟨q, hq, rfl⟩ := h.onto hx
    rw [h.cartesian (h.band hq)] at k ⊢
    have hz : (v, q) ∈ (c).arena := ⟨trivial, hq⟩
    refine (h.seam b hz).trans ?_
    rw [cart, e _ hz k, sheet, roll, mul_smul_comm, smul_mul_assoc, smul_comm,
      ← roll, roll_cancel (h.cancel hz)]
    rfl
  · intro v x hx n
    obtain ⟨q, hq, rfl⟩ := h.onto hx
    have hz : (v, q) ∈ (c).arena := ⟨trivial, hq⟩
    rw [h.cartesian (h.band hq)]
    apply (smul_right_inj (h.regular.chart_det (h.band hq))).mp
    rw [smul_comm _ (β _), ← h.div u.reg _ hq,
      ← h.div g.reg _ hq, ← Matrix.mulVec_smul]
    apply congrArg
    refine Eq.trans ?_ (d _ hz n)
    refine Eq.symm ((divDen_linear _).congr (Cal.niceM_zoom.mpr (b.air.slice hz)) ?_)
    exact (h.drum_good.region_near hq).mono fun r hr =>
      (h.seam_sheet b (z := (v, r)) ⟨trivial, hr⟩).symm

end

/-! ## Slit clock -/

namespace Teeth
open ZoomCalc.Moire

def lap : K := 2*K.pi

theorem lap_pos : 0 < lap := mul_pos (by norm_num) K.pi_pos

theorem lap_le : lap ≤ 8 := by
  simpa only [lap, K.pi, map_mul, map_ofNat] using
    K.real_strictMono.monotone (show 2*Real.pi ≤ 8 by linarith only [Real.pi_le_four])

theorem lap_exact : ExactPrice 0 lap := by
  simpa only [lap, K.pi, map_mul, map_ofNat] using
    ExactPrice.real (show 2*Real.pi ≠ 0 by positivity)

def mark (x : K) := x * lap⁻¹

def tooth (δ x : K) :=
  x + lap * (1 - K.smoothTransition (x * δ⁻¹))

/-- A clock sawtooth with transition over the first δ past a turn. -/
def saw (δ : K) := wrap mark lap (tooth δ)

theorem periodic (δ x) {t} (ht : Turn t) : saw δ (x+t) = saw δ x := by
  rw [show t = (t/lap) • lap from (div_mul_cancel₀ _ lap_pos.ne').symm]
  refine moves _ _ _ ht ?_
  rw [mark, mark, add_mul, smul_eq_mul, mul_inv_cancel_right₀ lap_pos.ne']

theorem tile_eq (δ x : K) {j} (hj : IntK j)
    (hl : j*lap ≤ x) (hu : x ≤ (j+1)*lap) :
    saw δ x = (1 - weight (mark x) j) * tooth δ (x - j*lap) +
      weight (mark x) j * tooth δ (x - (j+1)*lap) := by
  refine wrap_eq _ _ _ hj ?_ ?_
  · rw [mark, ← div_eq_mul_inv]; exact (sub_le_self _ (by norm_num)).trans ((le_div_iff₀ lap_pos).mpr hl)
  · rw [mark, ← div_eq_mul_inv]; exact ((div_le_iff₀ lap_pos).mpr hu).trans (by linarith)

variable {δ : K}

theorem formula (x) (hp : 0 < δ) {j} (hj : IntK j)
    (hl : j*lap ≤ x) (hu : x ≤ (j+1)*lap) :
    saw δ x = x - j*lap + lap * ((1 - weight (mark x) j) *
      (1 - K.smoothTransition ((x-j*lap) * δ⁻¹))) := by
  have hn : (x-(j+1)*lap) * δ⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (inv_nonneg.mpr hp.le)
  rw [tile_eq _ _ hj hl hu, tooth, tooth, K.smoothTransition.zero_of_nonpos hn]
  ring

theorem linear (x) (hp : 0 < δ) {j} (hj : IntK j)
    (hl : j*lap + δ ≤ x) (hu : x ≤ (j+1)*lap) :
    saw δ x = x - j*lap := by
  have a : 1 ≤ (x-j*lap)*δ⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]; linarith
  rw [formula _ hp hj (by linarith) hu, K.smoothTransition.one_of_one_le a]
  ring

theorem locate (x) : ∃ j : K, IntK j ∧ j*lap ≤ x ∧ x ≤ (j+1)*lap :=
  ⟨_, .floor _, (le_div_iff₀ lap_pos).mp (x/lap).floor_le,
    (div_le_iff₀ lap_pos).mp (x/lap).lt_floor_add_one.le⟩

theorem range (hp : 0 < δ) (hb : δ ≤ 1) (x) : saw δ x ∈ Icc 0 10 := by
  obtain ⟨j, hj, hl, hu⟩ := locate x
  rcases le_or_gt (j*lap+δ) x with g | g
  · rw [linear _ hp hj g hu]
    exact ⟨sub_nonneg.mpr hl, by linarith only [hu, lap_le]⟩
  · rw [formula _ hp hj hl hu, weight]
    have h (t : K) : 0 ≤ 1 - K.smoothTransition t := sub_nonneg.mpr (K.smoothTransition.le_one t)
    have l (t : K) : 1 - K.smoothTransition t ≤ 1 := sub_le_self _ (K.smoothTransition.nonneg t)
    refine ⟨add_nonneg (sub_nonneg.mpr hl)
      (mul_nonneg lap_pos.le (mul_nonneg (h _) (h _))), ?_⟩
    refine le_trans (add_le_add (show x-j*lap ≤ δ by linarith only [g])
      (mul_le_mul lap_le (mul_le_mul (l _) (l _) (h _) zero_le_one)
        (mul_nonneg (h _) (h _)) (by norm_num))) ?_
    linarith only [hb]

theorem shear (hp : 0 < δ) {x} (g : ∀ t : K, Turn t → 2 * δ < |x-t|)
    {t} (ht : |t| ≤ δ) :
    saw δ (x+t) = saw δ x + t := by
  obtain ⟨j, hj, hl, hu⟩ := locate x
  have r k (hk : IntK k) := g (k*lap) (by
    change IntK (_ / lap)
    rwa [mul_div_cancel_right₀ _ lap_pos.ne'])
  have l := r j hj
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at l
  have u := r _ (hj.add .one)
  rw [abs_of_nonpos (sub_nonpos.mpr hu)] at u
  rw [abs_le] at ht
  rw [linear _ hp hj (by linarith only [ht, l]) (by linarith only [ht, u, hp]),
      linear _ hp hj (by linarith only [l, hp]) hu]
  ring

theorem lifts : LiftsOn (saw δ) univ :=
  LiftsOn.moire
    (LiftsOn.id.add ((LiftsOn.const _).mul ((LiftsOn.const _).sub
      (LiftsOn.id.mul (.const _)).smoothTransition)))
    (LiftsOn.id.mul (.const _))
    (fun _ _ _ _ => trivial)

theorem hol [ElemTheory] {r} (h : Low r δ) (hr : 0 ≤ r) (x : K) :
    Hol (saw δ) (disc r x) := by
  have l : Price 0 lap⁻¹ := neg_zero (G := ℝ) ▸ lap_exact.low.inv
  apply Moire.hol
  · exact Hol.id.mul (.const _)
  · intro u hu
    apply mem_disc.mpr
    rw [mark, mark, ← sub_mul]
    simpa only [add_zero] using ((mem_disc.mp hu).mono hr).mul_price l
  · intro j _
    refine Hol.id.add ((Hol.const _).mul ((Hol.const _).sub ?_))
    refine (hol_smoothTransition ((x-j • lap) * δ⁻¹)).comp (Hol.id.mul (.const _)) ?_
    intro u hu
    apply mem_disc.mpr
    rw [← sub_mul]
    simpa only [add_neg_cancel] using (mem_disc.mp hu).mul_price h.inv

end Teeth

/-- The one slit can be placed at any aperture; a single
direction and all turns suffice. -/
theorem Rig.loom [SmearTheory] [ElemTheory] (h : Rig w s)
    (b : w.b.Boosted (c).w) (a : K)
    (avoid : ∀ q ∈ (c).region, w.b.chart q ∈ R →
      ∀ t, Turn t → w.b.door/4 < |q 3-a-t|) :
    Loom w s R := by
  have m := h.drum_good
  let δ := w.b.door / 8
  have hp : 0 < δ := div_pos h.regular.door.pos (by norm_num)
  have hb : δ ≤ 1 := by
    dsimp [δ]; linarith only [h.regular.offR.1, h.regular.offR.2]
  have low : Low (c).w δ := by
    simpa only [sub_zero] using! (Rig.low_pos h.regular.door).div (Price.ofNat 8) (by norm_num)
  refine ⟨h, b, fun z => Teeth.saw δ (z.2 3 - a), ⟨?_, ?_, ?_, ?_⟩,
    fun _ _ => Teeth.range hp hb _, ?_⟩
  · exact Teeth.lifts.comp ((LiftsOn.id.snd.apply 3).sub (.const a)) (fun _ _ => trivial)
  · intro z hz
    apply (Teeth.hol low m.reg.width (z.2 3 - a)).comp ((Hol.id.snd.apply 3).sub (.const a))
    intro u hu
    rw [mem_disc, sub_sub_sub_cancel_right]
    exact (mem_disc.mp (m.sub hz.2 hu.2)).apply 3
  · intro z _
    have r := Teeth.range hp hb (z.2 3-a)
    exact (Price.ofNat 10).of_le r.1 r.2

  · intro d hd z _
    rw [Prod.snd_add, Pi.add_apply, add_sub_right_comm]
    exact Teeth.periodic _ _ hd.1.2
  · intro z hz n
    unfold Cylinder.Shear
    refine ((WideZ.disc (c).w _).near mem_disc_self).mono ?_
    intro t ht
    simp only [mem_ofPred_eq, Cylinder.next, Course.line_3 m.reg (m.band hz.2)]
    rw [add_sub_right_comm]
    refine Teeth.shear hp (fun u hu => ?_) ?_
    · rw [show 2*δ = w.b.door/4 by dsimp [δ]; ring]
      exact avoid _ hz.2 n u hu
    · rw [mem_disc, sub_zero] at ht
      simpa only [abs_of_pos hp] using (ht.abs_lt low).le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula.Splice
