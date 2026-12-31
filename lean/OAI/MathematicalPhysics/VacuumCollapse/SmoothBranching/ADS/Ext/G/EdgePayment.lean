module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Ignite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.EdgePeelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.GeoArch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorGift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.Final

/-!
Conclusion of ignition (ADS gcompiler): lookahead through the
conjugate pair payments.

# Paying the ledger, refund included

Aggregated wave comparisons. This is the heart of ignition:
use estimates with slack to recover the checkpoint ledger,
actually comparing at the new responses rather than at arbitrary
packed waves. This gives the cubic-price residual estimate of
the prepayment method at the start of the day.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

section
namespace Ignite

open ZoomCalc Set Letter
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

private theorem sk_wash (a : Paint K) :
    Tint.wash (Drum.skew a) = Drum.skew (Tint.wash a) := by
  have e (m : Paint K) (i) : Tint.wash m i = (m i).map (algebraMap K KC) :=
    Einstein.wash_mat _
  let t := (algebraMap K KC).mapMatrix (m := Fin 5)
  have k : t Drum.form = Drum.form := Matrix.ext fun i j => by
    change algebraMap K KC (Drum.form i j) = _
    simp only [Drum.form, Matrix.diagonal_apply]
    split_ifs <;> simp
  funext i
  simp only [e, Drum.skew, Drum.sk]
  have b (m : Sq 5 K) : t ((2:K)⁻¹ • m) = (2:KC)⁻¹ • t m :=
    Matrix.ext fun i j => by
      change algebraMap K KC (2⁻¹*m i j) = 2⁻¹*algebraMap K KC (m i j)
      rw [map_mul, map_inv₀, map_ofNat]
  rw [show Matrix.map _ _ = t _ from rfl, b, map_sub, map_mul, map_mul, k]
  rfl

/-! ## Soft payments -/

variable [Engine] {d : Day} {w : Cache K KC} {r : Notes} {v : Wheel}

abbrev rolls (d : Day) := notes d.toStage d.now

section
variable {X Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

/-- Aggregate payments over delocalized labels. -/
def sumup (d : Day) (f : Label K → X → Y) (x : X) : Y :=
  ∫ᶻ l, f l x ∂rolls d

theorem Draft.sumup_fringe {X₀ Y₀ : Type} [Reps X X₀] [Reps Y Y₀] [AddCommGroup Y₀]
    [Module ℝ Y₀] [RepsCart Y Y₀]
    {P : Pad X} {p} {f : Label K → X → Y} (h : Draft d w)
    (a : Fringe ((page d).prod P) p (Function.uncurry f)) :
    Fringe P (-1+p) (sumup d f) :=
  (a.comp (.pair .right .left)).integral h.mass

end

section

variable {A B Z A₀ B₀ Z₀ : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Tint Z A]
    [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
    [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
    [Tint.Plus Z A] [Tint.Via K Z A] [Tint.Priced Z A]
    {f : A → B} {x y : A} {V : Label K → Bool → Z} {target : B}

theorem Ledger.full (h : Ledger d.toStage d.now f y V target) (k : Draft d w)
    (hd : Price (179/100*d.k) (x-y))
    {R : Label K → B} {W : Label K → A}
    (hR : LiftsOn R (list d)) (hW : LiftsOn W (list d))
    (U : Label K → Bool → Z)
    (pull : ∀ l ∈ list d, difZ f x (W l) + ∑ i, coin f x (U l i) = R l)
    (near : ∀ l ∈ list d, ∀ i, Price (25/10*d.k) (U l i - V l i)) :
    Price (304/100*d.k)
      (f x + integralZ (rolls d) R - target - difZ f x (x - y + integralZ (rolls d) W)) := by
  refine h.pay k.toIntake hd hR hW ?_
  intro l hl
  rw [← pull _ hl, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  have pv := h.pulses.price hl i
  have p := near l hl i
  exact ((h.sleeve.shift (hd.high (by rarith [k.big]))).diff_coin pv
    (deltaLeft (p.mono (by rarith [k.big])) pv) p).mono (by rarith [k.big])

end

/-! ## First: the soft Yang-Mills wave -/

def correctY (d : Day) (w : Cache K KC) (r : Notes) :=
  d.y - w.base + sumup d (zeeY r)

namespace Record

variable (h : Record d w r) {x : KV 4}
include h

theorem ysum : Fringe shore.pad (-1+2*fee d) (sumup d (zeeY r)) :=
  h.sumup_fringe h.payY

theorem ycorr : Fringe shore.pad (-1) (correctY d w r) :=
  (((h.stored.fringe_cord (by rarith)).mono (by rarith)).sub
    ((h.base.restrict (Mesh.pad_mono (Mesh.cord_le_disc.trans
      (Mesh.disc_mono (by rarith) (subset_univ _))))).mono (by rarith))).add
      (h.ysum.mono (by unfold fee; rarith [h.big]))

omit [Engine] in
theorem yskew (hx : x ∈ Yard) : Drum.skew (correctY d w r x) = correctY d w r x := by
  have a : Drum.skewLinear (sumup d (zeeY r) x) = sumup d (zeeY r) x := by
    rw [sumup, map_integralZ]
    refine integralZ_congr fun l hl => ?_
    have e : Tint.wash (Drum.skew (zeeY r l x)) = Tint.wash (zeeY r l x) := by
      rw [sk_wash]
      exact (h.book _ hl).soft.decent.skew x hx
    simpa only [Tint.re_wash, Drum.skewLinear_apply] using congrArg Tint.re e
  rw [correctY, Pi.add_apply, Pi.sub_apply, ← Drum.skewLinear_apply, map_add, map_sub, a]
  rw [Drum.skewLinear_apply, Drum.skewLinear_apply, h.skew, Cache.base, Drum.skew_skew]

open Intake

private theorem bundle_left (hx : x ∈ Yard) :
    bundle x (correctY d w r) =
    yJet d x - yW w x + ∫ᶻ l, bundle x (zeeY r l) ∂rolls d := by
  have a : HolAt (d.y - w.base) x := (h.y_hol x).sub (h.base_hol x)
  rw [correctY, bundle_add a (h.ysum.holAt shore_space.cozy hx),
    bundle_sub (h.y_hol x) (h.base_hol x)]
  exact congrArg _ (h.payY.bundle_integral shore_space.cozy hx)

private theorem bundle_lift (hx : x ∈ Yard) :
    LiftsOn (fun l => bundle x (zeeY r l)) (list d) :=
  ((h.payY.bundle shore_space.cozy (by rarith) shore_space.low).fixRight hx).lift

private theorem ry_gap (hx : x ∈ Yard) (l) (hl : l ∈ list d) (i) :
    Price (25/10*d.k) (bundle x (ry r l i) - yP w x l i) :=
  ((h.singleY hl i).jet_sub yardFirm hx ((h.legLots hl i).atX hx)).mono (by rarith [h.big])

private theorem softYY (hx : x ∈ Yard) :
    Price (304/100*d.k)
      (difZ (fun Y => d.seed.drum.wave d.seed.ink Y x) d.y (correctY d w r)) := by
  have e : yy d.toStage x (yJet d x) = 0 := (h.stamps.yy_eq hx (h.y_hol _) mem_disc_self).symm.trans
    (h.wave _ (yard_hall hx))
  have a := (h.ledgerYY hx).full h.toDraft (h.yJet_near hx)
    (.const 0) (h.bundle_lift hx) _
    (fun _ hl => h.pairY hl hx) (h.ry_gap hx)
  rw [e, integralZ_zero, add_zero, sub_zero] at a
  rw [(h.yy_here hx).difZ (h.ycorr.holAt shore_space.cozy hx), h.bundle_left hx]
  simpa only [sub_zero] using a.sub_symm

private theorem trace_coin (hx : z x = 0) (l) (hl : l ∈ list d) :
    Price (3036/1000*d.k) (Cache.traceZ (zeeY r l) x +
      (2:K) • Tint.re (Cache.traceZ (w.mixed l) x)) := by
  have e := (h.book _ hl).collapse x hx
  have a := (h.crossY hl).trace hx
  have y := yard_wall hx
  rw [trace_sub ((h.rcLots hl).atX y) ((h.mixedLots hl).atX y)] at a
  have b := ((Tint.price_iff (A := Paint K × Paint K)).mp a).1
  rw [Tint.re_sub] at b
  rw [show Cache.traceZ (zeeY r l) x = -(2:K) • Tint.re (Cache.traceZ (rc r l) x) from by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e, neg_smul, neg_add_eq_sub, ← smul_sub]
  exact ((Price.ofNat 2).smul b.sub_symm).mono (by rarith [h.big])

private theorem trace_sum (hx : x ∈ Yard) :
    Cache.traceZ (correctY d w r) x = Cache.traceZ d.y x - Cache.traceZ w.base x +
      ∫ᶻ l, Cache.traceZ (zeeY r l) x ∂rolls d := by
  have a : HolAt (d.y - w.base) x := (h.y_hol x).sub (h.base_hol x)
  rw [correctY, ← trace_sub (h.y_hol x) (h.base_hol x)]
  unfold Cache.traceZ
  rw [integralZ_pair]
  refine Prod.ext rfl ?_
  refine (a.difZ_add (h.ysum.holAt shore_space.cozy hx) _).trans ?_
  exact congrArg (_ + ·) (h.payY.difZ_integral_left shore_space.cozy hx _)

private theorem trace_wall (hx : z x = 0) :
    Price (3035/1000*d.k) (Cache.traceZ (correctY d w r) x) := by
  have m := h.tests.mean.collapse x hx
  have e : Cache.traceZ d.y x = (0, d.seed.drum.initial d.seed.charge d.seed.pot x) :=
    Prod.ext (h.cauchy x hx).1 (h.cauchy x hx).2
  simp only [Check.mean, Bool.cond_false, Cache.collapseMean] at m
  rw [← e] at m
  have y := yard_wall hx
  have l : LiftsOn (fun l => Cache.traceZ (zeeY r l) x) (list d) :=
    (h.payY.fixRight y).lift.pair
      ((h.payY.diff_right shore_space.cozy (dr_wall hx).neg).fixRight y).lift
  have c := price_integralZ_finite h.mass
    (l.add (.smul (.const (2:K)) (h.cost_mixed hx).lift)) (h.trace_coin hx)
  rw [integralZ_add, integralZ_smul] at c
  rw [h.trace_sum y]
  convert (m.sub_symm.mono (q := 3035/1000*d.k) (by rarith [h.big])).add (c.mono (by rarith [h.big])) using 1
  abel

omit h [Engine] in
private theorem priced {p : ℝ} {a : Paint K} : Price p (Tint.wash a) ↔ Price p a := by
  rw [Tint.price_iff (A := Paint K), Tint.re_wash, Tint.im_wash, and_iff_left Price.zero]

theorem ypaid : Lots Yard (3034/1000*d.k) (correctY d w r) := by
  refine (lots yardFirm (h.ycorr.restrict (Mesh.pad_mono shore_space.smaller))).reprice
    (fun x hx => priced.mp ?_)
  obtain ⟨_, c⟩ := Respond.SurfPool.toll h.sound
  refine (Draft.soft_price c (u := Tint.wash (correctY d w r)) (washed h.ycorr)
    (p := 3035/1000*d.k) ?_ ?_ _ hx).mono (by rarith [h.big])
  · intro y hy
    rw [← c.lin hy (h.ycorr.holAt shore_space.cozy hy) ((disc_mem_nhdsZ 1000).mono
      (fun _ hj => h.yskew (yardFirm.disc hy hj))), priced]
    exact (h.softYY hy).mono (by rarith [h.big])
  · intro y e
    refine ⟨priced.mpr (h.trace_wall e).1, ?_⟩
    let L := (Tint.axes K (Paint KC)).symm.toLinearMap.comp (LinearMap.inl ..)
    have j := h.ycorr.holAt shore_space.cozy (yard_wall e)
    change Price _ (difZ (fun z => L (correctY d w r z)) y _)
    rw [((j.hasDifZ _).linear L).difZ]
    exact priced.mpr (h.trace_wall e).2

private theorem fabric_paid (hx : x ∈ Yard) :
    Price (3033/1000*d.k) (d.g x + sumup d (zeeF r) x - d.seed.g x) := by
  have a := (h.ledgerFab hx).full h.toDraft (h.yJet_near hx)
    (h.payF.fixRight hx).lift (h.bundle_lift hx) _
    (fun _ hl => h.pairF hl hx) (h.ry_gap hx)
  rw [← h.bundle_left hx] at a
  rw [h.fab _ (yard_hall hx), fabric_eq d.toStage]
  exact deltaLeft (a.mono (by rarith [h.big]))
    (((h.stamps.fabric.sleeve hx).price_dif (h.ypaid.jet yardFirm hx)).mono (by rarith [h.big]))

theorem foam_paid (hx : x ∈ d.booth.Ice d.ret) :
    Price (3033/1000*d.k)
      (yardCurtain x • (d.g x - d.seed.g x) + sumup d (zeeG r) x) := by
  have e : sumup d (zeeG r) x = yardCurtain x • sumup d (zeeF r) x := by
    rw [sumup, sumup, ← integralZ_smul]
    exact integralZ_congr fun _ hl => h.stencil hl hx
  rw [e, ← smul_add, sub_add_eq_add_sub]
  by_cases a : x ∈ Yard
  · exact ((curtain.price hx).smul (h.fabric_paid a)).mono (by rarith)
  · rw [curtain.vanish hx a, zero_smul]
    exact .zero

end Record

/-! ## The ignition command -/

def returnG (d : Day) (w : Cache K KC) (v : Wheel) (l : Label K) :=
  refund d w v l true + refund d w v l false

def matchG (d : Day) (w : Cache K KC) (v : Wheel) (x : KV 4) : Sq 4 K :=
  (yardCurtain x - 1) • (d.g x - d.seed.g x) +
    sumup d (returnG d w v) x

namespace Spin

variable (s : Spin d w v) {x : KV 4}
include s

theorem return_fringe :
    Fringe (wavePad d) (185/100*d.k) (Function.uncurry (returnG d w v)) :=
  (s.refund_fringe true).add (s.refund_fringe false)

omit [Engine] in
theorem diff_fringe :
    Fringe (rink d).pad (18/10*d.k) (fun x => d.g x - d.seed.g x) :=
  ((s.cloth.stored.fringe_cord (by rarith)).sub (s.storedG.fringe_cord (by rarith))).reprice
    fun x _ => s.g_near x

theorem match_fringe :
    Fringe (rink d).pad (18/10*d.k) (matchG d w v) :=
  (((curtain.toFringe.sub (.const .one)).smul s.diff_fringe).mono (by rarith)).add
    ((s.sumup_fringe s.return_fringe).mono (by rarith [s.big]))

private theorem match_dark (a : x ∉ band) :
    matchG d w v x = (yardCurtain x - 1) • (d.g x - d.seed.g x) := by
  rw [matchG, sumup, integralZ_congr (g := fun _ => 0) (fun l hl => ?_), integralZ_zero, add_zero]
  simp [returnG, s.refund_dark hl _ a]

theorem match_wall (a : x ∈ Foam 1) : matchG d w v x = 0 := by
  have k := foam_mono (by norm_num : (1:K) ≤ 2) a
  rw [s.match_dark (fun e => e.1 k), yardCurtain_one k, sub_self, zero_smul]

theorem match_seat {y} (hy : y ∈ d.booth.Reel d.ret) :
    (d.g + matchG d w v) (d.booth.seat y) = d.seed.g (d.booth.seat y) := by
  have u := s.seat_far hy
  have k : High 0 (3 * wallUnit) :=
    ((Price.ofNat 3).mul (Price.mon wallFee)).high (by simpa using wallFee_pos)
  have b := k.abs_lt_mon
  rw [mon_zero, abs_lt] at b
  rw [Pi.add_apply, s.match_dark (fun j => u.asymm (band_small j)),
    yardCurtain_zero (b.2.trans u).le, zero_sub, neg_one_smul]
  abel

theorem match_tile : Tiles d.booth.trueSpace (matchG d w v) := by
  intro t a x
  have p := d.booth.space_true.trans a
  simp only [matchG, yardCurtain, shift_z a, s.cloth.stored.tile p, s.storedG.tile p, sumup]
  refine congrArg _ (integralZ_congr fun l hl => ?_)
  simp only [returnG, Pi.add_apply, s.refund_period hl true a, s.refund_period hl false a]

theorem match_sym [Cal.ZoomTheory] (x) : (matchG d w v x).IsSymm := by
  have k : (d.seed.g x).IsSymm := .smul (by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]) _
  refine (((s.cloth.symm x).sub k).smul _).add ?_
  unfold sumup
  change (Matrix.transposeLinearEquiv _ _ K K).toLinearMap (integralZ _ _) = _
  rw [map_integralZ]
  exact integralZ_congr fun _ hl => (s.refund_sym hl true).add (s.refund_sym hl false)

end Spin

/-! ## Final settlements -/

private theorem Draft.settle (h : Draft d w)
    {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {x y u : A} {e : B}
    (s : Sleeve x f)
    (n : Price (179/100*d.k) (y-x))
    (p : Price (304/100*d.k) (f x + e - 0 - difZ f x u))
    (q : Price (303/100*d.k) (y-x+u)) :
    Price (3*d.k) (f y + e) := by
  have a := s.taylor (n.high (by rarith [h.big])) n
  have b := s.price_dif q
  rw [s.holAt.difZ_dir_add] at b
  convert ((p.mono (q := 3*d.k) (by rarith [h.big])).add
    (a.mono (by rarith [h.big]))).add (b.mono (by rarith [h.big])) using 1
  abel

namespace Run

open Intake Record

variable [Cal.ZoomTheory] [EE.Theory] [WAction.Theory] (h : Run d w r v)
include h

theorem optic {y} (hy : y ∈ d.booth.Reel d.ret) :
    Price (3*d.k) (d.booth.kl (d.g + matchG d w v) d.seed.a d.seed.hi y + sumup d (zeeO r) y) := by
  have s := h.stamps.opt_seed.sleeve hy
  have a := (h.ledger_opt hy).full h.toDraft (h.oJet_near y)
    (h.payO.fixRight hy).lift (.const 0)
    (fun l i => bundleOpt d.toStage y (ro r l i))
    (fun _ hl => by
      rw [show difZ (opt d.toStage d.seed.loft y) (oJet d y) 0 = 0 from map_zero s.holAt.difZLinear, zero_add]
      exact h.pairO hl hy)
    (fun _ hl i => h.agree_opt hl i hy)
  rw [integralZ_zero, add_zero] at a
  rw [Seed.hi, opt_eq d.toStage d.seed.loft y (d.g + matchG d w v, d.seed.a),
    bundleOpt_congr _ (v := (d.g + matchG d w v, d.seed.a)) (w := (d.seed.g, d.seed.a))
      (h.match_seat hy) Filter.EventuallyEq.rfl]
  refine h.settle s (h.oJet_near y).sub_symm a ?_
  rw [sub_add_sub_cancel, sub_self]
  exact .zero

private def receipt (d : Day) (w : Cache K KC) (r : Notes) (v : Wheel) (l : Label K) :=
  zeeG r l - returnG d w v l

omit [Cal.ZoomTheory] [EE.Theory] [WAction.Theory] in
private theorem receipt_fringe :
    Fringe (span d (field d)) (185/100*d.k) (Function.uncurry (receipt d w r v)) :=
  (h.payG.mono (by unfold fee; rarith [h.big])).sub
    (h.return_fringe.restrict (span_mono field_rink))

variable {x : KV 4}

omit [Cal.ZoomTheory] [EE.Theory] [WAction.Theory] in
private theorem matchLots :
    Lots (d.booth.Ice d.ret) (18/10*d.k) (matchG d w v) :=
  lots h.iceFirm (h.match_fringe.restrict (Mesh.pad_mono
    ((h.field_dial true).toSpace.smaller.trans field_rink)))

omit [Cal.ZoomTheory] [EE.Theory] [WAction.Theory] in
private theorem receipt_residual :
    Lots (d.booth.Ice d.ret) (3033/1000*d.k)
      (matchG d w v + (d.g - d.seed.g + sumup d (receipt d w r v))) := by
  have k := (h.field_dial true).toSpace.smaller
  have j := lots h.iceFirm ((h.sumup_fringe h.receipt_fringe).restrict (Mesh.pad_mono k))
  have b := lots h.iceFirm (h.diff_fringe.restrict (Mesh.pad_mono (k.trans field_rink)))
  refine ⟨fun hx => (h.matchLots.hol hx).add ((b.hol hx).add (j.hol hx)), ?_⟩
  intro y hy
  simp only [Pi.add_apply, Pi.sub_apply, matchG, sumup, receipt, integralZ_sub, sub_smul, one_smul]
  convert h.foam_paid hy using 1
  unfold sumup
  abel

private theorem receipt_bill (hx : x ∈ sea d) (l) (hl : l ∈ list d) :
    Price (31/10*d.k)
      (zeeE r l x -
        (bill d x (receipt d w r v l) + ∑ i, debt d x (w.dg l i))) := by
  have hi := sea_subset_ice hx
  have k := (h.ejacket hx).holAt
  have a : HolAt (returnG d w v l) x :=
    (h.return_fringe.fixLeft hl).holAt h.iceBelt.cozy hi
  rw [← h.pairE hl hi, bill, receipt, bundle_sub (h.zeeG_hol hl hi) a, returnG,
    bundle_add (h.refund_hol hl true hi) (h.refund_hol hl false hi),
    k.difZ_dir_sub, k.difZ_dir_add, Fintype.sum_bool, Fintype.sum_bool]
  refine Price.mono (p := 34/10*d.k) ?_ (by rarith [h.big])
  convert (h.rebate_rg hl true hx).add (h.rebate_rg hl false hx) using 1
  unfold bill debt
  abel

theorem vacuum (hx : x ∈ sea d) :
    Price (3*d.k) (WAction.B omega (d.g + matchG d w v) x + sumup d (zeeE r) x) := by
  have hi := sea_subset_ice hx
  have k := (h.field_dial true).toSpace
  have a := (h.ledger_ein hx).pay h.toIntake (h.gJet_near x) (h.payE.fixRight hi).lift
    (((h.receipt_fringe.bundle k.cozy (by rarith) k.low).fixRight hi).lift) (h.receipt_bill hx)
  have e : bundle x (sumup d (receipt d w r v)) =
      ∫ᶻ l, bundle x (receipt d w r v l) ∂rolls d :=
    h.receipt_fringe.bundle_integral k.cozy hi
  have hg := h.g_hol x
  have hm := h.matchLots.atX hi
  have j := (h.sumup_fringe h.receipt_fringe).holAt k.cozy hi
  have b : HolAt (d.g - d.seed.g) x := hg.sub (h.storedG_hol x)
  have c := h.receipt_residual.jet h.iceFirm hi
  rw [bundle_add hm (show HolAt (_+_) x from b.add j), bundle_add b j,
    bundle_sub hg (h.storedG_hol x), e] at c
  rw [ein_eq (show HolAt (d.g + matchG d w v) x from hg.add hm), bundle_add hg hm]
  refine h.settle (h.ejacket hx) ?_ a ?_
  · rw [gJet, add_sub_cancel_left]
    exact (h.matchLots.jet h.iceFirm hi).mono (by rarith [h.big])
  · rw [gJet, add_sub_cancel_left]
    exact c.mono (by rarith [h.big])

end Run

end Ignite
end

/-! # Using the conjugate-pair probes

Debt at the first activation (before the first soft input) is
expressed using all of today's slots. We have proved estimates with
debt summed over labels, not slots. Now organize back into slots.
-/

section
namespace Ignite

open ZoomCalc
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

section
variable [IntegrationTheory]
    {A A₀ : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
include A₀

private theorem tri (f : K → A) :
    integralZ (gridBoxZ 0 2) f = ∑ i : Fin 3, f i.val := by
  have mem (i : Fin 3) : (i.val : K) ∈ (gridBoxZ 0 2).set :=
    mem_gridBoxZ_set_k.mpr ⟨.natCast _, by positivity, by exact_mod_cast (show i.val ≤ 2 by omega)⟩
  have at_i (x) (hx : x ∈ (gridBoxZ (0:K) 2).set) : ∃ i : Fin 3, (i.val : K) = x := by
    obtain ⟨h, h₀, h₂⟩ := mem_gridBoxZ_set_k.mp hx
    obtain h₀|rfl := h₀.lt_or_eq
    · obtain h₁|rfl := (show 1 ≤ x by simpa using IntK.zero.add_one_le h h₀).lt_or_eq
      · have w := IntK.one.add_one_le h h₁
        norm_num at w
        exact ⟨2, by norm_num; exact le_antisymm w h₂⟩
      · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  let g (i : Fin 3) (x : K) := if x = i.val then f x else 0
  have e (i : Fin 3) : integralZ (gridBoxZ 0 2) (g i) = f i.val :=
    (gridBoxZ_eq_single (mem i) (fun _ _ n => ite_eq_right n)).trans (ite_eq_left rfl)
  simp_rw [← e]
  rw [← integralZ_sum]
  refine integralZ_congr fun x hx => ?_
  obtain ⟨i, rfl⟩ := at_i x hx
  simp [g, Fin.val_inj]

private theorem slotting (c : Catalyst K) (q : K) {f : Label K → A}
    (h : LiftsOn f (c.labels q).set) :
    integralZ (c.labels q) f =
      ∫ᶻ m, (∑ i : Fin 3, ∫ᶻ j, f (m,i.val,j) ∂c.harmonics) ∂(c.slots q) := by
  unfold Catalyst.labels at *
  rw [gridBoxZ_prod h]
  rw [gridBoxZ_set_prod] at h
  refine integralZ_congr fun m hm => ?_
  rw [gridBoxZ_prod (h.comp (.pair (.const m) .id) (fun _ hx => ⟨hm,hx⟩))]
  exact tri _

end

open Metre

section
variable [IntegrationTheory] {d : Day} {r : Notes} {w : Cache K KC}
    (h : Record d w r) (g : Probe.Solo d r)
include h g

private theorem first_ein {x} (hx : x ∈ d.booth.Ice d.ret) :
    d.firstDebt.1 x = sumup d (zeeE r) x := by
  rw [Day.firstDebt, fst_batch, batch_apply, batch_integral, sumup,
    slotting d.now d.seed.beats (f := fun l => zeeE r l x) (h.payE.fixRight hx).lift]
  refine integralZ_congr fun m hm => ?_
  rw [Prod.fst_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.smog_link m hm, fst_batch, batch_apply, batch_integral]

private theorem first_opt {x} (hx : x ∈ d.booth.Reel d.ret) :
    d.firstDebt.2 x = sumup d (zeeO r) x := by
  rw [Day.firstDebt, snd_batch, batch_apply, batch_integral, sumup,
    slotting d.now d.seed.beats (f := fun l => zeeO r l x) (h.payO.fixRight hx).lift]
  refine integralZ_congr fun m hm => ?_
  rw [Prod.snd_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.smog_link m hm, snd_batch, batch_apply, batch_integral]

end

/-- Can pay today's quadratic debts at zero, using just
one metric correction. This is what we need to start the
activation process. -/
theorem Draft.ignites [Engine] [Cal.ZoomTheory] [WAction.Theory] [EE.Theory] [Probe.Theory]
    {d : Day} {w : Cache K KC} (h : Draft d w) (hk : 10^200 ≤ d.k) :
    d.Ignites := by
  obtain ⟨r, g⟩ := Probe.Theory.solo h.sound hk
  obtain ⟨v, f⟩ := h.cast
  have o : Record d w r := ⟨h, g.book, g.calm, g.lift⟩
  have s : Run d w r v := ⟨o, f.vc, f.axle⟩
  refine ⟨matchG d w v, ?_, f.match_tile.on, fun x _ => f.match_sym x,
    fun _ _ => f.match_wall, ?_, ?_⟩
  · rw [pace_zero, show (1.7:ℝ) = 17/10 by norm_num]
    exact f.match_fringe.mono (by rarith [h.big])
  · intro x hx
    rw [first_ein o g (sea_subset_ice hx)]
    exact s.vacuum hx
  · intro x hx
    rw [first_opt o g hx]
    exact s.optic hx

end Ignite
end

/-! # Assembling a whole step -/

section
namespace Foundry

open ZoomCalc Ignite

variable [Request] [Design] [Block] [Foundry]

/-- Checkpoint to checkpoint. One stage of the iteration. -/
theorem makeAdvance [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [Letter.Theory] [Catalyst.Theory] [Bell.Theory] [Bell.WindowTheory] [SpoolTheory]
    [PorchTheory] [Mono.Theory] [Respond.SurfPool] [Cal.ZoomTheory] [WAction.Theory]
    [EE.Theory] [Probe.Theory] [ArchSea] [TorSea] [Peel] : Advance := by
  let : Engine := by constructor <;> infer_instance
  constructor
  refine (Peel.peel.toStage.and (ArchSea.repair.and
    (TorSea.established.and (.height (10^200))))).mp ?_
  rintro _ s hs ⟨peel, repair, tor, height⟩ w c good sharp tests k low high c' good'
  change 10^200 ≤ s.k at height
  have large : (10:ℝ)^200 ≤ s.k := by exact_mod_cast height
  have hues : s.Hues := Tor.Sound.prism tor (-1/8) (by constructor <;> norm_num)
  have h : Intake s c w :=
    ⟨hs, le_trans (by norm_num) large, good, sharp, tests, hues⟩
  obtain ⟨d, rfl, _, rfl, rfl, g⟩ := draft h large repair good' low high
  exact peel d rfl g.sound (g.ignites height) g.pen_near

end Foundry
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Foundry.makeAdvance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
