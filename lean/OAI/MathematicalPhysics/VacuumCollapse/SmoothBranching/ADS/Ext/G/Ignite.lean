module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.EdgeKeys
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.EdgeGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Einstein
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
Next in ignition (ADS gcompiler): single-leg comparisons.

# Comparing the current and incoming waves: variations

We now have both candidates:

* The current responses (fields from the response probe).
* The incoming waves of the checkpoint, including witnesses for
  individual legs and for leg interactions at the wall.

We will compare on each label. At the wall we can compare by
solving linearized equations directly. Further away, we will
have to allow a gauge adjustment.

This first part treats the current waves themselves, translating them
into the same language as we use for the incoming ones, in
particular writing their equations via variations on finite jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Ignite

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

section

open ZoomCalc Set Letter
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

open Probe

/-- Register of responses, with the checkpoint and day. -/
structure Record (d : Day) (w : Cache K KC) (r : Label K → Doublet) : Prop
    extends Draft d w where
  book : ∀ l ∈ list d,
    Doublet.Book d (nominal d) yardCurtain .solo l.slot.chord
      (0.98 * d.k) (d.currentPhase l) (d.booth.wavelet d.now 1 d.k l) (r l)
  calm : ∀ l ∈ list d, Probe.Calm d yardCurtain (Tint.wash (r l).soft)
  liftR : Doublet.Lift d (list d) r

abbrev Notes := Label K → Doublet

section
variable (r : Notes) (l : Label K)

abbrev ry (i) := ((r l).leg i).y
abbrev rg (i) := ((r l).leg i).g
abbrev ra (i) := ((r l).leg i).a
abbrev rx (i) := ((r l).leg i).ξ
abbrev rm (i) := ((r l).leg i).m

abbrev rc := (r l).cross.y

abbrev zeeY := (r l).soft.y
abbrev zeeG := (r l).soft.g
abbrev zeeF := (r l).soft.m
abbrev zeeA := (r l).soft.a
abbrev zeeE := (r l).soft.E
abbrev zeeO := (r l).soft.O

end

/-! ## Regularity -/

private theorem fund (d : Day) : fee d ≤ 0.98*d.k := by
  rw [show (0.98 : ℝ) = 98/100 by norm_num, fee]
  rarith [Nat.cast_nonneg (α := ℝ) d.k]

section

variable {I I₀ Z Z₀ B B₀ : Type} [Reps I I₀] {P : Pad I} {p : ℝ}
    [Reps Z Z₀] [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
    [Reps B B₀] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    [Tint Z B] [Tint.Plus Z B] [Tint.Via K Z B] [Tint.Priced Z B]

theorem unwave {f : I → Z} (h : Fringe P p f) : Fringe P p (fun i => Tint.re (f i)) :=
  (h.linearMap (Tint.axes K Z).toLinearMap (fun _ => Tint.price_iff.mp)).fst

variable [Hue B Z]

theorem unwashed {f : I → B} (h : Fringe P p (fun i => Tint.wash (f i))) :
    Fringe P p f :=
  (unwave h).congr fun _ _ => Tint.re_wash _

theorem washed {f : I → B} (h : Fringe P p f) : Fringe P p (fun i => Tint.wash (f i)) := by
  refine h.linearMap ((Tint.axes K Z).symm.toLinearMap.comp (LinearMap.inl ..)) ?_
  intro _ hx
  refine (Tint.price_iff (A := B)).mpr ?_
  change Price _ ((Tint.axes K Z) ((Tint.axes K Z).symm (_, 0)))
  rw [LinearEquiv.apply_symm_apply]
  exact ⟨hx, .zero⟩

end

variable {d : Day} {w : Cache K KC} {r : Notes}

private theorem from_probe {X X₀ Y Y₀ : Type} [Reps X X₀] [Reps Y Y₀]
    [Prices Y] [Arcs X] [Arcs Y] [AddCommGroup Y] [Module KC Y] [SMul ℂ Y₀] [RepsSMul KC ℂ Y Y₀]
    {M : Mesh X} {φ : Label K × X → K}
    {f : Label K × X → Y} {W p q}
    (a : LiftsOn φ (span d M).s)
    (b : LiftsOn f (span d M).s)
    (c : ∀ l ∈ list d, Fringe M.pad p (fun x => KC.wave (-φ (l, x)) • f (l, x)))
    (e : ∀ l ∈ list d, ∀ x ∈ M.s, (l, x) ∉ W → f (l, x) = 0) (k : q ≤ p) :
    Charged (span d M) W φ q f := by
  refine ⟨(Fringe.of_loose (a.neg.wave.smul b) c).mono k, ?_⟩
  rintro ⟨l, x⟩ ⟨hl, hx⟩ o
  rw [e l hl x hx o, smul_zero]

namespace Record
variable [Engine] (h : Record d w r)
include h

private theorem window_glint {l : Label K} {i x legs} (k : Window d l.slot.chord legs x)
    (hi : i ∈ legs) :
    glint d l i x :=
  h.ground.windows.opal_mono (by norm_num) (k i hi)

private theorem wall_probe (i) :
    Charged (span d shore) (pane d true) (tone d i) (fee d)
      (fun t => ((r t.1).leg i).1 t.2) := by
  refine from_probe (h.shore_dial i).ready.lift (h.liftR.leg i).wall
    (fun l hl => ((h.book l hl).first.hard i).stripped.wall) ?_ (fund d)
  intro l hl x hx a
  exact ((h.book l hl).first.hard i).wall x hx fun k =>
    a ((h.glint_yard i true hx).mp (h.window_glint k (mem_singleton _)))

private theorem ice_probe (i) :
    Charged (span d (field d)) (pane d i) (tone d i) (fee d)
      (fun t => ((r t.1).leg i).2.1 t.2) := by
  refine from_probe (h.field_dial i).ready.lift (h.liftR.leg i).ice
    (fun l hl => ((h.book l hl).first.hard i).stripped.ice) ?_ (fund d)
  intro l hl x hx a
  exact ((h.book l hl).first.hard i).ice x hx fun k => a (h.window_glint k (mem_singleton _))

private theorem reel_probe (i) :
    Charged (span d (lens d)) (peep d i) (beep d i) (fee d)
      (fun t => ((r t.1).leg i).2.2 t.2) := by
  refine from_probe (h.lens_dial i).ready.lift (h.liftR.leg i).reel
    (fun l hl => ((h.book l hl).first.hard i).stripped.reel) ?_ (fund d)
  intro l hl x hx a
  exact ((h.book l hl).first.hard i).reel x hx fun k => a (h.window_glint k (mem_singleton _))

private theorem cross_probe :
    Charged (span d shore) (pane d true) (chord d) (2*fee d)
      (fun t => (r t.1).cross.1 t.2) := by
  refine from_probe h.chord_dial.ready.lift h.liftR.cross.wall
    (p := 2*(0.98*d.k)) ?_ ?_ (mul_le_mul_of_nonneg_left (fund d) (by norm_num))
  · intro l hl
    refine (h.book l hl).cross.stripped.wall.congr (fun x _ => ?_)
    dsimp only [strip, Pi.sub_apply]
    rw [sub_eq_add_neg]
  · exact fun l hl x hx a =>
      (h.book l hl).cross.wall x hx fun k => a (h.window_glint k trivial)

omit [Engine] in
private theorem soft_wall :
    Fringe (span d shore) (2*fee d) (fun t => (r t.1).soft.1 t.2) :=
  Fringe.of_loose h.liftR.soft.wall fun l hl =>
    (unwashed (h.book l hl).soft.regular.wall).mono
      (mul_le_mul_of_nonneg_left (fund d) (by norm_num))

omit [Engine] in
private theorem soft_ice :
    Fringe (span d (field d)) (2*fee d) (fun t => (r t.1).soft.2.1 t.2) :=
  Fringe.of_loose h.liftR.soft.ice fun l hl =>
    (unwashed (h.book l hl).soft.regular.ice).mono
      (mul_le_mul_of_nonneg_left (fund d) (by norm_num))

omit [Engine] in
private theorem soft_reel :
    Fringe (span d (lens d)) (2*fee d) (fun t => (r t.1).soft.2.2 t.2) :=
  Fringe.of_loose h.liftR.soft.reel fun l hl =>
    (unwashed (h.book l hl).soft.regular.reel).mono
      (mul_le_mul_of_nonneg_left (fund d) (by norm_num))

theorem charge_ry (i) :
    Charged (span d shore) (pane d true) (tone d i) (fee d)
      (fun t => ry r t.1 i t.2) :=
  (h.wall_probe i).hem.fst

theorem charge_rm (i) :
    Charged (span d shore) (pane d true) (tone d i) (fee d)
      (fun t => rm r t.1 i t.2) :=
  (h.wall_probe i).hem.snd

theorem charge_rg (i) :
    Charged (span d (field d)) (pane d i) (tone d i) (fee d)
      (fun t => rg r t.1 i t.2) :=
  (h.ice_probe i).hem.fst

theorem charge_rx (i) :
    Charged (span d (field d)) (pane d i) (tone d i) (fee d)
      (fun t => rx r t.1 i t.2) :=
  (h.ice_probe i).hem.snd.snd

theorem charge_ra (i) :
    Charged (span d (lens d)) (peep d i) (beep d i) (fee d)
      (fun t => ra r t.1 i t.2) :=
  (h.reel_probe i).hem.fst

theorem charge_rc :
    Charged (span d shore) (pane d true) (chord d) (2*fee d)
      (fun t => rc r t.1 t.2) :=
  (h.cross_probe).hem.fst

omit [Engine] in
theorem payY :
    Fringe (span d shore) (2*fee d) (fun t => zeeY r t.1 t.2) :=
  h.soft_wall.fst

omit [Engine] in
theorem payF :
    Fringe (span d shore) (2*fee d) (fun t => zeeF r t.1 t.2) :=
  h.soft_wall.snd

omit [Engine] in
theorem payG :
    Fringe (span d (field d)) (2*fee d) (fun t => zeeG r t.1 t.2) :=
  h.soft_ice.fst

omit [Engine] in
theorem payE :
    Fringe (span d (field d)) (2*fee d) (fun t => zeeE r t.1 t.2) :=
  h.soft_ice.snd.fst

omit [Engine] in
theorem payA :
    Fringe (span d (lens d)) (2*fee d) (fun t => zeeA r t.1 t.2) :=
  h.soft_reel.fst

omit [Engine] in
theorem payO :
    Fringe (span d (lens d)) (2*fee d) (fun t => zeeO r t.1 t.2) :=
  h.soft_reel.snd

variable {l} (hl : l ∈ list d)
include hl

theorem ryLots (i) : Lots Yard (fee d) (ry r l i) :=
  (h.charge_ry i).lots (h.shore_dial i) hl

theorem rmLots (i) : Lots Yard (fee d) (rm r l i) :=
  (h.charge_rm i).lots (h.shore_dial i) hl

theorem rgLots (i) : Lots (d.booth.Ice d.ret) (fee d) (rg r l i) :=
  (h.charge_rg i).lots (h.field_dial i) hl

theorem rxLots (i) : Lots (d.booth.Ice d.ret) (fee d) (rx r l i) :=
  (h.charge_rx i).lots (h.field_dial i) hl

theorem raLots (i) : Lots (d.booth.Reel d.ret) (fee d) (ra r l i) :=
  (h.charge_ra i).lots (h.lens_dial i) hl

theorem rcLots : Lots Yard (2*fee d) (rc r l) :=
  (h.charge_rc).lots (h.chord_dial) hl

end Record

/-! ## Equations -/

namespace Draft
variable [Engine] (h : Draft d w)
include h

theorem yy_here {x} (hx : x ∈ Yard) :
    FactorsAt (fun y => d.seed.drum.wave d.seed.ink y x) d.y {v | HolAt v x}
      (yy d.toStage x) (bundle x) :=
  h.stamps.yy_factorsAt hx (h.y_hol _) mem_disc_self

end Draft

private theorem gram [ArcTheory]
    {A Z J JC B W : Type}
    [AddCommGroup A] [Module K A]
    [AddCommGroup J] [Module K J] [Prices J] [Arcs J] [Cart J]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup W]
    [Tint Z A] [Hue A Z] [Tint JC J] [Hue J JC] [Tint W B] [Hue B W] [Tint.Plus W B]
    {f : A → B} {g : J → B} {j : A → J} {V : Set A} {x : A}
    (h : FactorsAt f x V g j) (s : Sleeve (j x) g)
    {v : A} (hv : v ∈ V)
    {u : Bool → Z} {b : W}
    (eq : var1 f x (Tint.wash v) + ∑ i, var2 f x (u i) (Tint.bar (u i)) = b)
    {z : Bool → JC}
    (e : ∀ i, var2 f x (u i) (Tint.bar (u i)) = var2 g (j x) (z i) (Tint.bar (z i))) :
    difZ g (j x) (j v) + ∑ i, coin g (j x) (z i) = Tint.re b := by
  rw [← eq, Tint.re_add, var1, tint, Tint.re_pack, Tint.re_wash, h.difZ hv]
  simp only [Fintype.sum_bool, Tint.re_add, e, s.coin_eq]

private theorem packet [ArcTheory]
    {A Z B W : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup W] [Tint W B] [Hue B W] [Tint.Plus W B]
    [Tint Z A] [Hue A Z] [Tint.Plus Z A] [Tint.Via K Z A]
    {f : (KV 4 → A) → B} {g : Bundle A → B} {x y}
    (h : FactorsAt f y {v | HolAt v x} g (bundle x)) (s : Sleeve (bundle x y) g)
    {v} (hv : HolAt v x)
    {u : Bool → KV 4 → Z} (hu : ∀ i, HolAt (u i) x)
    {b : W}
    (eq : var1 f y (Tint.wash v) + ∑ i, var2 f y (u i) (Tint.bar (u i)) = b) :
    difZ g (bundle x y) (bundle x v) +
      ∑ i, coin g (bundle x y) (bundle x (u i)) = Tint.re b := by
  refine gram h s hv eq (fun i => ?_)
  rw [h.var2_bundle (hu i) (bar_hol (hu i)), bundle_bar (hu i)]

namespace Record
variable [Engine] (h : Record d w r)
    {l} (hl : l ∈ list d) {x : KV 4}
include h hl

theorem ry_eq (hx : x ∈ Yard) (i) :
    var1 (yy d.toStage x) (yJet d x) (bundle x (ry r l i)) = 0 :=
  ((h.yy_here hx).var1_bundle ((h.ryLots hl i).atX hx)).symm.trans
    (((h.book _ hl).first.hard i).rows.wave _ hx)

theorem rc_eq (hx : x ∈ Yard) :
    var1 (yy d.toStage x) (yJet d x) (bundle x (rc r l)) +
      var2 (yy d.toStage x) (yJet d x) (bundle x (ry r l true))
        (Tint.bar (bundle x (ry r l false))) = 0 := by
  have hp := (h.ryLots hl true).atX hx
  have hn := (h.ryLots hl false).atX hx
  unfold yJet
  rw [← bundle_bar hn, ← (h.yy_here hx).var2_bundle hp (bar_hol hn),
    ← (h.yy_here hx).var1_bundle ((h.rcLots hl).atX hx)]
  exact (h.book _ hl).cross.rows.wave _ hx

theorem zeeY_hol (hx : x ∈ Yard) : HolAt (zeeY r l) x :=
  (h.payY.fixLeft hl).holAt shore_space.cozy hx

theorem pairY (hx : x ∈ Yard) :
    difZ (yy d.toStage x) (yJet d x) (bundle x (zeeY r l)) +
      ∑ i, coin (yy d.toStage x) (yJet d x) (bundle x (ry r l i)) = 0 :=
  (packet (h.yy_here hx) (h.stamps.yy.sleeve hx) (h.zeeY_hol hl hx)
    (fun i => (h.ryLots hl i).atX hx) ((h.book _ hl).soft.rows.wave _ hx)).trans Tint.re_zero

theorem rm_eq (hx : x ∈ Yard) (i) :
    var1 (fabric d.toStage x) (yJet d x) (bundle x (ry r l i)) = rm r l i x :=
  ((fabric_factorsAt _ (h.y_hol _)).var1_bundle ((h.ryLots hl i).atX hx)).symm.trans
    (((h.book _ hl).first.hard i).rows.fabric _ hx)

theorem pairF (hx : x ∈ Yard) :
    difZ (fabric d.toStage x) (yJet d x) (bundle x (zeeY r l)) +
      ∑ i, coin (fabric d.toStage x) (yJet d x) (bundle x (ry r l i)) = zeeF r l x :=
  (packet (fabric_factorsAt _ (h.y_hol _)) (h.stamps.fabric.sleeve hx) (h.zeeY_hol hl hx)
    (fun i => (h.ryLots hl i).atX hx) ((h.book _ hl).soft.rows.fabric _ hx)).trans
    (Tint.re_wash (zeeF r l x))

theorem zeeG_hol (hx : x ∈ d.booth.Ice d.ret) : HolAt (zeeG r l) x :=
  (h.payG.fixLeft hl).holAt h.fieldBelt.cozy hx

theorem rg_eq (hx : x ∈ d.booth.Ice d.ret) (i) :
    var1 (ein x) (gJet d x) (bundle x (rg r l i)) +
      Waves.jump (Tint.wash d.g) (Tint.wash d.booth.T) (rx r l i) x = 0 := by
  have e : var1 (ein x) (gJet d x) (bundle x (rg r l i)) = ((r l).leg i).E x :=
    ((ein_factorsAt (h.g_hol _)).var1_bundle ((h.rgLots hl i).atX hx)).symm.trans
      (((h.book _ hl).first.hard i).rows.ein _ hx)
  rw [e]
  exact ((h.book _ hl).first.single i).jump _ hx

theorem pairE (hx : x ∈ d.booth.Ice d.ret) :
    difZ (ein x) (gJet d x) (bundle x (zeeG r l)) +
      ∑ i, coin (ein x) (gJet d x) (bundle x (rg r l i)) = zeeE r l x :=
  (packet (ein_factorsAt (h.g_hol _)) (h.stamps.ein.sleeve hx) (h.zeeG_hol hl hx)
    (fun i => (h.rgLots hl i).atX hx) ((h.book _ hl).soft.rows.ein _ hx)).trans
    (Tint.re_wash (zeeE r l x))

omit [Engine] in
theorem stencil (hx : x ∈ d.booth.Ice d.ret) :
    zeeG r l x = yardCurtain x • zeeF r l x := by
  have u : Tint.wash (zeeG r l x) = yardCurtain x • Tint.wash (zeeF r l x) :=
    (h.calm _ hl).stencil _ hx
  simpa only [Tint.re_smul, Tint.re_wash] using congrArg Tint.re u

abbrev kl (d : Day) := opt d.toStage d.seed.loft
abbrev ro (r : Notes) (l : Label K) (i : Bool) := (rg r l i, ra r l i)

variable {y : TS K}

theorem ro_eq (hy : y ∈ d.booth.Reel d.ret) (i) :
    var1 (kl d y) (oJet d y) (bundleOpt d.toStage y (ro r l i)) = 0 :=
  ((opt_factorsAt d.toStage d.seed.loft (y := (d.g, d.seed.a)) (h.optics.holAt_a hy)).var1_bundleOpt
    (u := ro r l i) ((h.raLots hl i).atX hy)).symm.trans
    ((((h.book _ hl).first.hard i).rows.opt _ hy).trans
      (((h.book _ hl).first.single i).opt _ hy))

private theorem soft_optJet (hy : y ∈ d.booth.Reel d.ret) :
    bundleOpt d.toStage y (zeeG r l, zeeA r l) = 0 := by
  rw [← bundleOpt_zero]
  refine bundleOpt_congr _ ?_ ((disc_mem_nhdsZ 1000).mono ?_)
  · change zeeG r l (d.booth.seat y) = 0
    have k : High 0 (3 * wallUnit) :=
      ((Price.ofNat 3).mul (Price.mon wallFee)).high (by simpa using wallFee_pos)
    have u := k.abs_lt_mon
    rw [mon_zero, abs_lt] at u
    rw [h.stencil hl (Booth.reel_ice hy),
      yardCurtain_zero (u.2.trans (h.seat_far hy)).le, zero_smul]
  intro y' hy'
  have e : Tint.wash (zeeA r l y') = 0 :=
    (h.calm _ hl).opt y' (h.reelFirm.disc hy hy')
  exact (Tint.re_wash _).symm.trans ((congrArg Tint.re e).trans Tint.re_zero)

theorem pairO (hy : y ∈ d.booth.Reel d.ret) :
    ∑ i, coin (kl d y) (oJet d y) (bundleOpt d.toStage y (ro r l i)) = zeeO r l y := by
  have f := opt_factorsAt d.toStage d.seed.loft (y := (d.g, d.seed.a)) (h.optics.holAt_a hy)
  have s := h.stamps.opt_seed.sleeve hy
  have u : difZ (kl d y) (oJet d y) (bundleOpt d.toStage y (zeeG r l, zeeA r l)) +
      ∑ i, coin (kl d y) (oJet d y) (bundleOpt d.toStage y (ro r l i)) = zeeO r l y := by
    refine Eq.trans ?_ (Tint.re_wash _)
    refine gram (v := (zeeG r l, zeeA r l)) f s ?_ (u := ro r l)
      ((h.book _ hl).soft.rows.opt _ hy) ?_
    · exact (h.payA.fixLeft hl).holAt (h.lens_dial true).cozy hy
    · intro i
      have ha := (h.raLots hl i).atX hy
      rw [f.var2_bundleOpt (u := ro r l i) (v := Tint.bar (ro r l i)) ha
          (show HolAt (Tint.bar (ra r l i)) y from ?_),
        bundleOpt_bar _ (h := ro r l i) ha]
      let t := Tint.axes K KC
      exact ha.linear (t.symm.toLinearMap.comp
        (((LinearMap.fst ..).prod (-LinearMap.snd ..)).comp t.toLinearMap))
  rw [h.soft_optJet hl hy, show difZ (kl d y) (oJet d y) 0 = 0 from
    map_zero s.holAt.difZLinear, zero_add] at u
  exact u

end Record

/-! ## Wall wave comparison, label by label

Here we use the pure and mixed wall-wave keys. We can compare the
powers with the fast phases still on, but just before applying
the stability estimate we must exhibit the slow regularity.
-/

theorem trace_sub [ArcTheory] {B : Type} [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] {x} {f g : KV 4 → B}
    (hf : HolAt f x) (hg : HolAt g x) :
    Cache.traceZ (f - g) x = Cache.traceZ f x - Cache.traceZ g x :=
  Prod.ext rfl (hf.difZ_sub hg _)

omit [Zoom] in
theorem deltaLeft {B : Type} [AddCommGroup B] [Prices B] [PriceGroup B]
    {a b : B} {p : ℝ} (s : Price p (a-b)) (t : Price p b) : Price p a := by
  simpa only [sub_add_cancel] using s.add t

omit [Zoom] in
/-- Combining the wall traces, with an error. -/
private theorem mismatch {B : Type} [AddCommGroup B] [Prices B] [PriceGroup B]
    {w₁ w₂ v₁ v₂ r₁ r₂ b : B} {p : ℝ}
    (s : r₁ + r₂ = b)
    (t : Price p (w₁ + w₂ - b))
    (i : Price p (v₁-w₁)) (j : Price p (v₂-w₂)) :
    Price p ((r₁-v₁) + (r₂-v₂)) := by
  rw [sub_add_sub_comm, s]
  exact ((show Price p (v₁+v₂ - (w₁+w₂)) by
    rw [add_sub_add_comm]; exact i.add j).sub_trans t).sub_symm

namespace Record
open Respond Mono

variable [Engine] (h : Record d w r) {l} (hl : l ∈ list d)
    {x : KV 4}

include h hl

private theorem single_wall (wall : z x = 0) :
    Price (259/100*d.k)
      (Cache.traceZ (ry r l true - vy d w l true) x +
       Cache.traceZ (ry r l false - vy d w l false) x) := by
  have hx := yard_wall wall
  have a i := (h.ryLots hl i).atX hx
  have b i := (h.vyLots hl i).atX hx
  have k i := (h.vyDiff hl i).trace wall
  simp_rw [trace_sub (b _) ((h.legLots hl _).atX hx)] at k
  rw [trace_sub (a true) (b true), trace_sub (a false) (b false)]
  have t := (h.tests.waves _ hl).collapse x wall
  exact mismatch ((h.book _ hl).first.collapse x wall)
    (t.mono (by simp only [Check.single, Bool.cond_false]; rarith [h.big]))
    ((k true).mono (by rarith [h.big])) ((k false).mono (by rarith [h.big]))

omit hl in
private theorem wall_lin {c} (t : Toll d c) {v w' : KV 4 → Paint KC}
    (hx : x ∈ Yard) (a : HolAt v x) (b : HolAt w' x)
    (sv : ∀ x ∈ Yard, Drum.skew (v x) = v x) (sw : ∀ x, Drum.skew (w' x) = w' x) :
    c.yy (v-w') x =
      var1 (yy d.toStage x) (yJet d x) (bundle x v) -
      var1 (yy d.toStage x) (yJet d x) (bundle x w') := by
  have k : HolAt (v-w') x := a.sub b
  rw [← t.lin_c hx k, (h.yy_here hx).var1_bundle k, bundle_sub a b]
  · exact (h.stamps.yy.sleeve hx).var1_sub ..
  · refine (disc_mem_nhdsZ 1000).mono (fun y hy => ?_)
    simp only [mem_ofPred]
    rw [Pi.sub_apply, ← Drum.skewLinear_apply, map_sub,
      Drum.skewLinear_apply, Drum.skewLinear_apply, sv y (yardFirm.disc hx hy), sw y]

omit [Engine] h hl in
private theorem vskew (a : K) (b : KC) (v : Paint KC) :
    Drum.skew (a • b • Drum.skew v) = a • b • Drum.skew v := by
  rw [← smul_assoc, ← Drum.skewLinear_apply, map_smul, Drum.skewLinear_apply, Drum.skew_skew]

private theorem single_eq {c} (t : Toll d c) (i) (hx : x ∈ Yard) :
    Price (259/100*d.k) (c.yy (ry r l i - vy d w l i) x) := by
  rw [h.wall_lin t hx ((h.ryLots hl i).atX hx) ((h.vyLots hl i).atX hx)
        ((h.book _ hl).first.hard i).decent.skew (fun _ => vskew ..),
      h.ry_eq hl hx, zero_sub]
  have k := (h.vyDiff hl i).jet_sub yardFirm hx ((h.legLots hl i).atX hx)
  have b := (h.stamps.yy.sleeve hx).diff_var1 k
  apply Price.neg
  exact deltaLeft (b.mono (by rarith [h.big])) ((h.testYY hl hx i).mono (by rarith [h.big]))

/-- Yard comparison of singles in the two systems. -/
theorem singleY (i) :
    Lots Yard (258/100*d.k) (ry r l i - w.leg l i) := by
  refine (h.ryLots hl i).mk_diff (h.legLots hl i) ?_
  obtain ⟨_, t⟩ := SurfPool.toll h.sound
  have k := h.bounce_price t hl
    (u := fun i m => ry r m i - vy d w m i)
    (fun i => (h.charge_ry i).sub (h.vy_ready i))
    (fun i _ hx => h.single_eq hl t i hx)
    (fun _ => h.single_wall hl)
  intro y hy
  exact ((k i y hy).mono (by rarith [h.big])).sub_trans
    (((h.vyDiff hl i).price hy).mono (by rarith [h.big]))

theorem singleM (i) (hx : x ∈ Yard) :
    Price (257/100*d.k) (rm r l i x - w.dg l i x) := by
  have k := (h.singleY hl i).jet_sub yardFirm hx ((h.legLots hl i).atX hx)
  have e := (h.stamps.fabric.sleeve hx).diff_var1 k
  rw [h.rm_eq hl hx i] at e
  exact (e.mono (by rarith [h.big])).sub_trans
    ((h.testFab hl hx i).mono (by rarith [h.big]))

end Record

section

variable {Z A : Type} [Tint Z A] [AddCommGroup Z] [AddCommGroup A]
    [Tint.Plus Z A] [Prices Z] [Prices A] [Tint.Priced Z A] [PriceGroup A]

omit [Zoom] [AddCommGroup Z] [Tint.Plus Z A] in
theorem bar_price {p : ℝ} {z : Z} (k : Price p z) : Price p (Tint.bar z) := by
  rw [Tint.price_iff (A := A), Tint.re_bar, Tint.im_bar]
  have u := (Tint.price_iff (A := A)).mp k
  exact ⟨u.1, u.2.neg⟩

omit [Zoom] in
theorem bar_sub_price {p : ℝ} {x y : Z} (k : Price p (x-y)) :
    Price p (Tint.bar x - Tint.bar y) := by
  rw [Tint.price_iff (A := A)] at *
  simp only [Tint.re_sub, Tint.im_sub, Tint.re_bar, Tint.im_bar, ← neg_sub'] at *
  exact ⟨k.1, k.2.neg⟩

end

omit [Zoom] in
private theorem mixed_error {B : Type} [AddCommGroup B] [Prices B] [PriceGroup B]
    {u v w a b : B} {p : ℝ} (e : u+a = 0)
    (hw : Price p (w+b)) (hv : Price p (v-w)) (ha : Price p (a-b)) :
    Price p (u-v) := by
  rw [eq_neg_of_add_eq_zero_left e, ← neg_add', add_comm]
  apply Price.neg
  refine deltaLeft ?_ hw
  rw [add_sub_add_comm]
  exact hv.add ha

namespace Record
open Respond Mono

variable [Engine] (h : Record d w r) {l} (hl : l ∈ list d)
include h hl

private theorem cross_eq {c} (t : Toll d c) (x) (hx : x ∈ Yard) :
    Price (3038/1000*d.k) (c.yy (rc r l - vm d w l) x) := by
  rw [h.wall_lin t hx ((h.rcLots hl).atX hx) ((h.vmLots hl).atX hx)
        (h.book _ hl).cross.decent.skew (fun _ => vskew ..)]
  have k i := (h.singleY hl i).jet_sub yardFirm hx ((h.legLots hl i).atX hx)
  have f := h.stamps.yy.sleeve hx
  refine mixed_error (h.rc_eq hl hx)
    ((h.testPair hl hx).mono (by rarith [h.big]))
    ((f.diff_var1 ((h.vmDiff hl).jet_sub yardFirm hx ((h.mixedLots hl).atX hx))).mono
      (by rarith [h.big]))
    (f.diff_var2 ((h.legLots hl true).jet yardFirm hx)
      (bar_price ((h.ryLots hl false).jet yardFirm hx))
      (k true) (bar_sub_price (k false)) ?_ ?_)
  all_goals unfold fee; rarith [h.big]

/-- Yard comparison for the mixed term. -/
theorem crossY : Lots Yard (3037/1000*d.k) (rc r l - w.mixed l) := by
  refine (h.rcLots hl).mk_diff (h.mixedLots hl) ?_
  obtain ⟨_, t⟩ := SurfPool.toll h.sound
  have k := (h.chord_key t).price hl (h.charge_rc.sub h.vm_ready)
    (h.cross_eq hl t)
  intro y hy
  exact ((k y hy).mono (by rarith [h.big])).sub_trans
    (((h.vmDiff hl).price hy).mono (by rarith [h.big]))

end Record

end

/-!
# Casting a gauge correction

Given the incoming test waves for an ignition and a draft `Day`,
construct infinitesimal gauge corrections relating the gauges on each leg.
-/

section

open ZoomCalc Set Letter
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

open Waves Waves.Glass

namespace Charged

variable {A A₀ : Type} [Reps A A₀] {P : Pad A} {W W' : Set A}
  {φ ψ : A → K} {p q : ℝ}

section
variable {Y Y₀ : Type} [Reps Y Y₀] [Prices Y] [Arcs Y] [Zero Y] [MulAction KC Y]
  {f : A → Y}

theorem soft (h : Fringe P p f) : Charged P univ 0 p f := by
  simpa only [Charged, Pi.zero_apply, neg_zero, KC.wave_zero, one_smul]
    using (show Hem P univ p f from ⟨h, fun _ e => (e trivial).elim⟩)

theorem demit (h : Charged P W 0 p f) : Hem P W p f := by
  simpa using h.hem
end

theorem component {f : A → Waves.V} (h : Charged P W φ p f) (i : Fin 4) :
    Charged P W φ p (fun a => f a i) := h.hem.apply i

theorem entry {f : A → Waves.M} (h : Charged P W φ p f) (i j : Fin 4) :
    Charged P W φ p (fun a => f a i j) := h.hem.entry i j

theorem matrix {f : A → Waves.M} (h : ∀ i j, Charged P W φ p (fun a => f a i j)) :
    Charged P W φ p f := Hem.matrix fun i j => (h i j).hem

variable {f g : A → KC}

theorem mul (h : Charged P W φ p f) (k : Charged P W' ψ q g) :
    Charged P W (φ+ψ) (p+q) (fun t => f t * g t) :=
  (h.hem.mul k.hem.toFringe).congr fun _ _ => by
    simp only [Pi.add_apply, neg_add, KC.wave_add, smul_eq_mul]; exact mul_mul_mul_comm ..

theorem mul_right (h : Charged P W φ p f) (k : Fringe P q g) :
    Charged P W φ (p+q) (fun t => f t * g t) :=
  add_zero φ ▸ h.mul (soft k)

theorem mul_const {a : KC} (h : Charged P W φ p f) (k : Price 0 a) :
    Charged P W φ p (fun t => a * f t) :=
  ((h.mul_right (.const k)).mono (by rarith)).congr fun _ _ => mul_comm ..

theorem sum {g : A → Fin 4 → KC} (h : ∀ i, Charged P W φ p (fun t => g t i)) :
    Charged P W φ p (fun t => ∑ i, g t i) :=
  (Hem.sum (fun i _ => (h i).hem)).congr fun _ _ => (Finset.smul_sum ..).symm

private theorem diff_demod [Engine] {ψ : KV 4 → K} {v : KV 4 → KC} {x}
    (a : HolAt ψ x) (b : HolAt (fun y => KC.wave (-ψ y) * v y) x) (u : KV 4) :
    (KC.I * (2 * KC.ofK K.pi)) * KC.ofK (difZ ψ x u) * (KC.wave (-ψ x) * v x)
      + difZ (fun y => KC.wave (-ψ y) * v y) x u =
      KC.wave (-ψ x) * difZ v x u := by
  have e := ((a.hasDifZ u).wave.mul (b.hasDifZ u)).difZ
  simp only [← mul_assoc, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_mul] at e
  rw [e, mul_add]
  simp only [← mul_assoc, ← KC.wave_add, neg_add_cancel, KC.wave_zero, one_mul]

end Charged

abbrev Site := Label K × KV 4
abbrev CV := Waves.V
abbrev CM := Waves.M

variable [Engine] {d : Day} {w : Cache K KC} {p q : ℝ}

omit [Engine] in
private theorem price_single (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  simp only [Pi.single_apply]
  split
  · exact .one
  exact .zero

namespace Charged

variable {M : Mesh (KV 4)} {φ ψ : Site → K} {W W' : Set Site}

theorem D {f : Site → KC}
    (h : Charged (span d M) W φ p f) (k : Dial d M φ)
    (l : M.Lined (page d) W) (i : Fin 4) :
    Charged (span d M) W φ (p-3) (fun t => Cal.D i (fun y => f (t.1, y)) t.2) := by
  have a : Price 0 (KC.I * (2 * KC.ofK K.pi)) :=
    (Price.I.mul ((Price.ofNat 2).mul (Price.real _).ofK)).mono (by rarith)
  have b := ((Fringe.const a).mul (k.ready.diff_right k.cozy (price_single i)).ofK).mul_hem h.hem
  have c := h.hem.diff_right k.cozy l (price_single i)
  refine ((b.mono (by rarith [k.low])).add (c.mono (by rarith [k.low]))).congr ?_
  exact fun t ht => diff_demod ((k.ready.fixLeft ht.1).holAt k.cozy ht.2)
    ((h.hem.toFringe.fixLeft ht.1).holAt k.cozy ht.2) _

end Charged

abbrev Gulf (d : Day) := span d (gulf d)

theorem Draft.fdz (k : Draft d w) (i : Fin 4) :
    Fringe (gulf d).pad (-1) (fun x => WAction.dz KC omega x i) :=
  (k.seaBelt.fringe_omega.ofK.diff k.seaBelt.cozy (price_single i)).mono
    (by rarith [(k.gulf_dial true).low])

theorem Charged.pan {φ ψ : Site → K} {W W' : Set Site}
    {X : Label K → KV 4 → CV} {F : Label K → KV 4 → CM}
    (h : Charged (Gulf d) W φ p (Function.uncurry X)) (a : Dial d (gulf d) φ)
    (l : (gulf d).Lined (page d) W)
    (g : Charged (Gulf d) W' ψ q (Function.uncurry F)) (b : Dial d (gulf d) ψ)
    (s : (gulf d).Lined (page d) W')
    (k : Draft d w) :
    Charged (Gulf d) W (φ+ψ) (p+q-3)
      (fun t => pan omega (X t.1) (F t.1) t.2) := by
  have d : Charged (Gulf d) W φ (p + -1)
      (fun t => X t.1 t.2 ⬝ᵥ WAction.dz KC omega t.2) :=
    sum fun i => (h.component i).mul_right (k.fdz i).right
  have e := d.scale k.seaBelt.fringe_omega_inv_sea.right
  refine matrix fun i j => Charged.sub ?_
    (((e.mul_const (Price.ofNat 2)).mul (g.entry i j)).mono (by unfold wallFee; rarith))
  simp only [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply]
  refine sum fun u => add (add ?_ ?_) ?_
  · exact ((h.component u).mul ((g.entry i j).D b s u)).mono (by rarith)
  · exact (((h.component u).D a l i).mul (g.entry u j)).mono (by rarith)
  · exact (((h.component u).D a l j).mul (g.entry i u)).mono (by rarith)

/-! ## The gauge window -/

/-- Release the gauge well before the seat for the optical equation.
Incoming gauge tests allow this. -/
def pop (x : KV 4) := K.smoothTransition (2 - 4*z x)

def band := (Foam 2)ᶜ ∩ {x : KV 4 | Haze 0 (z x) (1/2)}

abbrev shroud (d : Day) (i : Bool) := pane d i ∩ Prod.snd ⁻¹' band

variable {x : KV 4}

omit [Engine] in
theorem pop_one (a : z x ≤ Check.onset false) : pop x = 1 :=
  K.smoothTransition.one_of_one_le (by
    rw [le_sub_comm, ← le_div_iff₀' (by norm_num : (0 : K) < 4)]
    exact a.trans (by unfold Check.onset; norm_num))

omit [Engine] in
private theorem dark (a : x ∉ band) : pop x * (yardCurtain x - 1) = 0 := by
  by_cases h : x ∈ Foam 2
  · simp [yardCurtain_one h]
  suffices pop x = 0 by rw [this, zero_mul]
  apply K.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, ← div_le_iff₀' (by norm_num : (0 : K) < 4)]
  exact not_lt.mp fun t => a ⟨h, Or.inl (t.le.trans (by norm_num))⟩

omit [Engine] in
theorem band_small (a : x ∈ band) : z x < 1 :=
  Haze.lt a.2 (by norm_num) (by
    simpa only [map_sub, map_div₀, map_one, map_ofNat] using
      (ExactPrice.real (by norm_num : (1 : ℝ)-1/2 ≠ 0)).low)

theorem curtain : Hem (rink d).pad Yard 0 yardCurtain :=
  hem_yardCurtain ⟨by rarith, by unfold wallFee; rarith⟩

theorem Draft.fringe_pop (h : Draft d w) :
    Fringe (gulf d).pad 0 pop :=
  (.sub (.const (Price.ofNat 2))
    (((Fringe.const (Price.ofNat 4)).mul h.seaBelt.fringe_z).mono (by rarith)) :
    Fringe _ 0 _).smoothTransition

theorem Draft.fence (h : Draft d w) (i) : (gulf d).Lined (page d) (shroud d i) := by
  refine (h.pane_lined gulf_rink i).inter (.snd ?_)
  intro x y hx e
  refine and_congr (not_congr (sat_foam (Price.ofNat 2) hx e)) ?_
  have a : High 0 (z y - z x) :=
    z_high_sub ((mem_disc.mp e.1).mono (by rarith))
  exact ⟨Haze.trans (Or.inr (by simpa using a.neg)), Haze.trans (Or.inr a)⟩

/-! ## Physical and compact coefficients -/

abbrev shell (d : Day) := Mono.colorM d.g

def scale (x : KV 4) := (omega x ^ 2)⁻¹

omit [Engine] in
theorem phys_eq : phys d = WAction.phys omega (shell d) := by
  funext x
  refine Matrix.ext fun i j => ?_
  change KC.ofK (scale x * d.g x i j) = scale x • KC.ofK (d.g x i j)
  rw [Algebra.smul_def]
  exact KC.ofK_mul ..

namespace Draft
variable (h : Draft d w)
include h

theorem scalar : Fringe (gulf d).pad (-1) scale :=
  ((h.seaBelt.fringe_omega_inv_sea.pow 2).mono
    (by unfold wallFee; push_cast; rarith)).congr fun _ _ => inv_pow ..

omit [Engine] in
theorem slat : Fringe (gulf d).pad 0 (slice d) :=
  Fringe.pi fun i => ((h.ground.T.fringe_cord (by rarith)).apply i).ofK

omit [Engine] in
theorem shell_fringe : Fringe (gulf d).pad 0 (shell d) :=
  Fringe.matrix fun i j => ((h.ground.stored.fringe_cord (by rarith)).entry i j).ofK

theorem real_det (hx : x ∈ d.booth.Sea d.ret) : Low 0 (d.g x).det :=
  (det h.ground (sea_subset_ice hx)).low

theorem shell_det (hx : x ∈ d.booth.Sea d.ret) : Low 0 (shell d x).det :=
  (algebraMap K KC).map_det (d.g x) ▸ (h.real_det hx).ofK

theorem phys_fringe : Fringe (gulf d).pad (-1) (phys d) := by
  rw [phys_eq]
  exact (h.scalar.smul h.shell_fringe).mono (by rarith)

theorem phys_inv : Fringe (gulf d).pad 0 (fun x => (phys d x)⁻¹) := by
  refine ((h.seaBelt.fringe_omega.pow 2).smul
    (h.shell_fringe.invMatrix (fun _ => h.shell_det))).mono
    (by push_cast; rarith) |>.congr fun x hx => Eq.symm (Matrix.inv_eq_left_inv ?_)
  rw [phys_eq, WAction.phys, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀
    (pow_ne_zero _ (omega_pos_sea hx).ne'), Matrix.nonsing_inv_mul _ (h.shell_det hx).ne_zero.isUnit]

end Draft

/-! ## Gauge solve -/

open scoped Matrix

def feeSlice (d : Day) (w : Cache K KC) (l : Label K) (i : Bool) (x : KV 4) : CV :=
  (pop x * (yardCurtain x - 1)) • (Waves.slice (slice d x) (vg d w l i x))

def drive (d : Day) (w : Cache K KC) (l : Label K) (i : Bool) (x : KV 4) : CV :=
  scale x • feeSlice d w l i x

theorem Draft.drive_charge (h : Draft d w) (i) :
    Charged (Gulf d) (shroud d i) (tone d i) (fee d - 1)
      (fun t => drive d w t.1 i t.2) := by
  have c : Charged (Gulf d) (pane d i) (tone d i) (0+fee d)
      (fun t => Waves.slice (slice d t.2) (vg d w t.1 i t.2)) :=
    (h.slat.right.cut.vecMul_cut (h.vg_ready i).hem
      (h.pane_lined gulf_rink i).1).congr fun _ _ => Matrix.vecMul_smul ..
  have s := c.scale (h.fringe_pop.mul
    ((curtain.toFringe.restrict (Mesh.pad_mono gulf_rink)).sub (.const .one))).right
  refine ((s.narrow ?_).scale h.scalar.right).mono (by rarith)
  intro t ht e
  by_cases a : t.2 ∈ band
  · exact s.vanish ht (fun b => e ⟨b, a⟩)
  rw [dark a, zero_smul]

/-- One-forms for raising. -/
abbrev Wheel := Label K → Bool → KV 4 → CV

structure Spin (d : Day) (w : Cache K KC) (v : Wheel) : Prop extends Draft d w where
  vc (i) : Charged (Gulf d) (shroud d i) (tone d i) (fee d - 1 - 10)
    (fun t => v t.1 i t.2)
  axle : ∀ l ∈ list d, ∀ i, EqOn (Axle (phys d) (slice d) (v l i)) (drive d w l i) (gulf d).s

theorem Draft.key (h : Draft d w) (i) :
    Opens d (gulf d) (shroud d i) (tone d i) (Axle (phys d) (slice d)) :=
  h.axle_key i inter_subset_left (h.fence i)

theorem Draft.cast (h : Draft d w) : ∃ v, Spin d w v := by
  choose g c e using fun i => (h.key i).solve (h.drive_charge i)
  exact ⟨fun l i x => g i (l, x), h, c, fun l hl i x => e i l hl x⟩

section Fields
variable (d : Day) (w : Cache K KC) (v : Wheel) (l : Label K) (i : Bool)

def axis := raise omega (shell d) (v l i)
def tiltG := pan omega (axis d v l i) (shell d)
def slant := vg d w l i + tiltG d v l i

/-- Compensation in gauge refund. -/
def ballast := Tint.bar (vg d w l i + slant d w v l i)
def heavy := pan omega (axis d v l i) (ballast d w v l i)

end Fields

variable {l : Label K} {v : Wheel}

namespace Spin

variable (s : Spin d w v)
include s

theorem axisC (i) :
    Charged (Gulf d) (shroud d i) (tone d i) (fee d - 1 - 10)
      (fun t => axis d v t.1 i t.2) :=
  ((s.phys_inv.right.cut.mulVec_cut (s.vc i).hem
    (s.fence i).1).mono (by rarith)).congr fun _ _ => by
      dsimp only
      rw [Matrix.mulVec_smul, phys_eq]
      rfl

theorem tiltC (i) :
    Charged (Gulf d) (shroud d i) (tone d i) (93/100*d.k)
      (fun t => tiltG d v t.1 i t.2) := by
  have a : Dial d (gulf d) 0 := ⟨(s.gulf_dial i).toSpace, .zero⟩
  have c := Charged.pan (X := fun l => axis d v l i) (F := fun _ => shell d)
    (s.axisC i) (s.gulf_dial i) (s.fence i)
    (.soft s.shell_fringe.right) a .univ s.toDraft
  rw [add_zero] at c
  exact c.mono (by unfold fee; rarith [s.big])

private theorem vgC (i) :
    Charged (Gulf d) (pane d i) (tone d i) (93/100*d.k)
      (fun t => vg d w t.1 i t.2) :=
  (s.vg_ready i).mono (by unfold fee; rarith [s.big])

theorem slantC (i) :
    Charged (Gulf d) (pane d i) (tone d i) (93/100*d.k)
      (fun t => slant d w v t.1 i t.2) :=
  (s.vgC i).add ((s.tiltC i).widen fun _ a => a.2.1)

omit s [Engine] in
theorem ballast_map (i) :
    ballast d w v l i x = (vg d w l i x + slant d w v l i x).map (starRingEnd KC) :=
  Matrix.ext fun j k =>
    show Tint.bar ((vg d w l i x + slant d w v l i x) j k) = _ from
    Tint.ext ((Tint.re_bar _).trans (KC.conj_re _).symm) ((Tint.im_bar _).trans (KC.conj_im _).symm)

theorem ballastC (i) :
    Charged (Gulf d) (pane d i) (-tone d i) (93/100*d.k)
      (fun t => ballast d w v t.1 i t.2) :=
  Charged.matrix fun j k =>
    (((s.vgC i).add (s.slantC i)).entry j k).hem.conj.congr fun _ _ => by
      dsimp only
      rw [smul_eq_mul, map_mul, KC.conj_wave, ballast_map]
      rfl

theorem dark_dial (i) : Dial d (gulf d) (-tone d i) :=
  ⟨(s.gulf_dial i).toSpace, (s.gulf_dial i).ready.neg⟩

theorem heavy_hem (i) :
    Hem (Gulf d) (shroud d i) (185/100*d.k)
      (fun t => heavy d w v t.1 i t.2) := by
  have c := Charged.pan (X := fun l => axis d v l i) (F := fun l => ballast d w v l i)
    (s.axisC i) (s.gulf_dial i) (s.fence i)
    (s.ballastC i) (s.dark_dial i) (s.pane_lined gulf_rink i) s.toDraft
  rw [add_neg_cancel] at c
  exact c.demit.mono (by unfold fee; rarith [s.big])

end Spin

/-! ## Shifts -/

open Filter

section
omit [Engine]

variable {b : Ticks K} {t} (a : Slides b.trueSpace t)
include a

theorem shift_ice {e} : x+t ∈ b.Ice e ↔ x ∈ b.Ice e := by
  simp only [Ticks.Ice, Ticks.Lane, Yard, YardAt, mem_union, mem_ofPred_eq, shift_z a, shift_sr a]

theorem shift_sea {e} : x+t ∈ b.Sea e ↔ x ∈ b.Sea e := by
  simp only [Ticks.Sea, mem_inter_iff, shift_ice a, mem_ofPred_eq, shift_z a]

private theorem shift_band : x+t ∈ band ↔ x ∈ band := by
  simp only [band, Foam, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, shift_z a]

private theorem shift_map {e} :
    let p := (Mesh.wall σG (b.Sea e)).pad
    p.Map p (·+t) := by
  refine ⟨.add .id (.const _), fun {g} hg =>
    ⟨⟨hg.1.1.add (.const _), ?_⟩, fun _ hu => (shift_sea a).mpr (hg.2 hu)⟩⟩
  intro u hu
  exact ⟨by simpa using (hg.1.2 hu).1, by simpa only [shift_z a] using (hg.1.2 hu).2⟩

end

open EE.Spot

section
omit [Engine]
variable {t}

private theorem shift_dv {u v : KV 4 → CV}
    (h : ∀ᶠ y in nhdsZ x, u (y+t) = v y) :
    dv u (x+t) = dv v x := by
  funext i j
  exact shift_dif (f := fun x => u x j) (g := fun x => v x j)
    (h.mono fun _ a => congrFun a _) _

private theorem shift_dm {u v : KV 4 → CM}
    (h : ∀ᶠ y in nhdsZ x, u (y+t) = v y) :
    dm u (x+t) = dm v x := by
  funext i
  exact Matrix.ext fun j k => shift_dif (f := fun x => u x j k) (g := fun x => v x j k)
    (h.mono fun _ a => congrArg (fun m => m j k) a) _

private theorem shift_dz {b : Ticks K} (a : Slides b.trueSpace t) :
    WAction.dz KC omega (x+t) = WAction.dz KC omega x := by
  let z y := algebraMap K KC (omega y)
  funext i
  exact shift_dif (f := z) (g := z)
    (.of_forall fun _ => congrArg (algebraMap K KC) (shift_omega a _)) _

end

namespace Spin
variable (s : Spin d w v) {t} (a : Slides d.booth.trueSpace t)
include s a

section
omit [Engine]

private theorem shift_shell (x) : shell d (x+t) = shell d x := by
  simp only [shell, Mono.colorM, s.ground.stored.tile (d.booth.space_true.trans a)]

private theorem shift_phys (x) : phys d (x+t) = phys d x := by
  rw [phys_eq]
  simp only [WAction.phys, s.shift_shell a, shift_omega a]

private theorem shift_slice (x) : slice d (x+t) = slice d x := by
  funext
  simp only [slice, Mono.colorV, s.ground.T.tile (d.booth.space_true.trans a)]

private theorem shift_axle (f : KV 4 → CV) :
    Axle (phys d) (slice d) (fun y => f (y+t)) x =
    Axle (phys d) (slice d) f (x+t) := by
  simp only [Axle, s.shift_slice a, deform, nablaCov, christ, s.shift_phys a,
    shift_dm (.of_forall (s.shift_phys a)),
    shift_dv (u := f) (t := t) (v := fun y => f (y+t)) (.of_forall fun _ => rfl)]

end

private theorem shift_pane (i) :
    (l, x+t) ∈ pane d i ↔ (l, x) ∈ pane d i := by
  obtain ⟨j, hj, rfl⟩ := d.booth.slides_trueSpace.mp a
  simp only [pane, mem_ofPred_eq, glint, s.q_tile a]
  exact s.ground.windows.opal_period _ _ _ hj

private theorem v_shift (hl : l ∈ list d) (i) (hx : x ∈ (gulf d).s) :
    v l i (x+t) = v l i x := by
  have e := (s.vc i).hem.comp (Q := Gulf d) (.pair .left ((shift_map a).comp .right))
  have r (l x) : tone d i (l, x+t) = tone d i (l, x) := s.singles.current.period l i a x
  simp only [r] at e
  have c : Charged (Gulf d) (shroud d i) (tone d i) (fee d - 1 - 10)
      (fun y => v y.1 i (y.2+t)) :=
    ⟨e.toFringe, fun _b n => e.vanish _b fun b =>
      n ⟨(s.shift_pane a i).mp b.1, (shift_band a).mp b.2⟩⟩
  refine (s.key i).unique hl c (s.vc i) ?_ x hx
  intro y hy
  rw [s.shift_axle a (v l i), s.axle l hl i hy, s.axle l hl i ((shift_sea a).mpr hy)]
  simp only [drive, scale, feeSlice, pop, yardCurtain, shift_z a, shift_omega a,
    s.vg_tile hl i a, s.shift_slice a]

variable (hl : l ∈ list d)
include hl

private theorem shift_pan (i) {F : KV 4 → CM}
    (e : ∀ y ∈ (gulf d).s, F (y+t) = F y) (hx : x ∈ (gulf d).s) :
    pan omega (axis d v l i) F (x+t) = pan omega (axis d v l i) F x := by
  have f (y) (hy : y ∈ (gulf d).s) : axis d v l i (y+t) = axis d v l i y := by
    unfold axis raise
    rw [← phys_eq, s.v_shift a hl _ hy, s.shift_phys a]
  have n : ∀ᶠ y in nhdsZ x, y ∈ (gulf d).s :=
    mem_of_superset (s.seaBelt.cozy.nhds hx) (s.seaBelt.cozy.sub hx)
  simp only [pan, WAction.wLie, weight, lieCov, f _ hx, e _ hx, shift_omega a,
    shift_dv (n.mono f), shift_dm (n.mono e), shift_dz a]

theorem shift_heavy (i) (hx : x ∈ (gulf d).s) :
    heavy d w v l i (x+t) = heavy d w v l i x := by
  refine s.shift_pan a hl i ?_ hx
  intro y hy
  simp only [ballast_map, slant, Pi.add_apply, s.vg_tile hl i a, tiltG,
    s.shift_pan a hl i (fun _ _ => s.shift_shell a _) hy]

end Spin

/-! ## Extension of refund -/

open Classical in
def refund (d : Day) (w : Cache K KC) (v : Wheel) (l : Label K) (i : Bool)
    (x : KV 4) : Sq 4 K :=
  if x ∈ d.booth.Sea d.ret then Tint.re (heavy d w v l i x) else 0

omit [Engine] in
theorem refund_sea (i) (hx : x ∈ d.booth.Sea d.ret) :
    refund d w v l i x = Tint.re (heavy d w v l i x) :=
  ite_eq_left hx

namespace Spin
variable (s : Spin d w v)
include s

theorem refund_dark (hl : l ∈ list d) (i) (a : x ∉ band) :
    refund d w v l i x = 0 := by
  unfold refund
  split_ifs with hx
  · rw [(s.heavy_hem i).vanish (x := (l, x)) ⟨hl, hx⟩ (fun e => a e.2), Tint.re_zero]
  · rfl

theorem refund_period (hl : l ∈ list d) (i) :
    Tiles d.booth.trueSpace (refund d w v l i) := by
  intro t a x
  by_cases hx : x ∈ d.booth.Sea d.ret
  · rw [refund_sea i ((shift_sea a).mpr hx), refund_sea i hx, s.shift_heavy a hl i hx]
  · unfold refund; rw [ite_eq_right (mt (shift_sea a).mp hx), ite_eq_right hx]

theorem refund_fringe (i) :
    Fringe (wavePad d) (185/100*d.k)
      (fun t => refund d w v t.1 i t.2) := by
  refine Fringe.glue_foam (by norm_num) (Price.ofNat 2) .right (.congr .zero ?_) ?_
  · exact fun t ht => (s.refund_dark ht.1.1 i (fun e => e.1 ht.2)).symm
  · have a : Fringe (Gulf d) (185/100*d.k)
        (fun t => Tint.re (heavy d w v t.1 i t.2)) :=
      Fringe.matrix fun j k => ((s.heavy_hem i).entry j k).toFringe.re
    refine (a.restrict ?_).congr fun _ ht => (refund_sea i ht.2).symm
    intro g h
    exact ⟨h.1, fun _ ht => ⟨(h.2 ht).1.1, (h.2 ht).2⟩⟩

end Spin

/-! ## Regularity, prices and symmetries -/

abbrev sea (d : Day) := d.booth.Sea d.ret

omit [Engine] in
theorem vg_sym (i) : (vg d w l i x).IsSymm := by
  unfold vg Cache.dg evenM
  exact Matrix.IsSymm.smul (.smul (.smul (by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]) _) _) _

omit [Engine] in
theorem hol_entry {f : KV 4 → CM} (h : HolAt f x) (i j) :
    HolAt (fun y => f y i j) x :=
  (HolAt.apply (F := fun y i j => f y i j) h i).apply j

omit [Engine] in
theorem niceM {f : KV 4 → CM} (h : HolAt f x) : Cal.niceM f x :=
  hol_entry h

namespace Draft
variable (h : Draft d w)
include h

theorem sea_nhds (hx : x ∈ sea d) :
    ∀ᶠ y in nhdsZ x, y ∈ sea d :=
  mem_of_superset (h.seaBelt.cozy.nhds hx) (h.seaBelt.cozy.sub hx)

theorem omega_hol (hx : x ∈ sea d) : HolAt omega x :=
  h.seaBelt.fringe_omega.holAt h.seaBelt.cozy hx

theorem shell_metric (hx : x ∈ sea d) : IsMetricAt (shell d) x :=
  ⟨niceM (h.shell_fringe.holAt h.seaBelt.cozy hx),
   .of_forall fun y => (h.ground.symm y).map _,
   (h.shell_det hx).ne_zero⟩

end Draft

namespace Spin
variable (s : Spin d w v) (hl : l ∈ list d)
include s hl

theorem axisLots (i) : Lots (sea d) (93/100*d.k) (axis d v l i) :=
  ((s.axisC i).lots (s.gulf_dial i) hl).mono (by unfold fee; rarith [s.big])

theorem axisNice (i) (hx : x ∈ sea d) : Cal.niceV (axis d v l i) x :=
  ((s.axisLots hl i).atX hx).apply

theorem tiltLots (i) : Lots (sea d) (93/100*d.k) (tiltG d v l i) :=
  (s.tiltC i).lots (s.gulf_dial i) hl

theorem slantLots (i) : Lots (sea d) (93/100*d.k) (slant d w v l i) :=
  (s.slantC i).lots (s.gulf_dial i) hl

theorem slant_dark (i) (hx : x ∈ sea d) (a : x ∉ band) :
    slant d w v l i x = vg d w l i x := by
  have e := (s.tiltC i).vanish (a := (l, x)) ⟨hl, hx⟩ (fun h => a h.2)
  simp only [slant, Pi.add_apply, e, add_zero]

theorem ballastLots (i) : Lots (sea d) (93/100*d.k) (ballast d w v l i) :=
  (s.ballastC i).lots (s.dark_dial i) hl

theorem heavy_hol (i) (hx : x ∈ sea d) :
    HolAt (heavy d w v l i) x :=
  ((s.heavy_hem i).toFringe.fixLeft hl).holAt s.seaBelt.cozy hx

theorem refund_hol (i) (hx : x ∈ d.booth.Ice d.ret) :
    HolAt (refund d w v l i) x :=
  ((s.refund_fringe i).fixLeft hl).holAt s.iceBelt.cozy hx

variable [Cal.ZoomTheory]

theorem slant_sym (i) (hx : x ∈ sea d) : (slant d w v l i x).IsSymm :=
  let m := s.shell_metric hx
  (vg_sym i).add (sym_pan (s.omega_hol hx) (omega_pos_sea hx).ne' (s.axisNice hl i hx)
    ⟨m.nice, m.eventually_isSymm⟩).isSymm

theorem ballast_sym (i) (hx : x ∈ sea d) : WAction.SymAt (ballast d w v l i) x :=
  ⟨niceM ((s.ballastLots hl i).atX hx), (s.sea_nhds hx).mono fun _ hy => by
    rw [ballast_map]
    exact ((vg_sym i).add (s.slant_sym hl i hy)).map _⟩

theorem refund_sym (i) : (refund d w v l i x).IsSymm := by
  unfold refund
  split_ifs with hx
  · exact (sym_pan (s.omega_hol hx) (omega_pos_sea hx).ne' (s.axisNice hl i hx)
      (s.ballast_sym hl i hx)).isSymm.map KC.re
  · exact Matrix.isSymm_zero

theorem tilt_slice [EE.Theory] (i) (hx : x ∈ sea d) :
    Waves.slice (slice d x) (tiltG d v l i x) = feeSlice d w l i x := by
  have a : Cal.niceV (v l i) x :=
    HolAt.apply (((s.vc i).lots (s.gulf_dial i) hl).atX hx)
  have b := axle_slice (s.omega_hol hx) (omega_pos_sea hx).ne' (s.shell_metric hx) a (slice d)
  rw [← phys_eq, s.axle l hl i hx, drive, scale, smul_inv_smul₀
    (pow_ne_zero _ (omega_pos_sea hx).ne')] at b
  exact b

end Spin

theorem Draft.pan_price (h : Draft d w) {u : KV 4 → CV} {f : KV 4 → CM}
    (a : Lots (sea d) p u) (b : Lots (sea d) q f) (hx : x ∈ sea d) :
    Price (p+q-1000) (pan omega u f x) := by
  have pu := a.price hx
  have pf := b.price hx
  have du (i j) : Price (p+0-1000) (dv u x i j) :=
    Lots.dif (f := fun y => u y j) ⟨fun hy => (a.hol hy).apply _, fun hy => a.price hy _⟩
      h.seaFirm hx (price_single i)
  have df (k i j) : Price (q+0-1000) (dm f x k i j) :=
    Lots.dif (f := fun y => f y i j)
      ⟨fun hy => (Hol.apply (F := fun y i j => f y i j) (b.hol hy) _).apply _, fun hy => b.price hy _ _⟩
      h.seaFirm hx (price_single k)
  have z : Price (-wallFee+(p+ -1)) (weight omega u x) :=
    (h.seaBelt.fringe_omega_inv_sea.price hx).smul
      (.sum fun i _ => (pu i).mul ((h.fdz i).price hx))
  refine Price.sub ?_ ((((Price.ofNat 2).mul z).smul pf).mono (by unfold wallFee; rarith))
  intro i j
  simp only [lieCov, EE.lieCov, Matrix.of_apply]
  exact Price.sum fun k _ =>
    .add (.add (((pu k).mul (df k i j)).mono (by rarith))
      (((du i k).mul (pf k j)).mono (by rarith))) (((du j k).mul (pf i k)).mono (by rarith))

end

/-!
# Single-leg metric comparison and gauge refund

We compare the single-leg responses of Einstein waves, using
the augmented metric operator after aligning gauges. The
comparison works a little beyond where the price tests were
required. The conjugate-pair payment consequently differs
by (the linearization applied to) an explicit refund.
-/

open scoped KArith

open ZoomCalc Set Letter
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

open scoped Matrix
open Waves WAction

variable {d : Day} {w : Cache K KC} {r : Notes} {v : Wheel}
  {l : Label K} {x : KV 4}

/-! ## Linearized vacuum equation in compact gauge -/

abbrev linE (d : Day) := dB omega (shell d)

theorem shell_wash : Tint.wash d.g = shell d :=
  Einstein.wash_tensor _

theorem slat_wash : Tint.wash d.booth.T = slice d :=
  funext fun _ => funext fun _ => Einstein.wash_scalar _

variable [Engine]

namespace Draft

variable (h : Draft d w)
include h

theorem ejacket (hx : x ∈ sea d) : Sleeve (gJet d x) (ein x) :=
  h.stamps.ein.sleeve (sea_subset_ice hx)

variable [Cal.ZoomTheory]

theorem shell_residual :
    Lots (sea d) (178/100*d.k) (B omega (shell d)) := by
  have t := h.stamps.ein.restrict
    (Mesh.pad_mono ((h.gulf_dial true).toSpace.smaller.trans gulf_rink))
  have f : Fringe (thin (sea d)).pad (178/100*d.k) (B omega d.g) :=
    ((t.eval t.center (fun _ _ => mem_disc_self)).congr
      (fun _ _ => (ein_eq (h.g_hol _)).symm)).reprice fun _ hy => h.start_ein (sea_subset_ice hy)
  rw [← shell_wash]
  exact lots h.seaFirm ((washed f).congr fun _ hy =>
    Einstein.wash_B (h.g_hol _) (h.omega_hol hy))

variable {f g : KV 4 → CM}

theorem lin (hx : x ∈ sea d) (a : HolAt f x) :
    linE d f x = var1 (ein x) (gJet d x) (bundle x f) := by
  unfold linE
  rw [← shell_wash, ← Einstein.var1_eq_dB (h.g_hol x) (h.real_det hx).ne_zero a (h.omega_hol hx)]
  exact (ein_factorsAt (h.g_hol x)).var1_bundle a

theorem lin_add (hx : x ∈ sea d) (a : HolAt f x) (b : HolAt g x) :
    linE d (f+g) x = linE d f x + linE d g x := by
  rw [h.lin hx a, h.lin hx b, h.lin hx (show HolAt (f+g) x from a.add b), bundle_add a b]
  exact (h.ejacket hx).var1_add ..

theorem lin_bar (hx : x ∈ sea d) (a : HolAt f x) :
    linE d (Tint.bar f) x = Tint.bar (linE d f x) := by
  rw [h.lin hx a, h.lin hx (bar_hol a), bundle_bar a]
  exact (h.ejacket hx).var1_bar ..

/-- A perturbation price bound. -/
theorem lin_diff (hx : x ∈ sea d) (a : HolAt f x) (b : HolAt g x)
    {p} (u : Lots (sea d) p (f-g)) :
    Price (p - 5000) (linE d f x - linE d g x) := by
  rw [h.lin hx a, h.lin hx b]
  exact ((h.ejacket hx).diff_var1 (u.jet_sub h.seaFirm hx b)).mono (by rarith)

theorem lin_vg (hl : l ∈ list d) (i) (hx : x ∈ sea d) :
    Price (259/100*d.k) (linE d (vg d w l i) x) := by
  refine deltaLeft ((h.lin_diff hx ((h.vgLots hl i).atX hx)
      ((h.dgLots hl i).atX hx) (h.vgDiff hl i)).mono (by rarith [h.big])) ?_
  rw [h.lin hx ((h.dgLots hl i).atX hx)]
  exact (h.testEin hl hx i).mono (by rarith [h.big])

end Draft

theorem Spin.lin_slant [Cal.ZoomTheory] [WAction.Theory] (s : Spin d w v)
    (hl : l ∈ list d) (i) (hx : x ∈ sea d) :
    Price (259/100*d.k) (linE d (slant d w v l i) x) := by
  rw [slant, s.lin_add hx ((s.vgLots hl i).atX hx) ((s.tiltLots hl i).atX hx)]
  refine (s.lin_vg hl i hx).add ?_
  rw [tiltG, linE, Glass.dB_pan (s.omega_hol hx) (omega_pos_sea hx).ne'
    (s.shell_metric hx) (s.axisNice hl i hx)]
  exact (s.pan_price (s.axisLots hl i) s.shell_residual hx).mono (by rarith [s.big])

/-! ## Slice -/

abbrev slash (d : Day) (x : KV 4) (u : CM) := Waves.slice (slice d x) u

structure Run (d : Day) (w : Cache K KC) (r : Notes) (v : Wheel) : Prop
  extends Record d w r, Spin d w v

def shard (d : Day) (w : Cache K KC) (r : Notes) (v : Wheel) (l i) :=
  rg r l i - slant d w v l i

omit [Engine] in
theorem slash_col {u : CM} (a : u.IsSymm) :
    slash d x u = u *ᵥ slice d x :=
  (congrArg (slash d x) a.eq.symm).trans (Matrix.vecMul_transpose ..)

omit [Engine] in
theorem slash_sub (f g : CM) :
    slash d x (f-g) = slash d x f - slash d x g :=
  Matrix.vecMul_sub ..

omit [Engine] in
theorem slash_smul (a : K) (f : CM) :
    slash d x (a • f) = a • slash d x f :=
  Matrix.vecMul_smul ..

namespace Run
variable (h : Run d w r v) (hl : l ∈ list d)
include h hl

omit [Engine] in
private theorem rg_sym (i) (hx : x ∈ sea d) : (rg r l i x).IsSymm :=
  (((h.book _ hl).first.hard i).decent.symm _ (sea_subset_ice hx)).1

private theorem slash_probe (i) (hx : x ∈ sea d) :
    Price (257/100*d.k) (slash d x (rg r l i x) - yardCurtain x • slash d x (vg d w l i x)) := by
  have hi := sea_subset_ice hx
  have e : (rg r l i x - yardCurtain x • rm r l i x) *ᵥ slice d x = 0 := by
    rw [← slat_wash]
    exact ((h.book _ hl).first.single i).gauge _ hi
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at e
  rw [slash_col (h.rg_sym hl i hx), slash_col (vg_sym i), e, ← smul_sub, ← Matrix.sub_mulVec]
  by_cases hy : x ∈ Yard
  · have c := (h.singleM hl i hy).sub_trans
      ((h.vg_err hl i hx).sub_symm.mono (by rarith [h.big]))
    exact ((curtain.price hi).smul (c.mulVec (h.slat.price hx))).mono (by rarith)
  · rw [curtain.vanish hi hy, zero_smul]
    exact .zero

private theorem slash_out (i) (hx : x ∈ sea d) (ho : Check.onset false ≤ z x) :
    Price (257/100*d.k) (slash d x (vg d w l i x)) := by
  rw [slash_col (vg_sym i), vg, Matrix.smul_mulVec, ← slat_wash]
  exact ((h.clip_price hl i (sea_subset_ice hx)).smul
    (((h.tests.waves _ hl).leg i).gauge x (h.sea_lane hx) ho)).mono
    (by simp only [Check.single, Bool.cond_false]; rarith [h.big])

theorem shard_slice [Cal.ZoomTheory] [EE.Theory] (i) (hx : x ∈ sea d) :
    Price (257/100*d.k) (slash d x (shard d w r v l i x)) := by
  have t : slash d x (slant d w v l i x) =
      slash d x (vg d w l i x) + feeSlice d w l i x := by
    rw [← h.tilt_slice hl i hx]
    exact Matrix.vecMul_add ..
  rw [shard, Pi.sub_apply, slash_sub, t]
  refine (h.slash_probe hl i hx).sub_trans ?_
  unfold feeSlice
  change Price _ (_ - (_ + _ • slash d x _))
  rcases le_total (z x) (Check.onset false) with a | a
  · rw [pop_one a, one_mul, sub_smul, one_smul, add_sub_cancel, sub_self]
    exact .zero
  · have c := curtain.price (sea_subset_ice hx)
    have s := h.slash_out hl i hx a
    exact ((c.smul s).mono (by rarith)).sub
      (s.add ((((h.fringe_pop.price hx).mul (c.sub .one)).smul s).mono (by rarith)))

end Run

/-! ## Augmented equation and key estimate -/

def delayed (x : KV 4) : K :=
  K.smoothTransition (9 - 2 * (wallUnit * (z x)⁻¹))

private theorem Draft.fringe_delayed (h : Draft d w) :
    Fringe (ocean d).pad 0 delayed :=
  ((Fringe.const (Price.ofNat 9)).sub
    (((Fringe.const (Price.ofNat 2)).mul ((Fringe.const wallUnit_exact.price).mul
      h.oceanBelt.fringe_z_inv_sea)).mono (by rarith))).smoothTransition

omit [Engine] in
private theorem no_delay (hx : x ∈ sea d) (a : x ∉ Foam (1/4)) : delayed x = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_comm, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (sea_pos hx)]
  have u : 1/4 * wallUnit ≤ z x := not_lt.mp fun u => a (mem_foam u.le)
  karith [u]

omit [Engine] in
private theorem early (hx : x ∈ sea d) (a : x ∈ Foam (1/5)) : delayed x = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (sea_pos hx)]
  obtain ⟨δ, hδ, a⟩ := a
  have u : 1/5 + δ < 2/9 := Haze.lt (p := 0) (v := 1/5)
    (Or.inr (by simpa using hδ)) (by norm_num) (by
      simpa only [map_sub, map_div₀, map_one, map_ofNat] using
        (ExactPrice.real (by norm_num : (2:ℝ)/9 - 1/5 ≠ 0)).low)
  have k := a.trans (mul_le_mul_of_nonneg_right u.le wallUnit_pos.le)
  karith [k]

def leftG (d : Day) (w : Cache K KC) (r : Notes) (v : Wheel)
    (l : Label K) (i : Bool) (x : KV 4) :=
  delayed x • shard d w r v l i x

def duo (d : Day) (w : Cache K KC) (r : Notes) (v : Wheel)
    (l : Label K) (i : Bool) (x : KV 4) :=
  (scale x • leftG d w r v l i x, rx r l i x)

namespace Run
variable (h : Run d w r v)
include h

private theorem shard_charge (i) :
    Charged (span d (ocean d)) (pane d i) (tone d i) (93/100*d.k)
      (fun t => shard d w r v t.1 i t.2) :=
  (((h.charge_rg i).restrict (span_mono ocean_field)).mono
    (by unfold fee; rarith [h.big])).sub
    ((h.slantC i).restrict (span_mono ocean_gulf))

private theorem left_charge (i) :
    Charged (span d (ocean d)) (coast d i) (tone d i) (93/100*d.k)
      (fun t => leftG d w r v t.1 i t.2) := by
  have j := ((h.shard_charge i).scale h.fringe_delayed.right).mono (zero_add _).ge
  refine j.narrow ?_
  rintro ⟨l, x⟩ hx n
  by_cases a : x ∈ Foam (1/5)
  · rw [early hx.2 a, zero_smul]
  exact j.vanish hx fun b => n ⟨b, a⟩

private theorem duo_charge (i) :
    Charged (span d (ocean d)) (coast d i) (tone d i) (-1 + 93/100*d.k)
      (fun t => duo d w r v t.1 i t.2) := by
  have x := (h.charge_rx i).restrict (span_mono ocean_field)
  have b := (h.left_charge i).scale (h.scalar.restrict (Mesh.pad_mono ocean_gulf)).right
  refine b.hem.pair (((x.narrow ?_).mono (by unfold fee; rarith [h.big])).hem)
  rintro ⟨l, y⟩ hy n
  by_cases a : y ∈ Foam (1/5)
  · exact ((((h.book _ hy.1).first.hard i).decent.foam y (sea_subset_ice hy.2))
      (foam_mono (by norm_num) a)).2.2
  exact x.vanish hy fun b => n ⟨b, a⟩

variable (hl : l ∈ list d)
include hl

private theorem leftLots (i) : Lots (sea d) (93/100*d.k) (leftG d w r v l i) :=
  (h.left_charge i).lots (h.ocean_dial i) hl

private theorem shardLots (i) : Lots (sea d) (93/100*d.k) (shard d w r v l i) :=
  (h.shard_charge i).lots (h.ocean_dial i) hl

private theorem delayed_gap (i) :
    Lots (sea d) (257/100*d.k) (leftG d w r v l i - shard d w r v l i) := by
  refine (h.leftLots hl i).mk_diff (h.shardLots hl i) ?_
  intro y hy
  unfold leftG
  by_cases a : y ∈ Foam (1/4)
  · have hi := sea_subset_ice hy
    have k := (h.singleM hl i (ice_foam_yard ⟨hi, foam_mono (by norm_num) a⟩)).sub_trans
      ((h.vg_err hl i hy).sub_symm.mono (by rarith [h.big]))
    have e : rg r l i y = rm r l i y :=
      (((h.book _ hl).first.hard i).decent.foam y hi a).1
    rw [shard, Pi.sub_apply, e, h.slant_dark hl i hy (fun t => t.1 (foam_mono (by norm_num) a))]
    exact (((h.fringe_delayed.price hy).smul k).mono (by rarith)).sub k
  · rw [no_delay hy a, one_smul, sub_self]
    exact .zero

variable [Cal.ZoomTheory] [EE.Theory] [WAction.Theory]

omit [EE.Theory] in
private theorem error (i) (hx : x ∈ sea d) :
    Price (256/100*d.k) (linE d (leftG d w r v l i) x +
      jump (shell d) (slice d) (rx r l i) x) := by
  have u := (h.shardLots hl i).atX hx
  have a := h.lin_diff hx ((h.leftLots hl i).atX hx) u (h.delayed_gap hl i)
  have e := h.rg_eq hl (sea_subset_ice hx) i
  rw [shell_wash, slat_wash, ← h.lin hx ((h.rgLots hl i).atX (sea_subset_ice hx)),
    show rg r l i = shard d w r v l i + slant d w v l i from (sub_add_cancel ..).symm,
    h.lin_add hx u ((h.slantLots hl i).atX hx)] at e
  rw [eq_neg_of_add_eq_zero_right e, ← sub_eq_add_neg, ← sub_sub]
  exact (a.mono (by rarith [h.big])).sub ((h.lin_slant hl i hx).mono (by rarith [h.big]))

private theorem duo_aug (i) (hx : x ∈ sea d) :
    Price (255/100*d.k) (Aug (phys d) (slice d) (duo d w r v l i) x) := by
  have j : EE.Spot.IsSymmAt (leftG d w r v l i) x :=
    ⟨niceM ((h.leftLots hl i).atX hx), (h.sea_nhds hx).mono fun y hy =>
      ((h.rg_sym hl i hy).sub (h.slant_sym hl i hy)).smul _⟩
  have e := Aug_phys (h.omega_hol hx) (omega_pos_sea hx).ne'
    (h.shell_metric hx) j (slice d) (rx r l i)
  rw [← phys_eq] at e
  change Aug _ _ (duo d w r v l i) x = scale x • (_, slash d x _) at e
  rw [e]
  refine Price.mono (p := -1 + 256/100*d.k) ?_ (by rarith [h.big])
  refine (h.scalar.price hx).smul ⟨h.error hl i hx, ?_⟩
  dsimp only
  rw [leftG, slash_smul]
  exact ((h.fringe_delayed.price hx).smul (h.shard_slice hl i hx)).mono (by rarith [h.big])

/-- The two single metric legs agree through prepayment precision,
in the gauge given by the Axle solve. -/
theorem agreement (i) :
    Lots (sea d) (254/100*d.k) (rg r l i - slant d w v l i) := by
  refine (h.shardLots hl i).reprice ?_
  intro y hy
  have c := (h.aug_key i).price hl (h.duo_charge i) (fun _ => h.duo_aug hl i) y hy
  have k : Price (255/100*d.k-10) (scale y • leftG d w r v l i y) := c.1
  have a := (((h.seaBelt.fringe_omega.price hy).pow 2).smul k)
  rw [scale, smul_inv_smul₀ (pow_ne_zero _ (omega_pos_sea hy).ne')] at a
  exact deltaLeft (((h.delayed_gap hl i).price hy).sub_symm.mono (by rarith [h.big]))
    (a.mono (by push_cast; rarith [h.big]))

/-- On reel seats no change of gauge is necessary. -/
theorem seat_agreement (i) {y} (hy : y ∈ d.booth.Reel d.ret) :
    Price (254/100*d.k) (rg r l i (d.booth.seat y) - w.dg l i (d.booth.seat y)) := by
  have m := h.seat_map.maps hy
  have u := (h.agreement hl i).price m
  rw [Pi.sub_apply, h.slant_dark hl i m (fun j => (band_small j).asymm (h.seat_far hy))] at u
  exact u.sub_trans ((h.vg_err hl i m).mono (by rarith [h.big]))

end Run

/-! ## Gauge refund -/

namespace Draft
variable (h : Draft d w)
include h

private theorem derive {u : KV 4 → Bundle (Sq 4 K)}
    (a : Fringe (thin (sea d)).pad 1000 u) :
    Fringe (thin (sea d)).pad (-1000+0)
      (fun x => difZ (ein x) (gJet d x) (u x)) := by
  have t := h.stamps.ein.restrict
    (Mesh.pad_mono ((h.gulf_dial true).toSpace.smaller.trans gulf_rink))
  have k {x} (hx : x ∈ sea d) {j : K} (hj : j ∈ delta) :
      gJet d x + j • u x ∈ disc 1000 (gJet d x) := by
    rw [mem_disc, add_sub_cancel_left]
    exact ((show High 0 j from hj).smul_price (a.price hx)).mono (by rarith)
  apply Fringe.diff_of_lines <;> simp only [neg_zero, mon_zero, one_smul]
  · exact fun j hj => t.eval
      (t.center.add (((Fringe.const (show High 0 j from hj).price).smul a).mono (by rarith)))
      (fun _ hx => k hx hj)
  · exact fun x hx => (t.sleeve hx).hol ((Arc.const _).add (.smul .id (.const _))) fun _ => k hx

private theorem color {u : KV 4 → Bundle CM}
    (a : Fringe (thin (sea d)).pad 1000 u) :
    Fringe (thin (sea d)).pad (-1000+0)
      (fun x => var1 (ein x) (gJet d x) (u x)) := by
  have b := a.linearMap (q := 1000) (Tint.axes K (Bundle CM)).toLinearMap (fun _ => Tint.price_iff.mp)
  refine ((h.derive b.fst).pair (h.derive b.snd)).linearMap
    (Tint.axes K CM).symm.toLinearMap ?_
  intro x hx
  apply (Tint.price_iff (A := Sq 4 K)).mpr
  change Price _ ((Tint.axes K CM) ((Tint.axes K CM).symm x))
  rw [LinearEquiv.apply_symm_apply]
  exact hx

end Draft

namespace Spin

variable [Cal.ZoomTheory] [WAction.Theory] (s : Spin d w v) (hl : l ∈ list d)
include s hl

theorem lin_ballast (i) :
    Lots (sea d) (259/100*d.k) (linE d (ballast d w v l i)) := by
  have a := ((((s.ballastC i).raw (s.dark_dial i)).bundle s.seaFirm
    (by rarith : (0:ℝ) ≤ 1000) le_rfl).fixLeft hl).mono (show 1000 ≤ _ by rarith [s.big])
  refine (lots s.seaFirm ((s.color a).congr (fun _ hx =>
    (s.lin hx ((s.ballastLots hl i).atX hx)).symm))).reprice fun y hy => ?_
  have p := ((s.vgLots hl i).atX hy)
  have q := ((s.slantLots hl i).atX hy)
  rw [ballast, s.lin_bar hy (show HolAt (_+_) y from p.add q), s.lin_add hy p q]
  exact bar_price ((s.lin_vg hl i hy).add (s.lin_slant hl i hy))

end Spin

private theorem polarity
    {A B Z W : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup Z] [Tint Z A] [Hue A Z] [Tint.Plus Z A] [Tint W B] [Hue B W]
    {f : A → B} {x} (h : Sleeve x f) (u v : Z) :
    Tint.re (var2 f x (v-u) (Tint.bar (u+v))) =
      coin f x v - coin f x u := by
  let L := twiceLinear h.holAt
  have e (a b) : L (b-a) (a+b) = L b b - L a a := by
    rw [map_sub, LinearMap.sub_apply, map_add, map_add, show L a b = L b a from twice_comm h.holAt a b]
    abel
  simp only [var2, tint2, Tint.re_pack, Tint.re_sub, Tint.im_sub, Tint.re_bar, Tint.im_bar,
    Tint.re_add, Tint.im_add]
  change L (_-_) (_+_) - L (_-_) (-(_+_)) = _
  rw [map_neg, sub_neg_eq_add, e, e, sub_add_sub_comm]
  rfl

abbrev debt (d : Day) (x : KV 4) (f : KV 4 → CM) :=
  coin (ein x) (gJet d x) (bundle x f)

abbrev bill (d : Day) (x : KV 4) (f : KV 4 → Sq 4 K) :=
  difZ (ein x) (gJet d x) (bundle x f)

namespace Spin

variable [Cal.ZoomTheory] (s : Spin d w v) (hl : l ∈ list d)
include s hl

private theorem coin_swap (i) (hx : x ∈ sea d) :
    Tint.re (d2B omega (shell d) (tiltG d v l i) (ballast d w v l i) x) =
      debt d x (slant d w v l i) - debt d x (vg d w l i) := by
  have ht := (s.tiltLots hl i).atX hx
  have hb := (s.ballastLots hl i).atX hx
  have hu := (s.vgLots hl i).atX hx
  have hv := (s.slantLots hl i).atX hx
  have e : tiltG d v l i = slant d w v l i - vg d w l i :=
    (add_sub_cancel_left ..).symm
  rw [← shell_wash, ← Einstein.var2_eq_d2B (s.g_hol x) (s.real_det hx).ne_zero ht hb
        (s.omega_hol hx),
      (ein_factorsAt (s.g_hol x)).var2_bundle ht hb,
      e, ballast, bundle_bar (show HolAt (_+_) x from hu.add hv), bundle_sub hv hu, bundle_add hu hv]
  exact polarity (s.ejacket hx) ..

private theorem bill_heavy (i) (hx : x ∈ sea d) :
    Tint.re (linE d (heavy d w v l i) x) = bill d x (refund d w v l i) := by
  have e : bundle x (refund d w v l i) = bundle x (Tint.re (heavy d w v l i)) :=
    bundle_congr ((s.sea_nhds hx).mono fun _ hy => refund_sea i hy)
  have a := s.heavy_hol hl i hx
  rw [s.lin hx a, var1, tint, Tint.re_pack, bill, e, bundle_re a]

theorem rebate [WAction.Theory] (i) (hx : x ∈ sea d) :
    Price (34/10*d.k) (debt d x (slant d w v l i) - debt d x (vg d w l i) +
      bill d x (refund d w v l i)) := by
  have p := s.pan_price (s.axisLots hl i) (s.lin_ballast hl i) hx
  rw [linE, Glass.pan_dB (s.omega_hol hx) (omega_pos_sea hx).ne'
    (s.shell_metric hx) (s.axisNice hl i hx) (s.ballast_sym hl i hx)] at p
  rw [← s.coin_swap hl i hx, ← s.bill_heavy hl i hx, ← Tint.re_add]
  exact ((Tint.price_iff.mp p).1).mono (by rarith [s.big])

end Spin

/-- Refund formula in terms of the original incoming waves. -/
theorem Run.rebate_rg [Cal.ZoomTheory] [EE.Theory] [WAction.Theory]
    (h : Run d w r v) (hl : l ∈ list d) (i) (hx : x ∈ sea d) :
    Price (34/10*d.k) (debt d x (rg r l i) - debt d x (w.dg l i) +
      bill d x (refund d w v l i)) := by
  have a := h.slantLots hl i
  have b := (h.rgLots hl i).restrict sea_subset_ice
  have c := h.dgLots hl i
  have e := h.vgLots hl i
  have j := h.ejacket hx
  have p := j.diff_coin (a.jet h.seaFirm hx)
    ((b.jet h.seaFirm hx).mono (by unfold fee; rarith [h.big]))
    ((h.agreement hl i).jet_sub h.seaFirm hx (a.atX hx))
  have q := j.diff_coin (c.jet h.seaFirm hx) (e.jet h.seaFirm hx)
    ((h.vgDiff hl i).jet_sub h.seaFirm hx (c.atX hx))
  refine deltaLeft ?_ (h.rebate hl i hx)
  rw [add_sub_add_right_eq_sub, sub_sub_sub_comm]
  exact (p.mono (by rarith [h.big])).sub (q.sub_symm.mono (by unfold fee; rarith [h.big]))

/-! ## Optical waves -/

open Record

omit [Engine] in
private theorem opt_var [ArcTheory] {y : TS K} (h : HolAt (kl d y) (oJet d y))
    {u : OptFields KC} (a : HolAt u.2 y) (b : u.1 (d.booth.seat y) = 0) :
    var1 (kl d y) (oJet d y) (bundleOpt d.toStage y u) =
      Mono.Opt d.soloV u.2 y := by
  have real {f : OptFields K} (p : HolAt f.2 y) (z : f.1 (d.booth.seat y) = 0) :
      difZ (kl d y) (oJet d y) (bundleOpt d.toStage y f) = difZ f.2 y (d.soloV y) := by
    let m := d.g (d.booth.seat y)
    have k : HolAt (fun t => kl d y (m, t)) (gradTS d.seed.a y) :=
      h.comp (f := fun t => (m, t)) (x := gradTS d.seed.a y) (.pair (.const _) .id)
    unfold bundleOpt
    rw [z]
    refine Eq.trans ?_ (exchange_grad k p)
    exact (((HasDifZ.const m (x := gradTS d.seed.a y) (v := gradTS f.2 y)).pair .id).comp
      (g := kl d y) h).difZ.symm
  let R := (LinearMap.fst ..).comp (Tint.axes K KC).toLinearMap
  let I := (LinearMap.snd ..).comp (Tint.axes K KC).toLinearMap
  rw [Mono.opt_eq a]
  apply Tint.ext
  · rw [var1, tint, Tint.re_pack, ← bundleOpt_re _ a, real (f := Tint.re u) (a.linear R)]
    · exact ((a.hasDifZ _).linear R).difZ
    · exact (congrArg Tint.re b).trans Tint.re_zero
  · rw [var1, tint, Tint.im_pack, ← bundleOpt_im _ a, real (f := Tint.im u) (a.linear I)]
    · exact ((a.hasDifZ _).linear I).difZ
    · exact (congrArg Tint.im b).trans Tint.im_zero

abbrev oldA (d : Day) (w : Cache K KC) := w.da d.booth.toTicks
abbrev oldO (d : Day) (w : Cache K KC) (l i) := (w.dg l i, oldA d w l i)

namespace Run
variable [Cal.ZoomTheory] [EE.Theory] [WAction.Theory] (h : Run d w r v) (hl : l ∈ list d)
include h hl

private theorem residual_opt (i) (y) (hy : y ∈ d.booth.Reel d.ret) :
    Price (253/100*d.k) (Mono.Opt d.soloV (ra r l i - va d w l i) y) := by
  let VO : OptFields KC := (rg r l i, va d w l i)
  have p := h.seat_agreement hl i hy
  have k := Lots.jetOpt_sub d.toStage (f := VO) (g := oldO d w l i)
    ((h.vaDiff hl i).mono (by rarith [h.big])) h.reelFirm hy ((h.daLots hl i).atX hy) p
  have a : HolAt (ro r l i).2 y := (h.raLots hl i).atX hy
  have b : HolAt VO.2 y := (h.vaLots hl i).atX hy
  have s : Sleeve (oJet d y) (kl d y) := h.stamps.opt_seed.sleeve hy
  change Price _ (Mono.Opt d.soloV (ro r l i - VO).2 y)
  rw [← opt_var s.holAt (u := ro r l i - VO) (a.sub b) (sub_self _), bundleOpt_sub _ a b,
    s.var1_sub, h.ro_eq hl hy, zero_sub]
  exact (deltaLeft ((s.diff_var1 k).mono (by rarith [h.big]))
    ((h.testOpt hl hy i).mono (by rarith [h.big]))).neg

theorem agree_a (i) :
    Lots (d.booth.Reel d.ret) (252/100*d.k) (ra r l i - oldA d w l i) := by
  refine (h.raLots hl i).mk_diff (h.daLots hl i) ?_
  have k := (h.opt_key i).price hl ((h.charge_ra i).sub (h.va_ready i)) (h.residual_opt hl i)
  exact fun y hy => ((k y hy).mono (by rarith [h.big])).sub_trans
    (((h.vaDiff hl i).price hy).mono (by rarith [h.big]))

theorem agree_opt (i) {y} (hy : y ∈ d.booth.Reel d.ret) :
    Price (25/10*d.k)
      (bundleOpt d.toStage y (ro r l i) - Intake.oP d.toStage w y l i) :=
  (Lots.jetOpt_sub d.toStage (f := ro r l i) (g := oldO d w l i)
    (h.agree_a hl i) h.reelFirm hy ((h.daLots hl i).atX hy)
    ((h.seat_agreement hl i hy).mono (by rarith [h.big]))).mono (by rarith [h.big])

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Ignite
