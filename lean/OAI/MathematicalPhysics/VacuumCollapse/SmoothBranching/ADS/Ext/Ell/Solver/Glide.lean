module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.ArcWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI

/-!
# Analyticity under motions for the reduced equation

We apply the elliptic analytic bootstrap. In the zoomed jet equation the
lower-order terms have good price and analytic dependence because of their
grades. We obtain the local sliding principle here; the slides for the
compact solver will follow by checking its hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Filter AxK Cal EE.Spot Reduced
open scoped Matrix

variable [Zoom] {p q r : ℝ}

abbrev KM := KMat 4 4

/-! ## Nondegenerate matrices -/

structure ND (g : KM) : Prop where
  price : Price 0 g
  det : ExactPrice 0 g.det

variable {g k : KM}

theorem ND.ne (hg : ND g) : g.det ≠ 0 := hg.det.ne_zero

theorem ND.vol (hg : ND g) : ExactPrice 0 (rt g.det) := by
  rw [← zero_div (2:ℝ)]
  exact hg.det.abs.sqrt (abs_nonneg _)

theorem ND.inv (hg : ND g) : Price 0 g⁻¹ := by
  simpa using hg.price.matrix_invZ hg.det.low

theorem ND.of_inv (hp : Price 0 g) (ne : g.det ≠ 0) (hi : Price 0 g⁻¹) : ND g := by
  have pi : Price 0 g.det⁻¹ := by
    simpa only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_zero] using hi.detZ
  exact ⟨hp, by simpa using hp.detZ, by simpa using pi.inv (inv_ne_zero ne)⟩

theorem ND.tilt_price (hg : ND g) : Price 0 (tilt g) := by
  refine hg.inv.add ?_
  intro i j
  rw [Matrix.single, Matrix.of_apply]
  split
  · exact .ofNat _
  · exact .zero

theorem ND.move [ArcTheory] (hg : ND g) (d : High 0 (k-g)) : ND k := by
  have hp {a} (h : a ∈ disc 0 g) : Price 0 a := by
    simpa only [sub_add_cancel] using (mem_disc.mp h).price.add hg.price
  have dd : High 0 (k.det - g.det) := by
    simpa using (Hol.id (U := disc 0 g)).detZ.high_sub_disc (fun _ h => (hp h).detZ)
      d mem_disc_self d
  refine ⟨hp d, ?_⟩
  simpa only [add_sub_cancel] using hg.det.add dd

theorem ND.tilt_sub [ArcTheory] (hg : ND g) (d : High 0 (k-g)) (dp : Price p (k-g)) :
    Price p (tilt k - tilt g) := by
  have hi := (Hol.id (U := disc 0 g)).matrix_invZ (fun _ h => (hg.move h).det)
  rw [tilt, tilt, add_sub_add_right_eq_sub]
  simpa using hi.price_sub_disc (fun _ h => (hg.move h).inv) d mem_disc_self dp

theorem arc_rt [ElemTheory] {f : K → K}
    (h : Arc f) (hp : ∀ t ∈ delta, ExactPrice p (f t)) :
    Arc (fun t => rt (f t)) := by
  have a : Arc (fun t => |f t|) := by
    simpa only [K.sqrt_sq_eq_abs] using
      (h.pow 2).sqrt ((hp _ zero_mem_delta).pow 2).low (fun t ht =>
        ((hp t ht).pow 2).price.sub ((hp _ zero_mem_delta).pow 2).price)
  exact a.sqrt (hp _ zero_mem_delta).low.abs fun t ht =>
    (hp t ht).price.abs.sub (hp _ zero_mem_delta).price.abs

/-! ## Priced arcs of jets -/

section

variable {E : Type} [Prices E] [Arcs E]

structure Bill (p : ℝ) (f : K → E) : Prop where
  arc : Arc f
  price : ∀ t ∈ delta, Price p (f t)

theorem Bill.mono {f : K → E} (h : Bill p f) (l : q ≤ p) : Bill q f :=
  ⟨h.arc, fun _ ht => (h.price _ ht).mono l⟩

variable [AddCommGroup E] [Module K E] [Cart E]
  {a : E} {f f' : K → E}

omit [AddCommGroup E] [Module K E] [Cart E] in
theorem Bill.const (h : Price p a) : Bill p (fun _ => a) :=
  ⟨.const _, fun _ _ => h⟩

theorem Bill.add (h : Bill p f) (k : Bill p f') : Bill p (fun t => f t + f' t) :=
  ⟨h.arc.add k.arc, fun _ ht => (h.price _ ht).add (k.price _ ht)⟩

theorem Bill.smul {c : K → K} (h : Bill p c) (k : Bill q f) :
    Bill (p+q) (fun t => c t • f t) :=
  ⟨h.arc.smul k.arc, fun _ ht => (h.price _ ht).smul (k.price _ ht)⟩

omit [AddCommGroup E] [Module K E] [Cart E] in
theorem Bill.apply {ι : Type} [Finite ι] {v : K → ι → E} (h : Bill p v) (i) :
    Bill p (fun t => v t i) :=
  ⟨h.arc.apply i, fun _ ht => (h.price _ ht).apply i⟩

theorem Bill.entry {f : K → KM} (h : Bill p f) (i j) : Bill p (fun t => f t i j) :=
  ⟨h.arc.entry i j, fun _ ht => (h.price _ ht).entry i j⟩

end

structure Solid (g : K → KM) : Prop where
  arc : Arc g
  nd : ∀ t ∈ delta, ND (g t)

theorem Solid.bill {g} (h : Solid g) : Bill 0 g := ⟨h.arc, fun _ ht => (h.nd _ ht).price⟩

theorem Solid.inv [ArcTheory] {g} (h : Solid g) : Bill 0 (fun t => (g t)⁻¹) :=
  ⟨h.arc.matrix_invZ (fun _ ht => (h.nd _ ht).det.price) (h.nd _ zero_mem_delta).det.low,
    fun _ ht => (h.nd _ ht).inv⟩

theorem Solid.vol [ElemTheory] {g} (h : Solid g) : Bill 0 (fun t => rt (g t).det) :=
  ⟨arc_rt h.arc.detZ (fun _ ht => (h.nd _ ht).det), fun _ ht => (h.nd _ ht).vol.price⟩

theorem Solid.vol_inv [ArcTheory] [ElemTheory] {g} (h : Solid g) :
    Bill 0 (fun t => (rt (g t).det)⁻¹) :=
  ⟨h.vol.arc.inv h.vol.price (h.nd _ zero_mem_delta).vol.low,
    fun _ ht => by simpa using (h.nd _ ht).vol.low.inv⟩

structure Sheet (p : ℝ) (g : K → Jet KM) : Prop where
  val : Solid (fun t => (g t).1)
  grad : Bill p (fun t => (g t).2.1)
  hess : Bill (2*p) (fun t => (g t).2.2)

private theorem price_half : Price 0 (EE.half : K) := by
  have e : EE.half = K.real EE.half := by
    simp only [EE.half, map_inv₀, map_ofNat]
  rw [e]
  exact .real _

private def plot (p : ℝ) : Grade (fun _ : K => K) where
  ok n f := Bill (n*p) f
  zero _ := .const .zero
  one := .const (by rw [Nat.cast_zero, zero_mul]; exact .one)
  half := .const (by rw [Nat.cast_zero, zero_mul]; exact price_half)
  add := Bill.add
  neg h := ⟨h.arc.neg, fun _ ht => (h.price _ ht).neg⟩
  mul h g := (h.smul g).mono (by rw [Nat.cast_add, add_mul])

private theorem ok0 {f} (h : Bill 0 f) : (plot p).ok 0 f :=
  h.mono (by rw [Nat.cast_zero, zero_mul])

private theorem ok1 {f} (h : Bill p f) : (plot p).ok 1 f :=
  h.mono (by rw [Nat.cast_one, one_mul])

private theorem ok2 {f} (h : Bill (2*p) f) : (plot p).ok 2 f :=
  h.mono (by rw [Nat.cast_ofNat])

private theorem mx2 {f : K → KM} (h : (plot p).mx 2 f) :
    Bill (2*p) f := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
  exact ⟨fun i j => (h i j).arc, fun _ ht i j => (h i j).price _ ht⟩

private theorem Sheet.test [ArcTheory] {b} (hb : Sheet p b) :
    (plot p).OnMetric 1 b where
  val i j := ok0 (hb.val.bill.entry i j)
  grad i j k := ok1 ((hb.grad.apply i).entry j k)
  hess i j k l := ok2 (((hb.hess.apply i).apply j).entry k l)
  inv i j := ok0 (hb.val.inv.entry i j)

section
variable [ArcTheory] [ElemTheory]
  {l : K → K} {b : K → Jet KM} {v : K → KV 4} {d : K → Fin 4 → KV 4}
  (hl : Bill (2*p) l) (hb : Sheet p b) (hv : Bill p v) (hd : Bill (2*p) d)

include hl hb hv hd

theorem den_bill {g} (hg : Sheet p g) :
    Bill (2*p) (fun t => denSlot (rt (g t).1.det) (l t) (b t) (v t) (d t) (g t)) :=
  mx2 (gradeDen _ (ok0 hg.val.vol) (ok2 hl) hb.test
    (fun i => ok1 (hv.apply i)) (fun i j => ok2 ((hd.apply i).apply j)) hg.test)

theorem force_bill {s : K → KM} {g} {D : K → Fin 4 → KM}
    (hg : Solid g) (hD : Bill p D) (hs : Bill (2*p) s) :
    Bill (2*p) (fun t =>
      forceSlot (rt (g t).det) (l t) (b t) (v t) (d t) (g t) (D t) (s t)) :=
  mx2 (gradeForce _ (ok0 hg.vol_inv) (ok2 hl) hb.test
    (fun i => ok1 (hv.apply i)) (fun i j => ok2 ((hd.apply i).apply j))
    (fun i j => ok0 (hg.bill.entry i j)) (fun i j => ok0 (hg.inv.entry i j))
    (fun i j k => ok1 ((hD.apply i).entry j k)) (fun i j => ok2 (hs.entry i j)))

end

theorem tr_bill {A : K → KM} {B : K → Fin 4 → Fin 4 → KM}
    (h : Bill p A) (k : Bill q B) :
    Bill (p+q) (fun t => tr (A t) (B t)) :=
  ⟨Arc.sum fun i _ => .sum fun j _ =>
      (h.arc.entry i j).smul ((k.arc.apply i).apply j),
    fun t ht => Price.sum fun i _ => .sum fun j _ =>
      ((h.price t ht).entry i j).smul (((k.price t ht).apply i).apply j)⟩

theorem Sheet.mono {b} (h : Sheet p b) (l : q ≤ p) : Sheet q b :=
  ⟨h.val, h.grad.mono l, h.hess.mono (by gcongr)⟩

variable [ArcTheory]

theorem Bill.comp {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {f : K → E} {u : K → K} (h : Bill p f) (a : Arc u) (m : Set.MapsTo u delta delta) :
    Bill p (fun t => f (u t)) :=
  ⟨h.arc.comp a m, fun _ ht => h.price _ (m ht)⟩

theorem Sheet.comp {b} {u} (h : Sheet p b) (a : Arc u) (m : Set.MapsTo u delta delta) :
    Sheet p (fun t => b (u t)) :=
  ⟨⟨h.val.arc.comp a m, fun _ ht => h.val.nd _ (m ht)⟩, h.grad.comp a m, h.hess.comp a m⟩

/-! ## Analytic gain -/

omit [ArcTheory] in
private theorem tr_sub (A B : KM) (H : Fin 4 → Fin 4 → KM) :
    tr (A - B) H = tr A H - tr B H := by
  simp only [tr, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

omit [ArcTheory] in
private theorem tr_smul (A : KM) (H : Fin 4 → Fin 4 → KM) (c : K) :
    tr A (c • H) = c • tr A H := by
  simp only [tr, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

private def zoomed (r : ℝ) (c : KM) (j : Jet KM) : Jet KM :=
  (j.1 - c, mon r • j.2.1, mon r ^ 2 • j.2.2)

private theorem gain [ElemTheory] {e : ℝ} (he : 0 < e) {c} (hc : ND c)
    (r : ℝ) {l : K → K} {b} {v : K → KV 4} {d : K → Fin 4 → KV 4} {s : K → KM}
    (hl : Bill (2*(e-r)) l) (hb : Sheet (e-r) b)
    (hv : Bill (e-r) v) (hd : Bill (2*(e-r)) d) (hs : Bill (2*(e-r)) s)
    {j : K → Jet KM}
    (eq : ∀ t ∈ delta, tr (tilt (j t).1) (j t).2.2 =
      forceSlot (rt (j t).1.det) (l t) (b t) (v t) (d t) (j t).1 (j t).2.1 (s t)) :
    Upgrade.Gain e (fun t => zoomed r c (j t)) (fun t => lap (tilt c) (zoomed r c (j t))) := by
  let F (t : K) (x : Jet KM) :=
    let g := x.1 + c
    tr (tilt c - tilt g) x.2.2 +
      mon r ^ 2 • forceSlot (rt g.det) (l t) (b t) (v t) (d t) g ((mon r)⁻¹ • x.2.1) (s t)
  have ok {u} (a : Arc u) (m : Set.MapsTo u delta delta)
      {x} (hx : Bill e x) : Bill (e+e) (fun t => F (u t) (x t)) := by
    let g t := (x t).1 + c
    have sub t (ht : t ∈ delta) : Price e (g t - c) := by
      rw [show g t - c = _ from add_sub_cancel_right _ _]
      exact (hx.price t ht).fst
    have hg : Solid g :=
      ⟨hx.arc.fst.add (.const c), fun t ht => hc.move ((sub t ht).high he)⟩
    have dtilt : Bill e (fun t => tilt c - tilt (g t)) :=
      ⟨.sub (.const _) (hg.inv.arc.add (.const _)), fun t ht =>
        (hc.tilt_sub ((sub t ht).high he) (sub t ht)).sub_symm⟩
    have d1 : Bill (e-r) (fun t => (mon r)⁻¹ • (x t).2.1) := by
      rw [sub_eq_neg_add, ← mon_neg]
      exact (Bill.const (.mon _)).smul ⟨hx.arc.snd.fst, fun t ht => (hx.price t ht).snd.fst⟩
    refine (tr_bill dtilt
      (show Bill e _ from ⟨hx.arc.snd.snd, fun t ht => (hx.price t ht).snd.snd⟩)).add ?_
    exact ((Bill.const ((Price.mon _).pow 2)).smul (force_bill (hl.comp a m)
      (hb.comp a m) (hv.comp a m) (hd.comp a m) hg d1 (hs.comp a m))).mono
      (le_of_eq (by push_cast; ring))
  refine ⟨fun y => F y.1 y.2, fun _ a m =>
    (ok a.fst (fun _ ht => (m ht).1) ⟨a.snd, fun _ ht => (m ht).2⟩).arc,
    fun t ht x hx => (ok .id (fun _ => id) (.const hx)).price t ht, fun t ht => ?_⟩
  dsimp only [zoomed, F]
  rw [sub_add_cancel, inv_smul_smul₀ (mon_pos r).ne', ← eq t ht,
    ← tr_smul, tr_sub, sub_add_cancel]; rfl

/-! ## Field versions -/

section
omit [ArcTheory]
variable [Cal.ZoomTheory]
  {f b : KFieldM} {x : KV 4} {H : KFieldV}

omit [ArcTheory] in
theorem dm_eq (h : HolAt f x) (i) : dm f x i = D i f x := by
  ext j k
  exact ((niceM_zoom.mpr h).difZ_D i j k).symm

omit [ArcTheory] in
theorem dv_eq (h : HolAt H x) : dv H x = fun i => D i H x :=
  funext fun i => funext fun j => ((niceV_zoom.mpr h).difZ_D i j).symm

theorem ddm_eq (h : HolAt f x) (i j) :
    ddm f x i j = D i (D j f) x := by
  rw [ddm, dm_eq (niceM_zoom.mp (nice_dm (niceM_zoom.mpr h) j)) i]
  exact difZ_congr (h.eventually.mono fun _ h => dm_eq h j) _

theorem ms_eq (h : IsMetricAt f x) : ms f x = jet f x :=
  let hf := niceM_zoom.mp h.nice
  Prod.ext rfl (Prod.ext (funext (dm_eq hf))
    (funext fun i => funext (ddm_eq hf i)))

variable [GaugeTheory]

theorem den_eq {Λ : K} (hg : IsMetricAt f x) (hb : IsMetricAt b x) (hh : HolAt H x) :
    DeT.redDen Λ (vol f) f b H x =
      denSlot (vol f x) Λ (jet b x) (H x) (fun i => D i H x) (jet f x) := by
  rw [denSlot_field hg hb (niceV_zoom.mpr hh), ms_eq hg, ms_eq hb, dv_eq hh]

private theorem principal {Λ : K} (hg : IsMetricAt f x) (hb : IsMetricAt b x)
    (hh : HolAt H x) (stat : D 0 f =ᶠ[nhdsZ x] fun _ => 0)
    {s} (sol : DeT.redDen Λ (vol f) f b H x = s) :
    tr (tilt (f x)) (jet f x).2.2 =
      forceSlot (vol f x) Λ (jet b x) (H x) (fun i => D i H x) (f x) (jet f x).2.1 s := by
  rw [← ms_eq hg, ← ms_eq hb, ← dv_eq hh]
  refine forceSlot_field hg hb (niceV_zoom.mpr hh) ?_ sol
  rw [ddm_eq (niceM_zoom.mp hg.nice), D_zoom, difZ_congr stat, difZ_const]

end

/-! ## Kerr background on the belt -/

variable {x y : KV 4}

section
variable {a : K}

omit [ArcTheory] in
private theorem half_spin (ha : High 0 a) : |a| ≤ 1/2 := by
  simpa only [map_div₀, map_one, map_ofNat, abs_of_pos (show (0:K)<1/2 by norm_num)] using (ha.abs_lt (ExactPrice.real (c := 1/2) (by norm_num)).low).le

omit [ArcTheory] in
theorem rad_margin (hx : x ∈ kBelt) : 2.1 ≤ srad x :=
  le_of_lt ((show (2.1:K) < 2.35 by norm_num).trans (kBelt_margin hx).1)

variable [KerrK.Theory]

omit [ArcTheory] in
theorem bl_outer (ha : High 0 a) (hx : x ∈ kBelt) : (a,x) ∈ KerrK.outer :=
  ⟨(half_spin ha).trans_lt (by norm_num),
    (KerrK.rplus_le a).trans_lt (lt_of_lt_of_le (by norm_num) (rad_margin hx))⟩

omit [ArcTheory] in
theorem bl_metric (ha : High 0 a) (hx : x ∈ kBelt) :
    IsMetricAt (KerrK.bl a) x :=
  KerrK.metric_bl (bl_outer ha hx)

omit [ArcTheory] in
theorem bl_nd (ha : High 0 a) (hx : x ∈ kBelt) :
    ND (KerrK.bl a x) :=
  ND.of_inv (KerrK.price_bl (half_spin ha) (rad_margin hx))
    (bl_metric ha hx).det_ne (KerrK.price_inv_bl (half_spin ha) (rad_margin hx))

omit [ArcTheory] in
theorem bl_hol (ha : High 0 a) (hx : x ∈ kBelt) : Hol (KerrK.bl a) (disc 0 x) := by
  suffices h : ∀ f : K → KFieldM,
      Hol (Function.uncurry f) (disc 0 (a,x)) → Hol (f a) (disc 0 x) from
    h _ (KerrK.hol_bl (half_spin ha) (rad_margin hx))
  intro f hf z hz m
  refine hf (.pair (.const a) hz)
    (fun _ ht => ?_)
  rw [mem_disc, Prod.mk_sub_mk, sub_self]
  exact High.pair .zero (m ht)

omit [ArcTheory] in
theorem bl_lift (ha : High 0 a) : LiftsOn (KerrK.bl a) kBelt := by
  suffices h : ∀ f : K → KFieldM,
      LiftsOn (Function.uncurry f) KerrK.outer → LiftsOn (f a) kBelt from
    h _ ⟨_, KerrK.model_bl⟩
  intro f hf
  exact hf.comp (.pair (.const a) .id) (fun _ => bl_outer ha)

variable [AxK.Theory]

theorem bl_high (ha : High 0 a) (hx : x ∈ kBelt) (d : y ∈ disc 0 x) :
    High 0 (KerrK.bl a y - KerrK.bl 0 x) := by
  have hp : ∀ u ∈ disc 0 ((0:K),x), Price 0 (KerrK.bl u.1 u.2) := by
    rintro ⟨a,y⟩ m
    rw [mem_disc, Prod.mk_sub_mk, sub_zero] at m
    exact (bl_nd m.fst (kBelt_disc hx m.snd)).price
  have h : (a,y) ∈ disc 0 ((0:K),x) := by
    rw [mem_disc, Prod.mk_sub_mk, sub_zero]
    exact ha.pair d
  simpa using (KerrK.hol_bl (half_spin .zero) (rad_margin hx)).high_sub_disc
    hp h mem_disc_self (mem_disc.mp h)

omit [ArcTheory] in
theorem bl_spd [Cal.ZoomTheory] (hx : x ∈ kBelt) : Reg.KSPD (tilt (KerrK.bl 0 x)) where
  symm :=
    (bl_metric .zero hx).isSymm.inv.add (by simp [Matrix.IsSymm])
  price := (bl_nd .zero hx).tilt_price
  lower := by
    have h : 2 < srad x := lt_of_lt_of_le (by norm_num) (rad_margin hx)
    refine ⟨1/100, by norm_num, ?_, tilt_lower (rad_margin hx)
      (t := dt) ?_ (dr_dot_self ((by norm_num : (0:K) < 2).trans h))
      (KerrK.inv_bl_zero h)⟩
    · simpa using Price.ofNat (A := K) 100
    · intro i
      rw [dt_eq, Pi.single_apply]

end

/-! ## Local theorem -/

variable {w : ℝ} {f b S : KFieldM} {H : KFieldV} {Λ : K}
  {V : K → KV 4 → KV 4}

variable [AxK.Theory] [KerrK.Theory]

variable [MoveTheory]

private theorem ref_sheet (h : SlideEq p w x f b Λ S H) (s : Slide p x V)
    (m : Moves p x V b) (dy : y ∈ disc p x) :
    Sheet (-p) (fun t => jet b (y + V t y)) := by
  have d t (ht : t ∈ delta) := slide_mem s ht dy
  have first (i) : Moves p x V (D i b) :=
    MoveTheory.deriv h.width h.refMetric.hol s m _
  have second (i j) : Moves p x V (D i (D j b)) :=
    MoveTheory.deriv h.width (fun y hy =>
      (h.refMetric.hol y hy).hol_difZ_const (.disc ..) _) s (first j) _
  refine ⟨⟨m y dy, fun t ht =>
    (bl_nd .zero (kBelt_disc h.belt (disc_anti h.pos (d t ht)))).move
      (h.refMetric.close _ (d t ht))⟩,
    ⟨fun i => first i y dy, fun t ht => h.refMetric.first _ (d t ht)⟩,
    ⟨fun i j => second i j y dy, ?_⟩⟩
  rw [mul_neg, ← neg_mul]
  exact fun t ht => h.refMetric.second _ (d t ht)

private theorem eq_gain [ElemTheory] [Cal.ZoomTheory] [GaugeTheory]
    (h : SlideEq p w x f b Λ S H) (s : Slide p x V)
    (mb : Moves p x V b) (ms : Moves p x V S) (mh : Moves p x V H)
    {c} (hc : ND c) {e} (he : 0 < e) (eq : e-r ≤ -p)
    (dy : y ∈ disc p x) :
    Upgrade.Gain e (fun t => scaled (mon r) c f (y + V t y))
      (fun t => lap (tilt c) (scaled (mon r) c f (y + V t y))) := by
  have d t (ht : t ∈ delta) := slide_mem s ht dy
  have q2 : 2*(e-r) ≤ -2*p :=
    (mul_le_mul_of_nonneg_left eq (by norm_num : (0:ℝ) ≤ 2)).trans (by rw [mul_neg, neg_mul])
  have hh : Bill (-p) (fun t => H (y + V t y)) :=
    ⟨mh y dy, fun t ht => h.priceH _ (d t ht)⟩
  have hd : Bill (-2*p) (fun t i => D i H (y + V t y)) :=
    ⟨(fun _ => MoveTheory.deriv h.width h.holH s mh _ y dy), fun t ht => h.firstH _ (d t ht)⟩
  have hs : Bill (-2*p) (fun t => S (y + V t y)) :=
    ⟨ms y dy, fun t ht => h.priceS _ (d t ht)⟩
  have q0 := q2.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h.pos)
  refine gain (j := fun t => jet f (y + V t y)) he hc r (.const (h.cosmo.mono q0))
    ((ref_sheet h s mb dy).mono eq) (hh.mono eq) (hd.mono q2) (hs.mono q2) (fun t ht => ?_)
  have m := d t ht
  refine principal (h.metric.metric _ m) (h.refMetric.metric _ m)
    ((h.holH _ m).atZ (.disc ..)) ?_ (h.solved m)
  filter_upwards [eventually_high_nhdsZ p] with z hz using h.stationary z (disc_subset m hz)

variable [ElemTheory] [Cal.ZoomTheory] [GaugeTheory] [KEllTheory]

open scoped Matrix.Norms.Elementwise

private theorem glides (h : SlideEq p w x f b Λ S H) (s : Slide p x V)
    (mb : Moves p x V b) (ms : Moves p x V S) (mh : Moves p x V H) :
    Glides p x V f := by
  suffices m : Moves p x V f from ⟨m, MoveTheory.iter h.width h.metric.hol s m⟩
  refine slide_of_gain h.pos (h.pos.trans h.width) h.metric.hol h.metric.lift s ?_
  intro y dy m hm
  have hy := kBelt_disc h.belt (disc_anti h.pos dy)
  let c := KerrK.bl 0 y
  let Y z := y + mon (p+m) • z
  have near z (hz : Price 0 z) : Y z ∈ disc p y :=
    add_mem_disc (((Price.mon _).smul hz).high
      (by rw [add_zero]; exact lt_add_of_pos_right _ hm))
  have d z (hz : Price 0 z) := disc_subset dy (near z hz)
  obtain ⟨e, he, hp⟩ := uniform_patch (f := fun z => f (Y z) - c)
    ((h.metric.lift.comp (.add (.const _) (.smul (.const _) .id)) (fun z => d z)).sub (.const _))
    (fun z hz => (h.metric.close _ (d z hz)).sub_trans
      (bl_high .zero hy (disc_anti h.pos (near z hz))))
  have em := min_le_right e m
  have ep := lt_min he hm
  refine ⟨tilt c, bl_spd hy, c, min e m, ep, em, ?_, fun z hz =>
    eq_gain h s mb ms mh (bl_nd .zero hy) ep (by
      rw [sub_add_eq_sub_sub_swap, sub_le_iff_le_add, neg_add_cancel]
      exact sub_nonpos.mpr em) hz⟩
  intro z hz
  have d := d z hz
  have r := Price.mon (p+m)
  exact Price.pair ((hp z hz).mono (min_le_left _ _)) (.pair
    (fun i => (r.smul (h.metric.first _ d i)).mono (em.trans (by simp)))
    (fun i j => ((r.pow 2).smul (h.metric.second _ d i j)).mono
      (em.trans (by rw [Nat.cast_ofNat]; linarith only [hm]))))

omit [Zoom] in
theorem localSlide : LocalSlideTheory where
  glides := glides

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Solver.localSlide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver
