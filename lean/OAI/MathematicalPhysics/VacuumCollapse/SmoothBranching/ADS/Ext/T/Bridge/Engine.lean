module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerSteam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHelpers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Powering the iteration

Construction of the motor laws. The costs are budgeted in terms of
the deck width schedule, elliptic scales, and junction energy unit.

First we check the nonlinear mixed difference bound used on edits.
This follows from the nonlinear local costs (two disc widths) and
a single arc estimate. Scale both edits up together: the density
difference is still a small arc, with its bound the price of the small
differences of metrics and scaled edit data (minus two widths). Its
variation between scale zero and actual edits picks up the full gain
again.

Thus one gets the second difference bound without explicitly expanding
a second derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section
namespace Deck

open ZoomCalc Ell J.Anchor EE.Spot

section

variable [Zoom] {p : ℝ}

lemma det_retains {x y : KMat 4 4} (hx : Price 0 x) (l : Low 0 x.det)
    (h : High 0 (y-x)) : ExactPrice 0 y.det :=
  let ⟨p, hp, h⟩ := h
  have m : EE.MatchPrice p 0 y x :=
    ⟨(sub_add_cancel y x) ▸ (h.mono hp.le).add hx, hx, (zero_add p).symm ▸ h⟩
  have e := m.det
  ⟨e.left, (sub_sub_cancel x.det y.det) ▸
    l.sub ((e.diff.high (by rwa [zero_add])).sub_symm)⟩

/-- Einstein density, using its own volume. -/
abbrev dens (Λ : K) (g : KFieldM) : KFieldM :=
  density Λ (vol g) g

namespace Mixed

private def sec (p : ℝ) (g k : KFieldM) (t : K) : KFieldM :=
  g + (t * mon (-p)) • k

variable {g g' k k' : KFieldM} {x : KV 4} {t : K} {w u : ℝ}

private lemma sec_price (ht : t ∈ delta) : High (-p) (t * mon (-p)) :=
  ((mem_delta.mp ht).mul_price (Price.mon _)).mono (zero_add _).ge

private lemma sec_det (ht : t ∈ delta) (hx : Price 0 (g x)) (l : Low 0 (g x).det)
    (hk : Price p (k x)) : ExactPrice 0 (sec p g k t x).det := by
  apply det_retains hx l
  rw [sec, Pi.add_apply, add_sub_cancel_left]
  have h := (sec_price (p := p) ht).smul_price hk
  rw [neg_add_cancel] at h
  exact h

private lemma sec_hol (hg : Hol g (disc w x)) (hk : Hol k (disc w x)) :
    Hol (sec p g k t) (disc w x) :=
  hg.add ((Hol.const _).smul hk)

variable [ArcTheory] [ElemTheory]

private lemma sec_arc (hg : Hol g (disc w x)) (hk : Hol k (disc w x))
    (hx : Price 0 (g x)) (l : Low 0 (g x).det) (hs : Price p (k x)) :
    Arc (fun t => dens 0 (sec p g k t) x) :=
  have f : ArcFamily (sec p g k) (disc w x) :=
    ⟨fun _ _ => sec_hol hg hk, fun _ _ =>
      (Arc.const _).add ((Arc.id.mul (.const _)).smul (.const _))⟩
  (f.at_point ⟨_, Set.Subset.rfl⟩).density (fun _ ht => sec_det ht hx l hs) (.const _)

theorem mixed (mg : EE.MatchDisc w x u 0 g g') (mk : EE.MatchDisc w x u p k k')
    (l : Low 0 (g x).det) (l' : Low 0 (g' x).det) (hp : 0 < p) :
    Price (-2*w+u+p) ((dens 0 (g+k) x - dens 0 g x) -
      (dens 0 (g'+k') x - dens 0 g' x)) := by
  have a := sec_arc mg.left mk.left mg.here.left l mk.here.left
  have a' := sec_arc mg.right mk.right mg.here.right l' mk.here.right
  have b (t) (ht : t ∈ delta) :
      Price (-2*w+u) (dens 0 (sec p g k t) x - dens 0 (sec p g' k' t) x) :=
    have m : EE.MatchDisc w x u 0 (sec p g k t) (sec p g' k' t) :=
      ⟨sec_hol mg.left mk.left, sec_hol mg.right mk.right, fun y hy =>
        (mg.bound y hy).add <|
          ((EE.MatchPrice.refl (sec_price ht).price).smul (mk.bound y hy)).mono
            (neg_add_cancel p).ge⟩
    (m.density_at mem_disc_self
      (sec_det ht mg.here.left l mk.here.left).low
      (sec_det ht mg.here.right l' mk.here.right).low (.refl .zero)).diff
  have h := (a.sub a').price_sub b ((Price.mon p).high hp) zero_mem_delta
    (show Price p _ by rw [sub_zero]; exact .mon _)
  rw [sub_sub_sub_comm]
  simpa only [sec, ← mon_add, add_neg_cancel, mon_zero, one_smul, zero_mul, zero_smul,
    add_zero] using h

end Mixed

open Filter

lemma dens_same [Cal.ZoomTheory] {g g' : KFieldM} {x}
    (n : Cal.niceM g x) (e : g =ᶠ[nhdsZ x] g') (Λ : K) :
    dens Λ g x = dens Λ g' x := by
  have he : g x = g' x := mem_of_mem_nhdsZ (S := {y | g y = g' y}) e
  unfold dens density vol
  rw [he, dm_congr n e, ddm_congr n e]

end

variable [Request] [Design] [Forecast] [Block] [KRespond]

variable {ι : Type} {d : Deck ι}

/-- Stronger service for exact solutions. -/
structure Fueled (d : Deck ι) (w : ℝ) (X : Shot) : Prop extends d.Serviced w X where
  low : ∀ x ∈ kBelt, Low 0 (d.field X x).det
  density : Set.EqOn (dens X.lam (d.field X)) X.S d.neck

namespace Qualified
variable (g : d.Qualified)
include g

lemma neck_belt : d.neck ⊆ kBelt :=
  g.neck_ann.trans kSourceAnn_subset

/-- The h zoom exponent itself can be paid in any of our widths. -/
lemma fee_room : hVal ≤ d.b.fee := by price [g.budget.bottom]

omit g [KRespond] in
lemma top_high : 100 * d.E ≤ d.b.top := by
  unfold E Purse.E Purse.top; price [d.b.pos]

lemma tiny : d.endWidth ≤ 0.001 * d.E := by
  unfold endWidth E Purse.E; price [d.b.pos, g.budget.top]

lemma h_tiny : hVal ≤ 0.001 * d.E :=
  g.fee_room.trans (g.start.width.2.trans g.tiny)

variable [AxK.Theory] [Cal.ZoomTheory]
variable {w W p Q : ℝ} {X Y X' Y' : Shot} {k k' : KFieldM}
variable (fuel : ∀ {w X}, d.Done w X → d.Fueled w X)
include fuel

lemma strain (a : d.Pair w X Y k) {x} (hx : x ∈ d.neck) :
    Y.S x - X.S x = dens 0 (d.field X + k) x - dens 0 (d.field X) x := by
  have b := g.neck_belt hx
  have n := (fuel a.active).metric x b
  rw [← (fuel a.quiet).density hx, ← (fuel a.active).density hx, a.lam, a.zero]
  rw [dens_same n.nice (Filter.eventually_of_mem (disc_mem_nhdsZ _)
    (a.eqn.mono (kBelt_disc b))) 0]

theorem mixed [ArcTheory] [ElemTheory] (a : d.Pair w X Y k) (b : d.Pair W X' Y' k')
    (hq : Q ≤ p + 0.8 * d.E)
    (h : d.Agrees p X' X) (hk : Price (Q + 0.05 * d.E) (k'-k)) :
    Price Q ((Y'.S - X'.S) - (Y.S - X.S)) := by
  rw [price_pi_iff]
  intro x
  simp only [Pi.sub_apply]
  by_cases hx : x ∈ d.center
  swap
  · rw [a.unchanged hx, b.unchanged hx, sub_self, sub_self, sub_self]
    exact .zero
  have hn := center_neck hx
  have xb := g.neck_belt hn
  rw [g.strain fuel b hn, g.strain fuel a hn]
  let u := Q - 1.75 * d.E
  have pm : 0 + u ≤ p := by unfold u; karith [hq, d.b.E_pos]
  have pk : 1.8 * d.E + u ≤ Q + 0.05 * d.E := by unfold u; karith
  have f := fuel a.quiet
  have f' := fuel b.quiet
  have wa := a.quiet.width
  have wb := b.quiet.width
  have m : EE.MatchDisc d.endWidth x u 0 (d.field X') (d.field X) :=
    ⟨(f'.hol x xb).mono (disc_anti wb.2), (f.hol x xb).mono (disc_anti wa.2),
      fun y hy =>
        let hy' := kBelt_disc xb (disc_anti ((g.width_pos wa).le.trans wa.2) hy)
        ⟨f'.size y hy', f.size y hy', (h.metric y hy').mono pm⟩⟩
  have mk : EE.MatchDisc d.endWidth x u (1.8 * d.E) k' k :=
    ⟨(b.edit.src.hol x).mono (disc_anti wb.2), (a.edit.src.hol x).mono (disc_anti wa.2),
      fun y _ => ⟨b.edit.price.apply y, a.edit.price.apply y, (hk.apply y).mono pk⟩⟩
  exact (Mixed.mixed m mk (f'.low x xb) (f.low x xb)
    (by karith [d.b.E_pos])).mono (by unfold u; karith [g.tiny, d.b.E_pos])

end Qualified
end Deck
end

/-!
## Powering the quiet reset

Use ell transport twice. The seam uses a channel afforded a large
transport cost; the pit uses a channel with no such cost, but with
much lower gain. In particular the main process can use the full
private stress on that channel. Note too that any deck sensitivity cost
has to be paid even in the pit channel (hence for the private process
we use emptiness of the pit).
-/

section
namespace Deck

open ZoomCalc Ell J.Anchor EE.Spot

variable [Request] [Design] [Forecast] [Block] [KRespond]
variable {ι : Type} (d : Deck ι)

/-- Properties needed from elliptic response / core solution. -/
structure Tracking : Prop where
  vertical {w} : d.Allows w → Admits w (KerrK.bl 0)
  admits {w X} : d.Valid w X → Admits w (d.field X)
  schwarz {w X} : d.Valid w X → Track (0.3*hVal) (KerrK.bl 0) (d.field X)
  start {w X} : d.Valid w X → Track (1.7*d.E) (d.field d.start) (d.field X)
  follows {w X Y p} :
    d.Valid w X → d.Valid w Y →
    KY hZ p (X.S - Y.S) → KY hZ p (X.D - Y.D) → X.H = Y.H →
    Price p (X.lam - Y.lam) →
    Track (p - d.tax) (d.field X) (d.field Y) ∧ d.Agrees (p - d.tax) X Y

namespace Qualified

variable {d} (g : d.Qualified)
include g
variable {w r q : ℝ} {s : Side} {X : Shot}

lemma repay (h : d.b.Allowed r) : d.Allows (restoreFee r) :=
  ⟨(g.slack h).le.trans (g.restore_wider h),
    mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

lemma lam_price {x : K} (h : x = 0 ∨ x = d.lam) : Price d.b.top x := by
  rcases h with rfl|rfl
  · exact .zero
  · exact g.lam

lemma pit_y [AxK.Theory] (h : d.Valid w X) : KY hZ (0.42*hVal + d.tax) X.D := by
  rw [← sub_add_cancel X.D d.sd]
  exact (price_y (h.pit_price.mono (by karith [g.h_tiny, g.cheap, d.b.E_pos]))).add g.initial

end Qualified

namespace Repair

/-- Suggested repair source for the seam. We also allow changing
Λ arbitrarily (within price options). -/
structure Plan (r q : ℝ) (s : Side) (X : Shot) (A : KFieldM) : Prop where
  done : d.Done r X
  width : d.b.Allowed r
  floor : 1.8*d.E ≤ q
  top : q ≤ d.b.top
  src : KSourceM (2*r) A
  support : Function.support A ⊆ d.shell s r
  close : Price q (A - X.S)
  boundary : Function.support (divDen (d.field X) A) ⊆ d.shell s r
  leak : KY hZ (1.7*d.E + q) (divDen (d.field X) A)

inductive Slot
| seam | pit
open Repair.Slot

/-- Restore ingredients. -/
structure Ports (r q : ℝ) (s : Side) (X : Shot) (A : KFieldM)
    (t : Slot → Restore.Port) : Prop where
  good (i) : (t i).Good (d.field X) (restoreFee r) q d.tax
  seam_src : (t seam).A = A
  pit_src : (t .pit).A = X.D
  seam_out : hull (t seam).W ⊆ d.shell s (restoreFee r)
  pit_out : hull (t .pit).W ⊆ hull d.pit
  seam_gain : (t seam).gain = 1.5*d.E

namespace Plan

variable {d} (g : d.Qualified) {r q : ℝ} {s : Side} {X : Shot} {A : KFieldM}
variable (a : Plan d r q s X A)
include g a

lemma width_restore : r ≤ restoreFee r := g.restore_wider a.width

lemma budget : d.Allows (restoreFee r) := g.repay a.width

lemma valid : d.Valid (restoreFee r) X :=
  a.done.toValid.weaken (a.width_restore g) (a.budget g).2

lemma double : 2*r ≤ restoreFee r := by
  unfold restoreFee; karith [g.positive a.width]

omit g in
lemma price : Price (1.77*d.E) A :=
  (sub_add_cancel A X.S) ▸
    (a.close.mono (by karith [a.floor, d.b.E_pos])).add a.done.seam_price

variable (m : d.Tracking) [Respond] [KTransportTheory] [AxK.Theory]
include m

lemma pit_port :
    ∃ t : Restore.Port, t.Good (d.field X) (restoreFee r) q d.tax ∧
      t.A = X.D ∧ hull t.W ⊆ hull d.pit := by
  obtain ⟨I, ok⟩ := KTransportTheory.vertical
  have w := a.budget g
  have x := a.valid g
  refine ⟨⟨d.pit, 0, KerrK.bl 0, I, X.D, 0.3*hVal⟩, ?_, rfl, Set.Subset.rfl⟩
  have k := ok (mon_pos _) ((Price.mon _).high hVal_pos)
    (g.width_pos w).le g.terminal
  have y : KY hZ (0.3*hVal + d.tax + 0) X.D :=
    y_mono (g.pit_y x) (by karith [hVal_pos])
  have hd := a.done.pit_div
  have b : 0.3*hVal + d.tax + 0 ≤ q := by karith [a.floor, g.h_tiny, g.cheap, d.b.E_pos]
  exact ⟨b, le_rfl, k.toKWorks, m.vertical w, (m.schwarz x).mono (add_zero _).le,
    x.pit, x.pit_sub, y,
    fun _ h => (h (congrFun hd _)).elim,
    show KY hZ _ (divDen _ X.D) by rw [hd]; exact price_y .zero⟩

lemma seam_port (routes : d.Routes) :
    ∃ t : Restore.Port, t.Good (d.field X) (restoreFee r) q d.tax ∧
      t.A = A ∧ hull t.W ⊆ d.shell s (restoreFee r) ∧ t.gain = 1.5*d.E := by
  obtain ⟨W, D, h, sub, out⟩ := routes r a.width s
  obtain ⟨I, ok⟩ := KTransportTheory.path h
  have hw : tieLoss * (10^20 * r) ≤ restoreFee r := by
    unfold tieLoss restoreFee
    push_cast
    karith [g.positive a.width]
  let L := tieLoss * (10^20 * r) / 2
  have l : L ≤ 0.001*d.E :=
    (div_le_div_of_nonneg_right hw zero_le_two).trans
      (by karith [(a.budget g).2, g.tiny, d.b.E_pos])
  have b : 0.3*hVal + d.tax + L ≤ q := by karith [a.floor, l, g.cheap, g.h_tiny, d.b.E_pos]
  have cost : 0.3*hVal + L ≤ 1.7*d.E := by karith [l, g.h_tiny, d.b.E_pos]
  have rate : 0.3*hVal ≤ 1.5*d.E := by karith [g.h_tiny, d.b.E_pos]
  have y : 1.5*d.E + d.tax + L ≤ 1.77*d.E := by karith [g.cheap, l, d.b.E_pos]
  have gain : q+1.5*d.E+L ≤ 1.7*d.E+q := by karith [l, d.b.E_pos]
  have w := a.budget g
  refine ⟨⟨W, L, d.field d.start, I, A, 1.5*d.E⟩, ?_, rfl,
    out.trans (shell_mono (a.double g)), rfl⟩
  exact ⟨b, rate, (ok hw).toKWorks, m.admits (g.start.toValid.weaken w.1 w.2),
    (m.start a.done.toValid).mono cost,
    widen_m a.src (a.double g), a.support.trans sub,
    price_y (a.price.mono y), a.boundary.trans sub, y_mono a.leak gain⟩

lemma ports (routes : d.Routes) : ∃ t, Ports d r q s X A t := by
  obtain ⟨P, hp, vp, op⟩ := a.pit_port g m
  obtain ⟨S, hs, vs, os, gs⟩ := a.seam_port g m routes
  let t : Slot → Restore.Port
    | .seam => S
    | .pit => P
  exact ⟨t, fun i => by cases i; exact hs; exact hp, vs, vp, os, op, gs⟩

end Plan

def edit (X : Shot) (A : KFieldM) (lam : K) (B : Slot → KFieldM) : Shot :=
  ⟨A + B .seam, X.D + B .pit, X.H, lam⟩

structure Trial (r q : ℝ) (s : Side) (X : Shot) (A : KFieldM) (lam : K)
    (t : Slot → Restore.Port) (B : Slot → KFieldM) : Prop
    extends Plan d r q s X A, Ports d r q s X A t where
  cosmo : lam = 0 ∨ lam = d.lam
  pool : B ∈ Restore.pool t (restoreFee r) q

variable {d}
variable {r q : ℝ} {s : Side} {X : Shot} {A : KFieldM} {lam : K}

namespace Trial

variable {t : Slot → Restore.Port} {B : Slot → KFieldM}
variable (g : d.Qualified) (b : Trial d r q s X A lam t B)
include b

lemma price_b (i) : Price (q + (t i).gain - 0.45*hVal) (B i) := (b.pool i).price

lemma y_b (i) : KY hZ q (B i) :=
  y_mono (b.pool i).ky (show q ≤ q + (t i).gain by karith [(b.good i).rate, hVal_pos])

include g

lemma base_price (i) : Price (1.77*d.E) (B i) :=
  (b.price_b i).mono (by karith [b.floor, g.h_tiny, (b.good i).rate, d.b.E_pos])

lemma extra : Price (q + d.E) ((edit X A lam B).S - A) := by
  change Price _ (A + B .seam - A)
  rw [add_sub_cancel_left]
  exact (b.price_b _).mono (by karith [b.seam_gain, g.h_tiny, d.b.E_pos])

lemma shell : Function.support (edit X A lam B).S ⊆ d.shell s (restoreFee r) :=
  (Function.support_add _ _).trans (Set.union_subset
    (b.support.trans (shell_mono (b.toPlan.width_restore g))) ((b.pool _).zone.trans b.seam_out))

lemma edit_valid : d.Valid (restoreFee r) (edit X A lam B) := by
  have x := b.toPlan.valid g
  exact ⟨x.width, (widen_m b.src (b.toPlan.double g)).add (b.pool _).src,
    x.pit.add (b.pool _).src, x.gauge, b.cosmo, (b.shell g).trans shell_neck,
    (Function.support_add _ _).trans (Set.union_subset x.pit_sub
      ((b.pool _).zone.trans b.pit_out)), x.gauge_sub,
    b.toPlan.price.add (b.base_price g _),
    (show Price _ (X.D + B .pit - _) from
      Price.sub_trans (by rw [add_sub_cancel_left]; exact b.base_price g _) x.pit_price),
    x.gauge_price⟩

variable (m : d.Tracking)
include m

lemma effects [AxK.Theory] :
    Track (q-d.tax) (d.field (edit X A lam B)) (d.field X) ∧
    d.Agrees (q-d.tax) (edit X A lam B) X := by
  have y : KY hZ q (A + B .seam - X.S) := by
    rw [add_sub_right_comm]
    exact (price_y b.close).add (b.y_b _)
  exact m.follows (b.edit_valid g) (b.toPlan.valid g) y
    (show KY hZ q (X.D + B .pit - _) by rw [add_sub_cancel_left]; exact b.y_b _)
    rfl (((g.lam_price b.cosmo).sub (g.lam_price b.done.lam)).mono b.top)

lemma lip {B' : Slot → KFieldM} (b' : Trial d r q s X A lam t B')
    (p) (y : ∀ i, KY hZ p (B i - B' i)) :
    Track (p-d.tax) (d.field (edit X A lam B)) (d.field (edit X A lam B')) :=
  (m.follows (b.edit_valid g) (b'.edit_valid g)
    (show KY hZ p ((A + B _) - (A + B' _)) by rw [add_sub_add_left_eq_sub]; exact y _)
    (show KY hZ p ((X.D + B _) - (X.D + B' _)) by rw [add_sub_add_left_eq_sub]; exact y _)
    rfl (show Price _ (lam - lam) by rw [sub_self]; exact .zero)).1

end Trial

variable [Respond] [KTransportTheory] [AxK.Theory] [Cal.ZoomTheory] [ArcTheory]

theorem repair (g : d.Qualified) (m : d.Tracking) (routes : d.Routes)
    (a : Plan d r q s X A) (l : lam = 0 ∨ lam = d.lam) :
    ∃ Z, d.Done (restoreFee r) Z ∧
      Function.support Z.S ⊆ d.shell s (restoreFee r) ∧
      Z.H = X.H ∧ Z.lam = lam ∧
      d.Agrees (q-d.tax) Z X ∧ Price (q+d.E) (Z.S - A) := by
  obtain ⟨t, p⟩ := a.ports g m routes
  have tryB {B} (hb : B ∈ Restore.pool t (restoreFee r) q) :
      Trial d r q s X A lam t B := ⟨a, p, l, hb⟩
  obtain ⟨B, hb, eqs⟩ := Restore.restore t (by karith [a.floor, d.b.E_pos]) p.good
    (fun B => d.field (edit X A lam B))
    (fun _ hb => ⟨m.admits ((tryB hb).edit_valid g), ((tryB hb).effects g m).1.symm⟩)
    (fun _ hb _ hb' => (tryB hb).lip g m (tryB hb'))
  have b := tryB hb
  have ds := eqs .seam
  have dd := eqs .pit
  rw [p.seam_src] at ds
  rw [p.pit_src] at dd
  exact ⟨_, ⟨b.edit_valid g, ds, dd⟩, b.shell g, rfl, rfl, (b.effects g m).2, b.extra g⟩

end Repair

variable {d}

lemma Agrees.mono {X Y : Shot} {p q} (h : d.Agrees p X Y) (hq : q ≤ p) : d.Agrees q X Y :=
  ⟨fun x hx => (h.metric x hx).mono hq, fun i => (h.frame i).mono hq⟩

namespace Qualified

variable (g : d.Qualified) {r q : ℝ} {X Y : Shot} {k : KFieldM}
include g

lemma seam_wide (x : d.Done r X) : KSourceM (2*r) X.S :=
  widen_m x.seam (by karith [g.width_pos x.width])

variable [AxK.Theory]

omit g [AxK.Theory] [KRespond] in
lemma floor_top : 1.8*d.E ≤ d.b.top := by karith [top_high (d := d), d.b.E_pos]

lemma quiet_plan (hr : d.b.Allowed r) (x : d.Cold r X) :
    Repair.Plan d r d.b.top .pos X X.S := by
  refine ⟨x.quiet, hr, floor_top, le_rfl, g.seam_wide x.quiet, x.support, ?_, ?_, ?_⟩
  · rw [sub_self]; exact .zero
  · rw [x.quiet.seam_div]; exact fun _ h => (h rfl).elim
  · rw [x.quiet.seam_div]; exact price_y .zero

variable [Finite ι] [Cal.ZoomTheory]

lemma active_plan (hr : d.b.Allowed r) (p : d.Passed r d.b.top X Y k) :
    Repair.Plan d r d.b.top .neg Y (Y.S - d.plus r Y.S) := by
  have s := g.seam_wide p.active
  have l := p.active.width.1
  have a := g.plus_source l p.shells p.active.seam
  have c := g.plus_conserves l p.shells p.active.seam p.active.seam_div
  have z : divDen (d.field Y) (Y.S - d.plus r Y.S) = 0 := by
    rw [div_sub _ s a, c, p.active.seam_div, sub_self]
  refine ⟨p.active, hr, floor_top, le_rfl, s.sub a, minus_support p.shells, ?_, ?_, ?_⟩
  · rw [sub_sub_cancel_left]; exact p.defect.neg
  · rw [z]; exact fun _ h => (h rfl).elim
  · rw [z]; exact price_y .zero

variable (m : d.Tracking)
include m

lemma reset_plan (hr : d.b.Allowed r) (hq : 1.8*d.E ≤ q) (max : q ≤ d.b.top)
    (p : d.Passed r q X Y k) : Repair.Plan d r q .pos X (X.S - d.plus r Y.S) := by
  have s := g.seam_wide p.quiet
  have l := p.active.width.1
  have a := g.plus_source l p.shells p.active.seam
  have c := g.plus_conserves l p.shells p.active.seam p.active.seam_div
  have e : divDen (d.field X) (X.S - d.plus r Y.S) =
      divDen (d.field Y) (d.plus r Y.S) - divDen (d.field X) (d.plus r Y.S) := by
    rw [div_sub _ s a, p.quiet.seam_div, c]
  refine ⟨p.quiet, hr, hq, max, s.sub a, ?_, ?_, ?_, ?_⟩
  · exact (Function.support_sub _ _).trans (Set.union_subset p.support plus_support)
  · rw [sub_sub_cancel_left]; exact p.defect.neg
  · rw [e]; exact (support_div_pair ..).trans plus_support
  · rw [e]
    exact ((m.start p.active.toValid).symm.trans (m.start p.quiet.toValid)).div
      (price_y p.defect)

variable [Respond] [KTransportTheory] [ArcTheory] [ElemTheory]

lemma power (routes : d.Routes)
    (fuel : ∀ {w X}, d.Done w X → d.Fueled w X)
    (pair : ∀ {w X k}, d.Cold w X → d.Edit w k → ∃ Y, d.Pair w X Y k) :
    d.Drives where
  service h := (fuel h).toServiced
  pair := pair
  mixed := g.mixed fuel
  reset hr hq hi p :=
    let ⟨_, z, s, e, l, a, b⟩ := Repair.repair g m routes (g.reset_plan m hr hq hi p) (.inl rfl)
    ⟨_, ⟨z, e.trans p.empty, l, s⟩, a.mono (by karith [g.cheap, d.b.E_pos]), b⟩
  finish hr p :=
    let ⟨_, x, s, e, l, a, _⟩ := Repair.repair g m routes (g.quiet_plan hr p.toCold) (.inr rfl)
    let ⟨_, y, t, _, z, b, _⟩ := Repair.repair g m routes (g.active_plan hr p) (.inl rfl)
    have h : d.b.top/2 ≤ d.b.top - d.tax := by
      karith [top_high (d := d), g.cheap, d.b.E_pos]
    ⟨_, _, x, y, e.trans p.empty, l, z, s, t, a.mono h, b.mono h⟩

end Qualified
end Deck
end

/-!
## Elliptic regularity

We use elliptic response equipped with its real-scale compatibility
as well as the light laws. In particular we have control of connection
variation and regularity of divergences right on the shadow metric.
-/

section

open ZoomCalc Ell Ultra EE.Spot

/-- Compatible-readings supplement to the light laws. -/
class Heat [Respond] [KRespond] : Prop where
  steam [Zoom] {w h a Λ S H} {hr ar Λr : Hy ℝ} {Sr : Hy FieldM} {Hr : Hy FieldV} :
    Light w h a Λ S H → Reads h hr → Reads a ar → Reads Λ Λr →
    MatchesM S Sr → MatchesV H Hr →
    Steam w a Λ S H (kcr h a Λ S H) (cr hr ar Λr Sr Hr)

section
open Ell.Boiler
attribute [local instance] Boiler.receiver

theorem supplyHeat [Respond] [Plant] [MoreTheory] [BoxTheory] [AxK.Theory]
    [TransferTheory] [KerrK.Theory] [CRToolsTheory] [EE.Theory] [ArcTheory] [Cal.ZoomTheory] :
    Heat where
  steam l h s c m v := Small.steam ⟨l, h, s, c, m, v⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.supplyHeat

end

section

variable [Zoom] {w p : ℝ} {h a Λ Λ' : K} {S S' : KFieldM} {H H' : KFieldV}
variable {g g' : KFieldM} {x : KV 4}

lemma heat [Respond] [KRespond] [Heat] [BoxTheory] (l : Light w h a Λ S H) :
    ∃ gr : Hy FieldM, Steam w a Λ S H (kcr h a Λ S H) gr :=
  let ⟨_, m⟩ := BoxTheory.makeM l.sourceS
  let ⟨_, v⟩ := BoxTheory.makeV l.sourceH
  ⟨_, Heat.steam l (.rep _) (.rep _) (.rep _) m v⟩

open Filter

lemma christ_eq (e : g =ᶠ[nhdsZ x] g') : christ g x = christ g' x := by
  have he : g x = g' x := mem_of_mem_nhdsZ (S := {y | g y = g' y}) e
  have hd : dm g x = dm g' x := by
    ext i j k
    exact difZ_congr (f := fun y => g y j k) (g := fun y => g' y j k)
      (e.mono fun _ h => congrArg (fun m => m j k) h) _
  unfold christ
  rw [he, hd]

lemma div_eq (e : g =ᶠ[nhdsZ x] g') : divDen g S x = divDen g' S x :=
  congrArg (fun b => EE.divDen b (S x) (dm S x)) (christ_eq e)

lemma Track.congr [AxK.Theory] (e : Set.EqOn g g' kBelt) : Track p g g' :=
  fun _ hx => by rw [christ_eq (eventually_of_mem (Solver.evB hx) e), sub_self]; exact .zero

variable [ArcTheory] [Cal.ZoomTheory]

omit [ArcTheory] in
lemma Track.steam {gr : Hy FieldM} {gr' : Hy FieldM}
    (b : Steam w a Λ S H g gr) (b' : Steam w a Λ' S' H' g' gr')
    (d : KX h p (g-g')) : Track p g g' := by
  intro x hx
  have m : EE.MatchPrice p 0 (g x) (g' x) :=
    ⟨b.bound x hx, b'.bound x hx, by rw [zero_add]; exact d.bound x hx⟩
  have d1 : EE.MatchPrice p 0 (dm g x) (dm g' x) := by
    have u := (b.metric x hx).nice
    have v := (b'.metric x hx).nice
    refine ⟨b.dm_bound x hx, b'.dm_bound x hx, ?_⟩
    rw [zero_add, ← dm_sub u v, price_pi_iff]
    intro i
    rw [Solver.dm_eq ((Cal.niceM_zoom.mp u).sub (Cal.niceM_zoom.mp v))]
    exact (d.der i).bound x hx
  rw [← neg_zero] at d1
  have z := ((m.invM (b.det_low x hx) (b'.det_low x hx)).christ d1).diff
  rw [neg_zero, zero_add] at z
  exact z

open Ell.Solver
variable [AxK.Theory] [KerrK.Theory]

omit [Cal.ZoomTheory] in
theorem bl_match (hp : 0 < p) (ha : Price p a) (hx : x ∈ kBelt) :
    EE.MatchPrice p 0 (KerrK.bl a x) (KerrK.bl 0 x) := by
  have h := KerrK.hol_bl (by norm_num : |(0:K)| ≤ 1/2) (rad_margin hx)
  have b : ∀ u ∈ disc 0 ((0:K), x), Price 0 (KerrK.bl u.1 u.2) := by
    rintro ⟨_, _⟩ m
    rw [mem_disc, Prod.mk_sub_mk, sub_zero] at m
    exact (bl_nd m.fst (kBelt_disc hx m.snd)).price
  have d : Price p ((a, x) - ((0:K), x)) := by
    rw [Prod.mk_sub_mk, sub_zero, sub_self]
    exact ha.pair .zero
  have y : (a, x) ∈ disc 0 ((0:K), x) := d.high hp
  have m := h.price_sub_disc b y mem_disc_self d
  rw [sub_zero] at m
  exact ⟨b (a, x) y, b (0, x) mem_disc_self, m⟩

omit [Cal.ZoomTheory] in
theorem Track.bl (hp : 0 < p) (ha : Price p a) : Track p (KerrK.bl a) (KerrK.bl 0) := by
  intro x hx
  have hi := ha.high hp
  have m : EE.MatchDisc 0 x p 0 (KerrK.bl a) (KerrK.bl 0) :=
    ⟨bl_hol hi hx, bl_hol .zero hx, fun _ hy => bl_match hp ha (kBelt_disc hx hy)⟩
  exact (m.christ_at mem_disc_self (bl_nd hi hx).det.low
    (bl_nd .zero hx).det.low).diff.mono (by simp)

end

variable [Request] [Design] [Block]

theorem spin_price : Price (0.9*hVal) Atlas.spin := by
  have a := Price.mon sVal
  unfold Atlas.spin sZ
  have h : 0.9*hVal ≤ sVal := by price []
  have l : Low 0 (2:K) := by
    simpa only [map_ofNat] using (ExactPrice.real (c := 2) (by norm_num)).low
  exact (((Price.real _).mul a).div l).mono (by simpa)

lemma beam {w : ℝ} (h : hVal ≤ w) : LightCore w hZ Atlas.spin :=
  ⟨mon_pos _, (Price.mon _).high hVal_pos, (ExactPrice.mon _).low.mono h,
    spin_price.high (by karith [hVal_pos])⟩

section
variable [AxK.Theory]

lemma Admits.congr {w} {g g' : KFieldM} (a : Admits w g) (e : Set.EqOn g g' kBelt) :
    Admits w g' := by
  intro S p s y
  have eq : divDen g S = divDen g' S := by
    funext x
    by_cases hx : x ∈ kBelt
    · exact div_eq (Filter.eventually_of_mem (Solver.evB hx) e)
    · exact sub_eq_zero.mp (not_ne_iff.mp (fun h =>
        hx (kSourceAnn_subset (s.support (support_div_pair S g g' h)))))
  exact eq ▸ a s y

lemma admits_heat [Respond] [KRespond] [Heat] [CRToolsTheory] [BoxTheory]
    [ArcTheory] [Cal.ZoomTheory]
    {w : ℝ} {a Λ S H} (l : Light w hZ a Λ S H) :
    Admits w (kcr hZ a Λ S H) :=
  let ⟨_, v⟩ := heat l
  fun _ _ s _ => v.div_source l.size.nonneg le_rfl s

end

namespace Deck.Qualified

variable [Forecast] [KRespond]
variable {ι : Type} {d : Deck ι} (g : d.Qualified)
variable {w p : ℝ} {X Y : Shot}
include g

lemma beam (h : d.Allows w) : LightCore w hZ Atlas.spin :=
  Bridge.beam (g.fee_room.trans h.1)

lemma gauge_src (x : d.Valid w X) : KSourceV w (d.gauge X) :=
  (widen_v g.veil x.width.1).add x.gauge

lemma total_src (x : d.Valid w X) : KSourceM w (d.total X) :=
  (g.source x).add (x.seam.add x.pit)

lemma width_tiny (h : d.Allows w) : w ≤ 0.001*d.E := h.2.trans g.tiny

lemma cosmo (x : d.Valid w X) : Price (0.42*hVal) X.lam :=
  (g.lam_price x.lam).mono (by karith [top_high (d := d), g.h_tiny, d.b.E_pos])

variable [AxK.Theory]

lemma total_rate (x : d.Valid w X) : KY hZ (0.42*hVal) (d.total X) :=
  (g.size x).add ((price_y (x.seam_price.mono (by karith [g.h_tiny, d.b.E_pos]))).add
    ((g.pit_y x).mono (by karith [g.tax])))

variable [ArcTheory]

lemma h_rate (x : d.Valid w X) : KY1 hZ (1.76*d.E) X.H :=
  ((price_y x.gauge_price).toKY1 (g.beam x.width).size (fun _ _ => x.gauge.hol _)).mono
    (by karith [g.width_tiny x.width, d.b.E_pos])

lemma gauge_rate (x : d.Valid w X) : KY1 hZ hVal (d.gauge X) :=
  g.gauge.add ((g.h_rate x).mono (by karith [g.h_tiny, d.b.E_pos]))
    (fun _ _ => Solver.hol_H g.veil) (fun _ _ => Solver.hol_H x.gauge)

lemma light (x : d.Valid w X) :
    Light w hZ Atlas.spin X.lam (d.total X) (d.gauge X) :=
  have h : 0 < 0.42*hVal := by karith [hVal_pos]
  ⟨g.beam x.width, g.total_src x, g.gauge_src x, (g.cosmo x).high h,
    ⟨_, h, g.total_rate x⟩, _, hVal_pos, g.gauge_rate x⟩

variable [LightTheory]

lemma congr (x : d.Valid w X) (y : d.Valid w Y)
    (s : KY hZ p (X.S - Y.S)) (r : KY hZ p (X.D - Y.D))
    (h : Price p (X.H - Y.H)) (v : KY1 hZ p (X.H - Y.H))
    (l : Price p (X.lam - Y.lam)) :
    KX hZ (p-d.tax) (d.field X - d.field Y) ∧ d.Agrees (p-d.tax) X Y := by
  have c := g.lip x y s r h l
  have b : p-d.tax ≤ p := by karith [g.tax]
  have t : KY hZ (p-d.tax) (d.total X - d.total Y) := by
    rw [total, total, add_sub_add_comm, add_sub_add_comm X.S X.D]
    exact c.1.add ((s.add r).mono b)
  have u : KY1 hZ (p-d.tax) (d.gauge X - d.gauge Y) := by
    rw [Deck.gauge, Deck.gauge, add_sub_add_left_eq_sub]
    exact v.mono b
  have f := LightTheory.lip (g.light x) (g.light y) (l.mono b) t u
  exact ⟨f, f.bound, c.2⟩

lemma start_close (x : d.Valid w X) :
    KX hZ (1.722*d.E) (d.field X - d.field d.start) ∧ d.Agrees (1.722*d.E) X d.start := by
  have m : 1.76*d.E ≤ 1.77*d.E := by karith [d.b.E_pos]
  have b : 1.722*d.E ≤ 1.76*d.E - d.tax := by karith [g.cheap, d.b.E_pos]
  have a := g.congr x (g.start.toValid.weaken x.width.1 x.width.2)
    (show KY hZ (1.76*d.E) (X.S-0) by rw [sub_zero]; exact price_y (x.seam_price.mono m))
    (price_y (x.pit_price.mono m))
    (show Price _ (X.H-0) by rw [sub_zero]; exact x.gauge_price.mono m)
    (show KY1 hZ _ (X.H-0) by rw [sub_zero]; exact g.h_rate x)
    (show Price _ (X.lam-0) by
      rw [sub_zero]; exact (g.lam_price x.lam).mono (by karith [floor_top (d := d), d.b.E_pos]))
  exact ⟨a.1.mono b, a.2.mono b⟩

lemma aim (x : d.Valid w X) :
    KX hZ (0.42*hVal) (d.field X - kcr hZ Atlas.spin 0 0 0) :=
  LightTheory.lip (g.light x) (g.beam x.width).zero
    (by rw [sub_zero]; exact g.cosmo x)
    (by rw [sub_zero]; exact g.total_rate x)
    (by rw [sub_zero]; exact (g.gauge_rate x).mono (by karith [hVal_pos]))

lemma kerr (x : d.Valid w X) :
    KX hZ (0.42*hVal) (d.field X - KerrK.bl Atlas.spin) :=
  (g.aim x).congr fun _ hx => congrArg (_ - ·) (LightTheory.zero (g.beam x.width) hx)

variable [Respond] [Heat] [BoxTheory] [Cal.ZoomTheory]

omit [LightTheory] in
lemma track (x : d.Valid w X) (y : d.Valid w Y) (k : KX hZ p (d.field X - d.field Y)) :
    Track p (d.field X) (d.field Y) :=
  let ⟨_, a⟩ := heat (g.light x)
  let ⟨_, b⟩ := heat (g.light y)
  Track.steam a b k

lemma tracking [CRToolsTheory] [KerrK.Theory] : d.Tracking where
  vertical h :=
    let l := { g.beam h with spin := High.zero }
    (admits_heat l.zero).congr (LightTheory.zero l)
  admits x := admits_heat (g.light x)
  schwarz x := by
    obtain ⟨_, a⟩ := heat (g.light x)
    have l := g.beam x.width
    obtain ⟨_, b⟩ := heat l.zero
    have c := Track.steam a b (g.aim x)
    refine Track.symm (Track.mono
      ((c.trans (Track.congr (LightTheory.zero l))).trans ?_) (by karith [hVal_pos]))
    exact Track.bl (by karith [hVal_pos]) (spin_price.mono (by karith [hVal_pos]))
  start x :=
    (g.track x (g.start.toValid.weaken x.width.1 x.width.2)
      ((g.start_close x).1.mono (by karith [d.b.E_pos]))).symm
  follows x y s r h l :=
    have c := g.congr x y s r (by rw [h, sub_self]; exact .zero)
      (by rw [h, sub_self]; exact .zero) l
    ⟨g.track x y c.1, c.2⟩

end Deck.Qualified
end

/-!
## Pairing by edit

From a quiet shot we make an active shot, with an exact change of
the field by a proposed compact metric edit on the belt.
Its gauge, too, must be edited (this remains compact).
-/

section
namespace Deck

open ZoomCalc Ell J.Anchor EE.Spot Filter

section
variable [Zoom] {a Λ : K} {g S : KFieldM} {H : KFieldV}

lemma resume [AxK.Theory] (s : kSolves a Λ S H g)
    (e : Set.EqOn (DeT.w g (KerrK.bl a)) H kBelt) :
    Set.EqOn (dens Λ g) S kBelt := by
  intro x hx
  let v := DeT.w g (KerrK.bl a) - H
  have z y (hy : y ∈ kBelt) : v y = 0 := sub_eq_zero.mpr (e hy)
  have d : dv v x = 0 := by
    funext i j
    exact (difZ_congr (f := fun y => v y j) (g := fun _ => 0)
      ((Solver.evB hx).mono fun y hy => congrFun (z y hy) j) _).trans (difZ_const ..)
  have h : DeT.symD g v x = 0 := by
    ext i j
    simp [DeT.symD, nablaCov, z x hx, d, EE.nablaCov]
  rw [← s hx, DeT.redDen, DeT.gaugeDen, h, EE.rev_zero, EE.raise_zero, smul_zero, sub_zero]

lemma vacuum_iff [Cal.ZoomTheory] {x} (m : IsMetricAt g x) :
    dens Λ g x = 0 ↔ ricci g x = Λ • g x :=
  (m.isMetric.density_zero_iff Λ m.vol_ne.isUnit ..).trans
    (m.isMetric.einstein_zero_iff (Fintype.card_fin _) ..)

lemma recover [KRespond] [LightTheory] {w h}
    (l : Light w h a Λ S H)
    (e : Set.EqOn (divDen (kcr h a Λ S H) S) 0 kBelt) :
    Set.EqOn (DeT.w (kcr h a Λ S H) (KerrK.bl a)) H kBelt :=
  fun _ hx => sub_eq_zero.mp (PriceGroup.sep fun _ =>
    (LightTheory.gauge l (KY.zero.congr e.symm)).bound _ hx)

lemma screw_mild {c d : Screw K} {p} (m : d.Mild) (hp : 0 < p)
    (e : Screw.Close p c d) : c.Mild :=
  ⟨(sub_sub_cancel d.a c.a) ▸ m.a.sub (e.1.high hp).sub_symm,
    (sub_add_cancel c.b d.b) ▸ (e.2.mono hp.le).add m.b⟩

lemma global_div [AxK.Theory] [Cal.ZoomTheory] {w}
    (s : KSourceM w S) (e : Set.EqOn (divDen g S) 0 kBelt) : divDen g S = 0 := by
  classical
  exact funext fun x => if h : x ∈ kSourceAnn then e (kSourceAnn_subset h) else
    divDen_of_vanish _ ((ev_kSourceAnn_compl h).mono fun _ y =>
      not_ne_iff.mp fun ne => y (s.support ne))

end

variable [Request] [Design] [Forecast] [Block] [KRespond]
variable {ι : Type} {d : Deck ι} {w : ℝ} {X : Shot}

namespace Qualified

variable (g : d.Qualified)
include g

lemma total_neck (x : d.Valid w X) : Set.EqOn (d.total X) X.S d.neck := by
  intro y hy
  have c : d.core X y = 0 := not_ne_iff.mp fun h =>
    Set.disjoint_left.mp g.neck_fort hy (g.inside x h)
  have b : X.D y = 0 := not_ne_iff.mp fun h =>
    Set.disjoint_left.mp g.neck_pit hy (x.pit_sub h)
  simp [total, c, b]

lemma conserves [Cal.ZoomTheory] (x : d.Done w X) :
    Set.EqOn (divDen (d.field X) (d.total X)) 0 kBelt := by
  rw [total, div_add _ (g.source x.toValid) (x.seam.add x.pit), div_add _ x.seam x.pit,
    x.seam_div, x.pit_div, add_zero, add_zero]
  exact g.recovers x

variable [AxK.Theory] [ArcTheory] [LightTheory]

lemma dressed (x : d.Valid w X) (i) : (d.frame X i).Mild :=
  screw_mild (g.mild i) (by karith [d.b.E_pos]) ((g.start_close x).2.frame i)

variable [Cal.ZoomTheory]

lemma recovery (x : d.Done w X) :
    Set.EqOn (DeT.w (d.field X) (KerrK.bl Atlas.spin)) (d.gauge X) kBelt :=
  recover (g.light x.toValid) (g.conserves x)

lemma density (x : d.Done w X) : Set.EqOn (dens X.lam (d.field X)) (d.total X) kBelt :=
  resume (LightTheory.sol (g.light x.toValid)).solves (g.recovery x)

lemma fuel [Respond] [Heat] [BoxTheory] (x : d.Done w X) : d.Fueled w X := by
  obtain ⟨_, u⟩ := heat (g.light x.toValid)
  have h : Set.EqOn (dens X.lam (d.field X)) X.S d.neck :=
    ((g.density x).mono g.neck_belt).trans (g.total_neck x.toValid)
  exact
    { lifts := u.lifts
      hol := u.hol
      symm := fun _ hy => (u.metric _ hy).isSymm
      toric := u.toric
      rev := u.rev
      size := u.bound
      metric := u.metric
      frame := g.dressed x.toValid
      vacuum := fun hy => by rw [← h hy]; exact vacuum_iff (u.metric _ (g.neck_belt hy))
      low := u.det_low
      density := h }

end Qualified

/-! ### Making the pair -/

namespace Refit

/-- Gauge increment to accompany the edit. -/
def gap (d : Deck ι) (X : Shot) (k : KFieldM) : KFieldV :=
  DeT.w (d.field X+k) (KerrK.bl Atlas.spin) - DeT.w (d.field X) (KerrK.bl Atlas.spin)

variable {k : KFieldM}

def new (d : Deck ι) (X : Shot) (k B : KFieldM) : Shot :=
  ⟨X.S+B, X.D, X.H + gap d X k, X.lam⟩

structure Ready (d : Deck ι) (w : ℝ) (X : Shot) (k : KFieldM) : Prop where
  cold : d.Cold w X
  edit : d.Edit w k

/-- What we get from the elliptic solver about a candidate seam increment. -/
structure Applied (d : Deck ι) (w : ℝ) (X : Shot) (k B : KFieldM) : Prop
    extends Ready d w X k where
  src : KSourceM w B
  price : Price (1.77*d.E) B
  density :
    Set.EqOn (dens X.lam (d.field X+k)) (d.total X + B) kBelt
  frozen :
    Set.EqOn (d.frozen (d.core X) (new d X k B)) (d.field X+k) kBelt
  gap_ok : KSourceV w (gap d X k)
  gap_price : Price (1.77*d.E) (gap d X k)

lemma gauge_new (B) : d.gauge (new d X k B) = d.gauge X + gap d X k :=
  (add_assoc ..).symm

lemma sum_new (B) :
    d.core X + ((new d X k B).S + (new d X k B).D) = d.total X + B := by
  simp only [new, add_right_comm X.S B X.D, total, add_assoc]

namespace Ready
variable (g : d.Qualified) (a : Ready d w X k)
include a

lemma valid : d.Valid w X := a.cold.quiet.toValid

lemma off {x} (hx : x ∉ d.center) : d.field X x = (d.field X+k) x :=
  have z : k x = 0 := not_ne_iff.mp fun h => hx (a.edit.center h)
  (by rw [Pi.add_apply, z, add_zero])

include g

lemma off_loc {x} (hx : x ∉ d.center) :
    d.field X =ᶠ[nhdsZ x] d.field X+k :=
  eventually_of_mem (disc_mem_nhdsZ (2*d.b.fee)) fun _ hy =>
    a.off (fun m => hx (g.center_disc m le_rfl ((mem_disc.mp hy).sub_symm)))

lemma gap_sub : Function.support (gap d X k) ⊆ d.center := by
  intro x h
  by_contra hx
  apply h
  refine sub_eq_zero.mpr ?_
  unfold DeT.w
  rw [← christ_eq (a.off_loc g hx), ← a.off hx]

variable [AxK.Theory] [ArcTheory]

lemma kx : KX hZ (1.79*d.E) k :=
  have z := (g.beam a.valid.width).size
  have h := fun x (_ : x ∈ kBelt) => a.edit.src.hol x
  (((price_y a.edit.price).toKY1 z h).toKX z h).mono
    (by karith [g.width_tiny a.valid.width, d.b.E_pos])

variable [Cal.ZoomTheory] [LightTheory]

lemma gap_eq :
    Set.EqOn (DeT.w (d.field X+k) (KerrK.bl Atlas.spin)) (d.gauge X + gap d X k) kBelt := by
  intro x hx
  rw [gap, Pi.add_apply, Pi.sub_apply, ← g.recovery a.cold.quiet hx, add_sub_cancel]

lemma applied [LightToolsTheory] [KerrK.Theory] [GaugeTheory]
    [TransferTheory] [FilterTheory] : ∃ B, Applied d w X k B := by
  have l := g.light a.valid
  have r : KSourceV w (gap d X k) ∧ Price (1.8*d.E-w) (gap d X k) :=
    Solver.wGap l (by karith [d.b.E_pos]) a.edit.src a.edit.price
  have t := g.width_tiny a.valid.width
  have v : KY1 hZ (1.79*d.E) (d.gauge X + gap d X k - d.gauge X) := by
    rw [add_sub_cancel_left]
    exact ((price_y r.2).toKY1 l.size (fun _ _ => r.1.hol _)).mono (by karith [t, d.b.E_pos])
  obtain ⟨T, l', p, s, e⟩ := LightToolsTheory.update l (by karith [d.b.E_pos])
    a.edit.src (a.kx g) (l.sourceH.add r.1) v
  let B := T - d.total X
  have b : KSourceM w B := l'.sourceS.sub l.sourceS
  have h : d.total X + B = T := add_sub_cancel ..
  refine ⟨B, a, b, (y_price p b.support).mono (by karith [g.h_tiny, d.b.E_pos]), ?_, ?_,
    r.1, r.2.mono (by karith [t, d.b.E_pos])⟩
  · rw [h]; exact resume s (a.gap_eq g)
  · rw [frozen, gauge_new, sum_new, h]; exact e

end Ready

namespace Applied

variable [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] [LightTheory]
variable {B : KFieldM} (g : d.Qualified) (b : Applied d w X k B)
include g b

lemma support : Function.support B ⊆ d.center := by
  intro x h
  by_contra hx
  apply h
  have m := kSourceAnn_subset (b.src.support h)
  have n := (LightTheory.sol (g.light b.toReady.valid)).metric x m
  have e : d.total X x = d.total X x + B x :=
    (g.density b.cold.quiet m).symm.trans
      ((dens_same n.nice (b.toReady.off_loc g hx) _).trans (b.density m))
  exact (add_eq_left.mp e.symm)

local notation "Y" => new d X k B

lemma valid : d.Valid w Y :=
  have x := b.toReady.valid
  ⟨x.width, x.seam.add b.src, x.pit, x.gauge.add b.gap_ok, x.lam,
    (Function.support_add ..).trans
      (Set.union_subset x.seam_sub ((b.support g).trans center_neck)), x.pit_sub,
    (Function.support_add ..).trans
      (Set.union_subset x.gauge_sub ((b.toReady.gap_sub g).trans center_neck)),
    x.seam_price.add b.price, x.pit_price, x.gauge_price.add b.gap_price⟩

lemma stable : d.core Y = d.core X ∧ d.frame Y = d.frame X :=
  g.edit b.toReady.valid (b.valid g) fun _ hx =>
    (b.frozen (g.wall hx)).trans (b.toReady.off (fun h =>
      Set.disjoint_left.mp g.neck_fort (center_neck h) hx)).symm

lemma field_eq : Set.EqOn (d.field Y) (d.field X+k) kBelt := by
  rw [Deck.field, (b.stable g).1]; exact b.frozen

lemma preserved {S} (s : KSourceM w S)
    (sep : Disjoint d.neck (Function.support S)) :
    divDen (d.field Y) S = divDen (d.field X) S := by
  funext x
  by_contra h
  have hx : x ∈ Function.support S :=
    support_div_pair S (d.field Y) (d.field X) (sub_ne_zero.mpr h)
  have h0 : x ∉ d.center := fun a => Set.disjoint_left.mp sep (center_neck a) hx
  exact h (div_eq (EventuallyEq.trans (eventually_of_mem (Solver.evB (kSourceAnn_subset (s.support hx)))
    (b.field_eq g)) (b.toReady.off_loc g h0).symm))

lemma core_div : divDen (d.field Y) (d.core Y) = 0 := by
  have s := g.source b.toReady.valid
  rw [(b.stable g).1, b.preserved g s
    (g.neck_fort.mono_right (g.inside b.toReady.valid))]
  exact global_div s (g.recovers b.cold.quiet)

lemma pit_div : divDen (d.field Y) (Y).D = 0 :=
  have x := b.cold.quiet
  (b.preserved g x.pit (g.neck_pit.mono_right x.pit_sub)).trans x.pit_div

variable [EE.Theory]

lemma total_div : divDen (d.field Y) (d.total Y) = 0 := by
  have y := b.valid g
  have t : d.total Y = d.total X + B := by
    rw [total, (b.stable g).1, sum_new]
  have m : ∀ x ∈ kBelt, IsMetricAt (d.field Y) x := (LightTheory.sol (g.light y)).metric
  have e : Set.EqOn (d.total Y) (dens X.lam (d.field Y)) kBelt := by
    intro x hx
    rw [t, dens_same (m x hx).nice (eventually_of_mem (Solver.evB hx) (b.field_eq g))]
    exact (b.density hx).symm
  have s := g.total_src y
  refine global_div s (fun x hx => ?_)
  exact ((divDen_linear _).congr (nice_src s x)
    (eventually_of_mem (Solver.evB hx) e)).trans
    ((m x hx).divDen_density _ (m x hx).isVolumeAt)

lemma pair : d.Pair w X Y k := by
  have e := b.total_div g
  have y := b.valid g
  rw [total, div_add _ (g.source y) (y.seam.add y.pit),
    div_add _ y.seam y.pit, b.pit_div g, b.core_div g, add_zero, zero_add] at e
  refine ⟨b.cold, ⟨y, e, b.pit_div g⟩, b.cold.lam, b.edit, b.field_eq g, ?_, (b.stable g).2⟩
  exact fun _ hx => add_eq_left.mpr (not_ne_iff.mp fun h => hx (b.support g h))

end Applied
end Refit

/-! ### Engine -/

end Deck
end

namespace Deck

open ZoomCalc Ell J.Anchor

variable [Request] [Design] [Forecast]

class Engine [KRespond] [Respond] [Oracle] : Prop where
  run [Block] [Forecast.Ready] {ι : Type} [Finite ι]
      {d : Deck ι} :
    d.Qualified → d.Routes → ∃ X Y, d.Bridged X Y

theorem engine [KRespond] [Respond] [Oracle] [Laws] [AxK.Theory] [KerrK.Theory]
    [EE.Theory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
    [LightTheory] [LightToolsTheory] [GaugeTheory] [BoxTheory] [Heat] [CRToolsTheory]
    [Screw.Theory] [KTransportTheory] :
    Engine where
  run g r :=
    g.bridge (g.power g.tracking r g.fuel (fun c e =>
      let ⟨_, b⟩ := Refit.Ready.applied g ⟨c, e⟩
      ⟨_, b.pair g⟩))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Deck.engine

end Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
