module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitBorder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The normal comparison

For the handoff at the optical band: prices for a cylinder jet (normal
derivatives), use of the legacy normalization there, and in particular
the broad free jet offer of `BorderTheory`.

Price compares **values**, width pays to differentiate, and to compare
jets at a label we only have to offer those credentials in the *single
normal slice*. In particular we do not use a width assumption allowing
a whole arc motion through the aperture set just to get the jet
comparison; that other width (`Wave.Scan`) is still key to the
fresh-strip solve.

In evaluating the legacy defect, time is the legacy clock: the
reference plate in the first year has an offset, a passive angle. The
*pure stationary* comparison in that year uses its own legacy,
independent of time, so for taking its jet we can pin its clock to
plate time (we use the zero-angle label).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KSolve ZoomCalc.KGrow KArith
open ZoomCalc G Harbor Set
open ZoomCalc.Cart (size)
open scoped FastAdd CourseInstances
open Filter

section
variable [Zoom]

namespace Slice

def u : NK := (1, 0)
def p : NK := (0, 1)

theorem u_price : Price 0 u := Price.one.pair .zero
theorem p_price : Price 0 p := Price.zero.pair .one

def slope (f : NK → K) (n : NK) : NK := (difZ f n u, difZ f n p)

def jet (f : NK → K) : K × NK := (f 0, slope f 0)

def rows (x y : NK) : NM := ((x.1, y.1), (x.2, y.2))

def hess (f : NK → K) : NM := rows (difZ (slope f) 0 u) (difZ (slope f) 0 p)

def cut (x : Label K) (g : Graph) (n : NK) := g (x, n)

theorem rows_price {x y z w : NK} {e : ℝ} (hu : Price e (x-z)) (hp : Price e (y-w)) :
    Price e (rows x y - rows z w) :=
  (hu.fst.pair hp.fst).pair (hu.snd.pair hp.snd)

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem dif_cut {f : NK → B} {g : Cylinder K → B} {x : Label K} (e : ∀ n, f n = g (x, n))
    (n v : NK) : difZ f n v = difZ g (x, n) (0, v) := by
  refine difZ_congr_line (.of_forall fun t => ?_)
  change f _ = g (x+t • (0 : Label K), n+t • v)
  rw [e, smul_zero, add_zero]

end

theorem slope_cut (x : Label K) (g : Graph) (n : NK) :
    slope (Slice.cut x g) n = g.slope (x, n) := by
  have d := dif_cut (f := cut x g) (g := g) (x := x) (fun _ => rfl) n
  exact Prod.ext (d u) (d p)

theorem jet_cut (x : Label K) (g : Graph) : jet (cut x g) = g.jet x :=
  Prod.ext rfl (slope_cut x g _)

theorem hess_cut (x : Label K) (g : Graph) : hess (cut x g) = g.hess x := by
  have d := dif_cut (slope_cut x g) 0
  rw [hess, d, d]
  rfl

variable {f g : NK → K} {r e : ℝ}

theorem slope_congr {n : NK} (h : f =ᶠ[nhdsZ n] g) :
    slope f n = slope g n :=
  Prod.ext (difZ_congr h u) (difZ_congr h p)

theorem jet_congr (h : f =ᶠ[nhdsZ 0] g) :
    jet f = jet g :=
  Prod.ext (eq_of_eventuallyEq_nhdsZ h) (slope_congr h)

theorem shift [ArcTheory] (hf : HolAt f 0) (k : K) (e : g =ᶠ[nhdsZ 0] fun n => f n + k) :
    jet g = ((jet f).1+k, (jet f).2) ∧ hess g = hess f := by
  have s : slope g =ᶠ[nhdsZ 0] slope f := by
    filter_upwards [hf.eventually, eventually_eventually_nhdsZ e] with n hn en
    refine (slope_congr (g := fun n => f n+k) en).trans ?_
    have d (v) : difZ (fun n => f n+k) n v = difZ f n v := by
      rw [hn.difZ_add (.const k), difZ_const, add_zero]
    exact Prod.ext (d _) (d _)
  exact ⟨Prod.ext (eq_of_eventuallyEq_nhdsZ e) (eq_of_eventuallyEq_nhdsZ s),
    by rw [hess, hess, difZ_congr s, difZ_congr s]⟩

theorem cut_hol {g : Graph} {x : Label K} (h : Hol g (disc r (x, 0))) :
    Hol (cut x g) (disc r 0) :=
  fun _ a m => h ((Arc.const x).pair a) (fun _ ht =>
    (mem_disc.mp mem_disc_self).pair (mem_disc.mp (m ht)))

structure Within {B : Type} [Sub B] [Prices B] [Arcs B]
    (r e : ℝ) (f g : NK → B) : Prop where
  hol : Hol f (disc r 0)
  other : Hol g (disc r 0)
  near : ∀ n ∈ disc r 0, Price e (f n - g n)

namespace Within
variable [ArcTheory]

theorem dif {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f g : NK → B} (h : Within r e f g) {v : NK} (hv : Price 0 v) :
    Within r (e-r) (fun n => difZ f n v) (fun n => difZ g n v) where
  hol := h.hol.hol_difZ_const (.disc ..) v
  other := h.other.hol_difZ_const (.disc ..) v
  near n hn := by
    have k := (h.hol.sub h.other).price_difZ_disc h.near hn hv
    rwa [add_zero, (h.hol.at_disc hn).difZ_sub (h.other.at_disc hn)] at k

theorem slope (h : Within r e f g) :
    Within r (e-r) (slope f) (slope g) := by
  have u := h.dif u_price
  have p := h.dif p_price
  exact ⟨u.hol.pair p.hol, u.other.pair p.other,
    fun n hn => (u.near n hn).pair (p.near n hn)⟩

theorem jet_price (h : Within r e f g) (hr : 0 ≤ r) : Price (e-r) (jet f - jet g) :=
  ((h.near _ mem_disc_self).mono (sub_le_self _ hr)).pair (h.slope.near _ mem_disc_self)

theorem hess_price (h : Within r e f g) : Price (e-r-r) (hess f - hess g) :=
  rows_price ((h.slope.dif u_price).near _ mem_disc_self)
    ((h.slope.dif p_price).near _ mem_disc_self)

end Within

/-! The legacy defect. -/

section
variable {U : NK → TS K}

/-- Radial-normal lines at unit action. -/
def Radial (U : NK → TS K) : Prop :=
  ∀ (n : NK) (t : K) (v : NK), U (n+t • v) = U n + t • normal v.1 v.2

variable {f : TS K → K}

theorem dif_radial (h : Radial U) (f : TS K → K) (n v : NK) :
    difZ (fun n => f (U n)) n v = difZ f (U n) (normal v.1 v.2) :=
  difZ_congr_line (.of_forall fun t => congrArg f (h n t v))

def second (f : TS K → K) (z : TS K) (v w : NK) : K :=
  difZ (fun y => difZ f y (normal v.1 v.2)) z (normal w.1 w.2)

theorem second_radial (h : Radial U) (f : TS K → K) (n v w : NK) :
    difZ (fun i => difZ (fun j => f (U j)) i v) n w = second f (U n) v w := by
  rw [show (fun i => difZ (fun j => f (U j)) i v) =
          fun i => difZ f (U i) (normal v.1 v.2) from funext (fun i => dif_radial h f i v)]
  exact dif_radial h (fun y => difZ f y (normal v.1 v.2)) ..

variable [ArcTheory]

theorem dif_slope (h : Radial U) (g : Hol (fun n => f (U n)) (disc r 0)) (w : NK) :
    difZ (slope (fun n => f (U n))) 0 w = (second f (U 0) u w, second f (U 0) p w) := by
  have b (v) := (g.hol_difZ_const (.disc ..) v).at_disc mem_disc_self
  unfold slope
  rw [(b u).difZ_pair (b p), second_radial h, second_radial h]

/-- Packing the reference slice. The gradient vanishes and the
Hessian is close to the diagonal form. -/
structure Seed (r : ℝ) (η : K) (f : NK → K) : Prop where
  hol : Hol f (disc r 0)
  jet : jet f = (0, 0)
  hess : Small η (hess f - NM.diag)

variable [Request] [Design] [Block] [GenericTheory]

theorem seed {q : Port} {b : Lens K} {g : Pot} {c : K}
    (C : b.Charted q g c) (h : Radial U) (mem : U 0 ∈ q.tube)
    (edge : c ≤ (U 0).c) (foot : (U 0).foot = U 0) (act : (U 0).I = 1)
    (reg : Hol (fun n => b.defect g (U n)) (disc r 0)) :
    Seed r (q.pow (s 258)) (fun n => b.defect g (U n)) where
  hol := reg
  jet := by
    obtain ⟨z, d⟩ := C.jet _ mem edge foot
    unfold jet slope
    rw [dif_radial h, dif_radial h, d, d]
    exact Prod.ext z rfl
  hess := by
    have k (v w : NK) (x : K) (hv : Small 1 v) (hw : Small 1 w)
        (e : -(1 : K)*v.1*w.1/3 + 3*v.2*w.2/1 = x) :
        Small (q.pow (s 258)) (second (b.defect g) (U 0) v w - weight*x) := by
      have n := C.normal_hessian _ mem edge foot _ _ _ _
        hv.fst.abs hv.snd.abs hw.fst.abs hw.snd.abs
      rw [act, e] at n
      exact .k n
    have one := Small.k (show |(1 : K)| ≤ 1 from by rw [abs_one])
    have zero := Small.zero (A := K) 1 zero_le_one
    have U : Small 1 u := one.pair zero
    have P : Small 1 p := zero.pair one
    rw [hess, dif_slope h reg, dif_slope h reg]
    exact ((k u u (-1/3) U U (by simp [u])).pair
        (k u p 0 U P (by simp [u, p]))).pair
      ((k p u 0 P U (by simp [u, p])).pair
        (k p p 3 P P (by simp [p])))

end

theorem seed_shift [ArcTheory] {η : K} (h : Seed r η f) (k : K) :
    jet (fun n => f n + k) = (k, 0) ∧ hess (fun n => f n + k) = hess f := by
  have w := shift (h.hol.at_disc mem_disc_self) k (EventuallyEq.refl _ _)
  rw [h.jet] at w
  exact ⟨w.1.trans (Prod.ext (zero_add k) rfl), w.2⟩

end Slice

namespace Wave
open Slice

theorem normal_pair {r : ℝ} {n : NK} (hn : n ∈ disc r 0) (x : Label K) :
    ((x, n):Cylinder K) ∈ disc r (x, 0) :=
  (mem_disc.mp mem_disc_self).pair (mem_disc.mp hn)

variable [Request] [Design] [Forecast] [Block] [Bell]

theorem train_radial (a : Wave) (x : Label K) :
    Slice.Radial (fun n => a.train (x, n)) := by
  intro n t v
  have k (z : K) : z = z + t * 0 := by rw [mul_zero, add_zero]
  refine TS.same (k _) (k _) (add_assoc _ _ _).symm (k _) (k _) ?_ (k _)
  change 1 * (n.2 + t*v.2) = 1 * n.2 + t*v.2
  rw [one_mul, one_mul]

variable [AlmanacTables] [Morn] [Shed] [Legacy]
variable [GenericTheory] {a : Wave} {x : Label K}

theorem Valid.anchor_tube (h : a.Valid) (hx : x ∈ slab a.core) : (x, (0 : NK)) ∈ a.tube :=
  h.mem_tube hx (Small.zero _ (h.dp 520).pos.le)

/-- Radius used to compare normal slices. -/
abbrev feeJet (a : Wave) := a.w 10

omit [GenericTheory] in
theorem Valid.feeJet_mist (h : a.Valid) : a.mist ≤ a.feeJet := by
  eprice [h.ladder]

theorem Valid.slice_tube (h : a.Valid) (hx : x ∈ slab a.core) {n : NK}
    (hn : n ∈ disc a.feeJet 0) : (x, n) ∈ a.tube :=
  tube_near (h.anchor_tube hx) (disc_anti h.feeJet_mist (normal_pair hn x))

def lampRoot (a : Wave) (x : Label K) (b : Lens K) (g : Pot) (n : NK) :=
  let u := a.train (x, n)
  OpticK.root (g (ktx u.1 (b.x u))) (b.mom u)

def echo (a : Wave) (x : Label K) (b : Lens K) (g : Pot) (n : NK) :=
  b.defect g (a.train (x, n))

omit [GenericTheory] [Morn] [Shed] in
theorem Window.echo (w : a.Window) {n : NK} (hz : (x, n) ∈ a.tube)
    (b : Lens K) (g : Pot) :
    a.echo x b g n = a.lampRoot x b g n - b.sigma (a.train (x, n)) - a.note b x := by
  rw [Wave.echo, Lens.defect, Lens.ham, w.c _ hz, w.I _ hz, one_mul]
  rfl

variable [WindowTheory]

theorem Valid.echo_seed [TrackTheory] [ArcTheory] (h : a.Valid) (hx : x ∈ slab a.core)
    {b : Lens K} {g : Pot} {c : K} (o : a.Opening b) (C : b.Charted a.p g c)
    (high : c ≤ x.c)
    (r : Hol (a.lampRoot x b g) (disc a.feeJet 0)) :
    Seed a.feeJet (a.d 258) (a.echo x b g) := by
  have w := WindowTheory.glass _ h
  have hz := h.anchor_tube hx
  refine Slice.seed C (a.train_radial x) (w.lies _ hz)
    (by rw [w.c _ hz]; exact high) (w.foot x) (w.I _ hz) ?_
  have s : Hol (fun n => b.sigma (a.train (x, n))) (disc a.feeJet 0) :=
    fun _ A m => (o.hol_train_base hz ((Arc.const x).pair A)
      (fun _ ht => disc_anti h.feeJet_mist (normal_pair (m ht) x))).fst
  exact ((r.sub s).sub (.const (a.note b x))).congr
    (fun _ hn => (w.echo (h.slice_tube hx hn) b g).symm)

end Wave
end

/-! The graph offer is straightforward once the window is open. -/

namespace Wave
open Slice

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy] [WindowTheory]

section
variable [Zoom] {a : Wave} {H : Plate.Family K}

namespace Valid
variable (h : a.Valid)
include h

theorem window : a.Window := WindowTheory.glass _ h

theorem point_band {z} (hz : z ∈ a.tube) : a.point z ∈ Plate.band :=
  (h.window.scene _ hz).here.band

theorem hol_graph {r : ℝ} (hr : r ∈ Icc a.mist (a.w 400))
    (j : Plate.Joint r H) {z} (hz : z ∈ a.tube) :
    Hol (a.graph H) (disc r z) := by
  have g := h.window
  intro x A m
  have n := m.mono_right (disc_anti hr.1)
  have f := Paid.hol g.point a.buffer_tube hz A n
  have e : MapsTo (fun t => ((x t).1.v, a.point (x t))) delta (disc r (z.1.v, a.point z)) :=
    fun _ ht => ((mem_disc.mp (m ht)).fst.snd.fst).pair
      (mem_disc.mp (g.disc_point _ hz _ hr (m ht)))
  have b := j.hol (z.1.v, a.point z) (h.point_band hz) (A.fst.snd.fst.pair f) e
  exact b.sub (Paid.hol g.sigma a.buffer_tube hz A n)

theorem hol_backing (b : a.Backing H) {z} (hz : z ∈ a.tube) :
    Hol (a.graph H) (disc a.feeJet z) :=
  h.hol_graph ⟨h.feeJet_mist, by eprice [a.y.pos]⟩ (b.joint.mono (by eprice [a.y.pos])) hz

variable [GenericTheory]

theorem price_sigma {z} (hz : z ∈ a.tube) : Price 0 (a.sigma z) := by
  have k : Small (a.d 370) (a.p.lens.shift (a.train z)) := h.optic.worthy.close _ (h.window.lies _ hz)
  have e : |a.sigma z - 0| ≤ a.d 370 := k.fst.abs
  rw [sub_zero] at e
  exact bounded_price (e.trans (by karith [h.steps.shift, h.steps.tiny]))

theorem offered (b : a.Backing H) : a.Offered (a.graph H) where
  paid := by
    have l := b.joint.lifts.comp (.pair (.fst (.snd (.fst .id))) h.window.point.lifts)
      (fun _ hz => h.point_band hz)
    exact Paid.mk (l.sub h.window.sigma.lifts) (fun _ => h.hol_backing b)
  price _ hz :=
    ((b.joint.paid _ _ (h.point_band hz)).mono (by eprice [a.y.pos])).sub
      ((h.price_sigma hz).mono (by eprice [a.y.pos]))
  loop z hz k hk := by
    obtain ⟨r, s⟩ := h.window.loop _ hz _ hk
    have p : a.point (z.1+k, z.2) = Plate.shift k.t (a.point z) :=
      r.straight (FullTurn.sub hk.ψ hk.θ)
    change H (z.1.v+k.v) _ - a.sigma _ = H z.1.v (a.point z) - a.sigma z
    rw [p, b.round _ _ hk.round _ (Plate.ne_zero_of_mem_band (h.point_band hz)), s]

/-! Normal comparison against a legacy seed, on a core label. -/

variable [ArcTheory] {x : Label K}

theorem relative {f : NK → K} (b : a.Backing H) (hx : x ∈ slab a.core)
    (s : Seed a.feeJet (a.d 258) f) {e : ℝ}
    (m : ∀ n ∈ disc a.feeJet 0, Price e (a.graph H (x, n) - (f n + a.tune x))) :
    Price (e - a.feeJet) ((a.graph H).jet x - (a.tune x, 0)) ∧
    Price (e - a.feeJet - a.feeJet) ((a.graph H).hess x - Slice.hess f) := by
  have g : Within a.feeJet e (Slice.cut x (a.graph H)) (fun n => f n + a.tune x) :=
    ⟨cut_hol (h.hol_backing b (h.anchor_tube hx)), s.hol.add (.const _), m⟩
  obtain ⟨j, k⟩ := seed_shift s (a.tune x)
  rw [← jet_cut, ← hess_cut, ← j, ← k]
  exact ⟨g.jet_price (by eprice [a.y.pos]), g.hess_price⟩

theorem compare {f : NK → K} (b : a.Backing H) (hx : x ∈ slab a.core)
    (s : Seed a.feeJet (a.d 258) f)
    (m : ∀ n ∈ disc a.feeJet 0,
      Price (a.y.x * c 134.85) (a.graph H (x, n) - (f n + a.tune x))) :
    a.Free (a.graph H) x := by
  obtain ⟨j, k⟩ := h.relative b hx s m
  refine ⟨j.mono (by eprice [a.y.pos]), ?_⟩
  have g := Cart.high_size.mpr (k.high (q := 0) (by eprice [a.y.pos]))
  have d : Small 1e-14 ((a.graph H).hess x - Slice.hess f) := by unfold Small; kgrow [g]
  have r := d.add s.hess
  rw [sub_add_sub_cancel] at r
  exact r.mono (by rw [h.d_eq]; ksolve (dial := h.small) [])

end Valid
end

end Wave

theorem joint_price [Zoom] [ArcTheory] {r e : ℝ} {H : Plate.Family K} (j : Plate.Joint r H)
    (v : K) {z y : Plate.Pt K} (hz : z ∈ Plate.band)
    (m : Price e (y-z)) (hr : r < e) :
    Price (-r + e - r) (H v y - H v z) := by
  have m : Price e ((v, y) - (v, z)) :=
    (show Price _ (v-v) by rw [sub_self]; exact Price.zero).pair m
  have k := (j.hol (v, z) hz).price_sub_disc
    (fun _ hz' => j.paid _ _
      (Plate.disc_subset_band hz j.nonneg (mem_disc.mp hz').snd)) (m.high hr) mem_disc_self m
  exact k

namespace Wave
open Slice

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy]

/-! The first year: comparison with the broad stationary legacy. -/

variable {a : Wave} {H : Plate.Family K}

omit [Morn] [Shed] [AlmanacTables] in
theorem pale_pin (w : a.WindowDay) {x : Label K} {n : NK} (hz : (x, n) ∈ a.tube) :
    a.lampRoot (x.atV 0) Legacy.static Legacy.clear n = pale (a.staticPolar (x, n)).pt ∧
    a.staticSigma (x.atV 0, n) = a.staticSigma (x, n) := by
  let h : Label K := (0, -x.v, (0, 0), 0)
  have e : x + h = x.atV 0 :=
    Prod.ext (add_zero _) (Prod.ext (add_neg_cancel _) (add_zero _))
  obtain ⟨p, s⟩ := w.sends _ hz h rfl rfl
  have q : a.staticPolar (x+h, n) = Lens.send (a.staticPolar (x, n)) 0 0 := p.polar
  change a.staticSigma (x+h, n) = _ at s
  rw [send_zero] at q
  rw [e] at q s
  refine ⟨?_, s⟩
  let z := a.train (x.atV 0, n)
  have t : z.1 = x.t := by
    change x.t + a.shift 0 = _
    rw [a.shift_zero, add_zero]
  rw [← q]
  change OpticK.root (Legacy.clear (ktx z.1 (Legacy.static.x z))) _ = _
  rw [t]
  rfl

namespace Valid

variable [Legacy.Begin] {x : Label K}
variable (h : a.Valid)
include h

theorem pale_note (hp : a.p = standard) (hx : x ∈ slab a.core) :
    Price (0.69 * s 800) (a.tune x - a.note Legacy.static (x.atV 0)) := by
  have m (t) : (t, x.c) ∈ standard.freqDom := by
    obtain ⟨l, u⟩ := h.core_mem hx
    change x.c ∈ Icc _ _
    exact ⟨le_trans (by karith) l, u.trans (by karith [sq_nonneg standard.gap])⟩
  obtain ⟨e, b⟩ := Legacy.Begin.freq _ (m (a.clock x))
  have f := (Legacy.Begin.freq _ (m (a.clock (x.atV 0)))).1
  change Price _ (a.p.lens.freq (a.clock x, x.c) - Legacy.static.freq (a.clock (x.atV 0), x.c))
  rw [hp, f, ← e]
  exact b

omit [Legacy.Begin] in
theorem pale_fee (hy : a.y.age = 0) :
    a.w 0 < 0.69 * s 800 ∧
    a.y.x * c 134.85 ≤ 0.69 * s 800 ∧
    a.y.x * c 134.85 ≤ -(a.w 0) + 0.69 * s 800 - a.w 0 := by
  unfold w
  rw [h.x_first hy]
  eprice []

variable [GenericTheory] [ArcTheory] [IntegrationTheory] [TrackTheory] [WindowTheory]

/-- Startup comparison: `BorderTheory.free`. -/
theorem free_day (hy : a.y.age = 0) (hp : a.p = standard) (b : a.Backing H)
    (cmp : ∀ z ∈ a.tube, Price (a.y.x * c 134.85)
      (H z.1.v (a.staticPoint z) - pale (a.staticPolar z).pt))
    (hol : ∀ z ∈ a.tube, Hol pale (disc (a.w 1) (a.staticPolar z).pt))
    (x) (hx : x ∈ slab a.core) :
    a.Free (a.graph H) x := by
  have w := WindowTheory.day a h hy hp
  have o := h.openingDay hp
  have hz := h.anchor_tube hx
  have hx' : x.atV 0 ∈ slab a.core := hx
  have hm := h.feeJet_mist
  have r : Hol (a.lampRoot (x.atV 0) Legacy.static Legacy.clear) (disc a.feeJet 0) := by
    intro f hf m
    have mn : MapsTo (fun t => (x, f t)) delta (disc a.feeJet (x, (0 : NK))) :=
      fun _ ht => normal_pair (m ht) x
    have arc := o.hol_surface hz ((Arc.const x).pair hf) (mn.mono_right (disc_anti hm))
    have near := Layout.pt_disc.comp ((o.near_surface hz
      ⟨hm, by eprice [a.y.pos]⟩).comp mn)
    have g := hol _ hz (Layout.pt_arc arc)
      (near.mono_right (disc_anti (by eprice [a.y.pos])))
    exact g.congr (fun _ ht => (pale_pin w (h.slice_tube hx (m ht))).1.symm)

  have C : Legacy.static.Charted a.p Legacy.clear 0.08 := by
    rw [hp]; exact Legacy.Begin.charted
  have l : 0.08 ≤ x.c := le_trans (by karith) (h.core_mem hx).1
  refine h.compare b hx (h.echo_seed hx' o C l r) ?_
  obtain ⟨u, v, d⟩ := h.pale_fee hy
  intro n hn
  have hy := h.slice_tube hx hn
  obtain ⟨pin, stat⟩ := pale_pin w hy
  have p := joint_price b.joint x.v (w.scene _ hy).here.band (w.point _ hy) u
  have k := (((p.mono d).sub_trans (cmp _ hy)).sub ((w.sigma _ hy).mono v)).sub
    ((h.pale_note hp hx).mono v)
  rw [h.window.echo (h.slice_tube hx' hn), pin]
  change Price _ (H x.v _ - a.sigma (x, n) -
    (_ - a.staticSigma (x.atV 0, n) - _ + _))
  rw [stat, show ∀ p q r s t u : K, p-q-(r-s-t+u)=p-r-(q-s)-(u-t) from by intros; karith]
  exact k

end Valid
end Wave

/-!
## Looking through the opening at the high end

The cylinder band overlaps the cap. At a renewal, the cap of
the *incoming* graph is still certified to high price: both
the new and the incoming reference energies may be compared
at corresponding footprints. On this region `Clear` gives exact
values for the new one. This is in full phase space, not just slices.
-/

variable [Zoom]

theorem incline_le {z : TS K} (h : |z.2.1 2| < K.pi/2) (hi : 0 < z.I) : z.c ≤ 1 := by
  have p := TS.lat_cos_pos h
  have g : |z.2.2 0 / K.cos (z.2.1 2)| ≤ z.I := by
    rw [← sq_le_sq₀ (abs_nonneg _) hi.le, sq_abs, z.I_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [abs_div, abs_of_pos p, div_le_iff₀ p] at g
  rw [TS.c, div_le_iff₀ hi, one_mul]
  exact (neg_le_abs _).trans (g.trans (mul_le_of_le_one_right hi.le
    ((le_abs_self _).trans (K.abs_cos_le_one _))))

namespace Wave
open Slice

variable [Request] [Design] [Forecast] [Block]

variable {a : Wave} {j : Hall K} {c : K} {z : Plate.Pt K}

theorem Frame.cone (f : a.Frame j) (k : a.Localized c z) : j.Cone j.aperture z.1 z.2 :=
  let w := k.cone j f.s
  ⟨w.1, w.2.trans f.eta⟩

theorem Frame.tier (f : a.Frame j) (k : a.Localized c z)
    {r : K} (l : 0.091 + a.d 254 / 2 ≤ c) (u : c + a.d 254 / 2 ≤ r) :
    Tier j r z := by
  have h := abs_le.mp (k.radius j f.s)
  exact ⟨k.band, f.cone k, by karith [h, l], by karith [h, u]⟩

theorem Frame.test (f : a.Frame j) (q : KV 4) (p : KV 3)
    (k : a.Localized c z) (b : ExactPrice 0 p)
    (e : Vane.worldPt a.p q p = z) : Vane.Test a.p j q p :=
  ⟨b, by rw [e]; exact f.cone k⟩

structure PeakRay (a : Wave) (z : TS K) : Prop where
  dock : a.Dock z
  c : 0.2401 ≤ z.c
  near : High (a.w 1) (z.2.1 1 - 3, z.2.2 1)

variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

/-- Polar form of the outside shelter. -/
def sun (a : Wave) := chart AxK.polar a.p.shed

/-- Pure energy seen through the legacy lens (already at legacy time). -/
def pureSun (a : Wave) (u : TS K) :=
  OpticK.root (a.sun (ktx u.1 (a.p.lens.x u))) (a.p.lens.mom u)

namespace Valid
variable (h : a.Valid)
include h

theorem full_sky (v : K) (u : TS K) {t : K} (e : u.1 = t + a.shift v) :
    Vane.full a.p (a.sky v u) = ktx t (a.p.lens.x u) := by
  have s := h.ps.pos
  unfold Vane.full
  refine funext (Layout.four ?_ rfl ?_ rfl)
  · change u.1 - a.shift v = t
    rw [e, add_sub_cancel_right]
  · rw [Function.update_self]
    change 3 + a.p.s * ((_ - 3) / a.p.s) = a.p.lens.x u 1
    rw [mul_div_cancel₀ _ s.ne', add_sub_cancel]

theorem energy_sky (v : K) (u : TS K) :
    Vane.energy a.p a.y v (a.sky v u) (a.p.lens.mom u) = a.pureSun u := by
  have e : Vane.phase a.y v / a.p.slow = a.shift v := by
    rw [Vane.phase, shift]
    split
    · rfl
    rw [zero_div]
  rw [Vane.energy, h.full_sky _ _ (sub_add_cancel u.1 (a.shift v)).symm, Vane.sun, e]
  have g : AxK.shiftT (a.shift v) (ktx (u.1-a.shift v) (a.p.lens.x u)) =
      ktx u.1 (a.p.lens.x u) :=
    funext (Layout.four (sub_add_cancel ..) rfl rfl rfl)
  rw [g]
  rfl

theorem world_sky (v : K) (u : TS K) {t : K} (e : u.1 = t + a.shift v) :
    Vane.worldPt a.p (a.sky v u) (a.p.lens.mom u) = (project a.p.lens t u).cart := by
  rw [Vane.worldPt, h.full_sky _ _ e]
  rfl

theorem signal_small : a.d 254 ≤ 1e-20 := by
  rw [h.d_eq]
  ksolve (dial := h.small) []

theorem edge_covered {c : K} (d : a.D c ≤ 53.2 * a.δ) :
    a.p.edge ≤ c := by
  have u : a.δ ≤ a.d 272 := by
    kgrow [h.δ.price, (h.dp 272).pos, (h.dp 272).low, h.ladder.2.2.1]
  have r : a.d 292 + 53.2 * a.d 272 ≤ a.d 270 := by
    rw [h.d_eq, h.d_eq, h.d_eq]
    ksolve (dial := h.small) []
  change 0.24 - a.d 270 ≤ c
  unfold D at d
  karith [d, u, r, abs_le.mp h.peak]

theorem inside_memorial {z : TS K} (m : z ∈ memorialBand a.p) (ft : z.foot = z) :
    a.Inside z := by
  obtain ⟨⟨l, u⟩, y, c, _⟩ := m
  have k := incline_le (by karith [y, TS.pi_bounds.1])
    (lt_of_lt_of_le (by karith) l)
  refine ⟨crown_of ⟨by karith [l], by karith [u]⟩ (by karith [y]) ⟨by karith [c],
    by karith [k]⟩, ⟨by karith [l], by karith [u]⟩, by karith [c], ?_⟩
  rw [← ft]
  have g : |(0 : K)| ≤ a.depth / 2 := by
    rw [abs_zero]
    exact div_nonneg h.steps.deep.le (by karith)
  exact ⟨show |(3 : K)-3| ≤ _ by rwa [sub_self], g⟩

theorem peak_memorial [GenericTheory]
    {z : TS K} (k : a.Inside z) (c : 0.2407 ≤ z.c)
    (ft : z.foot = z) {y : TS K} (hy : y ∈ disc a.feeJet z) :
    a.PeakRay y := by
  have d := disc_anti h.feeJet_mist hy
  refine ⟨h.steps.near k d, ?_, ?_⟩
  · have s := k.dock.pitch.slide (Small.disc d).tilt h.steps.fine_abs
    karith [abs_le.mp s.c, h.steps.fine_abs, c]
  · rw [← ft] at hy
    have e := (mem_disc.mp hy).snd
    have f : High a.feeJet (y.2.2 1 - 0) := e.snd.apply 1
    rw [sub_zero] at f
    exact ((e.fst.apply 1).pair f).mono (by eprice [a.y.pos])

theorem cap_D {c : K} (g : 0.2401 ≤ c) :
    a.D c ≤ 53.2 * a.δ ∧ a.D c ≤ -(0.0001 * a.δ) := by
  have p := h.peak_mem.2
  unfold D
  exact ⟨by karith [g, p, h.δ.pos], by karith [g, p, h.δ_small]⟩

theorem cap_needed {b : Vane} {m : a.Move} (vista : a.Vista b m)
    {y : TS K} (p : a.PeakRay y) (v : K) :
    b.Needed 0 v (a.sky v y) :=
  (vista.fresh v y (h.steps.lies p.dock)
    ⟨le_trans (by karith) p.c, p.dock.crown.c_le.trans (by karith)⟩
    p.near (.inr p.c) (h.cap_D p.c).1).2.2 (h.cap_D p.c).2

end Valid

def capMap (a : Wave) (u : TS K) := (lensPoint a.p.lens u).cart

def capRead (a : Wave) (H : Plate.Family K) (u : TS K) :=
  H 0 (a.capMap u)

/-- `lensError` at the passive-zero field. -/
def capError (a : Wave) (H : Plate.Family K) (u : TS K) :=
  a.capRead H u - a.p.lens.sigma u - a.p.lens.ham u

namespace Valid
variable {H : Plate.Family K} {z : TS K} (h : a.Valid)
include h

section
variable [GenericTheory]

theorem lens_picture (d : a.Dock z) : a.Picture z.c z.I (lensPoint a.p.lens z) :=
  h.steps.picture h.optic.worthy d _ mem_disc_self

variable [CartTheory] [AxK.Theory]

theorem cap_loc (d : a.Dock z) : a.Localized z.c (a.capMap z) :=
  (h.lens_picture d).localized h.steps

theorem cap_tier (fr : a.Frame j) (p : a.PeakRay z) :
    Tier j 1.3 (a.capMap z) :=
  fr.tier (h.cap_loc p.dock) (by karith [p.c, h.signal_small])
    (by karith [p.dock.crown.c_le, h.signal_small])

theorem cap_pure [Lamp] {b : Vane} {m : a.Move}
    (fr : a.Frame j) (clear : b.Clear a.p a.y a.z j H) (vista : a.Vista b m)
    (p : a.PeakRay z) :
    a.capError H z = a.p.lens.defect a.sun z := by
  have w : Vane.worldPt a.p (a.sky 0 z) (a.p.lens.mom z) = a.capMap z :=
    h.world_sky _ _ (t := z.1) (by rw [a.shift_zero, add_zero])
  have g := clear.pure _ _ _ (h.cap_needed vista p 0)
    (fr.test _ (a.p.lens.mom z) (h.cap_loc p.dock) ((h.lens_picture p.dock).band h.steps) w)
  rw [capError, capRead, ← w, g, h.energy_sky]
  rfl
end

end Valid

omit [Morn] [Shed] [AlmanacTables] in
theorem lensPoint_eq (a : Wave) : lensPoint a.p.lens = a.turnLens a.p.lens 0 := by
  funext z
  rw [turnLens, offset, a.shift_zero, send_zero]
  rfl

namespace Valid
variable {H : Plate.Family K} {z : TS K} (h : a.Valid)
include h

theorem ham_hol [ArcTheory] [ElemTheory] (k : a.Dock z) : HolAt a.p.lens.ham z := by
  have m : (z.1, z.c) ∈ a.p.freqDom :=
    ⟨le_trans (by karith) k.incl, k.crown.c_le.trans (by karith [sq_nonneg a.p.gap])⟩
  have r : HolAt a.p.lens.freq (z.1, z.c) := by
    refine ⟨a.p.fee z.c, ?_⟩
    intro x A M
    have g := h.optic.worthy.freq_hol _ m (A.pair (.const 0))
      (fun _ ht => ⟨M ht, mem_disc_self⟩)
    simpa only [zero_div, add_zero] using g
  have r := HolAt.comp (f := fun u : TS K => (u.1, u.c)) r
    (.pair (by exact HolAt.fst .id) k.crown.holAt_c)
  exact k.crown.holAt_I.mul r

variable [GenericTheory]

theorem base_cap_hol (k : a.Dock z) : Hol a.p.lens.base (disc a.feeJet z) :=
  (Refraction.hol_base h.optic.worthy (h.steps.lies k)).mono
    (disc_anti ((h.opening.fee _).trans h.feeJet_mist))

variable [ArcTheory] [IntegrationTheory] [CartTheory] [CartMore]

theorem capRead_hol (k : a.Inside z) (b : a.Backing H) :
    Hol (a.capRead H) (disc a.feeJet z) := by
  have sail := (h.lens_picture k.dock).sail h.steps
  intro f A m
  have L : Arc (fun t => lensPoint a.p.lens (f t)) :=
    A.fst.pair (h.base_cap_hol k.dock A m).snd
  have g : MapsTo (fun t => lensPoint a.p.lens (f t)) delta
      (disc a.feeJet (lensPoint a.p.lens z)) := by
    rw [a.lensPoint_eq]
    exact fun _ ht => h.opening.near k ⟨h.feeJet_mist, by eprice [a.y.pos]⟩ _ _ (m ht)
  have r : 0 ≤ a.feeJet := h.steps.mist.trans h.feeJet_mist
  have cart := sail.hol L (g.mono_right (disc_anti r))
  have n := (sail.near r).comp g
  have p := (b.joint.mono (show a.w 0 ≤ a.feeJet by eprice [a.y.pos])).hol
    (0, a.capMap z) sail.here ((Arc.const 0).pair cart)
    (fun _ ht => (mem_disc.mp mem_disc_self).pair (mem_disc.mp (n ht)))
  exact p

variable [ElemTheory]

theorem capError_hol (k : a.Inside z) (b : a.Backing H) :
    HolAt (a.capError H) z :=
  (((h.capRead_hol k b).at_disc mem_disc_self).sub
    ((h.base_cap_hol k.dock).at_disc mem_disc_self).fst).sub (h.ham_hol k.dock)

variable [AxK.Theory] [Lamp]

theorem capJet {b : Vane} {m : a.Move}
    (fr : a.Frame j) (back : a.Backing H)
    (clear : b.Clear a.p a.y a.z j H) (vista : a.Vista b m)
    (P : Plate K) (H₀ : Plate.Family K) (hp : P.H = H₀ 0)
    (back₀ : a.Backing H₀) (gain : Gain j a.y H H₀) :
    a.capJet P := by
  intro z hz c ft v hv
  have k := h.inside_memorial hz ft
  have peak {y} (hy : y ∈ disc a.feeJet z) := h.peak_memorial k c ft hy
  have exactJet : difZ (a.capError H) z v = 0 := by
    have g : a.capError H =ᶠ[nhdsZ z] a.p.lens.defect a.sun :=
      (eventually_mem_set.mpr (disc_mem_nhdsZ a.feeJet)).mono
        fun _ hy => h.cap_pure fr clear vista (peak hy)
    have edge := h.edge_covered (h.cap_D (peak mem_disc_self).c).1
    exact (difZ_congr g v).trans ((h.optic.charted.jet _ (h.steps.lies k.dock) edge ft).2 v)
  have half : Price (0.3 * a.E + 0 - a.feeJet)
      (difZ (fun y => a.capRead H y - a.capRead H₀ y) z v) := by
    apply ((h.capRead_hol k back).sub (h.capRead_hol k back₀)).price_difZ_disc
      (fun _ hy => gain 0 _ (h.cap_tier fr (peak hy))) mem_disc_self
    exact Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _) hv)
  have e : (fun y => a.capRead H y - a.capRead H₀ y) =
      (fun y => a.capError H y - a.capError H₀ y) := by
    funext y
    rw [capError, capError, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  rw [e, (h.capError_hol k back).difZ_sub (h.capError_hol k back₀), exactJet, zero_sub] at half
  have q : lensError P a.p.lens = a.capError H₀ := by
    funext y
    rw [lensError, hp]; rfl
  rw [q]
  have r := half.neg
  rw [neg_neg] at r
  exact r.mono (by eprice [a.y.pos])

end Valid
end Wave

/-!
## The sun through an aperture

Arc regularity of the pure energy coming through the existing
geometry. We allow legacy-time and longitude motions through their
special holes. To exercise these freedoms, strip the possibly
large time motion and then also the longitude motion from a
moving phase.
-/

namespace Layout

theorem annulus_unit [AxK.Theory] {x : KV 4} (h : 0 < AxK.srad x) :
    AxK.sdir x ⬝ᵥ AxK.sdir x = 1 := by
  have e : ktx 0 (AxK.sdir x) ⬝ᵥ ktx 0 (AxK.sdir x) = 1 := AxK.dr_dot_self h
  rw [dotProduct, Fin.sum_univ_succ, ktx_zero, zero_mul, zero_add] at e
  exact e

theorem send_domain {z : TS K} (h : z.pt.1 ∈ AxK.polarDom) (t φ : K) :
    (Lens.send z t φ).pt.1 ∈ AxK.polarDom := by
  change 0 < (Lens.send z t φ).2.1 1 ∧ |(Lens.send z t φ).2.1 2| < _
  rw [send_r, send_y]
  exact h

theorem shift_eq (t : K) (z : Plate.Pt K) :
    Plate.shift t z = (AxK.shiftT t z.1, z.2) := by
  have e (i : Fin 4) (hi : i ≠ 0) :
      (Plate.shift t z).1 i = z.1 i := by
    change z.1 i + (Pi.single 0 t : KV 4) i = _
    rw [Pi.single_eq_of_ne hi, add_zero]
  refine Prod.ext (funext (four ?_ (e 1 (by decide)) (e 2 (by decide)) (e 3 (by decide)))) rfl
  change z.1 0 + (Pi.single 0 t : KV 4) (0 : Fin 4) = z.1 0 + t
  rw [Pi.single_eq_same]

theorem send_mom [CartTheory] (z : TS K) (t : K) : (Lens.send z t 0).cart.2 = z.cart.2 := by
  have e : (Lens.send z t 0).pt = Plate.shift t z.pt := by
    rw [send_time, shift_eq]
    exact Prod.ext (funext (four rfl rfl rfl rfl)) rfl
  rw [TS.cart, e, CartTheory.laws.shifts]
  rfl

theorem strip_back [CartTheory] {z : TS K} (h : z.pt.1 ∈ AxK.polarDom) (t φ : K) :
    AxK.shiftT t (AxK.rot φ (Lens.send z (-t) (-φ)).cart.1) = z.cart.1 := by
  have k := send_cart (send_domain h (-t) (-φ)) t φ
  rw [send_send, neg_add_cancel, neg_add_cancel, send_zero, shift_eq] at k
  exact congrArg Prod.fst k.symm

theorem strip {y z : TS K} {p : ℝ} (φ : K)
    (ht : High p (y.2.1 0 + φ - z.2.1 0)) (hr : High p (y.2.1 1 - z.2.1 1))
    (hy : High p (y.2.1 2 - z.2.1 2)) (hm : High p (y.2.2 - z.2.2)) :
    Lens.send y (-(y.1-z.1)) φ ∈ disc p z := by
  have t : High p (y.1 + (-(y.1-z.1)) - z.1) := by
    rw [← sub_eq_add_neg, sub_sub_cancel, sub_self]; exact High.zero
  have x : High p (y.2.1 + vec3 φ 0 0 - z.2.1) := high_pi_iff.mpr
    (TS.three ht (show High _ (y.2.1 1 + 0 - _) by rwa [add_zero])
       (show High _ (y.2.1 2 + 0 - _) by rwa [add_zero]))
  exact t.pair (x.pair hm)

end Layout

namespace Wave
open Layout

variable [Request] [Design] [Forecast] [Block] [Bell]

/-- Motion from a legacy-time point to another. -/
structure Drag (a : Wave) (z y : TS K) : Prop where
  time : High a.p.delay (a.p.slow * (y.1-z.1))
  longitude : High a.p.azimuth (y.2.1 0 - z.2.1 0)
  r : High a.p.w (y.2.1 1 - z.2.1 1)
  lat : High a.p.w (y.2.1 2 - z.2.1 2)
  mom : High a.p.w (y.2.2 - z.2.2)

variable [AlmanacTables] [Morn] [Shed] [Legacy]

namespace Valid
variable {a : Wave} (h : a.Valid)
include h

theorem widths : 0 ≤ a.p.azimuth ∧ a.p.azimuth ≤ a.p.w := by
  unfold Port.azimuth Port.w Harbor.width
  eprice [h.dw]

variable {z : TS K} {y : K → TS K} (s : SetSail z)
  (hy : Arc y) (d : ∀ t ∈ delta, a.Drag z (y t))

variable [CartTheory]
include s hy d

theorem arc_mom : Arc (fun t => (y t).cart.2) := by
  have ⟨l, g⟩ := h.widths
  have w := l.trans g
  have m : MapsTo (fun t => Lens.send (y t) (-((y t).1-z.1)) 0) delta (disc 0 z) :=
    fun t ht =>
      let k := d t ht
      strip 0 (by rw [add_zero]; exact k.longitude.mono l)
        (k.r.mono w) (k.lat.mono w) (k.mom.mono w)
  have f := s.hol (send_arc hy (hy.fst.sub (.const z.1)).neg (.const 0)) m
  exact f.snd.congr (fun _ _ => send_mom _ _)

variable [CartMore]

theorem arc_shed (b : z.cart.1 ∈ a.p.bay)
    (dom : ∀ t ∈ delta, (y t).pt.1 ∈ AxK.polarDom) :
    Arc (fun t => a.p.shed (y t).cart.1) := by
  have w := h.widths.1.trans h.widths.2
  let v t := (y t).1-z.1
  let u t := (y t).2.1 0 - z.2.1 0
  let f t := Lens.send (y t) (-(v t)) (-(u t))
  have m : MapsTo f delta (disc a.p.w z) := by
    intro t ht
    have k := d t ht
    refine strip _ ?_ k.r k.lat k.mom
    unfold u
    rw [← sub_eq_add_neg, sub_sub_cancel, sub_self]
    exact High.zero
  have hv : Arc v := hy.fst.sub (.const _)
  have hu : Arc u := (hy.snd.fst.apply _).sub (.const _)
  have hf := s.hol (send_arc hy hv.neg hu.neg) (m.mono_right (disc_anti w))
  have e : Arc (fun t => ((f t).cart.1, u t, a.p.slow * v t)) :=
    hf.fst.pair (hu.pair ((Arc.const _).mul hv))
  have g (t) (ht : t ∈ delta) :
      ((f t).cart.1, u t, a.p.slow * v t) ∈
        (disc a.p.w z.cart.1 ×ˢ (disc a.p.azimuth 0 ×ˢ disc a.p.delay 0)) :=
    ⟨(mem_disc.mp (s.near w (m ht))).fst,
     mem_disc.mpr (by rw [sub_zero]; exact (d t ht).longitude),
     mem_disc.mpr (by rw [sub_zero]; exact (d t ht).time)⟩
  refine (h.safe.hol _ b e (fun _ ht => g _ ht)).congr fun t ht => ?_
  change a.p.shed (AxK.shiftT (a.p.slow * v t / a.p.slow) _) = _
  rw [mul_div_cancel_left₀ _ h.slow.pos.ne', strip_back (dom t ht)]

end Valid

/-- Legacy point at its own clock. -/
def ray (a : Wave) (z : Cylinder K) := lensPoint a.p.lens (a.train z)

/-- High inclinations, restricted to a precise normal limit for the freshness test. -/
structure Bright (a : Wave) (z : Cylinder K) : Prop where
  tube : z ∈ a.tube
  D : a.D z.1.c ≤ 53.2 * a.δ
  touch : High (a.w 1) z.2

namespace Valid
variable {a : Wave} (h : a.Valid)
include h

theorem clears_bay [AxK.Theory] {y : TS K} {c i : K}
    (k : a.Picture c i y) (e : a.p.edge ≤ c) :
    y.cart.1 ∈ a.p.bay ∧ AxK.srad y.cart.1 ≤ 3.2 := by
  have g : AxK.srad y.cart.1 = y.2.1 1 :=
    AxK.srad_polar (k.dom h.steps)
  have p : 0 < AxK.srad y.cart.1 := by rw [g]; exact k.pos h.steps
  have ht := (h.safe.height_size _ (annulus_unit p)).2
  have r : AxK.srad y.cart.1 ≤ 3.2 := by karith [g, abs_le.mp (k.big h.steps)]
  refine ⟨⟨p, ?_, r.trans (by karith)⟩, r⟩
  have l := (abs_le.mp k.r).1
  have gap : 3 * a.d 290 + 13 * a.p.d ^ s 271 ≤ 0.9 * a.d 270 := by
    rw [h.d_eq, h.d_eq]
    ksolve (dial := h.small) []
  change 0.24 - a.d 270 ≤ c at e
  change _ ≤ (0.24 - 1.9 * a.d 270) * a.p.s at ht
  unfold depth at l
  rw [h.gap_eq]
  karith [l, g, ht, h.ps.pos * e, h.ps.pos * gap]

variable [WindowTheory] [GenericTheory]

theorem picture_ray {z : Cylinder K} (hz : z ∈ a.tube) :
    a.Picture z.1.c 1 (a.ray z) := by
  have k := h.lens_picture (h.steps.train_inside hz).dock
  rwa [h.window.c _ hz, h.window.I _ hz] at k

variable [AxK.Theory] [CartTheory] [CartMore] [Silo.Warden.LowTheory]

theorem arc_sun (m : a.morning)
    {z : Cylinder K} (hz : a.Bright z) {x : K → Cylinder K}
    (hy : Arc (fun t => a.ray (x t))) (f : ∀ t ∈ delta, a.Bright (x t))
    (d : ∀ t ∈ delta, a.Drag (a.ray z) (a.ray (x t))) :
    Arc (fun t => a.pureSun (a.train (x t))) := by
  have pc := h.picture_ray hz.tube
  have sail := pc.sail h.steps
  have p t ht := h.picture_ray (f t ht).tube
  have dom t ht := (p t ht).dom h.steps
  have metric := h.arc_shed sail hy d (h.clears_bay pc (h.edge_covered hz.D)).1 dom
  have health t ht :=
    let b := h.clears_bay (p t ht) (h.edge_covered (f t ht).D)
    m _ b.1 b.2
  have mom := h.arc_mom sail hy d
  refine (metric.opticRoot mom health (fun t ht => (p t ht).cart_band h.steps)).congr fun t ht => ?_
  have w := CartTheory.laws.root _ (dom t ht) (a.p.shed (a.ray (x t)).cart.1)
  rw [pureSun, sun, chart, AxK.jac_polar]
  exact w

end Valid

namespace Valid

open Slice
variable {a : Wave} (h : a.Valid)
include h

variable [GenericTheory] {x : Label K}
    (hx : x ∈ slab a.core) (d : a.D x.c ≤ 53.2 * a.δ)
include hx d

theorem slice_bright {n : NK} (hn : n ∈ disc a.feeJet 0) : a.Bright (x, n) :=
  ⟨h.slice_tube hx hn, d,
    (by
      have e := mem_disc.mp hn
      rw [sub_zero] at e
      exact e.mono (by eprice [a.y.pos]))⟩

variable [TrackTheory] [WindowTheory] [ArcTheory] [IntegrationTheory]
  [AxK.Theory] [CartTheory] [CartMore] [Silo.Warden.LowTheory]

/-- Legacy defect slice inherits the desired normal jet and Hessian. -/
theorem sun_seed (m : a.morning) :
    Seed a.feeJet (a.d 258) (a.echo x a.p.lens a.sun) := by
  refine h.echo_seed hx h.opening h.optic.charted (h.edge_covered d) ?_
  intro f A g
  have hz := h.anchor_tube hx
  have b : MapsTo (fun t => (x, f t)) delta (disc a.mist (x, (0 : NK))) :=
    fun _ ht => disc_anti h.feeJet_mist (normal_pair (g ht) x)
  have r := h.opening.hol_surface hz ((Arc.const x).pair A) b
  have e : Arc (fun t => a.ray (x, f t)) := (Arc.const (a.clock x)).pair r.snd
  have D (t) (ht : t ∈ delta) : a.Drag (a.ray (x, 0)) (a.ray (x, f t)) := by
    have n := h.opening.near_surface hz ⟨le_rfl, h.opening.wide400⟩ (b ht)
    have s := ((mem_disc.mp n).mono h.fee_base.1).snd
    refine ⟨?_, (s.fst.apply 0).mono h.widths.2, s.fst.apply 1, s.fst.apply 2, s.snd⟩
    change High _ (_ * (a.clock x - a.clock x))
    rw [sub_self, mul_zero]
    exact High.zero
  have z := h.arc_sun m (h.slice_bright hx d mem_disc_self)
    (x := fun t => (x, f t)) e (fun _ ht => h.slice_bright hx d (g ht)) D
  exact z

end Valid

/-!
## Freshness through a strip

Here and above, `Clear` can be exercised.
-/

def look (a : Wave) (z : Cylinder K) := a.sky z.1.v (a.train z)

def sight (a : Wave) (z : Cylinder K) := a.p.lens.mom (a.train z)

namespace Valid
variable {a : Wave} (h : a.Valid)
include h

theorem world (z) : Vane.worldPt a.p (a.look z) (a.sight z) = a.point z :=
  h.world_sky z.1.v (a.train z) (t := z.1.t) rfl

theorem read_sky (z) :
    Vane.energy a.p a.y z.1.v (a.look z) (a.sight z) = a.pureSun (a.train z) :=
  h.energy_sky _ _

variable [GenericTheory]

theorem bright_near {x} (hx : x ∈ slab a.ridge) {z}
    (n : z ∈ disc (a.w 1) (x, (0 : NK))) :
    a.Bright z := by
  have t := h.anchor_tube (x := x) (h.ridge_core hx)
  have g := disc_anti (show a.mist ≤ a.w 1 by eprice [h.ladder]) n
  have r : z.1.c ∈ a.ridge := a.buffer_ridge hx (mem_disc.mp g).fst.fst
  have u : High _ (z.2 - 0) := (mem_disc.mp n).snd
  rw [sub_zero] at u
  exact ⟨tube_near t g, by karith [abs_le.mp (h.ridge_D r), h.δ.pos], u⟩

variable [WindowTheory] {z : Cylinder K} {j : Hall K}

theorem test (fr : a.Frame j) (hz : z ∈ a.tube) :
    Vane.Test a.p j (a.look z) (a.sight z) :=
  fr.test _ _ (h.window.scene _ hz).here ((h.picture_ray hz).band h.steps) (h.world z)

variable {b : Vane} {m : a.Move}

omit [GenericTheory] in
theorem opens (vista : a.Vista b m) (hz : a.Bright z) :
    b.Needed 53.6 z.1.v (a.look z) ∧
    (a.D z.1.c ≤ 0.005 * a.δ → b.Needed 0.01 z.1.v (a.look z)) ∧
    (a.D z.1.c ≤ -(0.0001 * a.δ) → b.Needed 0 z.1.v (a.look z)) := by
  have g : High (a.w 1) ((a.train z).2.1 1 - 3, (a.train z).2.2 1) := by
    change High _ (3 + z.2.1 - 3, 1*z.2.2)
    rw [one_mul, add_sub_cancel_left]
    exact hz.touch
  have f := vista.fresh z.1.v _ (h.window.lies _ hz.tube)
  rw [h.window.c _ hz.tube] at f
  have k := hz.D
  unfold D at k
  exact f ⟨by karith [k, h.δ_small, h.peak_mem.1],
    (h.steps.label hz.tube).2.trans (by karith)⟩ g (.inl (h.window.I _ hz.tube)) hz.D

omit [GenericTheory] in
theorem read_echo (H : Plate.Family K) {x n} (hz : (x, n) ∈ a.tube) :
    a.graph H (x, n) - (a.echo x a.p.lens a.sun n + a.tune x) =
      H x.v (Vane.worldPt a.p (a.look (x, n)) (a.sight (x, n))) -
        Vane.energy a.p a.y x.v (a.look (x, n)) (a.sight (x, n)) := by
  rw [h.world, h.read_sky (x, n), h.window.echo hz, tune, sub_add_cancel]
  exact sub_sub_sub_cancel_right _ _ _

variable {H : Plate.Family K} [Lamp]
variable [TrackTheory] [ArcTheory] [IntegrationTheory]
  [AxK.Theory] [CartTheory] [CartMore] [Silo.Warden.LowTheory]

open Slice

theorem fresh (fr : a.Frame j) (back : a.Backing H)
    (clear : b.Clear a.p a.y a.z j H) (vista : a.Vista b m) (M : a.morning) :
    a.Fresh (a.graph H) where
  jet x hx d := by
    have l : a.D x.c ≤ 53.2 * a.δ := by karith [d, h.δ.pos]
    refine h.compare back hx (h.sun_seed hx l M) (fun n hn => ?_)
    have hz := h.slice_bright hx l hn
    rw [h.read_echo H hz.tube]
    exact (clear.close _ _ _ (h.opens vista hz).1 (h.test fr hz.tube)).mono (by eprice [a.y.pos])
  tiny x hx d := by
    have k : a.D x.c ≤ 0.005 * a.δ := by karith [abs_le.mp d, h.δ.pos]
    have l : a.D x.c ≤ 53.2 * a.δ := by karith [k, h.δ.pos]
    have w := h.relative (e := a.y.f * c 135) back hx (h.sun_seed hx l M) (fun n hn => by
      have hz := h.slice_bright hx l hn
      rw [h.read_echo H hz.tube]
      exact clear.closer _ _ _ ((h.opens vista hz).2.1 k) (h.test fr hz.tube))
    exact w.1.mono (by eprice [a.y.pos])
  pure x hx d := by
    have k : a.D x.c ≤ -(0.0001 * a.δ) := by karith [d, h.δ.pos]
    have l : a.D x.c ≤ 53.2 * a.δ := by karith [k, h.δ.pos]
    rw [Graph.toric, ← jet_cut]
    refine (jet_congr ?_).trans (seed_shift (h.sun_seed hx l M) (a.tune x)).1
    filter_upwards [disc_mem_nhdsZ a.feeJet] with n hn
    have hz := h.slice_bright hx l hn
    rw [Slice.cut, ← sub_eq_zero, h.read_echo H hz.tube]
    exact sub_eq_zero.mpr (clear.pure _ _ _ ((h.opens vista hz).2.2 k) (h.test fr hz.tube))

end Valid

omit [AlmanacTables] [Morn] [Shed] [Legacy] [Forecast] [Bell] in
theorem shift_world [CartTheory] (p : Port) (t : K) (q) (k) :
    Vane.worldPt p (AxK.shiftT t q) k = Plate.shift t (Vane.worldPt p q k) := by
  have e : (Vane.full p (AxK.shiftT t q), k) = Plate.shift t (Vane.full p q, k) := by
    rw [Layout.shift_eq]
    refine Prod.ext (funext (Layout.four rfl rfl ?_ rfl)) rfl
    change Vane.full p (AxK.shiftT t q) 2 = Vane.full p q 2
    rw [Vane.full, Vane.full, Function.update_self, Function.update_self]
    rfl
  rw [Vane.worldPt, e, CartTheory.laws.shifts]
  rfl

namespace Valid
variable {a : Wave} {H : Plate.Family K} {b : Vane} {m : a.Move} {j : Hall K} (h : a.Valid)
include h

variable [Lamp]

theorem scan_turn [CartTheory] [GenericTheory] [WindowTheory] (fr : a.Frame j)
    (clear : b.Clear a.p a.y a.z j H) (vista : a.Vista b m)
    {z} (hz : a.Bright z) {k} (hk : a.Turn k) :
    a.graph H (z.1+k, z.2) = a.graph H z := by
  obtain ⟨r, s⟩ := h.window.turn _ hz.tube _ hk
  have p : a.point (z.1+k, z.2) = Plate.shift k.t (a.point z) :=
    r.straight (FullTurn.sub hk.ψ hk.θ)
  have g := clear.period _ _ _ _ (h.opens vista hz).1 (h.test fr hz.tube) hk.t
  rw [shift_world, h.world, show b.τ = a.τ from clear.τ,
    div_mul_cancel₀ _ h.τ.pos.ne'] at g
  change H (z.1.v+k.v) (a.point _) - a.sigma _ = _
  rw [hk.v, add_zero, p, s, g]
  rfl

theorem fees (g : b.Launches a.p a.y a.z) :
    a.p.delay ≤ b.angularFee ∧ a.p.azimuth ≤ b.angularFee ∧ a.p.w ≤ b.fee := by
  have d : a.p.delay ≤ b.angularFee := by
    unfold Port.delay Vane.angularFee
    rw [g.now]
    split
    · rw [Vane.hubFee, g.dw]
      eprice [h.dw]
    · rename_i n
      eprice [h.dw, h.wide_long n]
  refine ⟨d, le_trans ?_ d, le_trans ?_ (le_max_left _ _)⟩
  · unfold Port.delay Port.azimuth
    eprice [h.dw]
  · rw [Port.w, Harbor.width, Vane.spatialFee, g.dw]
    eprice [h.dw]

omit [Lamp] in
theorem high_clock {p : ℝ} {v w t u : K}
    (hv : High p (v-w))
    (ht : High p (a.p.slow * ((t - a.shift v) - (u - a.shift w)))) :
    High p (a.p.slow * (t-u)) := by
  unfold shift at ht
  split at ht
  · rw [sub_sub_sub_comm, ← sub_div, mul_sub, mul_div_cancel₀ _ h.slow.pos.ne'] at ht
    simpa only [sub_add_cancel] using ht.add hv
  · rwa [sub_zero, sub_zero] at ht

theorem drag (g : b.Launches a.p a.y a.z) {y z : Cylinder K}
    (mv : b.Moves b.angularFee b.fee z.1.v y.1.v (a.look z) (a.look y))
    (m : High b.fee (a.sight y - a.sight z)) :
    a.Drag (a.ray z) (a.ray y) := by
  obtain ⟨d, i, w⟩ := h.fees g
  obtain ⟨v, t, l, r, k⟩ := mv
  rw [g.μ] at t
  refine ⟨h.high_clock (v.mono d) (t.mono d), l.mono i, ?_, k.mono w, m.mono w⟩
  change High _ (((a.ray y).2.1 1 - 3)/a.p.s - ((a.ray z).2.1 1 - 3)/a.p.s) at r
  rw [← sub_div, sub_sub_sub_cancel_right] at r
  have n := h.ps.price.mul_high (r.mono w)
  rw [mul_div_cancel₀ _ h.ps.pos.ne'] at n
  exact n.mono (le_add_of_nonneg_left (by eprice [h.dw]))

variable [GenericTheory] [WindowTheory] [AxK.Theory] [CartTheory] [CartMore]
  [Silo.Warden.LowTheory]

theorem scan_arc (fr : a.Frame j) (clear : b.Clear a.p a.y a.z j H) (vista : a.Vista b m)
    (M : a.morning)
    {x} (hx : m.schedule.Trial x) (z : K → Cylinder K) (hz : Arc z)
    (n : ∀ t ∈ delta, z t ∈ disc (a.w 1) (x t, (0 : NK))) :
    Arc (fun t => a.graph H (z t)) := by
  obtain ⟨base, mv, c⟩ := vista.arc x z hx hz n
  have bright t ht := h.bright_near (hx.maps ht) (n t ht)
  have test t ht := h.test fr (bright t ht).tube
  have E : Arc (fun t => H (z t).1.v (Vane.worldPt a.p (a.look (z t)) (a.sight (z t)))) := by
    rcases c with pure | ⟨p, halo⟩
    · have ray : Arc (fun t => a.ray (z t)) :=
        (hz.fst.snd.snd.snd.add (a.shift_arc hz.fst.snd.fst)).pair base.snd
      have d t ht := h.drag (z := z 0) (y := z t) clear.toLaunches (mv t ht).1 (mv t ht).2
      refine (h.arc_sun M (bright _ zero_mem_delta) ray bright d).congr fun t ht => ?_
      exact ((clear.pure _ _ _ (pure t ht) (test t ht)).trans (h.read_sky _)).symm
    · exact clear.probes _ _ _ p base.snd.snd fun t ht =>
        ⟨test t ht, halo t ht, (mv t ht).2⟩
  simp only [h.world] at E
  exact E.sub base.fst

/-- Handoff for the normalization and patch solve. -/
theorem scan [TrackTheory] [ArcTheory] [IntegrationTheory] (fr : a.Frame j)
    (back : a.Backing H) (clear : b.Clear a.p a.y a.z j H) (vista : a.Vista b m)
    (M : a.morning) : a.Scan (a.graph H) m where
  toFresh := h.fresh fr back clear vista M
  turn _ hx _ hz _ hk := h.scan_turn fr clear vista
    (h.bright_near hx (disc_anti (by eprice [a.y.pos]) hz)) hk
  arc hx z hz n := h.scan_arc fr clear vista M hx z hz
    (fun t ht => disc_anti (by eprice [a.y.pos]) (n t ht))

end Valid
end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
