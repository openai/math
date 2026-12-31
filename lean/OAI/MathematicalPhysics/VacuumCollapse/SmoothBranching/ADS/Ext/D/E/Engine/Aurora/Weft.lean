module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Hall.EntryHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraSlide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Hall.EntryPaint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Slot scale and window softness

For ADS `dann`, F.D: measure a seat coefficient on neighboring seats,
at fixed sky and clock, in Penrose or cartesian coordinates. From window
palette data we give the small-cost resolution in physical coordinates
after removing linear carrier. In window coordinates the palette gives
finer resolution after removing full window phase. This lets the
calendar optics work on all paid fields (`weave` below), including
driver estimates in secular windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Place G.Head T.Glide Aurora.Hall
open scoped FastAdd ComplexConjugate Classical Matrix

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {j : Jar b}

open Anchor (plate pitch seats)

/-- The hall palette we will use to read seats. -/
structure Pal (s : Show j) extends Hall.Adapted s where
  glitter : s.Glitter
  warm : Warm j
  sturdy : s.Sturdy
  law (c) : (plate j c).Law

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {l : Ticket b.page} {y : Slate b.page K} {q : KV 4}

/-- Compare slot l to a Penrose phase y. z is the G charge already
embedded in y (or zero for the rectified comparison). -/
structure Pattern (s : Show j) (d : SeatPoint) (c : j.a.Cell) (job : Job b.page)
    (l : Ticket b.page) (y : Slate b.page K) (z : G.Head.Score b.page K)
    (q : KV 4) : Prop where
  admits : s.Admits d l
  view : Box j c d q
  branch : (s.Entry d c job l.1 y ∧ z = Slate.copy y) ∨
    ((∃ u, s.Entry d c job l.1 u) ∧ y = l.1.1 ∧ z = 0)

variable {z : G.Head.Score b.page K}

namespace Pattern

lemma page (p : Pattern s d c job l y z q) : ∃ u, s.Entry d c job l.1 u :=
  p.branch.elim (fun h => ⟨_, h.1⟩) And.left

lemma active (p : Pattern s d c job l y z q) : s.Active d c job :=
  let ⟨_, u⟩ := p.page
  u.toActive

variable [Wire]

lemma owned (p : Pattern s d c job l y z q) : y.Owned job := by
  rcases p.branch with ⟨u, -⟩ | ⟨⟨_, u⟩, rfl, -⟩
  · exact Hall.owned u
  rw [← rect_eq u]
  exact Wire.law.owned_rect (Hall.owned u)

lemma funded (p : Pattern s d c job l y z q) : (till s job).Backs y := by
  rcases p.branch with ⟨u, -⟩ | ⟨⟨_, u⟩, rfl, -⟩
  · exact Hall.funded u
  exact funded_e u

end Pattern

def theme (j : Jar b) (d : SeatPoint) (c : j.a.Cell) (y : Slate b.page K) (q : KV 4) :=
  j.a.theme c y (j.beat d) (j.booth c d q)

def sprig (j : Jar b) (d : SeatPoint) (z) :=
  j.g.stream z (flight d.1 d.2.2)

/-- Comparison root at a seat; its conjugate pays for stripping the
full Penrose phase and replacing the G charge by the remainder. -/
def root (s : Show j) (d : SeatPoint) (c : j.a.Cell) (l : Ticket b.page)
    (y : Slate b.page K) (z : G.Head.Score b.page K) (q : KV 4) :=
  s.dye d (l.1, z) * KC.phase (j.a.tel c y q)

namespace Pal
open scoped XPay

variable (A : Pal s)
include A

lemma porch {r : K → KV 4} (p : Pattern s d c job l y z q)
    (a : Arc r) (m : Set.MapsTo r delta (disc (b.i 50) q)) :
    s.ZoomPose s.day (fun t => j.patron c d (r t)) := by
  obtain ⟨_, u⟩ := p.page
  obtain ⟨v, pt⟩ := A.patron_entry u p.view.point (m zero_mem_delta)
  rw [← disc_eq (m zero_mem_delta)] at m
  exact A.geo.weather.zoom (A.route v pt a m).toTrack

lemma again (p : Pattern s d c job l y z q) {x} (h : x ∈ disc (b.i 50) q) :
    Pattern s (j.patron c d x) c job l y z x := by
  have k : s.Also d (j.patron c d x) := by
    obtain ⟨_, a, m, rfl, _, ht, rfl⟩ := radial h
    simpa only [patron_eq p.view.point] using
      A.sturdy.pose (A.porch p a m) zero_mem_delta ht (by rw [patron_eq p.view.point]; exact p.view.lit)
  obtain ⟨_, u⟩ := p.page
  exact ⟨k.admits.mp p.admits, A.box (A.patron_entry u p.view.point h).2,
    p.branch.imp (fun s => ⟨k.entry.mp s.1, s.2⟩)
      (fun s => ⟨⟨_, k.entry.mp u⟩, s.2⟩)⟩

variable [Wire]

lemma ticket_y (p : Pattern s d c job l y z q) : j.a.Ticket c job y :=
  (A.receipt p.active.slot.works).ticket p.owned

lemma clear_y (p : Pattern s d c job l y z q) : j.a.ClearTone c y := by
  apply (A.receipt p.active.slot.works).clear p.owned
  intro r
  have h : Budget j.a j.g s.program.level job _ := p.funded r
  exact h.price.mono (neg_le_neg (A.cost_lt.trans A.i43).le)

lemma fixed (p : Pattern s d c job l y z q) {x} (h : x ∈ disc (b.i 50) q) :
    j.a.tel c y x - theme j (j.patron c d x) c y x =
      j.a.tel c y q - theme j d c y q := by
  have v := (A.again p h).view
  obtain ⟨-, k, τ⟩ := p.view.patron job v.point.stalls (A.beat p.active)
    (A.geo.layout.mark p.view.patch v.patch le_rfl (by xpay b.yr.pos [])
      ((mem_disc.mp h).mono (by eprice [A.pos])))
  have hp := congrArg Neg.neg (p.view.theme_sub A.bells (A.ticket_y p) k τ)
  rwa [neg_sub, neg_sub] at hp

lemma hol_root [ElemTheory] (p : Pattern s d c job l y z q) :
    Hol (fun x => root s (j.patron c d x) c l y z x) (disc (b.i 50) q) := by
  rcases p.branch with ⟨u, rfl⟩ | ⟨⟨_, u⟩, rfl, rfl⟩
  case inr =>
    simpa only [root, Show.dye, zero_g, mul_one] using A.glitter.raw u p.view.point
  suffices h : Hol (fun x => s.dye (j.patron c d x) (l.1, Slate.copy y) *
      KC.phase (theme j (j.patron c d x) c y x)) (disc (b.i 50) q) by
    refine (h.mul (.const (KC.phase (j.a.tel c y q - theme j d c y q)))).congr fun x hx => ?_
    beta_reduce
    rw [← A.fixed p hx, mul_assoc, ← KC.phase_add, add_sub_cancel]
    rfl
  exact A.cover u p.view.point

lemma range_z (p : Pattern s d c job l y z q) : j.g.StreamRange b.f z := by
  rcases p.branch with ⟨u, rfl⟩ | ⟨-, -, rfl⟩
  · exact A.copy_range u
  exact A.range (A.zero d)

lemma shines_z (p : Pattern s d c job l y z q) :
    j.g.Shining z (flight d.1 d.2.2) := by
  rcases p.branch with ⟨u, rfl⟩ | ⟨-, -, rfl⟩
  · exact A.copy_shining A.warm u
  exact A.warm.shining (A.zero d)

lemma range_rest (p : Pattern s d c job l y z q) : j.g.StreamRange b.f (l.2-z) := by
  have a := A.range p.admits
  have k := A.range_z p
  rw [sub_eq_add_neg]
  exact ⟨fun r => (a.hard r).add (k.hard r).neg, fun r => (a.mask r).add (k.mask r).neg⟩

lemma shines_rest (p : Pattern s d c job l y z q) :
    j.g.Shining (l.2-z) (flight d.1 d.2.2) := by
  rw [sub_eq_add_neg]
  exact (A.warm.shining p.admits).add (A.shines_z p).neg

lemma refund (p : Pattern s d c job l y z q) :
    conj (root s d c l y z q) * sprig j d (l.2-z) =
      KC.phase (-j.a.tel c y q) * conj (s.dye d l) := by
  simp only [root, Show.dye, stream_eq, map_mul, starRingEnd_self_apply, KC.conj_phase, sprig]
  have k := A.stream.add (A.range_rest p).keys (A.range_z p).keys (A.shines_rest p) (A.shines_z p)
  rw [sub_add_cancel] at k
  rw [k]
  ring

lemma hol_refund [ElemTheory] (p : Pattern s d c job l y z q) {w : ℝ} (hw : b.i 50 ≤ w)
    {m : KV 4 → KC}
    (soft : Hol (fun x => m x * sprig j (j.patron c d x) (l.2-z)) (disc w q)) :
    Hol (fun x => m x * KC.phase (-j.a.tel c y x) * conj (s.dye (j.patron c d x) l)) (disc w q) := by
  intro r a mr
  have m' : Set.MapsTo r delta (disc (b.i 50) q) :=
    fun _ ht => (mem_disc.mp (mr ht)).mono hw
  refine ((arc_conj ((A.hol_root p).arc a m')).mul (soft.arc a mr)).congr fun t ht => ?_
  beta_reduce
  rw [mul_left_comm, A.refund (A.again p (m' ht)), mul_assoc]

end Pal

section

variable [Size] [Socket] {F : Film b.page} (hf : s.canvas.Holds F)
include hf

lemma tunes (hl : CartInt l) {p} (pose : s.ZoomPose s.day p) :
    Arc fun t => s.dye (p t) l * seat F (p t) l := by
  have test : s.motion p ∈ s.canvas.scans := .inl ⟨_, ⟨_, rfl, pose⟩, rfl⟩
  exact hf.tunes test l hl

lemma Pal.air [Wire] [ElemTheory] (A : Pal s)
    (p : Pattern s d c job l y z q) {w : ℝ} (hw : b.i 50 ≤ w)
    {m : KV 4 → KC}
    (soft : Hol (fun x => m x * sprig j (j.patron c d x) (l.2-z)) (disc w q)) :
    Hol (fun x => m x * KC.phase (-j.a.tel c y x) * seat F (j.patron c d x) l)
      (disc w q) := by
  intro r a mr
  have m' : Set.MapsTo r delta (disc (b.i 50) q) :=
    fun _ ht => (mem_disc.mp (mr ht)).mono hw
  have old := tunes hf (A.lattice p.admits) (A.porch p a m')
  refine (((A.hol_refund p hw soft).arc a mr).mul old).congr fun t ht => ?_
  beta_reduce
  rw [← mul_assoc, mul_assoc _ (conj _), A.dye_unit A.warm (A.again p (m' ht)).admits, mul_one]
end

/-! ## Coarser scale without stripping a remainder -/

section
omit [Request] [Design] [Forecast]

lemma hol_flight (v) : Hol (flight v) Set.univ := by
  intro _ a _ i
  fin_cases i
  · exact (a 0).add (.const (v 0))
  · exact ((Arc.const (v 1).cos).mul (a 1)).sub ((Arc.const (v 1).sin).mul (a 2))
  · exact ((Arc.const (v 1).sin).mul (a 1)).add ((Arc.const (v 1).cos).mul (a 2))
  exact a 3

lemma price_flight (v) {r : ℝ} {x y : KV 4} (k : Price r (x-y)) :
    Price r (flight v x - flight v y) := by
  have C (i) := (Price.cos (v 1)).mul (k i)
  have S (i) := (Price.sin (v 1)).mul (k i)
  simp only [Pi.sub_apply, mul_sub, zero_add] at C S
  intro i
  fin_cases i
  · change Price r (x 0 + v 0 - (y 0 + v 0))
    rw [add_sub_add_right_eq_sub]; exact k 0
  · have h := (C 1).sub (S 2)
    rw [sub_sub_sub_comm] at h
    exact h
  · have h := (S 1).add (C 2)
    rw [sub_add_sub_comm] at h
    exact h
  exact k 3
end

abbrev mist (b : Book) : ℝ := b.f * G.Spice.ceiling b.page

namespace Pal

variable (A : Pal s)
include A

lemma mist50 : b.i 50 ≤ mist b := by eprice [A.pos]

lemma mist_pos : 0 ≤ mist b := A.pos_i50.trans A.mist50

lemma hol_screen {q} (pt : q ∈ Glass.patch) : Hol (j.a.screen c) (disc 0 q) :=
  (A.law c).chart.hol _ pt

variable [Wire]

lemma weak (p : Pattern s d c job l y z q) :
    Hol (fun x => sprig j (j.patron c d x) (l.2-z)) (disc (mist b) q) := by
  refine (A.stream.width (A.range_rest p) (A.shines_rest p)).comp (f :=
    fun x => flight d.1 (j.a.screen c x)) ?_ ?_
  · exact (hol_flight _).comp ((A.hol_screen p.view.patch).mono
      fun _ hx => (mem_disc.mp hx).mono A.mist_pos) (fun _ _ => Set.mem_univ _)
  intro x hx
  rw [← p.view.point.screen]
  have h := mem_disc.mp hx
  obtain ⟨_, lt, k⟩ := h
  exact ⟨_, lt, price_flight _ (((A.law c).lip p.view.patch ((mem_disc.mp hx).mono A.mist_pos) k).mono
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) A.tar.d.le)))⟩

variable [ElemTheory]

lemma gauze (p : Pattern s d c job l y z q) :
    Hol (fun x => KC.phase (-j.a.tel c y x) * conj (s.dye (j.patron c d x) l))
      (disc (mist b) q) := by
  simpa only [one_mul] using
    A.hol_refund p A.mist50 ((Hol.const 1).mul (A.weak p))

lemma misty [Size] [Socket] {F : Film b.page} (hf : s.canvas.Holds F)
    (p : Pattern s d c job l y z q) :
    Hol (fun x => KC.phase (-j.a.tel c y x) * seat F (j.patron c d x) l)
      (disc (mist b) q) := by
  simpa only [one_mul] using
    A.air hf p A.mist50 ((Hol.const 1).mul (A.weak p))

end Pal

/-! ## Cartesian coordinates

We work on through-discs large enough that a lightbox can use a
linear carrier there. `raw` is cartesian resolution; `cell` is the
slightly wider Penrose disc used for the comparison. -/

abbrev raw (b : Book) : ℝ := 0.6*reach b
abbrev cell (b : Book) : ℝ := 0.57*reach b

abbrev axis (j : Jar b) (c : j.a.Cell) := T.Glide.jac (j.a.screen c)

def lag (j : Jar b) (c : j.a.Cell) (y : Slate b.page K) (q x) :=
  j.a.tel c y x - (pitch j c y q) ⬝ᵥ (j.a.screen c x - j.a.screen c q)

section
omit [Request] [Design] [Forecast]

lemma slice {T V : Type} [Arcs T] [Arcs V] {S : Set (T × KV 4)} {U : Set (KV 4)}
    {f : T → KV 4 → V} (h : Hol (Function.uncurry f) S) (x) (m : Set.MapsTo (Prod.mk x) U S) :
    Hol (f x) U :=
  h.comp ((Hol.const x).pair .id) m

lemma pair {x y : KV 4} {r s : ℝ} (p : Price r x) (h : Price s y) :
    Price (r+s) (x ⬝ᵥ y) :=
  Price.sum fun i _ => (p i).mul (h i)

lemma remainder [ArcTheory] {V : Type} [AddCommGroup V] [Module K V]
    [Prices V] [Arcs V] [Cart V] {f : KV 4 → V} {p r : ℝ} {q x}
    (h : Hol f (disc 0 q)) (fee : ∀ z ∈ disc 0 q, Price p (f z - f q))
    (hx : x ∈ disc 0 q) (k : Price r (x-q)) :
    Price (p+2*r) (f x - f q - difZ f q (x-q)) := by
  have g : HolAt f q := ⟨_, h⟩
  simpa only [((g.hasDifZ (x-q)).sub (.const (f q))).difZ, sub_self, sub_zero] using
    (h.sub (.const (f q))).price_sub_difZ_disc fee hx k
end

namespace Pal

variable (A : Pal s)
include A

lemma raw_large : 100*b.d ≤ raw b := by eprice [A.pos]

lemma cell_mist : mist b ≤ cell b := by eprice [A.pos]

lemma cell_pos : 0 ≤ cell b := A.mist_pos.trans A.cell_mist

lemma det (pt : q ∈ Glass.patch) : IsUnit (axis j c q).det :=
  isUnit_iff_ne_zero.mpr ((A.law c).det pt)

lemma jfee (pt : q ∈ Glass.patch) : Price (-(100*b.d)) (axis j c q)⁻¹ :=
  (A.law c).price_inv_jac q pt

variable [ArcTheory]

lemma error (pt : q ∈ Glass.patch) {x} (hx : x ∈ disc (cell b) q) :
    Price (0+2*cell b)
      (j.a.screen c x - j.a.screen c q - axis j c q *ᵥ (x-q)) := by
  rw [jac_mulVec (show HolAt (j.a.screen c) q from ⟨_, A.hol_screen pt⟩)]
  refine remainder (A.hol_screen pt) ?_ ((mem_disc.mp hx).mono A.cell_pos) (mem_disc.mp hx).price
  intro x hx
  exact ((A.law c).lip pt hx (mem_disc.mp hx).price).mono
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) A.tar.d.le))

end Pal

/-! ### Returning to Penrose coordinates -/

def turn (j : Jar b) (c : j.a.Cell) (q X x : KV 4) :=
  x + (axis j c q)⁻¹ *ᵥ (X - j.a.screen c x)

def back (j : Jar b) (c : j.a.Cell) (q X : KV 4) :=
  fixedZ (turn j c q X) (disc (cell b) q)

namespace Pal

variable (A : Pal s)
include A

lemma hol_turn (pt : q ∈ Glass.patch) :
    Hol (Function.uncurry (turn j c q)) (Set.univ ×ˢ disc (cell b) q) :=
  Hol.id.snd.add ((Hol.id.fst.sub
    ((A.hol_screen pt).comp Hol.id.snd fun _ hx => (mem_disc.mp hx.2).mono A.cell_pos)).linear
      (Matrix.mulVecLin _))

variable [ArcTheory]

lemma basin (pt : q ∈ Glass.patch) {X} (h : X ∈ disc (raw b) (j.a.screen c q)) :
    BasinZ (turn j c q X) (disc (cell b) q) := by
  refine BasinZ.of_hol (slice (A.hol_turn pt) X (fun _ hx => ⟨Set.mem_univ _, hx⟩))
    (p := -(100*b.d)+raw b) ?_ (by eprice [A.pos])
  intro x hx
  have k := (A.jfee (c := c) pt).mulVec ((mem_disc.mp h).price.sub
    ((A.error (c := c) pt hx).mono (by eprice [A.pos])))
  rw [← sub_add, sub_sub_sub_cancel_right, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (A.det pt), Matrix.one_mulVec] at k
  change Price _ (x + _ - q)
  rwa [add_comm x, add_sub_assoc]

lemma hol_back (pt : q ∈ Glass.patch) :
    Hol (back j c q) (disc (raw b) (j.a.screen c q)) :=
  hol_fixedZ_prod (fun _ => A.basin pt)
    ((A.hol_turn pt).mono (fun _ h => ⟨Set.mem_univ _, h.2⟩))

lemma range_back (pt : q ∈ Glass.patch) :
    Set.MapsTo (back j c q) (disc (raw b) (j.a.screen c q)) (disc (cell b) q) :=
  fun _ h => (A.basin pt h).mem

lemma sees (pt : q ∈ Glass.patch) {X} (h : X ∈ disc (raw b) (j.a.screen c q)) :
    j.a.screen c (back j c q X) = X := by
  have k := congrArg ((axis j c q) *ᵥ ·) (add_eq_left.mp (A.basin pt h).fixed)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (A.det pt),
      Matrix.one_mulVec, Matrix.mulVec_zero] at k
  exact (sub_eq_zero.mp k).symm

end Pal

/-! ### Lag -/

namespace Pal

variable (A : Pal s)
include A

lemma hol_tel : Hol (j.a.tel c y) (disc 0 q) :=
  slice (A.bells.hol c) y (fun _ _ => Set.mem_univ _)

lemma price_bell (clear : j.a.ClearTone c y) (pt : q ∈ Glass.patch) :
    Price (-reach b + -b.i 21) (j.a.bell c y q) := by
  have k := A.tar.base.price.smul
    (((clear.bell pt).mono (by eprice [A.pos])).add clear.blade)
  rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ A.tar.base.ne_zero, one_smul] at k
  exact k

lemma pitch_price (clear : j.a.ClearTone c y) (pt : q ∈ Glass.patch) :
    Price (-(100*b.d) + (-reach b + -b.i 21)) (pitch j c y q) := by
  have t : Price (-(100*b.d)) (axis j c q)⁻¹ᵀ := fun i r => A.jfee pt r i
  rw [pitch, ← Matrix.transpose_nonsing_inv]
  exact t.mulVec (A.price_bell clear pt)

lemma pitch_dot (pt : q ∈ Glass.patch) (v) :
    pitch j c y q ⬝ᵥ (axis j c q *ᵥ v) = j.a.bell c y q ⬝ᵥ v := by
  rw [pitch, show (plate j c).jac q = axis j c q from rfl, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv, Matrix.one_mulVec]
  rw [Matrix.det_transpose]
  exact A.det pt

lemma hol_lag (pt : q ∈ Glass.patch) :
    Hol (lag j c y q) (disc 0 q) :=
  A.hol_tel.sub (Hol.sum fun _ _ => (Hol.const _).mul
    (((A.hol_screen pt).sub (.const _)).apply _))

lemma margin : 0 < -(100*b.d) + (-reach b + -b.i 21) + (0+2*cell b) := by
  have k : 100*b.d + b.i 21 < 0.14*reach b := by eprice [A.pos]
  unfold cell
  linarith only [k]

variable [ArcTheory]

lemma glint (clear : j.a.ClearTone c y) (pt : q ∈ j.a.Stalls c) {x} (hx : x ∈ disc (cell b) q) :
    High 0 (j.a.tel c y x - j.a.tel c y q - j.a.bell c y q ⬝ᵥ (x-q)) := by
  rw [← A.bells.gradient]
  have bound := A.margin
  rw [zero_add, add_assoc] at bound
  refine (remainder A.hol_tel ?_ ((mem_disc.mp hx).mono A.cell_pos) (mem_disc.mp hx).price).high
    (bound.trans_le (add_le_of_nonpos_left (neg_nonpos.mpr
      (mul_nonneg (by norm_num) A.tar.d.le))))
  intro z hz
  refine A.hol_tel.price_sub_disc_of_dir ?_ hz mem_disc_self
  intro w hw
  rw [A.bells.gradient]
  exact (pair (A.price_bell clear (A.geo.layout.neighbors pt hw).1.1)
    (mem_disc.mp hz).price).mono (add_zero _).ge

lemma dim (clear : j.a.ClearTone c y) (pt : q ∈ j.a.Stalls c) {x} (hx : x ∈ disc (cell b) q) :
    lag j c y q x ∈ disc 0 (j.a.tel c y q) := by
  have k := (pair (A.pitch_price clear pt.1) (A.error (c := c) pt.1 hx)).high A.margin
  rw [dotProduct_sub, A.pitch_dot pt.1] at k
  rw [lag, mem_disc, sub_right_comm]
  have h := (A.glint clear pt hx).sub k
  rwa [sub_sub_sub_cancel_right] at h

lemma hol_glint [ElemTheory] (clear : j.a.ClearTone c y) (pt : q ∈ j.a.Stalls c) :
    Hol (fun x => KC.phase (lag j c y q x)) (disc (cell b) q) :=
  (hol_phase _).comp ((A.hol_lag pt.1).mono
    (fun _ hx => (mem_disc.mp hx).mono A.cell_pos)) (fun _ => A.dim clear pt)

/-! ### Physical resolution -/

variable [Wire] [ElemTheory]

lemma cart (p : Pattern s d c job l y z q) {f : SeatPoint → KC}
    (h : Hol (fun x => KC.phase (-j.a.tel c y x) * f (j.patron c d x)) (disc (mist b) q)) :
    Hol (fun X => KC.phase (-(pitch j c y q ⬝ᵥ (X - d.2.2))) * f (d.1, d.2.1, X))
      (disc (raw b) d.2.2) := by
  have k := (A.hol_glint (A.clear_y p) p.view.point.stalls).mul
    (h.mono (fun _ hx => (mem_disc.mp hx).mono A.cell_mist))
  rw [← p.view.point.screen]
  refine (k.comp (A.hol_back p.view.patch) (A.range_back p.view.patch)).congr fun X hX => ?_
  beta_reduce
  rw [← mul_assoc, ← KC.phase_add, lag, sub_add_eq_add_sub, add_neg_cancel, zero_sub, Jar.patron,
      A.sees p.view.patch hX]

lemma veil (p : Pattern s d c job l y z q) :
    Hol (fun X => KC.phase (-(pitch j c y q ⬝ᵥ (X - d.2.2))) * conj (s.dye (d.1, d.2.1, X) l))
      (disc (raw b) d.2.2) :=
  A.cart p (f := fun d => conj (s.dye d l)) (A.gauze p)

lemma screen [Size] [Socket] {F : Film b.page} (hf : s.canvas.Holds F)
    (p : Pattern s d c job l y z q) :
    Hol (fun X => KC.phase (-(pitch j c y q ⬝ᵥ (X - d.2.2))) * seat F (d.1, d.2.1, X) l)
      (disc (raw b) d.2.2) :=
  A.cart p (f := fun d => seat F d l) (A.misty hf p)

end Pal

/-! ## Slicing by clocks -/

variable [Size] [Socket] {F : Film b.page} (hf : s.canvas.Holds F)
variable {X : KV 4} {a : Air} {θ : K} {k : Spool b.page}

abbrev band (F : Film b.page) (a : Air) (k : Spool b.page) :=
  Clock.mode (fun q => F (a, q)) k

lemma stub_int (hk : CartInt k) : CartInt (stub k) :=
  let r := cartInt_decode.mp hk
  cartInt_prod.mpr ⟨r.1, r.2.1⟩

section
variable [FourierTheory] [IntegrationTheory]
include hf

lemma occupied (nz : band F a k X ≠ 0) :
    ∃ θ, seat F (a, θ, X) (stub k) ≠ 0 :=
  exists_seat_of_mode hf.regular.width.lifts nz

lemma hol_band {U : Set (KV 4)} {r : KV 4 → KC} {v : KV 4 → KV 4} (hk : CartInt k)
    (h : ∀ θ, Hol (fun x => r x * seat F (a, θ, v x) (stub k)) U) :
    Hol (fun x => r x * band F a k (v x)) U := by
  intro q aq m
  have freq := cartInt_k.mpr (cartInt_decode.mp hk).2.2
  have lift := hf.regular.width.lifts
  refine (((arc_iff_fourierCoeffZ ?_ ?_).mp (fun θ => h θ aq m)) _ freq).congr (fun _ _ => ?_)
  · exact fun _ _ => (LiftsOn.const _).mul (lifts_seat_angle lift _ _ _)
  · exact fun _ _ _ _ i => congrArg _ (periodic_seat hf.regular.loop _ _ _ _ _ i)
  · simp only [band, mode_seat lift, ← smul_eq_mul, fourierCoeffZ_smul, stub]

lemma thin_freq (hk : CartInt k) {w : ℝ}
    (width : ∀ t, Hol (fun θ => seat F (a, θ, X) (stub k)) (disc w t))
    (nz : band F a k X ≠ 0) :
    Price (-w) (chi k) := by
  rw [band, mode_seat hf.regular.width.lifts] at nz
  exact (hol_iff_fourierCoeffZ (lifts_seat_angle hf.regular.width.lifts _ _ _)
    (periodic_seat hf.regular.loop _ _ _)).mp width _ (cartInt_k.mpr (cartInt_decode.mp hk).2.2) nz

end

namespace Pal

variable (A : Pal s)
include A hf

lemma present (ne : l.1 ≠ 0) (hl : CartInt l)
    (h : ∃ x ∈ disc (raw b) X, seat F (a, θ, x) l ≠ 0) :
    s.Admits (a, θ, X) l := by
  obtain ⟨x, hx, nz⟩ := h
  have adm : s.Admits (a, θ, x) l := hf.carries hl nz
  obtain ⟨_, _, _, u⟩ := adm.entry ne
  refine (A.sturdy.small u.lit ?_).admits.mp adm
  exact mem_disc.mp (by
    rw [disc_prod, disc_prod (100*b.d) (a, θ, x).2]
    exact ⟨mem_disc_self, mem_disc_self, ((mem_disc.mp hx).mono A.raw_large).sub_symm⟩)

variable [Wire] [ElemTheory] [ArcTheory]

lemma fresh (ne : l.1 ≠ 0) (hl : CartInt l) {g : KV 4}
    (rate : s.Admits (a, θ, X) l → ∃ c job y z q,
      Pattern s (a, θ, X) c job l y z q ∧ pitch j c y q = (2*K.pi) • g) :
    Hol (fun x => KC.wave (-(g ⬝ᵥ (x - X))) * seat F (a, θ, x) l) (disc (raw b) X) := by
  by_cases h : ∃ x ∈ disc (raw b) X, seat F (a, θ, x) l ≠ 0
  · obtain ⟨_, _, _, _, _, p, eq⟩ := rate (A.present hf ne hl h)
    simpa only [eq, smul_dotProduct, smul_eq_mul, KC.wave, mul_neg] using A.screen hf p
  push Not at h
  exact (Hol.const 0).congr fun x hx => by beta_reduce; rw [h x hx, mul_zero]

end Pal

/-! ## Looking through windows -/

variable {f : Fresnel j} {v : Vignette j}

abbrev still (F : Film b.page) (a : Air) (θ : K) (l : Ticket b.page) (X) :=
  seat F (a, θ, X) l

/-- Hall palette plus window optics. -/
structure Booking (f : Fresnel j) (v : Vignette j) (s : Show j) extends Pal s where
  dpy : Display f v

omit [Size] [Socket] in
lemma stalls (h : q ∈ seats j c e) : q ∈ j.a.Stalls c := by
  unfold Anchor.seats at h
  split at h
  · exact h.1.1
  exact h.1

omit [Size] [Socket] in
lemma carrier (f : Fresnel j) :
    ((f.box.window c l).e q)⁻¹ = KC.phase (-j.a.tel c (receipt l.1) q) :=
  (KC.phase_neg _).symm

lemma temp (D : Display f v) (r : Anchor j c job l.1) (hl : CartInt l) (one : l.1.Single) :
    f.Tempered c l :=
  (D.ready.appears r).tempered one hl rfl

namespace Booking

variable (A : Booking f v s)
include A

lemma anchor (ne : e ≠ 0) (u : s.Entry d c job e y) : Anchor j c job e :=
  ⟨ne, _, A.ok, _, _, u⟩

lemma located (r : Anchor j c job l.1) (pt : j.Point c d q)
    (pay : s.Admits d l) : ∃ y, s.Entry d c job l.1 y := by
  obtain ⟨_, _, _, u⟩ := pay.entry r.1
  obtain ⟨_, p⟩ := A.exists_box u.toActive
  obtain ⟨h, k⟩ := A.dpy.locator.anchor r
  obtain ⟨h', k'⟩ := A.dpy.locator.anchor (A.anchor r.1 u)
  obtain rfl := k.symm.trans k'
  obtain rfl := A.dpy.locator.single h h' pt.stalls.1 p.patch (pt.screen.trans p.point.screen.symm)
  exact ⟨_, u⟩

lemma pair (r : Anchor j c job l.1) (one : l.1.Single) (pt : j.Point c d q)
    (pay : s.Paid d l) :
    Pattern s d c job l (Aurora.receipt l.1) (Slate.copy (Aurora.receipt l.1)) q ∧
    j.g.Range b.f (echoG l) := by
  obtain ⟨_, u⟩ := A.located r pt pay.toAdmits
  obtain ⟨job_eq, eq, sp⟩ := (A.dpy.fanfare.grammar A.ok).single u one
  subst job
  have leg : s.Entry d c _ l.1 (l.1.point.put l.1.phrase) := Eq.mp
    (congrArg (fun e => s.Entry d c l.1.point.node.job e (l.1.point.put l.1.phrase)) eq) sp.entry
  rw [echoG, Aurora.receipt, ite_eq_left one]
  exact ⟨⟨pay.toAdmits, A.box pt, .inl ⟨leg, rfl⟩⟩, pay.fee leg⟩

include hf

lemma paid (hl : CartInt l) (nz : seat F d l ≠ 0) : s.Paid d l :=
  A.dpy.fanfare.fullFare A.ok hf hl nz

lemma check (r : Anchor j c job l.1) (hl : CartInt l) (h : q ∈ seats j c l.1)
    (a : Air) (θ : K) {w : ℝ} (hw : 0 ≤ w) (m : KV 4 → KC)
    (test : ∀ x ∈ seats j c l.1, s.Paid (a, θ, j.a.screen c x) l →
      Hol (fun z => m z * still F a θ l (j.a.screen c z)) (disc w x)) :
    Hol (fun z => m z * still F a θ l (j.a.screen c z)) (disc w q) := by
  by_cases k : ∃ x ∈ disc w q, still F a θ l (j.a.screen c x) ≠ 0
  · obtain ⟨x, hx, nz⟩ := k
    rw [← disc_eq hx]
    exact test x (A.dpy.wide r q h ((mem_disc.mp hx).mono hw)) (A.paid hf hl nz)
  push Not at k
  exact (Hol.const 0).congr fun x hx => by beta_reduce; rw [k x hx, mul_zero]

variable [Wire] [ElemTheory]

lemma annealed (r : Anchor j c job l.1) (hl : CartInt l) (one : l.1.Single)
    (a : Air) (θ : K) : f.Annealed c l (still F a θ l) where
  mute k _ h := not_not.mp fun nz =>
    k (A.pair r one ⟨stalls h, rfl⟩ (A.paid hf hl nz)).2
  glaze cost _ h := by
    have t := temp A.dpy r hl one
    have hw : b.i 50 ≤ f.spread c l := le_trans (by eprice [A.pos]) (t.spread cost)
    simp only [carrier]
    refine A.check hf r hl h a θ (A.pos_i50.trans hw) _ (fun x hx pay => ?_)
    have p := (A.pair r one ⟨stalls hx, rfl⟩ pay).1
    exact A.air hf p hw (t.plane cost hx a fun z hz =>
      A.shines_rest (A.again p ((mem_disc.mp hz).mono hw)))

lemma soft (r : Anchor j c job l.1) (hl : CartInt l)
    (a : Air) (θ : K) : (f.box.window c l).Soft (still F a θ l) := by
  by_cases one : l.1.Single
  · exact (temp A.dpy r hl one).soft (A.annealed hf r hl one a θ)
  have free : ¬OnRail l := fun k => one k.1
  have w : mist b ≤ (f.box.window c l).rate := by
    change mist b ≤ if OnRail l then 0.06*b.d else b.d*b.page.v 12.1
    rw [ite_eq_right free]
    eprice [A.pos]
  intro q h
  simp only [carrier]
  rw [Aurora.receipt, ite_eq_right one]
  refine (A.check hf r hl h a θ A.mist_pos _ (fun x hx pay => ?_)).mono
    (fun _ k => (mem_disc.mp k).mono w)
  exact A.misty hf (z := 0) (job := job) (c := c) (l := l) (d := (a, θ, _))
    ⟨pay.toAdmits, A.box ⟨stalls hx, rfl⟩, .inr
      ⟨A.located r ⟨stalls hx, rfl⟩ pay.toAdmits, rfl, rfl⟩⟩

variable [FourierTheory] [IntegrationTheory]

lemma amber (r : Anchor j c job (eh k)) (hk : CartInt k) (one : (eh k).Single)
    (a : Air) : f.Annealed c (stub k) (band F a k) where
  mute cost _ h := not_not.mp fun nz =>
    let ⟨θ, q⟩ := occupied hf nz
    q ((A.annealed hf r (stub_int hk) one a θ).mute cost h)
  glaze cost _ h := hol_band hf hk (fun θ => (A.annealed hf r (stub_int hk) one a θ).glaze cost h)

lemma soft_band (r : Anchor j c job (eh k)) (hk : CartInt k)
    (a : Air) : (f.box.window c (stub k)).Soft (band F a k) :=
  fun q h => hol_band hf hk (fun θ => A.soft hf r (stub_int hk) a θ q h)

end Booking

/-! ## Fresh seats -/

namespace Booking

variable (A : Booking f v s)
include A

variable [Wire] [ElemTheory] [ArcTheory]

lemma drizzle : s.Drizzle where
  pose a θ _ lit _ g m := A.glitter.pose (d₀ := (a, θ, _)) lit
    ((Arc.const _).pair ((Arc.const _).pair g))
    (by
      intro t ht
      rw [disc_prod, disc_prod _ (a, θ, _).2]
      exact ⟨mem_disc_self, mem_disc_self, ((mem_disc.mp (m ht)).mono
        (A.raw_large.trans (by eprice [A.pos])))⟩)
  twist _ _ _ _ _ _ u adm pt := by
    simp only [neg_dotProduct]
    exact (A.veil ⟨adm, A.box pt, .inl ⟨u, rfl⟩⟩).mono
      fun _ hx => (mem_disc.mp hx).mono (by eprice [A.pos])

include hf

lemma fresh_still (hl : CartInt l) (ne : l.1 ≠ 0) (a : Air) (θ : K) :
    Weather.FreshEH v.lightbox l.1 (still F a θ l) where
  support _ k :=
    let ⟨_, _, _, u⟩ := (A.paid hf hl k).entry ne
    ⟨ne, _, A.ok, _, _, _, _, u, rfl⟩
  hol _ _ := A.fresh hf ne hl fun adm => by
    obtain ⟨_, _, _, u⟩ := adm.entry ne
    obtain ⟨_, pt⟩ := A.exists_box u.toActive
    refine ⟨_, _, _, _, _, ⟨adm, pt, .inr ⟨⟨_, u⟩, rfl, rfl⟩⟩, ?_⟩
    rw [show v.lightbox.grad _ _ = _ from A.dpy.focus.grad A.ok u ne pt.point,
        smul_inv_smul₀ (mul_ne_zero (by norm_num) K.pi_pos.ne')]

lemma fresh_band [FourierTheory] [IntegrationTheory] (hk : CartInt k) (ne : eh k ≠ 0)
    (a : Air) : Weather.FreshEH v.lightbox (eh k) (band F a k) where
  support _ nz :=
    let ⟨θ, t⟩ := occupied hf nz
    (A.fresh_still hf (stub_int hk) ne a θ).support _ t
  hol _ m := hol_band hf hk fun θ => (A.fresh_still hf (stub_int hk) ne a θ).hol _ m

end Booking

/-! ## Range and face -/

namespace Booking

variable (A : Booking f v s)
include A hf

lemma angle (ne : l.1 ≠ 0) (hl : CartInt l) :
    Hol (fun θ' => seat F (a, θ', X) l) (disc (Entropy.ceiling b) θ) := by
  by_cases k : ∃ τ ∈ disc (Entropy.ceiling b) θ, seat F (a, τ, X) l ≠ 0
  swap
  · push Not at k
    exact (Hol.const 0).congr fun x hx => (k x hx).symm
  obtain ⟨τ, hτ, nz⟩ := k
  rw [← disc_eq hτ]
  have adm := (A.paid hf hl nz).toAdmits
  obtain ⟨_, _, _, u⟩ := adm.entry ne
  intro x g m
  let d := fun t => (a, x t, X)
  have gd : Arc d := (Arc.const _).pair (g.pair (.const _))
  have md : Set.MapsTo d delta (disc (Entropy.ceiling b) (a, τ, X)) := by
    rw [disc_prod, disc_prod _ (a, τ, X).2]
    exact fun _ ht => ⟨mem_disc_self, m ht, mem_disc_self⟩
  have pose := A.glitter.pose u.lit gd
    (fun _ ht => (mem_disc.mp (md ht)).mono (by eprice [A.pos]))
  refine ((arc_conj (A.glitter.dye u.lit adm gd md)).mul (tunes hf hl pose)).congr fun t _ => ?_
  change _ * (_ * seat F (d t) l) = seat F (d t) l
  by_cases z : seat F (d t) l = 0
  · rw [z, mul_zero, mul_zero]
  rw [← mul_assoc, A.dye_unit A.warm (A.paid hf hl z).toAdmits, one_mul]

lemma seat_face (ne : l.1 ≠ 0) (hl : CartInt l) (nz : seat F d l ≠ 0) : d.2.2 ∈ face j l.1 :=
  let ⟨_, _, _, u⟩ := (A.paid hf hl nz).entry ne
  let ⟨_, p⟩ := A.exists_box u.toActive
  ⟨_, _, A.anchor ne u, _, A.dpy.valid.seats A.ok u ne p.point, p.point.screen⟩

variable [FourierTheory] [IntegrationTheory]

lemma band_face (ne : eh k ≠ 0) (hk : CartInt k) (nz : band F a k X ≠ 0) :
    X ∈ face j (eh k) :=
  let ⟨_, h⟩ := occupied hf nz
  A.seat_face hf ne (stub_int hk) h

lemma has (ne : eh k ≠ 0) (hk : CartInt k) (nz : band F a k ≠ 0) : f.plan.Has k := by
  obtain ⟨_, h⟩ := Function.ne_iff.mp nz
  obtain ⟨_, p⟩ := occupied hf h
  exact ⟨hk, ne, (cartInt_decode.mp hk).2.2,
    thin_freq hf hk (fun _ => A.angle hf ne (stub_int hk)) h, _, A.ok, _, A.paid hf (stub_int hk) p⟩

end Booking

lemma onFace (D : Display f v) {g : KV 4 → KC} (h : ∀ x, g x ≠ 0 → x ∈ face j (eh k)) :
    f.plan.OnFace k g :=
  fun _ hx => (D.off_face _ hx).mono fun z hz => not_not.mp fun nz => hz (h z nz)

lemma mode_osc [FourierTheory] (ne : eh k ≠ 0) (hk : CartInt k) (Y : Spool b.page × KV 4 → KC) :
    Clock.mode (Clock.osc Y) k = Clock.mode Y k := by
  rw [Clock.osc, Clock.mode_sub]
  funext x
  change Clock.mode Y k x - fourierCoeffZ (fun _ => Clock.mean Y x) k = _
  rw [fourierCoeffZ_const _ hk, ite_eq_right (show k ≠ 0 by rintro rfl; exact ne rfl), sub_zero]

lemma Booking.illuminated [Wire] [ElemTheory] [FourierTheory] [IntegrationTheory]
    (A : Booking f v s) (horn buzz) : Illuminated ⟨f.plan, horn, buzz⟩ s where
  extra a _ g k hk h one _ _ r := by
    rw [mode_osc h.1 hk]
    exact A.amber g r hk one a
  fine a k hk ne _ g :=
    ⟨A.has g ne hk,
     onFace A.dpy fun _ => A.band_face g ne hk,
     by rintro _ ⟨_, _, r, rfl⟩; exact A.soft_band g r hk a⟩
  face a θ k hk ne _ g := onFace A.dpy fun _ => A.seat_face g ne (stub_int hk)

/-! ## Annealing under linear operations and driving a field -/

section
omit [Size] [Socket]

lemma annealed_zero : f.Annealed c l 0 where
  mute _ _ _ := rfl
  glaze _ _ _ := by simpa only [Pi.zero_apply, mul_zero] using Hol.const 0

lemma annealed_sub {g h} (u : f.Annealed c l g) (w : f.Annealed c l h) : f.Annealed c l (g - h) where
  mute k _ p := by rw [Pi.sub_apply, u.mute k p, w.mute k p, sub_self]
  glaze k _ p := by simpa only [Pi.sub_apply, mul_sub] using (u.glaze k p).sub (w.glaze k p)

lemma annealed_smul (t : KC) {g} (u : f.Annealed c l g) : f.Annealed c l (t • g) where
  mute k _ p := by rw [Pi.smul_apply, u.mute k p, smul_zero]
  glaze k _ p := ((Hol.const t).mul (u.glaze k p)).congr fun _ _ => mul_left_comm ..
end

lemma track (D : Display f v) (r : Anchor j c job l.1) (hl : CartInt l) {Y : MF}
    (lift : Lifts Y) (ann : l.1.Single → ∀ i j, f.Annealed c l (fun X => Y X i j)) :
    let w := f.box.window c l
    ∀ ⦃U⦄, U ⊆ w.S → (∀ z ∈ U, disc 0 z ⊆ U) → w.Closed U →
      ∀ ⦃p⦄, w.Weight U p Y → w.Tracks U p Y := by
  intro w
  by_cases one : l.1.Single
  · exact (temp D r hl one).tracks lift (ann one)
  have no : w.secular ≠ true := fun sec => one (of_decide_eq_true sec)
  exact fun _ _ _ _ _ _ => ⟨fun k => (no k).elim, fun k => (no k).elim⟩

lemma Booking.sensitive [Wire] [ElemTheory] [FourierTheory] (A : Booking f v s) :
    f.box.Sensitive s where
  soft g hf _ _ _ hl r := A.soft hf r hl
  tracks Y g c _ l hl r a θ p := by
    refine track A.dpy r hl ?_ ?_ Set.Subset.rfl (A.dpy.wide r) (A.dpy.closed r) (p := p)
    · have lift : Lifts Y := .matrix fun i j => (g i j).regular.width.lifts
      exact (((LiftsOn.const a).pair ((LiftsOn.const θ).pair .id)).pair (.const l)).post
        (lifts_seat lift)
    · intro one i j
      simp only [stillFrame, seat_entry]
      exact A.annealed (g i j) r hl one a θ

/-! ## The plan -/

omit [Size] [Socket] in
lemma reverse [Wire] (A : Hall.Adapted s) (pay : s.Paid d l) : s.Paid d (-l) where
  toAdmits := A.neg pay.toAdmits
  thin h := by
    obtain ⟨_, _, k⟩ := pay.thin h
    exact ⟨_, _, fun _ p q => ⟨neg_eq_zero.mpr (k _ p q).1, neg_eq_zero.mpr (k _ p q).2⟩⟩
  range k := (pay.range (neg_eq_zero.mp k)).neg
  fee c job r x u := by
    have v : s.Entry d c job l.1 (r.put (-x)) := by
      simpa only [map_neg, Prod.fst_neg, neg_neg] using u.neg
    simpa only [map_neg, Prod.snd_neg, neg_sub', neg_neg] using (pay.fee v).neg

def book [Pane.Factory] (h : Hall j) (warm : Warm j) (D : Display f v)
    (hs : s.Sound) : Booking f v s :=
  ⟨⟨h.adapt hs, D.prelude.glitter hs, warm, D.prelude.usher.sturdy hs,
    fun _ => Pane.Factory.plate (D.ready.plate _)⟩, D⟩

/-- Softness through windows from local optics and guided Hall. -/
public theorem weave [ClockTheory] [Pane.Factory]
    [ArcTheory] [ElemTheory] [Wire] [FourierTheory] [IntegrationTheory]
    (h : Hall j) (warm : Warm j) (D : Display f v) : Weave f v where
  bounded := (ClockTheory.weight_bounded D.fanfare.weight).of_subset fun _ hz => hz.2
  neg := by
    rintro _ ⟨hk, ne, i, p, _, hs, _, u⟩
    exact ⟨hk.neg, neg_ne_zero.mpr ne, i.neg, p.neg, _, hs, _, reverse (h.adapt hs) u⟩
  extra_void _ void _ hk k _ _ _ _ := by
    rw [void _ ⟨hk, k⟩]
    exact annealed_zero
  extra_sub u t _ hk k one _ _ r := by
    rw [Clock.mode_sub]
    exact annealed_sub (u hk k one r) (t hk k one r)
  extra_smul c _ u _ hk k one _ _ r := by
    rw [Clock.mode_smul]
    exact annealed_smul c (u hk k one r)
  tracks := by
    rintro Y lift ext k hk _ ⟨_, _, r, rfl⟩ _ sub wide closed _ bill
    refine track D r (stub_int hk.1) (ClockTheory.lifts_mode lift k) ?_ sub wide closed bill
    intro one i j
    simp only [Clock.mode_entry]
    exact ext i j hk.1 hk.2 one r
  drizzle _ hs := (book h warm D hs).drizzle
  sensitive _ hs := (book h warm D hs.sound).sensitive
  illuminated _ hs := (book h warm D hs.sound).illuminated
  seat _ hs _ hl ne _ g := (book h warm D hs.sound).fresh_still g hl ne
  mode _ hs _ hk ne _ g := (book h warm D hs.sound).fresh_band g hk ne

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weft
