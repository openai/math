module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Droit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Coord
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Pairing at a mixed coordinate

Interface erasing everything except what we need numerically.
* Meeting: a deal with wages indexed by two pole orbits.
* Paid: Successful caliper (for a given beam scale), including quoting power.
* Stamp: Paid on both slots + mass formula at the widths of the beams.
* Race: Richness for velocity (issue Stamps at all sufficiently high scales).

There is no claim that we test every pair of paid calipers against one another.
Later, at a principal station, we also want more concrete calipers,
usable at a single specified scale and for sensing.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Aero Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]


universe t
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {Y X : Galaxy g K} {q p : Pole g K}

open scoped Ac

/-- One slot's comparators. The orientation is y (back), x (front). -/
structure Track (S : Ac.{0}) [Tensor S] [Abel S] [Measured S]
    (X : Galaxy g K) (p : Pole g K) where
  hall : Hall.{t} S
  pay : (p.orbit X).V →ₗ[ℂ] (hall.cat → ℂ)

/-- A deal with wage comparators. -/
structure Meeting (S : Ac.{0}) [Tensor S] [Abel S] [Measured S]
    (M : Type)
    (Y X : Galaxy g K) (q p : Pole g K) where
  back : Track.{t} S Y q
  front : Track.{t} S X p
  deal : Deal back.hall front.hall M

variable (bank : Bank S) (Ω : M) (s : Droit)

/-- For this meeting we can issue quotes for any warranted pay,
on this particular caliper. -/
def Track.Paid (m : Track S X p) (wx : Aero.Budget X) (v : Vista g K) (x : Spark g)
    (n : ℕ) (cal : Caliper s.blade m.hall) : Prop :=
  ∀ {L : ℝ}, 0 < L → ∀ u, wx p v x u n L → cal.Quotes bank (m.pay u) (100 * L)

/-- All mixer colors can be taken out of this region (a union over all fresh
poles and available sites at that pole). We use *either* pole of the pilot. -/
def porch (v : Vista g K) (z : g.clock.Color) : Prop :=
  ∃ (p : Pole g K) (k : g.d.High → ℤ) (x : Spark g), p.Site k v ∧ x.Short ∧
    ∃ i, (p.atLag k x).colors i = z

lemma porch_fits {v : Vista g K} {z} (h : porch v z) : v.Fits z := by
  obtain ⟨p,k,x,hk,hx,i,rfl⟩ := h
  exact (hk.plain hx i).vista

lemma porch_all {v : Vista g K} {k} (h : p.Site k v) {x : Spark g} (hx : x.Short) :
    (p.atLag k x).All (porch v) :=
  fun i => ⟨_,_,_,h,hx,i,rfl⟩

lemma porch_box {b : Spark g} {a : Pilot q p} (h : a.Valid b) :
    (a.box b).All (porch a.v) :=
  porch_all h.left h.short

namespace Meeting

variable (wy : Aero.Budget Y) (wx : Aero.Budget X) (b : Spark g) (a : Pilot q p)
    (m : Meeting.{t} S M Y X q p)

def score : Form Y X q p :=
  (m.deal.color bank Ω).compl₁₂ m.back.pay m.front.pay

def record : Form Y X q p :=
  (s.unit b)⁻¹ • m.score bank Ω

lemma recorded (u z) :
    s.unit b * m.record bank Ω s b u z = m.score bank Ω u z :=
  mul_inv_cancel_left₀ (s.unit_ne b) _

variable {w : Coord g}

abbrev mass (v : Vista g K) (hub : Spark g) (L : g.clock.Jump → ℝ) :=
  s.vol * g.clock.ctRR v.r (speed hub) L 1

/-- Compare beams from the two test sparks, at a given scale. -/
structure Stamp {y x : Spark g} (ry : Swatch.Beam y w.y) (rx : Swatch.Beam x w.x)
    (n : ℕ) (my : Caliper s.blade m.back.hall) (mx : Caliper s.blade m.front.hall) : Prop where
  paidY : m.back.Paid bank s wy a.v y n my
  paidX : m.front.Paid bank s wx a.v x n mx
  loaded (i j) : m.deal.mass (my.tile i) (mx.tile j) Ω =
    mass s a.v (a.box b) (w.x.Length (rx.width (s.blade.stopco n j)) +
      w.y.Length (ry.width (s.blade.stopco n i)))

/-- Stamp testing capability at this mixer. -/
structure Race (w : Coord g) : Prop where
  plays : m.deal.Plays bank
  stamp {y x : Spark g} (hy : y.All (porch a.v)) (hx : x.All (porch a.v))
    (ys : y.slot = b.twin.slot) (xs : x.slot = b.slot)
    (yl : y.swatch ≤ w.y) (xl : x.swatch ≤ w.x)
    (ry : Swatch.Beam y w.y) (rx : Swatch.Beam x w.x) :
    ∀ᶠ n : ℕ in atTop, ∃ my mx,
      m.Stamp bank Ω s wy wx b a (w := w) ry rx n my mx

variable {bank Ω s wy wx b a m} {y x : Spark g}

omit [GeneralizedBooleanAlgebra M] in
lemma Stamp.load {ry : Swatch.Beam y w.y} {rx : Swatch.Beam x w.x}
    {n my mx} (h : m.Stamp bank Ω s wy wx b a (w := w) ry rx n my mx) :
    Hourglass.Loaded s.blade a.v.r (speed (a.box b)) s.vol (light x) (light y)
      m.deal Ω n my mx := by
  intro i j
  rw [h.loaded,rx.full,ry.full,Hourglass.ray,smul_add,smul_smul,smul_smul]
  simp only [Plate.stopco, Rat.cast_mul, Rat.cast_natCast]
  rfl

end Meeting

structure Balance (g : Config F) : Prop where
  even : Even (∑ i, g.clock.dim (.inl i))
  double : g.clock.totalDim = g.clock.totalDim/2 + g.clock.totalDim/2

namespace Meeting

variable [TensorMeasured S] [ValueAPI.{max t 1,max t 1}] [PlotAPI.{max t 1,max t 1,max t 1}]
    {bank Ω s} {wy : Aero.Budget Y} {wx : Aero.Budget X} {b : Spark g} {a : Pilot q p}
    {m : Meeting.{t} S M Y X q p}

lemma Race.bound (bal : Balance g) {w : Coord g} (hw : w.xy.All (porch a.v))
    (h : m.Race bank Ω s wy wx b a w)
    {y x : Spark g} (hy : y.All (porch a.v)) (hx : x.All (porch a.v))
    (ys : y.slot = b.twin.slot) (xs : x.slot = b.slot)
    (yl : y.swatch ≤ w.y) (xl : x.swatch ≤ w.x)
    {u z Ly Lx} (ypos : 0 < Ly) (xpos : 0 < Lx)
    (ya : wy.All q a.v y u Ly) (xa : wx.All p a.v x z Lx) :
    ‖m.record bank Ω s b u z‖ ≤ s.dial.c * Lx * Ly * s.dial.m.rho a.v.r y x := by
  rw [s.rho]
  refine Hourglass.reading (Ω := Ω) (ψ := m.back.pay u) (χ := m.front.pay z)
    bal.even (g.clock.speed_pos (a.box b).center) bal.double h.plays
    ?_ s.ne (g.clock.kappa_pos _ (g.clock.speed_pos _)) ?_
  · have rat : w.xy.Rational := fun i hi => (porch_fits (hw i hi)).rat
    obtain ⟨ry⟩ := Swatch.exists_beam yl (rat.mono w.right)
    obtain ⟨rx⟩ := Swatch.exists_beam xl (rat.mono w.left)
    filter_upwards [h.stamp hy hx ys xs yl xl ry rx,eventually_gt_atTop 0] with n hn pos
    obtain ⟨_,_,k⟩ := hn
    exact ⟨_,_,k.load,k.paidY (by positivity) u (ya n pos),k.paidX (by positivity) z (xa n pos)⟩
  · rw [show g.clock.speed _ = speed (a.box b) from rfl, box_gain]
    exact m.recorded ..

end Meeting

namespace Meeting

variable (wy : Aero.Budget Y) (wx : Aero.Budget X) (b : Spark g) (a : Pilot q p)
    (m : Meeting.{t} S M Y X q p)

/-- This score can be read on every enlargement (above the principal).
No particular choice of enlargement chamber is demanded. -/
def Tour : Prop :=
  ∀ w : Coord g, w.In (a.box b) (porch a.v) →
    ∃ h : Meeting.{t} S M Y X q p,
      h.Race bank Ω s wy wx b a w ∧ m.score bank Ω = h.score bank Ω

def Row : Prop :=
  ∀ z, m.score bank Ω (q.orbit Y).z z = s.unit b * (p.orbit X).row z

structure Qualified : Prop where
  plays : m.deal.Plays bank
  tour : m.Tour bank Ω s wy wx b a
  row : m.Row bank Ω s b

variable [TensorMeasured S] [ValueAPI.{max t 1,max t 1}] [PlotAPI.{max t 1,max t 1,max t 1}]
    {bank Ω s wy wx b a m}

lemma Qualified.safe (bal : Balance g) (valid : a.Valid b)
    (h : m.Qualified bank Ω s wy wx b a) :
    Safe wy wx b s.dial a (m.record bank Ω s b) where
  row z := by
    apply mul_left_cancel₀ (s.unit_ne b)
    rw [recorded,h.row]
  bound := by
    intro y x fy fx l k hl hk u z Ly Lx py px ya xa
    have Y' := porch_all hl fy.short
    have X' := porch_all hk fx.short
    obtain ⟨w,hw,_,xl,yl⟩ := (Coord.home_in (porch_box valid)).enlarge
      (u := p.atLag k x) (v := q.atLag l y)
      fx.slot fy.slot X' Y' fx.disjoint fy.disjoint
    obtain ⟨m',h',eq⟩ := h.tour w hw
    have : m.record bank Ω s b = m'.record bank Ω s b := by unfold record; rw [eq]
    rw [this]
    exact h'.bound bal hw.all Y' X' fy.slot fx.slot yl xl py px ya xa

lemma Qualified.heard (bal : Balance g) (valid : a.Valid b)
    (h : m.Qualified bank Ω s wy wx b a)
    {u z} (signal : Signal wy wx b s.dial a u z) :
    s.threshold b ≤ ‖m.deal.color bank Ω (m.back.pay u) (m.front.pay z)‖ :=
  s.opened b (signal _ (h.safe bal valid)) (recorded ..).symm

lemma test (bal : Balance g)
    (h : ∀ {q p : Pole g K} (a : Pilot q p), a.Valid b → a.Full Y X →
      ∃ m : Meeting.{t} S M Y X q p, m.Qualified bank Ω s wy wx b a) :
    Test wy wx b s.dial := by
  intro q p a v f
  obtain ⟨_,r⟩ := h a v f
  exact ⟨_,r.safe bal v⟩

end Meeting
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
