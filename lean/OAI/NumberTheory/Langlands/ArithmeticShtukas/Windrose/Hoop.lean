module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Bridle

/-!
# Beam trials

The measurements we actually need in a meeting.

* In each track: any allowed beam shot at any approved scale.
* Shots give calipers
  * warrant implication for every price budget,
  * and, regardless of budgets, the wages are quotable here.
* Every such shot gives genuine tiles (wearing marks of their widths).
* Mass law for those marks.

This allows using shots independently (especially at a sensor)
without planning the rest of the trial at the same time.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Aero Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

section

variable (s : Droit) (v : Vista g K)

/-- Sparking with a beam, say on x track:
a spark and relighting in x, at a scale:
the spark need not be x's own home spark. -/
structure Shot (x : Swatch g) where
  test : Spark g
  ray : Swatch.Beam test x
  n : ℕ

namespace Shot

variable {x : Swatch g} (t : Shot x)

/-- Width demanded. -/
abbrev width (i) := t.ray.width (s.blade.stopco t.n i)

/-- Price. -/
abbrev rate := t.ray.rate s.fee t.n

structure Ready (cutoff : ℚ) (slot : ℕ) : Prop where
  same : t.test.slot = slot
  le : t.test.swatch ≤ x
  area : t.test.All (porch v)
  pos : 0 < t.n
  fits : ∀ i j, cutoff ≤ t.width s i j

def main (b : Spark g) (n : ℕ) : Shot b.swatch :=
  ⟨b,.unit b,n⟩

variable {s v t} {c : ℚ} {slot : ℕ} {u : Spark g}

lemma main_ready (area : u.All (porch v)) {n} (h : s.blade.Wishes c n) :
    (main u n).Ready s v c u.slot := by
  refine ⟨rfl,le_rfl,area,h.1,fun i j => ?_⟩
  change c ≤ (Swatch.Beam.unit u).width (s.blade.stopco n i) j
  rw [Swatch.Beam.size]
  exact h.2 i

lemma Ready.paid (h : t.Ready s v c slot) :
    t.rate s ∈ x.shape.cone.tube :=
  t.ray.ready s.fee_pos h.pos

lemma Ready.light (h : t.Ready s v c slot) (i j) : 0 < t.width s i j :=
  t.ray.positive (s.blade.stopco_pos h.pos i) j

lemma Ready.mono (h : t.Ready s v c slot) {d} (l : d ≤ c) :
    t.Ready s v d slot :=
  { h with fits := fun i j => l.trans (h.fits i j) }

lemma eventually_ready (s : Droit) (c)
    (hu : u.All (porch v)) (slotU : u.slot = slot) (le : u.swatch ≤ x)
    (r : Swatch.Beam u x) :
    ∀ᶠ n in atTop, (Shot.mk u r n).Ready s v c slot := by
  filter_upwards [eventually_gt_atTop 0,r.fits s.blade c] with n p q
  exact ⟨slotU,le,hu,p,q⟩

end Shot

end

universe t
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {Y X : Galaxy g K} {q p : Pole g K}


variable (bank : Bank S) (Ω : M) (s : Droit)
    (wy : Aero.Budget Y) (wx : Aero.Budget X) (b : Spark g) (a : Pilot q p)

namespace Track

def Cap (m : Track S X p) (price : Price m.hall.cat) (z : (p.orbit X).V) (L : ℝ) : Prop :=
  ∀ i, ‖m.pay z i‖ ≤ L * price.mass i

/-- Promise to quote, given local control by the price. -/
def Honor (m : Track S X p) (cal : Caliper s.blade m.hall) : Prop :=
  ∀ z, ∀ ⦃L⦄, 0 < L → m.Cap cal.price z L →
    cal.Quotes bank (m.pay z) (100 * L)

structure Hoop (x : Swatch g) (s : Droit) (m : Track S X p) where
  tag : (x.shape → ℚ) → m.hall.ix → Prop
  offers : Shot x → Caliper s.blade m.hall → Prop

namespace Hoop

variable {s} {x : Swatch g} {m : Track S X p}
    (r : Hoop x s m) (v : Vista g K) (cutoff : ℚ) (slot : ℕ)

/-- Issuance and width stamps. -/
structure Round : Prop where
  issues ⦃t : Shot x⦄ : t.Ready s v cutoff slot → ∃ cal, r.offers t cal
  tagged ⦃t : Shot x⦄ : t.Ready s v cutoff slot → ∀ ⦃cal⦄, r.offers t cal →
    ∀ i, r.tag (t.width s i) (cal.tile i)

/-- Local calibration. -/
def Cleared : Prop :=
  ∀ ⦃t : Shot x⦄, t.Ready s v cutoff slot → ∀ ⦃cal⦄, r.offers t cal →
    m.Honor bank s cal ∧ ∀ z, ∃ L, 0 < L ∧ m.Cap cal.price z L

/-- Budget guaranteed locally. -/
def Protected : Prop :=
  ∀ ⦃t : Shot x⦄, t.Ready s v cutoff slot → ∀ ⦃cal⦄, r.offers t cal →
    ∀ ⦃z L⦄, 0 < L → wx p v t.test z t.n L → m.Cap cal.price z L

/-- Single track law. -/
structure Good : Prop extends r.Round v cutoff slot where
  cleared : r.Cleared bank v cutoff slot
  safe : r.Protected wx v cutoff slot

variable {bank wx r v cutoff slot}

lemma Good.paid (h : r.Good bank wx v cutoff slot)
    {t : Shot x} (ht : t.Ready s v cutoff slot) {cal} (f : r.offers t cal) :
    m.Paid bank s wx v t.test t.n cal :=
  fun p z w => (h.cleared ht f).1 z p (h.safe ht f p w)

lemma Good.lit_of_shot (h : r.Good bank wx v cutoff slot)
    {t : Shot x} (ht : t.Ready s v cutoff slot) : m.Lit bank :=
  let ⟨_,f⟩ := h.issues ht
  let ⟨hon,lim⟩ := h.cleared ht f
  fun z => let ⟨_,p,k⟩ := lim z; (hon z p k).lit

lemma Good.lit (h : r.Good bank wx v cutoff slot) {u : Spark g}
    (area : u.All (porch v)) (same : u.slot = slot) (le : u.swatch ≤ x) (rat : x.Rational) :
    m.Lit bank :=
  let ⟨ray⟩ := Swatch.exists_beam le rat
  let ⟨_,k⟩ := (Shot.eventually_ready s cutoff area same le ray).exists
  h.lit_of_shot k

end Hoop
end Track

namespace Meeting

structure Hoops (w : Coord g) (s : Droit) (m : Meeting S M Y X q p) where
  back : Track.Hoop w.y s m.back
  front : Track.Hoop w.x s m.front

namespace Hoops

variable {s} {w : Coord g} {m : Meeting.{t} S M Y X q p}
    (r : Hoops w s m)

def Account : Prop :=
  ∀ ⦃y i⦄, r.back.tag y i → ∀ ⦃x j⦄, r.front.tag x j →
    m.deal.mass i j Ω = mass s a.v (a.box b) (w.x.Length x + w.y.Length y)

structure Good (cx cy : ℚ) : Prop where
  plays : m.deal.Plays bank
  account : r.Account Ω b a
  back : r.back.Good bank wy a.v cy b.twin.slot
  front : r.front.Good bank wx a.v cx b.slot

variable {bank Ω wy wx b a r} {cx cy : ℚ} (h : r.Good bank Ω wy wx b a cx cy)
include h

lemma Good.bright (v : a.Valid b) (hw : lot b a w) :
    m.Bright bank where
  plays := h.plays
  back := h.back.lit (u := (a.box b).twin) (porch_box v) rfl hw.extensions.2
    ((lot_rational hw).mono w.right)
  front := h.front.lit (porch_box v) rfl hw.extensions.1 ((lot_rational hw).mono w.left)

lemma Good.stamp {y : Shot w.y} {x : Shot w.x} (e : y.n = x.n)
    (hy : y.Ready s a.v cy b.twin.slot) (hx : x.Ready s a.v cx b.slot)
    {my mx} (fy : r.back.offers y my) (fx : r.front.offers x mx) :
    m.Stamp bank Ω s wy wx b a (w := w) y.ray x.ray y.n my mx where
  paidY := h.back.paid hy fy
  paidX := e ▸ h.front.paid hx fx
  loaded i j := by
    refine (h.account (h.back.tagged hy fy i) (h.front.tagged hx fx j)).trans ?_
    unfold Shot.width
    rw [e]

lemma Good.race : m.Race bank Ω s wy wx b a w where
  plays := h.plays
  stamp hy hx ys xs yl xl ry rx := by
    filter_upwards [Shot.eventually_ready s cy hy ys yl ry,
      Shot.eventually_ready s cx hx xs xl rx] with n y x
    obtain ⟨_,my⟩ := h.back.issues y
    obtain ⟨_,mx⟩ := h.front.issues x
    exact ⟨_,_,h.stamp rfl y x my mx⟩

end Hoops

end Meeting

/-- Instrumentation: can put such hoops on every chamber. -/
def Stable.Trained (r : Stable.{t} S M Y X q p) : Prop :=
  ∀ ⦃w⦄, lot b a w → ∀ ⦃d⦄, r.live w d → ∀ ⦃cx cy m⦄, d.Ticket cx cy m →
    ∃ u : m.Hoops w s, u.Good bank Ω wy wx b a cx cy

variable {bank Ω s wy wx b a} {r : Stable.{t} S M Y X q p}

lemma Stable.Trained.bright (h : r.Trained bank Ω s wy wx b a)
    (v : a.Valid b) {w} (hw : lot b a w) {d} (l : r.live w d)
    {cx cy m} (t : d.Ticket cx cy m) : m.Bright bank :=
  let ⟨_,k⟩ := h hw l t
  k.bright v hw

lemma Stable.Trained.fleet (h : r.Trained bank Ω s wy wx b a)
    (c : r.catalog.Covers b a) :
    r.catalog.Fleet bank Ω s wy wx b a :=
  fun _ hw =>
    let ⟨_,e⟩ := c hw
    ⟨_,e,by
      obtain ⟨_,l,_,_,t⟩ := e
      obtain ⟨_,k⟩ := h hw l t
      exact k.race⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
