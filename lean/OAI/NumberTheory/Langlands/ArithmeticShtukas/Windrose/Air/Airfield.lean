module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Cabin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Echo

/-!
# Access policy for bookings

What we need at an active pilot. We choose which cabins may be
booked across the whole permissible airport.

* Clearance from one booked cabin to any other (on a one-sided growth)
  need only use some sufficiently high common shutter.
* At collimation, for an exchange request, we can book
  specially to match it; this includes setting a high shutter.
* At base lot, for **any** booked cabin, get the sounding payoff.
  This is why we can use the general cost envelopes computed with
  other choices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open scoped Ac
namespace Air
variable [Db.Law]
    {A : Air g K} {e : A.Spool}
    {M : Type} [GeneralizedBooleanAlgebra M] {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}

variable (Yf : A.Feed Y) (Xf : A.Feed X) (b : Spark g) (a : Pilot q p)
    (s : Droit) (Ω : M)

set_option backward.isDefEq.lazyProjDelta false

def Cabin.Crosses {w' : Coord g} (c : Cabin e M w) (d : Cabin e M w') : Prop :=
  ∃ (r : ℚ) (s : c.lo ≤ r) (t : d.lo ≤ r),
    (c.meet Yf Xf a s s).Bridle A.bank (d.meet Yf Xf a t t)

/-- Redemption at one motion. -/
def Cabin.Redeems (c : Cabin e M w) (k : g.d.High → ℤ) : Prop :=
  ∃ (r : ℚ) (l : c.lo ≤ r),
    (c.meet Yf Xf a l l).score A.bank Ω (q.orbit Y).z (p.z X k) =
      s.unit b * (p.orbit X).row (p.z X k)

structure Fieldbook (e : A.Spool) (M : Type) where
  booked {w : Coord g} : Cabin e M w → Prop

namespace Fieldbook
variable (bks : Fieldbook e M)

def Allows : Prop :=
  ∀ ⦃w⦄, lot b a w → ∃ c : Cabin e M w, bks.booked c

def Heated : Prop :=
  ∀ ⦃w⦄ ⦃c : Cabin e M w⦄, bks.booked c → c.Warm Yf Xf b a s Ω

def Clearance : Prop :=
  ∀ ⦃w w'⦄ ⦃c : Cabin e M w⦄ ⦃d : Cabin e M w'⦄, w ≤ w' → bks.booked c → bks.booked d →
    (w.rhs = w'.rhs → c.Crosses Yf Xf a d) ∧
    (w.lhs = w'.lhs → d.Crosses Yf Xf a c)

def Refunds : Prop :=
  ∀ ⦃w⦄, lot b a w → w.Collimation →
    ∀ ⦃k⦄, p.Site k a.v → ∀ ⦃x⦄, Fresh b x → Coord.home (p.atLag k x) ≤ w →
      ∃ c : Cabin e M w, bks.booked c ∧ c.Redeems Yf Xf b a s Ω k

structure Ready : Prop extends Preflight Yf Xf b a where
  allows : bks.Allows b a
  hot : bks.Heated Yf Xf b a s Ω
  clear : bks.Clearance Yf Xf a
  refunds : bks.Refunds Yf Xf b a s Ω

def stable : Windrose.Stable A.S M Y X q p :=
  ⟨fun w d => ∃ c : Cabin e M w, bks.booked c ∧ d = c.desk Yf Xf a⟩

omit [GeneralizedBooleanAlgebra M] in
lemma entry {c : Cabin e M w} (k : bks.booked c)
    {x y} (lx : c.lo ≤ x) (ly : c.lo ≤ y) :
    (bks.stable Yf Xf a).catalog.entry w (c.meet Yf Xf a lx ly) :=
  ⟨_,⟨_,k,rfl⟩,(c.ticket Yf Xf a lx ly).has⟩

variable {Yf Xf b a s Ω bks}

omit [GeneralizedBooleanAlgebra M] in
private lemma joins {w' : Coord g} {c : Cabin e M w} {d : Cabin e M w'}
    (h : c.Crosses Yf Xf a d) : (c.desk Yf Xf a).Joins A.bank (d.desk Yf Xf a) :=
  let ⟨_,cx,dx,k⟩ := h
  ⟨_,_, (c.ticket Yf Xf a cx cx).has,(d.ticket Yf Xf a dx dx).has,k⟩

lemma Refunds.redeems (h : bks.Refunds Yf Xf b a s Ω) :
    (bks.stable Yf Xf a).catalog.Redeems A.bank Ω s b a :=
  fun _ hw col _ site _ fresh le =>
    let ⟨_,bk,_,t,k⟩ := h hw col site fresh le
    ⟨_,bks.entry Yf Xf a bk t t,k⟩

namespace Ready

variable [Theme.GrowLaw] (h : bks.Ready Yf Xf b a s Ω)
include h

lemma trained :
    (bks.stable Yf Xf a).Trained A.bank Ω s (Yf.budget s) (Xf.budget s) b a := by
  rintro _ _ _ ⟨_,bk,rfl⟩ _ _ _ ⟨_,_,_,_,rfl⟩
  exact ⟨_,(h.hot bk).good h.toPreflight _ _⟩

lemma moves : (bks.stable Yf Xf a).Movable A.bank b a where
  exists_desk := fun _ l => let ⟨_,bk⟩ := h.allows l; ⟨_,_,bk,rfl⟩
  tuned _ t := by
    obtain ⟨_,bk,rfl⟩ := t
    exact (h.hot bk).tuned h.toPreflight
  compare _ _ le l r := by
    obtain ⟨_,bl,rfl⟩ := l
    obtain ⟨_,br,rfl⟩ := r
    exact ⟨fun eq => joins ((h.clear le bl br).1 eq),fun eq => joins ((h.clear le bl br).2 eq)⟩

variable [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    {c : Cabin e M (base b a)}

lemma qualified (bk : bks.booked c) {x y} (lx : c.lo ≤ x) (ly : c.lo ≤ y) :
    (c.meet Yf Xf a lx ly).Qualified A.bank Ω s (Yf.budget s) (Xf.budget s) b a :=
  h.moves.qualify Ω s _ _ h.valid h.full (h.trained.fleet h.moves.covers) h.refunds.redeems
    (bks.entry Yf Xf a bk lx ly)

lemma test : ∃ B, Safe (Yf.budget s) (Xf.budget s) b s.dial a B :=
  let ⟨_,bk⟩ := h.allows (lot_base b a h.valid)
  ⟨_,(h.qualified bk le_rfl le_rfl).safe h.bal h.valid⟩

end Ready
end Fieldbook

namespace Cabin

set_option backward.isDefEq.respectTransparency.types false in
/-- Principal blade shots at a common shutter (may take the minimum). -/
structure Reading (b : Spark g) (a : Pilot q p) (c : Cabin e M (base b a))
    (s : Droit) (shutter : ℚ) (n : ℕ) where
  mx : Mantle s shutter c.front (xmain b a n)
  my : Mantle s shutter c.back (ymain b a n)

variable {b a} (c : Cabin e M (base b a))

/-- Payload for the sensor. -/
structure Sounds : Prop where
  license : License A.gov b a (base b a) c.i c.jx c.jy
  reads {n shutter} : s.blade.Wishes shutter n → Nonempty (c.Reading b a s shutter n)
  echo {shutter} (l : c.lo ≤ shutter) {n} (wishes : s.blade.Wishes shutter n)
    (r : c.Reading b a s shutter n) :
      (c.meet Yf Xf a l l).Echo A.bank Ω s (Yf.budget s) (Xf.budget s) b a n
        r.mx.caliper r.my.caliper

variable {c}

omit [GeneralizedBooleanAlgebra M] in
lemma Reading.sizeX {s n shutter} (r : c.Reading b a s shutter n) (i) :
    (r.mx.tile i).w = (a.box b).face.extend (s.blade.size _ n i) := by
  rw [r.mx.tag,← Swatch.Beam.size]
  rfl

omit [GeneralizedBooleanAlgebra M] in
lemma Reading.sizeY {s n shutter} (r : c.Reading b a s shutter n) (i) :
    (r.my.tile i).w = (a.box b).twin.face.extend (s.blade.size _ n i) := by
  rw [r.my.tag,← Swatch.Beam.size]
  rfl

end Cabin

variable [Theme.GrowLaw] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    {Yf Xf b a s Ω} {bks : Fieldbook e M} {c : Cabin e M (base b a)}

lemma Fieldbook.Ready.sounds (h : bks.Ready Yf Xf b a s Ω) (bk : bks.booked c) :
    c.Sounds Yf Xf s Ω where
  license := (h.hot bk).license
  reads wishes :=
    let ⟨mx⟩ := (h.hot bk).emitsX.issues c.front
      (Shot.main_ready (porch_box h.valid) wishes)
    let ⟨my⟩ := (h.hot bk).emitsY.issues c.back
      (Shot.main_ready (u := (a.box b).twin) (porch_box h.valid) wishes)
    ⟨mx,my⟩
  echo l _ wishes r :=
    ((h.hot bk).good h.toPreflight l l).echo h.valid wishes wishes h.bal (h.qualified bk l l)
      ⟨⟨r.mx,rfl⟩,⟨r.my,rfl⟩⟩

end Air
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
