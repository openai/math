module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Cuff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Trim

/-!
# A chamber issuance

Mechanics at one XY Era appointment for the windrose. The shutters
can fire from a common minimum shutter upward (and independently).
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

/-- XY fitments, bilateral deal, and pads for payroll. -/
structure Cabin (e : A.Spool) (M : Type) (w : Coord g) where
  i : A.Pad
  jx : A.Pad
  jy : A.Pad
  lo : ℚ
  front : Fitment e w.x i
  back : Fitment e w.y i
  minDeal : Deal (back.hall lo) (front.hall lo) M

namespace Cabin

variable (c : Cabin e M w) {x y : ℚ}

abbrev deal (lx : c.lo ≤ x) (ly : c.lo ≤ y) :=
  Fitment.trim ly lx c.minDeal

@[instance_reducible]
def meet (lx : c.lo ≤ x) (ly : c.lo ≤ y) : Meeting A.S M Y X q p where
  back := c.back.track y Yf q a.v w.xy c.jy
  front := c.front.track x Xf p a.v w.xy c.jx
  deal := c.deal lx ly

@[instance_reducible]
def desk : Desk A.S M Y X q p where
  lo := c.lo
  seat x y m := ∃ (lx : c.lo ≤ x) (ly : c.lo ≤ y), m = c.meet Yf Xf a lx ly

@[instance_reducible]
def hoops (lx : c.lo ≤ x) (ly : c.lo ≤ y) :
    (c.meet Yf Xf a lx ly).Hoops w s where
  back := c.back.hoop s y Yf q a.v w.xy c.jy
  front := c.front.hoop s x Xf p a.v w.xy c.jx

omit [GeneralizedBooleanAlgebra M] in
lemma ticket (lx : c.lo ≤ x) (ly : c.lo ≤ y) :
    (c.desk Yf Xf a).Ticket x y (c.meet Yf Xf a lx ly) :=
  ⟨lx,ly,lx,ly,rfl⟩

omit [GeneralizedBooleanAlgebra M] in
lemma filled : (c.desk Yf Xf a).Filled :=
  fun _ _ lx ly => ⟨_,c.ticket Yf Xf a lx ly⟩

/-- Deal requirements.
We ask validity at every permitted shutter pair; in applications
one *could* restrict a validity temperature reading, but sometimes
it is convenient to construct these at will. -/
structure Playing : Prop where
  back (y : ℚ) : (c.back.hall y).Plays
  front (x : ℚ) : (c.front.hall x).Plays
  valid {x y : ℚ} (lx : c.lo ≤ x) (ly : c.lo ≤ y) : (c.deal lx ly).Valid A.bank

/-- Mass law at base shutter. -/
def Summary : Prop :=
  ∀ (j : (c.back.scope c.lo).Eye) (k : (c.front.scope c.lo).Eye),
    c.minDeal.mass j k Ω = Meeting.mass s a.v (a.box b)
      (w.x.Length (w.x.shape.pack k.w) + w.y.Length (w.y.shape.pack j.w))

structure Warm : Prop where
  license : License A.gov b a w c.i c.jx c.jy
  play : c.Playing
  summary : c.Summary b a s Ω
  emitsX : A.Emits s w.x c.i
  emitsY : A.Emits s w.y c.i
  heatX : c.front.Heated s Xf p a.v w.xy c.jx b.slot
  heatY : c.back.Heated s Yf q a.v w.xy c.jy b.twin.slot

variable {c}

lemma Playing.plays (h : c.Playing) (closed : Bank.Closed A.bank)
    (lx : c.lo ≤ x) (ly : c.lo ≤ y) : (c.deal lx ly).Plays A.bank :=
  ⟨h.back y,h.front x,closed,h.valid lx ly⟩

lemma Playing.bridle (h : c.Playing)
    {x' y'} (lx : c.lo ≤ x) (ly : c.lo ≤ y) (lx' : c.lo ≤ x') (ly' : c.lo ≤ y')
    (u : x' ≤ x) (v : y ≤ y') :
    (c.meet Yf Xf a lx ly).Bridle A.bank (c.meet Yf Xf a lx' ly') := by
  let r := c.deal lx ly'
  refine ⟨r,(h.valid lx ly').credit,?_,?_⟩
  · exact c.back.same_pin v Yf q a.v w.xy c.jy (c.deal lx ly) r
      (fun j => Eq.refl (fun k => c.minDeal.mass (c.back.loosen ly' j) (c.front.loosen lx k)))
      (fun j => Eq.refl (fun k => c.minDeal.ker (c.back.loosen ly' j) (c.front.loosen lx k)))
  · exact c.front.same_pin u Xf p a.v w.xy c.jx (c.deal lx' ly').swap r.swap
      (fun k => Eq.refl (fun j => c.minDeal.mass (c.back.loosen ly' j) (c.front.loosen lx k)))
      (fun k => Eq.refl (fun j ω => (tBraid _ _).hom.pull (c.minDeal.ker (c.back.loosen ly' j) (c.front.loosen lx k) ω)))

variable {b a s Ω}

omit [GeneralizedBooleanAlgebra M] in
lemma Summary.account (h : c.Summary b a s Ω) (lx : c.lo ≤ x) (ly : c.lo ≤ y) :
    (c.hoops Yf Xf a s lx ly).Account Ω b a := by
  intro y j e x k g
  refine (h (c.back.loosen ly j) (c.front.loosen lx k)).trans ?_
  have ex : Objective.Scope.Eye.w (c.front.loosen lx k) = w.x.shape.extend x := g
  have ey : Objective.Scope.Eye.w (c.back.loosen ly j) = w.y.shape.extend y := e
  rw [ex,ey,Face.pack_extend,Face.pack_extend]

end Cabin

/-- Preflight data for a pilot. -/
structure Preflight : Prop where
  valid : a.Valid b
  full : a.Full Y X
  bal : Balance g
  closed : Bank.Closed A.bank
  fairY : Yf.wages.Fair
  fairX : Xf.wages.Fair
  wind : ∃ fuel, A.gov.Crosswind A.D fuel a.v

namespace Cabin.Warm

variable {Yf Xf b a s Ω} {c : Cabin e M w}
  [Theme.GrowLaw]
  (h : c.Warm Yf Xf b a s Ω) (flying : Preflight Yf Xf b a) {x y : ℚ}
include h flying

lemma good (lx : c.lo ≤ x) (ly : c.lo ≤ y) :
    (c.hoops Yf Xf a s lx ly).Good A.bank Ω (Yf.budget s) (Xf.budget s) b a x y := by
  obtain ⟨_,v⟩ := flying.wind
  exact ⟨h.play.plays flying.closed lx ly, h.summary.account Yf Xf lx ly,
    Fitment.good v h.license.back h.emitsY h.heatY flying.fairY,
    Fitment.good v h.license.front h.emitsX h.heatX flying.fairX⟩

lemma tuned : (c.desk Yf Xf a).Tuned A.bank where
  fills := c.filled Yf Xf a
  bright := by
    rintro _ _ _ ⟨_,_,_,_,rfl⟩
    exact (good h flying _ _).bright flying.valid h.license.lot
  bridle := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,rfl⟩ ⟨_,_,_,_,rfl⟩
    exact h.play.bridle Yf Xf a _ _ _ _

end Cabin.Warm
end Air
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
