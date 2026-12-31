module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Catalog
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bracket

/-!
# Meeting comparisons by crossing the wage straps

A catalog can be made of "desks". A desk has two shutter settings that
can always be made narrower (larger cutoff), independently, to issue
a meeting at those shutters. This independence is useful:
within a desk we'll compare a meeting with *any* other meeting
at shutters narrowed on the y side but widened on the x side.
Across different desks we only need one such comparison
(to apply with specially chosen high shutters).

All these comparisons can use bracket, even when both meetings
might use different steps/actors/noncanonical passive lift choices
in *both* slots at once.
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


variable (bank : Bank S) (Ω : M) (s : Droit)
    (wy : Aero.Budget Y) (wx : Aero.Budget X) (b : Spark g) (a : Pilot q p)

def Track.Lit (x : Track S X p) : Prop :=
  ∀ z, Deal.Lit bank x.hall (x.pay z)

def Track.Reins (x y : Track S X p)
    (a : Arch x.hall.toHouse y.hall.toHouse) : Prop :=
  ∀ z, x.pay z = y.pay z ∘ a.obj

namespace Meeting

structure Bright (m : Meeting S M Y X q p) : Prop where
  plays : m.deal.Plays bank
  back : m.back.Lit bank
  front : m.front.Lit bank

variable (m n : Meeting.{t} S M Y X q p)

/-- Coupling witness for comparing scores.
Back/y is driven m→n, front/x driven n→m.
Thus for enlarging x going m→n (keeping y shape),
we'll drive from larger to smaller on x.
For enlarging y we'll just ask for this with m,n exchanged. -/
def Bridle : Prop :=
  ∃ bridge : Deal n.back.hall m.front.hall M,
    (∀ i j ω, bank (bridge.ker i j ω) 0) ∧
    (∃ c, m.back.Reins n.back c ∧ Deal.Coupling m.deal bridge c) ∧
    (∃ c, n.front.Reins m.front c ∧ Deal.Coupling n.deal.swap bridge.swap c)

variable [TensorMeasured S] [ValueAPI.{max t 1,max t 1}] [PlotAPI.{max t 1,max t 1,max t 1}]

variable {bank m n}

lemma Bridle.score (b : m.Bridle bank n) (l : m.Bright bank) (r : n.Bright bank) :
    m.score bank Ω = n.score bank Ω := by
  obtain ⟨bridge,credit,⟨_,f,k⟩,⟨_,g,j⟩⟩ := b
  exact LinearMap.ext fun u => LinearMap.ext fun z =>
    Deal.bracket l.plays r.plays (l.back u) (l.front z) (r.back u) (r.front z)
      k j credit (f u) (g z) Ω

end Meeting

structure Desk (S : Ac.{0}) [Tensor S] [Abel S] [Measured S]
    (M : Type) (Y X : Galaxy g K) (q p : Pole g K) where
  lo : ℚ
  seat : ℚ → ℚ → Meeting.{t} S M Y X q p → Prop

namespace Desk

variable (d e : Desk.{t} S M Y X q p)

/-- Seat at x,y shutters. -/
def Ticket (x y : ℚ) (m : Meeting.{t} S M Y X q p) : Prop :=
  d.lo ≤ x ∧ d.lo ≤ y ∧ d.seat x y m

def Has (m : Meeting.{t} S M Y X q p) : Prop :=
  ∃ x y, d.Ticket x y m

def Filled : Prop :=
  ∀ ⦃x y⦄, d.lo ≤ x → d.lo ≤ y → ∃ m, d.Ticket x y m

structure Tuned : Prop where
  fills : d.Filled
  bright {x y m} : d.Ticket x y m → m.Bright bank
  bridle {x y x' y' m n} : d.Ticket x y m → d.Ticket x' y' n →
    x' ≤ x → y ≤ y' → m.Bridle bank n

def Joins : Prop :=
  ∃ m n, d.Has m ∧ e.Has n ∧ m.Bridle bank n

variable {bank d e} {x y : ℚ} {m n : Meeting.{t} S M Y X q p}

omit [GeneralizedBooleanAlgebra M] in
lemma Ticket.has (h : d.Ticket x y m) : d.Has m :=
  ⟨_,_,h⟩

omit [GeneralizedBooleanAlgebra M] in
lemma Filled.issue (h : d.Filled) : ∃ m, d.Has m :=
  let ⟨_,k⟩ := h le_rfl le_rfl
  ⟨_,k.has⟩

lemma Has.bright (nm : d.Has n) (hd : d.Tuned bank) : n.Bright bank :=
  let ⟨_,_,h⟩ := nm
  hd.bright h

omit [GeneralizedBooleanAlgebra M] in
/-- Joining can be done by agreeing to one high aperture. -/
lemma joins_at (hd : d.Filled) (he : e.Filled) {r} (dx : d.lo ≤ r) (ex : e.lo ≤ r)
    (cross : ∀ ⦃m n⦄, d.Ticket r r m → e.Ticket r r n → m.Bridle bank n) :
    d.Joins bank e :=
  let ⟨_,dm⟩ := hd dx dx
  let ⟨_,en⟩ := he ex ex
  ⟨_,_,dm.has,en.has,cross dm en⟩

variable [TensorMeasured S] [ValueAPI.{max t 1,max t 1}] [PlotAPI.{max t 1,max t 1,max t 1}]

lemma Tuned.agree (h : d.Tuned bank) (dm : d.Has m) (dn : d.Has n) :
    m.score bank Ω = n.score bank Ω := by
  obtain ⟨x,y,l⟩ := dm
  obtain ⟨x',y',r⟩ := dn
  obtain ⟨k,q⟩ := h.fills le_rfl (l.2.1.trans (le_max_left y y'))
  calc
    _ = k.score bank Ω :=
      (h.bridle l q l.1 (le_max_left ..)).score Ω (h.bright l) (h.bright q)
    _ = _ :=
      ((h.bridle r q r.1 (le_max_right ..)).score Ω (h.bright r) (h.bright q)).symm

lemma Joins.agree (j : d.Joins bank e) (l : d.Tuned bank) (r : e.Tuned bank)
    (dm : d.Has m) (en : e.Has n) :
    m.score bank Ω = n.score bank Ω := by
  obtain ⟨_,_,p,q,step⟩ := j
  rw [l.agree Ω dm p,r.agree Ω en q]
  exact step.score Ω (p.bright l) (q.bright r)

end Desk

/-- Catalog made of possibly several desks for each mixer. -/
structure Stable (S : Ac.{0}) [Tensor S] [Abel S] [Measured S]
    (M : Type) (Y X : Galaxy g K) (q p : Pole g K) where
  live : Coord g → Desk.{t} S M Y X q p → Prop

namespace Stable

variable (r : Stable.{t} S M Y X q p)

def catalog : Catalog.{t} S M Y X q p :=
  ⟨fun w m => ∃ d, r.live w d ∧ d.Has m⟩

def Open : Prop :=
  ∀ ⦃w⦄, lot b a w → ∃ d, r.live w d

structure Movable : Prop where
  exists_desk : r.Open b a
  tuned {w d} : lot b a w → r.live w d → d.Tuned bank
  compare {w z d e} (hw : lot b a w) (hz : lot b a z) (le : w ≤ z)
      (l : r.live w d) (re : r.live z e) :
    (w.rhs = z.rhs → d.Joins bank e) ∧
    (w.lhs = z.lhs → e.Joins bank d)

variable {bank b a r}

lemma Movable.covers (h : r.Movable bank b a) : r.catalog.Covers b a :=
  fun _ hw =>
    let ⟨_,l⟩ := h.exists_desk hw
    let ⟨_,dm⟩ := (h.tuned hw l).fills.issue
    ⟨_,_,l,dm⟩

lemma Movable.bright (h : r.Movable bank b a) {w m} (hw : lot b a w)
    (e : r.catalog.entry w m) : m.Bright bank :=
  let ⟨_,l,dm⟩ := e
  dm.bright (h.tuned hw l)

variable [TensorMeasured S] [ValueAPI.{max t 1,max t 1}] [PlotAPI.{max t 1,max t 1,max t 1}]

lemma Movable.shared (h : r.Movable bank b a) :
    r.catalog.Shared bank Ω b a := by
  rintro w z hw hz le m n ⟨d,l,dm⟩ ⟨e,k,en⟩
  obtain ⟨u,hu,wu,uz,uwx,uzy⟩ := Coord.In.bridge hw hz le
  obtain ⟨g,f,t,fg⟩ := h.covers hu
  have gw := (h.compare hw hu wu l t).2 uwx.symm
  have gz := (h.compare hu hz uz t k).1 uzy
  exact (gw.agree Ω (h.tuned hu t) (h.tuned hw l) fg dm).symm.trans
    (gz.agree Ω (h.tuned hu t) (h.tuned hz k) fg en)

lemma Movable.qualify (h : r.Movable bank b a)
    (v : a.Valid b) (f : a.Full Y X)
    (fleet : r.catalog.Fleet bank Ω s wy wx b a)
    (redeems : r.catalog.Redeems bank Ω s b a)
    {m} (main : r.catalog.entry (base b a) m) :
    m.Qualified bank Ω s wy wx b a :=
  Catalog.Issued.qualify ⟨fleet,h.shared Ω,redeems⟩ v f main
    (h.bright (lot_base b a v) main).plays

end Stable
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
