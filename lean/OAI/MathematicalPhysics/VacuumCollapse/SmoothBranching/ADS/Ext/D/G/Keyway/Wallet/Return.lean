module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Frame, prices, and the neutral edits

Preparations for the physical solve. In this file:

* `Body` specifies occupation of a wallet in physical mode.
* We set up `Can`, a bank predicate on tensor densities for a
  whole family of poses together. Rather than combining *solutions*
  made separately on different collars, we'll solve in this space, so
  at the end we have an actual joint realization.
* Neutral edits (`Fabrication.buy`) and the pricing scales for
  paying all edits.

## Waking frame

The boost in a cabin. Even the inverse moving frame behaves well
on all these probes: it can be computed with the boosted background
matrix inverse, which has no extreme scales. For the density we use
the absolute Jacobian; it's analytic on each probe by nonvanishing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

variable (w : Wallet t)

variable [Pen.Press] {ζ : Slip}

section Frame

abbrev stretch := Matrix.diagonal ![w.y.b.alpha^2,w.y.b.alpha,w.y.b.alpha,(1:K)]

def boost (a : Coord K) : Boost.Frame where
  α := unit w.y
  J := w.J a * w.stretch

abbrev cart (x : Site) := (air x,w.pos (seat x))

/-- Boosted venue, in the frame at each site. -/
def bg (x : Site) := (w.boost (seat x)).metric (o.venue (air x) (w.pos (seat x)))

/-- Physical mode of the certificate. The date allows a long chord:
the band has to be the designated first one. -/
structure Body (ζ : Slip) : Prop extends w.Cert ζ where
  physical : t.optical = false

omit [Request] [Design] [Forecast] [Camera] [Pen.Press] [Flute] [E.Size] in
theorem arc_abs [ArcTheory] [IntegrationTheory] {f : K → K}
    (h : Arc f) (ne : ∀ t ∈ delta, f t ≠ 0) : Arc (fun t => |f t|) := by
  have e t (ht : t ∈ delta) (bad : 0 ∈ Set.uIcc (f 0) (f t)) : False := by
    have d : Set.uIcc 0 t ⊆ delta := by
      intro v hv
      refine High.of_abs_le ht (abs_le.mpr ⟨?_,?_⟩)
      · exact (le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hv.1
      · exact hv.2.trans (max_le (abs_nonneg _) (le_abs_self _))
    obtain ⟨v,hv,x⟩ := intermediate_valueZ (h.lifts_delta.mono d) bad
    exact ne v (d hv) x
  rcases le_total 0 (f 0) with b|b
  · exact h.congr fun t ht => (abs_of_nonneg (le_of_not_gt fun q =>
      e t ht ⟨(min_le_right ..).trans q.le,b.trans (le_max_left ..)⟩)).symm
  · exact h.neg.congr fun t ht => (abs_of_nonpos (le_of_not_gt fun q =>
      e t ht ⟨(min_le_left ..).trans b,q.le.trans (le_max_right ..)⟩)).symm

/-- A cabin-moving quantity (deferred transformation law). -/
structure AwakeOn {X R : Type} [Arcs X] [Reps X R] (f : Site → X) : Prop where
  lift : LiftsOn f (chairs w.Cabin)
  calm {A a} : w.Wake w.Cabin A a → Arc (fun v => f (sit (A v) (a v)))

namespace AwakeOn

variable {w}
omit [Pen.Press]
variable {X R : Type} [Arcs X] [Reps X R]

theorem congr {f g : Site → X} (h : w.AwakeOn f) (e : Set.EqOn f g (chairs w.Cabin)) :
    w.AwakeOn g :=
  ⟨h.lift.congr e, fun k => (h.calm k).congr fun _ hv => e (k.all hv)⟩

theorem const (x : X) : w.AwakeOn (fun _ => x) := ⟨.const x,fun _ => .const x⟩

theorem of_fabric {f : Site → X} (h : w.Fabric w.Cabin f) : w.AwakeOn f :=
  ⟨h.lift,h.calm⟩

abbrev Page := Site → KM

variable {a b : Accent} {f g : Page}

theorem matrix (h : ∀ i j, w.AwakeOn (fun x => f x i j)) : w.AwakeOn f :=
  ⟨.matrix fun i j => (h i j).lift,fun k i j => (h i j).calm k⟩

theorem entry (h : w.AwakeOn f) (i j) : w.AwakeOn (fun x => f x i j) :=
  ⟨h.lift.entry i j,fun k => (h.calm k).entry i j⟩

theorem mul (h : w.AwakeOn a) (g : w.AwakeOn b) :
    w.AwakeOn (fun x => a x * b x) :=
  ⟨h.lift.mul g.lift,fun k => (h.calm k).mul (g.calm k)⟩

theorem mm (h : w.AwakeOn f) (i : w.AwakeOn g) :
    w.AwakeOn (fun x => f x * g x) :=
  ⟨h.lift.mul i.lift,fun k => (h.calm k).mul (i.calm k)⟩

theorem tr (h : w.AwakeOn f) : w.AwakeOn (fun x => (f x)ᵀ) :=
  matrix fun _ _ => h.entry _ _

theorem smul (h : w.AwakeOn a) (i : w.AwakeOn f) : w.AwakeOn (fun x => a x • f x) :=
  matrix fun _ _ => h.mul (i.entry _ _)

theorem det (h : w.AwakeOn f) : w.AwakeOn (fun x => (f x).det) := by
  refine ⟨?_,fun k => (h.calm k).detZ⟩
  simp only [Matrix.det_apply']
  refine .sum fun π _ => .mul (.const _) ?_
  generalize (Finset.univ : Finset (Fin 4)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert _ _ e ih =>
    simp only [Finset.prod_insert e]
    exact (h.lift.entry _ _).mul ih

theorem adj (h : w.AwakeOn f) : w.AwakeOn (fun x => (f x).adjugate) := by
  refine matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (matrix fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split
  · exact const _
  · exact h.entry _ _

theorem inv [ArcTheory] (h : w.AwakeOn a) {p}
    (price : ∀ x ∈ chairs w.Cabin, ExactPrice p (a x)) : w.AwakeOn (fun x => (a x)⁻¹) :=
  ⟨h.lift.inv (fun _ hx => (price _ hx).low.ne_zero),fun k =>
    (h.calm k).inv (fun _ hv => (price _ (k.all hv)).price)
      (price _ (k.all zero_mem_delta)).low⟩

theorem mi [ArcTheory] (h : w.AwakeOn f) {p}
    (price : ∀ x ∈ chairs w.Cabin, ExactPrice p (f x).det) :
    w.AwakeOn (fun x => (f x)⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (h.det.inv price).smul h.adj

end AwakeOn

namespace Cert

variable {w} (r : w.Cert ζ)

include r

theorem flight [Fares] : Wx.Flightplan i.y i.ann i.reel :=
  r.staging.outfit.fly

theorem plan [Fares] (j) :
    Wx.Plan i.y i.ann (Wx.activeScope i.y ((exhibit i).down t.d.r) j) :=
  (r.flight.ladder r.good.active.range).plan ⟨_,rfl⟩

theorem venue : o.venue = w.b.oracle.venue :=
  r.good.venue.trans r.good.nominal

theorem probe {A x s} (h : Wx.Plan i.y i.ann s)
    (trip : Wx.Trip i.ann s A x) :
    Arc (fun v => o.venue (A v) (x v)) := by
  obtain ⟨p,b,e⟩ := trip
  have d := h.field b.zone
  have f : Campaign.PoseSafe i.y p :=
    ⟨h.pose b,Fuzzy.trans_right d (by
      have k : 0 < 2*i.y.nextDial.Hdiam := (ranges i.y).top_pos
      linarith only [k])⟩
  rw [r.venue]
  intro j k
  exact (r.good.legacy.arc_cue (r.good.legacy.venue .bare j k) f A).congr
    (fun v hv => congrArg (fun y => w.b.oracle.venue (A v) y j k) (e hv).symm)

theorem pos : UniformZ w.lucidFee w.pos :=
  r.lucid.geometry.pos.fix_fst 0

theorem cart : Lifts w.cart :=
  .pair (.fst (.fst .id)) (seat_lifts.post r.pos.lifts)

end Cert

namespace Body

variable {w} (r : w.Body ζ)
include r

theorem band : t.band = 0 := r.valid.long r.physical

theorem term : w.Long := r.longer r.band

theorem cabin : w.RailsLong := r.term.cabin

theorem carries {A a} (h : w.Wake w.Cabin A a) : w.Carries A a :=
  r.cabin.carry h.trail ⟨_,zero_mem_delta,h.all zero_mem_delta⟩

theorem venue_active [Fares] :
    w.AwakeOn (fun x => o.venue (air x) (w.pos (seat x))) where
  lift := by
    rw [r.venue]
    exact (r.cart.post r.good.legacy.venue_width.lifts).restrict _
  calm h := r.probe (r.plan _) (r.carries h).trips.2

theorem jac [Travel] [TransferTheory] [FilterTheory] :
    w.AwakeOn (fun x => w.J (seat x)) where
  lift := by
    have d (j : Fin 4) : Lifts (fun x => difZ w.pos (seat x) (Wing.unit j)) :=
      .difZ_family (f := fun _ => w.pos) (r.pos.lifts.comp (.snd .id) (fun _ _ => trivial))
        (fun _ _ => r.pos.hol _) seat_lifts (.const _)
    exact .matrix fun i j => ((d j).apply i).restrict _
  calm {A a} h := by
    have p := (r.traction.route.view h.trail).jac
    unfold Wx.chartJac at p
    rw [r.wing] at p
    exact p

end Body

namespace Cert

variable {w} (r : w.Cert ζ)
include r

theorem boost_valid {a} (ha : w.Pane a) : (w.boost a).Valid := by
  let x := r.shot 0 a.1
  refine ⟨x.unit_ne,?_⟩
  have p := (x.low (r.mem_axis ha 0)).ne_zero
  change (w.boost ((r.shot 0 a.1).a (Solo.axis a.2))).J.det ≠ 0 at p
  rwa [r.a_axis] at p

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem bg {σ l z} (hz : z ∈ (r.shot σ l).s.D) :
    w.bg (sit σ ((r.shot σ l).a z)) = (r.shot σ l).s.bg z := by
  rw [Wallet.bg,r.good.venue]
  exact ((r.seated σ l).bg hz).symm

theorem bg_vol {x} (ha : w.Pane (seat x)) :
    (w.volume (seat x) : KC)^2 = -(w.bg x).det := by
  have m := r.mem_axis ha (air x)
  have p := ((r.shot (air x) _).good.ready m).vol
  rw [←r.bg m] at p
  let a := (r.shot (air x) (seat x).1).a (Solo.axis (seat x).2)
  change (w.volume a : KC)^2 = -(w.bg (sit (air x) a)).det at p
  rwa [show a = seat x from r.a_axis ..] at p

theorem bg_det {x} (ha : w.Pane (seat x)) : ExactPrice 0 (w.bg x).det := by
  have p := (r.volume_price ha).ofK.pow 2
  rw [mul_zero,r.bg_vol ha] at p
  simpa using p.neg

end Cert

namespace Body

variable {w} (r : w.Body ζ)
include r

omit r [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] in
theorem inverse (b : Boost.Frame) (g : KM) (v : (b.metric g).det ≠ 0) :
    b.j⁻¹ = ((b.metric g)⁻¹ * ((b.α : KC)^2)⁻¹ • (b.jᵀ * g)) := by
  apply Matrix.inv_eq_left_inv
  rw [mul_assoc, Matrix.smul_mul]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr v)

variable [Travel] [TransferTheory] [FilterTheory]

theorem J : w.AwakeOn (fun x => (w.boost (seat x)).J) :=
  ⟨r.jac.lift.mul (.const w.stretch),fun k => (r.jac.calm k).mul (.const w.stretch)⟩

theorem j : w.AwakeOn (fun x => (w.boost (seat x)).j) :=
  ⟨.matrix fun i j => (r.J.lift.entry i j).ofK,fun k i j => ((r.J.calm k).entry i j).ofK⟩

variable [Fares]

theorem metric : w.AwakeOn w.bg :=
  (AwakeOn.const (((unit w.y : KC)^2)⁻¹)).smul ((r.j.tr.mm r.venue_active).mm r.j)

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem inverse_j : w.AwakeOn (fun x => (w.boost (seat x)).j⁻¹) :=
  ((r.metric.mi (fun _ h => r.bg_det (Cabin.pane h))).mm
    ((AwakeOn.const (((unit w.y : KC)^2)⁻¹)).smul (r.j.tr.mm r.venue_active))).congr
    fun _ h => (inverse _ _ (r.bg_det (Cabin.pane h)).low.ne_zero).symm

variable [IntegrationTheory]

omit [Fares] [CameraLaw] [Heads] [ElemTheory] in
theorem fee : w.AwakeOn (fun x => (w.boost (seat x)).fee) := by
  have a : w.AwakeOn (fun x => (w.boost (seat x)).J.det) := by
    have b : w.AwakeOn (fun x => (w.boost (seat x)).j.det.re) :=
      ⟨r.j.det.lift.re,fun k => (r.j.det.calm k).re⟩
    exact b.congr (fun _ _ => by simp [Boost.Frame.det_j])
  exact ⟨a.lift.abs.ofK,fun k => (arc_abs (a.calm k)
    (fun _ hv => (r.boost_valid (k.all hv).pane).det)).ofK⟩

end Body

namespace Partners

variable {w}
omit [Pen.Press]

variable {φ : Rotate.Iso} {l k : Launch K} {s}
variable (h : w.Partners φ l k) (hs : w.Pane (l,s))
include h hs

theorem J : (w.boost (k,s)).J = φ.m * (w.boost (l,s)).J := by
  change w.J _ * _ = _ * (w.J _ * _)
  rw [h.jac hs, mul_assoc]

theorem j : (w.boost (k,s)).j = φ.mc * (w.boost (l,s)).j := by
  rw [Boost.Frame.j, h.J hs, Matrix.map_mul]
  rfl

theorem ij : (w.boost (k,s)).j⁻¹ = (w.boost (l,s)).j⁻¹ * φ.mcᵀ := by
  rw [h.j hs, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv φ.orth_mc]

theorem fee : (w.boost (k,s)).fee = (w.boost (l,s)).fee := by
  have e : φ.m.det ^ 2 = 1 := by
    have y := congrArg Matrix.det φ.orth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at y
  have a : |φ.m.det| = 1 :=
    (sq_eq_one_iff.mp e).elim (by intro p; rw [p,abs_one]) (by intro p; rw [p,abs_neg,abs_one])
  rw [Boost.Frame.fee,Boost.Frame.fee,h.J hs,Matrix.det_mul,abs_mul,a,one_mul]

theorem charge (g) :
    (w.boost (l,s)).charge (φ.unmat g) = (w.boost (k,s)).charge g := by
  rw [Boost.Frame.charge_apply,Boost.Frame.charge_apply,h.ij hs,h.fee hs,
    Matrix.transpose_mul,Matrix.transpose_transpose,Rotate.Iso.unmat]
  simp only [mul_assoc]

theorem unmetric (g) :
    (w.boost (k,s)).unmetric g = φ.mat ((w.boost (l,s)).unmetric g) := by
  rw [Boost.Frame.unmetric_apply,Boost.Frame.unmetric_apply,h.ij hs,
    Matrix.transpose_mul,Matrix.transpose_transpose,Rotate.Iso.mat,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [mul_assoc]
  rfl

end Partners

abbrev paidField := Sky → MF
abbrev Bill := Site → KM

/-- Boost of a contravariant tensor density from spacetime. -/
def haul (g : paidField) (x : Site) : KM :=
  (w.boost (seat x)).charge (g (air x) (w.pos (seat x)))

/-- The physical bank: a purchased voucher, matched on the cabin. -/
def Can (T : Bill) : Prop :=
  ∃ p : Invoice, w.bought p ∧ w.Zoned p.1 ∧
    Set.EqOn (w.haul p.1) T (chairs w.Cabin)

omit [Pen.Press] [Camera] in
theorem haul_symm {g : paidField} (s : ∀ σ x, (g σ x).IsSymm) (x) :
    (w.haul g x).IsSymm :=
  Boost.Frame.charge_symm _ (s ..)

namespace Cert

variable {w} (r : w.Cert ζ)

include r

theorem inked {g} (z : w.Zoned g) {σ a} (ha : w.Pane a) (n : g σ (w.pos a) ≠ 0) :
    w.Inked a.1 := by
  obtain ⟨b,hb,k,e⟩ := z σ _ n
  exact (r.duplicate hb ha e).2.inked.mp k

theorem target_zone {g : paidField}
    (s : ∀ σ x, g σ x ≠ 0 → w.SleeveHere x) : w.Zoned g := by
  intro σ x n
  have m := s σ x n
  obtain ⟨_,u,a,k,rfl⟩ := r.through m
  exact ⟨a,⟨k,u⟩,(r.drop ⟨k,u⟩ m).inked,rfl⟩

end Cert

namespace Body

variable {w} (r : w.Body ζ)
include r

theorem wakes {X R : Type} [Arcs X] [Reps X R] {g : Sky → K4 → X}
    (lift : Lifts (Function.uncurry g))
    (act : Active i (exhibit i) t.d.t g ∨ Active i (exhibit i) t.d.r g) :
    w.AwakeOn (fun x => g (air x) (w.pos (seat x))) := by
  refine ⟨(r.cart.post lift).restrict _,?_⟩
  intro A a k
  have c (d) (h : Active i (exhibit i) d g)
      (p : Wx.Trip i.ann (w.breeze d) A (w.pos ∘ a)) : Arc (fun v => g (A v) (w.pos (a v))) := by
    obtain ⟨_,b,e⟩ := p
    exact (h ⟨t.band,rfl⟩ b).congr (fun _ hv => congrArg (g _) (e hv).symm)
  exact act.elim (fun h => c _ h (r.carries k).trips.1) (fun h => c _ h (r.carries k).trips.2)

variable [Fares] [Travel] [CameraLaw] [Heads]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem hauled {g : paidField} (lift : Lifts (Function.uncurry g))
    (act : Active i (exhibit i) t.d.t g ∨ Active i (exhibit i) t.d.r g)
    (deck : ∀ σ ρ φ, Campaign.Dance i σ ρ φ → g σ = φ.pull (g ρ))
    (z : w.Zoned g) :
    w.Cloth (w.haul g) := by
  have v : w.AwakeOn (w.haul g) :=
    r.fee.smul ((r.inverse_j.mm (r.wakes lift act)).mm r.inverse_j.tr)
  refine ⟨⟨v.lift,v.calm,?_⟩, ?_⟩
  · intro φ σ ρ l k s d p hx _
    change (w.boost (l,s)).charge (g σ (w.pos (l,s))) =
      (w.boost (k,s)).charge (g ρ (w.pos (k,s)))
    rw [deck _ _ _ d,p.pos hx.pane]
    exact p.charge hx.pane _
  · intro x hx u
    have n : g (air x) (w.pos (seat x)) = 0 :=
      Classical.byContradiction fun n => u (r.inked z (Cabin.pane hx) n)
    rw [haul,n,map_zero]

theorem can_cloth {T : Bill} (h : w.Can T) : w.Cloth T := by
  obtain ⟨p,b,z,e⟩ := h
  have c := (r.good.value b).crisp
  exact (r.hauled c.width.lifts (.inr c.active) (fun _ _ _ => c.deck) z).congr e

end Body

namespace Cert

variable {w} (r : w.Cert ζ)

include r

theorem can_symm {T} (h : w.Can T) {x} (hx : x ∈ chairs w.Cabin) :
    (T x).IsSymm := by
  obtain ⟨p,b,z,e⟩ := h
  rw [← e hx]
  exact w.haul_symm (r.good.value b).crisp.symm _

theorem can_zero : w.Can 0 :=
  ⟨_,r.good.zero,fun _ _ n => (n rfl).elim,fun _ _ => map_zero _⟩

theorem can_add {T S} (h : w.Can T) (g : w.Can S) : w.Can (T+S) := by
  obtain ⟨p,b,z,e⟩ := h
  obtain ⟨q,d,y,f⟩ := g
  refine ⟨_,r.good.add b d,?_,fun x hx => ?_⟩
  · intro σ a n
    change p.1 σ a + q.1 σ a ≠ 0 at n
    by_cases m : p.1 σ a = 0
    · rw [m,zero_add] at n; exact y σ a n
    · exact z σ a m
  · rw [Pi.add_apply,←e hx,←f hx]
    exact map_add _ _ _

end Cert

omit [Pen.Press]

theorem Deal.can {w : Wallet t} {p} (v : w.Deal p) {c : KC} (price : Price t.price c) :
    w.Can (c • w.haul p.1) := by
  refine ⟨_,v.buy price,fun σ x n => v.zoned σ x ?_,fun _ _ => map_smul _ c _⟩
  change c • p.1 σ x ≠ 0 at n
  exact fun h => n (by rw [h,smul_zero])

theorem Can.congr {w : Wallet t} {T S} (h : w.Can T) (e : Set.EqOn T S (chairs w.Cabin)) :
    w.Can S :=
  let ⟨_,p,z,f⟩ := h
  ⟨_,p,z,f.trans e⟩

end Frame

/-!
## Frame and clearing rates

The change of frame costs a fixed amount in either direction. Compare
this with the buffer for allowed purchases. In particular, when
clearing columns which pay at the resonance scale, we can purchase
them anywhere in the range for the physical solve.
-/

section Price

abbrev hard (i : Issue) := i.y.f * Spice.hard i.menu
abbrev widen (i : Issue) := dilation i.menu i.y.f
abbrev spread (i : Issue) := 100*widen i

/-- One-sided rates, sufficient in both directions. -/
structure Loose (b : Boost.Frame) (d : ℝ) : Prop where
  pos : 0 ≤ d
  α : Price 0 (b.α : KC)
  j : Price (-d) b.j
  inv : Price (-10*d) b.j⁻¹
  fee : Price (-10*d) b.fee
  low : Low (10*d) b.fee

namespace Loose

omit [Request] [Design] [Forecast] [Camera] [Flute] [E.Size] [Pen.Press]

variable {b : Boost.Frame} {d p : ℝ} (h : Loose b d)
include h

theorem unmetric {m} (hm : Price p m) : Price (p-100*d) (b.unmetric m) := by
  rw [Boost.Frame.unmetric_apply]
  zprice [hm,h.inv,h.α,h.pos]

theorem charge {m} (hm : Price p m) : Price (p-100*d) (b.charge m) := by
  rw [Boost.Frame.charge_apply]
  zprice [hm,h.inv,h.fee,h.pos]

theorem burden {m} (hm : Price p m) : Price (p-100*d) (b.burden m) := by
  rw [Boost.Frame.burden_apply]
  zprice [hm,h.inv,h.fee,h.pos]

theorem refund {m} (hm : Price p m) : Price (p-100*d) (b.refund m) := by
  rw [Boost.Frame.refund_apply]
  zprice [hm,h.j,h.low,h.pos]

omit h

-- As in PoseChart.Valid.fit.

theorem det {M : Matrix (Fin 4) (Fin 4) K} (m : Price p M) : Price (4*p) M.det := by
  rw [Matrix.det_apply']
  refine Price.sum (fun σ _ => ?_)
  simpa using (Price.intCast (σ.sign : ℤ)).mul
    (Price.prod (s := Finset.univ) (fun i _ => m.entry (σ i) i))

theorem mk' (b : Boost.Frame) (pos : 0 ≤ d) (α : Price 0 b.α)
    (j : Price (-d) b.J) (low : Low (5*d) b.J.det) : Loose b d := by
  have jc : Price (-d) b.j := fun i k => (j i k).ofK
  refine ⟨pos,α.ofK,jc,?_,?_,?_⟩
  · rw [b.j_inv]
    suffices v : Price (-10*d) b.J⁻¹ from fun i k => (v i k).ofK
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    refine (low.inv.smul (p := _) (q := 4 * -d) ?_).mono (by linarith only [pos])
    intro i k
    rw [Matrix.adjugate_apply]
    refine det fun r c => ?_
    rw [Matrix.updateRow_apply]
    split
    · rw [Pi.single_apply]
      split
      · exact Price.one.mono (neg_nonpos.mpr pos)
      · exact Price.zero
    · exact j _ _
  · exact (det j).abs.ofK.mono (by linarith only [pos])
  · exact low.abs.ofK.mono (by linarith only [pos])

end Loose

omit [Pen.Press] [Camera] [E.Size] in
theorem shot_rate (x : Shot i) {z} (hz : z ∈ x.s.D) :
    Loose (x.p.boost z) (widen i) := by
  have le : x.s.g ≤ widen i := by
    have h := x.good.tariff
    change x.s.g ≤ x.A
    linarith only [h.g_lt_w,x.headroom,x.dilation_pos]
  apply Loose.mk' _ x.dilation_pos.le
  · exact (x.gallery.beta.price.mul x.gallery.unit).mono (neg_le_iff_add_nonneg'.mp (neg_le_neg le))
  · exact (x.jac_price hz).mono (neg_le_neg le)
  · refine (x.low hz).mono ?_
    change 4*widen i + x.s.g ≤ _
    linarith only [le]

namespace Cert

variable {w} (r : w.Cert ζ)
include r

theorem loose {a} (ha : w.Pane a) : Loose (w.boost a) (widen i) := by
  have h := shot_rate (r.shot 0 a.1) (r.mem_axis ha 0)
  change Loose (w.boost ((r.shot 0 a.1).a (Solo.axis a.2))) _ at h
  rwa [r.a_axis] at h

theorem resonance [CameraLaw] [Heads] [ArcTheory] [ElemTheory] :
    ExactPrice (-(2*hard i)) w.resonance := by
  let x := r.shot 0 0
  have h : ExactPrice (-hard i) (w.y.b.hard t.h : KC) := x.good.n
  have τ : ExactPrice 0 w.y.b.tau := x.setup.ready.reg.tau
  unfold Wallet.resonance
  zprice [h,τ]

end Cert

section

omit [Pen.Press]

abbrev base (t : Order o) := t.d.q - buffer i.y / 100
abbrev margin (t : Order o) := base t - 8*hard i
abbrev hush (i : Issue) := vacuumFee i.y - spread i

/-- Sufficient number of steps to reach the Shield goal. -/
structure Enough (t : Order o) (Q : ℝ) (n : ℕ) : Prop where
  final : Q - buffer i.y ≤ base t + ↑n * Keyway.gain i.y - 4*hard i - spread i
  divergence : base t + ↑n * Keyway.gain i.y + 4*hard i ≤ Q - spread i
  clean : base t + ↑n * Keyway.gain i.y + 4*hard i ≤ margin t + (hush i - 10^6 * hard i)
  defect : (base t + ↑n * Keyway.gain i.y + 4*hard i) - base t + 16*hard i ≤ hush i

omit [Flute] [Camera] [E.Size] in
theorem fees (i : Issue) :
    0 ≤ hard i ∧ Keyway.gain i.y ≤ hard i ∧
    hard i ≤ spread i ∧
    10^8 * spread i ≤ buffer i.y ∧ 10^6 * buffer i.y ≤ hush i := by
  constructor
  · eprice [i.y.pos]
  refine ⟨?_,?_,?_,?_⟩ <;> eprice [i.y.pos]

omit [Camera] [Flute]

theorem Enough.of (n : ℕ) {Q} (u : Q ≤ t.d.q + 1000*buffer i.y)
    (hi : (n:ℝ) * Keyway.gain i.y ≤ Q - buffer i.y / 2 - base t)
    (lo : Q - buffer i.y / 2 - base t < (n:ℝ) * Keyway.gain i.y + Keyway.gain i.y) :
    Enough t Q n := by
  have ⟨p,g,s,r,b⟩ := fees i
  constructor <;> simp only [margin,base] at * <;>
    generalize ↑n * Keyway.gain i.y = k, hard i = N, Keyway.gain i.y = G,
      spread i = S, buffer i.y = B, hush i = H at * <;>
    price [p,g,s,r,b,lo,hi,u]

theorem seats {Q} (l : t.d.q + 10*buffer i.y ≤ Q)
    (u : Q ≤ t.d.q + 1000*buffer i.y) : ∃ n, Enough t Q n := by
  have h := i.y.pos
  have step : 0 < Keyway.gain i.y := by eprice [h]
  have pos : 0 ≤ Q - buffer i.y / 2 - base t := by eprice [h,l]
  let n := ⌊(Q - buffer i.y / 2 - base t) / Keyway.gain i.y⌋₊
  have hi : (n:ℝ) * Keyway.gain i.y ≤ _ := (le_div_iff₀ step).mp
    (Nat.floor_le (div_nonneg pos step.le))
  have lo := (div_lt_iff₀ step).mp (Nat.lt_floor_add_one ((Q - buffer i.y / 2 - base t) / Keyway.gain i.y))
  rw [add_mul,one_mul] at lo
  exact ⟨n,.of _ u hi lo⟩

theorem initial (t : Order o) : base t + hard i ≤ t.d.q - spread i := by
  unfold base
  linarith only [fees i]

theorem spread_le (t : Order o) : t.price ≤ margin t - spread i := by
  unfold margin base Order.price
  linarith only [fees i]

end

namespace Cert

variable {w} (r : w.Cert ζ)
include r

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem multiplier {d} (hd : margin t ≤ d) {s : KC} (p : Price d s) :
    Price t.price (s / w.resonance) := by
  rw [div_eq_mul_inv]
  refine (p.mul r.resonance.low.inv).mono ((spread_le t).trans ?_)
  linarith only [fees i,hd]

theorem fee_mul {p} {x T} (s : KC) (h : r.Fee x p T) {z}
    (hz : z ∈ (r.pose x).s.D) :
    ((s / w.resonance) • w.haul p.1)
      (sit (air x) ((r.pose x).a z)) = s • T z := by
  rw [Pi.smul_apply]
  have e : w.haul p.1 (sit (air x) ((r.pose x).a z)) = w.resonance • T z := h z hz
  rw [e,smul_smul,div_mul_cancel₀ _ r.resonance.low.ne_zero]

end Cert

end Price

/-!
## Return from the cabin

Pay for a neutral column by a metric note. It is entered in the boosted
frame. Trim it and descend to the spacetime of the wallet. The descent
formula with branch shares lets us check liftability; awake regularity
uses the weather on the cabin instead.
-/

section Return

omit [Pen.Press] [Camera] [Flute] [E.Size] in
theorem widths (i : Issue) : Wx.tiny i.y ≤ Campaign.width i.y := by
  change 2.10 * (i.y.f * db i.y.page) ≤ _
  eprice [i.y.pos]

/-- Unboosted metric in affine coordinates. -/
def silk (f : Bill) (x : Site) :=
  (w.boost (seat x)).unmetric (f x)

/-- Trimmed silk. -/
def hem (f : Bill) (x : Site) :=
  (w.gate (seat x) : KC) • w.silk f x

structure Fabrication (f : Bill) : Prop where
  cloth : w.Cloth f
  price : w.Priced (margin t) f
  symm (x) : x ∈ chairs w.Cabin → (f x).IsSymm

/-- Properties for descent. -/
structure Lining (g : Bill) : Prop where
  lifts : Lifts g
  support {x} : g x ≠ 0 → w.Cabin (seat x) ∧ w.Inked x.1.2
  awake : w.AwakeOn g
  price : w.Priced t.price g
  symm (x) : x ∈ chairs w.Cabin → (g x).IsSymm
  deck {φ σ ρ l k s} : Campaign.Dance i σ ρ φ → w.Partners φ l k →
    w.Cabin (l,s) → g ((ρ,k),s) = φ.mat (g ((σ,l),s))

namespace Fabrication

variable {w} {f : Bill} (h : w.Fabrication f) (r : w.Body ζ)
include h r

theorem support {x} (n : w.hem f x ≠ 0) :
    w.Cabin (seat x) ∧ w.Inked x.1.2 := by
  unfold hem silk at n
  have c := r.term.gate_cabin (fun e => n (by rw [e,KC.ofK_zero,zero_smul]))
  refine ⟨c,Classical.byContradiction (fun p => n ?_)⟩
  rw [h.cloth.off c p,map_zero,smul_zero]

theorem curtain {x} (c : x ∈ chairs w.Cabin) :
    w.hem f x = (w.curtain (seat x) : KC) • w.silk f x := by
  unfold hem
  by_cases p : w.Inked x.1.2
  · rw [r.term.gate_agree c p]
  unfold silk
  rw [h.cloth.off c p,map_zero,smul_zero,smul_zero]

theorem restore {x} (c : x ∈ chairs w.Cabin) (l : w.high (seat x)) :
    (w.boost (seat x)).metric (w.hem f x) = f x := by
  rw [h.curtain r c,(r.cabin.place c).curtain l,KC.ofK_one,one_smul]
  exact (r.boost_valid (Cabin.pane c)).metric_unmetric _

theorem pays : w.Priced t.price (w.silk f) :=
  fun _ c => ((r.loose (Cabin.pane c)).unmetric (h.price _ c)).mono (spread_le t)

variable [Fares] [Travel] [CameraLaw] [Heads]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem awake : w.AwakeOn (w.silk f) :=
  (AwakeOn.const ((unit w.y : KC)^2)).smul
    ((r.inverse_j.tr.mm (.of_fabric h.cloth.toFabric)).mm r.inverse_j)

theorem lined : w.Lining (w.hem f) where
  lifts := by
    refine .matrix fun i j => ?_
    let v := seat_lifts.post r.term.gate_lifts
    have mc : ∀ x, w.gate (seat x) ≠ 0 → x ∈ chairs w.Cabin :=
      fun _ => r.term.gate_cabin
    exact (plug_real v (((h.awake r).lift.entry i j).mono (fun x => mc x))
      (fun x n => (h.pays r x (mc x n)).entry i j)).congr
      (fun _ _ => KC.smul_def ..)
  support := h.support r
  awake := by
    have k : w.Fabric w.Cabin (fun x => (w.curtain (seat x) : KC)) :=
      r.term.fabric_curtain.map (g := fun x => (x : KC)) (.ofK .id) (fun _ a _ => a.ofK)
    exact ((AwakeOn.of_fabric k).smul (h.awake r)).congr fun _ c => (h.curtain r c).symm
  price x c := by
    rw [h.curtain r c]
    have p : Price 0 (w.curtain (seat x)) := .smoothTransition _
    simpa only [zero_add] using p.ofK.smul (h.pays r x c)
  symm x c := ((w.boost _).unmetric_symm (h.symm x c)).smul _
  deck {φ σ ρ l k s} d p c := by
    have e := (p.cabin s).mp c
    rw [h.curtain r (show ((σ,l),s) ∈ chairs w.Cabin from c),
      h.curtain r (show ((ρ,k),s) ∈ chairs w.Cabin from e)]
    unfold silk
    simp only [seat]
    have ce : w.curtain (l,s) = w.curtain (k,s) :=
      r.term.fabric_curtain.deck d p c e
    rw [← h.cloth.deck d p c e,p.unmetric c.pane,φ.mat_smul,ce]

end Fabrication

/-- Descend from affine to cartesian coordinates using the
branch shares. This formula is liftable and will recover the
affine value through the cabin without any share factors. -/
def garment (g : Bill) (σ) (x) :=
  w.chart.pad x • ∑ j, w.chart.share j x • g (sit σ (w.chart.back j x))

abbrev cabinBand := w.pos '' {a | w.Cabin a ∧ w.Inked a.1}
abbrev cabinZone := w.pos '' {a | w.Cabin a}

namespace Body

variable {w} (r : w.Body ζ)
include r

theorem lit {a} (c : w.Cabin a) : w.chart.light a = 1 := by
  obtain ⟨_,_,_,_,_,l⟩ := r.lucid.clear
  apply l.aperture.light
  refine lt_of_lt_of_le ?_ (c.pane.1.2 0.5 (by norm_num))
  exact (map_zero K.real).symm.trans_lt (K.real_strictMono (by norm_num))

theorem replicate {a b} (c : w.Cabin a) (d : w.chart.Same a b) : w.Pane b := by
  obtain ⟨_,_,_,_,_,l⟩ := r.lucid.clear
  have q := l.deck (r.lucid.lit c.pane.1) d
  refine ⟨?_,?_⟩
  · unfold Attached
    rw [← q.shine, ← q.canvas]
    exact c.pane.1
  · have e : w.pos a = w.pos b := d.pos
    rw [← e]
    exact c.pane.2

end Body

namespace Lining

variable {w} {g : Bill} (h : w.Lining g) (r : w.Body ζ)
include h r

theorem dup {a b} (c : w.Cabin a) (d : w.chart.Same a b) (σ) :
    g (sit σ b) = g (sit σ a) := by
  obtain ⟨l,s⟩ := a
  obtain ⟨k,t⟩ := b
  obtain ⟨e,p⟩ := r.duplicate c.pane (r.replicate c d) d.pos
  change s = t at e; subst t
  exact (h.deck (dance_id i σ) p c).trans (Rotate.Iso.mat_ident _)

theorem through {a} (c : w.Cabin a) (σ) : w.garment g σ (w.pos a) = g (sit σ a) := by
  have l : 0 < w.chart.light a := (r.lit c).symm ▸ one_pos
  have ok := r.lucid.chart
  have e : w.chart.pad (w.pos a) = 1 := (ok.pad_at l).trans (r.lit c)
  have p := lt_of_lt_of_eq one_pos e.symm
  rw [garment,e,one_smul]
  trans ∑ j, w.chart.share j (w.pos a) • g (sit σ a)
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases z : w.chart.share j (w.pos a) = 0
    · rw [z,zero_smul,zero_smul]
    · have b := lt_of_le_of_ne (ok.share _ _).1 (Ne.symm z)
      rw [h.dup r c ⟨l,lt_of_lt_of_eq p (ok.light_back p b).symm,(ok.pos_back p b).symm⟩]
  · rw [← Finset.sum_smul,ok.sum_share p,one_smul]

theorem band {σ x} (n : w.garment g σ x ≠ 0) : x ∈ w.cabinBand := by
  by_contra q
  apply n
  unfold garment
  by_cases z : w.chart.pad x = 0
  · rw [z,zero_smul]
  have ok := r.lucid.chart
  have p := lt_of_le_of_ne (ok.pad _).1 (Ne.symm z)
  rw [Finset.sum_eq_zero,smul_zero]
  intro j _
  by_cases z : w.chart.share j x = 0
  · rw [z,zero_smul]
  have b := lt_of_le_of_ne (ok.share _ _).1 (Ne.symm z)
  have : g (sit σ (w.chart.back j x)) = 0 := by
    by_contra e
    exact q ⟨_,h.support e,ok.pos_back p b⟩
  rw [this,smul_zero]

theorem rise : Lifts (Function.uncurry (w.garment g)) := by
  have geo := r.lucid.geometry
  have pos : Lifts (fun x : Sky × K4 => ((0 : Layer), x.2)) :=
    .pair (.const _) (.snd .id)
  refine (pos.post geo.pad.lifts).smul (.sum fun j _ => (pos.post (geo.share j).lifts).smul ?_)
  have back := pos.post (geo.back j).lifts
  exact ((LiftsOn.pair (.fst .id) back.fst).pair back.snd).post h.lifts

omit h in
theorem spin {x} (e : x ∈ w.cabinZone) (b c) :
    (Rotate.Iso.az b c).pos x ∈ w.cabinZone := by
  obtain ⟨a,s,rfl⟩ := e
  change w.Cabin a at s
  have p := r.slide s.pane b c
  exact ⟨_,(p.cabin a.2).mp s,p.pos s.pane⟩

theorem outside {x} (e : x ∉ w.cabinZone) (σ) : w.garment g σ x = 0 := by
  by_contra n
  obtain ⟨_,a,k⟩ := h.band r n
  exact e ⟨_,a.1,k⟩

theorem turn {σ ρ φ} (d : Campaign.Dance i σ ρ φ) :
    w.garment g σ = φ.pull (w.garment g ρ) := by
  obtain ⟨b,c,rfl⟩ : ∃ b c, φ = .az b c := by
    rcases d with ⟨_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩
    · exact ⟨0,0,Rotate.Iso.az_zero.symm⟩
    · exact ⟨_,_,rfl⟩
  symm
  rw [Rotate.Iso.pull_eq_iff]
  intro x
  by_cases e : x ∈ w.cabinZone
  · obtain ⟨⟨l,s⟩,e,rfl⟩ := e
    change w.Cabin (l,s) at e
    have p := r.slide e.pane b c
    rw [← p.pos e.pane,h.through r e,h.through r ((p.cabin s).mp e)]
    exact h.deck d p e
  have z : (Rotate.Iso.az b c).pos x ∉ w.cabinZone := by
    intro hx
    have k := spin r hx (-b) (-c)
    rw [← Rotate.Iso.symm_az,Rotate.Iso.pos_symm_pos] at k
    exact e k
  rw [h.outside r e,h.outside r z,Rotate.Iso.mat_zero]

theorem weather {j A x}
    (trip : Wx.Trip i.ann (Wx.activeScope i.y ((exhibit i).down t.d.r) j) A x) :
    Arc (fun v => w.garment g (A v) (x v)) := by
  by_cases e : ∃ v ∈ delta, x v ∈ w.cabinZone
  · obtain ⟨_,hv,_,c,k⟩ := e
    obtain ⟨a,p,eq,f⟩ := r.cabin.enter trip hv c k.symm
    have s := r.cabin.carry p ⟨_,hv,eq.symm ▸ c⟩
    refine (h.awake.calm ⟨p,fun _ => s.all⟩).congr fun _ ht => ?_
    rw [f ht]
    exact (h.through r (s.all ht) _).symm
  exact (Arc.const 0).congr fun _ hv => (h.outside r (fun z => e ⟨_,hv,z⟩) _).symm

variable [Fares]

theorem width : UniformZ (Campaign.width i.y) (Function.uncurry (w.garment g)) where
  lifts := h.rise r
  hol x := by
    intro f a m
    by_cases e : ∃ v ∈ delta, (f v).2 ∈ w.cabinZone
    · obtain ⟨v,hv,b,c,k⟩ := e
      have s := r.cabin.carry ((r.cabin.place c).seed (f v).1) ⟨_,zero_mem_delta,c⟩
      have visits := (r.plan _).visits s.trips.2
      refine h.weather r (visits.nudge a.fst a.snd (fun v' hv' => ?_))
      change f v' ∈ disc (Wx.tiny i.y) ((f v).1,w.pos b)
      rw [k]
      refine disc_anti (widths i) (show f v' ∈ disc _ (f v) from ?_)
      rw [disc_eq (m hv)]
      exact m hv'
    exact (Arc.const 0).congr fun _ hv => (h.outside r (fun z => e ⟨_,hv,z⟩) _).symm

theorem note : t.Note (w.garment g) where
  width := h.width r
  deck d := h.turn r d
  active := by
    rintro _ ⟨j,rfl⟩ A p b
    exact h.weather r (x := i.ann.pocketChart ∘ p) ⟨_,b,fun _ _ => rfl⟩
  symm σ x := by
    by_cases z : w.garment g σ x = 0
    · rw [z]; exact Matrix.isSymm_zero
    obtain ⟨a,⟨c,_⟩,rfl⟩ := h.band r z
    rw [h.through r c]
    exact h.symm _ c
  price σ x := by
    by_cases z : w.garment g σ x = 0
    · rw [z]; exact Price.zero
    obtain ⟨a,⟨c,_⟩,rfl⟩ := h.band r z
    rw [h.through r c]
    exact h.price _ c
  support z := by
    obtain ⟨a,⟨c,n⟩,rfl⟩ := h.band r z
    exact r.hot c.pane n

omit [Fares] in
theorem zoned [Cal.ZoomTheory] : w.Zoned (t.fee (w.garment g)) := by
  intro σ x n
  by_cases e : x ∈ w.cabinBand
  · obtain ⟨_,⟨c,z⟩,k⟩ := e
    exact ⟨_,c.pane,z,k⟩
  have eg : (fun _ => 0) =ᶠ[nhdsZ x] w.garment g σ :=
    (show NearZ x _ from (r.cabin.clopen.compl.near e).mono
      (fun _ y => (Classical.byContradiction fun v => y (h.band r v)).symm))
  have l := EE.Spot.linDensity_linear (i.h.lam : KC) (Raw.vol (o.venue σ)) (o.venue σ)
  exact (n ((l.congr (fun _ _ => Cal.nice_const _) eg).symm.trans (l.zero x))).elim

end Lining

namespace Fabrication

variable {w} {f : Bill} (h : w.Fabrication f) (r : w.Body ζ)
include h r

variable [Fares] [Travel] [CameraLaw] [Heads]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem buy [Cal.ZoomTheory] :
    ∃ g : paidField, t.Note g ∧ w.Can (w.haul (t.fee g)) ∧
      ∀ σ a, w.Cabin a → w.high a →
        (w.boost a).metric (g σ (w.pos a)) = f (sit σ a) := by
  have l := h.lined r
  refine ⟨_,l.note r,
    ⟨_,r.good.metric r.physical (l.note r),l.zoned r,fun _ _ => rfl⟩,
    fun σ a c k => ?_⟩
  rw [l.through r c]
  exact h.restore r (x := sit σ a) c k

end Fabrication

end Return

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
