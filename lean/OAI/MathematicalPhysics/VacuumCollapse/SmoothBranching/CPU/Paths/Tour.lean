module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Invoice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.TrekAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketFlight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Pricing a shot

The arbitrary-trek case. After sparse insertions achieving coherence,
choose an itinerary. Enforce coherence also in frequency at the entry
cuts of all crossings. Apply the kernel theorem each crossing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow Ultra.UPar

section

open Ultra Param Pass Ch Geo Cal Stab Code Set

local notation "ly" => Budget.level YY

/-! ## Off-horizon frequency preservation -/

variable [Scale] [Clock] [Drum] [Gait] {D : Hy Shot} {T T' : Hy Trace}

omit [Scale] [Gait] in
theorem AtCut.band {t : Hy ℝ} (h : AtCut t T T') (pos : Ev (0 < T.f.freq t)) :
    Ev (Factor 2 (T'.f.freq t) (T.f.freq t)) :=
  factor_two (by
    have g := h.2
    unfold Track.freq at *
    unfold phaseErr at g
    ugrow [g,pos])

variable [ClockOK] [Built] [Badges] [Ribbons] [PermitAPI]
    {s t : Hy ℝ} (v : Viable D T)
include v

theorem Viable.persists (hs : Ev (s ∈ Icc T.s T.t)) (ht : Ev (t ∈ Icc s T.t))
    (clear : ¬ Horizon (T.f.beam g₀ s)) :
    ¬ Horizon (T.f.beam g₀ t) :=
  fun h => clear (PermitAPI.red (v.alive_at hs)
    (v.travels.mono hs.left ht.left ht.right) h)

theorem Viable.pitch [TravelAPI]
    (band : Ev (D.u' ∈ Icc (b/4) 1))
    (hs : Ev (s ∈ Icc T.s T.t))
    (clear : ¬ Horizon (T.f.beam g₀ s)) :
    Pitch D.u' (T.f.freq s) :=
  ⟨v.tgt.std,band.left,band.right,v.travels.follows.pos hs,
   (by
     refine .trans ?_ v.tgt.rate.1
     by_contra drop
     exact clear (PermitAPI.drop (v.alive_at hs)
       (v.travels.mono hs.left hs.right (.of_forall le_rfl)) drop)),
   v.floor hs⟩

omit [ClockOK] in
theorem Viable.transfer (hs : Ev (s ∈ Icc T.s T.t)) (clear : ¬ Horizon (T.f.beam g₀ s))
    {b : Hy Beam} (g : b.gap (T.f.beam g₀ s) ≺[ly] 1) :
    ¬ Horizon b :=
  fun h => clear (PermitAPI.transfer h g ((v.travels.follows.ok hs).mono fun h eq =>
    h.1 ((sp_tx ..).symm.trans ((congrArg sp eq).trans sp_zero))))

end

section
open scoped RealArith
open Ultra Param Pass Ch Geo Cal Stab Code Set

local notation "ly" => Budget.level YY

/-! ## Boarding a trek

T : reference trace, chosen to determine the itinerary
P : a new trace, after anchoring passage frequencies
-/

def boarding (D : Shot) (w : Trek) : ℕ → ℕ
  | 0 => cutAt D.G (w.via 0).l
  | i+1 => cutAt D.G (w.via i).r

structure Tour where
  n : Fld
  D : Shot
  F : Finset ℝ
  T : Trace
  w : Trek
  M : Masks
  P : Trace

namespace Tour
variable (x : Tour)

abbrev cut := boarding x.D x.w
abbrev p := x.w.via

def K (i : ℕ) := x.P.f.freq (x.D.G.time (x.cut i))

variable [Device] [Annual] [UIdx]

def voucher (D : Shot) := actual (cal.label (cal.cycle D.l))

variable [Scale]

def d : Rig := ⟨x.D.l,x.D.r,x.n,x.D.F,x.D.G,x.M,x.D.l,voucher x.D,hh,x.D.u'⟩

variable [Gait] [Built]

def via (i : ℕ) (I : Image × ℝ) : Crossing :=
  x.d.via (x.p i) (x.cut i) (x.cut (i+1)) (x.K i) I

def line (I : ℕ → Image × ℝ) : Line where
  last := x.w.n - 1
  cut := x.cut
  via i := x.via i (I i)

end Tour

variable [Scale] [Device] [Annual] [Built] [Badges] [Ribbons]
    [Drum] [Gait] [Graphite] [Bench] [Stock] [Scope]

structure Boarding (x : Hy Tour) : Prop where
  stitch : Stitch x.D x.M
  rig : Rigged x.d
  large : 1 ≲[powb] ‖x.D.read x.M‖
  band : Ev (x.D.u ≤ 1 ∧ x.D.u' ∈ Icc (b/4) 1)
  menu : Ev (Lists x.D.G x.F cal.P)
  ref : Viable x.D x.T
  trek : Trek.Ready x.F cal.P (metric (clean x.d.τ)) x.T.s x.T.t x.T.f x.w
  live : Live x.D x.M x.P
  pass {T : Hy Trace} {i : Hy ℕ} : Live x.D x.M T → Slot x.D i →
    ¬ Horizon (x.T.f.beam g₀ (x.D.G.time i)) →
    (T.f.beam g₀ (x.D.G.time i)).gap (x.T.f.beam g₀ (x.D.G.time i)) ≺[ly] 1
  at_cut {T : Hy Trace} {i : Hy ℕ} : Live x.D x.M T → Ev (i < x.w.n) →
    Slot x.D (x.cut i) → AtCut (x.D.G.time (x.cut i)) x.P T

namespace Boarding
open scoped Ultra.LocalTools

variable {x : Hy Tour} (q : Boarding x) {i : Hy ℕ}
include q

theorem board (hi : Ev (i < x.w.n)) :
    Ev (x.cut i = cutAt x.D.G (x.p i).l) := by
  let j : Hy ℕ := i-1
  by_cases z : Ev (i = 0)
  · exact z.mono fun z => by rw [z]; rfl
  have r : Ev (i = j+1) := (ev_not.mpr z).mono fun h => (Nat.sub_add_cancel (by omega)).symm
  have h := q.trek.joint (filter_all _ => show j+1 < _ from by rw [← ¡r]; exact ¡hi)
  filter_upwards [h.common,r] with _ h r
  rw [r]
  exact congrArg (cutAt x.D.G) (congrArg (· 0) h.1)

theorem drift :
    Ev (|x.T.s-x.D.G.start| ≤ 1 ∧ |x.T.t-x.D.G.stop| ≤ 1) := by
  have s := Snug.trans q.ref.src.time q.stitch.srcTime
  have t := Snug.trans q.ref.tgt.time q.stitch.dstTime
  unfold Snug at *
  ugrow [s,t]

structure Seated (x : Hy Tour) (i : Hy ℕ) : Prop where
  left : Slot x.D (x.cut i)
  right : Slot x.D (x.cut (i+1))
  piece : Piece x.D (x.cut i) (x.cut (i+1))
  l : Ev ((x.p i).l = x.D.G.time (x.cut i))
  r : Ev ((x.p i).r = x.D.G.time (x.cut (i+1)))
  lt : Ev ((x.p i).l < (x.p i).r)

theorem seat (hi : Ev (i < x.w.n)) : Seated x i := by
  have huge : Huge YY L := q.ref.ok.huge.log
  have big : Ev (2 < 0.3*t*L) :=
    filter_all _ => (div_lt_iff₀' ¡(show Ev (0 < 0.3*t) by upar)).mp
      ¡(huge (2/(0.3*t)) (by upar))
  have s := q.trek.segment hi
  have order : Ev (x.D.G.start+1 ≤ (x.p i).l ∧ (x.p i).l < (x.p i).r ∧
      (x.p i).r ≤ x.D.G.stop-1) := by
    filter_upwards [big,q.drift,s.order] with _ b d o
    unfold Separated at o
    unfold Tour.p
    have ds := (abs_le.mp d.1).1
    have de := (abs_le.mp d.2).2
    constructor
    · rarith [ds,o.1,b]
    constructor
    · rarith [o.2.1,b]
    · rarith [de,o.2.2,b]
  have l : Ev (x.cut i ∈ Ioo x.D.G.lo x.D.G.hi ∧ (x.p i).l = x.D.G.time (x.cut i)) := by
    filter_upwards [order,q.board hi,s.menu,q.menu] with _ o b m f
    rw [b]
    exact f.cut _ m.1 ⟨o.1,o.2.1.le.trans o.2.2⟩
  have r : Ev (x.cut (i+1) ∈ Ioo x.D.G.lo x.D.G.hi ∧
      (x.p i).r = x.D.G.time (x.cut (i+1))) :=
    filter_all _ => (¡q.menu).cut _ (¡s.menu).2
      ⟨(¡order).1.trans (¡order).2.1.le,(¡order).2.2⟩
  refine ⟨l.left,r.left,?_,l.right,r.right,order.right.left⟩
  filter_upwards [l,r,q.stitch.mesh.good.fits,order] with _ l r f o
  rw [l.2,r.2] at o
  exact ⟨l.1.1.le,lt_of_not_ge (fun g => o.2.1.not_ge (f.mono r.1.1.le g l.1.2.le)),r.1.2.le⟩

/-- At either endpoint cut, any surviving trace is close. -/
theorem arrives {f : Hy Face} {s : Hy ℝ} {j : Hy ℕ} {T : Hy Trace}
    (v : Live x.D x.M T)
    (hj : Slot x.D j) (clear : ¬ Horizon (x.T.f.beam g₀ (x.D.G.time j)))
    (t : Touch x.T.f s f) (e : Ev (s = x.D.G.time j)) :
    (T.f.beam g₀ (T.g.time j)).gap f.stamp ≺[ly] 1 := by
  have g : (x.T.f.beam g₀ (x.D.G.time j)).gap f.stamp ≺[ly] 1 := by
    uswap t.1
    exact e.mono fun h => by dsimp only; rw [h]
  uswap gap_trans_strict (q.pass v hj clear) g
  exact (v.1.inner hj).mono fun h => by rw [h]

variable [DeviceOK] [PermitAPI] [TravelAPI]

omit [DeviceOK] [PermitAPI] [TravelAPI] in
theorem left (hi : Ev (i < x.w.n)) :
    ¬ Horizon (x.T.f.beam g₀ (x.D.G.time (x.cut i))) := by
  intro h
  exact (q.trek.segment hi).clear (by
    uswap h
    exact (q.seat hi).l.mono fun e => congrArg _ e.symm)

omit [TravelAPI] in
theorem right (hi : Ev (i < x.w.n)) :
    ¬ Horizon (x.T.f.beam g₀ (x.D.G.time (x.cut (i+1)))) := by
  have b := q.seat hi
  exact q.ref.persists (q.ref.slot b.left) (ev_and.mpr
    ⟨filter_all _ => by rw [← ¡b.l,← ¡b.r]; exact (¡b.lt).le,
      (q.ref.slot b.right).right⟩) (q.left hi)

theorem runway (hi : Ev (i < x.w.n)) :
    Runway x.d (x.p i) (x.cut i) (x.cut (i+1)) (x.K i) :=
  let s := (q.trek.segment hi).ok
  let b := q.seat hi
  let p := q.live.1.pitch q.band.right (q.live.1.slot b.left)
    (q.ref.transfer (q.ref.slot b.left) (q.left hi) (q.pass q.live b.left (q.left hi)))
  ⟨b.piece.and (b.l.and b.r),p,s.bright,s.left,s.right,s.near_left,s.near_right⟩

variable [BuiltOK]

theorem stop (hi : Ev (i < x.w.n)) {I : Hy (Image × ℝ)} (cl : Clearance (x.via i I) 2 1) :
    Stopover x.D x.M (x.via i I) (x.cut i) (x.cut (i+1)) (voltsDrop x.w i) := by
  have : Fact Scale.Ok := ⟨q.ref.ok⟩
  have r := q.runway hi
  have b := q.seat hi
  have s := q.trek.segment hi
  have placed : Placed x.D x.M (x.via i I) (x.cut i) (x.cut (i+1)) :=
    r.placed cl
  refine ⟨r.tariff q.rig.wave I,placed,r.left.sharp,cl.radius,cl.port,?_⟩
  intro T v
  have l := q.arrives v b.left (q.left hi) s.left b.l
  have h := q.arrives v b.right (q.right hi) s.right b.r
  refine ⟨l,?_,v.1.cleared placed.slot q.stitch.toTimed cl l h ?_⟩
  · exact filter_all _ => by
      rw [¡(v.1.inner b.left),¡(v.1.inner b.right),← ¡b.l,← ¡b.r]
      exact ⟨(¡s.order).2.1,rfl⟩
  · have e := (q.at_cut v hi b.left).band (q.live.1.travels.follows.pos (q.live.1.slot b.left))
    exact filter_all _ => by rw [¡(v.1.inner b.left)]; exact ¡e

theorem backdrop (hi : Ev (i+1 < x.w.n)) {I I' : Hy (Image × ℝ)}
    (cl : Clearance (x.via i I) 2 1) (cl' : Clearance (x.via (i+1) I') 2 1) :
    Backdrop (x.via i I) (x.via (i+1) I') (x.w.marked i) (x.w.spark i) x.D.u'
      (voltsDrop x.w (i+1)) := by
  have s := q.stop hi cl'
  have k := q.trek.joint hi
  refine ⟨s.tariff,cl.radius,cl'.port,fun h =>
    ⟨⟨(q.runway (hi.mono Nat.lt_of_succ_lt)).right.sharp,s.soft,k.common⟩,
     k.rank ((ev_not.mpr h).mono (by simp))⟩,?_⟩
  intro m
  have e := k.at_mark m
  refine ⟨⟨k.edge.left,?_⟩,e.right.mono Eq.symm,e.left.mono Eq.symm⟩
  have b := q.seat hi
  uswap q.ref.alive_at (q.ref.slot b.left)
  exact filter_all _ => by rw [Spark.time,← ¡e.left,← ¡b.l]; rfl

theorem scene (pos : Ev (0 < x.w.n)) {I : Hy (ℕ → Image × ℝ)}
    (h : ∀ i : Hy ℕ, Ev (i < x.w.n) → Clearance (x.via i (I i)) 2 1) :
    Scene x.D x.M (x.line I) x.w := by
  have lt {i : Hy ℕ} (hi : Ev (i ≤ (x.line I).last)) : Ev (i < x.w.n) := by
    filter_upwards [pos,hi] with _ p h
    change _ ≤ x.w.n - 1 at h
    omega
  refine ⟨q.stitch,q.trek.std.map (·-1),?_,?_,fun hi => q.stop (lt hi) (h _ (lt hi)),
    fun hi => q.backdrop (lt hi) (h _ (lt (hi.mono le_of_lt))) (h _ (lt hi)),
    fun hi => q.trek.joint (lt hi)⟩
  · exact (slot_iff.mp (q.seat pos).left).mono fun s => ⟨le_rfl,s.1,s.2.le⟩
  · exact (slot_iff.mp (q.seat (lt (.of_forall le_rfl))).right).mono fun s =>
      ⟨s.1.le,s.2,le_rfl⟩

end Boarding

namespace Boarding
open scoped Ultra.LocalTactic

variable {x : Hy Tour} (q : Boarding x)
include q

theorem duration {g : Hy ℝ} (e : Ev (g = if x.w.n = 0 then 0
    else (x.p (x.w.n-1)).r - (x.p 0).l)) :
    FitsDuration x.D g := by
  have ext := q.trek.exterior (q.ref.src.std.map₂ q.ref.tgt.std (·-·)) (by
    ugrow [q.ref.src.rate,q.ref.tgt.rate,q.ref.ok.pos])
  have big : Ev (2 < L) := q.ref.ok.huge.log _ (by upar)
  filter_upwards [q.band,q.ref.tgt.pos,big,e,ext,q.drift] with _ b p l e ext d
  constructor
  · rarith [b.1,p]
  rw [e]
  unfold Tour.p
  unfold Trek.exterior at ext
  rarith [ext,l,(abs_le.mp d.2).1,(abs_le.mp d.1).2]

theorem span (pos : Ev (0 < x.w.n)) :
    FitsDuration x.D (x.D.G.time (x.cut (x.w.n-1+1)) - x.D.G.time (x.cut 0)) := by
  have k : Ev (x.w.n-1 < x.w.n) := pos.mono (by intros; omega)
  exact q.duration (filter_all _ => by
    rw [ite_eq_right (¡pos).ne',← ¡(q.seat pos).l,← ¡(q.seat k).r])

variable [DeviceOK] [PermitAPI] [TravelAPI] [Master] [SketchAPI]
    [Program] [CartoonAPI] [CartoonCloseAPI] [Soundstage] [Rain] [Ruler] [Ink] [PassTheory]

theorem images : ∃ I : Hy (ℕ → Image × ℝ),
    ∀ i : Hy ℕ, Ev (i < x.w.n) → Clearance (x.via i (I i)) 2 1 := by
  obtain ⟨I,h⟩ := Local.choose (k := YY)
    (fun i c => Clearance (x.via i c) 2 1) (by show_local)
  refine ⟨I,fun i hi => h _ (q.trek.std.of_le (hi.mono le_of_lt)) ?_⟩
  have r := q.runway hi
  obtain ⟨c,h,_⟩ := q.rig.choose_image (extra := fun _ => True) r
    (PassTheory.image (q.rig.exposed r))
    (R := 2) (ζ := 1) ⟨by upar,by upar⟩ ⟨by upar,by upar⟩
  exact ⟨c,h⟩

variable [EngineTheory] [BuiltOK] [Colors] [RibbonsOK] [AnnualOK]
    [Geo.WireAPI] [TestAPI]

theorem invoice : Invoiced x.D ‖x.D.read x.M‖ := by
  by_cases p : Ev (0 < x.w.n)
  · obtain ⟨I,h⟩ := q.images
    exact (q.scene p h).invoice q.large (q.span p)
  exact q.stitch.empty (q.duration ((ev_not.mpr p).mono fun p =>
    (ite_eq_left (show _ from by omega)).symm))

end Boarding

/-! ## Selecting the tour -/

def Offers (F : Hy (Finset ℝ)) : Prop :=
  ∀ {τ : Hy Trial} {s t : Hy ℝ} {f : Hy Track},
    Alive s → Travels g₀ s t f → Here s τ →
      ∃ w : Hy Trek, Trek.Ready F cal.P (metric (clean τ)) s t f w

variable [DeviceOK] [PermitAPI] [TravelAPI] [Master] [SketchAPI]
    [Program] [CartoonAPI] [CartoonCloseAPI] [Soundstage] [Rain] [Ruler] [Ink] [PassTheory]
    [EngineTheory] [BuiltOK] [Colors] [RibbonsOK] [AnnualOK]
    [Geo.WireAPI] [TestAPI]

theorem Rolling.invoice {D : Hy Shot} {n : Hy Fld} {r₀ r₁ : Hy ℝ}
    {F : Hy (Finset ℝ)}
    (r : Rolling D) (tm : Timed D)
    (sk : Sketch n D.l D.r r₀ r₁ D.F) (large : 1 ≲[powb] ‖D.read 1‖)
    (band : Ev (D.u ≤ 1 ∧ D.u' ∈ Icc (b/4) 1))
    (menu : Ev (Lists D.G F cal.P)) (offer : Offers F) :
    Invoiced D ‖D.read 1‖ := by
  obtain ⟨M,h,c⟩ := r.cohere .one large
  obtain ⟨T,v⟩ := h.live r large
  have here : Here T.s (Tour.voucher D) :=
    airing_here ⟨sk.showing.left,.of_forall rfl⟩ (r.near v.1 v.1.travels.left).symm
  obtain ⟨w,g⟩ := offer v.1.alive v.1.travels here
  let z : Hy (Finset ℕ) := (Finset.range w.n).image (boarding D w)
  have s : Std YY z.card := g.std.of_le (.of_forall
    (Finset.card_image_le.trans_eq (Finset.card_range _)))
  have sparse : SparseCuts z := by
    have big : Ev (1 < L) := r.ok.huge.log _ (by upar)
    unfold SparseCuts
    ugrow [big,r.ok.L_pos,(s.map (↑)) |>.level_bound]
  obtain ⟨N,k,a⟩ := r.anchor h.mask sparse
  have e := h.trans k
  obtain ⟨P,p⟩ := e.live r large
  let x : Hy Tour := ⟨n,D,F,T,w,N,P⟩
  have board : Boarding x :=
    { stitch := ⟨tm,r,k.mask.mono r.ok (by upar)⟩
      rig := ⟨⟨_,_,sk⟩,.refl _,.of_forall rfl,tm.mesh,k.mask,⟨r.ok.pos,.rfl,.rfl⟩⟩
      large := large.trans (e.le.mono sub_le_powb)
      band := band
      menu := menu
      ref := v.1
      trek := g
      live := p
      pass := fun l i cl => by
        simpa only [x, Beam.gap_comm] using c _ _ v (k.subset l) _ i cl
      at_cut := fun l hi slot => a _ _ p l _ slot (hi.mono fun hi =>
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)) }
  exact board.invoice.mono e.le

end

section
open Ultra Param Pass Ch Geo Cal Stab Code Set

/-! ## The two signs -/

def Shot.neg (D : Shot) : Shot :=
  { D with b := D.b.neg, b' := D.b'.neg, X := star D.X, Y := star D.Y }

theorem Timed.neg [Gait] {D : Hy Shot} (h : Timed D) : Timed D.neg :=
  ⟨h.mesh,h.srcTime,h.dstTime⟩

/-! ### High-frequency match -/

def NarrowWhenHigh (σ u : Hy ℝ) : Prop :=
  Ev (0.40 < u) → Ev (σ = 1/3)

theorem NarrowWhenHigh.rate {σ u : Hy ℝ} (w : NarrowWhenHigh σ u)
    (h : Ev (0.99 ≤ u)) : Ev (0.32 ≤ matchRate σ u) := by
  filter_upwards [h,w (h.mono (lt_of_lt_of_le (by norm_num)))] with _ h e
  rw [e]
  exact Packet.le_matchRate h (by norm_num)

variable [Scale] [Clock] [Drum] [Gait] [Built] [TravelAPI] [ClockOK]

theorem Viable.precise {D : Hy Shot} {T : Hy Trace} (v : Viable D T)
    (width : NarrowWhenHigh D.σ D.u) (width' : NarrowWhenHigh D.σ' D.u')
    (high : Ev (0.99 ≤ D.u')) :
    FastBeat g₀ 0.32 T.s T.t T.f ∧
      OnBeam 0.32 D.b (T.f.beam g₀ T.s) ∧
      OnBeam 0.32 D.b' (T.f.beam g₀ T.t) :=
  ⟨v.fast.of_le v.ok (by upar [high]),
   v.src.onBeam.of_le v.ok (width.rate (filter_all _ => (¡high).trans ¡v.mono)),
   v.tgt.onBeam.of_le v.ok (width'.rate high)⟩

end

section
open Ultra Param Pass Ch Geo Cal Stab Code Set

variable [Scale] [Clock] [Drum] [Built] [Ribbons] [Badges]

/-- Licensed price with some room in the imprint calibration. -/
def Licensed (D : Hy Shot) (z : Hy ℝ) : Prop :=
  ∃ v v' : Hy ℝ, Ev (0.99 ≤ D.u') ∧
    z ≲[sub] hh ^ (-((D.u - D.u') * S + (v - v') + priceFee)) ∧
    ∀ c c' : Hy Beam, Freq c.k D.u → Freq c'.k D.u' →
      D.b.gap c ≲[sub] hh ^ (0.32 : ℝ) → D.b'.gap c' ≲[sub] hh ^ (0.32 : ℝ) →
      Catch 0.31 v c ∧ Fire 0.31 v' c' ∧ Ev (imprint c c')

variable {D : Hy Shot} {z : Hy ℝ}

theorem Licensed.of_neg (h : Licensed D.neg z) : Licensed D z := by
  simpa only [Licensed,Shot.neg,Beam.gap_neg_left] using h

variable [Gait] [SparkAPI] [TravelAPI] [ClockOK]

theorem Invoiced.licensed (h : Invoiced D z)
    (ok : Scale.Ok) (width : NarrowWhenHigh D.σ D.u) (width' : NarrowWhenHigh D.σ' D.u')
    (large : ¬ z ≲[sub] hh ^ (-((D.u - D.u') * S + priceFee))) :
    Licensed D z := by
  obtain ⟨W,price,paid⟩ := h
  unfold loss at price
  have big : Ev (7 < (W:ℝ)) := by
    by_contra small
    exact large (price.trans (ok.rpow_le (by upar [ev_not.mpr small])))
  obtain ⟨hi,T,e,f,v,left,right,loss⟩ := paid big
  have high : Ev (0.99 ≤ D.u') := by upar [hi]
  obtain ⟨fast,s,t⟩ := v.precise width width' high
  refine ⟨e.voltsHere,f.voltsHere,high,price.trans (ok.rpow_le (by upar [loss])),?_⟩
  intro c c' a a' g g'
  have sc := s.transfer g (a.nonzero_of_pos ok v.src.pos)
  have tc := t.transfer g' (a'.nonzero_of_pos ok v.tgt.pos)
  have l := SparkAPI.receipt v.alive v.travels fast left sc tc
  exact ⟨l.1,(SparkAPI.receipt v.alive v.travels fast right sc tc).2.1,
    l.2.2 ((ok.rpow_le (by upar [hi])).trans (a'.same_norm ok v.tgt.pos).2)⟩

end

section
open Ultra Param Pass Ch Geo Cal Stab Code Set

def Shot.wPair [Clock] [Green] [UIdx] (D : Shot) (n : Fld) : ℂ :=
  pair D.X (Ch.w n D.l D.Y)

variable [Scale] [Clock] [Drum] [Gait] [Green]

/-- A packet pair represented in both signs by the short-step expansion. -/
structure BothSigns (D : Hy Shot) (n : Hy Fld) : Prop extends Timed D where
  pos : Rolling D
  neg : Rolling D.neg
  sum : ‖D.wPair n - (D.read 1 + star (D.neg.read 1))‖ ≺[powb] 1

/-- The sketch covers the target. -/
def Covers (r₁ : Hy ℝ) (B : Hy Beam) : Prop :=
  ∃ d : Hy ℝ, Std YY d ∧ Ev (rad (sp B.x) ≤ d ∧ d < r₁)

theorem bothSigns [Master] [Graphite] [SketchAPI] [EngineTheory] [ClockOK]
    [TestAPI] [Latency] [Act3] {D : Hy Shot} {n : Hy Fld} {r₁ r₂ : Hy ℝ}
    (sk : Sketch n D.l D.r r₁ r₂ D.F) (tm : Timed D)
    (w : WPair n D.l D.r D.b D.b' D.u D.u' D.Y D.X)
    (spatial : Freq (sp D.b'.k) D.u') (c : Covers r₁ D.b')
    (src : Focused D.σ D.u D.b D.Y) (tgt : Focused D.σ' D.u' D.b' D.X) :
    BothSigns D n := by
  have g := tm.grid src tgt
  have ok := w.window.ok
  exact ⟨tm,rolling sk src tgt g,rolling sk (src.conj ok) (tgt.conj ok) g.conj,
    sk.pair_w ⟨tgt,by upar [w.high],spatial⟩ w.high w.tgt.center w.tgt.time c src
      (by upar [w.src.range.right]) w.src.center w.src.time g⟩

end

open Ultra Param Pass Ch Geo Cal Stab Code Set

variable [Device] [Annual] [Built] [Badges] [Ribbons] [Green]
    [Drum] [Gait] [Graphite] [Bench] [Stock] [Scope]
    [DeviceOK] [PermitAPI] [TravelAPI] [Master] [SketchAPI]
    [Program] [CartoonAPI] [CartoonCloseAPI] [Soundstage] [Rain] [Ruler] [Ink] [PassTheory]
    [EngineTheory] [BuiltOK] [Colors] [RibbonsOK] [AnnualOK]
    [Geo.WireAPI] [TestAPI] [SparkAPI]

theorem BothSigns.licensed [Scale] {D : Hy Shot} {n : Hy Fld} {r₁ r₂ : Hy ℝ}
    {F : Hy (Finset ℝ)}
    (h : BothSigns D n) (sk : Sketch n D.l D.r r₁ r₂ D.F)
    (width : NarrowWhenHigh D.σ D.u) (width' : NarrowWhenHigh D.σ' D.u')
    (band : Ev (D.u ≤ 1 ∧ D.u' ∈ Icc (b/4) 1)) (order : Ev (D.u' ≤ D.u))
    (menu : Ev (Lists D.G F cal.P)) (offer : Offers F)
    (large : ¬ ‖D.wPair n‖ ≲[sub] hh ^ (-((D.u - D.u') * S + priceFee))) :
    Licensed D ‖D.wPair n‖ := by
  have ok := sk.engine.ok
  have nn : 1 ≲[powb] ‖D.wPair n‖ := by
    have e := ok.rpow_le (a := 0) (b := -((D.u-D.u')*S+priceFee)) (by upar [order])
    simp only [Real.rpow_zero] at e
    have d : hh ^ (-((D.u - D.u') * S + priceFee)) ≺[sub] ‖D.wPair n‖ := large
    ugrow [d,e,sub_le_powb]
  rcases w_branch nn h.sum with ⟨le,big⟩ | ⟨le,big⟩
  · exact ((h.pos.invoice h.toTimed sk big band menu offer).mono le).licensed ok
      width width' large
  · exact .of_neg (((h.neg.invoice h.toTimed.neg sk big band menu offer).mono le).licensed ok
      width width' large)

variable [TrekAPI] [Tempo] [ThinAPI] [BoxChartAPI] [Latency] [Act3]

theorem makePriceAPI : PriceAPI where
  price_sep := by
    intro sc n l r b b' u u' Y X w spatial sep order large
    obtain ⟨F,s,f,offer⟩ := TrekAPI.menu
    obtain ⟨G,g,m⟩ := grid_listing std_cal_P (.of_forall cal.P_pos) s f
      (w.src.time.left.and (w.tgt.time.right.and sep))
    obtain ⟨_,_,F₀,sk,-,c⟩ := w.choose_sketch
    obtain ⟨σ,src,width⟩ := w.src.focused
    obtain ⟨σ',tgt,width'⟩ := w.tgt.focused
    let D : Hy Shot := ⟨l,r,F₀,G,b,b',u,u',σ,σ',Y,X⟩
    have tm : Timed D := ⟨g,(Snug.of_eq m.left).symm,(Snug.of_eq m.right.left).symm⟩
    have h := bothSigns sk tm w spatial c src tgt
    obtain ⟨v,v',high,bd,k⟩ := h.licensed sk width width'
      (w.src.range.right.and (w.high.and w.tgt.range.right)) order m.right.right offer large
    have gap (b : Hy Beam) : b.gap b ≲[sub] hh ^ (0.32 : ℝ) := by
      simp only [Beam.gap_self]
      ugrow []
    have at_self := k b b' w.src.freq w.tgt.freq (gap _) (gap _)
    exact ⟨v,v', high,bd,at_self.1,at_self.2.1,
      fun _ _ a a' g g' => (k _ _ a a' g g').2.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Paths.makePriceAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
