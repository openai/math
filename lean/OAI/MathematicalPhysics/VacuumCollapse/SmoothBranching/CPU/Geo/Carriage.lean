module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Orrery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.TrekAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Through trains

Cj/Vd.

* `Leg`: long journey with two foils through a bridge.
  Supplies a full brightness certificate for the canonical
  passage.
* `TrekAPI`: apply to the core of the train (all
  except two runs on each end). Charge the exterior
  to bounded multiples of log inverse wavelength,
  plus the charge against frequency drop for the initial
  red stint if any.
* `Coach`: train between mark coupons, integral slip on
  its bank. Then every passage is between coupons
  (`Stop`, so it's also a leg between suitable golden foils),
  and the echoes march exactly. Consequence for wires:
  identify route and schedule (`WireTrain`).
* Invoices: with kicks fast (exponent in [.001, .32]),
  quote momentum at both ends of any leg in common units
  using clean phases; through a stop (where exact echo
  matching rules out phase shift), get invoices (common
  units as well as phase accuracy) with actual phases.
  Thus a fast coach (`Whistle`) has two-sided sharp momentum
  estimates at every joint (`Bell`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.LocalTactic
  Ultra.LocalTools
open Ultra Param Code Set Filter Geometry Bichar Pass
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display generic factory)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

attribute [local instance] makeBadges
open scoped CabinActual Marquee Orrery

variable {τ : Hy Trial} {l r u v t d : Hy ℝ} {s : Hy Train} {n m : Hy Node}
  {p q : Hy Foil} {f : Hy Track} {k : Hy ℕ} {F : Hy (Finset ℝ)}

/-! ## Exterior charge

If the journey has a red prefix, that's charged against
the log frequency drop over the entire journey. Zero
length when absent. We'll add to it the exterior
portion of a train.
-/

section
open scoped Ultra.UPar
variable [Scale]

def Freight (l r u : Hy ℝ) (f : Hy Track) :=
  f.freq r ≲[sub] f.freq l * Real.exp (-(u-l)/Splan)

lemma Freight.length (h : Freight l r u f) (ok : Scale.Ok)
    (pos : Ev (0 < f.freq l)) (pay : f.freq l ≲[sub] f.freq r * hh ^ (-d)) :
    Ev (u-l ≤ (Splan*d+1/2)*L) := by
  have k : Real.exp ((u-l)/Splan) ≲[sub] hh ^ (-d) := by
    unfold Freight at h
    simp only [neg_div, Real.exp_neg] at h
    ugrow [pay, h, pos]
  have s := ok.bound_iff.mp k (1/2/Splan) (by upar) (by upar)
  filter_upwards [s, ok.pos, show Ev (0 < Splan) by upar] with _ k a b
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos a, Real.exp_le_exp, div_le_iff₀ b] at k
  refine k.trans (le_of_eq ?_)
  rw [L, Real.log_inv]; field_simp; ring

lemma SpanTime.sep (h : SpanTime u v) (ok : Scale.Ok) : Ev (Separated u v) :=
  (h.lower ok (show Std YY (0.3 * Param.t) by upar) (by upar)).pos.mono
    fun e => (sub_pos.mp e).le

lemma piece (ok : Scale.Ok) (h : Lim (max 0 (v-u-Param.t*L))) : Ev (v-u ≤ 1.1*L) := by
  obtain ⟨c, sc, k⟩ := lim_le h
  filter_upwards [k, (huge_stride ok (show Std YY (1.1-Param.t) by upar) (by upar)) c sc]
    with _ k gt
  linarith only [gt, (le_max_right _ _).trans k]

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Journey
variable (h : Journey τ l r f)
include h

lemma low : f.freq r ≲[sub] f.freq l :=
  (h.left.cabin.discount h.clean h.floats).slow.mono h.left.ok.huge.poly_log_le

lemma frontage : Freight l r l f := by
  simpa [Freight] using h.low

lemma freight (mid : Mid l u f none) (e : Ev (u ≤ r)) : Freight l r u f :=
  have k := mid.long.le.and e
  (h.last k).low.trans ((h.left.cabin.red_price (h.init k).clean mid).mono level_le_sub)

lemma width (mid : Mid l r f (some n)) :
    Ev (r-l ≤ 1.1*L) :=
  piece h.left.ok (mid.estimates h.floats (h.left.cabin.raw mid.mem) h.clean).1

end Journey
end

/-! ## Across a passage with two foils -/

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Scope] [Stone]
  [Annual] [Drum] [Scale]

structure Leg (τ : Hy Trial) (n : Hy Node) (l r : Hy ℝ) (f : Hy Track)
    (p q : Hy Foil) : Prop where
  journey : Journey τ l r f
  long : Long l r
  left : Booth τ n l f .stable p
  right : Booth τ n r f .unstable q

def legBow [UIdx] (τ : Trial) (p q : Foil) : Bow :=
  canon ⟨p.clean, q.clean, wind τ, default, default⟩

def fare [UIdx] (τ : Trial) (n : Node) (p q : Foil) :=
  p.page.sash.delta q.page.sash (reel τ n)

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Leg
variable (h : Leg τ n l r f p q)
include h

lemma passage : Passage τ n l r f p.still q.still :=
  ⟨h.left.seat.1, h.right.seat.1, h.left.2, h.right.2, h.journey.clean, h.long⟩

lemma paired : Matched τ n p.still q.still :=
  h.passage.matched h.journey.left.cabin h.left.opened h.right.opened

lemma span : SpanTime l r :=
  h.paired.duration h.journey.left.cabin h.left.seat.1.mem
    (h.left.seat.1.dated h.left.2) (h.right.seat.1.dated h.right.2)

lemma bright : Bright n (wind τ) (fare τ n p q) (legBow τ p q) := by
  obtain ⟨b, k, a⟩ := h.paired.bright h.journey.left.cabin h.left.1.sealed h.right.1.sealed
  uswap a.canonical h.journey.left.ok
  exact filter_all _ => Prod.ext rfl (canon_same (¡k).1 (¡k).2 ¡(a.metric))

end Leg
end

/-! ## Trek extraction -/

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Scope] [Stone] [UIdx]

/-- Piece between cut k and cut k+1 (node k+1). -/
def throughPiece (τ : Trial) (s : Train) (k : ℕ) : Passlet where
  node := s.node (k+1)
  left := (s.arc k).r.face
  right := (s.arc (k+1)).l.face
  bow := legBow τ (s.arc k).r (s.arc (k+1)).l
  δ := fare τ (s.node (k+1)) (s.arc k).r (s.arc (k+1)).l

/-- Keep nodes 2 through n−2. -/
def trim (τ : Trial) (s : Train) : Trek where
  n := s.n - 3
  via i := throughPiece τ s (i+1)
  spark i := (s.arc (i+2)).spark
  marked i := (s.arc (i+2)).marked

end

lemma prev_cut (i : Ev (k+1 < s.n)) : Ev (k < s.n) :=
  i.mono Nat.lt_of_succ_lt

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Runs
variable (a : Runs τ u r f s)
include a

lemma piece (i : Ev (k+1 < s.n)) :
    Leg τ (s.node (k+1)) (s.seam (k+1)) (s.seam (k+2)) f (s.arc k).r (s.arc (k+1)).l :=
  have j := prev_cut i
  ⟨a.trip j, (a.path.next j).long, a.outArc j, a.inArc i⟩

lemma sep (i : Ev (k+1 < s.n)) : Ev (Separated (s.seam (k+1)) (s.seam (k+2))) :=
  (a.piece i).span.sep a.journey.left.ok

omit [Cal.Program] [Orrery] in
lemma cut_times (i : Ev (k+1 < s.n)) :
    Ev ((throughPiece τ s k).l = s.seam (k+1) ∧ (throughPiece τ s k).r = s.seam (k+2)) :=
  (a.time (prev_cut i)).and (filter_all _ => (¡((a.arcade i).time_left)).trans ¡(a.time i))

lemma through_ok (i : Ev (k+1 < s.n)) :
    Passlet.OK (throughPiece τ s k) (wind τ) := by
  have w := a.piece i
  have p := w.left.1.veneer
  have q := w.right.1.veneer
  refine ⟨w.bright, ?_, p.soft, q.soft, p.near, q.near⟩
  filter_upwards [(a.arcade (prev_cut i)).pair, (a.arcade i).pair] with _ u v
  simp [Bow.l, Bow.r]
  exact ⟨u.2.1.symm, v.1.symm⟩

lemma joint (i : Ev (k+1 < s.n)) :
    Trek.Joint (throughPiece τ s k) (throughPiece τ s (k+1)) (s.arc (k+1)).spark
      (s.arc (k+1)).marked :=
  have z := a.arcade i
  ⟨z.pair.right.right.right.right, z.valid.and ((a.src i).and (a.dst i)),
    fun e => (z.marked e).2.face.and (z.marked e).1.face,
    fun e => (z.unmarked (ev_not.mp (e.mono fun h => by simp [h]))).ranks⟩

lemma segment (i : Ev (k < s.n-3)) (lu : Ev (l ≤ u)) (menu : Times F s) :
    Trek.Segment F cal.P (wind τ) l r f (throughPiece τ s (k+1)) := by
  have j₃ : Ev (k+1+1+1 < s.n) := i.mono fun _ => by omega
  have j₂ := prev_cut j₃
  have j₁ := prev_cut j₂
  have p := a.piece j₂
  have e := a.cut_times j₂
  have h := p.journey
  refine ⟨a.through_ok j₂, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [e, a.sep j₁, a.sep j₂, a.sep j₃,
      ev_chain lu (a.path.fst (ev_lt_le j₁)).left,
      (a.path.snd (ev_lt_le j₃)).right] with _ e x y z l r
    rw [e.1, e.2]
    exact ⟨x.trans (sub_le_sub_left l _), y, z.trans (sub_le_sub_right r _)⟩
  · filter_upwards [e, menu j₁, menu j₂] with _ e x y
    rw [e.1, e.2]
    exact ⟨x,y⟩
  · intro hz
    refine h.floats.not_red h.ride.left p.left.seat.tag ((h.left.red h.ride.ok_left).mp ?_)
    uswap hz
    filter_upwards [e] with _ e; rw [e.1]
  · uswap p.left.1.touch h.left h.ride.ok_left p.left.2
    filter_upwards [e] with _ e; rw [e.1]; rfl
  · uswap p.right.1.touch h.right h.ride.ok_right p.right.2
    filter_upwards [e] with _ e; rw [e.2]; rfl

end Runs
end

lemma linear_cap {n : ℕ} {t : ℕ → ℝ} {c : ℝ} (h : ∀ j ≤ n, t (j+1)-t j ≤ c)
    (j k : ℕ) (e : j+k ≤ n+1) :
    t (j+k)-t j ≤ k*c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith only [ih (by omega), h (j+k) (by omega)]

lemma trim_price {w : Trek} {n : ℕ} {t : ℕ → ℝ} {l r c : ℝ}
    (h : ∀ j ≤ n, t (j+1)-t j ≤ c) (p : 0 ≤ c)
    (eq : t (n+1) = r)
    (hw : w.n = n-3)
    (times : ∀ i < n-3, (w.via i).l = t (i+2) ∧ (w.via i).r = t (i+3)) :
    w.exterior l r ≤ t 0 - l + 4*c := by
  subst r
  rw [Trek.exterior, hw]
  split
  · have a := linear_cap h 0 (n+1) (by omega)
    rw [zero_add] at a
    have b : (↑(n+1) : ℝ) ≤ 4 := by exact_mod_cast (show n+1 ≤ 4 by omega)
    linarith only [a, mul_le_mul_of_nonneg_right b p]
  · let j := n-3-1
    rw [(times 0 (by omega)).1, (times j (by dsimp [j]; omega)).2]
    have e : j+3+2 = n+1 := by dsimp [j]; omega
    have a := linear_cap h (j+3) 2 e.le
    rw [e] at a
    have b := linear_cap h 0 2 (by omega)
    rw [Nat.cast_ofNat] at a b
    linarith only [a, b]

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Runs.exterior (a : Runs τ u r f s) (l : Hy ℝ) :
    Ev ((trim τ s).exterior l r ≤ u - l + 4.5*L) := by
  have h : Ev (∀ k ≤ s.n, s.seam (k+1)-s.seam k ≤ 1.1*L) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun j => (a.trip j).width (a.path.mid j)
  have e : Ev (∀ i < s.n-3, ((trim τ s).via i).l = s.seam (i+2) ∧
      ((trim τ s).via i).r = s.seam (i+3)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun j => a.cut_times (j.mono fun _ => by omega)
  filter_upwards [h, e, a.path.left, a.path.right, a.journey.left.ok.L_pos]
    with _ h e left right p
  refine (trim_price h (by positivity) right rfl e).trans ?_
  change s.seam 0 = u at left
  rw [left]; linarith only [p]

namespace Journey
variable (h : Journey τ l r f)
include h

omit [Cal.Program] [Built] [Bench] [Stock] [Venue] [Scope] [Stone] [Colors] [Ribbons] [Orrery] in
lemma budget {w : Hy Trek}
    (c : Freight l r u f) (x : Ev (w.exterior l r ≤ u-l + 4.5*L))
    (pay : f.freq l ≲[sub] f.freq r * hh ^ (-d)) :
    Ev (w.exterior l r ≤ (Splan*d+5)*L) := by
  filter_upwards [x, c.length h.left.ok (h.ride.follows.pos h.ride.left) pay] with _ a b
  linarith only [a, b]

omit [Cal.Program] [Stone] [Colors] [Orrery] in
lemma empty_case (c : Freight l r u f) (e : Brief u r) (F : Hy (Finset ℝ)) :
    ∃ w : Hy Trek, Trek.Ready F cal.P (wind τ) l r f w := by
  refine ⟨⟨0, default, default, default⟩, .const 0, ?_, ?_, fun _ => h.budget c ?_⟩
  · intro _ i; exact (ev_not.mp (.of_forall (Nat.not_lt_zero _)) i).elim
  · intro _ i; exact (ev_not.mp (.of_forall (Nat.not_lt_zero _)) i).elim
  · obtain ⟨z, sz, k⟩ := lim_le e.lim
    filter_upwards [k, h.left.ok.hugeL z sz, h.left.ok.L_pos] with _ a b p
    change r-l-0 ≤ _
    linarith only [a,b,p]

lemma trek (menu : Carousel F) :
    ∃ w : Hy Trek, Trek.Ready F cal.P (wind τ) l r f w := by
  rcases brief_or h.ride.le with e | d
  · exact h.empty_case h.frontage e F
  rcases h.floats.partition d with red | ⟨u, p, x, q⟩
  · exact h.empty_case (h.freight red (ev_refl _)) (Brief.of_eq (.of_forall rfl)) F
  have c : Freight l r u f ∧ Ev (l ≤ u) := by
    rcases x with e | m
    · refine ⟨?_, e.mono Eq.le⟩
      uswap h.frontage; exact e
    · exact ⟨h.freight m q.le, m.long.le⟩
  obtain ⟨s, a, times⟩ := Orrery.run (h.last (c.2.and q.le)) menu q
  refine ⟨trim τ s, a.path.std.map (· - 3), fun i => a.segment i c.2 times,
    ?_, fun _ => h.budget c.1 (a.exterior l)⟩
  intro i e
  change Ev (i+1 < s.n-3) at e
  exact a.joint (e.mono fun _ => by omega)

end Journey

omit [Scale] in
theorem makeTrekAPI : TrekAPI where
  menu := by
    obtain ⟨_, k⟩ := Orrery.carousel
    exact ⟨_, k.1, k.2.mono (fun h => h.rack.range),
      fun a b c => Journey.trek ⟨⟨a,c⟩,b⟩ k⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeTrekAPI
end

/-! ## Marked trains -/

variable {x y z : Hy Coupon} {e : End} {P : Hy Spark}

lemma eq_ev_symm {X : Type*} {x y : Hy X} (h : Ev (x=y)) : Ev (y=x) := h.mono Eq.symm

lemma eq_ev {X : Type*} (x : Hy X) : Ev (x=x) := .of_forall rfl

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

structure Board (e : End) (n : Hy Node) (l : Hy ℝ) (f : Hy Track)
    (x : Hy Coupon) : Prop where
  backed : Backed e n x
  clips : Clips x l f

@[local_rule] lemma locBoard (e : End) : local_pred% YY (Board e) := by
  local_fields; show_local

lemma Board.move (h : Board e n l f x)
    (i : Ev (n=m)) (j : Ev (l=t)) (k : Ev (x=y)) : Board e m t f y := by
  uswap h
  exact filter_all _ => by rw [¡i, ¡j, ¡k]

variable [Scope] [Annual] [Drum] [Colors] [Ribbons] [Scale]

structure Stop (τ : Hy Trial) (n : Hy Node) (l r : Hy ℝ) (f : Hy Track)
    (x y : Hy Coupon) : Prop where
  journey : Journey τ l r f
  long : Long l r
  left : Board .stable n l f x
  right : Board .unstable n r f y
  slot : Slotted τ n

structure Coach (τ : Hy Trial) (l r : Hy ℝ) (f : Hy Track)
    (x y : Hy Coupon) (s : Hy Train) : Prop where
  run : Runs τ l r f s
  left : Board .stable (s.node 0) l f x
  right : Board .unstable (s.node s.n) r f y
  line : MainLine τ s

omit [Annual] [Drum]

lemma Golden.whole (h : Golden e τ n x p) : Ev (Whole e p.still) :=
  h.mint.title.mono fun h => ⟨_, h⟩

lemma Board.booth (h : Board e n l f x) (a : Golden e τ n x p) :
    Booth τ n l f e p :=
  ⟨a.coat, a.shows.mp h.clips⟩

end

namespace Train

abbrev spark (s : Train) (k : ℕ) := (s.arc k).spark

def lc (s : Train) (x : Coupon) : ℕ → Coupon
  | 0 => x
  | k+1 => sparkRight (s.spark k)

def rc (s : Train) (y : Coupon) (k : ℕ) : Coupon :=
  if k < s.n then sparkLeft (s.spark k) else y

lemma prior (y : Hy Coupon) (i : Ev (k < s.n)) :
    Ev (s.rc y k = sparkLeft (s.spark k)) := i.mono fun h => ite_eq_left h

lemma final (s : Hy Train) (y : Hy Coupon) : Ev (s.rc y s.n = y) :=
  .of_forall (ite_eq_right (lt_irrefl _))

end Train

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Board
variable (h : Board e n l f x)
include h

omit [Scale] in
lemma tag : Tag e l f (some n) := h.backed.tag h.clips

lemma golden (c : Era l τ) : ∃ p : Hy Foil, Golden e τ n x p :=
  h.backed.given c h.clips

lemma seat (c : Era l τ) :
    ∃ a : Hy Still, Seat τ n l f e a ∧ Opened a ∧ Ev (Whole e a) :=
  have ⟨_, g⟩ := h.golden c
  ⟨_, (h.booth g).seat, (h.booth g).opened, g.whole⟩

end Board

namespace Stop
variable (h : Stop τ n l r f x y)
include h

omit [Cal.Program] [Orrery] in
lemma leg (a : Golden .stable τ n x p) (b : Golden .unstable τ n y q) :
    Leg τ n l r f p q :=
  ⟨h.journey, h.long, h.left.booth a, h.right.booth b⟩

lemma echo : Ev ((x.echo : ℝ)+τ.N n.bank = y.echo) := by
  obtain ⟨_, a⟩ := h.left.golden h.journey.left
  obtain ⟨_, b⟩ := h.right.golden h.journey.right
  have c := (h.leg a b).paired.carries a.coat.sealed.ticket b.coat.sealed.ticket h.slot
  filter_upwards [a.mint.title, b.mint.title, c.right] with _ u v w
  rw [← u, ← v, w]

lemma free (a : Golden .stable τ n x p) (b : Golden .unstable τ n y q) :
    Ev (fare τ n p q = 0) :=
  (a.mint.matched b.mint h.echo).2

end Stop

lemma Journey.coach (h : Journey τ l r f) (d : Long l r)
    (x' : Board .stable n l f x) (y' : Board .unstable m r f y)
    (k : Slotted τ n ∨ Slotted τ m) :
    ∃ s : Hy Train, Coach τ l r f x y s :=
  have ⟨_, a⟩ := h.train d x'.tag
  have ⟨_, p, _⟩ := x'.seat h.left
  have ⟨_, q, _⟩ := y'.seat h.right
  ⟨_, a, x'.move (a.start p) (eq_ev _) (eq_ev _), y'.move (a.stop q) (eq_ev _) (eq_ev _),
    k.elim (a.main_start p) (a.main_stop q)⟩

omit [Cal.Program] [Scope] [Colors] [Drum] [Orrery] in
lemma Snap.board_right (h : Snap τ f P) :
    Board .stable P.link.dst P.time f (sparkRight P) :=
  ⟨h.valid.right, h.right⟩

omit [Cal.Program] [Scope] [Colors] [Drum] [Orrery] in
lemma Snap.board_left (h : Snap τ f P) :
    Board .unstable P.link.src P.time f (sparkLeft P) :=
  ⟨h.valid.left, h.left⟩

namespace Coach
variable (h : Coach τ l r f x y s)
include h

lemma marked (i : Ev (k < s.n)) : Ev (s.arc k).marked :=
  have ⟨_, p, ox, a⟩ := h.left.seat h.run.journey.left
  have ⟨_, q, oy, b⟩ := h.right.seat h.run.journey.right
  h.run.marked h.line (h.run.enter p) ox a (h.run.leave q) oy b i

lemma time (i : Ev (k < s.n)) : Ev (s.seam (k+1) = (s.spark k).time) :=
  filter_all _ => (¡(h.run.time i)).symm.trans ¡((h.run.arcade i).stamp (h.marked i))

lemma mem (i : Ev (k < s.n)) : Ev ((s.spark k).time ∈ Icc l r) :=
  filter_all _ => ¡(h.time i) ▸ ¡((h.run.path.within i).mem)

lemma snap (i : Ev (k < s.n)) : Snap τ f (s.spark k) := by
  have a := h.run.arcade i
  refine ⟨a.valid, ?_, h.run.journey.through (h.mem i), h.run.journey.ride.ok_in_span (h.mem i)⟩
  uswap (a.marked (h.marked i)).2.shows.mpr (h.run.see i)
  exact a.stamp (h.marked i)

lemma visit (i : Ev (k < s.n)) : Visit l r f (s.spark k) :=
  ⟨h.mem i, (h.snap i).near_face, (h.snap i).far_face⟩

lemma depart (i : Ev (k ≤ s.n)) : Board .stable (s.node k) (s.seam k) f (s.lc x k) :=
  scan_up h.run.path.std (fun k => Board .stable (s.node k) (s.seam k) f (s.lc x k))
    (by show_local)
    (h.left.move (eq_ev _) (eq_ev_symm h.run.path.left) (eq_ev _))
    (fun _ j _ =>
      (h.snap j).board_right.move (h.run.dst j) (eq_ev_symm (h.time j)) (eq_ev _)) i

lemma arrive (i : Ev (k ≤ s.n)) : Board .unstable (s.node k) (s.seam (k+1)) f (s.rc y k) :=
  scan_down h.run.path.std (fun k => Board .unstable (s.node k) (s.seam (k+1)) f (s.rc y k))
    (by show_local)
    (h.right.move (eq_ev _) (eq_ev_symm h.run.path.right) (eq_ev_symm (Train.final ..)))
    (fun _ j _ => (h.snap j).board_left.move (h.run.src j)
      (eq_ev_symm (h.time j)) (eq_ev_symm (Train.prior _ j))) i

lemma stop (i : Ev (k ≤ s.n)) :
    Stop τ (s.node k) (s.seam k) (s.seam (k+1)) f (s.lc x k) (s.rc y k) :=
  ⟨h.run.trip i, (h.run.path.mid i).long, h.depart i, h.arrive i, h.run.slot h.line i⟩

end Coach
end

/-! ### Wire schedule -/

section
variable [Built] [UIdx]

def Schedule (s : Train) (x y : Coupon) (N : ℕ) :=
  ∀ k ≤ s.n, (s.lc x k).echo + (N:ℤ) = (s.rc y k).echo

def Links (s : Train) :=
  s.node 0 ∈ circuit.nodes ∧ ∀ i < s.n, (s.spark i).Valid ∧
    (s.spark i).link.src = s.node i ∧ (s.spark i).link.dst = s.node (i+1)

/-- Logical wiring realized by the train. -/
structure Itinerary (s : Train) (G : Gate) (T : Terminal)
    (i j : ℤ) (N : ℕ) (p : Route) : Prop where
  mem : p ∈ circuit.paths
  src : p.wire.src = G
  dst : p.wire.dst = T
  len : circuit.len p.wire = s.n+1
  finish : j = i + (circuit.len p.wire : ℤ) * N
  cut (k : ℕ) : k < s.n → s.spark k = stop p i N k

lemma Links.route (g : circuit.Valid) {s : Train} {G : Gate} {T : Terminal} {N : ℕ}
    {x y : Coupon}
    (h : Links s) (l : s.node 0 = G.start) (r : s.node s.n = circuit.tip T)
    (e : Schedule s x y N) :
    ∃ p, Itinerary s G T x.echo y.echo N p := by
  obtain ⟨p, hp, i, _, node, link⟩ :=
    circuit.segment layout.shortcuts_eq_zero s.n s.node _ h.1 h.2
  obtain ⟨src, _, rfl⟩ := circuit.node_eq_head.mp ((node 0 (Nat.zero_le _)).trans l)
  simp only [zero_add] at node link
  have dst := (circuit.node_eq_tail.mp ((node _ le_rfl).trans r)).1
  have len : circuit.len p.wire = s.n+1 := by
    have w := g.node_last (circuit.mem_paths.mp hp)
    rw [dst, ← r, ← node _ le_rfl] at w
    have := circuit.node_injective _ w
    have := circuit.len_pos p.wire
    omega
  have echo k (hk : k ≤ s.n) : (s.lc x k).echo = x.echo + k * (N:ℤ) := by
    induction k with
    | zero => simp [Train.lc]
    | succ k ih =>
      change k < s.n at hk
      have v := e k (le_of_lt hk)
      rw [Train.rc, ite_eq_left hk, ih (le_of_lt hk)] at v
      rw [Int.natCast_succ, add_mul, one_mul, ← add_assoc]
      exact v.symm
  refine ⟨p, hp, src, dst, len, ?_, fun k hk => spark_ext (link _ hk).symm ?_⟩
  · have v := e _ le_rfl
    rw [Train.rc, ite_eq_right (lt_irrefl _), echo _ le_rfl] at v
    rw [len, Int.natCast_succ, add_mul, one_mul, ← add_assoc, v]
  · simpa using! echo _ hk

end

variable {G : Hy Gate} {T : Hy Terminal} {i j : Hy ℤ} {N : Hy ℕ}

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Runs.links (a : Runs τ l r f s) : Ev (Links s) :=
  (a.path.mid (ev_zero_le _)).mem.and (ev_forall.mpr fun _ =>
    ev_imp.mpr fun k => (a.arcade k).valid.and ((a.src k).and (a.dst k)))

lemma Coach.schedule (h : Coach τ l r f x y s)
    (e : Ev (τ.N (s.node 0).bank = N)) :
    Ev (Schedule s x y N) := by
  refine ev_forall.mpr fun _ => ev_imp.mpr fun k => ?_
  filter_upwards [(h.stop k).echo, h.run.path.bank k, e] with _ a b e
  rw [b, e] at a
  exact_mod_cast a

/-- Journey, endpoint boards and itinerary for a wire. -/
structure WireTrain (τ : Hy Trial) (l r : Hy ℝ) (f : Hy Track)
    (G : Hy Gate) (T : Hy Terminal) (i j : Hy ℤ) (N : Hy ℕ)
    (s : Hy Train) (p : Hy Route) : Prop where
  coach : Coach τ l r f (output G i) (input T j) s
  bank : Ev ((s.node 0).bank = G.outBank)
  route : Ev (Itinerary s G T i j N p)

lemma Plug.wireTrain (h : Plug τ l r f G T i j)
    (e : Ev (τ.N G.outBank = N)) :
    ∃ s p, WireTrain τ l r f G T i j N s p := by
  have x : Board .stable G.start l f (output G i) := ⟨h.src, h.at_out⟩
  have y : Board .unstable (circuit.tip T) r f (input T j) := ⟨h.dst, h.at_in⟩
  obtain ⟨s, c⟩ := h.journey.coach h.long x y (.inl (e.mono fun e => ⟨_,e⟩))
  have l := (c.left.tag.eq x.tag).mono Option.some.inj
  have r := (c.right.tag.eq y.tag).mono Option.some.inj
  have d := c.schedule (N := N) (filter_all _ => by rw [¡l]; exact ¡e)
  obtain ⟨_, route⟩ := ev_exists.mp (filter_all _ =>
    (¡(c.run.links)).route ¡circuit_valid ¡l ¡r ¡d)
  exact ⟨_, _, c, l.mono (congrArg Node.bank), route⟩

namespace WireTrain
variable {R : Hy Route} (h : WireTrain τ l r f G T i j N s R)
include h

section
omit [Cal.Program] [Orrery]

lemma path : Ev (R ∈ circuit.paths ∧ R.wire.src = G ∧ R.wire.dst = T ∧
    j = i + (circuit.len R.wire : ℤ) * N) :=
  h.route.mono fun d => ⟨d.mem, d.src, d.dst, d.finish⟩

lemma cut (e : Ev (k+1 < circuit.len R.wire)) :
    Ev (k < s.n) ∧ Ev (s.spark k = stop R i N k) := by
  rw [← ev_and]
  filter_upwards [e, h.route] with _ e d
  rw [d.len] at e
  have b := Nat.lt_of_succ_lt_succ e
  exact ⟨b, d.cut _ b⟩

end

lemma visit (e : Ev (k+1 < circuit.len R.wire)) :
    Visit l r f (stop R i N k) := by
  obtain ⟨b, q⟩ := h.cut e
  uswap h.coach.visit b; exact q

end WireTrain
end

/-! ## Through invoices -/

variable {a w : Hy ℝ} {α β : Hy Face} {b : Hy Beam}

section
variable [Scale]

structure Tier (a : Hy ℝ) : Prop where
  ok : Scale.Ok
  strict : hh ^ a ≺[sub] 1

lemma Flash.tier (h : Flash a) : Tier a := ⟨h.ok, h.impulse⟩

namespace Tier

lemma make (ok : Scale.Ok) (s : Std YY a) (p : Ev (0 < a)) : Tier a :=
  ⟨ok, ok.strict_rpow s p⟩

def dust (h : Tier a) := Dust.fare h.strict

lemma pay (h : Tier a) (k : Charge a u) : h.dust.Has u := k

lemma of (h : Tier a) (k : h.dust.Has u) : Charge a u := k

end Tier

@[local_rule] lemma locTier : local_pred% YY Tier := by
  local_fields; show_local

/-- Accurate position aperture for phase only. -/
def Window (a : Hy ℝ) (b : Hy Beam) (α : Hy Face) :=
  Charge a (α.phase b.x)

lemma Window.mono (h : Window a b α) (ok : Scale.Ok) (k : Ev (d ≤ a)) :
    Window d b α :=
  Charge.mono h ok k

/-- Sharp momentum quoted in units of w: at the actual
position, not the center. -/
structure Tone (a : Hy ℝ) (b : Hy Beam) (α : Hy Face) (w : Hy ℝ) : Prop where
  tier : Tier a
  pos : Ev (0 < w)
  sharp : SharpFace α
  near : Close .fine b.x α.center
  slope : Charge a ‖w⁻¹ • b.k - α.slope b.x‖

@[local_rule] lemma locTone : local_pred% YY Tone := by
  local_fields; show_local

namespace Tone
variable (h : Tone a b α w)
include h

lemma mono (d' : Tier d) (k : Ev (d ≤ a)) : Tone d b α w :=
  ⟨d', h.pos, h.sharp, h.near, h.slope.mono d'.ok k⟩

lemma close : Close h.tier.dust (w⁻¹ • b.k) (α.slope b.x) := h.slope

lemma spatio : Close h.tier.dust (w⁻¹ • sp b.k) (shaft α b.x) := h.close.sp

lemma size : ‖α.slope b.x‖ ≐[ly] 1 := Slope.size h.sharp h.near

lemma like : Like h.tier.dust (w⁻¹ • b.k) (α.slope b.x) :=
  (Like.of_close h.size.2 h.close.symm).symm

lemma amp : b.freq ≐[ly] w := by
  have k := h.like.mag
  simp only [norm_smul, norm_inv, Real.norm_eq_abs] at k
  unfold Beam.freq
  ugrow [k, h.size, h.pos]

lemma dir : Charge a (dirErr b.k (α.slope b.x)) :=
  h.like.dirErr.congr (h.pos.mono fun p => dirErr_smul (inv_pos.mpr p) ..)

lemma cov : ‖b.k - w • α.slope b.x‖ ≲[sub] w * hh ^ a := by
  have e : Ev (‖b.k - w • α.slope b.x‖ = w * ‖w⁻¹ • b.k - α.slope b.x‖) := by
    filter_upwards [h.pos] with _ p
    simpa [smul_sub, smul_inv_smul₀ p.ne', abs_of_pos p] using
      norm_smul w (w⁻¹ • b.k - α.slope b.x)
  exact (.trans (.of_ev_eq e) ((Budget.Bound.refl _).mul h.slope))

lemma pitch (g : Like h.tier.dust w u) (pu : Ev (0 < u)) : Tone a b α u :=
  have nz : Ev (b.k ≠ 0) :=
    h.like.1.mono fun k e => k (by change w⁻¹ • b.k = 0; rw [e, smul_zero])
  have j := h.like.symm.trans (g.inv.smul_of_same nz)
  ⟨h.tier, pu, h.sharp, h.near, (j.close h.size.1).symm⟩

lemma soften (k : Veneer β α) (m : Flash a) : Tone a b β w :=
  have g := h.near.trans k.close.symm
  ⟨h.tier, h.pos, k.soft.sharp, g, h.close.trans (k.slope m g).symm⟩

end Tone

/-- Price across a passage between marked cuts:
tones in common pitch and phase agreement. -/
def Invoice (a : Hy ℝ) (b : Hy Beam) (α : Hy Face) (c : Hy Beam) (β : Hy Face) :=
  (∃ w : Hy ℝ, Tone a b α w ∧ Tone a c β w) ∧ Charge a (α.phase b.x - β.phase c.x)

lemma Invoice.window {c : Hy Beam} (h : Invoice a b α c β)
    (ok : Scale.Ok) (e : Ev (d ≤ a)) : Window d b α ↔ Window d c β := by
  have k := h.2.mono ok e
  unfold Window
  constructor
  · intro z
    simpa using! (Budget.Bound.sub z k)
  · intro z
    simpa using! (Budget.Bound.add k z)

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

/-- From sharp unit spatial accuracy to full momentum. -/
lemma Coat.tone (h : Coat e τ n p) (c : Era l τ) (m : Flash a) (pw : Ev (0 < w))
    (acc : Accurate m.dust l (gain w⁻¹ f) p.clean) :
    Tone a (f.beam g₀ l) p.clean w := by
  have sharp := h.veneer.sharp
  refine ⟨m.tier, pw, sharp, acc.pos, ?_⟩
  have k : Alike m.dust ((f l).1, shaft p.clean (f.x l)) (gain w⁻¹ f l) :=
    ⟨.refl _, Like.of_close (Shaft.size sharp acc.pos).2 acc.tail.symm⟩
  have e : Ev (cov (wind τ) l ((f l).1, shaft p.clean (f.x l)) = p.clean.slope (f.x l)) := by
    simpa only [Track.x, tx_zero, sp_tx] using! h.optic.lift c.cabin.medium acc.pos
  have like := (k.cov (c.cabin.medium l) (.refl _) (.refl _)).trans
    ((c.meet m).cov (.refl _) k.right).symm
  have s : Like m.dust (p.clean.slope (f.x l)) (w⁻¹ • (f.beam g₀ l).k) :=
    ((Like.of_eq like.1 e).symm.trans like).trans (.of_eq like.ne
      (pw.mono fun p => by rw [beam_k]; exact cov_rescale _ _ _ _ (inv_pos.mpr p).le))
  exact (s.close (Slope.size sharp acc.pos).1).symm

namespace Leg
variable (h : Leg τ n l r f p q) (cost : Flash a) (fast : FastBeat g₀ a l r f)
include h cost fast

lemma tuned : Tuned cost.dust (fare τ n p q) l r f p.clean q.clean :=
  h.bright.tuned (h.journey.left.fast cost h.journey.ride fast)
    (h.left.1.sealed.show_iff.mp h.left.2) (h.right.1.sealed.show_iff.mp h.right.2)
    (cost.high.mono fun g => g.trans (by norm_num))

lemma tones :
    ∃ w : Hy ℝ, Tone a (f.beam g₀ l) p.clean w ∧ Tone a (f.beam g₀ r) q.clean w :=
  have ⟨z, k⟩ := h.tuned cost fast
  ⟨_, h.left.1.tone h.journey.left cost z k.left, h.right.1.tone h.journey.right cost z k.right⟩

lemma invoice (e : Ev (fare τ n p q = 0)) :
    Invoice a (f.beam g₀ l) p.face (f.beam g₀ r) q.face := by
  obtain ⟨_, d, g⟩ := h.tones cost fast
  have s := d.soften h.left.1.veneer cost
  have t := g.soften h.right.1.veneer cost
  refine ⟨⟨_, s,t⟩, ?_⟩
  have z := Close.of_real (h.tuned cost fast).2.label
  exact ((h.left.1.veneer.phase cost s.near).trans (z.trans
    ((Close.of_eq (e.mono fun h => (congrArg (_ + ·) h).trans (add_zero _))).trans
      (h.right.1.veneer.phase cost t.near).symm))).real

end Leg

lemma Stop.invoice (h : Stop τ n l r f x y) (m : Flash a) (fast : FastBeat g₀ a l r f) :
    Invoice a (f.beam g₀ l) x.face (f.beam g₀ r) y.face := by
  obtain ⟨_, p⟩ := h.left.golden h.journey.left
  obtain ⟨_, q⟩ := h.right.golden h.journey.right
  uswap (h.leg p q).invoice m fast (h.free p q)
  exact filter_all _ => Prod.ext ¡(p.face) ¡(q.face)

end

lemma Tone.unison [Scale] (h : Tone a b α w) (k : Tone a b α u) : Like h.tier.dust w u := by
  have n : Ev (0 < ‖b.k‖) :=
    (h.amp.2.nz (h.pos.mono (·.ne'))).mono fun e => lt_of_le_of_ne (norm_nonneg _) (Ne.symm e)
  have j := (h.like.trans k.like.symm).norm.smul_same
    (n.mono fun p => (inv_pos.mpr p).ne')
  have e (w : Hy ℝ) (p : Ev (0 < w)) : Ev (‖b.k‖⁻¹ • ‖w⁻¹ • b.k‖ = w⁻¹) := by
    filter_upwards [p,n] with _ p n
    rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr p).le,
      mul_left_comm, inv_mul_cancel₀ n.ne', mul_one]
  have q := ((Like.of_eq j.1 (e _ h.pos)).symm.trans j).trans (.of_eq j.ne (e _ k.pos))
  simpa using q.inv

lemma Invoice.carry [Scale] {c : Hy Beam} (h : Invoice a b α c β) (e : Ev (d ≤ a))
    (k : Tone d b α w) : Tone d c β w :=
  have ⟨_, p,q⟩ := h.1
  (q.mono k.tier e).pitch ((p.mono k.tier e).unison k) k.pos

/-- There is a tone. -/
def Rings [Scale] (a : Hy ℝ) (b : Hy Beam) (α : Hy Face) :=
  ∃ w, Tone a b α w

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue]
  [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Scale]

structure Whistle (τ : Hy Trial) (a l r : Hy ℝ) (f : Hy Track)
    (x y : Hy Coupon) (s : Hy Train) : Prop where
  coach : Coach τ l r f x y s
  cost : Flash a
  fast : FastBeat g₀ a l r f

/-- Two-sided tones at a marked cut. -/
structure Bell (τ : Hy Trial) (a : Hy ℝ) (f : Hy Track) (P : Hy Spark) : Prop where
  cost : Flash a
  valid : Valid P
  era : Era P.time τ
  left : Rings a (f.beam g₀ P.time) (farFace P)
  right : Rings a (f.beam g₀ P.time) P.face

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Whistle
variable (h : Whistle τ a l r f x y s)
include h

lemma invoice (i : Ev (k ≤ s.n)) :
    Invoice a (f.beam g₀ (s.seam k)) (s.lc x k).face
      (f.beam g₀ (s.seam (k+1))) (s.rc y k).face :=
  (h.coach.stop i).invoice h.cost
    (h.fast.mono (h.coach.run.path.fst i).left (h.coach.run.path.snd i).right)

lemma left : Rings a (f.beam g₀ l) x.face := by
  obtain ⟨v, p, -⟩ := (h.invoice (ev_zero_le _)).1
  refine ⟨v, ?_⟩
  uswap p
  filter_upwards [h.coach.run.path.left] with _ e; rw [← e]; rfl

lemma right : Rings a (f.beam g₀ r) y.face := by
  obtain ⟨v, -, p⟩ := (h.invoice (ev_refl _)).1
  refine ⟨v, ?_⟩
  uswap p
  filter_upwards [h.coach.run.path.right, Train.final s y] with _ e v; rw [← e,v]; rfl

lemma bell (i : Ev (k < s.n)) : Bell τ a f (s.spark k) := by
  have z := h.coach.snap i
  obtain ⟨v, -, p⟩ := (h.invoice (ev_lt_le i)).1
  obtain ⟨w, q, -⟩ := (h.invoice i).1
  refine ⟨h.cost, z.valid, z.era, ⟨v, ?_⟩, ⟨w, ?_⟩⟩
  · uswap p
    filter_upwards [h.coach.time i, Train.prior y i] with _ e v; rw [e,v]; rfl
  · uswap q
    filter_upwards [h.coach.time i] with _ e; rw [e]; rfl

end Whistle
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
