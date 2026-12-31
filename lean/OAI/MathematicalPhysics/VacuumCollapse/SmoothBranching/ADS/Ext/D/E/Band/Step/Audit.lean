module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Arrow

/-!
# A chamber audit

For axial acquisition (ADS `dann`; F.D9).
We have made a candidate, the `predictor`. There is a projected
effective equation operator (`pressure`) on packets.
We monitor the residual against a benchmark: what a comparison
predicts. We charge a posteriori against an actual (approximate)
solution. The comparison may be either

* valid, e.g. already paid for by a previous application of this argument;
* blank on the host component, which means we already know the
  **host packet** is right and want to derive a price on the
  **host residual**.

Either way, we conclude

* the predictor is good;
* and can file a valid comparison for it.

This is a two-component estimate with different weights on hosts
and guests. We can gain on hosts without a corresponding stronger
analysis of the correction to the freshly emitted waves themselves,
since they don't have first-order impact on old channels
about a common old packet. The audit works with either the whole
packet or (after some preparation) its axial violation.

Key inputs: a linear estimate through a hall; holds also in the
atrium by taking union. And global-packet Taylor estimates, which
we'll use with localization inside the atrium.

* Core result `Scale.earn` and `Scale.approve` (economics).
* `Scale.ground`, `Scale.fineAudit` for two successive comparisons
  (particular predictions).
* `Clockwork.kerf_fee`, `Clockwork.roll`: expose the bill for
  chopping axial violations; payment yields the host estimate we
  need to have in place for the audit.
* `Clockwork.optics`: audit success allows optical comparison.
* Gauge calculation (for applying the linear estimate).

See `Counting.offer` in `Window` for placement of transactions
and use of the audit across a change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Cash

section
namespace Posterior
open ZoomCalc Place Engine Engine.Kiln Elastic

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {b : Book}

/-- Minimum quality for applying the chamber estimates. -/
abbrev Thread (o : Office b) (j : ℕ) := Skein o j (weal b)

section
variable (o : Office b) (j : ℕ)

/-- Properties needed here; in particular of pressure and
its linearization force. -/
structure Scale : Prop extends Loom o j where
  pressure_closed {x} : Thread o j x → InCabin o j (pressure o x)
  force_closed {a y} : Thread o j a → Thread o j y → InCabin o j (forceP o a y)
  taylor {a x y p q} : Thread o j a → Thread o j x → Thread o j y →
    Price p y → Price q y → Price q (x - a) →
    Price (p + q - dot b) (pressure o (x + y) - pressure o x - forceP o a y)
  pressure_germ {x y D} : Thread o j x → Thread o j y → Broad D (cid b) → Agrees D x y →
    Agrees D (pressure o x) (pressure o y)
  force_germ {a x y D} : Thread o j a → Thread o j x → Thread o j y →
    Broad D (cid b) → Agrees D x y →
    Agrees D (forceP o a x) (forceP o a y)
  pressure_home {x} : Thread o j x → home j x = x →
    home j (pressure o x) = pressure o x
  force_zero {a} : Thread o j a → forceP o a 0 = 0
  force_host {a y} : Thread o j a → Thread o j y → home j a = a → home j y = y →
    home j (forceP o a y) = forceP o a y
  force_fresh {a y n} : Thread o j a → Thread o j y → home n a = a → guests n y = y →
    guests n (forceP o a y) = forceP o a y
  force_owes {y} : Thread o j y → off o y = y → off o (forceP o 0 y) = forceP o 0 y
  fresh_gap {f} : InCabin o j f → guests j f = f →
    Only (rail o.a (j - 0.39)) f

/-- Effective equations for an actual packet. We need the
guest equations further back, through the span. -/
structure Fired (u : Packet b.page) : Prop extends Guard o j u where
  quiet : Through (belt o.a j (coreTime j)) (dry b 4) (pressure o u)
  quiet_guest : Through (span o.a j (coreTime j)) (dry b 4) (guests j (pressure o u))

/-- From j − .18 outward: we can use the host estimates here. -/
abbrev zone (o : Office b) (j : ℕ) := rail o.a (j - 0.18)

/-- In the fine comparison we bill only for the violations. -/
def touch (fine : Bool) (f : Packet b.page) : Packet b.page :=
  if fine then off o f else f

def scan (fine : Bool) (k : Kin b.page) (f : Packet b.page) :=
  keep k (touch o fine f)

abbrev hostResidual (fine : Bool) (x : Packet b.page) :=
  scan o fine (.host j) (pressure o x)
abbrev guestResidual (fine : Bool) (x : Packet b.page) :=
  scan o fine (.fresh j) (pressure o x)

end

/-- Target rating: price at which we want to control the errors
(plus bonus on hosts). -/
abbrev cap (b : Book) (j : ℕ) : Bool → ℝ
  | false => b.pay j 2
  | true => rent b j 0.242

abbrev bonus (b : Book) (j : ℕ) : Bool → ℝ
  | false => 0
  | true => b.pay j 0.67

abbrev pad (b : Book) := b.f * b.page.v 223.5

/-- Amount expected of host residuals. -/
abbrev hostFee (b : Book) (j : ℕ) (fine : Bool) :=
  cap b j fine + bonus b j fine + pad b

/-- Amount expected of guest residuals. -/
abbrev guestFee (b : Book) (j : ℕ) (fine : Bool) := cap b j fine + pad b

section
variable (o : Office b) (j : ℕ) (fine : Bool)

/-- Comparison margin. Required on hosts, in the desk. -/
abbrev Settled := Through (m := b.page) (desk o.a j fine) (hostFee b j fine)

/--
What the audit requires of a proposed host benchmark and slack.
Derived by a previous audit or by a transaction (the first case);
or **blank** if we're using the audit to price the residual.
-/
def Margin (benchmark slack d : Packet b.page) : Prop :=
  (Settled o j fine (benchmark - slack) ∧
    Only (zone o j) slack ∧ Only (zone o j) d ∧
    (Thread o j d → home j d = d → Profitable o j (hostFee b j fine) slack d)) ∨
  (d = 0 ∧ slack = 0)

/--
Attempt to predict `u` by `x`. In the lobby, write their
difference as `d` (hosts) plus `e` (guests). The approximation
point `a` is used to get good cross-channel estimates.
-/
structure Test (u x d e a : Packet b.page) : Prop where
  actual : Fired o j u
  predictor : Thread o j x
  refpt : Thread o j a
  host : home j a = a
  close : Price (bonus b j fine + weal b) (x - a)
  hd : Thread o j d
  he : Thread o j e
  holds : home j d = d
  fresh : guests j e = e
  exact : Agrees (lobby o.a j fine) u (x + e + d)
  owed_d : touch o fine d = d
  owed_e : touch o fine e = e
  boost : Through (atrium o.a j fine) (bonus b j fine + weal b) e

structure Rating (d e : Packet b.page) (q : ℝ) : Prop where
  host : Through (atrium o.a j fine) (q + bonus b j fine) d
  guest : Through (atrium o.a j fine) q e

/-- The starting and checking conditions, in particular:

* `due` means we've successfully predicted a host residual
  by `benchmark`; `cleared` means we have a good guest residual.
* `margin` is the (possibly blank) comparison.
* `estimate_e` is the good linear estimate for guest error;
  host analogue is part of the margin.
-/
structure Audit (u x d e a benchmark slack : Packet b.page) : Prop
    extends Test o j fine u x d e a where
  margin : Margin o j fine benchmark slack d
  estimate_e : Profitable o j (guestFee b j fine) 0 e
  due : Settled o j fine (hostResidual o j fine x - benchmark)
  cleared : Through (lobby o.a j fine) (guestFee b j fine) (guestResidual o j fine x)

end

variable {o : Office b} {j : ℕ} {fine : Bool} {D : Set K4}
variable {p q : ℝ} {u x y a d e : Packet b.page}

theorem Fired.thread (h : Fired o j u) : Thread o j u :=
  h.toSkein.cut (by step_cash b [])

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Profitable.cut
    {slack} (h : Profitable o j p slack x) (l : q ≤ p) :
    Profitable o j q slack x :=
  fun t ht k r hr => h t ht k r (hr.trans l)

omit [E.Size] [Socket] in
theorem bonus_nonneg (b : Book) (j fine) : 0 ≤ bonus b j fine := by
  cases fine
  · exact le_rfl
  dsimp only [bonus]
  step_cash b [Rung.seed_le b.page j]

omit [Request] [Design] [Forecast] [E.Size] [Socket] in section

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Broad.weaken
    (h : Broad D p) (l : p ≤ q) : Broad D q :=
  fun X x => (disc_anti l).trans (h X x)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Broad.compl
    (h : Broad D p) : Broad Dᶜ p :=
  fun _ x _ hxy y => x (h _ y (High.sub_symm hxy))

end

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Profitable.atrium
    {slack} (h : Profitable o j p slack x) (l : q ≤ p)
    (g : Through (atrium o.a j fine) q (forceP o 0 x + slack)) :
    Through (atrium o.a j fine) (q - dot b) x :=
  Shift.atrium_halls (fun t ht k r => h t ht k q l (g.restrict r))

omit [Socket] in
theorem Rating.lower (r : Rating o j fine d e q) (k : p ≤ q) :
    Rating o j fine d e p :=
  ⟨r.host.weaken (add_le_add k le_rfl), r.guest.weaken k⟩

namespace Scale
variable (s : Scale o j)
include s

theorem nil : Thread o j 0 := s.skeinZero

theorem force_only (w : Broad D (cid b)) (ha : Thread o j a)
    (hx : Thread o j x) (z : Only D x) : Only D (forceP o a x) := by
  have h := s.force_germ ha hx s.nil w.compl z
  rw [s.force_zero ha] at h
  exact h

/-- Absorb a bound due only on part of the chamber. -/
private theorem earn_host {slack} (h : Profitable o j p slack d)
    (hd : Thread o j d) (d_range : Only (zone o j) d) (z : Only (zone o j) slack)
    (l : q ≤ p) (g : Through (desk o.a j fine) q (forceP o 0 d + slack)) :
    Through (atrium o.a j fine) (q - dot b) d := by
  have w : Broad (zone o j) (cid b) :=
    (s.rail_wide (by linarith only [s.plenty])).weaken s.breadth_cid
  exact h.atrium l (((s.force_only w s.nil hd d_range).add z).extend g)

private theorem earn_guest (h : Profitable o j p 0 e)
    (he : Thread o j e) (f : guests j e = e)
    (l : q ≤ p) (g : Through (lobby o.a j fine) q (forceP o 0 e)) :
    Through (atrium o.a j fine) (q - dot b) e := by
  have z := s.fresh_gap (s.force_closed s.nil he)
    (s.force_fresh s.nil he (keep_zero _) f)
  apply h.atrium l
  rw [add_zero]
  exact z.extend g

end Scale

namespace Mill
variable (M : Mill o j) (fine : Bool)
include M

theorem touch_fee : Shuttle o j (touch o fine) := by
  cases fine
  · exact M.one.weaken (by step_cash b [])
  exact M.owe

theorem lens (k) : Shuttle o j (scan o fine k) (b.tiny + b.tiny) :=
  (M.select _).after (M.touch_fee fine)

theorem touch_keep (hx : InCabin o j x) (k) :
    touch o fine (keep k x) = scan o fine k x :=
  ((M.touch_fee fine).keep hx k).symm

theorem ignore (hx : InCabin o j x) {k m}
    (h : keep k x = x) (w : Disjoint k m) : scan o fine m x = 0 := by
  rw [← M.touch_keep fine hx, M.latch.keep_out hx h w]
  exact (M.touch_fee fine).zero

end Mill

theorem Shuttle.touched {F : Endo b.page} {f} (s : Shuttle o j F f)
    (hx : InCabin o j x) (t : touch o fine x = x) :
    touch o fine (F x) = F x := by
  cases fine
  · rfl
  exact s.owes hx t

namespace Scale

variable (s : Scale o j)
include s

theorem residual_touch (hx : Thread o j x) (t : touch o fine x = x) :
    touch o fine (forceP o 0 x) = forceP o 0 x := by
  cases fine
  · rfl
  exact s.force_owes hx t

theorem actualHome (h : Fired o j x) : Settled o j fine (hostResidual o j fine x) :=
  ((s.lens _ _).through (s.pressure_closed h.thread)
    (h.quiet.restrict Shift.desk_core)).weaken (by
      cases fine <;> dsimp only [hostFee, cap, bonus]
      all_goals step_cash b [(Rung.fee_strictMono b.page).monotone s.bound, Rung.seed_le b.page j])

theorem actualGuest (h : Fired o j x) :
    Through (lobby o.a j fine) (guestFee b j fine) (guestResidual o j fine x) := by
  have t := s.pressure_closed h.thread
  rw [guestResidual, ← s.touch_keep _ t]
  exact ((s.touch_fee _).through ((s.select _).closed t)
    (h.quiet_guest.restrict Shift.lobby_core)).weaken (by
      cases fine <;> dsimp only [guestFee, cap]
      all_goals step_cash b [(Rung.fee_strictMono b.page).monotone s.bound, Rung.seed_le b.page j])

/-- Taylor comparison followed by a packet projection. -/
theorem charge {F : Endo b.page} {f}
    (m : Shuttle o j F f)
    (ha : Thread o j a) (hx : Thread o j x) (hy : Thread o j y)
    (py : Price p y) (qy : Price q y) (qd : Price q (x - a)) :
    Price (p + q - dot b - f)
      (F (pressure o (x + y)) - F (pressure o x) - F (forceP o a y)) := by
  rw [← m.sub, ← m.sub]
  exact m.price
    (s.sub (s.sub (s.pressure_closed (s.skeinAdd hx hy)) (s.pressure_closed hx))
      (s.force_closed ha hy)) (s.taylor ha hx hy py qy qd)

private theorem atZero (fine) (k)
    (hx : Thread o j x) (hy : Thread o j y)
    (t : touch o fine y = y) (py : Price p y) :
    Price (p + pad b)
      (scan o fine k (pressure o (x + y)) - scan o fine k (pressure o x) -
        keep k (forceP o 0 y)) := by
  have h := s.charge (s.lens fine k) s.nil hx hy py hy.price (by rw [sub_zero]; exact hx.price)
  rw [show scan o fine k (forceP o 0 y) = _ by rw [scan, s.residual_touch hy t]] at h
  exact h.mono (by step_cash b [])

/-- Paying the hosts. Split off the guests first; use Taylor
at the reference point to gain much more on this part. -/
private theorem freshHome (ha : Thread o j a) (old : home j a = a)
    (hx : Thread o j x) (he : Thread o j e) (new : guests j e = e)
    (close : Price (bonus b j fine + weal b) (x - a))
    (ge : Price (bonus b j fine + weal b) e) (pe : Price p e) :
    Price (p + bonus b j fine + pad b)
      (hostResidual o j fine (x + e) - hostResidual o j fine x) := by
  have h := s.charge (s.lens fine (.host j)) ha hx he pe ge close
  rw [s.ignore fine (s.force_closed ha he)
    (s.force_fresh ha he old new) Slots.gap.symm, sub_zero] at h
  exact h.mono (by step_cash b [])

/-- The gain calculation for the pair of errors together,
given global estimates on them.

* Each error only contributes to its own lane at linearization at zero.
* For the guest error `e`, cheaper in the fine comparison,
  we can also use the stronger cross-channel estimate near `a`
  (`freshHome`), to gain the bonus we need on the host residual.
-/
private theorem together
    (ha : Thread o j a) (old : home j a = a) (hx : Thread o j x)
    (close : Price (bonus b j fine + weal b) (x - a))
    (hd : Thread o j d) (holds : home j d = d) (td : touch o fine d = d)
    (he : Thread o j e) (new : guests j e = e) (te : touch o fine e = e)
    (pd : Price (p + bonus b j fine) d)
    (pe : Price p e)
    (ge : Price (bonus b j fine + weal b) e) :
    Price (p + bonus b j fine + pad b)
      (hostResidual o j fine (x + e + d) - (hostResidual o j fine x + forceP o 0 d)) ∧
    Price (p + pad b)
      (guestResidual o j fine (x + e + d) - (guestResidual o j fine x + forceP o 0 e)) := by
  have cut_d := s.force_host s.nil hd (keep_zero _) holds
  unfold home at cut_d
  constructor
  · have r := s.atZero fine (.host j) (s.skeinAdd hx he) hd td pd
    rw [cut_d, sub_right_comm] at r
    rw [← sub_sub, sub_right_comm]
    exact r.sub_trans (s.freshHome ha old hx he new close ge pe)
  · have r := s.atZero fine (.fresh j) (s.skeinAdd hx he) hd td
      (pd.mono (le_add_of_nonneg_right (bonus_nonneg ..)))
    rw [s.latch.keep_out (s.force_closed s.nil hd) cut_d Slots.gap, sub_zero] at r
    have t := s.atZero fine (.fresh j) hx he te pe
    have cut_e := s.force_fresh s.nil he (keep_zero _) new
    unfold guests at cut_e
    rw [cut_e, sub_sub] at t
    exact r.sub_trans t

end Scale

/-- Localization of the comparison to a smaller set:
localized errors have prices all through the packet.
This has two uses: here and for the optics receipt. -/
structure LocalTest (o : Office b) (j : ℕ) (fine : Bool)
    (u x d e : Packet b.page) (q : ℝ)
    (D : Set K4) (d' e' : Packet b.page) : Prop where
  broad : Broad D (cid b)
  hd : Thread o j d'
  he : Thread o j e'
  holds : home j d' = d'
  fresh : guests j e' = e'
  owed_d : touch o fine d' = d'
  owed_e : touch o fine e' = e'
  pd : Price (q + bonus b j fine) d'
  pe : Price q e'
  boost : Price (bonus b j fine + weal b) e'
  match_d : Agrees D d d'
  match_e : Agrees D e e'
  match_u : Agrees D u (x + e' + d')

variable [Geo.PostTheory] [ElemTheory]

namespace Scale

variable (s : Scale o j)
include s

theorem localize (t : Test o j fine u x d e a) (r : Rating o j fine d e q)
    {X} (m : X ∈ lobby o.a j fine) :
    ∃ D d' e', X ∈ D ∧ LocalTest o j fine u x d e q D d' e' := by
  obtain ⟨⟨b₀, ht, k, m⟩, rail⟩ := m
  obtain ⟨f, l, one, supp⟩ := s.draw_shade s.frames k
  let D := span o.a j b₀
  have sub : D ⊆ lobby o.a j fine := fun _ i => ⟨⟨_, ht, k, i.1⟩, i.2⟩
  have ad : Agrees D d (stencil f d) := (stencil_one _ _ one).symm
  have ae : Agrees D e (stencil f e) := (stencil_one _ _ one).symm
  have msk := s.mask l
  exact ⟨D, _, _, ⟨m, rail⟩, {
    broad := (s.row_wide ht.1 (by linarith only [s.plenty])).weaken s.breadth_cid
    hd := (msk.skein t.hd).cut (sub_zero _).ge
    he := (msk.skein t.he).cut (sub_zero _).ge
    holds := msk.holds t.hd.cabin t.holds
    fresh := msk.holds t.he.cabin t.fresh
    owed_d := msk.touched t.hd.cabin t.owed_d
    owed_e := msk.touched t.he.cabin t.owed_e
    pd := r.host.mask l supp
    pe := r.guest.mask l supp
    boost := t.boost.mask l supp
    match_d := ad
    match_e := ae
    match_u := (t.exact.restrict sub).trans (((Agrees.refl x).add ae).add ad)
  }⟩

/-- Earn a small gain on both errors together
in the linear approximation, throughout our lobby. -/
theorem quote (t : Test o j fine u x d e a) (r : Rating o j fine d e q) :
    Through (lobby o.a j fine) (q + bonus b j fine + pad b)
      (hostResidual o j fine u - (hostResidual o j fine x + forceP o 0 d)) ∧
    Through (lobby o.a j fine) (q + pad b)
      (guestResidual o j fine u - (guestResidual o j fine x + forceP o 0 e)) := by
  suffices ∀ X ∈ lobby o.a j fine, Here X _ _ ∧ Here X _ _ from
    ⟨fun X m => (this X m).1, fun X m => (this X m).2⟩
  intro X m
  obtain ⟨D, d', e', i, k⟩ := s.localize t r m
  obtain ⟨p, p'⟩ := s.together t.refpt t.host t.predictor t.close
    k.hd k.holds k.owed_d k.he k.fresh k.owed_e k.pd k.pe k.boost
  have hd := s.force_germ s.nil t.hd k.hd k.broad k.match_d
  have he := s.force_germ s.nil t.he k.he k.broad k.match_e
  have hew := s.skeinAdd (s.skeinAdd t.predictor k.he) k.hd
  have hu lane := (s.lens fine lane).agrees (s.pressure_closed t.actual.thread)
    (s.pressure_closed hew)
    (s.pressure_germ t.actual.thread hew k.broad k.match_u)
  exact ⟨(through p).transfer ((hu _).sub ((Agrees.refl _).add hd)) X i,
    (through p').transfer ((hu _).sub ((Agrees.refl _).add he)) X i⟩

variable {benchmark slack : Packet b.page} (t : Audit o j fine u x d e a benchmark slack)
include t

/-- Bootstrap. On hosts, we can use the linear estimate
unless the comparison is blank; but then there's nothing to show. -/
private theorem raise (r : Rating o j fine d e q) (l : q ≤ cap b j fine) :
    Rating o j fine d e (q + dot b) := by
  obtain ⟨h, g⟩ := s.quote t.toTest r
  constructor
  · rcases t.margin with ⟨pay, a, b', estimate⟩ | ⟨rfl, _⟩
    · have k : q + bonus b j fine + pad b ≤ hostFee b j fine :=
        add_le_add (add_le_add l le_rfl) le_rfl
      have z := ((h.restrict s.desk_lobby).flip.pass ((s.actualHome t.actual).weaken k)).sub
        ((t.due.link pay).weaken k)
      rw [← sub_add, add_sub_cancel_left] at z
      exact (s.earn_host (estimate t.hd t.holds) t.hd b' a k z).weaken
        (by step_cash b [])
    · exact .zero
  · have k : q + pad b ≤ guestFee b j fine := add_le_add l le_rfl
    have z := (g.flip.pass ((s.actualGuest t.actual).weaken k)).sub (t.cleared.weaken k)
    rw [add_sub_cancel_left] at z
    exact (s.earn_guest t.estimate_e t.he t.fresh k z).weaken (by step_cash b [])

/-- Iterating the estimates to reach the desired cap. -/
theorem earn : Rating o j fine d e (cap b j fine) := by
  by_contra no
  let p := weal b - bonus b j fine
  have seed : Rating o j fine d e p :=
    ⟨through (by rw [show p + bonus b j fine = weal b from sub_add_cancel ..]; exact t.hd.price),
     through (t.he.price.mono (sub_le_self _ (bonus_nonneg ..)))⟩
  have iter (n : ℕ) : Rating o j fine d e (p + n • dot b) := by
    induction n with
    | zero =>
        rw [zero_smul, add_zero]; exact seed
    | succ n ih =>
        rw [succ_nsmul, ← add_assoc]
        exact s.raise t ih (le_of_not_ge (fun k => no (ih.lower k)))
  obtain ⟨n, h⟩ := Archimedean.arch (cap b j fine - p) (show 0 < dot b by step_cash b [])
  exact no ((iter n).lower (sub_le_iff_le_add'.mp h))

/-- Signing off on the comparison. In the case it was blank,
we had no host error, so once the guest error has earned the
rating we get the good host residual anyway. -/
theorem approve : Settled o j fine (benchmark - slack) := by
  rcases t.margin with h | ⟨rfl, rfl⟩
  · exact h.1
  have w := (s.quote t.toTest (s.earn t)).1.restrict s.desk_lobby
  rw [s.force_zero s.nil, add_zero] at w
  rw [sub_zero]
  exact t.due.flip.pass (w.flip.pass (s.actualHome t.actual))

end Scale

end Posterior
end

/-!
## Ground comparison and fine comparison

In both rounds auditing the same effective equation solution (`x` now).
For the ground comparison we're predicting by the old host
retention plus the clean guest excitation. For the fine comparison
we can thus compare to clean retention and excitation that match
the actual clean data in the lobby and yet are very close at scale `1.999`;
enough for high order predictions of violations.

In the fine comparison we only check the *violations* against
the prediction from the transaction estimate. This is where we
recover high accuracy (in particular in the presence of debts).
-/

section
namespace Posterior
open ZoomCalc Place Engine Engine.Kiln Elastic

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book}

/-- Cost on the primary fresh response. -/
abbrev wakeFee (b : Book) (j : ℕ) := b.pay j (1 + 0.14 / Rung.order)

section
variable (o : Office b) (j : ℕ)

/-- Quality of `T`, our prediction for the host violations. -/
abbrev Goal := Splice o j (rent b j 0.39)

abbrev freshOff (x : Packet b.page) := off o (guests j x)

/-- The ingredients. Common both to the comparison on the old
record in the day and on the new one.

* `x` — retained packet.
* `a` — reference clean host packet.
* `h` — primary response, violation-free.
* `k` — invested debt, entirely a violation.

`agree`: free first variation. `coarse` and `fine`:
linear estimate for guest error, in each of the proposed audits.
-/
structure LaunchPad (x a h k : Packet b.page) : Prop where
  actual : Fired o j x
  satiety : Zeal.Satiety o j a
  primary : Skein o j (wakeFee b j) h
  h_fresh : guests j h = h
  h_clean : off o h = 0
  debt : Skein o j (b.pay j 3) k
  k_fresh : guests j k = k
  k_owed : off o k = k
  choke : Only {X | Age.Choke o.a j X} k
  agree : Agrees (span o.a j (coreTime j)) (forceP o a h) 0
  coarse : Profitable o j (b.pay j 3) 0 (guests j x - h)
  fine : Profitable o j (rent b j 0.25) 0 (freshOff o j x - k)

/-- Clean hosts `v` and guests `w`, close enough for
the transaction calculations. -/
structure CalmFit (a h v w : Packet b.page) : Prop where
  clean : Incumbent o j v
  guest : Skein o j (wakeFee b j) w
  fresh : guests j w = w
  axial : off o w = 0
  near : Price (b.pay j 1.999) (v - a)
  near_guest : Price (b.pay j 1.999) (w - h)

/-- Such a fit for the axial parts of the actual packet after
the coarse comparison. -/
structure Prelude (x a h v w : Packet b.page) : Prop extends CalmFit o j a h v w where
  host : Agrees (lobby o.a j true) (honor o j x) v
  attach : Agrees (lobby o.a j true) (paid o (guests j x)) w
  total : Through (atrium o.a j true) (wakeFee b j) (guests j x)

/-- Axial violation of linear host response. -/
abbrev note (a T : Packet b.page) :=
  scan o true (.host j) (forceP o a T)

/-- Benchmark in a fine audit: contribution from predicted
violations, plus predicted gross transaction payment. -/
abbrev claim (a T gross : Packet b.page) :=
  note o j a T + gross

end

variable {o : Office b} {j : ℕ}
variable {x a h k z T v w tar slack : Packet b.page}

theorem Margin.blank (o : Office b) (j fine) (benchmark : Packet b.page) :
    Margin o j fine benchmark 0 0 :=
  .inr ⟨rfl, rfl⟩

theorem clean_thread (p : Incumbent o j x) : Thread o j x :=
  (incumbent_skein p).cut (by step_cash b [])

theorem legacy_goal (p : Legacy o j z) : Goal o j z :=
  p.lower (by step_cash b [Rung.seed_le b.page j])

theorem goal_thread (p : Goal o j T) : Thread o j T :=
  p.skein.cut (by step_cash b [Rung.seed_le b.page j])

theorem Scale.host_thread (s : Scale o j) (g : Guard o j x) :
    Thread o j (home j x) :=
  ((s.select _).skein g.toSkein).cut (by step_cash b [])

theorem Scale.guest_thread (s : Scale o j) (g : Guard o j x) :
    Thread o j (guests j x) :=
  ((s.select _).skein g.toSkein).cut (by step_cash b [])

local notation "seed" => Rung.seed_le b.page j

theorem LaunchPad.hp (l : LaunchPad o j x a h k) : Thread o j h :=
  l.primary.cut (by step_cash b [seed])

theorem LaunchPad.kp (l : LaunchPad o j x a h k) : Thread o j k :=
  l.debt.cut (by step_cash b [seed])

namespace Scale
variable (s : Scale o j) (l : LaunchPad o j x a h k)
include s l

section Ground

variable (g : Legacy o j z)
include g

private theorem basis : Thread o j (a + z) :=
  s.skeinAdd (clean_thread l.satiety.toIncumbent) (goal_thread (legacy_goal g))

private theorem lodged : home j (a + z) = a + z :=
  ((s.select _).add ..).trans (congrArg₂ (· + ·) l.satiety.host g.host)

/-- The witnesses at coarse precision. -/
private theorem groundTest :
    Test o j false x (a + z + h) (home j x - (a + z)) (guests j x - h) a where
  actual := l.actual
  predictor := s.skeinAdd (s.basis l g) l.hp
  refpt := clean_thread l.satiety.toIncumbent
  host := l.satiety.host
  close := by
    rw [add_assoc, add_sub_cancel_left]
    change Price (0 + _) _
    rw [zero_add]
    exact (goal_thread (legacy_goal g)).price.add l.hp.price
  hd := s.skeinSub (s.host_thread l.actual.toGuard) (s.basis l g)
  he := s.skeinSub (s.guest_thread l.actual.toGuard) l.hp
  holds := ((s.select _).sub ..).trans (congrArg₂ (· - ·)
    (s.latch.keep_keep l.actual.cabin _) (s.lodged l g))
  fresh := ((s.select _).sub ..).trans (congrArg₂ (· - ·)
    (s.latch.keep_keep l.actual.cabin _) l.h_fresh)
  exact := by
    rw [add_assoc (a + z), add_sub_cancel, add_comm (a + z), add_assoc, add_sub_cancel,
      add_comm, home, guests, s.fork l.actual.toYarn _]
    exact .refl _
  owed_d := rfl
  owed_e := rfl
  boost := through (((s.guest_thread l.actual.toGuard).price.sub l.hp.price).mono (zero_add _).le)

/-- Ground benchmark. Take `z` for inherited violations.
Use pressure at `a + z` (entirely host). Then we can
add on the primary response `h` almost for free in the lobby. -/
private theorem ground_error (kin) :
    Through (lobby o.a j false) (b.pay j 2 + pad b)
      (keep kin (pressure o (a + z + h)) - keep kin (pressure o (a + z))) := by
  have A := clean_thread l.satiety.toIncumbent
  have eq : Agrees (lobby o.a j false) (keep kin (forceP o a h)) 0 := by
    rw [← keep_zero kin]
    exact (s.select _).agrees (s.force_closed A l.hp) s.toMill.zero
      (l.agree.restrict Shift.lobby_core)
  refine Through.pass ?_ (Through.zero.transfer eq)
  exact through ((s.charge (s.select _) A (s.basis l g) l.hp l.primary.price l.primary.price
    (by rw [add_sub_cancel_left]; exact g.weak.mono (by step_cash b [seed]))).mono
      (by step_cash b [seed]))

private theorem groundAudit
    (m : Margin o j false (pressure o (a + z)) 0 (home j x - (a + z))) :
    Audit o j false x (a + z + h) (home j x - (a + z)) (guests j x - h) a
      (pressure o (a + z)) 0 := by
  have t := s.groundTest l g
  have resident := s.pressure_home (s.basis l g) (s.lodged l g)
  unfold home at resident
  refine {
    toTest := t
    margin := m
    estimate_e := l.coarse.cut (by dsimp only [guestFee, cap]; step_cash b [seed])
    due := ?_
    cleared := ?_
  }
  · have pay := (s.ground_error l g (.host j)).restrict s.desk_lobby
    rw [resident] at pay
    simp only [Settled, hostFee, bonus, add_zero]
    exact pay
  · have pay := s.ground_error l g (.fresh j)
    rw [s.latch.keep_out (s.pressure_closed (s.basis l g)) resident Slots.gap, sub_zero] at pay
    exact pay

variable [Geo.PostTheory] [ElemTheory]

omit l g in
/-- Adjust locally while staying near the reference and clean. -/
private theorem tailor {base shadow : Packet b.page} {kin} {q}
    (ba : Skein o j q base) (b1 : keep kin base = base) (b2 : off o base = 0)
    (sh : Patch o j shadow) (s1 : keep kin shadow = shadow) (s2 : off o shadow = 0)
    (le : q ≤ b.pay j 1.999)
    (near : Through (atrium o.a j false) (b.pay j 1.999) (shadow - base)) :
    ∃ u, Skein o j q u ∧ keep kin u = u ∧ off o u = 0 ∧
      Price (b.pay j 1.999) (u - base) ∧ Agrees (lobby o.a j true) shadow u ∧
      (Edge o j base → Edge o j shadow → Edge o j u) := by
  obtain ⟨f, lid, c, supp⟩ := s.fine_filter
  have m := s.mask lid
  have d := s.patchSub sh ba.toPatch
  have p := near.mask lid supp
  refine ⟨base + stencil f (shadow - base), s.skeinAdd ba ⟨m.patch d, p.mono le⟩,
    ?_, ?_, ?_, ?_, fun hb hs => hb.add (m.edge d.cabin (hs.sub hb))⟩
  · rw [(s.select _).add, m.keep d.cabin, (s.select _).sub, b1, s1]
  · rw [s.owe.add, m.off d.cabin, s.owe.sub, s2, b2, sub_zero, m.zero, add_zero]
  · rwa [add_sub_cancel_left]
  · intro a z x
    simp only [Pi.add_apply, stencil, c _ x, one_smul, Pi.sub_apply, add_sub_cancel]

/-- Ground comparison. -/
theorem ground
    (m : Margin o j false (pressure o (a + z)) 0 (home j x - (a + z))) :
    Settled o j false (pressure o (a + z)) ∧
      ∃ v w, Prelude o j x a h v w := by
  have t := s.groundAudit l g m
  refine ⟨by simpa only [sub_zero] using s.approve t, ?_⟩
  have r := s.earn t
  have H : Through (atrium o.a j false) (b.pay j 1.999) (honor o j x - a) := by
    have e : paid o (a + z) = a := by
      rw [paid, s.owe.add, l.satiety.off, g.owes, zero_add, add_sub_cancel_right]
    rw [← e, honor, ← s.respect.sub]
    apply (s.respect.through t.hd.cabin r.host).weaken
    dsimp only [cap, bonus]
    step_cash b [seed]
  have G : Through (atrium o.a j false) (b.pay j 1.999) (paid o (guests j x) - h) := by
    have e : paid o h = h := by rw [paid, l.h_clean, sub_zero]
    rw [← e, ← s.respect.sub]
    apply (s.respect.through t.he.cabin r.guest).weaken
    dsimp only [cap]
    step_cash b [seed]
  have d := l.satiety.toIncumbent
  have A := s.honest l.actual.toGuard
  obtain ⟨v, vp, vi, vo, vn, ve, vg⟩ :=
    s.tailor (incumbent_skein d) d.host d.off
      (incumbent_skein A).toPatch A.host A.off (by step_cash b [seed]) H
  have c := s.guest_thread l.actual.toGuard
  obtain ⟨w, wp, wi, wo, wn, we, _⟩ :=
    s.tailor l.primary l.h_fresh l.h_clean
      (s.respect.patch c.toPatch) (s.respect.holds c.cabin (s.latch.keep_keep l.actual.cabin _))
      (s.paid_zero c.cabin) (by step_cash b [seed]) G
  have cover : Incumbent o j v := s.incumbent vp vi vo (vg (s.edge d) (s.edge A))
  exact ⟨v, w, ⟨cover, wp, wi, wo, vn, wn⟩, ve, we,
    (((r.guest.weaken (by dsimp only [cap]; step_cash b [seed])).restrict Shift.late).pass
      (through l.primary.price))⟩

end Ground

section Fine

variable (r : Prelude o j x a h v w) (G : Goal o j T)
include r

theorem trial_thread : Thread o j (v + w + k) :=
  s.skeinAdd (s.skeinAdd (clean_thread r.clean)
    (r.guest.cut (by step_cash b [seed]))) l.kp

omit s in
theorem trial_price : Price (b.pay j 1) (v + w + k - a) := by
  rw [add_sub_right_comm, add_sub_right_comm v]
  exact ((r.near.mono (by step_cash b [seed])).add
    (r.guest.price.mono (by step_cash b [seed]))).add
    (l.debt.price.mono (by step_cash b [seed]))

include G

omit G in
private theorem exact_fit :
    Agrees (lobby o.a j true) x
      (v + w + k + T + (freshOff o j x - k) + (owing o j x - T)) := by
  have eq :
      v + w + k + T + (freshOff o j x - k) + (owing o j x - T) =
      v + owing o j x + (w + freshOff o j x) := by abel
  rw [eq]
  have f := r.host.add (Agrees.refl (owing o j x))
  have g := r.attach.add (Agrees.refl (freshOff o j x))
  rw [split_honor] at f
  rw [paid, freshOff, sub_add_cancel] at g
  have p := f.add g
  rwa [home, guests, s.fork l.actual.toYarn _] at p

/-- Now predicting by `v + w + k + T`. We predict
the clean parts exactly in the (fine) lobby. Then the errors
can be taken pure-violation. For the guest error's boost use
`Prelude.total` from ground comparison. -/
private theorem fineTest :
    Test o j true x (v + w + k + T) (owing o j x - T) (freshOff o j x - k) a := by
  have H := (s.select (.host j)).skein l.actual.toSkein
  have F := (s.select (.fresh j)).skein l.actual.toSkein
  have ts := goal_thread G
  refine {
    actual := l.actual
    predictor := s.skeinAdd (s.trial_thread l r) ts
    refpt := clean_thread l.satiety.toIncumbent
    host := l.satiety.host
    close := ?_
    hd := s.skeinSub ((s.owe.skein H).cut (by step_cash b [])) ts
    he := s.skeinSub ((s.owe.skein F).cut (by step_cash b [])) l.kp
    holds := ((s.select _).sub ..).trans (congrArg₂ (· - ·)
      (s.owe.holds H.cabin (s.latch.keep_keep l.actual.cabin _)) G.host)
    fresh := ((s.select _).sub ..).trans (congrArg₂ (· - ·)
      (s.owe.holds F.cabin (s.latch.keep_keep l.actual.cabin _)) l.k_fresh)
    exact := s.exact_fit l r
    owed_d := (s.owe.sub ..).trans (congrArg₂ (· - ·) (s.latch.off_off H.cabin) G.owes)
    owed_e := (s.owe.sub ..).trans (congrArg₂ (· - ·) (s.latch.off_off F.cabin) l.k_owed)
    boost := ?_
  }
  · rw [add_sub_right_comm]
    dsimp only [bonus]
    exact ((trial_price l r).mono (by step_cash b [seed])).add (G.weak.mono (by step_cash b [seed]))
  · dsimp only [bonus]
    exact ((s.owe.through F.cabin r.total).weaken (by step_cash b [seed])).sub
      (through (l.debt.price.mono (by step_cash b [seed])))

/-- Adding `T` costs very close to the
linear estimate. We can use closeness to `a` after ground
comparison, even while `T` itself can involve a discounted price. -/
private theorem fine_error (kin) :
    Price (rent b j 0.92)
      (scan o true kin (pressure o (v + w + k + T)) -
        scan o true kin (pressure o (v + w + k)) -
        scan o true kin (forceP o a T)) :=
  (s.charge (s.lens _ _) (clean_thread l.satiety.toIncumbent)
    (s.trial_thread l r) (goal_thread G) G.weak
    (G.weak.mono (by step_cash b [seed])) (trial_price l r)).mono (by step_cash b [seed])

/--
The fine audit is valid, if

* the transaction estimate predicts suitable accuracy for the
  packets prior to including the piece `T`, and
* we have the margin (comparison, support, linear estimates for
  error) using benchmark determined by both `T` and transactions.

In particular `approve` and `earn` will apply.
-/
theorem fineAudit {gross}
    (m : Margin o j true (claim o j a T gross) slack (owing o j x - T))
    (ph : Price (rent b j 0.92) (hostResidual o j true (v + w + k) - gross))
    (pf : Price (rent b j 0.244) (guestResidual o j true (v + w + k))) :
    Audit o j true x (v + w + k + T) (owing o j x - T) (freshOff o j x - k) a
      (claim o j a T gross) slack := by
  have t := s.fineTest l r G
  refine {
    toTest := t
    margin := m
    estimate_e := l.fine.cut (by dsimp only [guestFee, cap]; step_cash b [seed])
    due := ?_
    cleared := ?_
  }
  · have z := s.fine_error l r G (.host j)
    rw [sub_right_comm] at z
    rw [claim, ← sub_sub]
    exact through ((z.sub_trans ph).mono
      (by dsimp only [hostFee, cap, bonus]; step_cash b [seed]))
  · have z := s.fine_error l r G (.fresh j)
    have stay := s.force_host t.refpt (goal_thread G) l.satiety.host G.host
    rw [s.ignore true (s.force_closed t.refpt (goal_thread G)) stay Slots.gap, sub_zero] at z
    dsimp only [guestFee, cap]
    exact (through (z.mono (by step_cash b [seed]))).pass
      (through (pf.mono (by step_cash b [seed])))

end Fine

omit s in
theorem harvest (p : Prelude o j x a h v w)
    (r : Rating o j true (owing o j x - T) (freshOff o j x - k) (cap b j true))
    (faded : Agrees (afterCut o.a j) T 0) :
    Harvest o j x := by
  have sub : afterCut o.a j ⊆ atrium o.a j true := fun _ i => i.1.1
  have f : Agrees (afterCut o.a j) k 0 :=
    fun _ _ i => l.choke _ _ (fun w => i.2.2 w.1)
  exact {
    hosts := ((r.host.restrict sub).pass (.transfer .zero faded)).weaken
      (by dsimp only [cap, bonus]; step_cash b [seed])
    fresh := (r.guest.restrict sub).pass (.transfer .zero f)
    total := (p.total.restrict sub).weaken (by step_cash b [seed])
  }

end Scale
end Posterior
end

/-!
## Calendar charges

To complete the analysis of a comparison in D9, two additional
bills:

* for the chop of old violations by a choke, the commutator
  (the input we want the transactions to cover);
* for optics, from a predictor of stress and optical fees to
  the fee on actual retained variables.

In both it's important we can distinguish older hosts from newly
promoted rays: we can pay less for their violation because
(editing in the presence of the other hosts) they still gain when
billing to veterans, including to the optical jet.
-/

namespace Posterior
open ZoomCalc Place Engine Engine.Kiln Elastic

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {b : Book}

/-- Fee for violations in the optical jet. -/
def opticsFee (o : Office b) (x : Packet b.page) :=
  feeZ b (ticket o x)

section
variable (o : Office b) (j : ℕ)

/-- The extra properties used here. -/
structure Clockwork : Prop extends Scale o j where
  force_add {a x y} : Thread o j a → Thread o j x → Thread o j y →
    forceP o a (x + y) = forceP o a x + forceP o a y
  force_price {a x p} : Thread o j a → Thread o j x → Price p x →
    Price (p - dot b) (forceP o a x)
  force_lip {a v x p q} : Thread o j a → Thread o j v → Thread o j x →
    Price p x → Price q (a - v) → Price (p + q - dot b) (forceP o a x - forceP o v x)
  force_tt {a x} : Thread o j a → Thread o j x → tt o (forceP o a x) = forceP o a x
  force_real {a x} : Thread o j a → Thread o j x → companion (forceP o a x) = forceP o a x
  jet_lip {x y r p} : Thread o j x → Thread o j y → Price r (x - y) →
    Walk b p → ∀ w, Price (r - dot b) (opticsFee o x w p - opticsFee o y w p)
  jet_germ {x y p D} : Thread o j x → Thread o j y → Broad D (cid b) →
    Agrees D x y → Walk b p → b.ann.pocketChart p ∈ D →
    ∀ w, opticsFee o x w p = opticsFee o y w p
  jet_guest {v n x h r q p} : Thread o j v → home n v = v → Thread o j x →
    Thread o j h → guests n h = h → Price r h → Price q h → Price q (x - v) →
    Walk b p → ∀ w, Price (r + q - dot b) (opticsFee o (x + h) w p - opticsFee o x w p)

/-- Stress request with prices appropriate to the commutator. -/
abbrev FineTab := Tab o j (rent b j 0.396)

abbrev seam (x : Packet b.page) := stencil (kerf o.a j) x

def comm (a z : Packet b.page) := seam o j (note o j a z) - note o j a (seam o j z)

/-- The thin zone outside the aperture. -/
abbrev breach := {X | Thin o.a j X} \ {X | Age.Choke o.a j X}

abbrev AtChoke (x : Packet b.page) := Only {X | Age.Choke o.a j X} x

/-- Aperture preparation of an incoming violation. -/
def Protected (z : Packet b.page) := Agrees (breach o j) z 0

end

variable {o : Office b} {j : ℕ}
variable {a z x y v : Packet b.page} {p q : ℝ}

abbrev discount (b : Book) (j : ℕ) (q : ℝ) := q - b.pay j 0.2

/-- Pieces to distinguish veteran and weak impact.
We split into cheap packets in today's weak+fresh class,
and more expensive ones. Veteran leakage from such cheap pieces
is controlled via `Satiety` (the clean host background itself
is quite close to an all-veteran one). -/
structure Splint (o : Office b) (j : ℕ) (q : ℝ) (h g : Packet b.page) : Prop where
  lo : Thread o j h
  hi : Thread o j g
  low : Price (discount b j q) h
  high : Price q g
  modern : guests (j - 1) h = h

theorem Scale.split (s : Scale o j) (u : Splice o j q z)
    (l : weal b ≤ discount b j q) :
    ∃ h g, z = h + g ∧ Splint o j q h g := by
  have k : discount b j q ≤ q := by step_cash b [Rung.seed_le b.page j]
  have lo := u.skein.cut l
  have hi : Thread o j (keep (.veteran j) z) :=
    ⟨(s.select _).patch u.skein.toPatch, u.strong.mono (l.trans k)⟩
  refine ⟨_, _, (sub_add_cancel ..).symm, s.skeinSub lo hi, hi,
    u.weak.sub (u.strong.mono k), u.strong, ?_⟩
  rw [s.recent lo.toYarn]
  exact s.latch.keep_keep lo.cabin _

namespace Clockwork

variable (s : Clockwork o j)
include s
local notation "seed" => Rung.seed_le b.page j

private theorem scan_tab (c : InCabin o j x) (t : tt o x = x) (r : companion x = x)
    (bill : Zeal.Earns b j q (scan o true (.host j) x)) :
    Tab o j q (scan o true (.host j) x) where
  toEarns := bill
  cabin := (s.lens _ _).closed c
  tt := by rw [(s.lens _ _).tt c, t]
  real := by rw [(s.lens _ _).conj c, r]
  host := s.latch.keep_keep (s.owe.closed c) _
  owes := (s.select _).owes (s.owe.closed c) (s.latch.off_off c)

theorem note_add (A : Thread o j a) (X : Thread o j x) (Y : Thread o j y) :
    note o j a (x + y) = note o j a x + note o j a y := by
  rw [note, s.force_add A X Y, (s.lens _ _).add]

/-- For the stress bill due to a cheap violation candidate,
we still need an expensive veteran estimate.
Linearize instead at the all-veteran packet. -/
private theorem veteran_leak (D : Zeal.Satiety o j a) (H : Thread o j x)
    (m : guests (j - 1) x = x) (p : Price (discount b j (rent b j 0.40)) x) :
    Price (rent b j 0.396) (keep (.veteran j) (note o j a x)) := by
  obtain ⟨v, v', old, erased⟩ := D.erase
  rw [Slots.pred] at old
  have A := clean_thread D.toIncumbent
  have V := clean_thread v'
  have c := (s.select (.veteran j)).after (s.lens true (.host j))
  have g := s.force_fresh V H old m
  have l := c.price (s.sub (s.force_closed A H) (s.force_closed V H))
    (s.force_lip A V H p erased)
  have z := s.lens true (.host j)
  rw [c.sub, s.latch.keep_out (z.closed (s.force_closed V H))
    (z.holds (s.force_closed V H) g) (by rw [Slots.pred]; exact Slots.gap.symm),
    sub_zero] at l
  exact l.mono (by step_cash b [seed])

private theorem note_fine (D : Zeal.Satiety o j a) (g : Legacy o j z) :
    FineTab o j (note o j a z) := by
  have A := clean_thread D.toIncumbent
  have Z := goal_thread (legacy_goal g)
  have r := s.lens true (.host j)
  apply s.scan_tab (s.force_closed A Z) (s.force_tt A Z) (s.force_real A Z)
  refine ⟨(r.price (s.force_closed A Z) (s.force_price A Z g.weak)).mono
    (by step_cash b [seed]), ?_⟩
  change Price _ (keep _ (note o j a z))
  obtain ⟨h, w, rfl, p⟩ := s.split g (by step_cash b [seed])
  rw [s.note_add A p.lo p.hi, (s.select _).add]
  exact (s.veteran_leak D p.lo p.modern p.low).add
    (((s.select _).after r).price (s.force_closed A p.hi) (s.force_price A p.hi p.high) |>.mono
      (by step_cash b [seed]))

private theorem note_zero (A : Thread o j a) : note o j a 0 = 0 := by
  rw [note, s.force_zero A, (s.lens _ _).zero]

private theorem note_germ (A : Thread o j a) (X : Thread o j x) (Y : Thread o j y)
    {D} (w : Broad D (cid b)) (e : Agrees D x y) :
    Agrees D (note o j a x) (note o j a y) :=
  (s.lens _ _).agrees (s.force_closed A X) (s.force_closed A Y) (s.force_germ A X Y w e)

private theorem null (A : Thread o j a) (X : Thread o j x) {D}
    (w : Broad D (cid b)) (e : Agrees D x 0) : Agrees D (note o j a x) 0 := by
  simpa only [s.note_zero A] using s.note_germ A X s.nil w e

theorem breach_wide : Broad (breach o j) (cid b) :=
  s.slim.inter s.choke_wide.compl

section
variable [ElemTheory]

theorem hem : Shuttle o j (seam o j) 0 := s.mask s.kerf_lid

/-- The choke bill is realizable in price, aperture and alignment. -/
theorem kerf_fee (D : Zeal.Satiety o j a) (g : Legacy o j z) (k : Protected o j z) :
    FineTab o j (comm o j a z) ∧ AtChoke o j (comm o j a z) := by
  have A := clean_thread D.toIncumbent
  have Z := goal_thread (legacy_goal g)
  have T := goal_thread (legacy_goal (s.hem.splice g))
  refine ⟨s.tabSub (s.hem.tab (s.note_fine D g))
    (s.note_fine D (s.hem.splice g)), ?_⟩
  intro v w hw
  simp only [comm, seam, Pi.sub_apply]
  by_cases h : Thin o.a j w.2
  · have i : w.2 ∈ breach o j := ⟨h, hw⟩
    have z := s.hem.agrees Z.cabin s.toMill.zero k
    rw [s.hem.zero] at z
    rw [s.null A T s.breach_wide z v w i, stencil, s.null A Z s.breach_wide k v w i,
      Pi.zero_apply, Pi.zero_apply, smul_zero, sub_self]
  have B : Broad (disc (cid b) w.2) (cid b) := by
    intro x m y p
    exact High.sub_trans p m
  rcases s.aside h with ⟨m, _⟩ | ⟨m, _⟩
  · rw [s.null A T B _ v w mem_disc_self, stencil, m _ mem_disc_self, zero_smul]
    · exact sub_self _
    · intro v w i
      rw [seam, stencil, m _ i, zero_smul]
      rfl
  · rw [s.note_germ A T Z B (stencil_one _ _ m) v w mem_disc_self,
      stencil, m _ mem_disc_self, one_smul, sub_self]

/-- When paid for by a transaction, the fresh host comparison
margin follows from the old one — note that the old comparison
may itself have needed auditing (comparison initially blank). -/
theorem roll (D : Zeal.Satiety o j a) (g : Legacy o j z)
    (old : Settled o j true (note o j a z)) {c gross slack}
    (adj : Goal o j c)
    (payment : Price (hostFee b j true) (note o j a c + gross - comm o j a z - slack)) :
    Goal o j (seam o j z + c) ∧
    Settled o j true (claim o j a (seam o j z + c) gross - slack) := by
  have t := legacy_goal (s.hem.splice g)
  refine ⟨s.spliceAdd t adj, ?_⟩
  rw [claim, s.note_add (clean_thread D.toIncumbent) (goal_thread t) (goal_thread adj)]
  have pay := (old.stitch s.kerf_lid).add (through payment)
  rw [comm] at pay
  convert pay using 1
  unfold seam
  abel

end

/-! ## Optical fee -/

/-- Price a change by decomposing into the weak (and guests)
and the expensive leg. The same 0.33 as in the transaction
prediction suffices here. -/
private theorem jet_change (D : Zeal.Satiety o j a) (X : Thread o j x)
    (near : Price (b.pay j 1) (x - a))
    {h g} (t : Splint o j (rent b j 0.39) h g) {u}
    (hu : Walk b u) (w) :
    Price (rent b j 0.33) (opticsFee o (x + h + g) w u - opticsFee o x w u) := by
  obtain ⟨v, v', old, erased⟩ := D.erase
  rw [Slots.pred] at old
  have d : Price (b.pay j 0.201) (x - v) :=
    (near.mono (by step_cash b [seed])).sub_trans erased
  have cheap := s.jet_guest (clean_thread v') old
    X t.lo t.modern t.low (t.low.mono (by step_cash b [seed])) d hu w
  have full := s.jet_lip (s.skeinAdd (s.skeinAdd X t.lo) t.hi) (s.skeinAdd X t.lo)
    (by rw [add_sub_cancel_left]; exact t.high) hu w
  exact (full.mono (by step_cash b [seed])).sub_trans
    (cheap.mono (by step_cash b [seed]))

private theorem supplement {h g d e}
    (t : Splint o j (rent b j 0.39) h g)
    (dd : Thread o j d) (ee : Thread o j e)
    (pd : Price (rent b j 0.39) d) (pe : Price (discount b j (rent b j 0.39)) e)
    (fresh : guests j e = e) :
    Splint o j (rent b j 0.39) (h + e) (g + d) := by
  have g' : guests (j - 1) e = e := by
    apply s.latch.keep_of ee.cabin fresh
    rintro _ ⟨_, f, l⟩
    exact ⟨_, f, by omega⟩
  exact ⟨s.skeinAdd t.lo ee, s.skeinAdd t.hi dd, t.low.add pe, t.high.add pd,
    ((s.select _).add ..).trans (congrArg₂ (· + ·) t.modern g')⟩

/-- Optical comparison after the stress audit. -/
theorem optics [Geo.PostTheory] [ElemTheory]
    {u T d e}
    (t : Test o j true u (x + T) d e a) (r : Rating o j true d e (cap b j true))
    (D : Zeal.Satiety o j a) (X : Thread o j x)
    (near : Price (b.pay j 1) (x - a)) (g : Goal o j T)
    {p} (hp : Walk b p) (i : b.ann.pocketChart p ∈ lobby o.a j true) (w) :
    Price (rent b j 0.33) (opticsFee o u w p - opticsFee o x w p) := by
  obtain ⟨U, d', e', y, l⟩ := s.localize t r i
  rw [s.jet_germ t.actual.thread
    (s.skeinAdd (s.skeinAdd t.predictor l.he) l.hd) l.broad l.match_u hp y]
  obtain ⟨h, k, rfl, f⟩ := s.split g (by step_cash b [seed])
  rw [show x + (h + k) + e' + d' = x + (h + e') + (k + d') by abel]
  apply s.jet_change D X near (s.supplement f l.hd l.he (l.pd.mono ?_) (l.pe.mono ?_) l.fresh) hp
  all_goals dsimp only [cap, bonus]; step_cash b [seed]

end Clockwork

/-!
## Setting the gauge

We want to ensure good linear estimates after editing. In accounting
for macrosurgery there are two versions of the comparison with the
previous state:

* a coarse one without the commutator payment;
* an accurate one with it.

We set the gauge once; two calculations to use it. In the first we
compare shadows. In the second it's convenient to compare with the
previous **actual** state (where we can have exact payments outside a
prescribed aperture). For the coarse comparison the gauge request
itself already counts as a small enough error; for the second,
we need the relation to our target `T`.
-/

abbrev leeway (b : Book) (j : ℕ) := b.pay j 10

section
variable (o : Office b) (j : ℕ)

/-- Allowed scope of a command; wedges at calendar dates. -/
abbrev Frame := aperture o.a (j - 0.13) (Age.α b (j + 0.25))

abbrev body (Y : Page b) := home j (face o j Y)
abbrev unpaid (Y : Page b) := owing o j (face o j Y)
abbrev before := {X | Thin o.a j X ∨ kerf o.a j X ≠ 0}

/-- Incoming actual `Y` and shadow `R`.
We have the cache on `R`,
but it's `Y` with exact coverage outside the aperture.
They agree near the choke. -/
structure Incoming (Y R : Page b) : Prop where
  page : Gauze o j Y
  shadow : Gauze o j R
  cache : Cache o j (face o j R)
  early : Within (before o j)ᶜ (Y - R)
  close : Price (b.pay j 11) (Y - R)
  ice : Only {X | Age.Admit b j X} (unpaid o j Y)

/-- Requirement on an update: going from `Y` to `R`
we honor a gauge request given by `q`.
We'll demand this for a new shadow relative to
both incoming versions. -/
structure Match (Y R : Page b) (q : Packet b.page) : Prop where
  zone : Within (zone o j) (R - Y)
  pin : Pinned o (R.1 - Y.1 - q.split.1)

structure RequestLine (q : Packet b.page) : Prop extends Skein o j (leeway b j) q where
  off : off o q = q
  range : Only (Frame o j) q

abbrev bay := hall o.a (coreTime j)

def Upright (f : Bass) : Prop :=
  ∀ a X, X ∈ bay o j → Pin.Normal o.a (f a) X

/-- Needed for ensuring the gauge condition on the soft means
of errors (`Plumb`). -/
structure Compass : Prop where
  change {f g : Bass} : Pinned o f → (∀ a X, X ∈ bay o j → g a X = f a X) → Upright o j g
  owed {u : Packet b.page} : Thread o j u → Upright o j u.split.1 →
    Upright o j (off o u).split.1

end

namespace Clockwork
variable (s : Clockwork o j)
include s

theorem frame_zone : Frame o j ⊆ zone o j := fun _ i =>
  s.rail_anti (by linarith only) i.2.1

private theorem frame_wrap {X} (x : X ∈ wrap o.a j) (r : X ∈ rail o.a j)
    (h : Age.Admit b (j + 0.1) X) :
    X ∈ Frame o j :=
  ⟨Fuzzy.of_le (le_trans (neg_nonpos.mpr
    (mul_nonneg zero_le_two b.yr.nextScale.Hdiam_pos.le))
    (s.hall_mark s.time_left x.1).pos.le),
   s.rail_anti (by linarith only) r, h.mono (by linarith only)⟩

theorem frame_choke : {X | Age.Choke o.a j X} ⊆ Frame o j := by
  intro X x
  have y := s.choke (s.time (t := j) le_rfl (by linarith only)) x
  exact s.frame_wrap ⟨y.1, s.rail_anti (by linarith only) y.2⟩ y.2 x.2

variable {Y R : Page b}

theorem body_thread (h : Gauze o j Y) : Thread o j (body o j Y) :=
  s.host_thread (s.guard h)

theorem body_within (h : Gauze o j Y) (k : Gauze o j R)
    {D} (m : Within D (Y - R)) :
    Only D (body o j Y - body o j R) := by
  unfold body home
  rw [← (s.select _).sub]
  exact (s.select _).only (s.sub (s.guard h).cabin (s.guard k).cabin)
    (s.face_only h k m)

section Incoming
variable (h : Incoming o j Y R)
include h

theorem pending : Legacy o j (unpaid o j R) := s.legacy (s.guard h.shadow) h.cache

theorem inheritance : Zeal.Satiety o j (honor o j (face o j R)) :=
  s.satiety (s.guard h.shadow) h.cache

private theorem survived :
    Skein o j (leeway b j) (unpaid o j Y) := by
  have d := s.owe.after (s.select (.host j))
  have y := s.guard h.page
  have r := s.guard h.shadow
  refine ⟨d.patch y.toPatch, ?_⟩
  have p := d.price (s.sub y.cabin r.cabin) (s.face_diff h.page h.shadow h.close)
  rw [d.sub] at p
  rw [← sub_add_cancel (unpaid o j Y) (unpaid o j R)]
  exact (p.mono (by step_cash b [Rung.seed_le b.page j])).add
    ((s.pending h).weak.mono (by step_cash b [Rung.seed_le b.page j]))

private theorem alike : Agrees (before o j) (unpaid o j Y) (unpaid o j R) := by
  have m := s.body_within h.page h.shadow h.early
  exact s.owe.agrees (s.body_thread h.page).cabin (s.body_thread h.shadow).cabin
    (Agrees.zero_iff.mp fun _ _ i => m _ _ (fun k => k i))

theorem safeguarded : Protected o j (unpaid o j R) := by
  intro a z k
  rw [← s.alike h a z (.inl k.1)]
  exact h.ice a z (fun i => k.2 ⟨k.1, Age.Admit.mono i (by linarith only)⟩)

/-- The request even before adding in a correction:
formally chopping inherited violations (shadow) and subtracting
actual unpaid ones. But when `kerf` isn't zero these agree.
Thus we can keep the aperture support. -/
private theorem ready :
    Only (Frame o j) (seam o j (unpaid o j R) - unpaid o j Y) := by
  intro a z k
  apply sub_eq_zero.mpr
  rw [seam, stencil]
  have e : kerf o.a j z.2 • unpaid o j R a z = kerf o.a j z.2 • unpaid o j Y a z := by
    by_cases i : kerf o.a j z.2 = 0
    · rw [i, zero_smul, zero_smul]
    · rw [s.alike h a z (.inr i)]
  rw [e]
  by_cases i : kerf o.a j z.2 = 1
  · rw [i, one_smul]
  have t := s.guard h.page
  have w := (s.owe.after (s.select (.host j))).only t.cabin t.support
  by_cases y : z.2 ∈ wrap o.a j
  · rw [h.ice a z (fun m => k (s.frame_wrap y (s.off_one i)
      (Age.Admit.mono m (by linarith only)))), smul_zero]
  have : unpaid o j Y a z = 0 := w a z y
  rw [this, smul_zero]

/-- The packet request for setting the normal gauge:
target minus actual outstanding amount. -/
theorem request [ElemTheory] {c}
    (adj : Goal o j c) (m : AtChoke o j c) :
    RequestLine o j (seam o j (unpaid o j R) + c - unpaid o j Y) := by
  have t := s.spliceAdd (legacy_goal (s.hem.splice (s.pending h))) adj
  refine ⟨s.skeinSub (t.skein.cut (by step_cash b [Rung.seed_le b.page j]))
    (s.survived h), ?_, ?_⟩
  · exact (s.owe.sub ..).trans (congrArg₂ (· - ·) t.owes
      (s.latch.off_off (s.body_thread h.page).cabin))
  · rw [add_sub_right_comm]
    exact (s.ready h).add (m.mono s.frame_choke)

end Incoming

section Match

variable (C : Compass o j)
variable (h : Gauze o j Y) (k : Gauze o j R)
variable {q : Packet b.page} (m : Match o j Y R q) (l : RequestLine o j q)

include h k m C

/-- On the bay, gauge transfers to host face packets.
The mean of the *difference* was unchanged by wrapping,
because the wrap is exact in the zone. -/
private theorem vertical : Upright o j (body o j R - body o j Y - q).split.1 := by
  apply C.change m.pin
  intro a X i
  suffices (center (body o j R) a (0, X) - center (body o j Y) a (0, X)) =
      (R.1 - Y.1) a X by
    have e₁ := s.mean.sub (body o j R - body o j Y) q
    have e₂ := s.mean.sub (body o j R) (body o j Y)
    rw [e₂] at e₁
    exact (congrFun (congrFun e₁ a) (0, X)).trans (congrArg (· - _) this)
  rw [body, body, home,
    s.central (s.guard k).cabin Slots.core_host, s.central (s.guard h).cabin Slots.core_host,
    s.face_center h, s.face_center k]
  change cloth o.a j X • (R.1 a X - _) - cloth o.a j X • (Y.1 a X - _) =
    R.1 a X - Y.1 a X
  rw [← smul_sub, sub_sub_sub_cancel_right]
  by_cases t : X ∈ zone o j
  · rw [s.cloth_one (s.core_awning (s.belt_span ⟨i, t⟩)), one_smul]
  have : R.1 a X - Y.1 a X = 0 := m.zone.1 a X t
  rw [this, smul_zero]

include l

/-- Coarse gauge match. -/
theorem plumb :
    Only (zone o j) (body o j R - body o j Y) ∧
    Plumb o j (hostFee b j false) (body o j R - body o j Y) q.split.1 := by
  have a := s.mean.closed l.cabin
  have p := s.mean.price l.cabin l.price
  refine ⟨s.body_within k h m.zone, a.has, fun _ X => a.symm _ (0, X),
    fun v X => (p v (0, X)).mono ?_, ?_⟩
  · dsimp only [hostFee, cap, bonus]
    step_cash b [Rung.seed_le b.page j]
  have eq : (body o j R - body o j Y - q).split.1 =
      (body o j R - body o j Y).split.1 - q.split.1 :=
    funext fun v => funext fun X => congrFun (congrFun (s.mean.sub _ _) v) (0, X)
  rw [← eq]
  exact s.vertical C h k m

/-- Accurate gauge match: with the request formula
we get the gauge condition on the violation error. -/
theorem plumb_off {T} (e : q = T - unpaid o j Y) :
    Only (zone o j) (unpaid o j R - T) ∧
    Plumb o j (hostFee b j true) (unpaid o j R - T) 0 := by
  have r := s.skeinSub (s.skeinSub (s.body_thread k) (s.body_thread h))
    (l.toSkein.cut (by step_cash b [Rung.seed_le b.page j]))
  have v := C.owed r (s.vertical C h k m)
  rw [show unpaid o j R - T = off o (body o j R - body o j Y - q) by
    rw [s.owe.sub, s.owe.sub, l.off, e]
    change _ = unpaid o j R - unpaid o j Y - (T - unpaid o j Y)
    rw [sub_sub_sub_cancel_right]]
  refine ⟨s.owe.only r.cabin ((s.body_within k h m.zone).sub
      (l.range.mono s.frame_zone)), s.toMill.zero.has, fun _ _ => Matrix.isSymm_zero, .zero, ?_⟩
  rw [sub_zero]
  exact v

end Match

end Clockwork
end Posterior

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
