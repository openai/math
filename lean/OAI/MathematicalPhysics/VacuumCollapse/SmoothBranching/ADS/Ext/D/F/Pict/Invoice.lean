module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Slate.Play
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# The slate calculation

Proof of the regularity, format and price claims in the invoice.
Each line is a family: keyed by passive variables and compatible
with rotations, periodicity and the spectral tape.

Key step in the earnings plan: given ANY qualified increment, the
relative equations too are fresh (live only in the region of work),
and price-qualified. With the degree itself still at the base we
even get extra payment: nonlinear terms profit from quadratic gain,
and this is true even for the dressed correction.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open scoped XPay

variable [Zoom]

namespace Slate

/-! ## The dressed diagonal estimate -/

section
variable {s : Studio} {σ : Type} [Finite σ]

def rest (t : s.Take σ) (d : MI (s.Tag σ)) : MF :=
  freeze (Logic.quad s.Λ t.meter d) 0 + t.corr d

theorem rest_congr {t u : s.Take σ} {d : MI (s.Tag σ)}
    (e : t.sky = u.sky)
    (g : ∀ j < d, t.g j = u.g j)
    (f : t.f = u.f) :
    rest t d = rest u d := by
  have m : ∀ j < d, t.meter j = u.meter j := by
    intro j hj
    rw [t.meter_apply, u.meter_apply, g j hj]
  rw [rest, rest, Logic.quad_causal _ m, Studio.Take.corr_causal e g f]

variable (ws : s.Works) {t : s.Take σ} (ht : t.Fine)
include ws ht

theorem star (z) : Logic.Background s.w (t.meter 0 z) := by
  rw [t.meter_apply, ht.head]
  exact ws.venue_background ..

variable [RawTheory] [Logic.Theory] [ArcTheory]
variable {d : MI (s.Tag σ)} (hd : d.size ≤ s.cap) (ne : d ≠ 0)
include hd ne

omit [RawTheory] [ArcTheory] in
theorem split_eff :
    t.eff d = Raw.L s.Λ (s.venue t.sky) (t.g d) + rest t d := by
  rw [ws.eff_eq ht hd, t.bare_apply, ← ht.head]
  funext x
  change Logic.dens s.Λ t.meter d (0,x) + _ = _
  rw [Logic.dens_add_L (star ws ht _) ne, add_assoc, add_left_comm]
  rfl

variable {p : MI (s.Tag σ) → ℝ} (pay : t.Paid p)
include pay

theorem price_rest :
    Price (p d + s.fee + (s.fee - 500*s.w)) (rest t d) := by
  have lit : Logic.Lit (s.tariff p) s.w t.meter :=
    ⟨fun g => ((ht.g_uniform g).mono ws.room_le).inert, star ws ht,
      fun _ g n => by rw [add_zero]; exact fun z => pay.g g n z.2⟩
  have v := (pay.budget.valid ws.toSpecs).modest
  have q := lit.quad_paid v ws.price_Λ hd ne
  exact fun x => (q (0,x)).add ((ws.payoff ht pay).corr hd ne x)

theorem price_eff {b : ℝ} (hb : b ≤ 2) (g : Price (p d + b*s.fee) (t.g d)) :
    Price (p d + (b-0.5)*s.fee) (t.eff d) := by
  rw [split_eff ws ht hd ne]
  have pos : 0 ≤ s.fee := by linarith only [ws.fee_bound, ws.w_pos]
  refine Price.add ?_ ((price_rest ws ht hd ne pay).mono (by
    linarith only [ws.fee_bound, pos, mul_le_mul_of_nonneg_right hb pos]))
  intro x
  have gv := ((ws.venue_uniform t.sky).mono ws.room_le).hol x
  have gb := ws.venue_background t.sky
  have y := ((ht.g_uniform hd).mono ws.room_le).hol x
  have q := Logic.L_pair (d := 0) ws.w_pos.le ws.price_Λ gv gv (gb x) (gb x)
    (fun z _ => .refl (gb z).price) y y (fun z _ => .refl (g z))
  exact q.left.mono (by linarith only [ws.fee_bound, pos])

end
end Slate

variable [Request] [Design] [Forecast]

namespace Slate

variable {p : Frame} {s : Studio} {σ τ : Type} [Finite σ] [Finite τ]
  {q : Slate p s σ τ} {h : Panel s σ τ} {d : MI (s.Tag σ)}

namespace Cast

variable [RawTheory] [Logic.Theory] [ArcTheory]
variable (a : q.Cast) (i : q.Increment h)
include a i

omit [ArcTheory] in
theorem diagonal (hd : d.size ≤ s.cap) :
    q.Q h d = lin s (h d) + q.S h d := by
  unfold S Q
  split
  next bill =>
    rw [← add_sub_assoc]
    congr 1
    funext k
    rw [Pi.add_apply, eff, eff, split_eff a.works (a.fine i _) hd bill.ne,
      split_eff a.works (a.fine (a.truncate i _) _) hd bill.ne]
    have g : ∀ e < d, (q.take h k).g e = (q.take (h.truncate d.size) k).g e := by
      intro e lt
      change _ = q.base e k + (h.truncate _ e) k
      rw [Panel.truncate, ite_eq_left (MI.size_lt_size lt)]
      rfl
    rw [rest_congr (by rfl) g rfl, ← add_assoc]
    congr 1
    change Raw.L _ _ (q.base d k + h d k) =
      _ + Raw.L _ _ (q.base d k + (h.truncate d.size d) k)
    rw [((a.width hd).freeze k).L_add ((i.line hd).width.freeze k), Panel.truncate,
      ite_eq_right (lt_irrefl _), Pi.zero_apply, add_zero, add_comm]
    rfl
  next n =>
    rw [(i.line hd).null n, add_zero]
    funext k
    exact (Raw.L_zero ..).symm

theorem eff_price {b : ℝ} (hb : b ≤ 2) (hd : d.size ≤ s.cap) (ne : d ≠ 0)
    (ph : Price (q.cost d + b*s.fee) (h d)) :
    Price (q.cost d + (b-0.5)*s.fee) (q.eff h d) := by
  intro k
  refine price_eff a.works (a.fine i k) hd ne (a.take_paid i k) hb ?_
  exact ((a.price hd ne k).mono (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hb a.fee.le))).add (ph k)

end Cast
end Slate

/-! ## Output format -/

namespace House.Lawful

variable [RawTheory] {b : House} (v : b.Lawful)
include v

theorem hook_width [ElemTheory] (a) :
    UniformZ (b.studio a).w (fun X => ((b.frame a).hook X : KC)) := by
  have u := ((b.frame a).hook_uniform v.chance).mono ((b.wcart_width a).trans (v.w a))
  exact ⟨u.lifts.ofK, fun x _ a b => (u.hol x a b).ofK⟩

variable {σ τ : Type} [Finite σ] [Finite τ] {a}
  {q : b.ListSlate a σ τ} (r : q.Ready)
  {h : Panel (b.studio a) σ τ} (i : q.Increment h)
  {d : MI ((b.studio a).Tag σ)}
include r i

theorem eff_sync (hd : d.size ≤ (b.studio a).cap) :
    Sync (b.frame a) (q.eff h d) where
  turn p j k := by
    let c := v.cast r
    apply Studio.Take.CovOut.eff _ hd
    exact (v.studio_rotates a j k).resp (c.fine i _) (c.fine i _) rfl rfl
      ⟨fun m => (c.take_sync i m).turn .., fun _ _ => rfl⟩
  beat hj p k := by
    let c := v.cast r
    refine Eq.trans (Studio.Take.CovOut.eff ?_ hd) (Rotate.Iso.pull_ident _)
    refine (v.studio_repeats hj k).resp (c.fine i _) (c.fine i _) rfl rfl
      ⟨fun m => ?_, fun _ _ => rfl⟩
    rw [Rotate.Iso.pull_ident]
    exact (c.take_sync i m).beat hj ..

theorem eff_pair (hd : d.size ≤ (b.studio a).cap) :
    Pair (q.eff h d) (q.eff h ((b.studio a).flip d)) :=
  let c := v.cast r
  fun _ => (c.works.pair (c.fine i _) (c.fine i _) (c.take_pair i _)).eff hd

theorem Q_real : (q.Q h).Real := by
  intro d hd
  unfold Slate.Q
  split
  next h =>
    rw [ite_eq_left ((q.bills_flip (v.cast r).specs).mpr h)]
    exact (v.eff_pair r i hd).sub (v.eff_pair r (v.cast r).start hd).stub
  next h =>
    rw [ite_eq_right (mt (q.bills_flip (v.cast r).specs).mp h)]
    exact Pair.zero

theorem eff_symm (hd : d.size ≤ (b.studio a).cap) :
    Symm (q.eff h d) :=
  let c := v.cast r
  fun _ => (c.works.symm (c.fine i _) (c.take_symm i _)).eff hd

variable [Logic.Theory]

theorem eff_width (hd : d.size ≤ (b.studio a).cap) :
    Width (b.studio a).w (q.eff h d) :=
  let c := v.cast r
  (c.works.joint (c.script i).fine lens_mild).eff hd ()

variable [HullTheory]

omit [Logic.Theory] [HullTheory] in
theorem eff_taped (hd : d ∈ (b.studio a).thin σ) :
    Taped q.tape d (q.eff h d) :=
  (v.mint a).eff r.deck ((v.cast r).script i) hd

variable [ElemTheory] [ArcTheory]

theorem Q_line {u} (hu : u ≤ 2) (hd : d.size ≤ (b.studio a).cap)
    (hp : Price (q.cost d + u*(b.studio a).fee) (h d)) :
    q.FreshLine (u-0.5) (b.studio a).w d (q.Q h d) := by
  let c := v.cast r
  have f := c.fresh (v.mint a) (v.studio_locality a)
    (fun _ hx => (b.frame a).hookX_off hx) i hd
  unfold Slate.Q at f ⊢
  split at f
  next bill =>
    rw [ite_eq_left bill]
    exact {
      fresh := f
      symm := (v.eff_symm r i hd).sub (v.eff_symm r c.start hd).stub
      sync := (v.eff_sync r i hd).sub ((v.eff_sync r c.start hd).stub (v.hook_turn a))
      width := (v.eff_width r i hd).sub ((v.eff_width r c.start hd).stub (v.hook_width a))
      price := (c.eff_price i hu hd bill.ne hp).sub (price_stub
        (c.eff_price c.start hu hd bill.ne Price.zero)
        (fun _ => (b.frame a).hookX_price _))
      taped := Taped.sub (c.stable hd) (v.eff_taped r i (bill.thin hd))
        (Taped.stub r.deck.sound.toAlg hd r.hook (v.eff_taped r c.start (bill.thin hd)))
      null := fun h => (h bill).elim }
  next no =>
    rw [ite_eq_right no]
    exact c.zero_line hd ..

omit i in
theorem invoice [Studio.BonusTheory] : q.Invoice where
  start := (v.cast r).start
  diagonal := (v.cast r).diagonal
  causal i j hd := (v.cast r).causal i j hd
  bare i := (v.cast r).bare i
  pay i := {
    real := v.Q_real r i
    line := fun hd => by
      rw [show (0.5:ℝ) = 1-0.5 by norm_num]
      exact v.Q_line r i (by norm_num) hd (i.line hd).price }
  source i := {
    real := by
      intro d hd
      rw [Slate.S, Slate.S, (v.cast r).specs.size_flip]
      exact v.Q_real r ((v.cast r).truncate i _) hd
    line := fun hd => by
      rw [show (1.5:ℝ) = 2-0.5 by norm_num]
      apply v.Q_line r ((v.cast r).truncate i _) le_rfl hd
      rw [Panel.truncate, ite_eq_right (lt_irrefl _)]
      exact Price.zero }

end House.Lawful

namespace House.Lawful

variable [RawTheory] [ElemTheory] {b : House} (v : b.Lawful)
variable {σ τ : Type} [Finite σ] [Finite τ] {a} {g : Line τ}
  {q : b.ListSlate a σ τ} (pl : b.Plan a g q)
  {h : Panel (b.studio a) σ τ} (i : q.Increment h)
include v pl i

theorem receipt (iv : q.Invoice) : b.Receipt a g q h := by
  let c := v.cast pl.ready
  have e := v.clean_bed pl.entry.toBed
  have eq : q.g h = b.clean a g + h.eval := by rw [q.g_eval, pl.base_sum]
  have qi := iv.pay i
  refine ⟨eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq, add_sub_cancel_left]
    exact i.eval_fresh
  · rw [eq]
    exact {
      width := e.width.add i.eval_width
      real := e.real.add (i.real.eval c.specs)
      symm := e.symm.add i.eval_symm
      sync := e.sync.add i.eval_sync
      price := by
        rw [add_sub_right_comm]
        exact e.price.add (i.eval_price fun _ hd m =>
          (pl.bills hd m).trans (by linarith only [c.fee])) }
  · exact fun k =>
      { g := fun hd ne => ((c.take_paid i k).g hd ne).mono
          ((pl.warm hd).trans (by linarith only [c.fee]))
        f := fun _ => Price.zero }
  · exact ⟨qi.eval_symm, qi.real.eval c.specs, qi.eval_sync, qi.eval_width, qi.eval_fresh⟩
  · exact qi.eval_price fun _ hd m =>
      (b.ticket_pos.le.trans (pl.bills hd m)).trans (by linarith only [c.fee])

end House.Lawful

/-! ## The degrees not billed

There's an exception on pure static degrees and another for marker
stamps. This is intentional. Let's compute the **total** cost of the
exceptions; on marker stamps it's zero, and on static we evaluate
using that the anchor is vacuum.
-/

open scoped Classical

namespace Slate

variable {p : Frame} {s : Studio} {σ τ : Type} [Finite σ]
  {q : Slate p s σ τ} {h : Panel s σ τ} {d : MI (s.Tag σ)}

/-- Static extraction. -/
def quiet (q : Slate p s σ τ) (k : Key τ) : s.Take σ where
  sky := sky k
  g := ⟨fun e => if q.Stat e then q.base e k else 0⟩
  f := 0

omit [Finite σ] in
theorem quiet_g (q : Slate p s σ τ) (k) (e) :
    (q.quiet k).g e = if q.Stat e then q.base e k else 0 := rfl

omit [Finite σ] in
theorem Stat.add {e} (x : q.Stat d) (y : q.Stat e) : q.Stat (d+e) := by
  intro j g
  rw [Pi.add_apply, x j g, y j g, add_zero]

theorem Stat.count (x : q.Stat d) (A) : s.count A d = 0 := by
  by_contra fail
  obtain ⟨i, _, pos⟩ := (s.count_pos ..).mp (Nat.pos_of_ne_zero fail)
  exact pos.ne' (x _ (by simp))

theorem bare_quiet (k) (x : ¬ q.Stat d) : (q.quiet k).bare d = 0 := by
  have sp : Logic.Span d q.Stat := ⟨q.stat_zero, fun _ => Stat.add⟩
  have m : Logic.Holds d q.Stat (q.quiet k).meter := by
    intro e _ y
    rw [Studio.Take.meter_apply, quiet_g, ite_eq_right y]
    rfl
  rw [Studio.Take.bare_apply, sp.dens m _ d le_rfl x]
  rfl

variable [Finite τ] [RawTheory] [Logic.Theory]

namespace Cast

variable (a : q.Cast) (i : q.Increment h)
include a i

/-- Dressed vanishing at marker stamps, by boosting their price
arbitrarily. -/
theorem marker (hd : d.size ≤ s.cap) (pos : 0 < s.count s.marker d) (k) :
    (q.take h k).eff d = 0 := by
  have ne : d ≠ 0 := by rintro rfl; simp at pos
  refine zero_of_price (fun r => ?_)
  let u := max (r - q.cost d) 0
  have pay : (q.take h k).Paid (s.plus q.cost s.marker u) := {
    budget := a.budget.plus (fun _ w m => (Set.disjoint_left.mp a.specs.distinct w m).elim)
    f := fun _ => Price.zero
    g := by
      intro e he en
      by_cases z : s.count s.marker e = 0
      · rw [Studio.plus_of_zero z]
        exact (a.take_paid i k).g he en
      · change Price _ (q.base e k + h e k)
        rw [a.void he (Nat.pos_of_ne_zero z), (i.line he).null (fun b => z b.2),
          Pi.zero_apply, add_zero]
        exact Price.zero }
  have g := a.works.payoff (a.fine i k) pay
  refine (g.eff (a.works.upright (a.fine i k)) hd ne).mono ?_
  have m : q.cost d + u ≤ s.plus q.cost s.marker u d :=
    Studio.plus_gain pos (le_max_right ..)
  have : r - q.cost d ≤ u := le_max_left ..
  linarith only [a.specs.fee_bound, a.fee, m, this]

variable [Studio.BonusTheory]

theorem static (hd : d.size ≤ s.cap) (x : q.Stat d) (k) :
    q.eff h d k = (q.quiet k).bare d := by
  rw [a.bare i hd (x.count _)]
  refine Studio.Take.bare_congr (fun e le => ?_)
  rw [quiet_g, ite_eq_left (x.down le)]
  change q.base e k + h e k = _
  rw [(i.line ((MI.size_mono le).trans hd)).null (fun b => b.1 (x.down le)),
    Pi.zero_apply, add_zero]

/-- Balance sheet degree by degree. -/
theorem balance (hd : d.size ≤ s.cap) (k X) :
    q.Q h d k X + p.hook X • ((q.quiet k).bare d X) =
    q.eff h d k X - (1 - p.hook X) • q.eff 0 d k X := by
  rw [Q]
  split
  next b =>
    rw [bare_quiet k b.1, Pi.zero_apply, smul_zero, add_zero]
    rfl
  next n =>
    rw [Pi.zero_apply, Pi.zero_apply, zero_add]
    by_cases x : q.Stat d
    · rw [a.static i hd x, a.static a.start hd x, sub_smul, one_smul, sub_sub_cancel]
    · have pos := Nat.pos_of_ne_zero (fun z => n ⟨x,z⟩)
      rw [bare_quiet k x, eff, eff, a.marker i hd pos, a.marker a.start hd pos,
        Pi.zero_apply, smul_zero, smul_zero, sub_self]

theorem balance_total (k X) :
    q.R h k X + p.hook X • ((q.quiet k).bare.eval s.cap X) =
    (q.take h k).F X - (1 - p.hook X) • (q.take 0 k).F X := by
  simp only [R, Panel.eval, Studio.Take.F, Series.eval, Finset.sum_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ m => a.balance i (MI.mem_cap.mp m) k X

end Cast
end Slate

namespace House

variable {b : House} {σ τ : Type} [Finite σ] [Finite τ] {a} {g : Line τ}
  {q : b.ListSlate a σ τ}

theorem Plan.quiet_g0 (pl : b.Plan a g q) (k) :
    (q.quiet k).g0 = b.set a g k := by
  rw [Studio.Take.g0, Series.eval, ← pl.plain_sum, Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ => q.quiet_g _ d

/-! ### Exact locality at the anchor -/

open Filter EE.Spot

section
omit [Request] [Design] [Forecast]

private theorem dm_eq {u w : MF} {X} (e : u =ᶠ[nhdsZ X] w) (i) :
    dm u X i = dm w X i := by
  ext j k : 1
  exact difZ_congr (f := fun Y => u Y j k) (g := fun Y => w Y j k)
    (e.mono (fun _ h => congrArg (· j k) h)) _

theorem density_eq {u w : MF} {X} (e : u =ᶠ[nhdsZ X] w) (Λ) :
    Raw.E Λ u X = Raw.E Λ w X := by
  have d : dm u X = dm w X := funext (dm_eq e)
  have dd : ddm u X = ddm w X := by
    funext i j
    exact dm_eq ((eventually_eventually_nhdsZ e).mono (fun _ h => dm_eq h _)) _
  unfold Raw.E density Raw.vol
  rw [d, dd, eq_of_eventuallyEq_nhdsZ e]

end

namespace Lawful

variable (v : b.Lawful)
include v

theorem studio_lam (a) : (b.studio a).Λ = b.h.lam := by
  cases a
  · exact v.lam
  · exact v.valid.lambda.trans v.lam

omit [Finite τ] in
theorem static_vac [ElemTheory] [ArcTheory] {X} (h : (b.frame a).hook X ≠ 0) (k) :
    Raw.E (b.studio a).Λ (b.set a g k) X = 0 := by
  have e : b.set a g k =ᶠ[nhdsZ X] b.ga := by
    have hol : HolAt (b.frame a).hook X := ⟨_, ((b.frame a).hook_uniform v.chance).hol X⟩
    obtain ⟨r,l⟩ := exists_low h
    refine ((contAtZ_iff_limZ.mp hol.contAtZ).eventually_low l).mono ?_
    intro Y p
    have ne : (b.frame a).hook Y ≠ 0 := fun h => p (by rw [h]; exact High.zero)
    have : (b.frame a).seat Y = 1 := (b.frame a).hook_seat ne
    rw [set, this, one_smul, sub_sub_cancel]
  rw [density_eq e, v.studio_lam]
  refine v.ga_vac (b.carriage_ground (b.work_carriage a (by_contra fun x => ?_)))
  exact h ((b.frame a).hookX_off x)

variable [RawTheory] (pl : b.Plan a g q)
include pl

theorem quiet_check (k) :
    (q.quiet k).Fine ∧ (q.quiet k).Warm b.z.year := by
  let c := v.cast pl.ready
  have price {d} (hd : d.size ≤ (b.studio a).cap) (ne : d ≠ 0) :
      Price (Studio.cool b.z.year * d.size) ((q.quiet k).g d) := by
    rw [q.quiet_g]
    split
    · exact (pl.ready.price hd ne k).mono
        ((pl.warm hd).trans (by linarith only [c.fee]))
    · exact Price.zero
  have head : (q.quiet k).g 0 = Pict.venue (b.studio a) k := by
    rw [q.quiet_g, ite_eq_left q.stat_zero, pl.ready.head]
  refine ⟨{
    head := head
    g_uniform := by
      intro d hd
      rw [q.quiet_g]
      split
      · exact ((pl.ready.width hd).freeze k).mono (v.room a)
      · exact UniformZ.zero
    f_uniform := fun _ => UniformZ.zero
    f_bounded := fun _ => ⟨_, Price.zero (p := 0)⟩
    g_bounded := by
      intro d hd
      by_cases z : d = 0
      · rw [z, head]; exact ⟨_, c.specs.venue_price _⟩
      · exact ⟨_, price hd z⟩ }, ⟨price, fun _ => Price.zero⟩⟩

variable [ArcTheory] [ElemTheory]

theorem balance [Logic.Theory] [Studio.BonusTheory]
    {h} (i : q.Increment h) (k X) :
    Price b.z.year.cap (q.R h k X -
      ((q.take h k).F X - (1 - (b.frame a).hook X) • (q.take 0 k).F X)) := by
  rw [← (v.cast pl.ready).balance_total i, ← sub_sub, sub_self, zero_sub]
  refine Price.neg ?_
  by_cases z : (b.frame a).hook X = 0
  · rw [z, zero_smul]
    exact Price.zero
  obtain ⟨f,w⟩ := v.quiet_check pl k
  have e := (v.mint a).bare f w X
  rw [Pi.sub_apply, pl.quiet_g0, v.static_vac z, sub_zero] at e
  have p : Price 0 ((b.frame a).hook X) := (b.frame a).hookX_price _
  simpa only [zero_add] using p.smul e

end Lawful
end House

/-! ## Direct calls in the active studio

In rescue we don't use a full slate. We'll book residuals
directly from regular beds and programs.
-/

namespace House

variable [RawTheory]
variable {τ : Type} [Finite τ]
variable (b : House)

abbrev one (g : Line τ) (f : Wire b.active τ) (k : Key τ) : b.active.Take Unit :=
  b.active.single (sky k) (g k) (f k)

def view (g : Line τ) (f : Wire b.active τ) : b.active.Scene Unit Unit (Lens τ) :=
  ⟨fun i => b.one g f i.2⟩

def cut (g : Line τ) (f : Wire b.active τ) :
    Panel b.active Unit τ :=
  fun d => if b.active.Keep d then (fun k => (b.one g f k).eff d) else 0

/-- Active-call qualification summary. -/
structure Call (g : Line τ) (f : Wire b.active τ) : Prop where
  scene : (b.view g f).Fine
  bid (k) : b.active.Bid b.z.year 0 ∅ (sky k) (g k) (f k)
  symm (k) : b.active.Symm (b.one g f k).g
  pair (k) : (b.one g f k).Pair (b.one g f k)
  voice : b.Voice f

variable {b} {a : Act} {g : Line τ} {f : Wire b.active τ} (v : b.Lawful)

omit [RawTheory] [Finite τ] in
theorem Bed.hot (bed : b.Bed a g) (k) :
    Price (Studio.hot b.z.year) (g k - b.active.venue (sky k)) :=
  (bed.price k).mono (show b.z.x * b.z.page.v 220 ≤ b.ticket from by xpay b.z.pos [])

include v

theorem Lawful.call (bed : b.Bed a g) (vc : b.Voice f) :
    b.Call g f where
  voice := vc
  symm k := v.valid.active.symm_single (bed.symm k)
  pair k := v.valid.active.pair_single (bed.real k) (vc.pair k)
  bid k := {
    g := bed.hot k
    f := by
      intro i
      rw [Studio.offer, ite_eq_right (Set.notMem_empty _)]
      exact (vc.price k i).mono (mul_le_mul_of_nonneg_right (by norm_num) b.p_pos.le) }
  scene := by
    have r : b.c.F75 ≤ b.active.room := v.room .fan
    refine {
      head := fun _ => Studio.single_head ..
      f_uniform := fun j _ => (vc.width j).mono r
      f_bounded := fun j => ⟨_,fun i => vc.price i.2 j⟩
      g_uniform := ?_
      g_bounded := ?_ }
    · intro d _ u
      change Width b.active.room (fun k => (b.one g f k).g d)
      have w := (v.venue_bed (τ := τ) a).width
      by_cases z : d = 0
      · simp only [z, one, Studio.single_head]
        exact w.mono r
      by_cases o : d = dot ()
      · simp only [o, dot, one, Studio.single_entry]
        exact (bed.width.sub w).mono r
      simp only [one, Studio.single_other _ _ _ _ z o]
      exact Width.zero
    · intro d _
      suffices ∃ p, ∀ k, Price p ((b.one g f k).g d) by
        exact ⟨this.choose, fun i => this.choose_spec i.2⟩
      by_cases z : d = 0
      · simp only [z, one, Studio.single_head]
        exact ⟨_, fun k => v.valid.active.venue_price _⟩
      by_cases o : d = dot ()
      · simp only [o, dot, one, Studio.single_entry]
        exact ⟨_, bed.hot⟩
      simp only [one, Studio.single_other _ _ _ _ z o]
      exact ⟨0, fun _ => Price.zero⟩

omit [RawTheory] [Finite τ] in
theorem Lawful.one_g (g : Line τ) (f) (k) : (b.one g f k).g0 = g k :=
  Studio.single_g0 _ _ _ _ v.valid.active.cap_pos

omit v

namespace Call

variable (c : b.Call g f)
include c

section
omit [RawTheory]

theorem fine (k) : (b.one g f k).Fine :=
  c.scene.at_seat ((), k)

omit [Finite τ] in
theorem warm (k) : (b.one g f k).Warm b.z.year :=
  (c.bid k).warm

theorem sur_symm (v : b.Lawful) : Symm (b.sur g f) :=
  fun k =>
    let h := v.valid.active.symm (c.fine k) (c.symm k)
    (h.bare.add h.bill).eval

theorem sur_real (v : b.Lawful) : Pair (b.sur g f) (b.sur g f) :=
  fun k =>
    let h := v.valid.active.pair (c.fine k) (c.fine k) (c.pair k)
    (h.bare.add (h.bill v.valid.active.toSpecs)).eval v.valid.active.toSpecs

theorem sur_sync (v : b.Lawful) (e : Sync (b.frame .emit) g) :
    Sync (b.frame .emit) (b.sur g f) where
  turn r i j :=
    ((v.rotates i j).single (c.fine (key r (still i+j))) (c.fine (key r j))
      (e.turn ..) (c.voice.turn _ _ _)).F1
  beat {i} h r j := by
    have fg := (e.beat h r j).trans (Rotate.Iso.pull_ident _).symm
    refine ((v.repeats h j).single (c.fine (key r (i+j))) (c.fine (key r j)) fg ?_).F1.trans
      (Rotate.Iso.pull_ident _)
    rw [c.voice.beat h]
    exact fun _ _ => by rw [Rotate.Iso.pos_ident]

end

omit [RawTheory] [Finite τ] in
theorem page_script (v : b.Lawful) {P : Cloth Unit τ}
    (bank : b.active.air.Bank lens b.active.cap P)
    (tm : Taped P (tick 1) g)
    (tf : ∀ i, P (tick 1) (fun _ z => f z.1 i z.2)) :
    (b.view g f).Script lens P.page where
  fine := c.scene
  sky _ := rfl
  g := by
    intro d hd
    change Taped P (tick d.size) (fun k => (b.one g f k).g d)
    have t : Taped P (tick d.size) (Pict.venue b.active) :=
      fun i j => bank.raise (Nat.zero_le _) hd
        (bank.sound.signal (v.valid.active.venue_cue i j))
    by_cases z : d = 0
    · subst d
      simp only [one, Studio.single_head]
      exact t
    by_cases e : d = dot ()
    · subst d
      simp only [one, dot, Studio.single_entry]
      exact Taped.sub (bank.stable hd) (by rw [MI.size_basis]; exact tm) t
    simp only [one, Studio.single_other _ _ _ _ z e]
    exact .zero (bank.stable hd)
  f := by
    intro j
    rw [Tape.page, MI.size_basis]
    exact tf j

variable [Logic.Theory]

theorem cut_eval (v : b.Lawful) : (b.cut g f).eval = b.sur g f := by
  funext k
  have e : ∀ d, (b.cut g f d) k = if b.active.Keep d then (b.one g f k).eff d else 0 :=
    fun d => by unfold cut; split <;> rfl
  simp only [Panel.eval, Finset.sum_apply, e]
  exact (v.valid.active.single_F1 (c.fine k)).symm

theorem tape (v : b.Lawful) {P : Cloth Unit τ}
    (bank : b.active.air.Bank lens b.active.cap P)
    (tm : Taped P (tick 1) g)
    (tf : ∀ i, P (tick 1) (fun _ z => f z.1 i z.2)) :
    Taped P (tick b.active.cap) (b.sur g f) := by
  rw [← c.cut_eval v]
  refine Taped.sum (bank.stable le_rfl) ?_
  intro d md
  have hd := MI.mem_cap.mp md
  rw [cut]
  split
  next keep =>
    have deck := bank.deck (σ := Unit) lens_mild le_rfl v.valid.active.cap_pos
    intro i j
    exact bank.raise hd le_rfl (v.valid.active.eff deck
      (c.page_script v bank tm tf) ⟨hd,keep⟩ i j)
  exact .zero (bank.stable le_rfl)

theorem sur_width (v : b.Lawful) : Width b.active.w (b.sur g f) := by
  rw [← c.cut_eval v]
  refine Width.sum ?_
  intro d md
  rw [cut]
  split
  · exact (v.valid.active.joint c.scene lens_mild).eff (MI.mem_cap.mp md) ()
  · exact Width.zero

theorem same [HullTheory] {g' f'} (c' : b.Call g' f') (v : b.Lawful) {U k}
    (u : b.active.air.Locality U) (hg : U.EqOn (g k) (g' k))
    (hf : ∀ i, U.EqOn (f k i) (f' k i)) :
    U.EqOn (b.sur g f k) (b.sur g' f' k) :=
  Dish.eqOn_F1 v.valid.active u (c.fine k) (c'.fine k) hg hf

end Call
end House

namespace House.Lawful

variable {b : House} (v : b.Lawful) [RawTheory]
  {τ : Type} [Finite τ] {g : Line τ} {f : Wire b.active τ}
include v

theorem debt_shape [Logic.Theory] [HullTheory] [ElemTheory]
    {g₀} (e : b.Entry .emit g₀) (bed : b.Bed .emit g) (vc : b.Voice f)
    (fr : Fresh (b.frame .emit) (g - b.clean .emit g₀)) :
    b.Shape .emit (b.debt g₀ g f) := by
  have bx := v.clean_bed e.toBed
  have c := v.call bed vc
  have x := v.call bx Voice.zero
  refine {
    symm := (c.sur_symm v).sub (x.sur_symm v).stub
    real := (c.sur_real v).sub (x.sur_real v).stub
    sync := (c.sur_sync v bed.sync).sub ((x.sur_sync v bx.sync).stub (v.hook_turn _))
    width := ?_
    fresh := ?_ }
  · have w : b.active.w = (b.studio .emit).w := v.w_eq .fan .emit
    exact ((c.sur_width v).mono w.le).sub
      (((x.sur_width v).mono w.le).stub (v.hook_width .emit))
  · refine Fresh.of_out (fun k X hx => ?_)
    have z : (b.frame .emit).hook X = 0 := (b.frame .emit).hookX_off hx
    rw [debt, Pi.sub_apply, Pi.sub_apply, stub, z, sub_zero, one_smul, sub_eq_zero]
    exact c.same x v (v.work_locality .emit)
      (fun _ hy => sub_eq_zero.mp (fr.out k hy))
      (fun j _ hy => by_contra (fun ne => hy (vc.fresh k j ne))) hx

omit [RawTheory] in
theorem tax_bounds :
    0 < b.tax ∧ 100000 * b.active.w ≤ b.tax ∧
    100000 * b.tax ≤ b.ticket ∧ 100000 * b.tax ≤ Studio.hot b.z.year := by
  rw [tax, ← v.fee, v.valid.active.w]
  change _ ∧ 100000 * (b.z.x * Design.c 190) ≤ _ ∧ _ ∧ _ ≤ b.z.x * b.z.page.v 220
  refine ⟨?_,?_,?_,?_⟩ <;> xpay b.z.pos []

omit [RawTheory] in
theorem tax_cheap :
    10000000000 * b.tax ≤ b.z.year.cheap 0 :=
  le_trans (by linarith only [v.tax_bounds.2.2.2])
    (Studio.hot_cheap b.z.year 0)

theorem venue_patch (k : Key τ) X :
    Raw.Patch b.active.w (b.active.venue (sky k)) X := by
  have u := v.call (v.venue_bed (τ := τ) .fan) Voice.zero
  have h := v.valid.active.patch (u.fine k) (u.warm k) (u.symm k) X
  rw [v.one_g] at h
  exact h

theorem taylor {g' : Line τ} (bg : b.Bed .emit g) (bg' : b.Bed .emit g')
    {p} (step : Price p (g' - g)) (k) :
    Price (p + 100 * b.tax)
      ((Raw.E b.active.Λ (g' k) - Raw.E b.active.Λ (g k)) -
       Raw.L b.active.Λ (b.active.venue (sky k)) (g' k - g k)) := by
  intro X
  have w := (v.valid.active.venue_uniform (sky k)).mono v.valid.active.room_le
  have q := Raw.E_sub_sub (p := p) (r := b.ticket) (v.venue_patch k X)
    (v.venue_patch k X) v.valid.active.price_Λ
    ((((bg'.width.freeze k).mono (v.w .fan)).sub w).hol X)
    ((((bg.width.freeze k).mono (v.w .fan)).sub w).hol X)
    (fun _ _ => bg'.price k _) (fun _ _ => bg.price k _)
    (by linarith only [v.tax_bounds])
    (by rw [sub_self]; exact Raw.PriceOn.zero)
    (by rw [sub_sub_sub_cancel_right]; exact fun _ _ => step k _)
  rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right] at q
  exact q.mono (by linarith only [v.tax_bounds])

theorem delta [Studio.BonusTheory] [ArcTheory]
    {g' : Line τ} (bg : b.Bed .emit g) (bg' : b.Bed .emit g')
    (vc : b.Voice f) {p} (step : Price p (g' - g)) :
    Price (min b.z.year.cap (p + 100 * b.tax))
      (b.sur g' f - b.sur g f - lin b.blank (g' - g)) := by
  have u := v.call bg vc
  have u' := v.call bg' vc
  intro k
  have t := v.valid.active.F1_diff (u'.fine k) (u'.warm k) (u.fine k) (u.warm k)
    (Studio.step_single (p := p) (step k) (fun _ => by rw [sub_self]; exact Price.zero))
  rw [v.one_g, v.one_g, sub_sub_sub_comm] at t
  rw [Pi.sub_apply, Pi.sub_apply, lin, Pict.venue, Pi.sub_apply,
    v.valid.venue, v.valid.lambda]
  exact (t.mono (min_le_min le_rfl (by linarith only [v.tax_cheap, v.tax_bounds.1]))).sub_trans
    ((v.taylor bg bg' step k).mono (min_le_right ..))

end House.Lawful

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict
