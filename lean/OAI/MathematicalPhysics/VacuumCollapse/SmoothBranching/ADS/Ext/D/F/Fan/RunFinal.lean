module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.FM
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.RunQuote
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothSector

/-!
# Final fan: Solving both hard sectors

Part of ADS demit.
* Series: fixed point method and axial solve
* Wave: clock kicks and solver
* Final: providers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
# Series: Contraction for the hard-sector solve

Here we finish the axial solver construction, by iterating in the
physical axial class of Booth. Thanks to encoding completeness, we
can do this without an extra series argument to run between steps
and recalculate the support and holomorphy conditions in all charts
in the limit.
- `RunDesk.exists_ax`: solver constructor, subject to the sector lemmas.
- See also `Gain.fix_pair`: a general argument for preserving a closed
  conjugacy relation in this fixed point method.
-/

section

open ZoomCalc T.Glide E.Place
open scoped Matrix

namespace Primer.Gain

section
variable {A : Type} [AddCommGroup A] [Prices A]
    {S : A → Prop} {R R' : A → A → Prop} {w : ℝ → A → Prop} {d tax : ℝ}

/-- Closed relations between solutions. -/
theorem fix_rel (h : Gain S R w d tax) (g : Gain S R' w d tax)
    {P : A → A → Prop} (zero : P 0 0)
    (step : ∀ {x y m n}, R x m → R' y n → P x y → P m n)
    (closed : ∀ {x y}, (∀ q, ∃ m n, P m n ∧ Price q (x-m) ∧ Price q (y-n)) → P x y)
    {x y} (sx : S x) (sy : S y) (rx : R x x) (ry : R' y y) :
    P x y := by
  let Q := fun q => ∃ m n, S m ∧ S n ∧ P m n ∧
      ∃ t ≥ q, w t (x-m) ∧ w t (y-n)
  have approx (q) : Q q := by
    apply climb h.pos
    · obtain ⟨u, a⟩ := h.bounded (h.sub sx h.zero)
      obtain ⟨v, b⟩ := g.bounded (g.sub sy g.zero)
      exact ⟨_, _, _, h.zero, g.zero, zero, min u v - tax, le_rfl,
        h.inner (h.sub sx h.zero) (a.mono (min_le_left ..)),
        g.inner (g.sub sy g.zero) (b.mono (min_le_right ..))⟩
    · rintro p r ⟨m, n, sm, sn, z, t, le, u, v⟩ lt _
      obtain ⟨_, a, b⟩ := h.step sm
      obtain ⟨_, c, e⟩ := g.step sn
      exact ⟨_, _, a, c, step b e z, _, lt.trans (add_le_add_left le d),
        h.gain rx b u, g.gain ry e v⟩
  apply closed
  intro q
  obtain ⟨m, n, sm, sn, z, t, le, u, v⟩ := approx (q+tax)
  exact ⟨m, n, z, (h.out (h.sub sx sm) u).mono (le_sub_iff_add_le.mpr le),
    (g.out (g.sub sy sn) v).mono (le_sub_iff_add_le.mpr le)⟩

end

open scoped ComplexConjugate

theorem fix_pair [Zoom] {S : Braid → Prop} {R R' : Braid → Braid → Prop}
    {w : ℝ → Braid → Prop} {d tax}
    (h : Gain S R w d tax) (g : Gain S R' w d tax)
    (step : ∀ {x y m n}, R x m → R' y n → Pict.Pair x y → Pict.Pair m n)
    {x y} (sx : S x) (sy : S y) (rx : R x x) (ry : R' y y) :
    Pict.Pair x y := by
  refine h.fix_rel g .zero step ?_ sx sy rx ry
  intro x y a k z i j
  apply sub_eq_zero.mp
  apply zero_of_price
  intro q
  obtain ⟨m, n, t, u, v⟩ := a q
  have r : Price q (conj (x k z i j - m k z i j)) := (u k z i j).conj
  rw [map_sub, t k z i j] at r
  exact r.sub_trans (v k z i j).sub_symm

end Primer.Gain

theorem slice_limit [Zoom] {v y}
    (l : ∀ r, ∃ z, SW.Slice v z ∧ Price r (y-z : KM)) :
    SW.Slice v y := by
  constructor
  · rw [Matrix.IsSymm, ← sub_eq_zero]
    refine zero_of_price fun r => ?_
    obtain ⟨z, h, f⟩ := l r
    have t : Price r (y-z)ᵀ := fun _ _ => f _ _
    rw [Matrix.transpose_sub, h.1.eq] at t
    exact t.sub_trans f.sub_symm
  · obtain ⟨b, c⟩ := exists_price v
    refine zero_of_price fun r => ?_
    obtain ⟨z, h, f⟩ := l (r-b)
    simpa [Matrix.sub_mulVec, h.2] using f.mulVec c

namespace SetUp
open Pane

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Domain of the iteration. -/
def Boarded (y : Braid) : Prop :=
  p.AxHard y ∧ ∀ c, p.trimmed c (p.codeY y c)

/-- Contraction weight. -/
def Load (q : ℝ) (y : Braid) : Prop :=
  ∀ c, p.Heavy c q (p.codeY y c)

/-- Pack up the current iterate and residual. -/
def carriage (f : Braid) (a : p.Launch) (y : Braid) : p.Trolley :=
  ⟨p.codeY y, p.codeF (f + p.L y), fun c => p.kindle c a⟩

/-- One iteration. -/
def Trip (f : Braid) (a : p.Launch) (y z : Braid) : Prop :=
  p.Boarded y ∧ p.Boarded z ∧ (p.carriage f a y).out = p.codeY z

variable {p} {c : p.S.Clause}

theorem trimmed_limit {y}
    (h : ∀ q, ∃ z, p.trimmed c z ∧ Price q (y-z)) : p.trimmed c y :=
  fun w => slice_limit fun q =>
    let ⟨_, a, b⟩ := h q
    ⟨_, a w, b w⟩

theorem tariff_fit (p : SetUp) :
    2*p.freight ≤ p.tariff ∧ 0 ≤ p.freight := by xpay p.t.y.pos []

namespace RunDesk
variable (h : p.RunDesk) {f g y z : Braid} {q : ℝ} {a : p.Launch}
include h

theorem ysub (y z) : p.codeY (y-z) = p.codeY y - p.codeY z := (h.law _).sub

theorem board_zero : p.Boarded 0 :=
  ⟨h.ax.zero, fun _ => by rw [codeY, (h.law .metric).zero]; exact .zero⟩

theorem board_sub (u : p.Boarded y) (v : p.Boarded z) : p.Boarded (y-z) :=
  ⟨h.ax.sub u.1 v.1, fun c => by rw [h.ysub]; exact (u.2 c).sub (v.2 c)⟩

theorem board_limit (k : ∀ q, ∃ z, p.Boarded z ∧ Price q (y-z)) : p.Boarded y := by
  have b : p.AxHard y := h.ax.closed fun q =>
    let ⟨z, u, v⟩ := k q
    ⟨z, u.1, v⟩
  refine ⟨b, fun c => trimmed_limit fun q => ?_⟩
  obtain ⟨z, u, v⟩ := k (q+p.freight)
  have d : Price _ (p.codeY (y-z)) := (h.law _).priced (h.ax.sub b u.1) v
  rw [h.ysub, add_sub_cancel_right] at d
  exact ⟨_, u.2 c, d c⟩

theorem out_load (u : p.Boarded y) (k : p.Load q y) : Price (q-p.tariff) y :=
  ((h.law .metric).cost u.1 (show Price q _ from fun c => (k c).price)).mono
    (by linarith only [p.tariff_fit])

theorem inner_load [Factory] (u : p.Boarded y) (k : Price q y) :
    p.Load (q-p.tariff) y := by
  intro c
  refine Heavy.of_price h.toDressed ((h.yPacked u.1).wax c) ?_
  have d : p.surcharge c ≤ p.freight := by
    have r : 2*p.speedLog c ≤ p.freight := by xpay p.t.y.pos [h.speed_range c]
    linarith only [r, h.boost_pair c]
  exact (((h.law .metric).priced u.1 k) c).mono (by linarith only [d, p.tariff_fit])

theorem carriage_zero (f a) : p.carriage f a 0 = p.takeOne f a := by
  have z := h.Lsub h.ax.zero h.ax.zero
  rw [sub_self, sub_self] at z
  rw [carriage, z, add_zero, codeY, (h.law .metric).zero]; rfl

theorem carriageY (f a y z) :
    (p.carriage f a y - p.carriage f a z).Y = p.codeY (y-z) :=
  (h.ysub y z).symm

theorem carriageS (u : p.Boarded y) (v : p.Boarded z) (f a) :
    (p.carriage f a y - p.carriage f a z).S = p.codeF (p.L (y-z)) := by
  rw [h.Lsub u.1 v.1, ← add_sub_add_left_eq_sub (p.L y) (p.L z) f]
  exact (h.law _).sub.symm

theorem hard_residual (k : p.AxHard f) (u : p.Boarded y) : p.AxHard (f + p.L y) :=
  h.ax.add k (h.ax.lin u.1)

variable (k : p.AxHard f) (l : p.Launched a)
include k l

variable [ElemTheory]

theorem well (u : p.Boarded y) : (p.carriage f a y).Well where
  toDressed := h.toDressed
  y := (h.yPacked u.1).discWax
  trim := u.2
  s := (h.fPacked (h.hard_residual k u)).discWax
  seed := l.kindle h.toOK
  mute {c} e := by change p.kindle c a = 0; rw [kindle, e]
  idle o b := h.motion_kindle o b a

theorem direct : (p.takeOne f a).Direct where
  toWell := by rw [← h.carriage_zero]; exact h.well k l h.board_zero
  start := rfl

theorem match_carriage (k' : p.AxHard g) (u : p.Boarded y) (v : p.Boarded z)
    (w : Pict.Pair f g) (w' : Pict.Pair y z) :
    (p.carriage f a y).Matched (p.carriage g a z) where
  toWell := h.well k l u
  met := ((h.law _).pair u.1 v.1).mpr w'
  src := ((h.law _).pair (h.hard_residual k u) (h.hard_residual k' v)).mpr
    (w.add (h.Lpair u.1 v.1 w'))
  ans := h.answer_kindle a

variable [Factory] [ArcTheory] [IntegrationTheory] [GenericTheory] [ClockTheory]

theorem homogeneous (u : p.Boarded y) (v : p.Boarded z) :
    (p.carriage f a y - p.carriage f a z).Closed where
  toWell := (h.well k l u).sub (h.well k l v)
  quiet := sub_self _
  live c := by
    have d := h.board_sub u v
    rw [h.carriageY, h.carriageS u v]
    exact h.wired d.1 (d.2 c)
  matte c := by
    have d := h.board_sub u v
    rw [h.carriageY, h.carriageS u v]
    exact h.wired_matte d.1 (d.2 c)

theorem bid (e : p.Trip f a y y) : (p.carriage f a y).Bid f a where
  launch := l
  toWell := h.well k l e.1
  steady := e.2.2
  direct := h.direct k l
  diff := by rw [← h.carriage_zero]; exact h.homogeneous k l e.1 h.board_zero
  bounded := (h.yPacked e.1.1).bounded

variable [FilterTheory] [TransferTheory] [Axis.Booster] [SW.Theory]

theorem gain (u : p.Boarded y) (v : p.Boarded z) (w : p.Load q (y-z)) (c) :
    p.Heavy c (q+p.legGain)
      ((p.carriage f a y).out c - (p.carriage f a z).out c) := by
  rw [← Pi.sub_apply, ← (h.well k l u).out_sub (h.well k l v)]
  exact ((h.homogeneous k l u v).gain (by rw [h.carriageY]; exact w c)).mono
    (by rw [add_comm]; exact add_le_add_left (p.advance_range c).1 _)

omit [Axis.Booster] [ClockTheory] in
theorem initial : ∃ q, Price q (p.carriage f a 0).out := by
  obtain ⟨r, u⟩ := l.bounded
  obtain ⟨t, v⟩ := (h.fPacked k).bounded
  rw [h.carriage_zero]
  refine ⟨min r t, fun c => ?_⟩
  exact ((h.direct k l).value (price_kindle (u.mono (min_le_left r t)))
    ((v c).mono ((sub_le_self _ (h.boost_pair c).1).trans (min_le_right ..)))).price

theorem bounded_out (u : p.Boarded y) : ∃ q, Price q (p.carriage f a y).out := by
  obtain ⟨t, v⟩ := u.1.bounded
  have w : p.Load (t-p.tariff) (y-0) := by rw [sub_zero]; exact h.inner_load u v
  have e : Price (t-p.tariff+p.legGain) ((p.carriage f a y).out - (p.carriage f a 0).out) :=
    fun c => (h.gain k l u h.board_zero w c).price
  obtain ⟨r, g⟩ := h.initial k l
  have x := (e.mono (min_le_left ..)).add (g.mono (min_le_right ..))
  rw [sub_add_cancel] at x
  exact ⟨_, x⟩

theorem step (u : p.Boarded y) : ∃ z, p.Boarded z ∧ p.Trip f a y z := by
  have w := h.well k l u
  obtain ⟨z, v, e⟩ := h.encode
    (w.outDisc.pack h.toOK w.trim_out (h.bounded_out k l u))
  have d : p.Boarded z := ⟨v, fun c => by rw [e]; exact w.trim_out c⟩
  exact ⟨z, d, u, d, e.symm⟩

theorem contraction : Primer.Gain p.Boarded (p.Trip f a) p.Load p.legGain p.tariff where
  zero := h.board_zero
  sub := h.board_sub
  bounded u := u.1.bounded
  closed {x y} u v := h.board_limit fun r =>
    let ⟨n, d⟩ := (v r).exists
    ⟨x n, u n, d.sub_symm⟩
  out := h.out_load
  inner := h.inner_load
  step := h.step k l
  pos := p.legGain_pos
  gain e g w c := by
    rw [h.ysub, ← e.2.2, ← g.2.2]
    exact h.gain k l e.1 g.1 w c

theorem solve : ∃ y, p.Trip f a y y :=
  let ⟨y, _, e⟩ := (h.contraction k l).exists_fix
  ⟨y, e⟩

theorem pair_fix (k' : p.AxHard g) (e : p.Trip f a y y) (e' : p.Trip g a z z)
    (w : Pict.Pair f g) :
    Pict.Pair y z ∧ p.SealPair (p.carriage f a y).imprint (p.carriage g a z).imprint := by
  have d : Pict.Pair y z := by
    refine (h.contraction k l).fix_pair (h.contraction k' l) ?_ e.1 e'.1 e e'
    intro x y m n r s v
    refine ((h.law .metric).pair r.2.1.1 s.2.1.1).mp ?_
    change p.Pair (p.codeY m) (p.codeY n)
    rw [← r.2.2, ← s.2.2]
    exact (h.match_carriage k l k' r.1 s.1 w v).out
  exact ⟨d, (h.match_carriage k l k' e.1 e'.1 w d).imprint⟩

theorem sale (e : p.Trip f a y y) : p.Sale f a y (p.carriage f a y).imprint :=
  let d := h.bid k l e
  { hard := e.1.1
    sealed := d.sealed (h.fPacked k).bounded
    quiet := d.quiet
    due_lifts := d.due_lifts
    pure := d.pure
    mixed := d.mixed
    aligned := d.aligned
    receipt := d.receipt
    price := by
      intro q v u
      obtain ⟨x, z⟩ := d.price ((h.law _).priced k v) (u.mono (sub_le_self q p.tariff_fit.2))
      exact ⟨((h.law .metric).cost e.1.1 x).mono (by linarith only [p.tariff_fit]),
        z.mono (by linarith only [p.tariff_fit])⟩ }

omit [ClockTheory] [Axis.Booster] in
theorem valid_fix (e : p.Trip f a y y) :
    p.Booked (f + p.L y) (p.carriage f a y).imprint :=
  ⟨h.hard_residual k e.1, (h.well k l e.1).accounted e.2.2⟩

omit k l in
theorem exists_ax : ∃ x : p.Ax, x.Good := by
  choose! op eq using fun (f : Braid) (a : p.Launch) k l => h.solve (f := f) (a := a) k l
  exact ⟨⟨op, fun f a => (p.carriage f a (op f a)).imprint, p.Booked⟩,
    fun k l => h.sale k l (eq _ _ k l),
    fun k k' l => h.pair_fix k l k' (eq _ _ k l) (eq _ _ k' l),
    fun k l => h.valid_fix k l (eq _ _ k l), h.booked_zero,
    fun u v => h.booked_add u v, h.cover, h.locate⟩

end RunDesk
end SetUp

end

/-!
# Wave: Clock kicks, physically

Rebound maps hard clock fields to hard clock fields by acting at
each Fourier mode. For this we verify a size estimate (so in
particular the liftability requires no hypothesis at cutoff),
mode-width and symmetry conditions. In fact the width test is just
the dynamic demodulation used to define hard clocks; the gain
estimate in the fixed point can work entirely within that class.
-/

section

open ZoomCalc T.Glide E.Place
open scoped Matrix

namespace SetUp.FM

open Axis Pane Rotate
open scoped ComplexConjugate

section
variable [Zoom]

/-! ## Gluing lifts at cutoff -/

namespace Muted

variable {A R : Type} [Reps A R] {S : Set A} {m : A → KM}

variable {d : ℝ}

theorem graph {f : A → K} (l : LiftsOn m S)
    (h : LiftsOn f {a ∈ S | m a ≠ 0})
    (off : ∀ a ∈ S, m a = 0 → f a = 0)
    (soft : ∀ a ∈ S, ∀ r, Price r (m a) → Price (r-d) (f a))
    {g : A × K → K} (z : LiftsOn g (S ×ˢ Set.univ)) :
    DetectOn (S ×ˢ Set.univ) (fun t => f t.1 < g t) := by
  have b : LiftsOn (fun t : A × K => m t.1) (S ×ˢ Set.univ) :=
    l.comp LiftsOn.id.fst fun _ e => e.1
  have c := (DetectOn.ne b (.const 0)).and_then
    (DetectOn.lt (h.comp LiftsOn.id.fst fun _ e => ⟨e.1.1, e.2⟩) (z.mono fun _ e => e.1))
  refine (c.or (DetectOn.exists_countable fun n : ℕ =>
    (DetectOn.high b (n+1+d)).and (DetectOn.lt (.const (mon n)) z))).congr ?_
  intro t ht
  constructor
  · rintro (e|⟨n, i, a⟩)
    · exact e.2
    · have s := soft _ ht.1 _ i.price
      rw [add_sub_cancel_right] at s
      exact (le_abs_self _).trans_lt (((s.high (lt_add_one _)).abs_lt_mon).trans a)
  · intro e
    by_cases k : m t.1 = 0
    · right
      rw [off _ ht.1 k] at e
      obtain ⟨r, w⟩ := exists_mon_lt e
      obtain ⟨n, u⟩ := exists_nat_gt r
      exact ⟨n, k.symm ▸ High.zero, (mon_strictAnti u).trans w⟩
    exact Or.inl ⟨k, e⟩

theorem scalar {f : A → K} (l : LiftsOn m S)
    (h : LiftsOn f {a ∈ S | m a ≠ 0})
    (off : ∀ a ∈ S, m a = 0 → f a = 0)
    (soft : ∀ a ∈ S, ∀ r, Price r (m a) → Price (r-d) (f a)) :
    LiftsOn f S := by
  refine liftsOn_iff_graph.mpr ⟨?_, graph l h off soft LiftsOn.id.snd⟩
  exact (graph l h.neg (fun a e k => neg_eq_zero.mpr (off a e k))
    (fun a e r k => (soft a e r k).neg) LiftsOn.id.snd.neg).congr fun _ _ => neg_lt_neg_iff

theorem lift {f : A → KM} (l : LiftsOn m S)
    (h : LiftsOn f {a ∈ S | m a ≠ 0})
    (off : ∀ a ∈ S, m a = 0 → f a = 0)
    (soft : ∀ a ∈ S, ∀ r, Price r (m a) → Price (r-d) (f a)) :
    LiftsOn f S :=
  .of_coord (.pi fun i => scalar l (h.coord.apply i)
    (fun a e k => by rw [off a e k, map_zero]; rfl)
    (fun a e r k => Cart.price_coord.mpr (soft a e r k) i))

end Muted

/-! ## Physical kick -/

variable [Request] [Design] [Forecast] (p : SetUp)

def film (m : Signals) : Signals :=
  fun k z => rebound p k z.2 (m k z)

def recoil (f : Braid) : Braid :=
  play (film p (audio f))

theorem film_sub (m n) : film p (m-n) = film p m - film p n :=
  funext fun k => funext fun z => (linear p k z.2).map_sub ..

theorem recoil_sub (f g) : recoil p (f-g) = recoil p f - recoil p g := by
  funext t x
  rw [recoil, audio_sub, film_sub, play, Clock.paint_sub]
  rfl

theorem recoil_add (f g) : recoil p (f+g) = recoil p f + recoil p g :=
  sub_eq_iff_eq_add.mp (by rw [← recoil_sub, add_sub_cancel_right])

variable {p} {m : Signals} {k : Carrier}

theorem mute {z} (e : m k z = 0) : film p m k z = 0 := by
  rw [film, e, (linear ..).map_zero]

theorem active (l : Sent p m) (t : CartInt k) {z} (e : m k z ≠ 0) :
    Valid p k ∧ z.2 ∈ area p :=
  ⟨not_not.mp fun u => e (congrFun (l.off k t u) _), (l.heard t).support e⟩

variable [Factory] [PouchTheory] [ArcTheory] [TransferTheory] [FilterTheory] [Booster]
variable {a : Glass} {z : K4}

theorem Garden.weight_ping (s : Garden p a z) (v : Valid p k)
    {r} {f : MF} (l : Lifts f) (d : Price r f) :
    let w := radio p a k z
    w.Weight w.S (r-100*p.t.f) (ping p k f) := by
  intro w
  have a := s.window v
  exact Booster.bound a.good (Set.Subset.refl _) a.good.closed (s.answers v f) l
    (Booster.price_F a.good a.bounds (Set.Subset.refl _) (by
      rw [sub_add_cancel]
      exact fun _ _ => d _))

variable (h : p.OK)
include h

theorem price_rebound (v : Valid p k) {x} (hx : x ∈ area p)
    {r} {f : KM} (d : Price r f) :
    Price (r-200*p.t.f) (rebound p k x f) := by
  obtain ⟨_, _, s, rfl⟩ := cover h hx
  have a := s.window v
  rw [show r-200*p.t.f = r-100*p.t.f-100*p.t.f by ring]
  exact Booster.weight_out a.good a.bounds (Set.Subset.refl _)
    (s.weight_ping v (.const f) (fun _ => d)) _ a.center

theorem spin_price (l : Sent p m) (t : CartInt k)
    {r z} (d : Price r (m k z)) :
    Price (r-200*p.t.f) (film p m k z) := by
  by_cases e : m k z = 0
  · rw [mute e]; exact Price.zero
  obtain ⟨v, x⟩ := active l t e
  exact price_rebound h v x d

theorem film_lifts [D.Geo.Locate] (l : Sent p m) :
    Clock.LiftsSeq (film p m) :=
  Muted.lift l.lifts
    (lifts_rebound h LiftsOn.id.fst LiftsOn.id.snd.snd
      (l.lifts.mono fun _ e => e.1)
      (fun _ e => (active l e.1 e.2).1)
      (fun _ e => (active l e.1 e.2).2))
    (fun _ _ => mute) (fun _ t _ => spin_price h l t)

variable [ElemTheory] [D.Geo.Locate]

theorem film_sent (l : Sent p m) : Sent p (film p m) where
  lifts := film_lifts h l
  off _ t e := funext fun z => mute (congrFun (l.off _ t e) z)
  clear {k} v :=
    let c := l.clear v
    { symm _ := symm ..
      support e := c.support fun n => e (mute n)
      beat e b x := congrArg (rebound p k x) (c.beat e b x)
      fixed t u z r x := congrArg (rebound p k x) (c.fixed t u z r x)
      hol e := (hol_rebound h v e (c.hol e)).congr fun _ _ => (linear ..).map_smul ..
      turn a b x := by
        have w : a.turn.mat (m k (still a+b, x)) = m k (b, a.turn.pos x) := by
          rw [c.turn, Iso.mat_unmat]
        by_cases d : m k (still a+b, x) = 0
        · rw [d, Iso.mat_zero] at w
          rw [mute d, mute w.symm]; simp [Iso.unmat]
        unfold film
        rw [← w, push h (c.support d), Iso.unmat_mat] }

variable [ClockTheory] [FourierTheory] {f g : Braid}

theorem recoil_hard (c : p.ClockHard f) : p.ClockHard (recoil p f) := by
  obtain ⟨r, b⟩ := c.bounded
  exact (film_sent h (sent c)).hard fun k v z =>
    spin_price h (sent c) v.int (paid c b k z.1 z.2)

theorem audio_recoil (c : p.ClockHard f) (v : CartInt k) :
    audio (recoil p f) k = film p (audio f) k :=
  (film_sent h (sent c)).audio_play v

theorem hear_recoil (c : p.ClockHard f) (v : Valid p k) (a) :
    hear (recoil p f) k a = ping p k (hear f k a) :=
  funext fun x => congrFun (audio_recoil h c v.int) (a, x)

theorem recoil_pair (c : p.ClockHard f) (d : p.ClockHard g)
    (e : Pict.Pair f g) : Pict.Pair (recoil p f) (recoil p g) := by
  refine pair_of (recoil_hard h c).toTone (recoil_hard h d).toTone ?_
  intro k t z i j
  rw [audio_recoil h c t, audio_recoil h d t.neg, film, film,
    real (stereoPair e _ t z)]
  by_cases u : audio g (-k) z = 0
  · rw [u, (linear ..).map_zero, (linear ..).map_zero]
  rw [even h (support d u)]

end

/-! ## The solve -/

variable [Zoom]

variable [Request] [Design] [Forecast] (p : SetUp)

/-- The sector infrastructure needed for the solve. -/
structure Desk : Prop extends p.OK where
  course : p.Sector p.ClockHard
  sub {f g} : p.ClockHard f → p.ClockHard g → p.L (f-g) = p.L f - p.L g
  pair {f g} : p.ClockHard f → p.ClockHard g → Pict.Pair f g → Pict.Pair (p.L f) (p.L g)

/-- Solving simultaneously at all valid modes, sky slots and windows. -/
structure Station where
  g : Glass
  k : Carrier
  z : K4
  a : Sky
  mode : Valid p k
  patch : Garden p g z

variable {p} in
abbrev Station.w (s : Station p) := radio p s.g s.k s.z

variable {p} in
abbrev Station.read (s : Station p) (f) := hear f s.k s.a

structure Live (y : Braid) : Prop where
  hard : p.ClockHard y
  sliced (s : Station p) : s.w.Sliced (s.read y)

def Power (q : ℝ) (y : Braid) : Prop :=
  ∀ s : Station p, s.w.Weight s.w.S q (s.read y)

abbrev tax : ℝ := 101*p.t.f
abbrev rise : ℝ := 10^5 * fee p

def drive (y : Braid) := y + recoil p (p.L y)

def step (f y z : Braid) : Prop :=
  Live p y ∧ z = drive p y + recoil p f

def Silent (f : Braid) : Prop := p.ClockHard f ∧ recoil p f = 0

variable {p} {f g y z : Braid} {q r : ℝ}

theorem Power.add (a : Power p q y) (b : Power p q z) : Power p q (y+z) := by
  intro s
  rw [Station.read, hear_add]
  exact (a s).add (b s)

theorem Power.mono (a : Power p q y) (e : r ≤ q) : Power p r y :=
  fun s => (a s).mono e

namespace Desk

variable (h : Desk p)
include h

theorem zero : Live p 0 where
  hard := h.course.zero
  sliced s := by rw [Station.read, hear_zero]; exact .zero

theorem diff (a : Live p y) (b : Live p z) : Live p (y-z) where
  hard := h.course.sub a.hard b.hard
  sliced s := by rw [Station.read, hear_sub]; exact (a.sliced s).sub (b.sliced s)

theorem add (a : Live p y) (b : Live p z) : Live p (y+z) := by
  simpa using h.diff a (h.diff h.zero b)

theorem silent_add (c : Silent p f) (d : Silent p g) : Silent p (f+g) :=
  ⟨h.course.add c.1 d.1, by rw [recoil_add, c.2, d.2, add_zero]⟩

theorem silent_zero : Silent p 0 :=
  ⟨h.course.zero, by simpa using recoil_sub p 0 0⟩

theorem valid (c : p.ClockHard f) (a : step p f y y) : Silent p (f + p.L y) := by
  refine ⟨h.course.add c (h.course.lin a.1.hard), ?_⟩
  rw [recoil_add, add_comm]
  exact add_left_cancel (((add_assoc ..).symm.trans a.2.symm).trans (add_zero y).symm)

variable [Factory] [ArcTheory] [TransferTheory] [FilterTheory] [ClockTheory] [Booster]

omit h in
theorem inner (a : p.ClockHard y) (d : Price q y) : Power p (q - tax p) y := by
  intro s
  have w := s.patch.window s.mode
  have b := (paid a d s.k s.a).mono
    (show q - tax p + 100*p.t.f ≤ q from by
      have l : 0 ≤ p.t.f := by xpay p.t.y.pos []
      unfold tax; linarith only [l])
  exact Booster.weight_in w.good w.bounds (Set.Subset.refl _) (fun _ _ => b _)

theorem closed (a : ∀ r, ∃ z, Live p z ∧ Price r (y-z)) : Live p y := by
  have b : p.ClockHard y := h.course.closed fun r =>
    let ⟨z, l, d⟩ := a r
    ⟨z, l.hard, d⟩
  refine ⟨b, fun s x hx => slice_limit fun r => ?_⟩
  obtain ⟨z, l, d⟩ := a (r + tax p)
  have u := (inner (h.course.sub b l.hard) d s).main x hx
  rw [add_sub_cancel_right, Station.read, hear_sub, s.w.lin_Y.map_sub] at u
  exact ⟨_, l.sliced s x hx, u⟩

variable [FourierTheory]

theorem outer (a : p.ClockHard y) (d : Power p q y) : Price (q - tax p) y := by
  intro j x
  rw [show q - tax p = q - 100*p.t.f - p.t.f by unfold tax; ring]
  refine cost a (fun k v b => ?_) j
  by_cases e : audio y k (b, x) = 0
  · rw [hear, e]; exact Price.zero
  obtain ⟨g, z, s, rfl⟩ := cover h.toOK (support a e)
  have w := s.window v
  exact Booster.weight_out w.good w.bounds (Set.Subset.refl _)
    (d ⟨g, k, z, b, v, s⟩) z w.center

variable [PouchTheory] [D.Geo.Locate] [ElemTheory]

theorem live_recoil (a : p.ClockHard f) : Live p (recoil p f) where
  hard := recoil_hard h.toOK a
  sliced s := by
    rw [Station.read, hear_recoil h.toOK a s.mode]
    exact Booster.sliced (s.patch.window s.mode).good (s.patch.answers s.mode _)

theorem direct (a : p.ClockHard f) (d : Price q f) :
    Power p (q-100*p.t.f) (recoil p f) := by
  intro s
  rw [Station.read, hear_recoil h.toOK a s.mode]
  exact s.patch.weight_ping s.mode (uniform (h.course.width a) _ _).lifts (paid a d _ _)

theorem live_drive (a : Live p y) : Live p (drive p y) :=
  h.add a (h.live_recoil (h.course.lin a.hard))

theorem gain (a : Live p y) (d : Power p q y) :
    Power p (q + rise p) (drive p y) := by
  intro s
  have b := h.course.width a.hard
  rw [Station.read, drive, hear_add, hear_recoil h.toOK (h.course.lin a.hard) s.mode, hear_L b]
  have w := s.patch.window s.mode
  have c := clear a.hard s.mode.int
  have m := (Booster.calibrate w.good h.safety w.fits (Set.Subset.refl _) w.good.wide
    (uniform b s.k s.a) (fun _ => c.symm _) (soft w.good (s.patch.demod c s.a))
    (a.sliced s) (d s)).1
  have e : ¬ (radio p s.g s.k s.z).secular = true := Bool.false_ne_true
  refine ⟨fun z hz => ?_, fun sec => (e sec).elim⟩
  have t := m z hz
  rw [ite_eq_right e, add_zero, Pi.sub_apply, Window.rest, ite_eq_right e] at t
  rw [s.w.lin_Y.map_add, Pi.add_apply,
    (s.patch.intercept s.mode hz).2.2, ← sub_eq_add_neg]
  exact t.sub_symm

variable (c : p.ClockHard f)
include c

theorem contraction : Primer.Gain (Live p) (step p f) (Power p) (rise p) (tax p) where
  zero := h.zero
  sub := h.diff
  bounded a := a.hard.bounded
  closed m k := h.closed fun r =>
    let ⟨n, v⟩ := (k r).exists
    ⟨_, m n, v.sub_symm⟩
  out a := h.outer a.hard
  inner a := inner a.hard
  step a := ⟨_, h.add (h.live_drive a) (h.live_recoil c), a, rfl⟩
  pos := mul_pos (by norm_num) (fee_pos p)
  gain a b d := by
    rw [a.2, b.2, add_sub_add_right_eq_sub, drive, drive,
      add_sub_add_comm, ← recoil_sub, ← h.sub a.1.hard b.1.hard]
    exact h.gain (h.diff a.1 b.1) d

theorem paired (d : p.ClockHard g) (e : Pict.Pair f g)
    {m n} (a : step p f y m) (b : step p g z n) (w : Pict.Pair y z) :
    Pict.Pair m n := by
  rw [a.2, b.2]
  have u := h.course.lin a.1.hard
  have v := h.course.lin b.1.hard
  exact (w.add (recoil_pair h.toOK u v (h.pair a.1.hard b.1.hard w))).add
    (recoil_pair h.toOK c d e)

theorem priced (a : step p f y y) (d : Price q f) : Price (q-p.tariff) y := by
  let r := q-100*p.t.f
  obtain ⟨b, k⟩ := a.1.hard.bounded
  have v : Power p r y := by
    apply Primer.climb (P := (Power p · y)) (h.contraction c).pos
    · exact ⟨_, inner a.1.hard k⟩
    · intro u v w t g
      rw [a.2]
      exact ((h.gain a.1 w).mono t).add ((h.direct c d).mono g)
  exact (h.outer a.1.hard v).mono (by
    have t : 100*p.t.f + tax p ≤ p.tariff := by xpay p.t.y.pos []
    unfold r; linarith only [t])

omit c

theorem tests (a : Silent p f) (s : Station p) {x} (hx : x ∈ s.w.S) :
    s.w.tested (s.read f) x = 0 := by
  have n := hear_recoil h.toOK a.1 s.mode s.a
  rw [a.2, hear_zero] at n
  exact Booster.tested_zero (seed := 0) (s.patch.window s.mode).good
    (s.patch.answers s.mode _) .zero (uniform (h.course.width a.1) _ _).lifts
    (n.trans (zero_add _).symm) hx ⟨rfl, by rw [s.w.lin_rest.map_zero]; rfl,
      fun e => by contradiction, fun e => by contradiction⟩

theorem recover [RawTheory] (a : Silent p f)
    (d : p.Div (q+100*p.b.tax) f) : p.ROI (q+p.b.tax) f := by
  intro j x hx
  have e : q+p.b.tax ≤ (q+100*p.b.tax - 100*p.t.f) - p.t.f := by
    have v : 101*p.t.f ≤ 99*p.b.tax := by xpay p.t.y.pos []
    linarith only [v]
  refine (cost a.1 (fun k v b => ?_) j).mono e
  by_cases n : audio f k (b, x) = 0
  · rw [hear, n]; exact Price.zero
  obtain ⟨g, z, s, rfl⟩ := cover h.toOK (support a.1 n)
  have w := h.course.width a.1
  have c := clear a.1 v.int
  obtain ⟨r, m⟩ := a.1.bounded
  refine (s.window v).recover hx (uniform w k b) (fun _ => c.symm _)
    ⟨r, paid a.1 m k b⟩ ?_ (hear_div w d k b) (s.demod c b)
  intro u hu _
  have t : (radio p g k z).tested (hear f k b) u = 0 :=
    h.tests a ⟨g, k, z, b, v, s⟩ hu
  rw [t]; exact Price.zero

theorem exists_radio [RawTheory] : ∃ r : p.Radio, r.Good := by
  choose! op live eq using fun f (c : p.ClockHard f) => (h.contraction c).exists_fix
  exact ⟨⟨op, Silent p⟩, fun c => (live _ c).hard, fun c => h.priced c (eq _ c),
    fun c d w => (h.contraction c).fix_pair (h.contraction d) (h.paired c d w)
      (live _ c) (live _ d) (eq _ c) (eq _ d),
    fun c => h.valid c (eq _ c), h.silent_zero, h.silent_add, h.recover⟩

end Desk

end SetUp.FM

end

/-!
# Sector wiring
-/

open ZoomCalc T.Glide E.Place

namespace SetUp

variable [Zoom] [Request] [Design] [Forecast] {p : SetUp} {f g : Braid}

theorem L_subtraction [RawTheory]
    (u : Pict.Width p.t.F75 f) (v : Pict.Width p.t.F75 g) :
    p.L (f-g) = p.L f - p.L g :=
  funext fun k => (u.freeze k).L_sub (v.freeze k) ..

theorem Mic.neat (u : p.AxHard f) {c} (m : p.Mic c) (x) :
    (m.voice f x).IsSymm :=
  Matrix.ext fun i j =>
    congrArg (fun g : K → KC => fourierCoeffZ g (p.S.ax c))
      (funext fun _ => (u.symm _ _).apply i j)

variable [RawTheory]

theorem OK.radioDesk (h : p.OK) (b : p.Library) : FM.Desk p where
  toOK := h
  course := b.clock
  sub x y := L_subtraction (b.clock.width x) (b.clock.width y)
  pair x y := h.L_pair (b.clock.width x) (b.clock.width y) x.bounded y.bounded

theorem OK.runDesk [Pane.Factory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [ClockTheory] [FourierTheory] (h : p.OK) (b : p.Library) :
    p.RunDesk where
  toLibrary := b
  toDressed := h.dressed
  Lsub x y := L_subtraction (b.ax.width x) (b.ax.width y)
  Lpair x y := h.L_pair (b.ax.width x) (b.ax.width y) x.bounded y.bounded
  joint x := orbit_width_joint (b.ax.width x) _
  fixedReg x _ _ := orbit_width (b.ax.width x) ..
  neat x _ m := m.neat x
  limited x _ _ :=
    let ⟨q, d⟩ := x.bounded
    ⟨q, fun _ => orbit_price_at x.lifts (fun _ => d _ _) _ _ _ _⟩
  voiceL x _ _ := orbit_L (b.ax.width x) (b.ax.lin x).lifts ..
  divPrice x d _ _ _ hx := orbit_div (b.ax.width x) (fun _ => d _ _ hx) _ _ _ _

end SetUp

variable [Request] [Design] [Forecast] [Block]
    [CodecTheory] [RawTheory] [ClockTheory] [Axis.Booster] [Pane.Factory]
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [FourierTheory]

theorem providesBroadcast [PouchTheory] [D.Geo.Locate] : Broadcast where
  run h := (h.radioDesk (CodecTheory.book h)).exists_radio

theorem providesRoll [Broadcast] [SW.Theory] [IntegrationTheory] [GenericTheory] :
    Roll where
  run h := ⟨(h.runDesk (CodecTheory.book h)).exists_ax, Broadcast.run h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Fan.providesBroadcast
  SmoothBranching.ADS.Ext.D.F.Fan.providesRoll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
