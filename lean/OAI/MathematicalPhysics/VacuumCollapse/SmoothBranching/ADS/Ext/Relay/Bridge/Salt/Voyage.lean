module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt.Sketch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt.Oar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Crossing and cruising

We use a portrait to pay for initial mock ignition and
renewal; and to obtain orbit visas, siting and blur stability.
We organize this part by pose, not by lamp mechanism
(the `Convoy` certificate etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Plate (atTime_self atTime)

/-!
## A budget near the bridge

Two facts from year arithmetic about prices on the bridge (and
its mates); a little more than we need.

* Clearance of the whole collar. Sites in this range are an
  inner region for purposes of through-reach at the short-chord end.
* Charters of width even substantially larger than deep costs.
  For example in a pair of years, we can move some of our broad
  scores of the *next* year with the first year's budget.
-/

section

open ZoomCalc Set Silo

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom]

structure Soundings (b : Brochure) (dw : ℝ) : Prop where
  d : b.hall.d ∈ Ioc 0 1e-100
  h : b.hall.h < 0.06
  s : b.hall.s ∈ Ioc 0 1e-100
  water {x} : b.hall.R x ∈ Icc 0.01 1 →
    b.hall.floor x ≤ 0 ∧ 4 * Gulf.collar b ≤ b.hall.level x
  lip : b.slip.dial.a ≤ Gulf.collar b
  deep : b.slip.dial.Hdiam ≤ Gulf.collar b
  fund : fare b.slip dw ≤ b.slip.x
  dawn : b.slip.age = 0 → dw = 1 → fare b.slip dw ≤ b.slip.x / b.slip.page.v 244.25

theorem Soundings.sites {b : Brochure} {dw} (h : Soundings b dw)
    {x} (hx : b.hall.R x ∈ Icc 0.01 1)
    {j : ℤ} (hj : j ≠ 3) (d) : Gulf.Sites b j x d := by
  have i := (h.water hx).2
  have q : 0 ≤ Gulf.collar b := (pow_nonneg h.d.1.le _)
  exact {
    lower := by karith [i, q, h.lip]
    floor := (h.water hx).1
    deep := fun _ => by karith [i, q, h.deep]
    pocket := (hj · |>.elim)
    high := fun _ => i
  }

section
variable {a : Slip} {dw : ℝ}

omit [Block] in
/-- Even the old-year budget suffices to cover the deep term. -/
private theorem past (h : a.Tailored) :
    1e51 * a.fee.deep < a.old := by
  eprice [h.deep_finer, h.finer_old, h.old_pos]

private theorem base (ha : a.Patterns dw) :
    dw * s 790 < a.x :=
  ha.x_base.trans_le (by eprice [a.pos])

private theorem today (h : a.Tailored) (ha : a.Patterns dw) (hd : 0 ≤ dw) :
    fare a dw ≤ a.x := by
  have i : a.old < a.x := h.rate.symm ▸ (by eprice [h.old_pos])
  unfold fare
  eprice [past h, base ha, i, hd]

private theorem morning (ha : a.Patterns dw) (e : a.age = 0) (d : dw = 1) :
    fare a dw ≤ a.x / a.page.v 244.25 := by
  subst dw
  refine le_trans ?_ (ha.x_base.le.trans ?_)
  · unfold fare
    eprice [ha.deep_mild (by rw [e]; decide)]
  eprice [a.pos]

private theorem next_year (ha : a.Patterns dw) (hd : 0 ≤ dw)
    {b : Slip} (h : b.Tailored) (hb : a.SendsTo b) :
    fare b dw ≤ a.x := by
  have i := past h
  rw [hb.old] at i
  unfold fare
  eprice [base ha, i, hd]

/-- Room at the lip, from separating prices. -/
private theorem room (ha : a.Patterns dw) (h : a.Tailored) (hd : 0 ≤ dw)
    {k : K} (hp : 0 < k) (fee : ExactPrice dw k) :
    a.dial.a ≤ k ^ s 630 ∧ a.dial.Hdiam ≤ k ^ s 630 := by
  have hi {v : ℝ} {x : K} (hx : ExactPrice v x) (e : ↑(s 630) * dw < v) :
      x ≤ k ^ s 630 :=
    (le_abs_self _).trans ((((hx.price.high e).abs_lt
      (fee.pow (s 630)).low).le.trans (abs_of_pos (pow_pos hp _)).le))
  refine ⟨hi a.dial_a ?_, hi a.H_price ?_⟩
  · rw [a.prices_a]
    eprice [base ha, hd]
  have hh : a.Sequence := ⟨h.page, h.old_pos, h.rate⟩
  have hk : a.x / a.page.v 245 ≤ a.dialPrices.Δ := by
    rw [a.prices_room]
    refine div_le_div_of_nonneg_left a.pos.le (by eprice [])
      (le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr (h.page.le 245)))
    eprice []
  eprice [hk, hh.room_pitch, a.pitch_W, ha.x_base, hd]

end

end

section

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]
  [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}

private theorem small (h : p.Depot) : p.hall.s ∈ Ioc 0 1e-100 := by
  rw [h.s_eq]
  refine ⟨season.pos _, le_trans (b := p.hall.d) ?_ h.d_small⟩
  rw [h.d_eq, ← season.one]
  apply season.anti
  unfold T.sVal T.hVal T.εVal
  eprice []

private theorem clearance (h : p.Depot)
    {x} (hx : p.hall.R x ∈ Icc 0.01 1) :
    p.hall.floor x ≤ 0 ∧ 4 * p.hall.d ^ s 630 ≤ p.hall.level x := by
  have nt : ¬ |p.hall.R x - 0.005| ≤ 1e-14 :=
    fun e => by karith [(abs_le.mp e).2, hx.1]
  refine ⟨max_le ?_ ?_, ?_⟩
  · have y := small h
    have z : 0 < p.hall.R x := lt_of_lt_of_le (by norm_num) hx.1
    have z' := (le_div_iff₀ y.1).mp z.le
    rw [zero_mul] at z'
    rw [abs_of_nonneg z']
    karith [(div_le_iff₀ y.1).mp hx.2, y.2]
  · by_contra! w
    exact nt (h.satellite_tiny (le_trans (by norm_num) w.le)).1
  · have z : 4 * p.hall.d ^ s 630 ≤ p.hall.d ^ s 603 := by
      rw [← h.pow_d, ← h.pow_d]
      exact season.absorb (by rw [← h.d_eq]; karith [h.d_small]) (by eprice [])
    refine z.trans ((le_mul_of_one_le_left (pow_nonneg h.d_pos.le _)
      (show 1 ≤ (2 : K) by norm_num)).trans ?_)
    exact le_of_not_ge (fun f => nt (h.main_tiny' f).1)

variable [Rider] [Margin] [Province.Trust] [Forecast.Ready]

theorem soundings (h : p.OK) {a : Stagebill} (e : a.OK p) :
    Soundings a.b Calendar.dw := by
  let := h.compact
  have run : Calendar.Run a.i :=
    Calendar.today.mono (by rcases e.index with hz | hz <;> rw [hz]; decide)
  have ha : a.b.slip.Patterns Calendar.dw :=
    e.edition.slip.symm ▸ Calendar.patterns h.main run
  have ht : a.b.slip.Tailored :=
    e.edition.slip.symm ▸ Calendar.tailored h.main run
  have rd := room ha ht Calendar.dw_nonneg h.depot.d_pos h.conditions.coins.d.exactPrice
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, today ht ha Calendar.dw_nonneg, morning ha⟩
  · rw [e.hall]; exact ⟨h.depot.d_pos, h.depot.d_small⟩
  · rw [e.hall]
    exact h.conditions.h_le_s.trans_lt ((small h.depot).2.trans_lt (by norm_num))
  · rw [e.hall]; exact small h.depot
  · unfold Gulf.collar
    rw [e.hall]; exact clearance h.depot
  · rw [Gulf.collar, e.hall]
    exact rd.1
  · rw [Gulf.collar, e.hall]
    exact rd.2

theorem fare_day (h : p.OK) {a : Ensemble} (e : a.OK p) (d) :
    fare (a.coupon.day d).slip Calendar.dw ≤ a.coupon.y.slip.x := by
  have i := (soundings h e.y).fund
  cases d
  · exact i
  change fare a.z.b.slip _ ≤ a.y.b.slip.x
  by_cases pair : a.pair
  · let := h.compact
    obtain ⟨v, w, _⟩ := e.pair pair
    rw [e.y.edition.slip, e.z.edition.slip, v, w]
    apply next_year (Calendar.patterns h.main Calendar.today) Calendar.dw_nonneg
    · exact Calendar.tailored h.main (Calendar.today.mono (by decide))
    exact Calendar.sendsTo Calendar.today
  rw [← e.solo (by simpa using pair)]; exact i

end
end

/-!
## Paying and keeping

Basic label arithmetic, billing and clearance tools.

* `Crew`: tracks are the indices in these layers.
* `Pilot`: site clearance to complement the depth portrait.
* The live region preserves valuation, up to retirement.

-/

section

open ZoomCalc Set Silo Zinc Jetty

def aboard (r : Role) := r = .bridge ∨ r = .mate

theorem all_aboard (i) : aboard (role i) := by
  unfold role
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem aboard.rank {r} (h : aboard r) : r.rank.val ∈ Icc 6 7 := by
  rcases h with rfl|rfl <;> exact ⟨by decide, by decide⟩

theorem rank_aboard {X : Token} (h : X.rank ∈ Icc 6 7) : aboard X.role := by
  change (X.role.rank.val:ℤ) ∈ Icc 6 7 at h
  generalize X.role = r at *
  rw [mem_Icc] at h
  unfold aboard
  revert h; cases r <;> decide

variable [Request] [Design] [Forecast] [PiecerAll]

def berth (i : Track) (e : Bool) := (col i, e)

structure Crew : Prop where
  ticket (i) : (idx i).Valid
  find {X : Token} : aboard X.role → X.Valid → ∃ i, X = idx i
  board (i e) : uses (role i) i.val (berth i e)
  mend {r x} : aboard r → adm r x → ∃ i e, r = role i ∧ x = berth i e

theorem Crew.unseat (h : Crew) {r} (hr : aboard r)
    {n} (hn : n ∈ (Piecer.piece r).slots) : ∃ i, r = role i ∧ n = i.val :=
  let ⟨i, e⟩ := h.find (X := ⟨r, n⟩) hr hn
  ⟨i, congrArg Token.role e, congrArg Token.index e⟩

theorem Crew.booking (h : Crew) {i x} (hx : uses (role i) i.val x) :
    ∃ e, x = berth i e := by
  obtain ⟨j, e, r, rfl⟩ := h.mend (all_aboard i) hx.1
  rw [r] at hx
  have q : i = j := Fin.ext (hx.2.symm.trans (h.board j e).2)
  exact ⟨e, by rw [q]⟩

end

section
open scoped ZoomCalc.KLinear PairLift
open ZoomCalc Set Silo Zinc Jetty

variable [Zoom]

def label (x y a b : K) :=
  min 30 (max (-70) (min (x/a) (y/b) - 50))

theorem score_high (x y a b : K) {g : K} (h : 200 ≤ g) :
    score (x/a) (y/b) g = label x y a b := by
  unfold score label
  klinear [h]

theorem le_label {x y a b u : K} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Ioc (-70) 30) :
    u ≤ label x y a b ↔ (50+u)*a ≤ x ∧ (50+u)*b ≤ y := by
  rw [← le_div_iff₀ ha, ← le_div_iff₀ hb, label]
  rw [le_min_iff, and_iff_right hu.2, le_max_iff, or_iff_right hu.1.not_ge,
    le_sub_iff_add_le, add_comm u, le_min_iff]

variable [Grain]

lemma pp (n : ℕ) : 0 < p ^ n := pow_pos p_pos n

lemma step (a b : ℕ) (hab : a < b := by decide) : p ^ b ≤ 1e-20 * p ^ a := by
  have h := K.real_strictMono.monotone (board.prev a b (by simpa using hab))
  rw [map_mul, map_pow, map_pow, ← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific] at h
  exact h

variable [Request] [Design] [Forecast] [Block] [Tube] [Peaks] [PiecerAll]

/-- Geographically well placed for the voyage. -/
structure Ashore (h : Hall K) (x : KV 4) : Prop where
  R : h.R x ∈ Icc 0.01 1
  cyl : 0.639 * p * AxK.srad x ≤ AxK.cylrad x
  u : 0.67 < Zinc.u x
  peak : Zinc.peak x = Peaks.peakK (AxK.sdir x 2)

/-- Unary layer criteria. -/
structure Pilot (b : Brochure) (dw : ℝ) : Prop extends Portrait b dw, Soundings b dw where
  land {i x} : post i b x → Ashore b.hall x.2
  side {i e v q} : Seat i b e v q → i ≠ 0 → 1 ≤ Wing.sign e * (pin i b e v q).2 3

/-- Loaded chair: both depths at level α with reserve δ.
This depends on labels, not location along the ruling. -/
def Load (i : Track) (b : Brochure) (v : K) (q : KV 4) (α δ : K) :=
  δ ≤ topD i b v q - (50 + α) * topE i b v q ∧
  δ ≤ botD i b v q - (50 + α) * botE i b v q

def ticket (i : Track) (b : Brochure) (v : K) (q : KV 4) :=
  label (topD i b v q) (botD i b v q) (topE i b v q) (botE i b v q)

namespace Pilot

variable {i : Track} {b : Brochure} {dw : ℝ} (pays : Pilot b dw) {e : Bool} {v : K} {q : KV 4}
include pays

lemma face (s : Seat i b e v q) (g : 200 ≤ gate i b e v q) :
    val i b (pin i b e v q) = ticket i b v q :=
  (pays.formula s).trans (score_high _ _ _ _ g)

lemma pay {α : K} (ha : α ∈ Ioc (-70) 30) :
    α ≤ ticket i b v q ↔ Load i b v q α 0 := by
  have r := pays.amounts i v q
  rw [Load, sub_nonneg, sub_nonneg]
  exact le_label r.1.1 r.2.1.1 ha

lemma scan (s : Seat i b e v q) : -69 ≤ val i b (pin i b e v q) := by
  rw [pays.formula s, score]
  apply le_min (by karith)
  apply le_trans _ (le_max_right ..)
  rw [le_sub_iff_add_le]
  exact le_min (le_min
    (le_trans (by karith) ((le_div_iff₀ (pays.amounts i v q).1.1).mpr s.top))
    (le_trans (by karith) ((le_div_iff₀ (pays.amounts i v q).2.1.1).mpr s.bot)))
    (by karith [s.g])

lemma unspent (s : Seat i b e v q) (h : ¬ Gone i b (pin i b e v q)) :
    200 ≤ gate i b e v q :=
  le_of_not_ge (fun z => h (pays.edge s (.inl z)))

lemma generous {x a α δ : K}
    (ha : a ∈ Ioc 0 (p ^ 100)) (hα : α ≤ 30)
    (hδ : δ ≤ b.hall.d ^ SmoothBranching.ADS.s 700) (hx : p ^ 40 ≤ x) :
    δ ≤ x - (50 + α)*a := by
  have e : δ ≤ p ^ 41 := hδ.trans
    ((pow_le_pow_left₀ pays.d.1.le pays.region.tiny.d_p _).trans
      (pow_le_pow_of_le_one p_pos.le (by karith [Bridge.p_small]) (by eprice [])))
  karith [hα * ha.1, ha.2, step 40 100, step 40 41, pp 40, e, hx]

lemma dear {α : K} (ha : α ∈ Ioc (-70) 30)
    (top : p ^ 40 ≤ topD i b v q) (bot : p ^ 40 ≤ botD i b v q) :
    α ≤ ticket i b v q := by
  have z := pow_nonneg pays.d.1.le (SmoothBranching.ADS.s 700)
  have r := pays.amounts i v q
  exact (pays.pay ha).mpr
    ⟨pays.generous r.1 ha.2 z top, pays.generous r.2.1 ha.2 z bot⟩

lemma gem (s : Gem b e v q) : 30 ≤ val 0 b (pin 0 b e v q) := by
  rw [pays.face s.1 s.2.1]
  have z : p ^ 40 ≤ p ^ 7 := by karith [step 7 40, pp 7]
  exact pays.dear ⟨by karith, le_rfl⟩ (z.trans s.2.2.1) (z.trans s.2.2.2)

lemma top (s : Seat i b e v q) (h : ¬ Gone i b (pin i b e v q)) (hi : i ≠ 0)
    (cheap : ticket i b v q ≤ 2) : topD i b v q ≤ p ^ 10 := by
  have z : p ^ 40 ≤ p ^ 10 := by karith [step 10 40, pp 10]
  by_contra! f
  have w : p ^ 10 ≤ botD i b v q := le_of_not_ge fun y => h (pays.edge s (.inr ⟨hi, y⟩))
  have k := pays.dear (α := 30) ⟨by karith, le_rfl⟩ (z.trans f.le) (z.trans w)
  exact (by karith : ¬ (30:K) ≤ 2) (k.trans cheap)

lemma gap :
    p ^ 3 - p ^ 100 ≤ topD i b v q + botD i b v q := by
  have h := K.real_strictMono.monotone (board.lo_box i).2
  rw [map_sub, map_pow] at h
  change K.real (board.lo i) ≤ K.real (board.hi i) - p ^ 3 at h
  rw [show botD i b v q = q 2 - K.real (board.lo i) from rfl]
  karith [h, (abs_le.mp (pays.amounts i v q).2.2).1]

lemma land_seat (s : Seat i b e v q) : Ashore b.hall (pin i b e v q).2 :=
  pays.land (i := i) ⟨e, q, s.viable, s.slab, le_trans (by karith) s.g, rfl⟩

end Pilot

def sail (i : Track) (b : Brochure) (e : Bool) (v : K) (q : KV 4) (t : K) :=
  (pin i b e v (atTime q t)).2

/-- Moving down a ruling, crossing stopping points on both sides. -/
def Crossings (b : Brochure) : Prop :=
  ∀ {i e v q}, Seat i b e v q → 200 ≤ gate i b e v q →
    ∃ a z, q 3 ∈ Icc a z ∧
      Cruise b.hall.h (sail i b e v q) a z ∧
      (∀ t ∈ Icc a z, Seat i b e v (atTime q t)) ∧
      Gone i b (pin i b e v (atTime q a)) ∧ Gone i b (pin i b e v (atTime q z))

lemma Pilot.sea {b dw} (h : Pilot b dw) : sea b.hall.s :=
  ⟨h.s.1, h.s.2.trans (by karith)⟩

open Plate in
/-- Take witness times of moderate gate on both sides of launch.
The launch-to-end segments must together straddle `q` (by prefix
gate preservation going back from q), and are seated throughout
(by the same preservation going back from each end). -/
lemma Pilot.crossings [GenericTheory] [ArcTheory] [AxK.Theory] [IntegrationTheory]
    {b dw} (h : Pilot b dw) : Crossings b := by
  intro i e v q s hi
  obtain ⟨⟨z, r, rz, ez⟩, ⟨a, l, la, ea⟩⟩ :=
    h.region.witness (q := q) s.viable e v (z := 150) (by pairlift)
  have qz : q 3 ∈ Icc a z := by
    have far {t} (eq : gate i b e v (atTime q t) = 150) (ht : t ∈ uIcc 0 (q 3)) : False :=
      let k := (h.region.shave s.viable s.slab e v ht).2
      (not_le_of_gt (lt_min (by karith) (by karith [hi]))) (k.trans_eq eq)
    exact ⟨le_of_not_ge (fun f => far ea (mem_uIcc.mpr (.inr ⟨f, la⟩))),
      le_of_not_ge (fun f => far ez (mem_uIcc.mpr (.inl ⟨rz, f⟩)))⟩
  have w := (slab_iff.mp s.slab).1
  have prefixSeat {u} (hu : u ∈ (plate i).range 0)
      (eq : gate i b e v (atTime q u) = 150)
      {t} (ht : t ∈ uIcc 0 u) : Seat i b e v (atTime q t) := by
    obtain ⟨g, k⟩ := h.region.shave (q := atTime q u) s.viable (atTime_mem w hu) e v ht
    rw [eq] at k
    exact ⟨s.viable, g, le_trans (le_min (by karith) (by karith)) k, s.top, s.bot⟩
  refine ⟨a, z, qz, cruise (h.region.shape i e v) h.h h.sea (atTime_mem w l) (atTime_mem w r),
    fun t ht => ?_, h.edge (prefixSeat l ea right_mem_uIcc) (.inl (by rw [ea]; karith)),
      h.edge (prefixSeat r ez right_mem_uIcc) (.inl (by rw [ez]; karith))⟩
  rcases le_total 0 t with j|j
  · exact prefixSeat r ez (mem_uIcc.mpr (.inl ⟨j, ht.2⟩))
  · exact prefixSeat l ea (mem_uIcc.mpr (.inr ⟨ht.1, j⟩))

/-- Including spanning for each wing. -/
structure Convoy (b : Brochure) (dw : ℝ) : Prop extends Pilot b dw where
  axis : Crossings b
  span {i e v q} : Seat i b e v q → 200 ≤ gate i b e v q → 0 ≤ ticket i b v q →
    Span (pen b (role i) (berth i e) v)
      {x | ∃ t, Seat i b e v (atTime q t) ∧ sail i b e v q t = x}
      (pin i b e v q).2
  taper (i e v a) :
    let w := pen b (role i) (berth i e) v
    0 < w.chart.light a → 0 < w.shine a.1 → 0 < w.canvas a → w.canvas a ≤ 0.94 →
      Gone i b (v, w.chart.pos a)
  bridge {e v q} : Seat 0 b e v q →
    ∀ f, ∃ r, Seat 0 b f v r ∧ pin 0 b f v r = pin 0 b e v q

/-- To reach along the axis: it suffices that good-gate
seats stay in the zone, and stopping points have already
been dealt with. -/
lemma Convoy.voyage {b dw} (h : Convoy b dw) (d : Course)
    (hd : d.h = b.hall.h)
    {i e v q} (s : Seat i b e v q)
    {n} (zone : ∀ t, Seat i b e v (atTime q t) → 200 ≤ gate i b e v (atTime q t) →
      sail i b e v q t ∈ d.zone n)
    (stop : ∀ x, Gone i b (v, x) → x ∈ d.before n) :
    (pin i b e v q).2 ∈ d.reach n := by
  by_cases g : Gone i b (pin i b e v q)
  · exact d.promote (stop _ g)
  obtain ⟨a, z, qz, r, sa, last, _⟩ := h.axis s (h.unspent s g)
  apply d.via
  have l : a ∈ Icc a z := ⟨le_rfl, qz.1.trans qz.2⟩
  rw [← hd] at r
  refine .inr ⟨_, a, z, q 3, a, r, qz, l, by rw [sail, atTime_self], stop _ last, ?_⟩
  intro t ht
  have st := sa t (uIcc_subset_Icc qz l ht)
  by_cases u : Gone i b (pin i b e v (atTime q t))
  · exact .inr (stop _ u)
  exact .inl (zone t st (h.unspent st u))

end

/-!
## Making waste channels

Axes with two sorts of depth to spare: (`jewel`) for ignition of
the initial mock; (`Load`) with unspent margin even in attempted
pinches, for renewal. This supplies two of the basin payments
(`Sparks`, `Colony`) for both layers, and enables escort into the
bridge.

-/

section

open ZoomCalc Set Silo Zinc Jetty
variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Tube] [Zoom]

def deposit (b : Brochure) (x : KV 4) :=
  Bay.Front b x ∧ Bay.gap b x ≤ 1e4 * stripe b.hall

/-- Window to an earlier rank. -/
structure Landing (d : Course) (b : Brochure) : Prop where
  arc {x} : deposit b x → x ∈ d.reach 5

section
variable {b : Brochure} {v : K} {d : Course}

omit [Peaks] [PiecerAll]

lemma Landing.first (l : Landing d b) (x) (g : Gone 0 b (v, x)) :
    x ∈ d.before 6 :=
  .inr ⟨5, by decide, l.arc (g.resolve_right (fun m => m.1 rfl))⟩

lemma Landing.cascade (l : Landing d b) {i} (x)
    (bridge : ∀ e q, Gem b e v q → (pin 0 b e v q).2 ∈ d.reach 6)
    (g : Gone i b (v, x)) : x ∈ d.before (role i).rank.val := by
  rcases g with a | ⟨z, e, q, p, seat⟩
  · exact .inr ⟨5, (all_aboard i).rank.1, l.arc a⟩
  · rw [role, ite_eq_right z]
    have hx : (pin 0 b e v q).2 = x := congrArg Prod.snd p
    exact .inr ⟨6, by decide, hx ▸ bridge e q seat⟩
end

/-! ### Igniting -/

structure Fuse (c : Coupon) (v : K) : Prop extends Convoy c.y c.dw where
  new : c.y.slip.age = 0
  bright : c.dw = 1
  crew : Crew
  landing : Landing (dawnCourse c v) c.y

namespace Fuse

variable {c : Coupon} {v : K} (h : Fuse c v)
include h

lemma jewel {e q} (seat : Gem c.y e v q) :
    jewelZone c v (idx 0) (pin 0 c.y e v q).2 := by
  have land := h.land_seat seat.1
  refine ⟨?_, land.cyl, land.peak ▸ h.peek seat, ?_⟩
  · have z := (h.water land.R).2
    have p : 0 ≤ Gulf.collar c.y := pow_nonneg h.d.1.le _
    karith [z, p, h.deep]
  intro x hx
  have y := (mem_disc.mp hx).price.mono (h.dawn h.new h.bright)
  have a := h.wide 0 (x := (v, x)) (y := pin 0 c.y e v q)
    ((show Price _ (v-v) from by rw [sub_self]; exact .zero).pair y)
  change 19 ≤ val 0 c.y (v, x)
  have b := a.abs_lt ExactPrice.one.low
  rw [abs_one] at b
  karith [h.gem seat, (abs_lt.mp b).1]

lemma light (e q) (seat : Gem c.y e v q) :
    (pin 0 c.y e v q).2 ∈ (dawnCourse c v).reach 6 := by
  exact h.voyage _ rfl seat.1
    (fun _ s g => ⟨idx 0, h.crew.ticket _, rfl, h.jewel ⟨s, g, seat.2.2⟩⟩) h.landing.first

lemma sparks {r} (hr : aboard r) : Sparks c v r where
  taper x hx a hl hs cp c9 := by
    obtain ⟨i, e, rfl, rfl⟩ := h.crew.mend hr hx
    exact h.landing.cascade _ h.light (h.taper i e v a hl hs cp c9)
  exit hw := by rcases hr with rfl|rfl <;> cases hw

lemma escort {x} (hx : ended c.y.hall x) : x ∈ (dawnCourse c v).before 8 := by
  obtain ⟨e, q, m, seat⟩ := h.ended v hx
  have y := h.light e q seat
  rw [m] at y
  exact .inr ⟨6, by decide, y⟩

end Fuse

/-! ### At renewal -/

variable [Iron]

structure Pump (c : Coupon) (v A δ : K) : Prop extends Convoy c.y c.dw where
  rate : A ∈ Icc 10 12.5
  price : δ ∈ Ioc 0 (c.y.hall.d ^ SmoothBranching.ADS.s 700)
  crew : Crew
  landing : Landing (returnCourse c v A δ) c.y
  rich : Rich c
  defense : Defense c

namespace Pump

variable {c : Coupon} {v A δ : K} (h : Pump c v A δ)
variable {i : Track} {q : KV 4} {e : Bool}

include h

lemma amount : A ∈ Ioc (-70) 30 :=
  ⟨by karith [h.rate.1], by karith [h.rate.2]⟩

lemma funded (w : Load i c.y v q A δ) : A ≤ ticket i c.y v q :=
  (h.pay h.amount).mpr ⟨h.price.1.le.trans w.1, h.price.1.le.trans w.2⟩

lemma reinforce
    (m : p ^ 40 ≤ topD i c.y v q) (n : p ^ 40 ≤ botD i c.y v q) :
    Load i c.y v q A δ :=
  have z := h.amounts i v q
  ⟨h.generous z.1 h.amount.2 h.price.2 m, h.generous z.2.1 h.amount.2 h.price.2 n⟩

/-- The common currency near any of these contacts, including those
where we use slightly different nearby coat anchors. -/
lemma has_funds (s : Seat i c.y e v q)
    {y} (touch : coat c v (idx i) y (pin i c.y e v q).2) :
    δ ≤ (reply c (idx i) (probe v y)).Z false (50+A) (pin i c.y e v q) ↔
      Load i c.y v q A δ := by
  have see := h.defense.badge touch.2.1 (d := false) s (.inr (.inl ⟨touch.1, touch.2.2⟩))
  have g := h.gap (i := i) (v := v) (q := q)
  have k : p ^ 40 + p ^ 31 ≤ p ^ 3 - p ^ 100 := by
    karith [step 3 40, step 3 31, step 3 100, pp 3]
  unfold Load Reply.Z
  unfold Signet at see
  rw [show c.day false = c.y from rfl] at see
  rcases see with ⟨r, b, m⟩ | ⟨_, _, r, b, m⟩
  · rw [r, b]
    exact (and_iff_left (h.generous (h.amounts i v q).2.1 h.amount.2 h.price.2
      (by karith [k, g, m]))).symm
  · rw [r, b]
    exact (and_iff_right (h.generous (h.amounts i v q).1 h.amount.2 h.price.2
      (by karith [k, g, m]))).symm

lemma channel (s : Seat i c.y e v q) (g : 200 ≤ gate i c.y e v q)
    (w : Load i c.y v q A δ) :
    (pin i c.y e v q).2 ∈ (returnCourse c v A δ).zone (role i).rank.val := by
  refine ⟨idx i, h.crew.ticket i, rfl, ?_, fun _ t => (h.has_funds s t).mpr w⟩
  change A ≤ val i c.y (pin i c.y e v q)
  rw [h.face s g]
  exact h.funded w

lemma route (s : Seat i c.y e v q) (w : Load i c.y v q A δ)
    (stop : ∀ x, Gone i c.y (v, x) → x ∈ (returnCourse c v A δ).before (role i).rank.val) :
    (pin i c.y e v q).2 ∈ (returnCourse c v A δ).reach (role i).rank.val :=
  h.voyage _ rfl s
    (fun _ st g => h.channel st g w) stop

lemma first (e q) (seat : Gem c.y e v q) :
    (pin 0 c.y e v q).2 ∈ (returnCourse c v A δ).reach 6 :=
  have z : p ^ 40 ≤ p ^ 7 := by karith [step 7 40, pp 7]
  h.route seat.1 (h.reinforce (z.trans seat.2.2.1) (z.trans seat.2.2.2)) h.landing.first

lemma send (s : Seat i c.y e v q) (w : Load i c.y v q A δ) :
    (pin i c.y e v q).2 ∈ (returnCourse c v A δ).reach (role i).rank.val :=
  h.route s w (fun x => h.landing.cascade x h.first)

lemma coat_recovers {x y} (t : coat c v (idx i) y x)
    (g : δ ≤ (reply c (idx i) (probe v y)).Z false (50+A) (v, x)) :
    -12 ≤ val i c.y (v, x) := by
  have now := (h.rich.slot (h.crew.ticket i)).current t.2.1
  have nm : (v, x) ∈ nudge c.y.hall (probe v y) := .inr (.inl ⟨t.1, t.2.2⟩)
  have eq := eq_of_eventuallyEq_nhdsZ (now.value false false (by simp) nm)
  change -12 ≤ value c (idx i) false false (v, x)
  rw [eq]
  refine le_min (by karith) (le_trans ?_ (le_max_right ..))
  have f := now.pos false nm
  apply le_trans (b := A) (by karith [h.rate.1])
  rw [le_sub_iff_add_le, add_comm]
  exact (le_div_iff₀ f).mpr (sub_nonneg.mp (h.price.1.le.trans g))

lemma colony {r} (hr : aboard r) : Colony c v A δ r where
  landed := by
    rintro X x rfl valid _ d k
    obtain ⟨i, rfl⟩ := h.crew.find hr valid
    obtain ⟨e, q, s, pin, m, n⟩ := h.defense.solid d k
    have z := h.send s (h.reinforce m n)
    rw [pin] at z
    exact z
  coated := by
    rintro X y x rfl t g
    obtain ⟨i, rfl⟩ := h.crew.find hr t.2.1.valid
    obtain ⟨e, q, s, pin⟩ := h.recover (h.coat_recovers t g)
    have e' : (Bridge.pin i c.y e v q).2 = x := congrArg Prod.snd pin
    have t' := t
    rw [← e'] at t' ⊢
    apply h.send s
    apply (h.has_funds s t').mp
    rwa [pin]
  radial hw := by rcases hr with rfl|rfl <;> cases hw

lemma escort {x} (hx : ended c.y.hall x) : x ∈ (returnCourse c v A δ).before 8 := by
  obtain ⟨e, q, m, seat⟩ := h.ended v hx
  have y := h.first e q seat
  rw [m] at y
  exact .inr ⟨6, by decide, y⟩

end Pump
end

/-!
## Berths along the layers

For the overlap covers we construct an orbit visa. The inner and outer
scores for this construction are actually the same ones; we rely on
priority of slots, and use gates to keep an orbit in a given wing.
On the bridge both wings are always available. On a mate, being
seated determines the hemisphere, i.e., wing, so simple wing
pennants will work.

We also pay for siting and stability through a blur.

-/

section

open ZoomCalc Set Silo Zinc Jetty

open D.Geo (AtLeast)
open Room (Pin)

theorem eddy [Zoom] {x y : K} {a} (h : High 0 (y-x)) (hx : AtLeast x a) :
    AtLeast y a := by
  apply hx.trans
  intro r hr
  rw [abs_one, mul_one]
  have p : 0 < K.real r := map_zero K.real ▸ K.real_strictMono hr
  have g := h.abs_lt (ExactPrice.real hr.ne').low
  rw [abs_of_pos p] at g
  karith [(abs_lt.mp g).1]

variable [Request] [Design] [Forecast] [Zoom]

private lemma budget (a : Slip) : a.x ≤ a.x * c 100 :=
  le_mul_of_one_le_right a.pos.le (Nat.one_le_cast.mpr (c_pos (by decide)))

def echo (b : Brochure) (x y : Pin) :=
  ∃ t, AxK.shiftT t x.2 = y.2 ∧ Wallet.Tick b x.1 y.1 t

def pennant (r : Role) (u : Year.Color × Bool) (x : Pin) : K :=
  if r = .bridge then 1 else Wing.sign u.2 * x.2 3

lemma pennant_durable (r u b) :
    Durable (echo b) (b.slip.x * c 100) (pennant r u) := by
  unfold pennant
  by_cases i : r = .bridge
  · simp only [i, ite_true]
    exact ⟨⟨.const _, fun _ => rfl⟩, fun _ _ => id⟩
  simp only [ite_eq_right i]
  refine ⟨⟨(.mul (.const _) (.apply LiftsOn.id.snd _)), ?_⟩, ?_⟩
  · rintro x y ⟨t, e, _⟩
    rw [← e]
    rfl
  intro a x y _ d
  apply eddy
  have g : High 0 (y.2 3 - x.2 3) :=
    ((mem_disc.mp d).snd.apply _).mono (b.slip.pos.le.trans (budget _))
  rw [← mul_sub]
  cases u.2
  · rw [Wing.sign, one_mul]; exact g
  · rw [Wing.sign, neg_one_mul]; exact g.neg

variable [Block] [Grain] [Peaks] [PiecerAll] [Tube]

namespace Pilot

variable {b dw} (h : Pilot b dw) {i : Track} {q : KV 4} {v : K} {e : Bool}

include h

lemma fly (s : Seat i b e v q) :
    1 ≤ pennant (role i) (berth i e) (pin i b e v q) := by
  unfold pennant
  split
  · exact le_rfl
  next z => exact h.side s (by rintro rfl; exact z rfl)

lemma match_wing (s : Seat i b e v q) {f}
    (hf : 0 < pennant (role i) (berth i f) (pin i b e v q)) : i = 0 ∨ f = e := by
  apply or_iff_not_imp_left.mpr
  intro ni
  have z : role i ≠ .bridge := by rw [role, ite_eq_right ni]; decide
  unfold pennant at hf
  rw [ite_eq_right z] at hf
  have y := h.side s ni
  change 0 < Wing.sign f * _ at hf
  cases f <;> cases e
  · rfl
  · simp only [Wing.sign] at y hf
    exact False.elim (hf.asymm (by karith [y]))
  · simp only [Wing.sign] at y hf
    exact False.elim (hf.asymm (by karith [y]))
  · rfl

lemma signal {x} (hz : 0 ≤ val i b (v, x)) :
    ∃ e q, Seat i b e v q ∧ (pin i b e v q).2 = x := by
  obtain ⟨e, q, s, r⟩ := h.recover (le_trans (by karith) hz)
  exact ⟨e, q, s, congrArg Prod.snd r⟩

lemma durable (i) (w : Wallet.Well (role i) b i.val) :
    Durable (echo b) (b.slip.x * c 100) (fun x => (slot i b x.1).apron x.2) := by
  simp only [h.apron]
  refine ⟨⟨w.lifts _, ?_⟩, ?_⟩
  · rintro x y ⟨t, e, g⟩
    rw [← e]
    exact w.echo g ..
  · exact fun _ d => eddy (h.wide i ((mem_disc.mp d).price.mono
      (h.fund.trans (budget _))))

end Pilot

section Dock
variable [Bell] [Iron] [AlmanacTables] [Desk] [Calendar]

lemma Pilot.dock {g : Coupon} {d dw} (h : Pilot (g.day d) dw)
    (bill : fare (g.day d).slip dw ≤ g.y.slip.x)
    (k : Defense g) (i) :
    Gulf.Dock g d (idx i) where
  layout l _ _ := by
    have t := k.support (i := i) (d := d) (l.imp_right (fun v => le_trans (by karith) v))
    have n : ((idx i).rank : ℤ) ≠ 3 :=
      ne_of_gt (Int.ofNat_lt.mpr ((all_aboard i).rank.1.trans' (by decide)))
    exact h.sites (h.land t).R n _
  blur _ dist _ _ _ := eddy (h.wide i ((mem_disc.mp dist).price.mono (bill.trans (budget _))))

end Dock

/-! ### Visa -/

variable [Loom] {b : Brochure} {dw : ℝ}

def retired (b : Brochure) (v : K) (r : Role) :=
  {x | Gulf.Salvage b ((r.rank.val : ℤ)-1) 10 v x}

structure Fleet (b : Brochure) (dw : ℝ) : Prop extends Convoy b dw where
  crew : Crew
  well (i) : Wallet.Well (role i) b i.val
  retire {i v x} : Gone i b (v, x) → x ∈ retired b v (role i)

namespace Fleet
variable (h : Fleet b dw)
include h
variable {i : Track} {e : Bool} {v : K} {q : KV 4}

def tally (b : Brochure) (v : K) (r : Role) (n : ℕ) :=
  ((Piecer.piece r).sleeveK b.print (b.ledger v) n).apron

lemma high (s : Seat i b e v q) (l : (pin i b e v q).2 ∉ retired b v (role i)) :
    200 ≤ gate i b e v q := h.unspent s (fun g => l (h.retire g))

lemma book (s : Seat i b e v q) (l : (pin i b e v q).2 ∉ retired b v (role i)) :
    val i b (v, (pin i b e v q).2) = ticket i b v q :=
  h.face s (h.high s l)

lemma credit (i v x) : tally b v (role i) i.val x = val i b (v, x) :=
  congrFun (h.apron i v) x

lemma shoulder (s : Seat i b e v q)
    (l : (pin i b e v q).2 ∉ retired b v (role i))
    (w : ticket i b v q ∈ Icc 0 2)
    {n} (hn : n ∈ (Piecer.piece (role i)).slots) (priority : i.val < n)
    (contact : tally b v (role i) n (pin i b e v q).2 = ticket i b v q) :
    ∃ d, 0 < d ∧
      HasDifZ (fun u => tally b v (role i) n (sail i b e v q u)) (q 3) 1 d := by
  obtain ⟨j, r, rfl⟩ := h.crew.unseat (all_aboard i) hn
  have nj : j ≠ 0 := by rintro rfl; exact Nat.not_lt_zero _ priority
  have ni : i ≠ 0 := by
    rintro rfl
    exact (by decide : Role.bridge ≠ .mate) (r.trans (ite_eq_right nj))
  rw [r, h.credit] at contact
  rw [r]
  simp only [h.credit]
  obtain ⟨f, z, t, a⟩ := h.signal (contact.ge.trans' w.1)

  rw [← a] at contact
  have p : (pin j b f v z).2 ∉ retired b v (role j) := by rwa [a, ← r]
  have z₂ : ticket j b v z ≤ 2 := by rw [← h.book t p, contact]; exact w.2
  apply h.rises ni priority s t (Prod.ext rfl a.symm) (h.high s l) (h.high t p)
    (h.top s (fun m => l (h.retire m)) ni w.2) (h.top t (fun m => p (h.retire m)) nj z₂)
  · rwa [h.face s (h.high s l)]
  · rwa [h.face s (h.high s l)]

lemma incline {a z} (qz : q 3 ∈ Icc a z)
    (axis : ∀ t ∈ Icc a z, Seat i b e v (atTime q t))
    (w : ticket i b v q ∈ Icc 0 2)
    {n} (hn : n ∈ (Piecer.piece (role i)).slots) (priority : i.val < n) :
    Inclines
      (fun t => sail i b e v q t ∉ retired b v (role i))
      (fun t => tally b v (role i) n (sail i b e v q t))
      (ticket i b v q) (q 3) z := by
  intro t ht l touch u hu ne
  rw [uIcc_of_le qz.2] at ht
  rw [uIcc_of_le ht.2] at hu
  obtain ⟨d, pos, f⟩ := h.shoulder (axis t ⟨qz.1.trans ht.1, ht.2⟩) l w hn priority touch
  rw [← touch]
  exact rises_right f pos (lt_of_le_of_ne hu.1 (Ne.symm ne))

lemma launch {x} (yes : 0 ≤ val i b (v, x)) (fly : 0 < pennant (role i) (berth i e) (v, x)) :
    ∃ q, Seat i b e v q ∧ (pin i b e v q).2 = x := by
  obtain ⟨f, q, s, rfl⟩ := h.signal yes
  rcases h.match_wing s fly with rfl|rfl
  · obtain ⟨z, t, k⟩ := h.bridge s e
    exact ⟨z, t, congrArg Prod.snd k⟩
  · exact ⟨q, s, rfl⟩

lemma pass {r} (hr : aboard r) : Jetty.pass b r := by
  refine ⟨?_, pennant r, fun _ _ => pennant_durable .., ?_⟩
  · intro n hn
    obtain ⟨i, rfl, rfl⟩ := h.crew.unseat hr hn
    exact h.durable i (h.well i)
  intro v
  constructor
  · intro n x hn _ _
    refine ⟨n, hn, ?_⟩
    obtain ⟨i, rfl, rfl⟩ := h.crew.unseat hr hn
    exact (min_le_right ..).trans_eq (h.credit i v x).symm
  · intro n x hn _ pos
    obtain ⟨i, rfl, rfl⟩ := h.crew.unseat hr hn
    obtain ⟨f, q, s, rfl⟩ := h.signal (pos.trans_eq (h.credit i v x))
    exact ⟨_, h.crew.board i f, h.fly s⟩
  · intro n x p hn use live pos fly
    obtain ⟨i, rfl, rfl⟩ := h.crew.unseat hr hn
    obtain ⟨e, rfl⟩ := h.crew.booking use
    obtain ⟨q, s, rfl⟩ := h.launch (pos.trans_eq (h.credit i v x)) fly
    have k := (h.credit ..).trans (h.book s live)
    obtain ⟨p, x, y, z, r⟩ := h.span s (h.high s live) (pos.trans_eq k)
    refine ⟨p, x, y, z, fun t u => ?_⟩
    obtain ⟨a, sa, E⟩ := r t u
    rw [← E]
    exact fun l => (min_le_right ..).trans_eq (k.trans (h.book sa l).symm)
  · intro n x hn live pos
    obtain ⟨i, rfl, rfl⟩ := h.crew.unseat hr hn
    obtain ⟨e, q, s, rfl⟩ := h.signal (pos.trans_eq (h.credit i v x))
    have k := (h.credit ..).trans (h.book s live)
    have y := pos.trans_eq k
    obtain ⟨a, z, qz, c, axis, left, right⟩ := h.axis s (h.high s live)
    refine ⟨sail i b e v q, a, z, q 3, qz, by rw [sail, atTime_self],
      c, h.retire left, h.retire right, ?_, ?_⟩
    · intro t ht l
      have st := axis t ht
      refine ⟨(min_le_right ..).trans_eq
        (k.trans ((h.credit ..).trans (h.book st l)).symm), ?_⟩
      intro x use fly
      obtain ⟨f, rfl⟩ := h.crew.booking use
      apply le_trans (min_le_left ..)
      rcases h.match_wing s fly with rfl | rfl
      · exact le_rfl
      exact h.fly st
    · intro cheap _ j hj ij _
      right
      have w := h.incline qz axis ⟨y, k.ge.trans cheap⟩ hj ij
      rwa [← k] at w

end Fleet
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt
