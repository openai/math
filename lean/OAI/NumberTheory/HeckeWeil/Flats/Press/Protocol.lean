module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Auction
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Survey

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Stamp capacity and digit count. -/
@[oom_hint] def cap (c : Scale) := c.p ^ ⌜2040⌝

/-- Precision for cut, budgeting for incoming exponent. -/
@[oom_hint] def goal (c : Scale) (limit : ℕ) := aim c + (aim c + limit)

/-- Ticket type for a box. -/
@[oom_inline] abbrev Ticket := Key t.g (cap c)

/-- Digit plane index. -/
@[oom_inline] abbrev Digit (c : Scale) := Fin (cap c)

/-- Ticket vector. -/
@[oom_inline] abbrev Tickets := t.Box → t.Ticket

/-- Digit plane per cell. -/
@[oom_inline] abbrev Digits := t.Cell → Digit c

/-- Assumptions sufficient for one layer: honest stamp with cut parameters, sound geometry
with potential limit `limit` before and `next` after, accepting counter budget `budget`
per counter type. -/
structure Protocol where
  before : Weight
  after : Weight
  limit : ℕ
  next : ℕ
  budget : ℕ
  N : ℕ
  L : ℕ
  H : ℕ
  tax : ℕ
  seller : Seller t.g t.k f.D f.J (cap c)
  honest : Honest N L H tax seller
  modest : N ≤ t.τ
  small : tax ≤ c.p
  bar : limit ≤ c.E * c.p
  cheap : budget ≤ c.E * c.p
  low : goal c limit + risk N limit ≤ L * (budget + 1)
  high : goal c limit + L * risk N limit ≤ H * (budget + 1)
  valid (r : Fabric f.D f.B t.Z) :
    r.Good → (t.stencil.pattern r).Valid r.graph
  bound (r : Fabric f.D f.B t.Z) (fees : t.Box → Fee t.g)
    (r' : Fabric t.D t.Cells t.Y) : r.Good → r.Mixed → r.potential before ≤ limit →
    let p := t.stencil.pattern r
    (∀ b, Fair N tax (p.layout b.1) (p.ask r b) (fees b)) →
    (∑ b, (fees b).counter) ≤ 2 * budget →
    p.Outcome r fees r' → r'.potential after ≤ next

attribute [oom_hint] Protocol.modest Protocol.small Protocol.bar Protocol.cheap

variable {t : Turn f}

/-- Valid input point. -/
structure Point (P : t.Protocol) (s : Stock f) where
  a : Header f
  b : f.File
  ok : s.Valid P.before P.limit a b

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s)

/-- Input fabric. -/
def r := (s.row x.a x.b).web

/-- Intended survey lap statistics. -/
def tell (z : f.B × t.Y) := t.record fun i k => x.r.w (z.1, (t.mix i).get (z.2, k))

/-- Canonical survey report. -/
def summary := fill c x.tell

/-- Chosen mixer. -/
def i := t.vote x.summary

/-- Packed row. -/
def row : t.Packed := (s.row x.a x.b).pack (t.mix x.i).get

/-- Intended pattern from survey. -/
def net := t.pattern x.a x.summary

/-- Survey sums fit. -/
lemma summary_eq (b d) :
    (x.summary b d).val = ∑ y, x.tell (b, y) d := by
  apply fill_eq
  have h z d : x.r.w z d ≤ f.loadCap :=
    (x.r.load_one z d).trans (x.ok.load z)
  have g (j : t.Index) (y : t.Y) :=
    score_bound (fun k => x.r.w (b, (t.mix j).get (y, k))) f.loadCap (fun _ => x.ok.load _)
  cases d <;> simp only [tell, record] <;> oom [h, g]

/-- Jobs verify exactly this report (given the file is read on this scratch). -/
lemma verified (v : t.Surveyor) (d e u)
    (need : v.Need (t.census s) d) (see : x.b = s.tape.get u)
    (z : t.Summary) :
    verdict d e u (t.survey s v z) = yes (z = x.summary) := by
  rw [survey, need.eval _ _ _ _ _ (fun b y => (True, x.tell (b, y)))]
  · rw [claims_iff _ x.summary x.summary_eq]
    simp
  · intros
    unfold census tell r
    rw [see]
    rfl

lemma web : x.row.web = x.r.pack (t.mix x.i).get := rfl

lemma good : x.row.web.Good := x.r.good_pack (t.mix x.i).get x.ok.good

lemma small : x.row.Small := fun z => x.ok.small (sendPos (t.mix x.i).get z)

lemma load (z) : x.row.web.load z ≤ f.loadCap := x.ok.load (sendPos (t.mix x.i).get z)

lemma W : x.row.web.W ≤ P.limit := by rw [x.web, Fabric.W_pack]; exact x.ok.W

lemma safe : x.row.web.potential P.before ≤ P.limit := by
  rw [x.web, Fabric.potential_pack]; exact x.ok.safe

/-- Chosen mixer works since survey truly measures bank scores. -/
lemma mixed : x.row.web.Mixed := by
  rw [x.web]
  apply x.r.mixed_pack _ t.eqn
  intro j
  have e (k : t.Index) : roll x.summary (.inr k) = ∑ b, x.r.bank (t.mix k) b :=
    sum_congr rfl fun b _ => x.summary_eq b (.inr k)
  have := t.wins_vote x.summary j
  rw [e, e] at this
  exact this

/-- Pattern matches stencil strategy (survey also has correct totals). -/
lemma net_eq : x.net = t.stencil.pattern x.row.web := by
  refine t.design_eq x.row.web (t.totals x.summary) ?_ x.load
  intro b d
  rw [totals, x.summary_eq, x.web, Fabric.total_pack,
    ← x.r.total_pack (t.mix 0).get, Fabric.total]
  symm
  rw [Fintype.sum_prod_type]
  rfl

lemma valid : x.net.Valid x.row.graph := by rw [x.net_eq]; exact P.valid x.row.web x.good

/-- Intended transaction. -/
def auction : Auction t.g t.k f.D t.D f.B t.Y f.J (cap c) :=
  ⟨x.row, x.net, P.seller, x.good, x.valid⟩

/-- Ticket validity and cut. -/
def wins (z : t.Tickets) : Prop := x.auction.Wins P.budget z

/-- Intended exchange given tickets. -/
def swap (z : t.Tickets) := x.auction.exchange z

/-- Selected mode. -/
def mode (z) := (x.swap z).mode

lemma mass_le (b) : mass (x.net.ask x.row.web b) ≤ t.τ * f.loadCap := by
  calc
    _ ≤ ∑ _ : Vec t.k, f.loadCap := sum_le_sum fun k _ =>
      le_trans (sum_le_sum fun d _ => by
        unfold Pattern.ask
        split
        · exact le_rfl
        · exact Nat.zero_le _) (x.load (b.1.1, b.2, k))
    _ ≤ _ := by oom

/-- Stamp capacity suffices. -/
lemma backed : x.auction.Backed P.N P.L P.H P.tax := by
  apply x.auction.backed P.honest x.small
  · intro b
    change P.N * mass (x.net.ask x.row.web b) ≤ _
    oom [x.mass_le]
  · intro b
    change P.tax * mass (x.net.ask x.row.web b) ≤ _
    oom [x.mass_le]

lemma fair (z) (hz : x.auction.accepts z) (b) :
    Fair P.N P.tax (x.net.layout b.1) (x.net.ask x.row.web b) ((x.swap z).fee b) :=
  (x.backed b).fair (z b) (hz b)

/-- Cell pile bound maintains load cap and suffices for digit expansion. -/
lemma pile (z) (hz : x.auction.accepts z) (w) :
    ((x.swap z).batch w).pile ≤ t.next.loadCap := by
  have h (b : t.Box) :
      x.net.pile x.row.web (x.swap z).fee b ≤ 4 * t.τ ^ 2 * f.loadCap := by
    unfold Pattern.pile
    oom [x.mass_le, (x.fair z hz b).width]
  change (∑ a : t.g.C, x.net.pile x.row.web (x.swap z).fee
      ((x.swap z).plan.pullNode (w, a)).1) ≤ _
  rw [Format.loadCap, t.progress_next]
  oom [h]

lemma digits (z) (hz : x.auction.accepts z) (w) :
    ((x.swap z).batch w).pile * 2 < cap c := by oom [x.pile z hz]

lemma load_next (z) (hz : x.auction.accepts z) (w) :
    (x.swap z).raw.web.load w ≤ t.next.loadCap :=
  ((x.swap z).outcome.load w).trans (x.pile z hz w)

/-- Thus potential maintained on winning branches. -/
lemma safe_next (z) (hz : x.wins z) :
    (x.swap z).raw.web.potential P.after ≤ P.next := by
  have h := P.bound x.row.web (x.swap z).fee (x.swap z).raw.web x.good x.mixed x.safe
  rw [← x.net_eq] at h
  refine h (x.fair z hz.1) ?_ (x.swap z).outcome
  change (∑ b, ((z b).lo.val + (z b).hi.val)) ≤ _
  rw [sum_add_distrib, two_mul]
  exact Nat.add_le_add hz.2.1 hz.2.2

end Point

/-- Window to keep term for expansion (else `Stock.Valid.far`). -/
def Protocol.window (P : t.Protocol) (a : Header f) : Prop :=
  a.exponent.val.natAbs ≤ aim c + P.limit

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s)

/-- New exponent. -/
def shift (z : t.Tickets) (j : t.Digits) : ℤ :=
  x.a.exponent.val + (Auction.change z + ↑(∑ w, (j w).val))

/-- Old socket data reordered. -/
def ext (e : c.Exterior) := x.a.lines.ext (air e) ∘ sendPos (t.mix x.i).get

/-- Intended new term. -/
def term (e : c.Exterior) (z : t.Tickets) (j : t.Digits) : ℚ :=
  2 ^ x.shift z j *
    (((x.swap z).raw.digit j).eval ((x.swap z).nextExt (x.ext e)) : ℚ)

/-- Intended expansion within window (implemented in `Branch`). -/
lemma near (e : c.Exterior) (hw : P.window x.a) :
    Near (aim c) (s.value x.a x.b e) (∑ z, ∑ j, if x.wins z then x.term e z j else 0) := by
  have risk_le : risk P.N x.auction.row.web.W ≤ risk P.N P.limit := by
    unfold risk; gcongr <;> exact x.W
  have h := (x.auction.cut x.backed (x.ext e) P.budget (goal c P.limit) x.digits
    (le_trans (Nat.add_le_add le_rfl risk_le) P.low)
    (le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ risk_le)) P.high)).shift
    x.a.exponent.val (show aim c + _ ≤ _ from Nat.add_le_add (Nat.le_refl (aim c))
      (show _ ≤ aim c + P.limit from hw))
  have eq : x.auction.row.eval (x.ext e) = (s.row x.a x.b).eval (x.a.lines.ext (air e)) :=
    (s.row x.a x.b).eval_pack (t.mix x.i).get (x.a.lines.ext (air e))
  rw [eq, mul_sum] at h
  refine Eq.mp (congrArg (Near _ _) (sum_congr (congrArg _ (Subsingleton.elim _ _)) ?_)) h
  intro z _
  unfold wins
  split
  next hz =>
    rw [mul_sum]
    refine sum_congr (congrArg _ (Subsingleton.elim _ _)) fun j _ => ?_
    symm
    rw [term, shift, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
    rfl
  next hz => simp

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn.Point
