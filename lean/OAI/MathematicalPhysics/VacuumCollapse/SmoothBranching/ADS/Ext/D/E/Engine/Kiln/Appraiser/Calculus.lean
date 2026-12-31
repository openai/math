module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser.Scores
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Whoso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch

/-!
# Calculus of an appraisal

We apply fuse test-sparsity to transaction tables, then do the main
accounting argument for prediction, and the cabinet calculations
towards supplying its premises.

## Sparse testing

We analyze due and bill coefficients with individual
lot witnesses in each slot. It translates the fuse accords into
accords on play letters. It also derives two transaction identities:
the partner of a debt in a two-slot host charge must be its
matching play, and (wage) play awards are supported on the diagonal
of visible transactions.

These are deterministic, atomic criteria. Later we'll combine them
with coefficient calculus to expand sums.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open ZoomCalc Place Aurora Microwave Trade
open scoped Classical ZoomCalc.Tablet

open Fuse Finset

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

abbrev run (j : ℕ) : Age := .wage j true

section
omit [E.Size] [Place.Socket]

variable {m : Menu}

def signOf (n : Node m) (z : Chit m K) : Bool :=
  decide (z (n.date, .head) < 0)

/-- Decode the play (including the sign) of a key. We only use it
at issued keys, so don't have to check any validity conditions. -/
def decode (j : ℕ) (r : Ray m) (z : Chit m K) : Option (Play m j) :=
  if h : r.node.Active j then
    some (.wage ⟨r.node,h⟩ (signOf r.node z) r.leg)
  else if t : j ≤ r.node.date.val then
    some (.star ⟨_,t⟩ r.part)
  else none

def decodeLine (j : ℕ) (h : Ask m) (z : Chit m K) : Option (Lineup m j) :=
  if a : h.node.Active j then
    some (.wage ⟨h.node,a⟩ (signOf h.node z) h.edge)
  else if t : j ≤ h.node.date.val then
    some (.star ⟨_,t⟩)
  else none

lemma decoded_part {r : Ray m} {z} {g} (h : decode j r z = some g) : g.part = r.part := by
  unfold decode at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · contradiction

lemma decode_cap (r : Ray m) (z) :
    signOf r.node (r.cap z) = signOf r.node z := by
  rw [signOf, Ray.cap_at, ite_eq_left, signOf]
  exact ⟨show r.node.date ≤ _ from le_rfl, trivial⟩

lemma decode_hit (h : Ask m) (z p) :
    decode j (h.hit p) ((h.hit p).cap z) =
      (decodeLine j h z).map (fun l => l.atPart p) := by
  rw [decode, decode_cap]
  rw [show (h.hit p).part = p from dims.part_hit h.edge p]
  unfold decodeLine
  split
  · rename_i hx
    rw [dite_eq_left (show h.node.Active j from hx)]
    rfl
  · rename_i hx
    rw [dite_eq_right (show ¬h.node.Active j from hx)]
    split
    · rename_i ht
      rw [dite_eq_left (show j ≤ h.node.date.val from ht)]
      rfl
    · rename_i ht
      rw [dite_eq_right (show ¬j ≤ h.node.date.val from ht)]
      rfl

variable {a : Atlas b} {g : Play b.page j} {k : Stem a}

/-- This key decodes to this play. If this is one of the fragile
letters we also need that the key witnesses actual peril. -/
structure Traces (g : Play b.page j) (k : Stem a) : Prop where
  reads : decode j k.r k.x = some g
  peril : (Letter.play g).fund = .fragile → (lot k).Peril

lemma Traces.unique {g'} (h : Traces g k) (h' : Traces g' k) : g = g' :=
  Option.some.inj (h.reads.symm.trans h'.reads)

lemma Traces.part (h : Traces g k) : g.part = k.r.part := decoded_part h.reads

lemma star_trace (d : Night b.page j) (p : Part)
    (hit : ∃ q, k.r = (moon d.val q).hit p) :
    Traces (.star d p) k where
  reads := by
    obtain ⟨q,r⟩ := hit
    have no : ¬ k.r.node.Active j := by
      rw [r]
      intro h
      rcases h.2 with e|e <;> cases e
    have ht : j ≤ ((moon d.val q).hit p).node.date.val := d.property
    rw [decode, dite_eq_right no, r, dite_eq_left ht,
      show ((moon d.val q).hit p).part = p from dims.part_hit (moon d.val q).edge p]
    rfl
  peril h := by cases h

/-- Witness readout for a letter; residuals need no data. -/
inductive Alias : Letter b.page j → Lot a → Prop where
  | error (g : _) (l) : Alias (.error g) l
  | play {g : Play b.page j} {k : Stem a} : Traces g k → Alias (.play g) (lot k)

lemma Alias.key {l : Lot a} (h : Alias (.play g) l) :
    ∃ k, l = lot k ∧ Traces g k := by
  cases h with
  | play h => exact ⟨_, rfl, h⟩

lemma Alias.peril {u : Letter b.page j} {l : Lot a} (h : Alias u l)
    (hu : u.fund = .fragile) : l.Peril := by
  cases h with
  | play h => exact h.peril hu
  | error => cases hu

lemma Alias.spot {u : Letter b.page j} {l : Lot a} (h : Alias u l) (hp : u.fund.Play) :
    l.spot ≠ none := by
  obtain ⟨_,rfl⟩ := Letter.play_of_fund hp
  obtain ⟨_,rfl,-⟩ := h.key
  exact Option.some_ne_none _

lemma Alias.row {u : Letter b.page j} {l : Lot a} (hl : Alias u l) (hp : u.fund.Play)
    {h : Ask b.page} {z} {c : a.Cell} (r : l.r = h.hit l.r.part)
    (sp : l.spot = some (c, l.r.cap z)) :
    u.part = l.r.part ∧ ∃ row, decodeLine j h z = some row ∧ row.row u.part = u := by
  obtain ⟨g,rfl⟩ := Letter.play_of_fund hp
  obtain ⟨k,rfl,hk⟩ := hl.key
  have x : k.x = k.r.cap z := (Prod.mk.inj (Option.some.inj sp)).2
  have hr : k.r = h.hit g.part := hk.part ▸ r
  have got := hk.reads
  rw [x, hr, decode_hit, Option.map_eq_some_iff] at got
  obtain ⟨line,eq,leg⟩ := got
  exact ⟨hk.part,line,eq,congrArg Letter.play leg⟩

variable {ι : Type} [Fintype ι] {f : ι → Letter b.page j} {lots : ι → Lot a}

lemma aligned [Nonempty ι] {c h z} (accord : Accord lots univ c h z)
    (named : ∀ i, Alias (f i) (lots i)) (plays : ∀ i, (f i).fund.Play) :
    InLine f := by
  have slot i := (named i).row (plays i) (accord.hit i (mem_univ _))
    (accord.spot i (mem_univ _))
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨line,eq,-⟩ := (slot i).2
  refine ⟨fun u v e => accord.inj (mem_univ u) (mem_univ v)
    ((slot u).1.symm.trans (e.trans (slot v).1)), line, fun k => ?_⟩
  obtain ⟨line',eq',hk⟩ := (slot k).2
  obtain rfl : line = line' := Option.some.inj (eq.symm.trans eq')
  exact hk.symm

lemma at_risk {n : ℕ} {f : Fin n → Letter b.page j} {g : Fin n → Lot a}
    (named : ∀ i, Alias (f i) (g i)) (many : Many (fun i => (f i).fund)) :
    Fuse.Many g univ := by
  refine le_trans many (card_le_card fun i hi => ?_)
  obtain ⟨hm,hf⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hm,(named i).peril hf⟩

end

/-! ### Wage keys -/

namespace Round
section
omit [Place.Socket]
variable (n : Act b.page j)

def keyAt (sign : Bool) (i : Leg n.val.kind) (x : Tx o) : Stem o.a :=
  bif sign then (stem n i x).flip else stem n i x

lemma wage_trace (sign : Bool) (i) {x : Tx o} (hx : OK n x) :
    Traces (.wage n sign i) (keyAt n sign i x) where
  reads := by
    have e : (stem n i x).x (n.val.date,.head) = 1 := Session.cap_pay_head _ _ rfl
    have s : signOf n.val (keyAt n sign i x).x = sign := by
      cases sign
      · change decide ((stem n i x).x _ < 0) = false
        simp [e]
      · change decide (-((stem n i x).x _) < 0) = true
        simp [e]
    rw [show (keyAt n sign i x).r = n.val.ray i from by cases sign <;> rfl]
    rw [decode, dite_eq_left (show (n.val.ray i).node.Active j from n.property)]
    exact congrArg (fun t => some (Play.wage n t i)) s
  peril h := by
    rw [Letter.fund] at h
    split at h <;> try contradiction
    have hp := Fuse.peril hx.fits x.2 ‹(n.val.ray i).Fragile›
    cases sign
    · exact hp
    · exact hp.neg

lemma synchronize {x y : Tx o} (hx : OK n x) (hy : OK n y) (i i' : Leg n.val.kind)
    {c : o.a.Cell} {z}
    (xe : (lot (stem n i x)).spot = some (c, (n.val.ray i).cap z))
    (ye : (lot (stem n i' y)).spot = some (c, (n.val.ray i').cap z)) :
    x.1 = y.1 ∧ ∀ k, dims.sees (dims.part i) k → dims.sees (dims.part i') k →
      x.2 k = y.2 k := by
  obtain ⟨xc,xz⟩ := Prod.mk.inj (Option.some.inj xe)
  obtain ⟨yc,yz⟩ := Prod.mk.inj (Option.some.inj ye)
  change (n.val.ray i).cap (x.1.pay n.val x.2) = _ at xz
  change (n.val.ray i').cap (y.1.pay n.val y.2) = _ at yz
  have agree (l) (lx : (n.val.ray i).Sees l) (ly : (n.val.ray i').Sees l) :
      x.1.pay n.val x.2 l = y.1.pay n.val y.2 l := by
    rw [← Session.cap_at (x.1.pay n.val x.2) lx, xz, Session.cap_at _ lx,
      ← Session.cap_at z ly, ← yz, Session.cap_at _ ly]
  refine ⟨Session.public_of_overlap hx.fits hy.fits rfl rfl (xc.trans yc.symm) agree, ?_⟩
  intro k kx ky
  have e := agree (n.val.date,.foil k)
    ((Ray.sees_foil (n.val.ray i) k).mpr kx)
    ((Ray.sees_foil (n.val.ray i') k).mpr ky)
  rw [Session.pay_foil, Session.pay_foil] at e
  exact Subtype.ext (J.Zed.ext e)

lemma diag_from_accord (S : Finset Part) (hS : Rung.order - 1 ≤ #S)
    (e : Edge n.val.kind) (x : S → Tx o)
    (hx : ∀ p, OK n (x p)) (hl : ∀ p, LocalTag p.val (x p).2)
    {c h z}
    (agree : Accord (fun p : S => lot (stem n (dims.hit e p.val) (x p))) univ c h z) :
    x ∈ Set.range (diagonal S) := by
  refine diagonal_range S hS x hl fun p q => ?_
  simpa only [dims.part_hit] using synchronize n (hx p) (hx q)
    (dims.hit e p.val) (dims.hit e q.val)
    (agree.spot p (mem_univ _)) (agree.spot q (mem_univ _))

end
end Round

/-! ### Raw tests -/

namespace Test
variable (T : Test b) {ι : Type}
  {u : Packet b.page} {v : ι → Packet b.page} {g : ι → Lot o.a}

lemma assessment {s : Finset ι} (hs : s.Nonempty)
    (ha : Assessment o (run j) u v s g)
    (ne : T.coeff o j u v s ≠ 0) :
    T.side.level Rung.order ≤ #s ∧
    (Cold j u → T.side ≠ .host → ¬ Fuse.Many g s) ∧
    (#s = T.side.level Rung.order → Spotted g s → ∃ c h z, Accord g s c h z) := by
  rcases T with ⟨_|_⟩|⟨p,hp,w,i⟩
  · obtain ⟨he,h⟩ := ha.host (by rw [photo, ite_eq_left hs]; exact ne)
    exact ⟨he.ge, fun _ n => (n rfl).elim, fun _ => h⟩
  · obtain ⟨he,many,h⟩ := ha.fresh (by rw [photo, ite_eq_left hs]; exact ne)
    refine ⟨Nat.sub_le_iff_le_add.mpr he, fun hc _ => many hc, fun eq => h ?_⟩
    change #s = dims.order - 1 at eq
    have := dims.big
    omega
  · have hv : billow o u v s w p ≠ 0 := by
      intro he
      rw [billow, ite_eq_left hs] at he
      exact ne (by rw [coeff, he]; rfl)
    obtain ⟨he,many,h⟩ := ha.bill hp hv
    refine ⟨he.ge, fun hc _ => many hc, fun _ spotted => ?_⟩
    obtain ⟨c,a,z,ok,-⟩ := h spotted
    exact ⟨_,_,_,ok⟩

end Test

namespace Round

/-- Fuse premises for the round. -/
structure Sounding (r : Round o j) : Prop where
  tier : Tier b (run j)
  stock : Stock o
  incumbent : Captain o (run j) r.base

namespace Sounding
variable {r : Round o j} (h : Sounding r)
include h

lemma chief (n : Act b.page j) : Captain o (Fuse.day n.val) r.base := by
  unfold Fuse.day
  rw [Round.day n]
  exact h.incumbent

variable (n : Act b.page j) (i : Leg n.val.kind)

lemma license {x : Tx o} (ok : OK n x) :
    License o n.val x.1 :=
  h.stock.license (r.admitted n ok)

lemma authorized : r.Authorized := by
  intro n i x ok
  have hc := ((h.license n ok).prompt x.2 i (r.bought n i ok).1).contract
  unfold Fuse.day at hc
  rw [Round.day n] at hc
  exact hc

lemma wages {x : Tx o} (ok : OK n x) :
    Wages o n.val x.1 x.2 r.base :=
  h.stock.wages x.2 (r.admitted n ok) (h.chief n)

lemma plays {x : Tx o} (ok : OK n x) :
    Spent o (run j) (lot (stem n i x)) (r.actionField n i x) := by
  have hp := (h.wages n ok).play i (r.bought n i ok).1
  unfold Fuse.day at hp
  rw [Round.day n] at hp
  exact hp

lemma plays_signed (sign) {x : Tx o} (ok : OK n x) :
    Spent o (run j) (lot (keyAt n sign i x)) (signed sign (r.actionField n i x)) := by
  cases sign
  · exact h.plays n i ok
  · exact h.stock.companion h.tier (h.plays n i ok)

lemma drawn {x : Tx o} (ok : OK n x) :
    Drawn o n.val x.1 x.2 i (r.payment n i x) := by
  rw [r.payment_eq n i ok]
  exact h.stock.lay x.2 i (r.admitted n ok) (r.owes n i ok).1

lemma pledge {x : Tx o} (ok : OK n x) :
    Pledge o n.val x.1 x.2 i r.base (r.payment n i x) :=
  h.stock.pledge (r.admitted n ok) (h.chief n) (h.drawn n i ok)

open Appraiser.Test Place.Test

lemma bill_silence {p} (hp : Walk b p) (w l) {x : Tx o} (ok : OK n x) :
    r.one (.bill p hp w l) (r.payment n i x) = 0 := by
  have e := (h.pledge n i ok).bill hp w
  rw [billow, ite_eq_left univ_nonempty] at e
  rw [one, coeff, e]
  rfl

lemma host_silence {x : Tx o} (ok : OK n x) :
    r.one host (r.payment n i x) = 0 := by
  have e := (h.pledge n i ok).host
  rw [Round.day n] at e
  exact e

lemma partner {x : Tx o} (ok : OK n x) {k v}
    (spent : Spent o (run j) (lot k) v)
    (ne : r.two host (r.payment n i x) v ≠ 0) :
    k = stem n i x :=
  (h.pledge n i ok).match_key (by unfold Fuse.day; rw [Round.day n]; exact spent)
    (by rw [Round.day n]; exact ne)

lemma partner_name {x : Tx o} (ok : OK n x) {k v}
    (spent : Spent o (run j) (lot k) v)
    (ne : r.two host (r.payment n i x) v ≠ 0)
    {g} (name : Traces g k) :
    g = .wage n false i := by
  rw [h.partner n i ok spent ne] at name
  exact name.unique (wage_trace n false i ok)

lemma partner_visible {x y : Tx o} (ok : OK n x) (ok' : OK n y)
    (lx : LocalTag (dims.part i) x.2) (ly : LocalTag (dims.part i) y.2)
    (ne : r.two host (r.payment n i x) (r.actionField n i y) ≠ 0) :
    y = x :=
  local_unique n i ok' ok ly lx (h.partner n i ok (h.plays n i ok') ne)

lemma diagonal_support (T : Test b) (e : Edge n.val.kind)
    (k : Mask T.side) (x : k.val → Tx o)
    (ok : ∀ p, OK n (x p)) (loc : ∀ p, LocalTag p.val (x p).2)
    (ne : T.coeff o j r.base (fun p => r.actionField n (dims.hit e p.val) (x p)) univ ≠ 0) :
    x ∈ Set.range (diagonal k.val) := by
  have sz : #(univ : Finset k.val) = T.side.level Rung.order := by
    rw [card_univ, Fintype.card_coe]
    exact k.property
  have big := T.side.big
  let g (p : k.val) := lot (stem n (dims.hit e p.val) (x p))
  have ha := h.stock.assess univ g h.tier h.incumbent
    (fun p => h.plays n (dims.hit e p.val) (ok p))
    (by rw [sz]; change _ ≤ Rung.order; cases T.side <;> simp [Side.level])
  obtain ⟨c,a,z,agree⟩ := (T.assessment (card_pos.mp (by omega)) ha ne).2.2 sz
    (fun p _ => Option.some_ne_none _)
  have enough : Rung.order - 1 ≤ #k.val := by
    rw [k.property]
    cases T.side <;> simp [Side.level]
  exact diag_from_accord n k.val enough e x ok loc agree

end Sounding

open Scores

/-- The sounding principle: a nonzero aggregate coefficient on
non-debt letters can be witnessed by individual lots. -/
def Audible (r : Round o j) (T : Test b) (err u : Packet b.page) : Prop :=
  ∀ {d} (f : Fin d → Letter b.page j), Clean f →
    (r.sheet T err u).term d f ≠ 0 →
    ∃ (g : Fin d → Lot o.a) (v : Fin d → Packet b.page), (∀ i, Alias (f i) (g i)) ∧
      (∀ i, Spent o (run j) (g i) (v i)) ∧
      T.coeff o j u v univ ≠ 0

namespace Sounding
variable {r : Round o j} (h : Sounding r)
include h

lemma sparse {T err u}
    (captain : Captain o (run j) u) (witness : r.Audible T err u) :
    Scores.Sparse T.side (r.sheet T err u) ∧
    (Cold j u → ColdZero T.side (r.sheet T err u)) := by
  constructor
  · refine ⟨?_⟩
    intro d f hd clean ne
    obtain ⟨g,v,named,spent,hv⟩ := witness f clean ne
    obtain ⟨pos,le⟩ := mem_Icc.mp hd
    let : Nonempty (Fin d) := ⟨⟨0,pos⟩⟩
    have size : #(univ : Finset (Fin d)) = d := by simp
    obtain ⟨level,-,full⟩ := T.assessment univ_nonempty
      (h.stock.assess univ g h.tier captain spent (by rw [size]; exact le)) hv
    refine ⟨size ▸ level, fun eq plays => ?_⟩
    obtain ⟨_,_,_,a⟩ := full (size.trans eq) (fun i _ => (named i).spot (plays i))
    exact aligned a named plays
  · intro cold target d f hd clean many
    by_contra ne
    obtain ⟨g,v,named,spent,hv⟩ := witness f clean ne
    obtain ⟨pos,le⟩ := mem_Icc.mp hd
    let : Nonempty (Fin d) := ⟨⟨0,pos⟩⟩
    exact (T.assessment univ_nonempty
      (h.stock.assess univ g h.tier captain spent (by rw [card_univ, Fintype.card_fin]; exact le)) hv).2.1
        cold target (at_risk named many)

end Sounding

/-! ### Compact witnesses for fresh balance -/

open Appraiser.Test Place.Test

section
variable (n : Act b.page j) (i : Leg n.val.kind)

/-- The negative label of a launching transaction. -/
abbrev note (x : Tx o) : Stem o.a :=
  owed o n.val x.1 x.2 i

/-- The fresh code reader. -/
abbrev cashOut (x : Tx o) : Packet b.page → IOU :=
  readTT o (x.1.pod n.val) (n.val.ray i) (note n i x).x

abbrev HasBox (x : Tx o) (z : Packet b.page) : Prop :=
  Packs o (x.1.pod n.val) (note n i x).word z

omit [Place.Socket] in
lemma note_meet {s t v} (hv : MeetTag (dims.part i) v t) :
    note (o := o) n i (s,v) = note n i (s,t) := by
  unfold note owed
  simp only [key_meet n i s hv]

variable (r : Round o j)

-- e before x argument for readability

def missing (e : Edge n.val.kind) (x : Tx o) : Packet b.page :=
  r.edge fresh n e (univ.erase (dims.part i)) x

lemma fresh_one {x : Tx o} (ok : OK n x) :
    r.one fresh (r.payment n i x) =
      due o (.fresh n.val.date.val)
        (force o.rig r.base (lay o n.val x.1 x.2 i (r.owe n i x))) := by
  rw [r.payment_eq n i ok, day n]
  rfl

lemma redeem_one {x : Tx o} (ok : OK n x) :
    cashOut n i x (r.one fresh (r.payment n i x)) =
      DM o r.base n.val x.1 x.2 i (r.owe n i x) := by
  rw [r.fresh_one n i ok]
  rfl

lemma fresh_missing (e : Edge n.val.kind) (x : Tx o) :
    r.missing n i e x =
      due o (.fresh n.val.date.val) (jet o.rig r.base
        (wSeeds o r.base n.val x.1 x.2 e (fun p => r.buy n (dims.hit e p) x))
        (univ.erase (dims.part i))) := by
  rw [day n]
  rfl

lemma redeem_missing {s t v} (hv : MeetTag (dims.part i) v t)
    {e} (he : e ∈ around i) :
    cashOut n i (s,t) (r.missing n i e (s,v)) =
      WM o r.base n.val s v e (fun p => r.buy n (dims.hit e p) (s,v)) (dims.part i) := by
  have hit : dims.hit e (dims.part i) = i := (mem_filter.mp he).2
  rw [r.fresh_missing, WM, hit, cashOut, ← note_meet n i hv]
  rfl

variable {r}

lemma Sounding.box_one (h : Sounding r) {x : Tx o} (ok : OK n x) :
    HasBox n i x (r.one fresh (r.payment n i x)) := by
  rw [r.fresh_one n i ok]
  exact ((h.wages n ok).DM i (r.owes n i ok).1).packs

lemma Sounding.box_missing (h : Sounding r) {s t v} (ok : OK n (s,t))
    (hv : MeetTag (dims.part i) v t) {e} (he : e ∈ around i) :
    HasBox n i (s,t) (r.missing n i e (s,v)) := by
  have ok' : OK n (s,v) := ok
  have hit : dims.hit e (dims.part i) = i := (mem_filter.mp he).2
  have packed := ((h.wages n ok').WM e (dims.part i)
    (F := fun p => r.buy n (dims.hit e p) (s,v)) (fun _ => (r.bought n _ ok').1)).packs
  rw [hit] at packed
  rw [HasBox, ← note_meet n i hv, r.fresh_missing]
  exact packed

variable (r)

/-- Balance after reading out the packed contributions. -/
lemma balance_read {s t} (ok : OK n (s,t)) (loc : LocalTag (dims.part i) t) :
    cashOut n i (s,t) (r.one fresh (r.payment n i (s,t))) +
      (∑ e ∈ around i, fun z =>
        ∫ᶻ v : Tags b, if MeetTag (dims.part i) v t then
            cashOut n i (s,t) (r.missing n i e (s,v)) z else 0 ∂tabZ _) = 0 := by
  rw [r.redeem_one n i ok]
  refine Eq.trans ?_ ((r.clear n).even s i t ok loc)
  rw [arrears]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun e he => funext fun z => ?_)
  refine tabInt_congr fun v => ?_
  split
  · rename_i hv
    exact congrFun (r.redeem_missing n i hv he) z
  · rfl

end

end Round

end

/-!
## Test calculus

The rules needed for a captain, simultaneously for all tests,
on directions in fresh chalets. `Calculus` separates the later
thermodynamic certification of these rules from their use in
the accounting.

Besides symmetry, slot linearity and the pricing of Taylor
coefficients, the rules include slot linearity for tablet sums
and the simultaneous version (`multi`). We will need these rules
for the hyperfinite lot refinements, and for payment identities.

Then the main accounting argument for the prediction. Assuming
capitalization (`Capital`), local balance (`Balance`) and quiet and
residual hypotheses with our guess:
* we can fully fund the appraisal experiment (`Capital.experiment`);
* we can settle the receipts (`Capital.settle`), via transaction
  diagonal and partner calculations;
* an experiment that settles yields exactly the prediction
  (`Experiment.prediction`, `Capital.estimate`).

We still owe all of these premises, to be discharged using
office resources.
-/

section

open ZoomCalc Place Aurora Microwave Trade
open scoped Classical ZoomCalc.Tablet
open Finset

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

section
variable (o : Office b) (j : ℕ)

abbrev Dir := Chalet o (run j) (.fresh j)

/-- A table of directions whose readings are jointly liftable. -/
structure Reel {A R : Type} [Reps A R] (f : A → Packet b.page) : Prop where
  dir (x) : Dir o j (f x)
  lift : LiftsPacket f

variable (T : Test b) (u : Packet b.page)

/-- Positive-degree Taylor sum. -/
def series (d : Packet b.page) (n : ℕ) : Packet b.page :=
  ∑ k ∈ Icc 1 n, (k.factorial : K)⁻¹ •
    T.coeff o j u (fun _ : Fin k => d) univ

structure Rules : Prop where
  reindex {I J : Type} [Finite I] [Finite J] {f : I → _} {g : J → _}
      {s : Finset I} {t : Finset J} (e : s ≃ t) :
    (∀ i, Dir o j (f i)) → (∀ i, Dir o j (g i)) → (∀ i, f i.val = g (e i).val) →
    T.coeff o j u f s = T.coeff o j u g t
  flip {I : Type} [Finite I] {f : I → _} {s : Finset I} :
    companion u = u → s.Nonempty → (∀ i, Dir o j (f i)) →
    T.coeff o j u (fun i => companion (f i)) s = companion (T.coeff o j u f s)
  add {I : Type} [Finite I] [DecidableEq I] {f : I → _} {s : Finset I} {i : I} {v w} :
    (∀ i, Dir o j (f i)) → i ∈ s → Dir o j v → Dir o j w →
    T.coeff o j u (Function.update f i (v+w)) s =
      T.coeff o j u (Function.update f i v) s + T.coeff o j u (Function.update f i w) s
  lifts {I : Type} [Finite I] {A R : Type} [Reps A R] [Tabular A] [Nonempty R]
      {f : I → A → _} {s : Finset I} :
    s.Nonempty → (∀ i, Reel o j (f i)) →
    LiftsPacket (fun x => T.coeff o j u (fun i => f i x) s)
  ride {I : Type} [Finite I] [DecidableEq I] {f : I → _} {s : Finset I} {i : I}
      {A R : Type} [Reps A R] [Tabular A] [Nonempty R] {w : A → _} :
    (∀ i, Dir o j (f i)) → i ∈ s → Reel o j w → f i = packetSum w →
    T.coeff o j u f s =
      packetSum fun x => T.coeff o j u (Function.update f i (w x)) s
  multi {I : Type} [Fintype I] {A R : I → Type}
      [∀ i, Reps (A i) (R i)] [∀ i, Tabular (A i)] [∀ i, Nonempty (R i)]
      {f : I → _} {w : ∀ i, A i → _} :
    Nonempty I → (∀ i, Dir o j (f i)) → (∀ i, Reel o j (w i)) →
    (∀ i, f i = packetSum (w i)) →
    T.coeff o j u f univ =
      packetSum fun x : (∀ i, A i) => T.coeff o j u (fun i => w i (x i)) univ
  price {I : Type} [Finite I] {f : I → _} {s : Finset I} {p : I → ℝ} :
    s.Nonempty → (∀ i, Dir o j (f i)) → (∀ i, Price (p i) (f i)) →
    Price ((∑ i ∈ s, p i) - (s.card+1)*b.f - 3*b.tiny) (T.coeff o j u f s)
  delta {I : Type} [Finite I] {f : I → _} {s : Finset I} {p : I → ℝ} {q u'} :
    s.Nonempty → (∀ i, Dir o j (f i)) → (∀ i, Price (p i) (f i)) →
    Captain o (run j) u' → Price q (u-u') →
    Price (q + (∑ i ∈ s, p i) - (s.card+1)*b.f - 3*b.tiny)
      (T.coeff o j u f s - T.coeff o j u' f s)
  taylor {q d} (n : ℕ) : Dir o j d → Price q d → b.f ≤ q →
    Price (((n+1 : ℕ) : ℝ)*q - (((n+1 : ℕ) : ℝ)+1)*b.f - 3*b.tiny)
      (T.value o j (u+d) - T.value o j u - series o j T u d n)

structure Calculus : Prop where
  zero : Dir o j 0
  dir_add {v w} : Dir o j v → Dir o j w → Dir o j (v+w)
  dir_flip {v} : Dir o j v → Dir o j (companion v)
  const {A R : Type} [Reps A R] {v} : Dir o j v → Reel o j (fun _ : A => v)
  rules {v} : Captain o (run j) v → ∀ t, Rules o j t v

end

section
variable {v w : Packet b.page}
variable {A R : Type} [Reps A R] {f : A → Packet b.page}

lemma Reel.pull {B S : Type} [Reps B S] (hf : Reel o j f) {g : B → A} (hg : Lifts g) :
    Reel o j (fun y => f (g y)) :=
  ⟨fun _ => hf.dir _, lifts_pullback hf.lift hg⟩

namespace Calculus
variable (h : Calculus o j)
include h

lemma dir_sum {I : Type} {s : Finset I} {f : I → _}
    (hf : ∀ i ∈ s, Dir o j (f i)) : Dir o j (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => h.dir_add) h.zero hf

lemma reel_select (hf : Reel o j f) {p : A → Prop} [DecidablePred p] (hp : Lifts p) :
    Reel o j (fun x => if p x then f x else 0) where
  lift := lifts_select hp hf.lift
  dir x := by split; exact hf.dir _; exact h.zero

lemma reel_flip (hf : Reel o j f) : Reel o j (fun x => companion (f x)) :=
  ⟨fun x => h.dir_flip (hf.dir x), lifts_flip hf.lift⟩

end Calculus
end

/-- A function linear for sums and reels staying in the direction class. -/
structure Pipe (o : Office b) (j : ℕ) (f : Packet b.page → Packet b.page) : Prop where
  add {v w} : Dir o j v → Dir o j w → f (v+w) = f v + f w
  lifts {A R : Type} [Reps A R] [Tabular A] [Nonempty R] {w : A → _} :
    Reel o j w → LiftsPacket (fun x => f (w x))
  tab {A R : Type} [Reps A R] [Tabular A] [Nonempty R] {w : A → _} :
    Reel o j w → Dir o j (packetSum w) →
    f (packetSum w) = packetSum (fun x => f (w x))

namespace Pipe
variable {f g : Packet b.page → Packet b.page}

lemma plus (hf : Pipe o j f) (hg : Pipe o j g) :
    Pipe o j (fun x => f x + g x) where
  add hv hw := by rw [hf.add hv hw, hg.add hv hw]; exact add_add_add_comm ..
  lifts hw := (hf.lifts hw).add (hg.lifts hw)
  tab hw d := by rw [hf.tab hw d, hg.tab hw d, tab_add]

lemma zero (hf : Pipe o j f) (h : Calculus o j) : f 0 = 0 := by
  have := hf.add h.zero h.zero
  rw [zero_add] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

lemma sum (hf : Pipe o j f) (h : Calculus o j) {I : Type} {s : Finset I} {v : I → _}
    (hv : ∀ i ∈ s, Dir o j (v i)) : f (∑ i ∈ s, v i) = ∑ i ∈ s, f (v i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using hf.zero h
  | @insert i s hi ih =>
    rw [forall_mem_insert] at hv
    rw [sum_insert hi, sum_insert hi, hf.add hv.1 (h.dir_sum hv.2), ih hv.2]

lemma witness (hf : Pipe o j f)
    {A R : Type} [Reps A R] [Tabular A] [Nonempty R] {w : A → _}
    (hw : Reel o j w) {v} (hv : Dir o j v) (e : v = packetSum w)
    (ne : f v ≠ 0) :
    ∃ x, f (w x) ≠ 0 := by
  by_contra! hz
  subst v
  exact ne ((hf.tab hw hv).trans (tab_zero hz))

end Pipe

namespace Rules
open Function

variable {T : Test b} {u : Packet b.page} (rules : Rules o j T u) (h : Calculus o j)
include rules h
variable {I : Type} [Finite I] {f : I → Packet b.page} {s : Finset I}

lemma slot [DecidableEq I] (hf : ∀ i, Dir o j (f i)) {i} (hi : i ∈ s) :
    Pipe o j (fun x => T.coeff o j u (update f i x) s) where
  add := rules.add hf hi
  lifts {A} {_} _ _ _ {w} hw := by
    refine rules.lifts (f := fun l x => update f i (w x) l) ⟨_,hi⟩ fun l => ?_
    by_cases e : l = i
    · subst l
      simpa only [update_self]
    · simp only [update_of_ne e]
      exact h.const (hf _)
  tab hw d := by
    rw [rules.ride _ hi hw (update_self ..)]
    · simp only [update_idem]
    · intro l
      by_cases e : l = i
      · subst l
        rw [update_self]
        exact d
      · rw [update_of_ne e]
        exact hf _

lemma slots_ne (hf : ∀ i, Dir o j (f i)) (ne : T.coeff o j u f s ≠ 0)
    (i) (hi : i ∈ s) : f i ≠ 0 := by
  intro hi'
  have := (rules.slot h hf hi).zero h
  rw [← hi', update_eq_self] at this
  exact ne (this.trans hi')

lemma pipe {i} (hi : i ∈ s) (w : Packet b.page → I → Packet b.page)
    (at_slot : ∀ x, w x i = x)
    (elsewhere : ∀ l, l ≠ i → Dir o j (w 0 l) ∧ ∀ x, w x l = w 0 l) :
    Pipe o j (fun x => T.coeff o j u (w x) s) := by
  have hd (l) : Dir o j (w 0 l) := by
    by_cases e : l = i
    · rw [e, at_slot]
      exact h.zero
    · exact (elsewhere l e).1
  have hs (x) : update (w 0) i x = w x := by
    funext l
    by_cases e : l = i
    · rw [e, update_self, at_slot]
    · exact (update_of_ne e ..).trans ((elsewhere l e).2 x).symm
  simpa only [hs] using rules.slot h hd hi

end Rules

namespace Round
variable {r : Round o j} (h : Calculus o j) (c : Captain o (run j) r.base)
include h c
variable (T : Test b)

lemma pipe_one : Pipe o j (r.one T) :=
  (h.rules c T).pipe h (mem_univ ()) (fun x _ => x) (fun _ => rfl)
    (by rintro ⟨⟩ ne; exact (ne rfl).elim)

lemma pipe_two_left {v} (hv : Dir o j v) : Pipe o j (fun x => r.two T x v) :=
  (h.rules c T).pipe h (mem_univ true) (fun x p => bif p then x else v) (fun _ => rfl)
    (by rintro (_|_) ne; exact ⟨hv,fun _ => rfl⟩; exact (ne rfl).elim)

lemma pipe_two_right {v} (hv : Dir o j v) : Pipe o j (r.two T v) :=
  (h.rules c T).pipe h (mem_univ false) (fun x p => bif p then v else x) (fun _ => rfl)
    (by rintro (_|_) ne; exact (ne rfl).elim; exact ⟨hv,fun _ => rfl⟩)

lemma pipe_recovery (first : Dir o j r.first) : Pipe o j (r.recovery T) := by
  unfold recovery
  by_cases he : T.side = .host
  · simp only [ite_eq_left he]
    exact (pipe_one h c T).plus (pipe_two_left h c T first)
  · simpa only [ite_eq_right he, add_zero] using pipe_one h c T

lemma flip_one {v} (hv : Dir o j v) :
    r.one T (companion v) = companion (r.one T v) :=
  (h.rules c T).flip r.grant.inc.real univ_nonempty (fun _ => hv)

lemma flip_two {v w} (hv : Dir o j v) (hw : Dir o j w) :
    r.two T (companion v) (companion w) = companion (r.two T v w) := by
  rw [two, show (fun p => bif p then companion v else companion w) =
    (fun p => companion (bif p then v else w)) from funext (by rintro (_|_) <;> rfl)]
  exact (h.rules c T).flip r.grant.inc.real univ_nonempty (by rintro (_|_); exact hw; exact hv)

lemma flip_recovery (first : Dir o j r.first) (real : companion r.first = r.first)
    {v} (hv : Dir o j v) :
    r.recovery T (companion v) = companion (r.recovery T v) := by
  rw [recovery, recovery, flip_add, flip_one h c T hv]
  split
  · rw [← flip_two h c T hv first, real]
  · rw [flip_zero]

end Round

/-! ### Finite expansions -/

lemma Calculus.reel_fin (h : Calculus o j) {n : ℕ} {f : Fin n → Packet b.page}
    (hf : ∀ i, Dir o j (f i)) : Reel o j f where
  dir := hf
  lift := .index (p := fun (z : Fin n × Site _) i => f i z.2.1 z.2.2)
    (.pi fun i => (h.const (hf i)).lift) (.fst .id)

omit [Place.Socket] in
lemma tab_fintype [GenericTheory] {m : Menu} {A R : Type} [Reps A R] [Tabular A] [Fintype A]
    (f : A → Packet m) : packetSum f = ∑ x, f x := by
  funext a z
  rw [packetSum, tabInt_fintype, Finset.sum_apply, Finset.sum_apply]

lemma Rules.expand [GenericTheory]
    {T : Test b} {u} (rules : Rules o j T u) (h : Calculus o j)
    {X : Type} [Fintype X] [Nonempty X]
    {f : X → Packet b.page} (hf : ∀ x, Dir o j (f x))
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    T.coeff o j u (fun _ : I => ∑ x, f x) univ =
      ∑ g : I → X, T.coeff o j u (fun i => f (g i)) univ := by
  let e := (Fintype.equivFin X).symm
  let : Nonempty (Fin (Fintype.card X)) := (inferInstance : Nonempty X).map e.symm
  have hslot : ∑ x, f x = packetSum (fun i => f (e i)) := by
    rw [tab_fintype, Equiv.sum_comp e]
  rw [rules.multi ‹Nonempty I› (fun _ => h.dir_sum (fun x _ => hf x))
      (fun _ => h.reel_fin (fun i => hf (e i))) (fun _ => hslot), tab_fintype]
  exact Fintype.sum_equiv ((Equiv.refl I).arrowCongr e) _ _ (fun _ => rfl)

/-! ### Lot witnesses -/

open Scores Fuse

/-- Every nonzero particle is explained by an issued lot with
its play readout. We require particles only for non-debt letters. -/
def Explained (o : Office b) {j} (g : Letter b.page j) (v : Packet b.page) : Prop :=
  v ≠ 0 → ∃ l, Alias g l ∧ Spent o (run j) l v

def Particles (o : Office b) {j} (g : Letter b.page j) (v : Packet b.page) : Prop :=
  ∃ (t : Tablet) (w : t → Packet b.page), Reel o j w ∧
    v = packetSum w ∧ ∀ x, Explained o g (w x)

lemma Calculus.particle_of_explained [GenericTheory] (h : Calculus o j)
    {g : Letter b.page j} {v} (hv : Dir o j v) (hgv : Explained o g v) : Particles o g v :=
  ⟨Tablet.mk Unit _, fun _ => v, h.const hv, by
    change v = packetSum (fun _ : Unit => v)
    rw [tab_fintype]; simp, fun _ => hgv⟩

lemma Calculus.audible (h : Calculus o j) {r : Round o j} (T : Test b) {u err}
    (c : Captain o (run j) u)
    (dr : ∀ g, Dir o j (r.direction err g))
    (hp : ∀ g, g ≠ .debt → Particles o g (r.direction err g)) :
    r.Audible T err u := by
  intro d f clean ne
  choose t w reel eq explains using fun i => hp (f i) (clean i)
  by_cases nz : Nonempty (Fin d)
  · have n : packetSum (fun x : ∀ i, t i =>
        T.coeff o j u (fun i => w i (x i)) univ) ≠ 0 := by
      rw [← (h.rules c T).multi nz (fun i => dr (f i)) reel eq]
      exact ne
    obtain ⟨x,hx⟩ : ∃ x : ∀ i, t i, T.coeff o j u (fun i => w i (x i)) univ ≠ 0 :=
      by_contra fun hn => n (tab_zero fun x => by_contra fun h => hn ⟨x,h⟩)
    have slot := (h.rules c T).slots_ne h (fun i => (reel i).dir (x i)) hx
    choose g name spent using fun i => explains i _ (slot i (mem_univ _))
    exact ⟨g,_, name, spent, hx⟩
  · have := not_nonempty_iff.mp nz
    exact ⟨isEmptyElim,_, isEmptyElim, isEmptyElim, ne⟩

/-! ### Appraising a list of directions -/

namespace Round

/-- A fully funded experiment. To appraise, this will be used with
the error in a guessed-field decomposition. -/
structure Experiment (r : Round o j) (err : Packet b.page) : Prop
    extends Calculus o j, Sounding r, Scale b j where
  dir (g) : Dir o j (r.direction err g)
  cost (g) : Price (b.pay j (g.fund.cost Rung.order)) (r.direction err g)
  particles (g) : g ≠ .debt → Particles o g (r.direction err g)
  widen {u} : Incumbent o j u → Captain o (run j) u

namespace Experiment

variable {r : Round o j} (T : Test b)

omit [Place.Socket] [E.Size] in
lemma pay_weight {d : ℕ} (f : Fin d → Letter b.page j) :
    ∑ i, b.pay j ((f i).fund.cost Rung.order) = b.pay j (weight f) :=
  (sum_mul _ _ _).symm

variable {err u : Packet b.page} (h : Experiment r err)
include h

lemma symmetric (c : Captain o (run j) u) : (r.sheet T err u).Symmetric := by
  intro _ _ _ _ _ _ _ _ e same
  exact (h.rules c T).reindex e (fun _ => h.dir _) (fun _ => h.dir _)
    (fun i => congrArg _ (same i))

lemma funded (c : Captain o (run j) u) :
    Scores.Funded (b.pay j) (r.sheet T err u) := by
  intro d hd f
  obtain ⟨pos,le⟩ := mem_Icc.mp hd
  have price := (h.rules c T).price (univ_nonempty_iff.mpr ⟨⟨0,pos⟩⟩)
    (fun i => h.dir (f i)) (fun _ => h.cost _)
  rw [pay_weight, card_univ, Fintype.card_fin] at price
  exact price.mono (h.charge le _)

lemma nearby (c : Captain o (run j) u) {u' q}
    (c' : Captain o (run j) u') (near : Price (b.pay j q) (u-u')) :
    Close (b.pay j) q (r.sheet T err u) (r.sheet T err u') := by
  intro d hd f
  obtain ⟨pos,le⟩ := mem_Icc.mp hd
  have delta := (h.rules c T).delta (univ_nonempty_iff.mpr ⟨⟨0,pos⟩⟩)
    (fun i => h.dir (f i)) (fun _ => h.cost _) c' near
  rw [pay_weight, card_univ, Fintype.card_fin] at delta
  exact delta.mono (h.charge_delta le _ _)

/-- The non-debt sparsity rules, via elementary lot witnesses. -/
lemma support (c : Captain o (run j) u) :
    Scores.Sparse T.side (r.sheet T err u) ∧
    (Cold j u → ColdZero T.side (r.sheet T err u)) :=
  h.sparse c (h.audible T c h.dir h.particles)

/-- Alphabet Taylor sum predicts the block receipt. Besides our
test at `u`, we also compare with the tests at the incumbent
and its erasure. -/
lemma forecast (c : Captain o (run j) u)
    (near : Price (b.pay j 1.999) (u - r.base)) :
    Price (b.pay j (T.side.limit Rung.order))
      (weighted Rung.order (r.sheet T err u).term - (r.sheet T err r.base).receipt T.side) := by
  obtain ⟨cold,hc,zero,low⟩ := r.grant.erase
  have c' := h.widen hc
  exact Scores.prediction h.pay_mono (h.symmetric T h.incumbent)
    (h.support T h.incumbent).1 (h.support T c).1
    (h.funded T h.incumbent) ((h.support T c').2 zero)
    (h.nearby T h.incumbent c' low) (h.nearby T c h.incumbent near)

variable [GenericTheory]

lemma expansion (c : Captain o (run j) u) :
    series o j T u (∑ g, r.direction err g) Rung.order =
      weighted Rung.order (r.sheet T err u).term := by
  let : Nonempty (Letter b.page j) := ⟨.debt⟩
  refine sum_congr rfl fun k hk => ?_
  let : Nonempty (Fin k) := ⟨⟨0,(mem_Icc.mp hk).1⟩⟩
  rw [(h.rules c T).expand h.toCalculus h.dir]
  rfl

lemma paid (c : Captain o (run j) u)
    (near : Price (b.pay j 1.999) (u - r.base)) :
    Price (b.pay j (T.side.limit Rung.order))
      (T.value o j (u + ∑ g, r.direction err g) - T.value o j u -
        (r.sheet T err r.base).receipt T.side) := by
  have tay := (h.rules c T).taylor Rung.order (h.dir_sum (s := univ) (fun g _ => h.dir g))
    (.sum fun _ _ => (h.cost _).mono (h.pay_mono (Fund.le_cost _ order_big))) h.one
  rw [h.expansion T c] at tay
  exact (tay.mono (h.remainder _)).sub_trans (h.forecast T c near)

lemma prediction (c : Captain o (run j) u) (q : Quiet o j u)
    (near : Price (b.pay j 1.999) (u - r.base)) (settle : r.Settlement) :
    Prediction o j r.base r.stars r.esc (u + ∑ g, r.direction err g) := by
  refine r.prediction_of_tests q fun T => ?_
  rw [← settle.exact_receipt T err]
  exact h.paid T c near

end Experiment

/-! ### Capitalization -/

/-- Resources of an actual round. These are enough for
`Experiment` once the residual analysis on the prediction inputs
is supplied, and enough for `Settlement` once local balance is supplied. -/
structure Capital (r : Round o j) : Prop extends Calculus o j, Sounding r, Scale b j where
  launch : Launch o j r.base r.stars r.esc
  first_sum : r.first = ∑ g, r.field g
  field_dir (g) : Dir o j (r.field g)
  field_price (g) : Price (b.pay j ((Letter.play g).fund.cost Rung.order)) (r.field g)
  action_reel (n i) : Reel o j (r.actionField n i)
  action_off (n i) {x} : ¬ OK n x → r.actionField n i x = 0
  payment_reel (n i) : Reel o j (r.payment n i)
  stake_dir (n i) : Dir o j (r.stake n i)
  stars_split (d p) : Particles o (.play (.star d p)) (r.night d p)
  stars_clean (short d) (k : Mask (Test.side (b := b) (.stress short))) :
    r.starTerm (.stress short) d k.val = 0
  widen {u} : Incumbent o j u → Captain o (run j) u

/-- Error decomposition and pricing. -/
structure Residual (o : Office b) (j : ℕ) (err : Packet b.page) : Prop where
  dir : Dir o j err
  off : off o err = 0
  parts : err = ∑ f : Fault b.page j, keep (.singleton f.val) err
  price (f : Fault b.page j) : Price (b.pay j 1.998) (keep (.singleton f.val) err)

namespace Capital
variable {r : Round o j} (h : Capital r)
include h

/-- Local-visible field table. -/
lemma reel_action_visible (n i) :
    Reel o j (visible (dims.part i) (r.actionField n i)) :=
  h.reel_select (h.action_reel n i) (lifts_local _ (.snd .id))

lemma action_seen (n i) {x}
    (ne : visible (dims.part i) (r.actionField n i) x ≠ 0) :
    OK n x ∧ LocalTag (dims.part i) x.2 ∧
    visible (dims.part i) (r.actionField n i) x = r.actionField n i x := by
  unfold visible at *
  by_cases hx : LocalTag (dims.part i) x.2
  · rw [ite_eq_left hx] at ne ⊢
    exact ⟨by_contra fun hn => ne (h.action_off n i hn), hx, rfl⟩
  · exact (ne (ite_eq_right hx)).elim

lemma wage_particles (n sign i) :
    Particles o (.play (.wage n sign i)) (signed sign (r.wage n i)) := by
  let f := visible (dims.part i) (r.actionField n i)
  refine ⟨Tablet.mk (Tx o) _, fun x => signed sign (f x), ?_, ?_, ?_⟩
  · cases sign
    · exact h.reel_action_visible n i
    · exact h.reel_flip (h.reel_action_visible n i)
  · cases sign
    · rfl
    · exact flip_tab f
  · intro x ne
    beta_reduce at ne ⊢
    have fx : f x ≠ 0 := fun hz => ne (by rw [hz]; cases sign; rfl; exact flip_zero)
    obtain ⟨ok,-,hx⟩ := h.action_seen n i fx
    rw [show f x = _ from hx]
    exact ⟨_, .play (wage_trace n sign i ok), h.plays_signed n i sign ok⟩

lemma field_particles (g) :
    Particles o (.play g) (r.field g) := by
  cases g
  · exact h.stars_split _ _
  · exact h.wage_particles _ _ _

lemma residual {err} (q : Residual o j err) (g : Fault b.page j) :
    Spent o (run j) ⟨g.val, none⟩ (keep (.singleton g.val) err) :=
  h.stock.residual h.tier q.dir q.off _ g.property

lemma experiment [GenericTheory] {err} (q : Residual o j err) : Experiment r err where
  toCalculus := h.toCalculus
  toSounding := h.toSounding
  toScale := h.toScale
  widen := h.widen
  dir
    | .debt => h.launch.debt
    | .error g => (h.residual q g).chalet
    | .play g => h.field_dir g
  cost
    | .debt => h.launch.debt_price
    | .error g => q.price g
    | .play g => h.field_price g
  particles
    | .debt, ne => (ne rfl).elim
    | .error g, _ => h.particle_of_explained (h.residual q g).chalet
        (fun _ => ⟨_, .error .., h.residual q g⟩)
    | .play g, _ => h.field_particles g

lemma estimate [GenericTheory] {v w}
    (g : Guess o j r.base r.stars r.esc v w)
    (res : Residual o j (w - r.first))
    (q : Quiet o j v) (settle : r.Settlement) :
    Prediction o j r.base r.stars r.esc (v + w + r.cash) := by
  have hp := (h.experiment res).prediction g.cap q g.vprice settle
  rw [Letter.sum] at hp
  simp only [direction, ← res.parts, ← h.first_sum, add_sub_cancel] at hp
  rwa [add_assoc, add_comm w]

/-! ### Recovery: gathering the debt -/

open Appraiser.Test Place.Test

lemma first_fee (T) {w} (hw : Dir o j w) :
    r.two T w r.first = ∑ g, r.two T w (r.field g) := by
  rw [h.first_sum]
  exact (pipe_two_right h.toCalculus h.incumbent T hw).sum h.toCalculus
    (fun g _ => h.field_dir g)

lemma pipe (T) : Pipe o j (r.recovery T) :=
  pipe_recovery h.toCalculus h.incumbent T h.launch.hp

lemma recovered_lifts (T n i) : LiftsPacket (r.recovered T n i) :=
  lifts_visible _ ((h.pipe T).lifts (h.payment_reel n i))

lemma recovery_stake (T n i) :
    r.recovery T (r.stake n i) = packetSum (r.recovered T n i) := by
  have vis : Reel o j (visible (dims.part i) (r.payment n i)) :=
    h.reel_select (h.payment_reel n i) (lifts_local _ (.snd .id))
  refine ((h.pipe T).tab vis (h.stake_dir n i)).trans ?_
  refine tab_congr fun x => ?_
  unfold recovered visible
  split
  · rfl
  · exact (h.pipe T).zero h.toCalculus

lemma recovery_both (T) {w} (hw : Dir o j w) :
    r.recovery T (both w) = both (r.recovery T w) :=
  ((h.pipe T).add hw (h.dir_flip hw)).trans (by
    rw [flip_recovery h.toCalculus h.incumbent T h.launch.hp h.launch.hp_real hw]
    rfl)

lemma recovery_tab [GenericTheory] (T) :
    r.recovery T r.cash = both (∑ n, ∑ i, packetSum (r.recovered T n i)) := by
  rw [r.cash_eq (fun n i => (h.payment_reel n i).lift)]
  have hd : ∀ n ∈ univ, Dir o j (∑ i, r.stake n i) :=
    fun _ _ => h.dir_sum (fun _ _ => h.stake_dir _ _)
  rw [h.recovery_both T (h.dir_sum hd), (h.pipe T).sum h.toCalculus hd]
  refine congrArg both (sum_congr rfl fun n _ => ?_)
  rw [(h.pipe T).sum h.toCalculus (fun _ _ => h.stake_dir _ _)]
  exact sum_congr rfl fun _ _ => h.recovery_stake ..

/-! ### Partnering -/

section
variable (n : Act b.page j) (i : Leg n.val.kind) {x} (ok : OK n x)
include ok

/-- The aggregate play paying with a debt must have the debt's leg. -/
lemma paying_leg (g) (ne : r.two host (r.payment n i x) (r.field g) ≠ 0) :
    g = .wage n false i := by
  obtain ⟨t,f,hf,eq,ex⟩ := h.field_particles g
  have p := pipe_two_right h.toCalculus h.incumbent host ((h.payment_reel n i).dir x)
  obtain ⟨y,ny⟩ := p.witness hf (h.field_dir g) eq ne
  obtain ⟨l,name,spent⟩ := ex y (fun hz => ny (by rw [hz]; exact p.zero h.toCalculus))
  obtain ⟨_,rfl,key⟩ := name.key
  exact h.partner_name n i ok spent ny key

lemma fixed_leg :
    r.two host (r.payment n i x) r.first =
      r.two host (r.payment n i x) (r.wage n i) := by
  rw [h.first_fee host ((h.payment_reel n i).dir x)]
  rw [sum_eq_single_of_mem (.wage n false i) (mem_univ _)]
  · rfl
  · exact fun g _ hg => by_contra fun ne => hg (h.paying_leg n i ok g ne)

lemma partner_action [GenericTheory] (loc : LocalTag (dims.part i) x.2) :
    r.two host (r.payment n i x) r.first =
      r.two host (r.payment n i x) (r.actionField n i x) := by
  have p := pipe_two_right h.toCalculus h.incumbent host ((h.payment_reel n i).dir x)
  rw [h.fixed_leg n i ok, wage,
    p.tab (h.reel_action_visible n i) (h.field_dir (.wage n false i)),
    tab_single x]
  · rw [visible, ite_eq_left loc]
  · intro y hy
    by_contra ne
    obtain ⟨oy,ly,eq⟩ := h.action_seen n i (x := y) (fun hz => ne (by
      rw [hz]; exact p.zero h.toCalculus))
    rw [eq] at ne
    exact hy (h.partner_visible n i ok oy loc ly ne)

lemma host_fee [GenericTheory] (loc : LocalTag (dims.part i) x.2) :
    r.recovery host (r.payment n i x) =
      KS o r.base n.val x.1 x.2 i (r.owe n i x) (r.buy n i x) := by
  rw [recovery, h.host_silence n i ok, zero_add,
    ite_eq_left (show side (b := b) host = .host from rfl),
    h.partner_action n i ok loc,
    r.payment_eq n i ok, KS, day n]
  rfl

end

/-! ### Diagonal calculation

A wage edge term is a coefficient on the mask. We restrict its
direction array to the mask, expand all those slots as sums over
visible transactions, and call this the wide table.

* `spread`: edge award is a sum over the wide table;
* `within`: the table is supported on the diagonal;
* `on_diagonal`: its value there, identified by visibility.
-/

section
variable (T : Test b) (n : Act b.page j) (e : Edge n.val.kind) (k : Mask T.side)

omit h [Place.Socket] [E.Size] in
lemma kbound : Rung.order - 1 ≤ #k.val := by
  rw [k.property]
  cases T.side <;> simp [Side.level]

omit h [Place.Socket] [E.Size] in
lemma kne : k.val.Nonempty := by
  rw [← card_pos, k.property]
  exact lt_of_lt_of_le (by decide) T.side.big

lemma edge_lifts : LiftsPacket (r.edge T n e k.val) :=
  (h.rules h.incumbent T).lifts (kne T k) (fun p => h.action_reel n (dims.hit e p))

lemma edge_off {x : Tx o} (hx : ¬ OK n x) :
    r.edge T n e k.val x = 0 := by
  by_contra ne
  obtain ⟨p,hp⟩ := kne T k
  exact (h.rules h.incumbent T).slots_ne h.toCalculus
    (fun p => (h.action_reel n (dims.hit e p)).dir x) ne p hp (h.action_off _ _ hx)

section
variable (r)

/-- Edge field in one visible transaction. -/
def atom (p : Part) : Tx o → Packet b.page :=
  visible (dims.part (dims.hit e p)) (r.actionField n (dims.hit e p))

/-- Wide table of independent transactions. -/
def wide (y : k.val → Tx o) : Packet b.page :=
  T.coeff o j r.base (fun p => atom r n e p.val (y p)) univ

end

lemma atom_reel (p) : Reel o j (atom r n e p) :=
  h.reel_action_visible _ _

omit h in
lemma atom_show (p x) :
    r.actionField n (dims.hit e p) x = atom r n e p (showTo p x) := by
  rw [atom, visible, dims.part_hit, ite_eq_left (showTo_local p x)]
  simpa only [dims.part_hit] using (r.actionField_showTo n (dims.hit e p) x).symm

lemma restrict {v : Part → _} {w : k.val → _}
    (dv : ∀ p, Dir o j (v p)) (dw : ∀ p, Dir o j (w p)) (eq : ∀ p, v p.val = w p) :
    T.coeff o j r.base v k.val = T.coeff o j r.base w univ :=
  (h.rules h.incumbent T).reindex (Equiv.subtypeUnivEquiv (fun _ => mem_univ _)).symm
    dv dw eq

lemma on_diagonal (x) :
    r.edge T n e k.val x = wide r T n e k (diagonal k.val x) :=
  h.restrict T k (fun _ => (h.action_reel _ _).dir x)
    (fun _ => (h.atom_reel _ _ _).dir _) (fun _ => atom_show _ _ _ _)

lemma wage_dir (i) : Dir o j (r.wage n i) :=
  h.field_dir (.wage n false i)

lemma spread : r.wageTerm T n false e k.val = packetSum (wide r T n e k) := by
  have hv (p) := h.wage_dir n (dims.hit e p)
  refine (h.restrict T k hv (fun p => hv p.val) (fun _ => rfl)).trans ?_
  exact (h.rules h.incumbent T).multi (kne T k).to_subtype
    (fun _ => hv _) (fun _ => h.atom_reel _ _ _) (fun _ => rfl)

lemma within (y) (ne : wide r T n e k y ≠ 0) :
    y ∈ Set.range (diagonal k.val) := by
  unfold wide at ne
  have slots := (h.rules h.incumbent T).slots_ne h.toCalculus
    (f := fun p : k.val => atom r n e p.val (y p)) (s := univ)
    (fun p => (h.atom_reel n e p.val).dir _) ne
  have got (p : k.val) := h.action_seen n (dims.hit e p.val) (x := y p) (slots p (mem_univ _))
  refine h.diagonal_support n T e k y (fun p => (got p).1)
    (fun p => by simpa only [dims.part_hit] using (got p).2.1) ?_
  rw [← funext (fun p => (got p).2.2)]
  exact ne

lemma award [GenericTheory] :
    r.wageTerm T n false e k.val = packetSum (r.edge T n e k.val) := by
  rw [h.spread T n e k]
  exact (tab_inj (lifts_diagonal _) (diagonal_injective _ (kbound T k))
    (h.edge_lifts T n e k) (h.on_diagonal T n e k)
    (fun y hy => by_contra fun ne => hy (h.within T n e k y ne))).symm

lemma award_flip :
    r.wageTerm T n true e k.val = companion (r.wageTerm T n false e k.val) :=
  (h.rules h.incumbent T).flip r.grant.inc.real (kne T k) (fun _ => h.wage_dir _ _)

lemma edge_diag [GenericTheory] :
    ∑ sign, r.wageTerm T n sign e k.val = both (packetSum (r.edge T n e k.val)) := by
  rw [Fintype.sum_bool, add_comm, h.award_flip T n e k, h.award T n e k]
  rfl

end
end Capital

open Appraiser.Test Place.Test

/-- At a visible eligible transaction the debt balances the sum
of edges around it over invisible tag fibers. -/
def Balance (r : Round o j) : Prop :=
  ∀ n i {s t}, OK n (s,t) → LocalTag (dims.part i) t →
    r.one fresh (r.payment n i (s,t)) +
      (∑ e ∈ around i, packetSum fun v =>
        if MeetTag (dims.part i) v t then r.missing n i e (s,v) else 0) = 0

lemma Capital.settle [GenericTheory] {r : Round o j} (h : Capital r)
    (bal : r.Balance) : r.Settlement where
  star_zero := h.stars_clean
  primary := (h.first_fee _ h.launch.debt).symm
  recovery_zero T := (h.pipe T).zero h.toCalculus
  recovery_tab := h.recovery_tab
  recovery_lifts := h.recovered_lifts
  edge_diag _ _ _ k := h.edge_diag _ _ _ k
  edge_lifts _ := h.edge_lifts _
  edge_off _ := h.edge_off _
  bill hp w i n l := h.bill_silence n l hp w i
  host_fee _ _ _ ok := h.host_fee _ _ ok
  balance := bal

end Round

end

/-!
## Cabinet calculations

We turn to obtaining the premises of the accounting. Here we do the
calculations having to do with packet channels and payments:

* The available fresh directions form an additive group stable under
  companion and reel sums.
* Due has linearity, price and tablet rules.
* Quiet backgrounds and residual estimates.
* The total investment. Each payment has a file at the negative key;
  it lives in just the weak channel range. Extend this and the choke,
  off, price and direction properties to their sum.
* Empty transactions.

We will then need resources involving primary responses and jet
calories. Finally we will check balance by reading the boxes.
-/

open ZoomCalc Place Aurora Microwave Trade
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

open Finset Fuse

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

/-- Resources of the cabinet. -/
structure Cabinet (o : Office b) (j : ℕ) : Prop extends Scale b j where
  clasp : Clasp o
  latch : Latch o (run j)
  stock : Stock o
  tier : Tier b (run j)
  fee : handle o ≤ b.tiny
  volume : Price (-b.tiny) (tabCard (Tx o))

namespace Cabinet

variable {f g : Packet b.page} (c : Cabinet o j)

/-! ### Directions -/

lemma reel_const {A R : Type} [Reps A R] (hf : Dir o j f) :
    Reel o j (fun _ : A => f) where
  dir _ := hf
  lift := .matrix (fun i k => .post (.snd .id) (hf.cabin.has i k).1.regular.width.lifts)

include c

lemma mk_dir (hf : Cabin o (run j) f) (tt : tt o f = f)
    (kin : keep (.fresh j) f = f) : Dir o j f :=
  ⟨hf, c.latch.met_tt hf tt (c.latch.keep_out hf kin (Set.disjoint_left.mpr (by
    rintro _ ⟨_,rfl,-⟩ he; cases he))), tt, kin⟩

lemma dir_zero : Dir o j 0 :=
  c.mk_dir c.latch.zero (tt_zero _) (keep_zero _)

lemma dir_add (hf : Dir o j f) (hg : Dir o j g) : Dir o j (f+g) :=
  c.mk_dir (c.latch.add hf.cabin hg.cabin)
    (by rw [(linear_tt o).map_add, hf.tt, hg.tt])
    (by rw [(linear_keep _).map_add, hf.kin, hg.kin])

lemma dir_sub (hf : Dir o j f) (hg : Dir o j g) : Dir o j (f-g) :=
  c.mk_dir (c.latch.sub hf.cabin hg.cabin)
    (by rw [(linear_tt o).map_sub, hf.tt, hg.tt])
    (by rw [(linear_keep _).map_sub, hf.kin, hg.kin])

lemma dir_flip (hf : Dir o j f) : Dir o j (companion f) :=
  c.mk_dir (c.latch.companion_law.closed hf.cabin)
    (by rw [c.latch.tt_companion hf.cabin, hf.tt])
    (by rw [← c.latch.companion_keep hf.cabin, hf.kin])

lemma dir_tab {A R : Type} [Reps A R] [Tabular A] {w : A → Packet b.page}
    (lift : LiftsPacket w) (dir : ∀ x, Dir o j (w x)) : Dir o j (packetSum w) := by
  have inside x := (dir x).cabin
  exact c.mk_dir (c.latch.tab inside lift)
    ((c.latch.tt_law.tab inside lift).trans (tab_congr fun x => (dir x).tt))
    (((c.latch.keep_law _).tab inside lift).trans (tab_congr fun x => (dir x).kin))

/-- Primary directions. -/
def Light (o : Office b) (j : ℕ) (v : Packet b.page) : Prop :=
  Dir o j v ∧ off o v = 0

/-- Payment directions. -/
def Stamped (o : Office b) (j : ℕ) (v : Packet b.page) : Prop :=
  Dir o j v ∧ off o v = v ∧ keep (.weak (j+1)) v = v

lemma light_zero : Light o j 0 := ⟨c.dir_zero, off_zero _⟩

lemma light_add (hf : Light o j f) (hg : Light o j g) : Light o j (f+g) :=
  ⟨c.dir_add hf.1 hg.1, by rw [(linear_off o).map_add, hf.2, hg.2, add_zero]⟩

lemma light_sum {I : Type} {v : I → Packet b.page} {s : Finset I}
    (hv : ∀ i ∈ s, Light o j (v i)) : Light o j (∑ i ∈ s, v i) :=
  sum_induction _ _ (fun _ _ => c.light_add) c.light_zero hv

lemma light_flip (hf : Light o j f) : Light o j (companion f) :=
  ⟨c.dir_flip hf.1, by rw [c.latch.off_companion hf.1.cabin, hf.2, flip_zero]⟩

lemma light_tab {A R : Type} [Reps A R] [Tabular A] {w : A → Packet b.page}
    (lift : LiftsPacket w) (h : ∀ x, Light o j (w x)) : Light o j (packetSum w) :=
  ⟨c.dir_tab lift (fun x => (h x).1),
   (c.latch.off_law.tab (fun x => (h x).1.cabin) lift).trans (tab_zero (fun x => (h x).2))⟩

lemma stamp_zero : Stamped o j 0 := ⟨c.dir_zero, off_zero _, keep_zero _⟩

lemma stamp_add (hf : Stamped o j f) (hg : Stamped o j g) : Stamped o j (f+g) :=
  ⟨c.dir_add hf.1 hg.1, by rw [(linear_off o).map_add, hf.2.1, hg.2.1],
    by rw [(linear_keep _).map_add, hf.2.2, hg.2.2]⟩

lemma stamp_sum {I : Type} {v : I → Packet b.page} {s : Finset I}
    (hv : ∀ i ∈ s, Stamped o j (v i)) : Stamped o j (∑ i ∈ s, v i) :=
  sum_induction _ _ (fun _ _ => c.stamp_add) c.stamp_zero hv

lemma stamp_flip (hf : Stamped o j f) : Stamped o j (companion f) :=
  ⟨c.dir_flip hf.1, by rw [c.latch.off_companion hf.1.cabin, hf.2.1],
    by rw [← c.latch.companion_keep hf.1.cabin, hf.2.2]⟩

lemma stamp_tab {A R : Type} [Reps A R] [Tabular A] {w : A → Packet b.page}
    (lift : LiftsPacket w) (h : ∀ x, Stamped o j (w x)) : Stamped o j (packetSum w) := by
  have inside x := (h x).1.cabin
  exact ⟨c.dir_tab lift (fun x => (h x).1),
    (c.latch.off_law.tab inside lift).trans (tab_congr (fun x => (h x).2.1)),
    ((c.latch.keep_law _).tab inside lift).trans (tab_congr (fun x => (h x).2.2))⟩

/-! ### Due -/

variable (k : Kin b.page)

def taking (o : Office b) (k : Kin b.page) : Packet b.page →ₗ[K] Packet b.page :=
  ((Axis.linear_comp (linear_keep k) (Axis.linear_comp (linear_off o) (linear_pay o))).mk'
    (due o k)).restrictScalars K

lemma due_flip (hf : Cabin o (run j) f) :
    due o k (companion f) = companion (due o k f) := by
  have hp := c.latch.pay_law.closed hf
  rw [due, due, c.latch.pay_companion hf, c.latch.off_companion hp,
    c.latch.companion_keep (c.latch.off_law.closed hp)]

lemma due_price (hf : Cabin o (run j) f) {q} (hq : Price q f) :
    Price (q - 3*b.tiny) (due o k f) := by
  have hp := c.latch.pay_law.closed hf
  exact ((c.latch.keep_law k).price (c.latch.off_law.closed hp)
    (c.latch.off_law.price hp (c.latch.pay_law.price hf hq))).mono (by linarith only [c.fee])

lemma due_tab {A R : Type} [Reps A R] [Tabular A] {w : A → Packet b.page}
    (hw : ∀ x, Cabin o (run j) (w x)) (lift : LiftsPacket w) :
    LiftsPacket (fun x => due o k (w x)) ∧
    due o k (packetSum w) = packetSum (fun x => due o k (w x)) := by
  have ip x := c.latch.pay_law.closed (hw x)
  have lp := c.latch.pay_law.lift hw lift
  have io x := c.latch.off_law.closed (ip x)
  have lo := c.latch.off_law.lift ip lp
  refine ⟨(c.latch.keep_law k).lift io lo, ?_⟩
  rw [due, c.latch.pay_law.tab hw lift, Function.comp_def, c.latch.off_law.tab ip lp]
  exact (c.latch.keep_law k).tab io lo

/-! ### Quiet backgrounds and residuals -/

lemma quiet (hf : Captain o (run j) f) : Quiet o j f := by
  obtain ⟨p,bill⟩ := c.stock.axial c.tier hf
  refine ⟨fun short => ?_, fun hp => bill hp⟩
  change keep (Test.sector short j) (off o (pressure o f)) = _
  rw [p, keep_zero]

omit c in
lemma parts (hf : Dir o j f) :
    f = ∑ g : Fault b.page j, keep (.singleton g.val) f := by
  apply hf.kin.symm.trans
  unfold keep
  let L := (linear_publish (m := b.page)).mk' _
  rw [show publish = L from rfl]
  rw [← map_sum]
  refine congrArg L (funext fun d => funext fun l => ?_)
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases hx : channel l.1 ∈ Kin.fresh j
  · rw [ite_eq_left hx]
    obtain ⟨r,hr,rt⟩ := hx
    rw [sum_eq_single_of_mem ⟨r,rt⟩ (mem_univ _)]
    · exact (ite_eq_left hr).symm
    · intro s _ hs
      have inj : Function.Injective (Channel.ray (m := b.page)) := by rintro _ _ e; cases e; rfl
      exact ite_eq_right fun h => hs (Subtype.ext (inj ((show channel l.1 = _ from h).symm.trans hr)))
  · rw [ite_eq_right hx]
    exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨_,h,s.property⟩).symm

lemma spare {r : Round o j} (launch : Launch o j r.base r.stars r.esc)
    {v w} (g : Guess o j r.base r.stars r.esc v w) :
    Round.Residual o j (w - r.first) := by
  have d := c.dir_sub g.fresh launch.hp
  exact {
    dir := d
    parts := parts d
    off := by rw [Round.first, (linear_off o).map_sub, g.respect, launch.hp_off, sub_zero]
    price := fun _ => ((c.latch.keep_law _).price d.cabin g.wprice).mono
      (le_trans c.residual (sub_le_sub_left c.fee _))
  }

/-- Pass to Captain prices (incumbent slightly stronger). -/
lemma widen (h : Incumbent o j f) : Captain o (run j) f where
  cabin := h.cabin
  met := h.met
  tt := h.tt
  kin := h.host
  off := h.off
  crop := h.crop
  price := h.price.mono (by unfold Book.hostFloor; eprice [c.positive])

lemma sounding (r : Round o j) : Round.Sounding r :=
  ⟨c.tier, c.stock, c.widen r.grant.inc⟩

/-! ### Individual payments -/

open Appraiser.Round
variable (r : Round o j) (n : Act b.page j) (i : Leg n.val.kind)

include r in
lemma file {x : Tx o} (ok : OK n x) :
    File o (x.1.pod n.val) (n.val.ray i) (note n i x).x := by
  have a := (c.sounding r).license n ok
  exact c.clasp.file a.right (a.title ..)

lemma payment_price {x : Tx o} (ok : OK n x) :
    Price (b.pay j (Rung.order - 1 + 0.38) - b.tiny) (r.payment n i x) := by
  rw [r.payment_eq n i ok]
  have h := (c.file r n i ok).roll_price (r.owes n i ok).1 (r.owes n i ok).2
  rw [Round.day n] at h
  exact h.mono (sub_le_sub_left c.fee _)

lemma payment_stamped (x : Tx o) : Stamped o j (r.payment n i x) := by
  by_cases ok : OK n x
  · have a := (c.sounding r).drawn n i ok
    have d := a.chalet
    unfold Fuse.day at d
    rw [Round.day n] at d
    refine ⟨d,a.off, (c.latch.keep_eq d.cabin _).mpr (fun _ l hl ne => ?_)⟩
    rw [(a.packs.supp hl ne).1]
    exact ⟨_, (c.file r n i ok).channel, congrArg Nat.succ (Round.day n)⟩
  · rw [r.payment_ineligible n i ok]
    exact c.stamp_zero

lemma payment_choke {x : Tx o} (ok : OK n x) : Choked o j (r.payment n i x) := by
  have h := ((c.sounding r).drawn n i ok).choke
  rw [Round.day n] at h
  exact h

/-! ### Payment tables

There is no need to know that eligibility lifts as a mask.
For payment table liftability, first consider reindexings requiring
eligibility everywhere (so the pod family is a coil). Then return
to the full table by using the basket.
-/

lemma lift_pay_in {g : Tx o → Tx o} (hg : Lifts g) (ok : ∀ x, OK n (g x)) :
    LiftsPacket (fun x => r.payment n i (g x)) := by
  have license x := (c.sounding r).license n (ok x)
  have hc : Coil o n.val (fun x => (g x).1.pod n.val) :=
    ⟨.fst (.fst hg), Session.lifts_cash (.fst hg), fun _ => rfl,
      fun x => (license x).right⟩
  have lt := hg.post ((lifts_stem (o := o) n i).snd.snd.neg)
  have gf : Lifts (fun z : Tx o × Booth => (g z.1,z.2)) :=
    .pair (.post (.fst .id) hg) (.snd .id)
  have lift := gf.post (r.owe_lifts n i)
  simp_rw [fun x => r.payment_eq n i (ok x)]
  exact (c.clasp.looped hc).rollTT_lift (fun x => (license x).title _ i) lt
    (fun x => (r.owes n i (ok x)).1) lift

omit c in
lemma payment_by_owe {x} (hx : r.owe n i x = 0) : r.payment n i x = 0 := by
  by_cases ok : OK n x
  · rw [r.payment_eq n i ok, hx, lay, rollTT_zero]
  · exact r.payment_ineligible n i ok

lemma payment_lift : LiftsPacket (r.payment n i) := by
  obtain ⟨U,box,zero⟩ := (r.clear n).box
  have outside (x : Tx o) (hx : x.1 ∉ U) : r.payment n i x = 0 :=
    payment_by_owe r n i (congrFun (congrFun (zero x.1 hx).2 _) _)
  by_cases h : ∃ x : Tx o, x.1 ∈ U
  · obtain ⟨y,hy⟩ := h
    let g (x : Tx o) := if x.1 ∈ U then x else y
    have lp : Lifts (fun x : Tx o => x.1 ∈ U) := .post (.fst .id) box.lift
    have hg : Lifts g := .if_then_else lp .id (.const _)
    have ok (x) : OK n (g x) := by
      apply box.eligible
      unfold g
      split <;> assumption
    have eq (x) : r.payment n i x = if x.1 ∈ U then r.payment n i (g x) else 0 := by
      unfold g
      split
      · rfl
      · exact outside x ‹_›
    rw [funext eq]
    exact lifts_select lp (c.lift_pay_in r n i hg ok)
  · rw [funext fun x => outside x (fun hx => h ⟨x,hx⟩)]
    exact .const _

lemma payment_reel : Reel o j (r.payment n i) :=
  ⟨fun x => (c.payment_stamped r n i x).1, c.payment_lift r n i⟩

lemma stake : Stamped o j (r.stake n i) := by
  refine c.stamp_tab (lifts_visible _ (c.payment_lift r n i)) (fun x => ?_)
  rw [visible]
  split
  · exact c.payment_stamped r n i x
  · exact c.stamp_zero

section
variable [GenericTheory]

lemma cash : Stamped o j r.cash := by
  rw [r.cash_eq (c.payment_lift r)]
  have h : Stamped o j (∑ n, ∑ i, r.stake n i) :=
    c.stamp_sum fun _ _ => c.stamp_sum fun _ _ => c.stake r _ _
  exact c.stamp_add h (c.stamp_flip h)

lemma cash_price : Price (b.pay j (Rung.order - 1 + 0.37)) r.cash :=
  r.cash_price (c.payment_lift r) (fun n i =>
    r.stake_price c.toScale c.volume n i (c.payment_lift r n i)
      (fun _ => c.payment_price r n i))

lemma cash_choke : Choked o j r.cash :=
  fun _ _ => r.cash_choke (c.payment_lift r) (fun _ _ _ ok _ _ hx => c.payment_choke r _ _ ok hx)

end

end Cabinet

/-! ### Empty transactions -/

/-- Nullity tests. -/
structure Silence (o : Office b) (j : ℕ) (u : Packet b.page) : Prop
    extends Calculus o j where
  captain : Captain o (run j) u
  primary_zero : primary o.rig j u (o.seed 0) = 0

namespace Silence

variable {u : Packet b.page} (h : Silence o j u) {n : Node b.page}

lemma lay_zero (s t i) : lay o n s t i 0 = 0 :=
  rollTT_zero ..

include h

lemma jet_zero {I : Type} [Finite I] {s : Finset I} (hs : s.Nonempty)
    (short) :
    due o (Test.sector short j) (jet o.rig u (fun _ => 0) s) = 0 := by
  by_contra ne
  obtain ⟨i,hi⟩ := hs
  exact (h.rules h.captain (.stress short)).slots_ne h.toCalculus
    (fun _ => h.zero) ne i hi rfl

variable (hn : n.Active j)
include hn

lemma play_zero (s t i) : play o u n s t i 0 = 0 := by
  rw [play, Pi.single_zero, hn.1]
  exact h.primary_zero

lemma w_seeds (s t e) :
    wSeeds o u n s t e 0 = fun _ => 0 :=
  funext fun _ => h.play_zero hn ..

lemma full (s t e) : WS o u n s t e 0 = 0 := by
  rw [WS, hn.1, h.w_seeds hn]
  exact h.jet_zero univ_nonempty false

lemma fee (s t i) : KS o u n s t i 0 0 = 0 := by
  have hk : kSeeds o u n s t i 0 0 = fun _ => 0 := by
    funext z
    cases z
    · exact h.play_zero hn ..
    · exact lay_zero ..
  rw [KS, hk, hn.1]
  exact h.jet_zero univ_nonempty false

lemma bit (s t e p) : WM o u n s t e 0 p = 0 := by
  have hj : due o (.fresh j) (jet o.rig u (fun _ => 0) (univ.erase p)) = 0 :=
    h.jet_zero (Round.Capital.kne (b := b) Test.fresh (Mask.skip p)) true
  rw [WM, redeem, hn.1, h.w_seeds hn, hj, readTT_zero]

lemma debit (s t i) : DM o u n s t i 0 = 0 := by
  have hj : due o (.fresh j) (force o.rig u 0) = 0 :=
    h.jet_zero (univ_nonempty (α := Unit)) true
  rw [DM, redeem, hn.1, lay_zero, hj, readTT_zero]

lemma nil (s i t) : arrears o u n 0 0 s i t = 0 := by
  simp only [arrears, Pi.zero_apply, h.debit hn, zero_add]
  refine sum_eq_zero fun e _ => funext fun z => tabInt_zero fun v => ?_
  split
  · exact congrFun (h.bit hn s v e _) z
  · rfl

lemma clear : Clear o u n 0 0 where
  box := ⟨∅, ⟨.const False, fun hs => False.elim hs⟩, fun _ _ => ⟨rfl,rfl⟩⟩
  liftL _ := .const 0
  liftD _ := .const 0
  seeL _ _ _ _ _ := rfl
  seeD _ _ _ _ _ := rfl
  fitL _ _ _ _ := ⟨⟨.const 0, .zero⟩, .zero⟩
  fitD _ _ _ _ := ⟨Atlas.Ready.zero, .zero⟩
  even _ _ _ _ _ := h.nil hn ..

lemma collect_zero (s) : collect o u n 0 0 s = 0 := by
  rw [collect]
  split
  · rw [sum_eq_zero, zero_add]
    · exact sum_eq_zero fun _ _ => tab_zero fun _ => by
        split
        · exact h.fee hn ..
        · rfl
    · exact fun _ _ => tab_zero fun _ => h.full hn ..
  · rfl

omit hn

lemma gross_zero : gross o j u emptyEscrow = 0 := by
  refine sum_eq_zero fun n _ => ?_
  split
  · rename_i hn
    change packetSum (collect o u n 0 0) + companion (packetSum (collect o u n 0 0)) = 0
    rw [tab_zero (h.collect_zero hn), flip_zero, add_zero]
  · rfl

omit h

omit [Place.Socket] in
lemma ounces_zero : ounces o n 0 = 0 :=
  sum_eq_zero fun _ _ => funext fun _ => funext fun _ =>
    tabInt_zero fun _ => tabInt_zero fun _ => by split <;> rfl

omit [Place.Socket] in
lemma ignite_zero : ignite o j emptyEscrow = 0 := by
  funext _ _ _
  simp [ignite, emptyEscrow, ounces_zero]

lemma debt_zero : ouncesDebt o n 0 = 0 := by
  refine sum_eq_zero fun _ _ => tab_zero fun s => ?_
  split
  · exact tab_zero fun _ => by
      split
      · exact lay_zero ..
      · rfl
  · rfl

lemma invest_zero : invest o j emptyEscrow = 0 := by
  simp [invest, emptyEscrow, debt_zero]

include h in
lemma empty :
    Cleared o j u emptyEscrow ∧ ignite o j emptyEscrow = 0 ∧
    invest o j emptyEscrow = 0 ∧ gross o j u emptyEscrow = 0 :=
  ⟨fun _ => h.clear, ignite_zero, invest_zero, h.gross_zero⟩

end Silence

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser
