module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee

/-!
# Comparing across a crop change

We begin with the abstract core of the horizontal erasure argument
(cf. ADS dann). Plan:

1. Up to an extra occupant, a player has an ordinary residual bill.
   With an extra occupant, the player has a *step* of averaging
   (for the occupancy) based on that bill. We have general estimates
   (`Raw`) to pass through such steps if we can match the occupants
   and compare the underlying bills.
2. We can indeed compare ordinary bills (with good Lipschitz
   estimates) within a given crop system, by accounting for how
   much missing ordinary packets can cost. But one player is in a
   different crop system. To cross between, we can pay intermediate
   bills in *both* systems on the same packet set; the responses
   **agree** in our region.
3. This crossing is available for a qualifying metric; not every
   metric one sees inside the bills qualifies. This limits *where
   to cross*. Here is that bookkeeping, isolating the subproblems
   of comparison within each system and crossing with the qualified
   metrics.

See `Session.compare`. The two systems are called *lite*
and *full*. Full hosts also a *virtual* copy of the paid chair,
using the same ordinary packets as in lite.

We then carry out the argument given `Bank`, our list of earlier
lemmas and geometric ingredients (`Bank.compare`), and also show
the accompanying divergence statements via invoice purity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Exchange

open ZoomCalc T.Glide Score Raw

variable [Zoom]

/-! ## Comparing responses -/

structure Compares (W : World) (U : Set K4) (l r : Layer) : Prop where
  lip : l.Lip r W.Λ U W.e W.gain
  light : l.Light r U W.Ω Q W.e W.gain

namespace Compares

variable {W : World} {U : Set K4} {l r l' r' : Layer}

theorem symm (h : Compares W U l r) : Compares W U r l := ⟨h.lip.symm, h.light.symm⟩

theorem mono (h : Compares W U l r) (hl : l' ≤ l) (hr : r' ≤ r) :
    Compares W U l' r' where
  lip _ _ _ _ _ _ _ a b := h.lip (hl _ _ _ a) (hr _ _ _ b)
  light _ _ _ _ _ _ _ a b := h.light (hl _ _ _ a) (hr _ _ _ b)

/-- Cross from one layer to another with the *left* metric. -/
theorem cross (hl : Compares W U l l') (hr : Compares W U r' r)
    (bridge : ∀ ⦃g F H⦄, l g F H → ∃ F₁ H₁ F₂ H₂,
      l' g F₁ H₁ ∧ r' g F₂ H₂ ∧ U.EqOn F₁ F₂ ∧ W.Ω.EqOn H₁ H₂) :
    Compares W U l r := by
  constructor
  · intro g F H g' F' H' p a b hp
    obtain ⟨F₁,H₁,F₂,H₂,x,y,e,-⟩ := bridge a
    have hh : PriceOn U p (g - g) := by rw [sub_self]; exact .zero
    intro z hz
    have u := hl.lip a x hh z hz
    simp only [Pi.sub_apply, e hz] at u
    exact Price.sub_trans u (hr.lip y b hp z hz)
  · intro g F H g' F' H' p a b hp
    obtain ⟨F₁,H₁,F₂,H₂,x,y,-,e⟩ := bridge a
    have hh : PriceOn U p (g - g) := by rw [sub_self]; exact .zero
    intro z hz
    have u := hl.light a x hh z hz
    simp only [Pi.sub_apply, e hz] at u
    exact Price.sub_trans u (hr.light y b hp z hz)

end Compares

variable {i : Type} [Finite i]

/-- Add the accounting for an extra occupant. -/
def advance (W : World) (e : Receipt i) (l : Layer) : Layer :=
  more (e.step W) fun _ => l

def inc (W : World) (a : Bool) (e : Receipt i) (l : Layer) : Layer :=
  cond a (advance W e l) l

/-- Compare the extra occupants, whichever are present. -/
structure Paired (W : World) (U : Set K4) (a : Bool) (e : Receipt i)
    (b : Bool) (e' : Receipt i) : Prop where
  both : a → b → e.Match e' W U ∨ e'.Match e W U
  left : a → ¬ b → e.Skippable W U
  right : b → ¬ a → e'.Skippable W U

variable {W : World} {U : Set K4} {e e' : Receipt i}

theorem Paired.symm {a b} (h : Paired W U a e b e') : Paired W U b e' a e :=
  ⟨fun b a => (h.both a b).symm, h.right, h.left⟩

namespace Compares

variable {a b : Bool} {l r : Layer}

theorem push [RawTheory] (h : Compares W U l r) (he : e.Match e' W U) :
    Compares W U (advance W e l) (advance W e' r) :=
  ⟨RawTheory.lip_more he.vac (fun _ => h.lip),
    RawTheory.light_more he.opt (fun _ => h.light) he.vac (fun _ => h.lip)⟩

variable [SkipTheory] [Avg.PassageTheory]

theorem skip (h : Compares W U l r) (he : e.Skippable W U)
    (ok : W.OK) (v : W.Views U) :
    Compares W U (advance W e l) r :=
  ⟨SkipTheory.lip_more_skip he (fun _ => h.lip),
    SkipTheory.light_more_skip (e.lightSkip ok v)
      (fun _ => h.light) he (fun _ => h.lip)⟩

theorem both [RawTheory] (h : Compares W U l r)
    (p : Paired W U a e b e') (ok : W.OK) (v : W.Views U) :
    Compares W U (inc W a e l) (inc W b e' r) := by
  cases a <;> cases b
  · exact h
  · exact (h.symm.skip (p.right rfl (by decide)) ok v).symm
  · exact h.skip (p.left rfl (by decide)) ok v
  · exact (p.both rfl rfl).elim h.push (fun k => (h.symm.push k).symm)

end Compares

/-! ## Running the exchange -/

/-- The ordinary layers, full (including the virtual copy) and lite.
`fit g` means the metric qualifies for crossing the crop boundary. -/
structure Session where
  full : Chair → Layer
  lite : Layer
  fit : MF → Prop

namespace Session

variable (s : Session)

/-- Crossing at a qualifying metric. -/
def Bridge (W : World) (U : Set K4) : Prop :=
  ∀ g, s.fit g → ∃ F H F' H', s.full .paid g F H ∧ s.lite g F' H' ∧
    U.EqOn F F' ∧ W.Ω.EqOn H H'

/-- Assumptions for comparing two players: the bills work within
each system, and if going between systems we can cross. -/
structure Matched (W : World) (U : Set K4) (m n : Chair) : Prop where
  full : Compares W U (s.full m) (s.full n)
  lite : (m = .paid ∨ n = .paid) → Compares W U s.lite s.lite
  bridge : (m = .paid ∨ n = .paid) → m ≠ n → s.Bridge W U

/-- Ordinary layer in full. When we will be adding an extra
occupant to it, restrict to qualifying metrics. -/
def seat (m : Chair) : Layer :=
  fun g F H => s.full m g F H ∧ (m.extra → s.fit g)

/-- Players in full: any responses after possibly adding an occupant,
based on the qualified seat. The paid player instead sits in lite:
no qualification *inside*, but qualification is needed outside.
Here `e` matters only if the occupant is present. -/
def player (W : World) (m : Chair) (e : Receipt i) : Layer :=
  if m = .paid then
    fun g F H => advance W e s.lite g F H ∧ s.fit g
  else
    inc W m.extra e (s.seat m)

theorem seat_le (m) : s.seat m ≤ s.full m := fun _ _ _ => And.left

theorem paid_le (W) (e : Receipt i) : s.player W .paid e ≤ advance W e s.lite :=
  fun _ _ _ => And.left

variable {s} {m n : Chair}

theorem Matched.symm (h : s.Matched W U m n) : s.Matched W U n m :=
  ⟨h.full.symm, fun k => h.lite k.symm, fun k ne => h.bridge k.symm (Ne.symm ne)⟩

variable [RawTheory] [SkipTheory] [Avg.PassageTheory]

private theorem to_lite (hne : m ≠ .paid) (ok : W.OK) (v : W.Views U)
    (h : s.Matched W U m .paid) (p : Paired W U m.extra e true e') :
    Compares W U (s.player W m e) (s.player W .paid e') := by
  have desk : Compares W U (s.seat m) (s.full .paid) := h.full.mono (s.seat_le _) le_rfl
  have lite := h.lite (.inr rfl)
  have bridge := h.bridge (.inr rfl) hne
  rw [player, ite_eq_right hne]
  cases hm : m.extra
  case true =>
    -- Cross after peeling. The full side is qualified right inside its extra step.
    have cmp := desk.cross lite (fun _ _ _ a => bridge _ (a.2 hm))
    rw [hm] at p
    exact (cmp.both p ok v).mono le_rfl (s.paid_le _ _)
  case false =>
    -- Instead, the extra occupant on the lite side is skippable, so
    -- cross with the lite player's outside metric.
    have cmp : Compares W U (s.player W .paid e') s.lite :=
      (lite.skip (p.right rfl (by simp [hm])) ok v).mono (s.paid_le _ _) le_rfl
    apply Compares.symm
    refine cmp.cross desk.symm ?_
    intro g F H b
    obtain ⟨_,_,_,_,x,y,l,r⟩ := bridge g b.2
    exact ⟨_,_,_,_,y,x,l.symm,r.symm⟩

theorem compare (h : s.Matched W U m n)
    (p : Paired W U m.extra e n.extra e') (ok : W.OK) (v : W.Views U) :
    Compares W U (s.player W m e) (s.player W n e') := by
  by_cases hm : m = .paid
  · subst m
    by_cases hn : n = .paid
    · subst n
      exact ((h.lite (.inl rfl)).both p ok v).mono (s.paid_le _ _) (s.paid_le _ _)
    · exact (to_lite hn ok v h.symm p.symm).symm
  by_cases hn : n = .paid
  · subst n
    exact to_lite hm ok v h p
  · rw [player, ite_eq_right hm, player, ite_eq_right hn]
    exact (h.full.mono (s.seat_le _) (s.seat_le _)).both p ok v

end Session

/-! ## Pairing by policy -/

variable [Request] [Design] [Forecast]
    {s : Station} {f : Fee} {m n : Chair} {d : Dial K} {a : Ann K} {Λ : KC} {z : Year}
    {big small : Avg.Port} {w : ℝ} {r : Chair → Receipt i}

abbrev hereBox (Λ : KC) (z : Year) (f : Fee) (U : Set K4) (Ω : Avg.Port) : World :=
  (cashbox Λ z Ω).loc U (f.amount z)

omit [Request] [Design] [Forecast] [Zoom] in
private theorem extra_eq {m : Chair} (h : m.extra) : m = .paid ∨ m = .idle := by
  cases m <;> cases h <;> decide

private theorem transfer
    (h : e.Skippable (hereBox Λ z f U big) U) : e.Skippable (hereBox Λ z f U small) U := by
  have vac {g Y B} (v : e.Vac (hereBox Λ z f U small) g Y B) :
      e.Vac (hereBox Λ z f U big) g Y B :=
    { v with fp := by obtain ⟨x,t,u⟩ := v.fp; exact ⟨x,⟨t.allow,t.price⟩,u⟩ }
  exact {
    lt := h.lt
    inverts := fun _ _ _ _ v => h.inverts (vac v)
    bound := fun _ _ _ v => h.bound (vac v)
    taylor := fun _ _ _ _ v => h.taylor (vac v) }

private theorem canSkip
    (h : Here a d s U) (p : s.compat f m n)
    (okm : (hereBox Λ z f U big).OK) (ok : (hereBox Λ z f U small).OK)
    (wide : Avg.Wide w U)
    (paid : Scout Station.allowsPaid a d Λ z small w (r .paid))
    (idle : m = .idle → Scout Station.allowsIdle a d Λ z big w (r .idle))
    (left : m.extra) (right : ¬n.extra) (Ω) :
    (r m).Skippable (hereBox Λ z f U Ω) U := by
  obtain ⟨⟨li,-⟩,occ,-⟩ := Station.compat_iff.mp p
  have skip := occ (fun he => right (he ▸ left))
  obtain rfl | rfl := extra_eq left
  · exact transfer <| paid.skip h ((Station.eligible_iff.mp li).1 rfl) skip wide f ok
  · exact transfer <| (idle rfl).skip h ((Station.eligible_iff.mp li).2.1 rfl) skip wide f okm

theorem pairing
    (h : Here a d s U) (p : s.compat f m n)
    (okm : (hereBox Λ z f U big).OK) (ok : (hereBox Λ z f U small).OK)
    (wide : Avg.Wide w U)
    (paid : Scout Station.allowsPaid a d Λ z small w (r .paid))
    (idle : m = .idle ∨ n = .idle →
      Scout Station.allowsIdle a d Λ z big w (r .idle) ∧
      CanMigrate a d Λ z small w (r .idle) (r .paid)) :
    Paired (hereBox Λ z f U (shared big small m n)) U m.extra (r m) n.extra (r n) where
  left l n := canSkip h p okm ok wide paid (fun e => (idle (.inl e)).1) l n _
  right l n := canSkip h (Station.compat_symm p) okm ok wide paid (fun e => (idle (.inr e)).1) l n _
  both l k := by
    have em := Station.eligible_iff.mp (Station.compat_iff.mp p).1.1
    obtain rfl|rfl := extra_eq l <;> obtain rfl|rfl := extra_eq k
    · exact .inl (paid.same h (em.1 rfl) wide f ok)
    · obtain ⟨rfl,_,rfl⟩ := Station.compat_migration (Station.compat_symm p)
      exact .inr ((idle (.inr rfl)).2 h wide ok)
    · obtain ⟨rfl,_,rfl⟩ := Station.compat_migration p
      exact .inl ((idle (.inl rfl)).2 h wide ok)
    · exact .inl ((idle (.inl rfl)).1.same h (em.2.1 rfl) wide f okm)

/-! ## Returning prices -/

omit [Request] [Design] [Forecast] [Zoom] in
private theorem total {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {a b x y : A} {p : ℝ} (h : Price p (a - x - (b - y))) (k : Price p (x - y)) :
    Price p (a - b) := by
  rw [sub_sub_sub_comm] at h
  simpa using h.add k

omit [Request] [Design] [Forecast] in
private theorem bg {g : MF} {x : K4} (h : Patch w g x) : Logic.Background w (g x) :=
  ⟨h.symm x (by simp), h.price x (by simp), by simpa using h.pos,
    by simpa using h.low⟩

theorem gains [RawTheory] {l r : Layer} {g F g' F' : MF} {H H' : OH} {p : ℝ}
    (cmp : Compares (hereBox Λ z f U big) U l r)
    (ok : (hereBox Λ z f U big).OK) (wide : (hereBox Λ z f U big).Wide U)
    (cost : 10000 * (z.x * c 191) ≤ debit z)
    (lv : l g F H) (rv : r g' F' H')
    (lg : ∀ x, Patch (z.x * c 191) g x) (rg : ∀ x, Patch (z.x * c 191) g' x)
    (hp : PriceOn U p (g - g')) :
    Gains Λ z U big (f.amount z) p g F H g' F' H' := by
  let T := hereBox Λ z f U big
  change 10000 * T.w ≤ debit z at cost
  have hw : 0 < T.w := ok.pos
  have lt := hw.trans ok.lt
  have min_le : min T.e (p - debit z) ≤ min T.e (p + T.gain) :=
    min_le_min_left _ (by linarith)
  have vac := cmp.lip lv rv hp
  have opt := cmp.light lv rv hp
  refine ⟨?_, ?_, vac, opt⟩
  · intro x hx
    exact total (vac.mono min_le x hx)
      ((RawTheory.E_sub (lg x) (rg x) ok.lambda (fun y hy => hp y (wide x hx hy))).mono
        ((min_le_right ..).trans (sub_le_sub_left cost p)))
  · intro k hk
    exact total (opt.mono min_le k hk)
      ((Q_price_sub hw.le (bg (lg _)) (bg (rg _)) (ok.momentum k hk) (hp _ hk.2)).mono
        ((min_le_right ..).trans (sub_le_sub_left (show 12 * T.w ≤ debit z by linarith) p)))

end Exchange
end

/-! ## Localizing matched ruling packets

A pairing of root geometries is given over a region. We want to use
it on a smaller region, with control of ruling motion known separately,
but just for the first geometry.
-/

section
open ZoomCalc Rotate Scope

variable [Zoom]
variable {U V : Set K4} {w : Wing K}

/-- Each flash in the region can trail only within it. -/
def Stop (w : Wing K) (U : Set K4) : Prop :=
  ∀ ⦃a z s⦄, Flash w a → w.hit z a ∈ U → Trail w a s →
    w.hit z (a.1, s) ∈ U

variable {w' : Wing K} {a b : DSL.Coord K} {pitch : ℝ} {ratio z : K} {full : Bool}

private theorem bridge (h : Stop w U)
    (p : BridgePair pitch ratio V .ident full w w' z a b)
    (f : Flash w a) (hx : w.hit z a ∈ U) :
    BridgePair pitch ratio U .ident full w w' z a b :=
  { p with
    trail := by
      intro s t
      obtain ⟨_,q⟩ := p.trail t
      refine ⟨h f hx ?_,q⟩
      apply t.elim id
      unfold Trail
      rw [p.here.patch.ruling, q.patch.hinge]
      exact id }

/-- Localize a packet pairing. -/
theorem staves {l r : Stave K}
    (p : StaveMatch pitch ratio V .ident false full l r)
    (sub : U ⊆ V) (stop : ∀ e, Stop (l.wing e) U) :
    StaveMatch pitch ratio U .ident false full l r :=
  { p with
    flag := fun hx => p.flag (sub hx)
    freq := fun hx => p.freq (sub hx)
    wing := fun e => by
      constructor
      · intro _ _ hz f hx
        obtain ⟨b,q⟩ := (p.wing e).left hz f (sub hx)
        exact ⟨b, bridge (stop e) q f hx⟩
      · intro _ _ hz f hx
        obtain ⟨a,q⟩ := (p.wing e).right hz f (sub hx)
        have d := q.here.patch
        rw [Iso.symm_ident, Iso.pos_ident, d.hit, Iso.pos_ident] at hx
        exact ⟨a, bridge (stop e) q
          ⟨d.shine ▸ f.shine,d.canvas ▸ f.canvas⟩ hx⟩ }

/-- Right-hand packet gating from localized matching. -/
theorem stable [Stave.Theory] {staff : Pen.Staff} {k : Pen.Key}
    {p : Pen.Snap staff K} {l : Stave K}
    (ready : p.Ready k) (room : Room (k.w 0) U)
    (m : StaveMatch pitch ratio U .ident false full l p.stave) :
    p.Stable U := by
  obtain ⟨r,rich,fee⟩ := ready.footing
  intro _ _ hx roll
  obtain ⟨_, e, z, b, s, rfl, rfl, ⟨face, _⟩, dir⟩ := roll
  have ctl := (rich.pen e).aperture
  have move : Trail (p.stave.wing e) b s := by
    rcases dir with ⟨behind, h⟩ | ⟨ahead, h⟩
    · exact .inr ⟨behind.le, (ctl.hinge _).1.lt_of_ne h.symm⟩
    · exact .inl ⟨ahead.le, (ctl.hinge _).2.lt_of_ne h⟩
  have via {x} (f : Flash (p.stave.wing e) x) :
      (p.stave.wing e).hit z x ∈ U ↔ (p.stave.wing e).hit 0 x ∈ U :=
    (room.eq ((f.lamp (rich.pen e) z).2.high fee)).trans
      (room.eq ((f.lamp (rich.pen e) 0).2.high fee)).symm
  have zero : 0 ∈ offsets l := by
    unfold offsets
    cases l.tiled
    · exact Set.mem_univ _
    · rw [← m.port, rich.port]
      exact ⟨0,.zero,by simpa using rich.valid.port_pos.le⟩
  have align := m.wing e
  rw [Bool.xor_false] at align
  obtain ⟨a,h⟩ := align.right zero face.illum
    (by rw [Iso.symm_ident,Iso.pos_ident]; exact (via face.illum).mp hx)
  obtain ⟨hu,q⟩ := h.trail (.inr move)
  apply (via (move.flash_input ctl face.illum)).mpr
  rw [q.patch.hit,Iso.pos_ident]
  exact hu

end

/-! ## Gating and visibility -/

section
open ZoomCalc Silo Stage Scope Invoice Score E.Engine

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

local notation "y" => nowTicket.slip
local notation "z" => nextTicket.slip
local notation "a" => Scenario.hall
local notation "o" => Radios.main
local notation "port₀" => Plate.fullBand

variable [Bell] [AlmanacTables] [Pen.Press] [Pen.Chief] [Stave.Theory]
variable {U : Set K4} {W : World} {i : Year.Cell} {L : Crown.Stage K}

omit [Pen.Press] [Pen.Chief] [Stave.Theory] in
theorem slipWide (wide : Avg.Wide base U) (L : Crown.Stage K) (i : Year.Cell) :
    Room ((slip L i).w 0) U :=
  cost_wide wide (base_panel _ rfl)

theorem slipStop (valid : (slip L i).Valid W) (wide : Avg.Wide base U)
    (latch : Latch L i U) (e) :
    Stop ((L.lobby.stave i).wing e) U := by
  obtain ⟨_,rich,fee⟩ := valid.ready.footing
  intro _ _ _ flash hx trail
  exact (latch e).trail (slipWide wide L i) (rich.pen e) fee flash hx trail

theorem slipGated (valid : (slip L i).Valid W) (wide : Avg.Wide base U)
    (latch : Latch L i U) :
    (slip L i).Gated U :=
  ⟨slipWide wide _ _,valid.ready.stable_of_fenced (slipWide wide L i) latch⟩

theorem slipHush (valid : (slip L i).Valid W) (wide : Avg.Wide base U)
    (dark : Shadow L i U) (q) :
    (slip L i).Hushed U q := by
  intro e _ _ hx face
  exact (valid.ready.not_face_of_dark (slipWide wide L i) (dark e) hx face).elim

variable {Ω : Avg.Port} {q : ℝ}

omit [Pen.Press] [Pen.Chief] [Stave.Theory] in
theorem slipVisible (venue : Venue Ω) (wide : Avg.Wide base U) :
    (slip L i).Visible ((desk Ω).loc U q) :=
  venue.visible wide q _ rfl

variable [Guarantee]

theorem slipSkip (valid : (slip L i).Valid W) (wide : Avg.Wide base U)
    (f : Fee) (charge : W.e = f.amount (z).year)
    (allow : (f = .ward ∧ 3 ≤ i.rank.val) ∨ Shadow L i U) :
    Entry.Skip W U (.pen (slip L i)) := by
  obtain ⟨rfl,tall⟩ | dark := allow
  · exact .expensive (valid.toGood.expensive99.mono
      (le_trans (le_of_eq charge) (Fee.ward_skip _ tall)))
  · exact .gated (slipGated valid wide fun e => (dark e).fenced)
      ((slipHush valid wide dark _).expensiveOn valid.toGood)

theorem slipSelf (valid : (slip L i).Valid ((desk Ω).loc U q))
    (venue : Venue Ω) (wide : Avg.Wide base U)
    (guard : (q = Fee.ward.amount (z).year ∧ 3 ≤ i.rank.val) ∨ (slip L i).Gated U) :
    Align ((desk Ω).loc U q) U [.pen (slip L i)] [.pen (slip L i)] := by
  obtain ⟨rfl,tall⟩ | gated := guard
  · have skip := slipSkip valid wide .ward rfl (.inl ⟨rfl,tall⟩)
    exact .skip skip skip
  · exact .pair (.pen (.refl gated (slipVisible venue wide)))

open Exchange

omit [Stave.Theory] in
theorem accounts {l r : Ledger} (venue : Venue Ω) (wide : Avg.Wide base U)
    (vl : l.Valid ((desk Ω).loc U q)) (vr : r.Valid ((desk Ω).loc U q))
    (align : Align ((desk Ω).loc U q) U l r) :
    let W := (desk Ω).loc U q
    Compares W U (l.bill.layer W) (r.bill.layer W) :=
  let cmp := align.matchBills (venue.loc wide q) (deskWide wide Ω) ((desk Ω).loc_views U q) vl vr
  ⟨cmp.lip,cmp.light⟩

omit [Stave.Theory] [Guarantee] in
theorem seated {l : Ledger} (valid : l.Valid (desk Ω))
    (hq : q ≤ (z).year.cap) : l.Valid ((desk Ω).loc U q) :=
  valid.weaken ((desk Ω).refines_loc U hq)

/-! ## All-sky main Lipschitz statement -/

variable [Relay.Press] [T.Disk.Engine]
variable [Cast] [Hand] [RSky.Lamp] [NomNext] [Geo.Widget] [Radios]

private theorem main_anchor (h : Depot) (b : Air)
    (wide : Avg.Wide base U) (fence : MainFence b U) :
    let W := (desk (o).Ω).loc U (z).year.cap
    let l := (account (rotary b) (cohort .main)).bill.layer W
    Compares W U l l := by
  have vl := seated (U := U) (h.valid_rotary b) le_rfl
  apply accounts h.room wide vl vl
  refine Align.cells_pair ?_
  intro i hi
  obtain ⟨hp,low,ok⟩ := mem_main.mp hi
  have latch : Latch (rotary b) i U := fence i hp low ok
  exact .pen (.refl (slipGated (slip_valid vl hi) wide latch) (slipVisible h.room wide))

theorem Depot.main_lip [RawTheory] (h : Depot) (b : Air)
    (wide : Avg.Wide base U) (fence : MainFence b U) :
    let W := (desk (o).Ω).loc U (z).year.cap
    Compares W U ((o).layer .full b) ((o).layer .full b) := by
  let W := (desk (o).Ω).loc U (z).year.cap
  have bound : (o).layer .full b ≤ (account (rotary b) (cohort .main)).bill.layer W := by
    rintro _ _ _ ⟨ready,rfl,rfl⟩
    exact ((h.main ready).loc (deskWide wide _) le_rfl).layer
  exact (main_anchor h b wide fence).mono bound bound

/-! ## Matching ordinary bills -/

variable [T.Glide.Early] [NomNow] [MixBed] [E.Size] [G.Maker] [G.Office]

namespace Bank

variable (h : Bank) {m n : Chair} {v : K} {s : Station} {f : Fee}
include h

private theorem miss (here : AtStation s U) (pol : s.compat f m n)
    (vl : (slip (placard .full v) i).Valid W)
    (charge : W.e = f.amount (z).year)
    (hi : i ∈ cohort m) (no : i ∉ cohort n) :
    Entry.Skip W U (.pen (slip (placard .full v) i)) :=
  slipSkip vl (h.wide here) f charge <|
    (h.grounds.guard h.crossing.cells here pol hi).imp_right (fun g => g.2 no)

theorem matchFull (here : AtStation s U) (pol : s.compat f m n) (v) :
    let V := (desk (scope m n)).loc U (f.amount (z).year)
    Compares V U ((roll v m).bill.layer V) ((roll v n).bill.layer V) := by
  have vl := seated (U := U) (h.valid_left v m n) (f.authorized _)
  have vr := seated (U := U) (h.valid_right v m n) (f.authorized _)
  have venue := h.depot.room_scope m n
  have wide := h.wide here
  apply accounts venue wide vl vr
  apply Align.cells
  · exact fun _ hi => h.miss here pol (slip_valid vl hi) rfl hi
  · exact fun _ hi => h.miss here (Station.compat_symm pol) (slip_valid vr hi) rfl hi
  · intro i hi _
    have valid := slip_valid vl hi
    refine slipSelf valid venue wide ?_
    obtain ⟨rfl,tall⟩ | ⟨latch,_⟩ := h.grounds.guard (v := v) h.crossing.cells here pol hi
    · exact .inl ⟨rfl,tall⟩
    · exact .inr (slipGated valid wide latch)

theorem matchLite (here : AtStation s U) (pol : s.compat f .paid n) (v) :
    let V := (desk port₀).loc U (f.amount (z).year)
    let l := (lightweight v).bill.layer V
    Compares V U l l := by
  have vl := seated (U := U) (h.offers.valid_lite v) (f.authorized _)
  have venue := h.depot.room_plate
  have wide := h.wide here
  apply accounts venue wide vl vl
  refine Align.cells (fun _ hi no => (no hi).elim) (fun _ hi no => (no hi).elim) ?_
  intro i hi _
  have valid := slip_valid vl hi
  refine slipSelf valid venue wide ?_
  obtain ⟨rfl,tall⟩ | ⟨latch,_⟩ := h.grounds.guard (v := v) h.crossing.cells here pol hi
  · exact .inl ⟨rfl,tall⟩
  right
  cases s with
  | whole =>
    cases here
    exact .univ _
  | band =>
    -- Localize the crop pairing to infer gating.
    obtain ⟨_,_,pair⟩ := h.crossing.paired v i hi
    have vf := slip_valid (h.offers.valid_full v (h.crossing.cells.subset _)) hi
    have localPair := staves pair (station_passage here pol) (slipStop vf wide latch)
    exact ⟨slipWide wide _ _,stable valid.ready (slipWide wide _ _) localPair⟩

end Bank

/-! ## Casting the players -/

abbrev session (v : K) (W : World) : Session where
  full m := (roll v m).bill.layer W
  lite := (lightweight v).bill.layer W
  fit := CrossingFit v

abbrev stamp (r : Token) : Chair → Token
  | .idle => r
  | _ => counter

abbrev player (r : Token) (v : K) (W : World) (m : Chair) :=
  (session v W).player W m (stamp r m)

namespace Bank

variable (h : Bank) {m n : Chair} {v : K} {s : Station} {f : Fee}
variable [RawTheory]
include h

omit [Stave.Theory] [Guarantee] in
private theorem passageBridge (v : K) (wide : Avg.Wide base U) (f : Fee)
    (sub : U ⊆ passage) :
    let V := (desk port₀).loc U (f.amount (z).year)
    (session v V).Bridge V U := by
  intro _
  rintro _ ⟨b,pr,rfl⟩
  have left := h.offers.atPrimer (.inl rfl) pr (h.crossing.cells.subset .paid)
  have right := h.offers.atPrimer (.inr rfl) pr (Finset.Subset.refl _)
  have ll := (left.loc (deskWide wide _) (f.authorized _)).layer
  have rr := (right.loc (deskWide wide _) (f.authorized _)).layer
  obtain ⟨ef,eh⟩ := h.crossing.agrees pr
  exact ⟨_,_,_,_,ll,rr,fun _ hx => ef (sub hx),fun _ hx => eh ⟨hx.1,sub hx.2⟩⟩

private theorem matchesPaid (v : K) (here : AtStation s U) (pol : s.compat f .paid n) :
    let V := (desk port₀).loc U (f.amount (z).year)
    (session v V).Matched V U .paid n :=
  { full := h.matchFull here pol v
    lite := fun _ => h.matchLite here pol v
    bridge := by
      intro _ ne
      apply h.passageBridge v (h.wide here)
      cases s with
      | whole => exact False.elim (ne (Station.compat_whole.mp pol))
      | band => exact station_passage here pol }

theorem matchesAt (v : K) (here : AtStation s U) (pol : s.compat f m n) :
    let V := (desk (scope m n)).loc U (f.amount (z).year)
    (session v V).Matched V U m n := by
  by_cases hm : m = .paid
  · subst m
    exact h.matchesPaid v here pol
  by_cases hn : n = .paid
  · subst n
    rw [scope, shared_comm]
    exact (h.matchesPaid v here (Station.compat_symm pol)).symm
  have bad : ¬(m = .paid ∨ n = .paid) := not_or.mpr ⟨hm,hn⟩
  exact ⟨h.matchFull here pol v,fun e => (bad e).elim,fun e => (bad e).elim⟩

/-! ## Enrollment -/

variable {r : Token} {g F : MF} {H : OH}

section
omit [Stave.Theory] [Guarantee]

/-- Idle guest. The ordinary layer for the idle chair is
precisely that for main; we can sit with each metric encountered
inside the guest step, and it qualifies for crossing. -/
private theorem sit (ok : W.OK) (ref : (desk (o).Ω).Refines W)
    (main : spine v g F H) (real : ∀ x i j, star (g x i j) = g x i j) :
    (session v W).seat .idle g F H := by
  obtain ⟨ready,rfl,rfl⟩ := main
  exact ⟨((h.depot.main_eras ready).weaken ok ref).layer,
    fun _ => h.depot.fit ready real⟩

theorem enter (n : Chair) (f : Fee) (wide : Avg.Wide base U)
    (seat : Seat r v m g F H) :
    let V := (desk (scope m n)).loc U (f.amount (z).year)
    player r v V m g F H ∧ (∀ x, Raw.Patch V.w g x) ∧ (m = .idle → Voucher r) := by
  have ok := (h.depot.room_scope m n).loc wide (f.amount (z).year)
  have ref : (desk (o).Ω).Refines ((desk (scope m n)).loc U (f.amount (z).year)) :=
    ⟨rfl,fun _ hx => h.depot.covers m n hx.1,le_rfl,le_rfl,f.authorized _⟩
  cases seat with
  | main ready =>
    have a₀ := (h.depot.main_eras ready).weaken ok ref
    exact ⟨⟨a₀.layer,by simp [Chair.extra]⟩,a₀.patch,by simp⟩
  | side ready =>
    have a₀ := (h.depot.side ready).loc (deskWide wide _) (f.authorized _)
    exact ⟨⟨a₀.layer,by simp [Chair.extra]⟩,a₀.patch,by simp⟩
  | plain pr =>
    have a₀ := (h.offers.plain pr).loc (deskWide wide _) (f.authorized _)
    exact ⟨⟨a₀.layer,by simp [Chair.extra]⟩,a₀.patch,by simp⟩
  | paid cheap =>
    -- No qualification needed inside this guest step.
    have a₀ := (h.offers.paid cheap v).loc (deskWide wide _) (f.authorized _)
    have play := a₀.layer
    rw [paidAccount, Ledger.bill_append, Entry.push, Bill.layer_push] at play
    exact ⟨⟨play,_,h.offers.fit cheap v,rfl⟩,a₀.patch,by simp⟩
  | idle paid =>
    intro V
    have rref : (till .royal).Refines V :=
      ⟨rfl,ref.sub,le_rfl,le_rfl,f.royal_max _⟩
    obtain ⟨Y,paid,real⟩ := paid
    obtain ⟨B,J,p⟩ := paid.pass
    have vac := Receipt.Vac.weaken p.vac rref
    refine ⟨⟨Y,B,J,?_⟩,vac.patch,fun _ => paid.voucher⟩
    exact
      { p with
        vac := vac
        opt := Receipt.Opt.weaken p.opt rref
        peel := fun t => h.sit ok ref (p.peel t) (real t) }

end

variable [SkipTheory] [Avg.PassageTheory]
open Raw

/-- Comparison through authorized fees. -/
theorem compare {p : ℝ} {g' F' : MF} {H' : OH}
    (here : AtStation s U) (pol : s.compat f m n)
    (left : Seat r v m g F H) (right : Seat r v n g' F' H')
    (price : PriceOn U p (g - g')) :
    Gains (a).lam (z).year U (scope m n) (f.amount (z).year) p g F H g' F' H' := by
  have wide := h.wide here
  have roomy := (here.spacious h.grounds.weather).berth h.grounds.weather
  obtain ⟨ll,lp,lv⟩ := h.enter n f wide left
  obtain ⟨rr,rp,rv⟩ := h.enter m f wide right
  rw [scope, shared_comm] at rr
  let V := (desk (scope m n)).loc U (f.amount (z).year)
  have ok : V.OK := (h.depot.room_scope m n).loc wide _
  have view : V.Views U := World.loc_views ..
  have pair : Paired V U m.extra (stamp r m) n.extra (stamp r n) := by
    refine pairing here pol (h.depot.room.loc wide _) (h.depot.room_plate.loc wide _)
      roomy h.scout ?_
    intro either
    have vc := either.elim lv rv
    exact ⟨vc.scout,vc.migrate⟩
  have cmp := Session.compare (h.matchesAt v here pol) pair ok view
  exact gains cmp ok (deskWide wide (scope m n)) (loss _) ll rr lp rp price

theorem high {g g'} (left : Cheap g) (right : Cheap g') (v) :
    PriceOn port₀ target ((half g).H v - (half g').H v) := by
  have price : PriceOn Set.univ ((y).year.cheap 0 / 3) (Call.tint (g v) - Call.tint (g' v)) := by
    intro x _
    rw [price_matrix_iff]
    have hp := (left.price v x).sub (right.price v x)
    rw [sub_sub_sub_cancel_right] at hp
    intro i j
    change Price _ ((g v x i j : KC) - (g' v x i j : KC))
    rw [← KC.ofK_sub]
    exact (price_matrix_iff.mp hp i j).ofK
  have gain := h.compare (r := counter) (f := .ward) .whole (m := .paid) (n := .paid) rfl
    (.paid left) (.paid right) price
  intro u hu
  exact (gain.opt u ⟨hu,trivial⟩).mono (le_min (EraRates.target_fee _) EraRates.target_debit)

end Bank

end

/-! ## Divergence recovery -/

open ZoomCalc Silo Stage Scope Invoice Score E.Engine

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

local notation "y" => nowTicket.slip
local notation "z" => nextTicket.slip
local notation "a" => Scenario.hall
local notation "o" => Radios.main
local notation "port₀" => Plate.fullBand

open Raw

variable [Bell] [AlmanacTables] [Pen.Press] [Pen.Chief]

/-- The invoice recovery principle we need. -/
def FromPure : Prop :=
  ∀ {l : Ledger} {W : World} {g F H U q p}, Answer l W g F H → W.Wide U →
    q + 10^6 * W.w ≤ W.e → l.Pure W U q →
    PriceOn U p F → PriceOn U (min q (p + W.gain)) (Raw.div g F)

variable {Ω : Avg.Port} {U : Set K4} {L : Crown.Stage K} {i : Year.Cell} {S : Finset Year.Cell}

theorem slipClean [Stave.Theory] (valid : (slip L i).Valid (desk Ω))
    (wide : Avg.Wide base U) (steady : Steady L i U) (q) :
    (slip L i).Clean U q := by
  have width := slipWide wide L i
  refine ⟨width, fun _ hx => ?_⟩
  refine ⟨valid.ready.clean_of_whole width steady hx, ?_⟩
  intro _ _ _ _ _ _ _ _
  refine ⟨⟨0, Hol.const 0⟩, ?_⟩
  change Price _ (_ * difZ (fun _ => (0 : KC)) _ _)
  rw [difZ_const, mul_zero]
  exact .zero

variable [Guarantee]

private theorem recover [Stave.Theory] (rule : FromPure)
    {g F H p} (answer : Answer (account L S) (desk Ω) g F H)
    (wide : Avg.Wide base U) (f : Fee)
    (each : ∀ i ∈ S, Steady L i U ∨ (f = .ward ∧ 3 ≤ i.rank.val)) :
    PriceOn U p F → PriceOn U (min (f.amount (z).year) (p + (desk Ω).gain)) (Raw.div g F) := by
  have margin := f.pure (z).year
  refine rule (p := p) (q := f.amount (z).year) answer (deskWide wide _) margin ?_
  intro e he
  obtain ⟨i,hi,rfl⟩ := (Ledger.mem_year ..).mp he
  have valid := slip_valid answer.valid hi
  obtain steady | ⟨rfl,tall⟩ := each i hi
  · exact .inl (slipClean valid wide steady _)
  · exact .inr ⟨margin,valid.toGood.expensive99.mono (Fee.ward_pure _ tall)⟩

variable [Relay.Press] [T.Disk.Engine] [Cast] [Hand] [RSky.Lamp] [NomNext] [Geo.Widget]
variable [Radios] [Stave.Theory]

theorem Depot.main_rec (h : Depot) (rule : FromPure) (grounds : Grounds) (b : Air)
    (wide : Avg.Wide base U) (low : U ⊆ landing) :
    ((o).layer .full b).Rec U (Fee.ward.amount (z).year) (z).year.spin := by
  rintro _ _ _ _ ⟨ready,rfl,rfl⟩
  exact recover rule (h.main ready) wide .ward fun i hi =>
    .inl fun e => (grounds.main b i hi e).sub low

variable [T.Glide.Early]

omit [Stave.Theory] in
theorem Depot.side_bare [RawTheory] [RawTune] (h : Depot) {v g}
    (ready : (o).Ready .full (eras v) g) :
    Bare port₀ g (sideF v g) (sideH v g) := by
  have ans := h.side ready
  suffices Pair : Price cushion (sideF v g - Raw.E (a).lam g) ∧
      PriceOn port₀ cushion (sideH v g - Score.Q g) from ⟨Pair.1,Pair.2⟩
  refine ans.expensive (EraRates.cushion_target.trans EraRates.target_cap) ?_
  intro e he
  obtain ⟨i,hi,rfl⟩ := (Ledger.mem_year ..).mp he
  have valid := slip_valid ans.valid hi
  exact valid.toGood.expensive99.mono (EraRates.cushion_target.trans (EraRates.target_cheap _))

theorem Depot.side_rec (h : Depot) (rule : FromPure) (grounds : Grounds)
    (v) (f : Fee) (w : Wedge U)
    (clear : f = .royal → ∀ x ∈ U, ¬(z).dial.Admit (a).ann 390 x) :
    (sideLayer v).Rec U (f.amount (z).year) (z).year.spin := by
  rintro _ _ _ _ ⟨ready,rfl,rfl⟩
  refine recover rule (h.side ready) (w.spacious.base grounds.weather) f ?_
  intro i hi
  obtain ⟨hplain,short|four⟩ := mem_side.mp hi
  · have hm := grounds.main (eras v) i (mem_main.mpr ⟨hplain,short⟩)
    rw [rotary_eras] at hm
    exact .inl fun e => (hm e).sub (fun _ hx => w.low hx)
  · cases f with
    | ward => exact .inr ⟨rfl,by rw [four]; decide⟩
    | royal => exact .inl (grounds.ward v w (clear rfl) i hi four)

theorem Depot.idle_rec [E.Size] [G.Office] [RawTheory]
    (h : Depot) (rule : FromPure) (grounds : Grounds)
    (r v) (w : Wedge U) :
    (PaidFare r v).Rec U (Fee.ward.amount (z).year) (z).year.spin := by
  rintro g F H q ⟨Y, paid, _⟩
  have stock : (spine v).Rec U (till .ward).e (till .ward).gain :=
    h.main_rec rule grounds _ (w.spacious.base grounds.weather) (fun _ hx => w.low hx)
  have ok : (till .ward).OK := h.room.ok.changeE _
  have step := (paid.voucher.clean w ok).recovers ok
  have layer : (Exchange.advance (till .ward) r (spine v)).Rec U
      (Fee.ward.amount (z).year) (z).year.spin :=
    RawTheory.rec_more step (fun _ => stock)
  obtain ⟨B,J,p⟩ := paid.pass
  have smaller : (till .royal).Refines (till .ward) :=
    ⟨rfl,Set.Subset.rfl,le_rfl,le_rfl,Fee.ward.royal_max _⟩
  have play : Exchange.advance (till .ward) r (spine v) g F H :=
    ⟨Y,B,J,{ p with
      vac := Receipt.Vac.weaken p.vac smaller
      opt := Receipt.Opt.weaken p.opt smaller }⟩
  exact layer play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase
