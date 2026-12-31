module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bundle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel.Shine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.OrthPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Tables of the static solves

Getting compact-call quotes, at year pricing:

* Finale. From an expansion, analyze at the terminal cut and
  close out the quote: receipts, symmetry and width.
* Platform. How to install that expansion given a regime of pens
  and (if present) one more packet, from a terrain license and
  a guest warrant.
* Agenda. Arrange the verification using actual years, via
  broad-weather terrain and regimes from brochures. We get
  the tables subject to `AgendaTheory` (so what remains is
  to honor the warrant when this theory needs it).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay
section
open ZoomCalc Crown

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [D.G.Office]
variable [Zoom]

open Rotate Invoice Peel Plate Set

/-! ## Finale -/

namespace Bundle

variable {b : Bundle} {z : Year}

/-- Earmark the invoice's guest entry. -/
def place (b : Bundle) : Visit b.plan := by
  rcases b with ⟨⟨t, t', q, f, _|_, s⟩, l, l', Λ, c, g⟩
  · exact fun h => (Bool.false_ne_true h).elim
  · exact fun _ => t.filmIssue.receipt 0 0

variable (w : b.Rig z) (u : User w.agency) (G : w.agency.board.Stack)

/-- Reading the endpoint. -/
abbrev film : Show b.plan.tune (b.alphabet z) Unit where
  hall := w.agency.hall
  lines := u.lines 0
  cuts := w.agency.board.cuts G
  inputs := u.ink 0 b.script.plays
  index := ()
  degree := w.agency.cap
  receipts v := ((Riders.quiet b.silent b.place).issue u b.script.plays (focus v)).receipts
  world := b.world z

variable {w u G}

namespace Practice

omit [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief] [D.G.Maker] in
private theorem visit : Ledger.visit b.plan b.place =
    if b.guest then [Entry.guest _ (b.issue.receipt 0 0)] else [] := by
  rcases b with ⟨⟨t, t', q, f, _|_, s⟩, l, l', Λ, c, g⟩ <;> rfl

omit [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief] [D.G.Maker] in
private theorem accepts {i : D.G.Issue} (W) :
    (i.receipt 0 0).Accepts W (D.G.Office.single i 0 0).play := by
  rw [D.G.Issue.receipt]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [sub_self]; exact Price.zero

variable (p : Practice w u G)
include p

theorem fits (k) : b.place.Fits u k := by
  rcases b with ⟨⟨t, t', q, f, _|_, s⟩, l, l', Λ, c, g⟩
  · exact .absent Bool.false_ne_true
  · exact
      { pilot := fun g θ => (eq_of_heq (p.pilot g k θ)).symm
        accepts := fun g => by
          rw [eq_of_heq (p.single g k)]
          exact accepts _ }

theorem ledger (v) : b.place.screenLedger w.agency b.script (focus v) = b.invoice v := by
  have e : b.plan.years w.agency.m = b.plan.years b.mile := funext p.years
  rw [Visit.screenLedger, e, p.card, Ledger.card, Ledger.collection, visit]
  rfl

theorem score (v) : (film w u G).score v = u.score (focus v) :=
  p.built.score _

theorem eff : (film w u G).eff univ = b.E := by
  funext v
  rw [Show.eff, p.score]
  exact congrArg Prod.fst (p.reply (focus v))

theorem action : (film w u G).action univ = b.H := by
  funext v
  rw [Show.action, p.score]
  exact congrArg Prod.snd (p.reply (focus v))

theorem H : (film w u G).H univ = b.Hre :=
  funext fun v => funext fun z => congrArg KC.re (congrFun (congrFun p.action v) z)

variable [Invoice.Theory]

theorem audit (v) :
    let d := film w u G
    (d.score v).Audit (d.ink v) d.degree (d.receipts v) d.world := by
  dsimp only
  rw [p.score]
  exact ((p.fits (focus v)).statement b.silent p.built p.use (.ordinary (p.paid _))).audit

theorem answer [RawTheory] (v) :
    Answer (b.invoice v) (b.world z) (b.bed v) (b.E v) (b.H v) := by
  have h := (p.fits (focus v)).answer b.silent p.built p.use (.ordinary (p.paid _)) .badge
  rw [p.ledger, p.screen] at h
  exact h

theorem metric (v) : (film w u G).metric univ v = b.bed v :=
  ((p.audit v).terminal 0).trans ((Series.eval_single _ 0 _).trans (ite_eq_left (by simp)))

theorem g : (film w u G).g univ = b.g := by
  funext v x
  rw [Show.g, p.metric]
  exact Matrix.ext fun _ _ => KC.ofK_re _

theorem graph : (film w u G).graph univ = fun v => (b.prize v).graph := by
  unfold Show.graph
  rw [p.g, p.H]
  rfl

end Practice

/-! ## Closing a quote -/

/-- Symmetries needed at the endpoint (in the sense of solver mirrors). -/
structure Acts (w : b.Rig z) (u : User w.agency) (G : w.agency.board.Stack)
    (ν : K → K) (e : Spacing K) : Prop where
  real (v) : (film w u G).Mirrored .real 1 v v
  spin {v v' t θ} : b.Move ν e v v' t θ → (film w u G).Period v v' t θ
  scale (v) {c} : High 0 (c-1) → (film w u G).Mirrored .ident c v v

/-- All additional criteria at the solver endpoint. -/
structure Finale (w : b.Rig z) (u : User w.agency) (G : w.agency.board.Stack)
    (ν : K → K) (e : Spacing K) : Prop extends Practice w u G, Acts w u G ν e where
  ready : ∃ half, b.Ready half
  long : b.plan.visits → (b.meter z).m.Long
  hall : b.t.hall.Link b.t.print.hall
  date : b.t.slip.toAlmanac.Link b.t.print.year
  lit : b.plan.visits → (D.G.Office.pilot b.issue).Lit (b.world z)
  w_le : w.wA ≤ width b.year
  porch : w.agency.Porch u.root w.wA

namespace Finale
variable {ν : K → K} {e : Spacing K} (p : Finale w u G ν e)
include p

theorem meter : (b.meter z).OK := p.built.licensed.meter.ok

theorem pay : 100 * width b.year ≤ wage z := by
  rcases p.meter.mileage with h | h
  · rw [show z = b.year from h]
    xpay b.year.pos []
  · have h₁ : b.year.menu.Next z.menu := h.1
    have h₂ : z.x = b.year.f := h.2
    xpay b.year.pos [h₁, h₂]

theorem light (g) : (b.place g).pilot.Lit (b.world z) := by
  rcases b with ⟨⟨t, t', q, f, _|_, s⟩, l, l', Λ, c, bed⟩
  · exact (Bool.false_ne_true g).elim
  · exact p.lit g

theorem span : (film w u G).Width (width b.year) univ where
  pos := by xpay b.year.pos []
  pay := p.pay.trans (show wage z ≤ z.reserve by xpay z.pos [])
  lower := isLowerSet_univ
  reach {n f} hn hf := by
    change w.agency.board.cuts G univ n f at hf
    rw [Score.Board.cuts, p.built.last] at hf
    rw [Score.Board.read] at hf
    have ht : w.agency.last u.root ⊤ n f := by
      cases hf with
      | intro y e => exact ⟨y, p.porch.ground.mono le_top hn e.1, e.2⟩
    exact ((p.porch.last hn ht ()).mono' p.w_le).hol
  angular {f} hf x hx :=
    (p.built.licensed.aperture.bandwidth.broad f hf ((), x.1) x.2 hx).mono (disc_anti p.w_le)

variable [Invoice.Theory]

theorem ok : (film w u G).OK where
  player := p.built.played p.use
  cap _ hn := hn
  aperture _ := Subset.rfl
  audit := p.audit
  port := Subset.rfl
  real := p.real
  dilation v := by filter_upwards [disc_mem_nhdsZ 0] with c hc using p.scale v hc
  healthy := by
    rw [p.g]
    exact p.ready.choose_spec.healthy

theorem dossier [RawTheory] : b.Dossier z where
  practice := ⟨w, u, G, p.toPractice⟩
  ready := p.ready
  long := p.long
  hall := p.hall
  date := p.date
  invoice := p.answer
  visible v := by
    rw [← p.ledger]
    exact (p.fits _).visible b.silent p.built p.use (.ordinary (p.paid _)) p.light
  symm v x := by
    rw [← p.eff]
    exact (p.audit v).symm isLowerSet_univ 0 x

variable [ShineTheory]

theorem shine : (film w u G).Shining (width b.year) univ :=
  p.ok.terminal p.span

open scoped Matrix

theorem sync {v v' t θ} (m : b.Move ν e v v' t θ) : b.Sync v v' (.az t θ) := by
  have k := p.spin m
  constructor
  · intro x
    rw [← p.eff]
    refine (k.eff univ (mem_univ x)).trans ?_
    rw [Map.mat_apply]
    exact congrArg _ (Matrix.ext fun i j => by rw [Matrix.map_apply, Map.scalar_apply]; rfl)
  · intro x ξ h
    have := k.action isLowerSet_univ (z := (x, ξ)) h
    rw [p.action] at this
    simpa [Map.lift, Map.scalar_apply] using this
  · intro x ξ h
    have := (p.shine.like k).2 (x, ξ) (band_subset_slit h)
    rw [p.graph] at this
    have hpos : rigid t θ (x, ξ) =
        ((Iso.az t θ).pos x, Fin.tail ((Iso.az t θ).m *ᵥ Fin.cons 0 ξ)) :=
      Prod.ext (rigid_fst t θ (x, ξ)) (show (rigid t θ (x, ξ)).2 =
          Fin.tail ((Iso.az t θ).m *ᵥ Fin.cons 0 ξ) by
        change _ = ksp (Iso.azMat θ *ᵥ ktx 0 (x, ξ).2)
        rw [az_spatial, ksp_ktx])
    rw [hpos] at this
    exact this

theorem quote [Foyer.Seal] [Foyer.LinenTheory] [RawTheory] : b.Quote ν e z where
  meter := p.meter
  world := p.ok.ok
  wide := by rw [← p.eff]; exact p.shine.uniform
  bare v x := ((Score.Bill.bareE (p.answer v).layer (p.answer v).ok) x).mono (by
    change wage z ≤ min z.cap (z.reserve - 10000 * (z.x * c 191))
    xpay z.pos [])
  film := by
    have f := p.shine.film
    rw [p.g, p.H] at f
    exact { f with pay := p.pay
                   price := fun v x hx => (f.price v x hx).mono
                     (show wage z ≤ z.reserve by xpay z.pos []) }
  real_E v x i j := by rw [← p.eff, ← p.shine.real_eff v x i j]; simp
  real_H v x ξ h := by rw [← p.action, ← p.shine.real_H v (x, ξ) h]; simp
  euler v x ξ a h ha := by
    rw [← p.action]
    change _ = (algebraMap K KC a)^2 * _
    rw [← map_pow, ← Algebra.smul_def]
    simpa [Map.lift] using (p.scale v ha).action isLowerSet_univ (z := (x, ξ)) h
  sync := p.sync
  sealed := Foyer.LinenTheory.key.mpr p.dossier

end Finale

/-! ## Criteria for the symmetries -/

/-- Guest criteria. Availability is under the guest prescription of G. -/
structure MirrorGuest (i : D.G.Issue) : Prop where
  seed (t θ star) :
    IntK (t / (2*K.pi)) → IntK (i.h.mz * θ / (2*K.pi)) →
    GuestSeedMatch ⟨.az t θ, star⟩ univ false (.refl _)
      (D.G.Office.single i 0 0) (D.G.Office.single i 0 0)
  pilot (t θ star c) :
    0 < c → ExactPrice 0 c →
    PilotMatch ⟨.az t θ, star⟩ univ fullBand c false fullBand fullBand
      (D.G.Office.pilot i) (D.G.Office.pilot i)

section
omit [Request] [Design] [Forecast] [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
  [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [D.G.Office]

theorem azDomain (t θ star) {c : K} (hc : ExactPrice 0 c) :
    Domains ⟨.az t θ, star⟩ univ fullBand c fullBand fullBand := by
  refine ⟨fun _ _ => ⟨0, subset_univ _⟩,
    ⟨hc.ne_zero, fun _ h => ⟨0, band_disc le_rfl h⟩, Subset.rfl, ?_⟩, fun _ _ => trivial⟩
  rintro ⟨x, p⟩ hp
  change ExactPrice 0 (c • _)
  simpa only [zero_add] using hc.smul ((Iso.az t θ).exactPrice_m_mulVec.mpr hp)

theorem tint_match {φ : Map} {g g' : Cloth K} (h : NomMatch φ.iso univ g g') :
    FieldMatch φ univ (Call.tint g) (Call.tint g') := by
  intro x hx
  rw [Map.mat_apply, Iso.mat]
  have hsc : (Call.tint g x).map φ.scalar = Call.tint g x :=
    Matrix.ext fun _ _ => Map.scalar_ofK _ _
  rw [hsc]
  change (g' _).map (algebraMap K KC) = _
  rw [h hx, Matrix.map_mul, Matrix.map_mul]
  rfl
end

omit [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
    [D.E.Size] [D.G.Maker] [D.G.Office] in
theorem Move.self {ν e v} : b.Move ν e v v 0 0 where
  round := by rw [sub_self]; exact .zero
  az := by rw [mul_zero, zero_div]; exact .zero
  bed := by rw [Iso.az_zero]; intro x _; simp
  coat := by rw [Iso.az_zero]; intros a ha j d b z x; simp

variable [Relay.Head] [Relay.Loom]
open Passport

/-- A call over one or two brochure portfolios. -/
structure Program (b : Bundle) (ν : K → K) (e : Spacing K) (B B' : Brochure)
    : Prop extends b.Form ν B B' where
  now : Evidence e B b.q (Toll.base b.year)
  ahead : b.fast.Nonempty → Evidence e B' .lite (Toll.base b.year)
  mz : B.hall.mz = B'.hall.mz
  pos : 0 < e.inherited
  whole : IntK e.inherited⁻¹

variable [Rotate.GlassTheory] [ArcTheory] {ν : K → K} {e : Spacing K} {half : Bool} {B B' : Brochure}

namespace Program
variable (p : Program b ν e B B') (r : b.Ready half)
    {v v' t θ : K} (m : b.Move ν e v v' t θ)

omit [D.E.Size] [Pen.Press] [Pen.Chief] [D.G.Maker] [D.G.Office]
include p r m

/-- The cells' own lobbies (not yet relaxed or otherwise shifted). -/
theorem slow (star) {a} (ha : a ∈ b.slow) :
    CellMatch ⟨.az t θ, star⟩ univ fullBand 1 b.year b.t.slip.leaflet a false true
      (b.t.lobby (b.l v) b.q) (b.t.lobby (b.l v') b.q) := by
  have az := m.az
  have i := r.slow ha
  unfold Call.year
  rw [p.ledger, p.ledger]
  rw [p.ticket] at i az ⊢
  exact p.now.cell i m.round az

theorem fast (star) {a} (ha : a ∈ b.fast) :
    CellMatch ⟨.az t θ, star⟩ univ fullBand 1 b.t'.slip.year b.t'.slip.leaflet a false true
      (b.t'.lobby (b.l' v) .lite) (b.t'.lobby (b.l' v') .lite) := by
  have az := m.az
  rw [p.ticket] at az
  have i := r.fast ha
  rw [p.ledger', p.ledger']
  rw [p.ticket'] at i ⊢
  exact (p.ahead ⟨_, ha⟩).cell i m.round (p.mz ▸ az)

omit r [ArcTheory] [GlassTheory] in
theorem turn : IntK (t / (2*K.pi)) := by
  have h := p.whole.mul m.round.fast
  rwa [← mul_div_assoc, inv_mul_cancel_left₀ p.pos.ne'] at h

end Program

namespace Practice

variable (h : Practice w u G)
include h
section
omit [Relay.Head] [Relay.Loom] [GlassTheory] [ArcTheory]
variable (guest : b.plan.visits → MirrorGuest b.issue)
include guest

private theorem pilot_match (g k k' s s' t θ star) {c : K} (hc : 0 < c) (e : ExactPrice 0 c) :
    PilotMatch ⟨.az t θ, star⟩ univ fullBand c false fullBand fullBand
      ((u.guest g).line.pilot k s) ((u.guest g).line.pilot k' s') := by
  rcases b with ⟨⟨a, a', q, f, _|_, n⟩, l, l', Λ, coat, bed⟩
  · exact (Bool.false_ne_true g).elim
  · rw [eq_of_heq (h.pilot ..), eq_of_heq (h.pilot ..)]
    exact (guest g).pilot t θ star c hc e

private theorem seed_match (g k k' star) {t θ}
    (ht : IntK (t / (2*K.pi))) (hz : IntK (b.t.hall.mz * θ / (2*K.pi))) :
    GuestSeedMatch ⟨.az t θ, star⟩ univ false (.refl _)
      ((u.guest g).single k) ((u.guest g).single k') := by
  rcases b with ⟨⟨a, a', q, f, _|_, n⟩, l, l', Λ, coat, bed⟩
  · exact (Bool.false_ne_true g).elim
  · rw [eq_of_heq (h.single ..), eq_of_heq (h.single ..)]
    exact (guest g).seed t θ star ht hz

omit guest in
private theorem mirror {φ c f π v v'}
    (s : ScoreSync φ univ fullBand c f π w.agency.D (u.score (focus v)) (u.score (focus v'))
      (u.ink 0 b.script.plays (focus v)) (u.ink 0 b.script.plays (focus v'))) :
    (film w u G).Mirrored φ c v v' := by
  use f
  rw [h.score, h.score]
  exact s.eval (fun _ h => h)

end

variable [Rotate.CrownTheory]
variable (guest : b.plan.visits → MirrorGuest b.issue)
include guest

omit [Relay.Head] [Relay.Loom] [GlassTheory] [ArcTheory] in
private theorem scale (v c) (hc : High 0 (c-1)) : (film w u G).Mirrored .ident c v v := by
  have ec : ExactPrice 0 c := by
    simpa only [add_sub_cancel] using (ExactPrice.one.add hc)
  have cp : 0 < c := by
    by_contra! hz
    exact ExactPrice.one.low (hc.of_abs_le (by
      simpa [abs_of_nonpos (sub_nonpos.mpr (hz.trans zero_le_one))] using hz))
  refine h.mirror ((CrownGeometry.dilate h.built.licensed cp ?_ ?_
    (fun hv => (b.silent hv).elim)).sync_self h.built.licensed
      h.built.booking h.built.allows h.use)
  · have d := (azDomain 0 0 false ec).phase
    rw [Iso.az_zero] at d
    exact d
  · intro g θ
    have d := h.pilot_match guest g (focus v) (focus v) θ θ 0 0 false cp ec
    rw [Iso.az_zero] at d
    exact d

variable (p : Program b ν e B B') (r : b.Ready half)
include p r

private theorem spun {v v' t θ} (m : b.Move ν e v v' t θ) (star) :
    (film w u G).Mirrored ⟨.az t θ, star⟩ 1 v v' := by
  let φ : Map := ⟨.az t θ, star⟩
  suffices m' : CrownMatch φ univ fullBand 1 .off (fun _ => true) (.refl _)
      (badgePerm φ (.refl _)) w.agency.D
      u b.script.plays (focus v) u b.script.plays (focus v') from
    h.mirror (m'.sync h.built.licensed h.built.booking h.use
      h.built.licensed h.built.booking h.use)
  refine
    { domains := azDomain _ _ _ .one
      years := rfl
      leaflet _ := rfl
      cell i := ?_
      guest g _ _ _ := h.pilot_match guest _ _ _ _ _ _ _ _ zero_lt_one .one
      tone g := (b.silent g).elim
      coverage := ⟨h.built.licensed.down, fun _ h => h, ?_⟩
      token := TokenMatch.badge ..
      lambda := (φ.scalar_ofK _).symm
      bed := InSync.single 0 (tint_match m.bed)
      pen i _ _ _ := ?_
      guestSeed g := h.seed_match guest _ _ _ _ (p.turn m) m.az
      toneSeed g := (b.silent g).elim }
  · change CellMatch _ _ _ _ _ (w.agency.terrain.stage (focus v) _).leaflet ..
    rw [h.stage, h.stage, h.years]
    rcases i with ⟨_ | _, a, ha⟩
    · exact p.fast r m star ha
    · exact p.slow r m star ha
  · intro n hn
    change (perm _ n).size ≤ b.year.depth
    rw [size_perm]; exact hn
  · rcases i with ⟨_ | _, a, ha⟩
    · exact InkMatch.zero true
    · apply InkMatch.global
      intro l d σ z x
      change b.coat v' a l (d ^^ false) (σ ^^ star) _ = φ.scalar (b.coat v a l d σ _)
      rw [m.coat a ha l, Map.scalar_apply]
      cases star
      · simp [φ]
      · simp [φ]
        exact ((r.coat a ha).conj v l d σ _).symm

theorem acts : Acts w u G ν e where
  real v := by
    have k := h.spun guest p r (Move.self (v := v)) true
    rw [Iso.az_zero] at k
    exact k
  spin m := h.spun guest p r m false
  scale v := h.scale guest v _

end Practice
end Bundle
end

/-!
## Licensing the static call

Given the terrain at a single or pair of years, we set the
regime for installing a vertical expansion and making calls.
Takes in particular a warrant for using an auxiliary wave packet,
if present; we'll go on to construct all these certificates.
-/

section
open ZoomCalc Crown Counter Plate Set

variable [Request] [Design] [Forecast]

namespace Bundle

/-! ### Widths

We'll use `limit` itself as the accepted width in the ground
grammar (thus also as our air width). On output and for angular
factors we budget twice that.
-/

abbrev budget (y : Year) (half : Bool) := 2 * limit y half

section
variable (y : Year) (half : Bool)

theorem work_width :
    1000 * (Toll.base y).charge ≤ limit y half := by
  cases half
  · exact show 1000 * y.charge ≤ y.B0 by xpay y.pos []
  · exact show 1000 * y.charge ≤ y.x * c 160 by xpay y.pos []

theorem charge_pos : 0 ≤ (Toll.base y).charge :=
  (Toll.base_thin y).charge_pos.le

theorem room :
    limit y half + sip y ≤ budget y half := by
  unfold budget; cases half <;> simp only [limit, Bool.false_eq_true, ↓reduceIte] <;> xpay y.pos []

theorem under : budget y half ≤ width y := by
  unfold budget; cases half <;> simp only [limit, Bool.false_eq_true, ↓reduceIte] <;> xpay y.pos []

theorem coat_room : Coat.width y ≤ limit y half := by
  cases half <;> simp only [limit, Bool.false_eq_true, ↓reduceIte] <;> xpay y.pos []

theorem limit_budget : limit y half ≤ budget y half :=
  (le_add_of_nonneg_right (by xpay y.pos [] : 0 ≤ sip y)).trans (room y half)

theorem charge_budget : 1000 * (Toll.base y).charge ≤ budget y half :=
  (work_width y half).trans (limit_budget y half)

theorem ports [Zoom] :
    Ports (fun _ : Score.Cases Unit Unit => fullBand) (Toll.base y).charge (budget y half) where
  price _ _ h := h.price.mono (neg_nonpos.mpr (charge_pos y))
  low _ _ h := h.low.mono (charge_pos y)
  wide _ _ h := Peel.band_disc ((mul_nonneg (by norm_num) (charge_pos y)).trans
    (charge_budget y half)) h

end

variable [Zoom]
variable {b : Bundle} {z : Year} {half : Bool}

/-- How to bill. -/
structure Dates (b : Bundle) (z : Year) : Prop where
  ok : (b.meter z).m.OK
  year : b.fast.Nonempty → z = b.t'.slip.year
  long : b.fast.Nonempty → (b.meter z).m.Long
  guest : b.guest → (b.meter z).m.Long

namespace Dates
variable (d : Dates b z)
include d

theorem budget_w (half) : budget b.year half ≤ (b.meter z).w := by
  apply (under _ _).trans
  apply le_trans (show width b.year ≤ b.year.x * c 190 from by xpay b.year.pos [])
  exact mul_le_mul_of_nonneg_right d.ok.x_mono (by positivity)

theorem net : z.netDues ≤ Coat.fee b.year := by
  rw [Year.netDues]
  rcases d.ok with e|e
  · rw [show z = b.year from e]
    xpay b.year.pos []
  · have h₁ : b.year.menu.Next z.menu := e.1
    have h₂ : z.x = b.year.f := e.2
    xpay b.year.pos [h₁, h₂]

variable [D.E.Size]

set_option exponentiation.threshold 4096 in
theorem good : b.plan.Good (b.meter z) where
  ok := ⟨d.ok, Toll.base_thin _⟩
  long h _ := d.long h
  cameo := by
    rcases b with ⟨⟨t, t', q, f, _|_, s⟩, l, l', Λ, c, g⟩
    · exact Nat.zero_le _
    · change 65536 ≤ _
      exact (le_trans (by decide) (Slot.base_step _).le).trans (c_start (by decide))

theorem entry [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
    (r : b.Ready half) (i : b.plan.Leaf) (j) :
    budget b.year half ≤ (i.key (b.meter z).m).w j := by
  rcases i with ⟨_ | _, a, ha⟩
  · apply (under _ _).trans
    apply le_trans _ (z.width_bounds _ _).1
    have h : z.x = b.year.f := (d.long ⟨_, ha⟩).2
    unfold Year.B0
    rw [h]
    xpay b.year.pos []
  · apply le_trans _ (b.year.page_gap (Year.aim_lt_pen a) 0 j)
    apply le_trans _ (mul_le_mul_of_nonneg_right (b.year.width_bounds _ _).1 (by positivity))
    cases half
    · exact show 2 * b.year.B0 ≤ _ by xpay b.year.pos []
    · exact (Finset.notMem_empty _ ((r.empty rfl) ▸ (show a ∈ b.slow from ha))).elim

end Dates

variable [D.E.Size]

theorem visit (h : b.plan.visits) : b.guest := by
  rcases b with ⟨⟨t, t', q, f, _|_, s⟩, l, l', Λ, c, g⟩ <;> exact h

/-- Air is all coefficients at admitted width. -/
abbrev air (b : Bundle) (half : Bool) (f : DSL.Ground Unit Unit) : Prop :=
  ∀ a, UniformZ (limit b.year half) (f a)

/-- The static regime, depending on the terrain and additional
angular factors for a guest. -/
abbrev booth (b : Bundle) (z : Year) (half : Bool) (e : Terrain b.plan Unit Unit)
    (F : Factors Unit Unit) : b.Rig z where
  terrain := e
  air := air b half
  wA := budget b.year half
  ether := Pool.ether (e.offers ∪ F)

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]

/-- Criteria on static terrain. -/
structure Platform (b : Bundle) (z : Year) (half : Bool)
    (e : Terrain b.plan Unit Unit) : Prop where
  dates : b.Dates z
  ready : b.Ready half
  firm : e.Firm (b.meter z).m (b.meter z).t (air b half)
  aura : e.Aura (b.meter z).t
  deserves : e.Deserves (b.meter z).m (b.meter z).t
  stage (k i) : e.stage k i = (b.card (k.2 ())).stage i

variable {e : Terrain b.plan Unit Unit}

namespace Platform
variable (p : Platform b z half e) (F : Factors Unit Unit)
include p

theorem basic : (b.booth z half e F).agency.Basic where
  meter := p.dates.good
  stamps := Stamps.good_badge ..
  down := MI.down_size _
  depth _ h := h
  lambda := p.ready.lambda.ofK
  one _ := .const _
  firm := p.firm

theorem licensed [ArcTheory] [TransferTheory] [FilterTheory]
    (q : Qualified (fun _ => fullBand) (budget b.year half) F) :
    (b.booth z half e F).agency.Licensed where
  toBasic := p.basic F
  aperture :=
    { deserves := p.deserves
      charge := charge_budget ..
      budget := p.dates.budget_w half
      entry i := p.dates.entry p.ready i 0
      ports := ports ..
      bandwidth :=
        ((p.deserves.qualified (ports ..) (charge_budget ..)).union q).bandwidth
      takes _ h := Pool.seed (.inl h) }
  frugal h := h.elim
  missing _ h := h.elim

theorem cup [CupTheory] :
    ∃ G, (b.booth z half e F).agency.Cup G (limit b.year half) (budget b.year half) :=
  (p.basic F).cup p.aura
    ((mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 1000) (charge_pos b.year)).trans
      (work_width ..)) (room ..)

theorem card (k) : b.script.card (b.booth z half e F).agency k = b.card (k.2 ()) :=
  congrArg (Card.mk _ · _) (funext (p.stage k))

theorem clear : ClearBed b.script.bed (limit b.year half) where
  wide _ := UniformZ.matrix fun i j => ((p.ready.width.comp
    (show UniformZ _ (fun x : (Unit → K) × K4 => (x.1 (), x.2)) from
      (UniformZ.id.fst.apply ()).pair UniformZ.id.snd)
    (fun _ _ hx => High.pair ((High.fst hx).apply ()) (High.snd hx))).entry i j).ofK
  good k x := by
    have det : (b.script.bed k x).det.re = (b.g (k.2 ()) x).det :=
      (congrArg KC.re ((algebraMap K KC).map_det _)).symm.trans (KC.ofK_re _)
    have h := p.ready.healthy (k.2 ()) x
    exact
      { symmetric := h.symm.map _
        price := by rw [neg_zero]; exact fun i j => (h.price.entry i j).ofK
        negative := det.trans_lt h.det_neg
        lower := det.symm ▸ h.det_low }

theorem nominal (i : b.plan.Leaf) (k x) :
    Price (i.year (b.meter z).m).tol (b.g (k.2 ()) x - (e.stage k i).lobby.base x) := by
  rw [p.stage]
  rcases i with ⟨_ | _, a, ha⟩
  · rw [p.dates.year ⟨_, ha⟩]
    exact p.ready.ahead ⟨_, ha⟩ _ _
  · exact p.ready.now ⟨_, ha⟩ _ _

theorem pays (i : b.plan.Leaf) (k) :
    (b.script.program i k).Pays (i.staff (b.meter z).m) z.netDues := by
  rcases i with ⟨_ | _, a, ha⟩
  · exact .zero _ _
  · exact fun _ _ _ _ => ((p.ready.coat a ha).price ..).mono p.dates.net

theorem tile (a) (ha : a ∈ b.slow) (k : Score.Cases Unit Unit) :
    ((e.soil ⟨.now, a, ha⟩).stave k).tiled = b.tiled a := by
  let i : b.plan.Leaf := ⟨.now, a, ha⟩
  have v := (p.firm.soil i).stave ()
  apply ((v.legal k.2).tiled.trans (v.legal (focus 0).2).tiled.symm).trans
  change ((e.stage (focus 0) i).lobby.stave a).tiled = _
  rw [p.stage]
  rfl

variable [Pen.Press]

theorem accepts (i : b.plan.Leaf) (k) :
    ((b.booth z half e F).agency.snap i k).Accepts (i.key (b.meter z).m)
      (b.script.bed k) := by
  intro x _
  let y := i.year (b.meter z).m
  have h : y.pen i.cell 800000 ≤ y.tol :=
    (y.width_bounds ..).2.le.trans (by xpay y.pos [])
  apply Price.mono _ h
  intro l m
  have h₁ := ((p.nominal i k x).entry l m).ofK
  rw [Matrix.sub_apply, KC.ofK_sub] at h₁
  exact h₁

theorem fresh (i : b.plan.Leaf) :
    (b.script.program i).Fresh (b.booth z half e F).agency i (limit b.year half) := by
  rcases i with ⟨_ | _, a, ha⟩
  · exact .zero
  have h := p.ready.coat a ha
  refine
    { bound := ⟨_, p.pays _⟩
      periodic k :=
        { periodic := fun l d σ x z δ hd => h.periodic (k.2 ()) l d σ z (z+δ) x
            (by simpa using (cartInt_k.mp hd))
          plain := fun l d σ z x ht => h.flat ((p.tile a ha k).symm.trans ht) _ l d σ 0 z x }
      lifts := fun l d σ _ => (h.lifts l d σ).comp
        (show Lifts (fun y : K × (Unit → K) × K4 => (y.1, y.2.1 (), y.2.2)) from
          LiftsOn.id.fst.pair ((LiftsOn.id.snd.fst.apply ()).pair LiftsOn.id.snd.snd))
        (mapsTo_univ ..)
      hol := fun l d σ _ z x => (h.hol l d σ (z, x.1 (), x.2)).comp
        (show Hol (fun y : K × (Unit → K) × K4 => (y.1, y.2.1 (), y.2.2)) _ from
          Hol.id.fst.pair ((Hol.id.snd.fst.apply ()).pair Hol.id.snd.snd)) ?_ }
  intro y hy
  exact ⟨hy.1, disc_anti (coat_room b.year half)
    (High.pair ((High.fst hy.2).apply ()) (High.snd hy.2))⟩

end Platform

/-! ### Playing the expansion

Assume now a warrant for a guest wave, if present.
-/

variable [D.G.Maker] [D.G.Office]

structure Warrant (w : b.Rig z) (G : w.agency.Root) {v} (g : w.agency.Guest v) : Prop where
  ready : g.Ready (w.agency.last G 0)
  accepts : g.line.accepts b.script.bed
  entry : w.wA ≤ g.room.entry
  price (k j) : Price z.netDues ((g.single k).seed j)
  tape (k) : g.single k = b.visitor v
  single (k) : g.single k ≍ D.G.Office.single b.issue 0 0
  pilot (k θ) : g.line.pilot k θ ≍ D.G.Office.pilot b.issue
  credible : b.issue.Credible
  mirror : MirrorGuest b.issue
  lit : (D.G.Office.pilot b.issue).Lit (b.world z)

namespace Platform
variable (p : Platform b z half e)
variable {F : Factors Unit Unit}
variable {G : (b.booth z half e F).agency.Root}
  {g : ∀ v, (b.booth z half e F).agency.Guest v}
  (c : (b.booth z half e F).agency.Cup G (limit b.year half) (budget b.year half))
  (r : ∀ v, Warrant (b.booth z half e F) G (g v))

local notation "w" => b.booth z half e F

abbrev attendee (G : (w).agency.Root) (g : ∀ v, (w).agency.Guest v) : User (w).agency where
  root := G
  book := (w).agency.last G 0
  guest := g
  tone h := (b.silent h).elim

include p c r

theorem booking : (attendee G g).Booking where
  terminal := c.terminal (p.dates.budget_w _) (fun i => p.dates.entry p.ready i _)
  booked := c.booked (fun _ => id)
  holds _ _ _ _ h := h
  guest v := (r v).ready
  tone h := (b.silent h).elim
  guest_stays v := c.stays (r v).entry
  tone_stays h := (b.silent h).elim
  pair _ h := (b.silent h).elim

omit c in
theorem paid (k) : (attendee G g).WellPaid b.script.plays k where
  deposit :=
    { cap _ h := h
      symmetric {n} _ x := by
        change (Series.single 0 (b.script.bed k) n x).IsSymm
        by_cases h : n = 0
        · rw [h, Series.single_same]
          exact (p.clear.good _ _).symmetric
        · rw [Series.single_ne h]
          exact Matrix.isSymm_zero
      pen i _ := p.pays i k
      guest v := (r v).price k
      tone _ _ h := (b.silent h).elim }
  bed {n} _ h := by
    change Price _ (Series.single 0 (b.script.bed k) n)
    rw [Series.single_ne h]
    exact Price.zero

variable [Pen.Press] [ArcTheory] [ElemTheory]

theorem use : (attendee G g).Use b.script.plays :=
  b.script.usable b.silent (p.booking c r)
    (p.clear.header c (Meter.w_pos _).le (Meter.ow_pos _).le)
    ⟨p.accepts F, fun v => (r v).accepts, fun h => (b.silent h).elim⟩
    (fun i => (p.fresh F i).cup ((limit_budget ..).trans (p.dates.entry p.ready i _)) rfl id c)

end Platform

variable [Pen.Press] [Pen.Chief] [Relay.Head] [Relay.Loom]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [Crown.Theory] [CupTheory] [Rotate.CrownTheory] [Rotate.GlassTheory]
variable [Invoice.Theory] [Peel.ShineTheory] [Foyer.Seal] [Foyer.LinenTheory] [RawTheory]

theorem Platform.quote (p : Platform b z half e) {ν s B B'} (a : b.Program ν s B B')
    (hall : b.t.hall.Link b.t.print.hall)
    (date : b.t.slip.toAlmanac.Link b.t.print.year)
    {F : Factors Unit Unit}
    (q : Qualified (fun _ => fullBand) (budget b.year half) F)
    (guest : let w := b.booth z half e F
             w.agency.Licensed → ∀ G, w.agency.Cup G (limit b.year half) (budget b.year half) →
             ∀ v, ∃ g : w.agency.Guest v, Warrant w G g) :
    b.Quote ν s z := by
  let w := b.booth z half e F
  have hl := p.licensed F q
  obtain ⟨G, c⟩ := p.cup F
  choose g r using guest hl G c
  obtain ⟨L, build⟩ := (p.booking c r).build hl w.agency.allows_zero
  have h : Practice w (Platform.attendee G g) L :=
    { built := build
      use := p.use c r
      paid := p.paid r
      card := p.card F
      tape k := funext (fun v => (r v).tape k)
      fast := p.dates.year
      single v := (r v).single
      pilot v := (r v).pilot
      credible v := (r v).credible }
  exact Finale.quote
    { toPractice := h
      toActs := h.acts (fun v => (r v).mirror) a p.ready
      ready := ⟨_, p.ready⟩
      long v := p.dates.guest (visit v)
      hall := hall
      date := date
      lit v := (r v).lit
      w_le := under ..
      porch := c.toPorch }

end Bundle
end

/-!
## Static terrain

For actual yearly tickets: set a platform for each call, from the
supply of geometric checks on portfolios (under broad weather).
-/

section
open ZoomCalc Crown
open Passport Tabs D.G

variable [Request] [Design] [Forecast] [Zoom]

namespace Bundle

/-- Broad weather in the sky of observers for a year. -/
abbrev broadSky (y : Year) : Weather (Fin 3) := broad (Toll.base y)

abbrev observer (ν : K → K) (_ : Unit) (v : Unit → K) : Sky := calm (ν (v ()))

abbrev pull (ν) := casePull id (observer ν)

variable [D.E.Size]

theorem cameo {b : Bundle} (h : b.guest) : b.plan.cameo = D.G.cameo b.issue.menu := by
  rcases b with ⟨⟨t, t', q, f, _|_, s⟩, l, l', Λ, c, g⟩
  · exact (Bool.false_ne_true h).elim
  · rfl

abbrev seat (b : Bundle) (j : Fin b.plan.cameo.colors) : Fin seats :=
  j.cast (congrArg Cameo.colors (cameo (visit (b.plan.visits_of_color j))))

variable [Office]

abbrev visitors (b : Bundle) (j : Fin b.plan.cameo.colors) (_ : Sky) : DSL.Ruling :=
  Office.geo b.issue (seat b j)

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom]

def portfolios (B B' : Brochure) (q : Survey) : Stand → Portfolio (Fin 3)
  | .ahead => folio B' .lite
  | .now => folio B q

/-- Terrain reindexed to the one spectator. -/
def arena (b : Bundle) (B B' : Brochure) (ν : K → K) : Terrain b.plan Unit Unit :=
  (terrain b.plan (portfolios B B' b.q) (visitors b)).reindex (pull ν)

abbrev toll (B : Brochure) := Toll.base B.slip.year
abbrev weather (B : Brochure) := broadSky B.slip.year

structure Season (s : Spacing K) (B : Brochure) (q : Survey) : Prop where
  ev : Evidence s B q (toll B)
  hall : B.hall.Link B.print.hall
  date : B.slip.toAlmanac.Link B.print.year
  pos : 0 < s.inherited
  whole : IntK s.inherited⁻¹

structure GuestPass (B : Brochure) (q : Survey) : Prop where
  credible : B.filmIssue.Credible
  welcome : Welcome (weather B) (toll B) B.filmIssue (folio B q) (all B q)

structure Together (s : Spacing K) (B B' : Brochure) (q : Survey) : Prop where
  ev : Evidence s B' .lite (toll B)
  after : (folio B q).After (weather B) (toll B) (all B q) (folio B' .lite) (all B' .lite)
  earlier : Earlier (weather B) (toll B) B.filmIssue (folio B' .lite) (all B' .lite)

/-- All criteria for a static call, at the brochure level. -/
structure Agenda (b : Bundle) (ν : K → K) (s : Spacing K) (B B' : Brochure)
    (z : Year) (half : Bool) : Prop where
  form : b.Form ν B B'
  ready : b.Ready half
  dates : b.Dates z
  season : Season s B b.q
  guestPass : b.guest → GuestPass B b.q
  together : b.fast.Nonempty → Together s B B' b.q
  mz : B.hall.mz = B'.hall.mz

namespace Agenda

variable {b : Bundle} {ν : K → K} {s : Spacing K} {B B' : Brochure}
  {z : Year} {half : Bool} (a : Agenda b ν s B B' z half)
include a

theorem year : b.year = B.slip.year := congrArg (fun t : Ticket => t.slip.year) a.form.ticket

theorem issue : b.issue = B.filmIssue := congrArg Ticket.filmIssue a.form.ticket

theorem program : Program b ν s B B' where
  toForm := a.form
  now := by rw [a.year]; exact a.season.ev
  ahead h := by rw [a.year]; exact (a.together h).ev
  mz := a.mz
  pos := a.season.pos
  whole := a.season.whole

theorem hall : b.t.hall.Link b.t.print.hall := by rw [a.form.ticket]; exact a.season.hall
theorem date : b.t.slip.toAlmanac.Link b.t.print.year := by rw [a.form.ticket]; exact a.season.date

theorem slow : b.slow ⊆ all B b.q := by unfold all; exact a.form.ticket ▸ a.ready.slow
theorem fast : b.fast ⊆ all B' .lite := by unfold all; exact a.form.ticket' ▸ a.ready.fast

theorem credible (h : b.guest) : b.issue.Credible := by
  rw [a.issue]
  exact (a.guestPass h).credible

theorem welcome (h : b.guest) :
    Welcome (broadSky b.year) (Toll.base b.year) b.issue (folio B b.q) b.slow := by
  rw [a.year, a.issue]
  exact (a.guestPass h).welcome.mono Set.Subset.rfl a.slow

theorem earlier : Earlier (broadSky b.year) (Toll.base b.year) b.issue
    (portfolios B B' b.q .ahead) b.plan.ahead := by
  rw [a.year, a.issue]
  intro i hi
  exact (a.together ⟨_, hi⟩).earlier i (a.fast hi)

theorem diploma : Diploma b.plan (b.meter z).m (Toll.base b.year)
    (broadSky b.year) (portfolios B B' b.q) (visitors b) where
  year
    | .now, _ => a.year.symm
    | .ahead, h => (congrArg (fun t : Ticket => t.slip.year) a.form.ticket').symm.trans
        (a.dates.year h).symm
  valid
    | .now => a.program.now.valid.mono a.slow
    | .ahead => by
      change (folio B' .lite).Valid _ _ b.fast
      rcases b.fast.eq_empty_or_nonempty with h | h
      · rw [h]; exact Portfolio.valid_empty
      · exact (a.program.ahead h).valid.mono a.fast
  after := by
    rw [a.year]
    exact fun i hi d j hj => (a.together ⟨_, hi⟩).after i (a.fast hi) d j (a.slow hj)
  guest j := (a.welcome (visit (b.plan.visits_of_color j))).guest _
  beats j := (a.welcome (visit (b.plan.visits_of_color j))).beats _

theorem stage (k : Score.Cases Unit Unit) (i : b.plan.Leaf) :
    (b.arena B B' ν).stage k i = (b.card (k.2 ())).stage i := by
  change _ = b.stage (b.l _) (b.l' _) i.stand
  rw [a.form.ledger, a.form.ledger']
  rcases i with ⟨_ | _, c, h⟩
  · change Crown.Stage.mk _ ((folio B' .lite).lobby (calm (ν (k.2 ())))) =
      ⟨b.t'.slip.leaflet, b.t'.lobby _ .lite⟩
    rw [a.form.ticket', lobby_calm]
    rfl
  · change Crown.Stage.mk _ ((folio B b.q).lobby (calm (ν (k.2 ())))) =
      ⟨b.t.slip.leaflet, b.t.lobby _ b.q⟩
    rw [a.form.ticket, lobby_calm]
    rfl

variable [ArcTheory]

theorem mild (k) : Stave.Mild (observer ν k) := by
  rcases a.form.simple with rfl | ⟨x, rfl⟩
  · apply Stave.Mild.pi
    intro i
    fin_cases i
    · exact .const 0
    · exact .const 0
    · exact Stave.Mild.id.apply ()
  · exact .const _

theorem reindex : Stave.Reindexes (Function.curry (pull ν)) (Air (broadSky b.year))
    (air b half) := by
  intro f hf k
  have w := work_width b.year half
  apply UniformZ.mono' _ w
  exact (a.mild k).prodLeft.pre
    (mul_nonneg (by norm_num) (charge_pos b.year)) (Cue.uniform hf Set.Subset.rfl)

theorem platform [Tabs.Theory] [Pen.Glass.Theory] :
    Platform b z half (arena b B B' ν) where
  dates := a.dates
  ready := a.ready
  firm :=
    (a.diploma.firm (Toll.base_thin _).balanced (iso_valid _)).pull id _ a.mild a.reindex
  aura := a.diploma.aura.pull id _ a.mild
  deserves := a.diploma.deserves.pull id _ a.mild (charge_pos b.year)
  stage := a.stage

theorem portrait (visits : b.plan.visits) {c : b.plan.tune.Color}
    (hc : c.packet < (b.plan.guestSeat visits).packet) :
    Portrait.On (D.Depth.D0 b.year.x) b.issue.area (Office.eye b.issue)
      ((b.arena B B' ν).palette (Toll.base b.year) c) (air b half) :=
  a.earlier.terrain_pull (Toll.base_thin _) visits b.visitors false a.reindex hc

end Agenda

end Bundle
end

/-! ### Actual calendar -/

section
open ZoomCalc Bundle Passport Counter

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom]
variable [D.E.Size] [D.G.Office] [D.G.Maker] [Pen.Press] [Pen.Chief] [Foyer.Seal]

class Foyer.AgendaTheory : Prop where
  quote [Zoom] {b : Bundle} {ν s B B' z half} :
    Agenda b ν s B B' z half → b.Quote ν s z

namespace Bundle
variable [Foyer.AgendaTheory] [Zoom]
variable {b : Bundle} {ν : K → K} {s : Spacing K} {B B' : Brochure}
  {z : Year} {half : Bool}

abbrev Long (y z : Year) := Mileage.Long ⟨y, z⟩

theorem Season.single {q} (h : Season s B q) (g : b.guest → GuestPass B q)
    (f : b.Form ν B B) (eq : b.q = q) (ne : b.fast = ∅) (r : b.Ready half)
    (l : Long B.slip.year z ∨ z = B.slip.year ∧ b.guest = false) :
    b.Quote ν s z := by
  subst q
  have nope (hh : b.fast.Nonempty) := Finset.not_nonempty_empty (ne ▸ hh)
  rw [← f.ticket] at l
  exact Foyer.AgendaTheory.quote
    { form := f
      ready := r
      dates :=
        { ok := l.elim Or.inr (fun h => .inl h.1)
          year := fun h => (nope h).elim
          long := fun h => (nope h).elim
          guest := fun h => l.resolve_right fun a => Bool.false_ne_true (a.2.symm.trans h) }
      season := h
      guestPass := g
      together := fun h => (nope h).elim
      mz := rfl }

theorem Season.annual (h : Season s B .full) (ex : Exhibit B) (l : Long B.slip.year z) :
    Foyer.Annual B s z where
  long f eq ne r := h.single (fun _ => ⟨ex.credible, ex.welcome⟩) f eq ne r (.inl l)
  short f eq ne r ng := h.single (fun _ => ⟨ex.credible, ex.welcome⟩) f eq ne r (.inr ⟨rfl, ng⟩)

theorem Season.duo (h : Season s B .full) (ex : Exhibit B)
    (l : Long B.slip.year B'.slip.year)
    (hg : Together s B B' .full) (mz : B.hall.mz = B'.hall.mz)
    (f : b.Form ν B B') (eq : b.q = .full) (r : b.Ready half) :
    b.Quote ν s B'.slip.year := by
  rw [← f.ticket] at l
  exact Foyer.AgendaTheory.quote
    { form := f
      ready := r
      dates := ⟨.inr l, fun _ => by rw [f.ticket'], fun _ => l, fun _ => l⟩
      season := eq ▸ h
      guestPass := fun _ => eq ▸ (show GuestPass B .full from ⟨ex.credible, ex.welcome⟩)
      together := fun _ => eq ▸ hg
      mz := mz }

end Bundle
end

section
open ZoomCalc Bundle Passport Stage

variable [Request] [Design] [Forecast] [Block]

theorem year_long [Zoom] [Desk] [Desk.Compact] [Calendar] [Bell] [AlmanacTables]
    (i : ℤ) : Long (Calendar.slip i).year (Calendar.slip (i+1)).year :=
  ⟨Desk.menu_next i, (Calendar.f_eq i).symm⟩

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom]
variable [Script] [RSky.Lamp] [Cast] [FrontTheory] [Forecast.Ready]

attribute [local instance] Scenario.calendar

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem Bundle.season_now [NomNow] [Current] :
    Season (Calendar.slip 0).time current .full where
  ev := Current.get
  hall := FrontTheory.now.link
  date := FrontTheory.now.date
  pos := (Calendar.train Calendar.today).inherited_pos
  whole := (Calendar.train Calendar.today).inherited_int

theorem Bundle.season_next [NomNext] {q}
    (h : Evidence (Calendar.slip 0).time ahead q (Toll.base (Calendar.slip 1).year)) :
    Season (Calendar.slip 0).time ahead q where
  ev := h
  hall := FrontTheory.next.link
  date := FrontTheory.next.date
  pos := (Calendar.train Calendar.today).inherited_pos
  whole := (Calendar.train Calendar.today).inherited_int

end

variable [D.E.Size] [D.G.Office] [D.G.Maker] [Pen.Press] [Pen.Chief]
variable [Foyer.Seal] [Foyer.AgendaTheory] [NomNow]

theorem makeOneTable [Current] [Gallery] : OneTable where
  annual := season_now.annual Gallery.get (year_long 0)

variable [NomNext] [Future] [NextGallery]

theorem makeTwoTable [Current] [Gallery] : TwoTable where
  duo := season_now.duo Gallery.get (year_long 0)
    ⟨Future.lite, Future.after, NextGallery.earlier⟩ rfl

theorem makeNextTable : NextTable where
  annual := (season_next Future.get).annual NextGallery.get (year_long 1)
  lite := by
    intro _ _ _ _ _ b ν f eq ne r ng
    have g : b.guest → GuestPass ahead .lite := by simp [ng]
    have h := season_next Future.lite_high
    exact ⟨h.single g f eq ne r (.inl (year_long 1)), h.single g f eq ne r (.inr ⟨rfl, ng⟩)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.makeOneTable
  SmoothBranching.ADS.Ext.Silo.makeTwoTable
  SmoothBranching.ADS.Ext.Silo.makeNextTable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
