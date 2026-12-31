module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerTables
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerMigration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Display
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Fulfilling a static agenda

Two final steps of the static calling theory:

* honoring guest warrants. We include the guest in the
  vertical WKB expansion by a wallet; we thus price each call.
* rendering the solve (single ticket). The price choice and
  grammar are not needed as inputs.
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

open D.G Plate

variable [Request] [Design] [Forecast]

namespace Bundle

/-! ## Guest warrant -/

variable [Zoom] {b : Bundle} {z : Year} {half : Bool}

theorem salary (h : Long b.year z) : z.netDues ≤ b.issue.salary := by
  have t : z.x = b.year.f := h.2
  have m : b.year.menu.Next z.menu := h.1
  change _ ≤ b.year.f * b.year.menu.v 233.80 / 2
  rw [Year.netDues]
  xpay b.year.pos [m, t]

theorem tag (b : Bundle) : D.Depth.D0 b.year.x ≤ b.issue.priceTag := by
  xpay b.year.pos []

theorem lit_width (b : Bundle) : 0 ≤ b.issue.priceTag := by
  xpay b.year.pos []

theorem haze_width (b : Bundle) (half) : Mic.width b.issue ≤ budget b.year half :=
  (show _ ≤ 1000 * b.year.charge by xpay b.year.pos []).trans
    (charge_budget ..)

theorem entry (b : Bundle) (half) : budget b.year half ≤ b.issue.entry :=
  (under ..).trans (by xpay b.year.pos [])

theorem rent (b : Bundle) (half) : budget b.year half ≤ b.issue.rent :=
  (under ..).trans (by xpay b.year.pos [])

theorem wax_width (b : Bundle) (half) : b.year.x * c 68 ≤ limit b.year half :=
  (show _ ≤ 1000 * b.year.charge by xpay b.year.pos []).trans
    (work_width ..)

theorem wallet_charge (b : Bundle) : b.year.x * c 69 ≤ b.year.charge := by
  xpay b.year.pos []

theorem wallet_wind (b : Bundle) :
    b.issue.Wind (fun _ : Score.Cases Unit Unit => (0, 0)) where
  uniform _ := .const _
  move _ {_ _} _ := by rw [sub_self]; exact High.zero

variable [D.E.Size] [Office]

/-- Guest optical factors; admission via the budget width. -/
def optics (b : Bundle) : Factors Unit Unit :=
  {f | b.plan.visits ∧ ∃ h ∈ Office.haze b.issue, f = fun _ => h}

theorem qualified (h : b.plan.visits → b.issue.PriceList) :
    Qualified (fun _ => fullBand) (budget b.year half) b.optics := by
  have k : ∀ f ∈ b.optics, ∀ v, UniformZ (budget b.year half) (joint f v) := by
    rintro _ ⟨g, f, hf, rfl⟩ v
    apply UniformZ.mono' _ (haze_width ..)
    obtain ⟨d, ready, he, _⟩ := (h g).haze
    rw [he] at hf
    rcases hf with hh | hh
    · subst f; exact ready.width_χ.pre_snd
    · rw [Set.mem_singleton_iff] at hh
      subst f; exact ready.width_s.pre_snd
  exact ⟨⟨_, k⟩, fun f hf c x _ => (k f hf c.1).hol (c.2, x)⟩

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom]
variable {ν : K → K} {B B' : Brochure} {s : Spacing K}

omit [Relay.Loom] in
theorem geo (v : b.plan.visits) (j k t) : (b.arena B B' ν).guest j k t =
    b.issue.address (cameo (visit v)) j := by
  rcases b with ⟨⟨b, b', q, f, _|_, s⟩, l, l', Λ, c, g⟩
  · exact (Bool.false_ne_true v).elim
  · rfl

local notation "w" => b.booth z half (b.arena B B' ν) b.optics

variable [ArcTheory]

theorem Agenda.wallet (a : Agenda b ν s B B' z half) {G}
    (cup : (w).agency.Cup G (limit b.year half) (budget b.year half))
    (v : b.plan.visits) :
    b.issue.Wallet (w).agency (cameo (visit v)) ((w).agency.last G 0) where
  year := rfl
  long := a.dates.guest (visit v)
  charge := wallet_charge b
  rent := rent ..
  guest := geo v
  ether f hf := Counter.Pool.seed (s := fun _ => f) (.inr ⟨v, f, hf, rfl⟩)
  wax f hf := cup.last_mem (f := fun _ z => f z.2) _ _
    (fun _ => (hf.uniform.mono' (wax_width ..)).pre_snd)
  basis _ _ := cup.last_mem (f := 1) _ _ (fun _ => .const 1)
  portrait i k hi :=
    (a.portrait v (c := i.seat.wing k) (i.lt_guest v hi)).mono (fun _ => id)
      (tag b) Set.Subset.rfl (fun _ _ _ _ => Set.Subset.rfl) le_rfl

variable [Maker] [Broker] [Head.Flute] [Company]

theorem Agenda.guest (a : Agenda b ν s B B' z half)
    (mirror : b.issue.Credible → MirrorGuest b.issue)
    (hl : (w).agency.Licensed) (G)
    (cup : (w).agency.Cup G (limit b.year half) (budget b.year half))
    (v : b.plan.visits) :
    ∃ g : (w).agency.Guest v, Warrant (w) G g := by
  have hc := a.credible (visit v)
  have p := hc.priceList
  have wallet := a.wallet cup v
  refine ⟨_, { ready := Broker.ready hc hl (cup.booked (fun _ => id)) wallet (wallet_wind b) v
               accepts := fun k => a.ready.warm (visit v) (k.2 ())
               entry := entry ..
               price := fun _ j =>
                 (p.salary_house (e := cameo (visit v)) (0, 0) j).mono (salary wallet.long)
               tape := ?_
               single := ?_
               pilot := ?_
               credible := hc
               mirror := mirror hc
               lit := p.lit (wallet.fee_le.trans (Counter.Meter.w_le _))
                 (fun _ h => Peel.band_disc (lit_width _) h) }⟩
  all_goals rcases b with ⟨⟨t, t', q, f, _|_, s⟩, l, l', Λ, c, g⟩
  all_goals try exact (Bool.false_ne_true v).elim
  · exact fun _ => Company.single hc
  · exact fun _ => .refl _
  · exact fun _ _ => .refl _

end Bundle
end

section

open ZoomCalc Crown Bundle D.G

variable [Request] [Design] [Forecast] [D.E.Size] [Office] [Migration]

theorem mirrorGuest [Zoom] {i : Issue} (h : i.Credible) : MirrorGuest i where
  seed _ _ _ ht hz :=
    Migration.seed h _ _ _ _ _ _ _ (by rw [add_zero, sub_zero]; exact ht)
      (by rw [add_zero, sub_zero]; exact hz)
  pilot a b star _ cp ec :=
    Migration.pilot h _ _ _ _ _ _ _ _ (fun _ _ => Set.subset_univ _)
      (fun _ _ _ _ => Set.mem_univ _) Set.Subset.rfl (azDomain a b star ec).phase.mapsTo
      (.inr ⟨cp, ec, fun _ h => h⟩)

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom]
variable [Maker] [Broker] [Head.Flute] [Company] [Tabs.Theory] [Pen.Glass.Theory]
variable [Pen.Press] [Pen.Chief] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [Crown.Theory] [CupTheory] [Rotate.CrownTheory] [Rotate.GlassTheory] [Invoice.Theory]
variable [Peel.ShineTheory] [Foyer.Seal] [Foyer.LinenTheory] [RawTheory]

theorem makeAgendaTheory : Foyer.AgendaTheory where
  quote a := a.platform.quote a.program a.hall a.date
    (qualified (fun v => (a.credible (visit v)).priceList)) (a.guest mirrorGuest)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.makeAgendaTheory

/-!
## Projection of a static call

The static expansion is evaluated from a single snapshot. For a
one-ticket call we give a real renderer of both returned fields
(the density and graph). From an arbitrary valid quote of that
call we get verification by linked operands; the gallery of
actual years is not needed here.
-/

section
open ZoomCalc Crown Ultra Bundle

variable [Request] [Design] [Forecast]

namespace Foyer

/-- Rendering parameters, based on the current year's scale.
One for difference quotients and one for the convergence rate. -/
def cost (m : Menu) (p : Relay.Print) : RenderCost where
  scale := p.year.X ^ (-(m.ratio * c 191) : ℝ)
  rate := p.year.X ^ (-1 / (m.v 244.9 : ℝ))

private abbrev price (y : Year) : ℝ := y.f * c 191

variable [Zoom]

private theorem clean {y : Year} {p : Hy Relay.Print}
    (h : Ev (p.year.X = stepR (-y.x))) :
    RenderCost.Clean (cost y.menu p) (price y) y.η where
  scale := by
    refine ⟨_, ?_, le_rfl, _, .mon _, (Reads.mon _).congr ?_⟩
    · xpay y.pos []
    · filter_upwards [h] with u e
      change _ = p.year.X ^ _
      rw [e, stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le,
        neg_mul_neg, ← mul_assoc]
  rate := by
    refine ⟨_, ?_, le_rfl, _, .mon _, (Reads.mon _).congr ?_⟩
    · xpay y.pos []
    · filter_upwards [h] with u e
      change _ = p.year.X ^ _
      rw [e, stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_div, neg_mul_neg,
        ← mul_div_assoc, mul_one]

omit [Zoom] in
private theorem price_ge (y : Year) : width y ≤ price y := by
  xpay y.pos []

/-! ## Projecting inside a quote at a single ticket -/

/-- Additional snapshot data on the real side. -/
structure Slide where
  Λ : ℝ
  l : Relay.Ledger ℝ
  coat : Coat ℝ ℂ
  g : Cloth ℝ

abbrev Slide.bed (s : Slide) : MFR := fun x => (s.g x).map Complex.ofReal

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [D.E.Size]

private abbrev single (b : Bundle) : Bundle := { b with toCall := .one b.t }

abbrev plan (m : Menu) (lane : Stage.Lane) :=
  Call.makePlan m ∅ (cells lane .full) true

def card (m : Menu) (lane : Stage.Lane) (p : Relay.Print) (s : Slide) :
    Card (plan m lane) ℝ ℂ where
  Λ := s.Λ
  stage _ := ⟨p.year.leaflet, lobbyRaw p s.l .full⟩
  pen i := s.coat i.cell

/-- Link on the operands. -/
structure Aligned (b : Bundle) (v : K) (s : Hy Slide) : Prop where
  lambda : Reads b.Λ s.Λ
  lobby : (b.t.lobby (b.l v) .full).Link (cells b.t.hall.lane .full)
    (lobbyRaw b.t.print s.l .full)
  coat : ∀ i ∈ cells b.t.hall.lane .full, (b.coat v i).Renders (s.coat i)
  bed : Models (b.g v) s.g

variable {b : Bundle} {v : K} {s : Hy Slide} {z : Year}

private theorem Aligned.card_link (a : Aligned b v s)
    (d : b.t.slip.toAlmanac.Link b.t.print.year) :
    ((single b).card v).Link (card b.year.menu b.t.hall.lane b.t.print s) where
  lambda := a.lambda.ofK
  stage
    | ⟨.ahead, _, h⟩ => (Finset.notMem_empty _ h).elim
    | ⟨.now, i, h⟩ =>
      have sub : ({i} : Finset _) ⊆ cells b.t.hall.lane .full := Finset.singleton_subset_iff.mpr h
      ⟨d.leaflet, a.lobby.base, fun _ hm => a.lobby.stave _ (sub hm),
        fun _ hm => a.lobby.glass _ (sub hm)⟩
  pen
    | ⟨.ahead, _, h⟩ => (Finset.notMem_empty _ h).elim
    | ⟨.now, _, h⟩ => a.coat _ h

omit [D.E.Size] in
private theorem Aligned.models (a : Aligned b v s) : Models (b.bed v) s.bed :=
  fun _ hx _ h i j => (a.bed hx h i j).ofK

omit [D.Geo.Widget] in
private theorem menus (b : Bundle) (z : Year) :
    (single b).plan.menus ((single b).meter z).m = fun _ => b.year.menu := by
  funext i
  rcases i with ⟨_ | _, a, h⟩
  · exact (Finset.notMem_empty _ h).elim
  · rfl

omit [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [D.E.Size] in
private theorem widths (d : (b.meter z).m.Long) :
    max (b.meter z).w (b.meter z).ow ≤ price b.year := by
  change max (z.x * c 190) (z.x * c 191) ≤ _
  rw [price, ← show z.x = b.year.f from d.2]
  exact max_le (by xpay z.pos []) le_rfl

omit [Request] [Design] [Forecast] [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
    [D.E.Size] in
private theorem adjust {p : Prize K KC} {v w : Hy (Prize ℝ ℂ)}
    (h : p.Link v) (e : Ev (v = w)) : p.Link w where
  density := fun _ hx _ hy => (h.density hx hy).congr (e.mono fun h => congrFun (congrArg Prize.E h) _)
  graph := fun _ hx _ hy => (h.graph hx hy).congr (e.mono fun h => congrFun (congrArg Prize.graph h) _)

variable [Pen.Press] [Pen.Chief] [Pen.RenderTheory] [D.G.Mirror]

def render : Pen.Render := Pen.RenderTheory.exists_valid.choose

def visit (m : Menu) (lane : Stage.Lane) (p : Relay.Print) : VisitorR (plan m lane) :=
  fun _ => D.G.Mirror.mirror m p.hall p.year 0 0

def replay (m : Menu) (lane : Stage.Lane) (p : Relay.Print) (s : Slide) : MFR × OHR :=
  screenR (p := plan m lane) render (cost m p) Bool.false_ne_true (fun _ => m) (m.v 241.25)
    (card m lane p s) (visit m lane p) s.bed

def project (m : Menu) (lane : Stage.Lane) (p : Relay.Print) (s : Slide) : Prize ℝ ℂ :=
  Prize.issueR (cost m p).scale s.g (replay m lane p s).1 (replay m lane p s).2

@[instance_reducible]
def makeProjector : Projector where
  render Λ p l c g := project p.year.page p.hall.lane p ⟨Λ, l, c, g⟩

attribute [local instance] makeProjector

variable [D.G.Maker] [D.G.Office] [D.G.Display] [Crown.Display]

variable [Seal] [LinenTheory] [Warden.LowTheory] [FrameTheory] [Plate.ShellTheory]

private theorem link {ν e} (q : (single b).Quote ν e z) (a : Aligned b v s) :
    ((single b).prize v).Link (OneRender s.Λ b.t.print s.l s.coat s.g) := by
  have d := q.dossier
  obtain ⟨w, u, G, h⟩ := d.practice
  have t := h.credible rfl
  have k : RenderCost.Clean (cost b.year.menu b.t.print) (price b.year) b.year.η := clean t.x
  have r : Hosts Plate.fullBand ((single b).E v, (single b).H v)
      (replay b.year.menu b.t.hall.lane b.t.print s) := by
    have he := Crown.Display.hosts (c := (single b).script) (render := render)
      (visitor := visit b.year.menu b.t.hall.lane b.t.print)
      (r := card b.year.menu b.t.hall.lane b.t.print s)
      (single b).silent h.built .badge h.use (h.paid (focus v))
      Pen.RenderTheory.exists_valid.choose_spec (k.mono (widths (d.long rfl)) le_rfl)
      (by rw [h.card]; exact a.card_link d.date)
      (fun g => by
        have hr := D.G.Display.shows t .zero .zero
        exact
          { pilot := fun θ => by rw [eq_of_heq (h.pilot ..)]; exact hr.pilot _
            seed := fun j => by rw [eq_of_heq (h.single ..)]; exact hr.seed j })
      a.models
    have hm : (single b).plan.menus w.agency.m = _ := menus b z
    rw [h.screen, hm] at he
    exact he
  obtain ⟨_, _, hd, _, hp, hs⟩ := k.scale
  have l : ((single b).prize v).Link (project b.year.menu b.t.hall.lane b.t.print s) :=
    (q.film.frame v).issue_link a.bed r.1 r.2 hs hp ((price_ge _).trans hd)
  apply adjust l
  have m : Ev (b.t.print.year.page = b.year.menu) := t.page
  have n : Ev (b.t.print.hall.lane = b.t.hall.lane) := d.hall.lane
  filter_upwards [m, n] with i hm hn
  change _ = project b.t.print.year.page b.t.print.hall.lane _ _
  rw [hm, hn]

omit [Zoom] in
theorem makeDisplay : Display where
  link {_ b _ _ _} q one v Λ l c g hΛ hl hc hg := by
    have h : b = single b := by
      rcases b with ⟨t, f, f', x, coat, bed⟩
      exact congrArg (fun a => Bundle.mk a f f' x coat bed) one
    rw [h] at q ⊢
    exact link (s := ⟨Λ, l, c, g⟩) q ⟨hΛ, hl, hc, hg⟩

end Foyer
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Foyer.makeProjector
  SmoothBranching.ADS.Ext.Silo.Foyer.makeDisplay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
