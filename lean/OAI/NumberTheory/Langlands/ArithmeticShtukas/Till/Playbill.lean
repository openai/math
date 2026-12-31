module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Trade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Theory
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Billboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Author
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.OfferLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.License
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Receipt

/-!
# Scheduling the sweep

A pair of markets; data as enrolled; and staged posters. For the
X-to-Y orientation, a warrant. Generate an advert: schedule
the contacts through this orientation.

Take the geometry/kernel offer from booking, and a positive rate.
If the booking is correctly stamped for the desk:
buy a matched duplex with its camera rights. And show it's qualified
to actually collect the economics on offer for that fare — including
the readings along mask partitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

set_option autoImplicit false

open _root_.CategoryTheory DG Filter _root_.Topology MeasureTheory
open LatticeModifications Supply Emission Cache Replay
open Galley Mountain Clearance Stitch Podium Pelican Atlas

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {S : Store} {r : S.Routes} {a o : Room K r}
variable {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
variable {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {Λ : Type} {p : SSP.Prize Λ g e.b.base (core r)}
    {σ : ℕ → ℕ} {x y : Panel} {d : ℕ}

variable [Db.Law] [Probe.PricingAPI]
    {X : Market u p σ d x} {Y : Market u p σ d y} {G : Sweep.Grid}

set_option backward.isDefEq.lazyProjDelta false in
theorem receipt [SlotLaw] [S.Pulls] [a.U.CI] [o.U.CI] [WinchLaw] [RoofLaw]
    {b : Booking (Jordan μ) e x y} {h : Offer (Jordan μ) e g σ d x y}
    {n} {D : Bill.Duplex (Jordan μ) X.cast Y.cast (G.label n)}
    {L : Lotron d (Jordan μ) (annexe o x) (drawer o y)} {fx fy}
    (sold : Sale X Y G b h L.line.r n D fx fy)
    (hy : Y.arch.Paso) (t : G.label n ≤ -1)
    {k : X.crew.Key} {δ}
    (supply : h.Supplied b X.arch Y.arch X.crew k Y.crew δ)
    {i : Intercom X.arch (cache r)} {j : Intercom Y.arch (big r)}
    {v} (recv : Receives b i j (G.label n) v L)
    (lit : LitCoin b.Ω L) :
    Collect (alcove o y (big r)) (shuttle o x) b.Ω v L D fx fy := by
  obtain ⟨tap,taps,fb⟩ := sold.feedback
  have del := delivery hy j supply.reports recv.ystop recv.width sold.ypay.shows
    sold.ypay.fees fb.line
  obtain ⟨iso⟩ := (recv.coupon supply.billed).iso
  obtain ⟨⟨edgeIso⟩, thorough⟩ := recv.edge supply.billed
  refine
    { showsX := sold.xpay.shows
      showsY := sold.ypay.shows
      wearsX := sold.xpay.scalary
      wearsY := sold.ypay.scalary
      exact := sold.exact
      ticket := ticket fb iso
      edge := edge fb edgeIso
      source := recv.source supply.source t fb.line
      pure := del.pure
      bare := del.bare
      home := del.home
      shard := ?_ }
  intro ω le p
  obtain ⟨glow⟩ := lit
  obtain ⟨retract,emb,cut⟩ := glow.split ω le ⟨le,p⟩
  exact shard fb edgeIso thorough (taps.drip ω) (fun w => glow.mark w ω) ⟨emb,retract,cut⟩

/-- Credentials at the booking, with the stronger camera clause at
index zero. -/
structure Reel (G : Sweep.Grid) (n : ℕ) (b : Booking (Jordan μ) e x y) : Prop where
  early : G.label n ≤ -1
  center : n = 0 → b.crate.Core (Camera.center G x.F)
  pixels : ∀ t : Camera.Pixel G, b.ystop ≤ pixelBias y t
  print : ∀ q, Plaid.Collar b.Ω q →
    Camera.Press a.port a.recd x.F y.F (big r) b.left.lx b.left.ly b.left.recipe q

abbrev buddy (Y : Market u p σ d y) (z : Y.crown.lyre.Tuned) :
    Partnering Y.cast :=
  fun f _ => Y.mate z f

def CastingCall (Y : Market u p σ d y) (last : Option (Partnering Y.cast)) : Prop :=
  ∀ b ∈ last, ∃ z, b = buddy Y z

abbrev FitsFilm (x : Panel) (σ : ℕ → ℕ) (G : Sweep.Grid) : Prop :=
  (∑ i : x.F, σ i.val.1) ≤ G.d

omit [Probe.PricingAPI] in
theorem photos
    {n} {b : Booking (Jordan μ) e x y} {h : Offer (Jordan μ) e g σ d x y}
    {D : Bill.Duplex (Jordan μ) X.cast Y.cast (G.label n)}
    (audition : Audition X Y G b h n D)
    (reports : h.Reports b X.arch Y.arch X.crew Y.crew)
    (reel : Reel G n b)
    (gd : d ≤ G.d) (film : FitsFilm x σ G)
    {last} (cast : CastingCall Y last)
    (f) (hf : Stitch.Floor f) :
    Photos (L := G) last f hf b.Ω n D := by
  cases n with
  | zero =>
    simp only [Audition] at audition
    simp only [Photos]
    intro bounded _ _ q collar p mem
    obtain ⟨z,rfl⟩ := cast p mem
    exact audition gd film reports (reel.center rfl) reel.pixels bounded q (reel.print q collar) z f hf
  | succ => simp only [Photos]

variable [MintLaw] [RoofLaw]

theorem broadcast [SlotLaw] [S.Pulls] [a.U.CI] [o.U.CI] [TradeLaw] [WinchLaw]
    (hx : X.Stock) (hy : Y.Stock)
    (gd : d ≤ G.d) (film : FitsFilm x σ G)
    {last} (cast : CastingCall Y last)
    (i : Intercom X.arch (cache r)) (j : Intercom Y.arch (big r))
    {c} {A : Counter μ o}
    {n v} {b : Booking (Jordan μ) e x y}
    (pos : 0 < μ.real b.Ω) (agree : b.Agreed σ d) (reel : Reel G n b)
    (f) (hf : Stitch.Floor f) :
    let τ : Mountain.Task (Jordan μ) := ⟨v,G.label n,b.Ω⟩
    Stamp (d := d) c A τ b →
    0 < (A.grant τ).rate → LitTap x y d c A τ →
    Broadcast (X := X.cast) (Y := Y.cast)
      (shelf x y d c A) j.sonar (alcove o y (big r)) last
      (shuttle o x) n f hf b.Ω v G := by
  intro τ stamp rate tap
  obtain ⟨δ, small, shop⟩ := TradeLaw.trade hx hy
  obtain ⟨k,key⟩ := (hx.paso.convertible X.crew).exists_key
  obtain ⟨h,supply⟩ := agree _ _ _ k _ hx.paso hy.paso key δ small
  obtain ⟨D,fx,fy,sale⟩ := shop k key G n b h stamp.xstop supply.stamped _ rate
  refine ⟨_, stamp.license i j, D, fx, fy, sale.matched, ?_, ?_⟩
  · exact receipt sale hy.paso reel.early supply (stamp.receives i j) (stamp.lit i j tap pos)
  · exact photos sale.audition supply.reports reel gd film cast f hf

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {feeX : Wage W o x} {feeY : Wage W o y}

abbrev poster (X : Market u p σ d x) (i : Intercom X.arch (big r)) (fee : Wage W o x) :=
  showcard X.lot.b (Glyph.typeface X.crown X.leg) X.crown.lyre (stroke r)
    X.lot.plain (alcove o x (big r)) i.sonar fee

omit [Serre.Available] [Db.Law] [Probe.PricingAPI] [MintLaw] [RoofLaw] in
private theorem tiny (p : ℚ) (G : Sweep.Grid) :
    ∀ᶠ v in 𝓝[>] (0:ℚ), 0 < v ∧ p * v ≤ (G.h : ℚ) / 4 := by
  have h : (0 : ℚ) < G.h := by
    exact_mod_cast lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.succ_pos G.d)) G.large
  have t : Tendsto (fun v => p * v) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using! (continuous_const.mul continuous_id').tendsto (x := (0 : ℚ))
  filter_upwards [self_mem_nhdsWithin,
    t.eventually (gt_mem_nhds (show (0 : ℚ) < G.h / 4 by positivity))] with v hv e
  exact ⟨hv,e.le⟩

theorem advert [S.Pulls] [a.U.CI] [o.U.CI]
    [SlotLaw] [OfferLaw] [TradeLaw] [WinchLaw]
    [LanceLaw] [EnlargeLaw] [ShrinkLaw] [RoundLaw] [DayLaw]
    {s : Climate Z W} {k : Set W}
    (beside : e.Beside σ d x y)
    (hx : X.Stock) (hy : Y.Stock)
    (enrolled : Enrolled X.arch X.crew X.crown (stroke r) G feeX)
    (gd : d ≤ G.d)
    {last} (cast : CastingCall Y last)
    {i j chx chy}
    (ic : Intercom X.arch (cache r))
    (w : Warrant e x y d G s μ k feeX feeY (Author μ e x y d)) :
    Advert (lower G d gd) s k μ
      (poster X i feeX chx) (poster Y j feeY chy) last := by
  obtain ⟨c,A,thermostat,lit,auth⟩ := w
  refine advertise (X := X.cast) (Y := Y.cast) (p := shuttle o x) (q := rackPrice o y)
    (C := annexe o x) (shelf x y d c A) gd (drawer_price o y).symm lit
    (shuttle_fits hx.paso X.crew (fun w => enrolled.paid.charge w)) ?_
  intro n step f hf Ω pos
  filter_upwards [auth n step Ω pos, tiny A.slope G] with v cred small
  intro ξ day
  obtain ⟨rate,⟨plain,joint⟩,tap⟩ := cred ξ day

  -- Match booking width to the desk, reissuing the authority.
  let τ : Mountain.Task (Jordan μ) := ⟨v, G.label n, Ω⟩
  let cost := rebar c A.slope
  have bar : cost.bar = A.slope := rebar_bar ..
  have budget : Vernier.Admit x y σ d cost τ G :=
    Vernier.admit beside.xseat.ready beside.yseat.ready beside.ne
      thermostat.1 (thermostat.2.1.trans_le (rebar_C thermostat.2.2)) small.1
      (by rw [bar]; exact small.2) (n := n) rfl
  obtain ⟨seed,moon⟩ := beside.moon Y.crew cost τ
  let b := booking e x y d cost τ G plain (A.grant τ) seed
  have agree : b.Agreed σ d := OfferLaw.agreed
    ((joint.rebar A.slope).license beside budget moon) joint.ticket
  have reel : Reel G n b :=
    ⟨budget.label_le, fun h => budget.center (congrArg G.label h),
      fun t => budget.ystop_le t.prop, joint.printer⟩
  have stamp : Stamp (d := d) c A τ b := by
    refine ⟨moon.right, rfl, rfl, rfl, ?_⟩
    change bias y (τ.label + cost.bar * τ.a) = _
    rw [bar]
    rfl
  -- Buy from this matching booking.
  exact broadcast hx hy gd enrolled.degree cast ic j
    pos agree reel f hf stamp rate tap

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
