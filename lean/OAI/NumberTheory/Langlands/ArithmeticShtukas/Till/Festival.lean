module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Playbill
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup.CupLeft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Daylot.Water

/-!
# The two-sided performance

After setting up the two markets with stocked lots, put up the
posters. Trial applies with the adverts; our pin comparison follows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

set_option autoImplicit false

open _root_.CategoryTheory DG Filter _root_.Topology MeasureTheory
open LatticeModifications Supply Emission Cache Replay
open Galley Mountain Clearance Stitch Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {S : Store} {r : S.Routes} {a o : Room K r}
variable {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {Λ : Type} {p : SSP.Prize Λ g e.b.base (core r)}
    {σ : ℕ → ℕ} {x y : Panel} {d : ℕ}

section -- Setting up the intercom
open PIT

lemma can_hear {ax : u.Arch σ d x} (h : ax.Paso) {L : Layout S}
    (valid : L.Valid) (room : Layout.R₀ ⊆ L.rolesTest) :
    Nonempty (Intercom ax L) := by
  have good := h.right.good valid room
  have edge := (x.solo d).edge_pair x.F σ 0 0
  rw [add_zero] at edge
  exact ⟨⟨good, (good.left 0 edge).pencil, fun _ => rfl⟩⟩

end

open Pelican Atlas

variable [Db.Law] [Probe.PricingAPI] [MintLaw] [RoofLaw]
    {X : Market u p σ d x} {Y : Market u p σ d y}
    {G : Sweep.Grid} {feeX : Wage W o x} {feeY : Wage W o y}

variable [DayLaw] [CastLaw] [CanvasLaw] [SealLaw] [BrewLaw]
    [InkLaw] [PIT.Rollout.Tools] [PrismLaw] [Test.PianoLaw]
    [S.Pulls] [o.U.CI]

/-- The stationery for one side of this week's performance. -/
theorem post (hx : X.Stock) (eX : Enrolled X.arch X.crew X.crown (stroke r) G feeX)
    (gd : d ≤ G.d) :
    ∃ i chalk,
      Poster.OK (lower G d gd) (poster X i feeX chalk) ∧
      Glyph.Copies X.crown.cup feeX chalk := by
  obtain ⟨i⟩ := can_hear hx.paso (big_valid r) subset_rfl
  have air := audible X.crew X.crown i hx.paso (hx.paso.seat.ready.ok.wash 0)
  let glow := hx.glists.glows
  refine ⟨i, billboard (lower G d gd) X.lot.plain (alcove o x (big r)) glow.luminous
    (glow.color.lens _ le_rfl) ?_ air eX.paid⟩
  exact (glow.mono.lens (lower G d gd) le_rfl).integral

variable [a.U.CI] [SlotLaw] [OfferLaw] [TradeLaw] [WinchLaw]
    [LanceLaw] [EnlargeLaw] [ShrinkLaw] [RoundLaw] [TrialAPI]

theorem perform [IsTopologicalGroup Z] [T2Space Z] [LocallyCompactSpace Z] [BorelSpace Z]
    [μ.IsHaarMeasure] [CompleteSpace W]
    {s : Climate Z W} {l : Z → ℝ} {k : Set W}
    (hx : X.Stock) (hy : Y.Stock)
    (gauge : Detect.Extract.Gauge μ l) (texture : Plaid.Texture l μ)
    (gd : d ≤ G.d) (beside : e.Beside σ d x y)
    (quarry : Arch.Quarry a.br) (turn : Glyph.Turnkey p (stroke r))
    (eX : Enrolled X.arch X.crew X.crown (stroke r) G feeX)
    (eY : Enrolled Y.arch Y.crew Y.crown (stroke r) G feeY)
    (wx : Warrant e x y d G s μ k feeX feeY (Author μ e x y d))
    (wy : Warrant e y x d G s μ k feeY feeX (Author μ e y x d)) :
    Consensus X.crown.cup s k feeX ∧ Consensus Y.crown.cup s k feeY := by
  obtain ⟨i,cx,left,xcopy⟩ := post hx eX gd
  obtain ⟨j,cy,right,ycopy⟩ := post hy eY gd
  let last := buddy Y hy.glists.glows.luminous.tuned
  have finale : (poster Y j feeY cy).Finale last :=
    card_finale hy.glists.glows.luminous turn quarry _
  have cast : CastingCall Y (some last) := by
    rintro _ ⟨⟩
    exact ⟨_, rfl⟩
  obtain ⟨ic⟩ := can_hear hx.paso (cache_valid r) subset_rfl
  obtain ⟨jc⟩ := can_hear hy.paso (cache_valid r) subset_rfl
  have fog := TrialAPI.trial (lower G d gd) s μ l k _ _ texture.1 gauge texture
    left right last finale
    (advert beside hx hy eX gd cast ic wx)
    (advert beside.flip hy hx eY gd (by rintro _ ⟨⟩) jc wy)
  exact ⟨consensus left.bright left.paid xcopy (fun w h => (fog w h).1),
    consensus right.bright right.paid ycopy (fun w h => (fog w h).2)⟩

theorem successfulAux [Price.MultiPullAPI] :
    Successful W μ e x y d (stroke r) (Author μ e x y d) (Author μ e y x d) := by
  intro _ _ _ _ _ _ g u Λ p σ ax mx cx ay my cy G s l k feeX feeY gauge texture gd beside
    quarry turn eX eY wx wy
  obtain ⟨lx,gx⟩ := Lot.obtain_lot eX.prize.shines.clear.fits eX.glows
  obtain ⟨ly,gy⟩ := Lot.obtain_lot eY.prize.shines.clear.fits eY.glows
  exact perform (X := ⟨ax,mx,cx,lx⟩) (Y := ⟨ay,my,cy,ly⟩)
    ⟨eX.paso,eX.prize,gx⟩ ⟨eY.paso,eY.prize,gy⟩
    gauge texture gd beside quarry turn eX eY wx wy

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
