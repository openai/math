module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Applause
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.MoneyKit.Money
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Wardrobe
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Earnings
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Waybill
import OAI.NumberTheory.Langlands.LatticeModifications.SummerMeter

/-!
# Invitation to terminal service

Annual costume rental (offered wages) and terminal service (standing)
yield actual earnings through any priced Ride into these ground years.
This uses annual travel through kiln density upgrading Season to Summer.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode

set_option autoImplicit false

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide Mountain MGL
open _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    {Z : Backdrop} {S : FieldSetup F} {G : Foundry Z S} {s : G.Shop}
    [GenericKit.{0}]
    {J : Type} {V : UFrame J} {o : Outpost Z} {l : S.Scope o.p} {a : S.QuakeShape}
    [Serre.Available.{0}] [VelocityKit.{0}]
    {u : Hut s o l}
    {L₀ : LabelKit} {R₀ : RateAtlas L₀}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {v : Vox R₀ o.p C} {H : Fleet R₀ o.p}
    [MoneyKit] [HaveLocale]

open Wall AG AG.Space

variable
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [MarkActionLaws o.p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]
    [Orientation l.ground.k] [ChainOrientation o.p l.ground.k S.n S.Emb]
    [TileOrientation o.p l.ground.k S.n S.Emb]

variable {D : Daylight S} {x : Tape u.plate v} {sx : x.Slot H}
    {e : Episode l a V} {g : Tune l a}
    {X : g.pair.fx → ℚ} {Y : g.pair.fy → ℚ} {B : BoxOffice.Board}
    {r : e.Streets u} {A : Set (AutoSpace S.n F)} {U : Set (Offset S.n F)} {c : ℝ}
    {L : RowAward (e.crew u r) (diagonal V) (e.headliner u) g.pair.fx l.Weight}
    {R : RowAward (e.crew u r) (diagonal V) (e.headliner u) g.pair.fy l.Weight}
    {d : Iris.Dealer S}
    {I : Type} {W : UFrame I} {T : Theme I} {n : T.Records} {k : Crew Z.N.op T}
    {q : Bids (Worth.Mask S) k W n}
    {voy : Voyage k W n (e.crew u r) (diagonal V) (e.headliner u)}

theorem Wardrobe.invite (w : e.Wardrobe D sx g X Y B r A U c L R)
    (app : Applause D u sx d) (auth : x.CargoAuth H B)
    (air : e.OnAir D g) (red : g.Red V e.T e.t X Y)
    (ride : (g.player X Y).Ride S voy q (e.order D sx g r)) :
    Merchant (g.player X Y) k W n q (l.summer A U) c (voy.bill L) (voy.bill R) := by
  have rows := app.afloat air red r
  have sun := app.ready air
  have exp := g.card.le_summerGrid_g g.D
  refine ride.waybill rows (sun.mono fun _ p => p.right)
    air.meter rfl exp rfl (fun _ sold => sold.1) ?_
  filter_upwards [app.earned air red, w, rows, sun] with i ea hab buoy lit
  refine Merchant.summer ?_ buoy lit.right air.meter rfl exp
  obtain ⟨b,p,_⟩ := ea
  rw [b.order sx r]
  exact auth rfl (b.persona sx) _ _ p (b.streets sx r) _ _ _ _ _
    (hab b p.weathered)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode
