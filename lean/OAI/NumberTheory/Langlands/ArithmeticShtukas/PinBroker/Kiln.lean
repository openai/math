module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sight
public import OAI.NumberTheory.Langlands.Price.MultiPullAPI
public import OAI.NumberTheory.Langlands.Recording.HasReadPerm.ReadPermAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.SlotLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Luster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Ops
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker.Margin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker.Scarlet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Chord
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.ChordRoute
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Redemption
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Ground
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Die

public section

noncomputable section

/-!
## Prize kiosk and warranty recourse

Primer for each seat credential from tangency and redemption.
Given the economic sobriety trial, disarm corner identification:
the corner attack may name *any* top Wake; enroll just that one.
Price evidence for mismatch is at one point; kiosk credentials work
on the full zone. The mismatch itself can be tested economically
using only local recourse on the allowed climate regions, by margin.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker

open _root_.CategoryTheory LatticeModifications PIT Supply DG Galley Probe
open Podium Laureate Stitch

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
  {a o : Room K r} {e : Link a o}
  {σ : ℕ → ℕ} {d : ℕ} {x y : Panel}
  {Z W : Type} [Group Z] [TopologicalSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : SSP.Gate a.br.W o.br.W} {u : Arc e g} {Λ : Type}
  {p : SSP.Prize Λ g e.b.base (core r)}
  [Db.Law] [PricingAPI]

structure Entry (ax : u.Arch σ d x) (wx : u.Crew x.F) (cx : Win e p σ d x) : Prop where
  paso : ax.Paso
  prize : ax.Prize wx cx
  glows : ∀ h, ∃ b, Glyph.Glows cx (ax.leg wx) (stroke r) h b

/-- Charge-vector region recourse: the economic outcome used
is sobriety of X fees against corner variation. Both X and Y
credentials may be used; the Y fee itself is not needed here. -/
@[expose]
def Recourse (e : Link a o) (σ : ℕ → ℕ) (d : ℕ) (x y : Panel)
    (s : Climate Z W) (T : Set W)
    (v : W →ₗ[ℝ] ((o.dock x.F (big r)).D.Obj → ℝ)) : Prop :=
  ∀ {g Λ} [Finite Λ] {u : Arc e g}
    {p : SSP.Prize Λ g e.b.base (core r)}
    {ax : u.Arch σ d x} {ay : u.Arch σ d y} {wx wy}
    {cx : Win e p σ d x} {cy : Win e p σ d y},
    Entry ax wx cx → Entry ay wy cy → Glyph.Turnkey p (stroke r) →
    Sobers cx.cup s T v

variable [S.Pulls] [a.U.CI] [o.U.CI]

section

variable [BUP.Law] [Recording.HasReadPerm.{0}] [Price.MultiPullAPI]
    [ComparisonAPI] [Rollout.Tools] [RoofLaw] [SealLaw] [PrismLaw] [BrewLaw] [InkLaw]

omit [a.U.CI] in
private lemma enter {ax : u.Arch σ d x} {wx : u.Crew x.F} {cx : Win e p σ d x}
    (step : ax.Paso) (pr : ax.Prize wx cx) : Entry ax wx cx := by
  refine ⟨step, pr, ?_⟩
  obtain ⟨t, ht⟩ := pr.ordered
  obtain ⟨fills, right, solvent⟩ :=
    Glyph.redemption t pr.shines.clear ht.runs ht.costC ht.costP ht.pairedCosts ht.reads
  exact Glyph.kiosks (d := d) (e := x.F.degrees σ) pr.shines pr.halo.fits
    (Glyph.tangible step wx pr.currency)
    (Glyph.colored step wx pr.currency pr.shines.clear pr.halo.fits pr.halo.arrives fills)
    solvent right (stroke r)

private lemma obtain_entry [SlotLaw] [ArchLaw] (hx : e.Seat σ d x) (wx : u.Crew x.F)
    (p : SSP.Prize Λ g e.b.base (core r)) :
    ∃ (ax : u.Arch σ d x) (cx : Win e p σ d x), Entry ax wx cx := by
  obtain ⟨ax, px⟩ := hx.arch u
  obtain ⟨cx, pr⟩ := px.prize wx p
  exact ⟨ax, cx, enter px pr⟩

end

private lemma breach [Finite Λ] [ArchLaw] [Arch.WardAPI]
    {ax : u.Arch σ d x} {wx : u.Crew x.F} {cx : Win e p σ d x}
    (h : Entry ax wx cx)
    {q : (o.dock x.F (big r)).D.Obj → ℂ} {z : Zone x.F}
    (flint : Arch.Flint wx.top p (squeeze_top r).symm z q) :
    Arch.Burst (o.dock x.F (big r)) q cx.cup.d cx.cup.u :=
  Glyph.serve z flint ax.antenna
    (h.paso.left_ready.opens .big) (h.paso.right_ready.opens .big)
    h.prize.shines.clear (h.prize.strikes _)

variable [ArchLaw] [SlotLaw] [Arch.WardAPI] [BUP.Law]
    [Recording.HasReadPerm.{0}] [Price.MultiPullAPI]
    [ComparisonAPI] [Rollout.Tools] [RoofLaw] [SealLaw] [PrismLaw] [BrewLaw] [InkLaw]

/-- A beside seat rules out corner eruption under recourse. -/
theorem contained {s : Climate Z W} {allowed}
    {v : W →ₗ[ℝ] ((o.dock x.F (big r)).D.Obj → ℝ)}
    (hb : e.Beside σ d x y) (adj : e.Adjustable) (whole : e.scope.Whole)
    (ample : Ample s allowed) (coin : Zone x.F)
    (bound : Bill.Sound ((o.dock x.F (big r)).price coin) v)
    (recall : ∀ T, allowed T → Recourse e σ d x y s T v)
    {q : (o.dock x.F (big r)).D.Obj → ℂ}
    (re : ∃ w, ∀ X, v w X = (q X).re) (im : ∃ w, ∀ X, v w X = (q X).im) :
    ¬ Erupts e x.F q := by
  apply cannot_erupt adj whole re im
  intro g Λ _ u p
  obtain ⟨x₀⟩ := hb.xseat.toHeld.crew u
  refine ⟨⟨x₀.top⟩, ?_⟩
  intro w q re im z flint
  let wx := { x₀ with top := w }
  obtain ⟨wy⟩ := hb.yseat.toHeld.crew u
  obtain ⟨ax, cx, hx⟩ := obtain_entry hb.xseat wx p
  obtain ⟨ay, cy, hy⟩ := obtain_entry hb.yseat wy p
  apply no_burst (p := coin) ample hx.prize.shines.clear bound _ re im
    (breach (z := z) hx flint)
  intro T ok
  exact recall T ok hx hy (exterior_exists r a.U p.κ)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker
