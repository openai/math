module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StairScan

/-! # Recore stairs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Alps

set_option backward.isDefEq.lazyProjDelta false

variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Cart
open Lab.Venue

variable {ι D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {M N : Machine J} {X : ∀ j, M.N j → N.N j}

/-- Square side condition, named for defeq purposes. -/
def ArchLink (x : Lobby M D ι) (y : Lobby N E ι) (L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι)
    (k : (relief x.edict.head.eff).Map (relief y.edict.head.eff))
    (d : Duct M N X) (f : Away (x.full.scene L) (y.full.scene L)) : Prop :=
  ∃ a : d.Clear x.hedge y.hedge, Direct (x.full.scene L) (y.full.scene L) (a.graph.box k) f

lemma arch_square {S : I → Type} {p : ∀ i, S i → J} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}
    [Lab.BookLaw] [Price.InitialAPI] [SealLaw] [U.CI] [Finite ι]
    (s : Sleigh U M p D ι) (t : Sleigh U N p E ι)
    (hs : s.Sings L) (ht : t.Sings L)
    (k : (relief s.eff).Map (relief t.eff)) (d : Duct M N X)
    (f : Away (s.front L) (t.front L)) (g : ∀ i, Away (s.rear L i) (t.rear L i))
    (a : ArchLink s.flat t.flat L k d f)
    (b : ∀ᶠ i in U.f, ArchLink (s.row i) (t.row i) L k (d.retake (p i)) (g i)) :
    s.scan L ≫ mixMap U (s.chorus L) (t.chorus L) g = f ≫ t.scan L := by
  obtain ⟨a,w⟩ := a
  exact hs.square_duct ht k d a w b

end Cart

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p} [JacketKit]

variable {μ : Mist l y t} {c : t.DayRights s l y Flt} {f : Face}


open Cart Rise

open Lab.Venue
variable {k : Cabin}

namespace Alps.Rise.RawD

abbrev turn {x : Rise l y I} {r : x.Forms t} {w : (x.recore k).Forms t}
    (rd : x.RawD s r) (wd : (x.recore k).RawD s w)
    (c : t.DayRights s l y Flt) (U : UFrame I) (f : Face) (ρ : k.Reindex x.cabin) :=
  rd.swirl ρ wd c.amber.valid U f x.W₀

end Alps.Rise.RawD

namespace Tyrol.Dispatch

variable (pact : Dispatch μ c f)
include pact

section

variable {x : Rise l y I} {r r' : x.Forms t} {w w' : (x.recore k).Forms t}
variable {ρ : k.Reindex x.cabin} {α : x.Reads} {β : (x.recore k).Reads} {d d' : Deck U}

lemma bend (rd : x.RawD s r) (wd : (x.recore k).RawD s (x.paint c.amber.valid ρ r))
    (h : x.Stay t f d r)
    (hw : (x.recore k).Stay t f d (x.paint c.amber.valid ρ r))
    (pol : Policy.Recore ρ α β) :
    (rd.bendPtr c.amber.valid ρ wd U f x.W₀ α β).Ray :=
  pact.cairn.bend ρ h hw (.thin h) (.thin hw) pol

lemma direct_bend (rd : x.RawD s r) (wd : (x.recore k).RawD s (x.paint c.amber.valid ρ r))
    (h : x.Stay t f d r)
    (hw : (x.recore k).Stay t f d (x.paint c.amber.valid ρ r))
    (pol : Policy.Recore ρ α β) (j : x.Charted s r) :
    ArchLink (rd.platform c.amber.valid U f x.W₀ α)
      (wd.platform c.amber.valid U f x.W₀ β) f.cone (.id _) (rd.duct c.amber.valid ρ wd j)
      (rd.turn wd c U f ρ α β) := by
  refine ⟨rd.clear c.amber.valid ρ wd j U f x.W₀,?_⟩
  rw [RawD.turn,RawD.swirl_exact]
  exact (pact.bend rd wd h hw pol).direct

lemma bend_fare (rd : x.RawD s r) (wd : (x.recore k).RawD s w)
    (h : x.Stay t f d r) (hw : (x.recore k).Stay t f d w)
    (eq : x.paint c.amber.valid ρ r = w) (pol : Policy.Recore ρ α β) :
    Fare (center (rd.summit c U f α)) (center (wd.summit c U f β))
      (rd.turn wd c U f ρ α β) := by
  subst w
  rw [RawD.turn,RawD.swirl_exact]
  exact (pact.bend rd wd h hw pol).fare

lemma bend_step [Dust.ChartKit] [SealLaw] [CanvasLaw] [CastLaw]
    (rd : x.RawD s r) (rd' : x.RawD s r')
    (wd : (x.recore k).RawD s w) (wd' : (x.recore k).RawD s w')
    (h : x.Shift t f d r d' r') (hw : (x.recore k).Shift t f d w d' w')
    (eq : x.paint c.amber.valid ρ r = w)
    (eq' : x.paint c.amber.valid ρ r' = w') (pol : Policy.Recore ρ α β) :
    rd.liftUp rd' c U f α ≫ rd'.turn wd' c U f ρ α β =
      rd.turn wd c U f ρ α β ≫ wd.liftUp wd' c U f β := by
  subst w w'
  unfold RawD.turn
  rw [RawD.swirl_exact,RawD.swirl_exact]
  exact RawD.climb_bend c h.src.toStatus h.tgt.toStatus h.sub h.agree
    hw.src.toStatus hw.tgt.toStatus hw.agree
    (pact.climb rd rd' h α)
    (pact.bend rd' wd' h.tgt hw.tgt pol)
    (pact.bend rd wd h.src hw.src pol)
    (pact.climb wd wd' hw β)
    (pact.neat rd h.src α) (pact.neat wd' hw.tgt β) (pact.cactus wd' hw.tgt β)

end

section

variable {x : Rise l y (Σ _ : I, J)} {r : x.Forms t} {w : (x.recore k).Forms t}
variable {ρ : k.Reindex x.cabin} {α : x.Reads} {β : (x.recore k).Reads}
variable {d : Deck (U.bindConst V)} {di : I → Deck V}

omit pact in
abbrev turns (c : t.DayRights s l y Flt) (V : UFrame J) (f : Face) (ρ : k.Reindex x.cabin)
    (rd : x.RawD s r) (wd : (x.recore k).RawD s w)
    (α : x.Reads) (β : (x.recore k).Reads) :=
  fun i => (rd.sprig i).turn (wd.sprig i) c V f ρ (α.pre (rowIn J i)) (β.pre (rowIn J i))

variable [SealLaw] [Lab.BookLaw] [Price.InitialAPI]

lemma bend_scan (rd : x.RawD s r) (wd : (x.recore k).RawD s w)
    (h : x.Hum t f d di r) (hw : (x.recore k).Hum t f d di w)
    (eq : x.paint c.amber.valid ρ r = w) (pol : Policy.Recore ρ α β) :
    rd.sing c U V f α ≫ mixMap U (rd.chairs c U V f α) (wd.chairs c U V f β)
      (turns c V f ρ rd wd α β) =
    rd.turn wd c (U.bindConst V) f ρ α β ≫ wd.sing c U V f β := by
  subst w
  have := h.ci
  have j : x.Charted s r := ⟨c.mood.charter, h.flat.sound⟩
  refine arch_square (rd.sled c U V f α) (wd.sled c U V f β)
    (pact.sings rd h α) (pact.sings wd hw β) (.id _) (rd.duct c.amber.valid ρ wd j)
    (rd.turn wd c (U.bindConst V) f ρ α β) (turns c V f ρ rd wd α β)
    (pact.direct_bend rd wd h.flat hw.flat pol j) ?_
  filter_upwards [h.rows,hw.rows] with i a b
  have ji : (x.row i).Charted s (x.form r (rowIn J i)) := ⟨c.mood.charter, a.sound⟩
  have pi : Policy.Recore ρ (α.pre (rowIn J i)) (β.pre (rowIn J i)) := by
    cases pol; exact .slot _ _
  exact pact.direct_bend (rd.sprig i) (wd.sprig i) a b pi ji

end

lemma recore [Dust.ChartKit] [SealLaw] [CanvasLaw] [CastLaw] [Lab.BookLaw] [Price.InitialAPI] :
    (express c f).RecoreRules where
  passport h k eq pol := by
    have u := pact.bend_fare (trim_raw c _) (trim_raw c _)
      (h.trim_stay pact.ox) (k.trim_stay pact.ox)
      (h.trim_paint (c := c) k eq) pol
    exact u
  step h k eq eq' pol := by
    have u := pact.bend_step (trim_raw c _) (trim_raw c _) (trim_raw c _) (trim_raw c _)
      (h.shift pact.ox) (k.shift pact.ox)
      (h.src.trim_paint (c := c) k.src eq) (h.tgt.trim_paint (c := c) k.tgt eq') pol
    exact u
  scan h k eq pol := by
    have u := pact.bend_scan (trim_raw c _) (trim_raw c _)
      (h.hum pact.ox) (k.hum pact.ox)
      (h.port.trim_paint (c := c) k.port eq) pol
    exact u

end Tyrol.Dispatch
end OAI.NumberTheory.Langlands.ArithmeticShtukas
