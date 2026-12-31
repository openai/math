module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Dispatch.Stairs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Harmony

/-! # Sampling stairs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Alps

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p} [JacketKit]

variable {μ : Mist l y t} {c : t.DayRights s l y Flt} {f : Face}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Cart Rise

open Lab.Venue

section

variable {x : Rise l y (Σ _ : I, J)} {r r' : x.Forms t}
variable (rd : x.RawD s r) (rd' : x.RawD s r')

namespace Alps.Rise.RawD

variable (c : t.DayRights s l y Flt) (U : UFrame I) (V : UFrame J) (f : Face)
variable (α : x.Reads)

abbrev sled := rd.sleigh c.amber.valid U V f x.W₀ α
abbrev sing := (rd.sled c U V f α).scan f.cone
abbrev chairs := (rd.sled c U V f α).chorus f.cone

abbrev liftRows := fun i => (rd.sprig i).liftUp (rd'.sprig i) c V f (α.pre (rowIn J i))

end Alps.Rise.RawD

end

namespace Tyrol.Dispatch
variable (pact : Dispatch μ c f)
include pact

section

variable {x : Rise l y (Σ _ : I, J)} {r r' : x.Forms t}
variable {d d' : Deck (U.bindConst V)} {di di' : I → Deck V}
variable (rd : x.RawD s r) (rd' : x.RawD s r')

lemma rings (h : x.Hum t f d di r) :
    rd.Rings c.amber.valid U V f x.W₀ :=
  pact.music.thin rd h.flat h.ci h.rows

lemma sings (h : x.Hum t f d di r) (α : x.Reads) :
    (rd.sled c U V f α).Sings f.cone :=
  (pact.rings rd h).sings α

lemma hop_scan [SealLaw] [Lab.BookLaw] [Price.InitialAPI]
    (h : x.Hum t f d di r) (h' : x.Hum t f d' di' r') (α : x.Reads)
    (hop : x.Shift t f d r d' r')
    (rows : ∀ᶠ i in U.f,
      (x.row i).Shift t f (di i) (x.form r (rowIn J i)) (di' i) (x.form r' (rowIn J i))) :
    rd.liftUp rd' c (U.bindConst V) f α ≫ rd'.sing c U V f α =
      rd.sing c U V f α ≫ mixMap U (rd.chairs c U V f α) (rd'.chairs c U V f α)
        (rd.liftRows rd' c V f α) := by
  have := h.ci
  symm
  refine (pact.sings rd h α).square_loan (pact.sings rd' h' α) (.id _)
    (pact.climbs rd rd' hop) (f := rd.liftUp rd' c _ f α)
    (pact.climb rd rd' hop α).direct (g := rd.liftRows rd' c V f α) ?_
  filter_upwards [rows] with i hi
  exact ⟨pact.climbs (rd.sprig i) (rd'.sprig i) hi,
    (pact.climb (rd.sprig i) (rd'.sprig i) hi (α.pre (rowIn J i))).direct⟩

end

section
variable {x : Rise l y I} {r r' : x.Forms t} {d d' : Deck U}

lemma hop_works (h : x.Incl t f d r d' r') :
    (express c f).HopWorks U x r r' where
  passport α := (pact.climb (trim_raw c r) (trim_raw c r') (h.shift pact.ox) α).fare
  pass := pact.forward (trim_raw c r) (trim_raw c r') (h.shift pact.ox)

lemma back_works [SealLaw] (h : x.Incl t f d r d' r') (co : Cofinal d d') :
    (express c f).Back U x r r' where
  iso := pact.ascend_iso (trim_raw c r) (trim_raw c r') (h.shift pact.ox) co
  pass := pact.reverse (trim_raw c r) (trim_raw c r') (h.shift pact.ox) co

end

lemma scan_works {x : Rise l y (Σ _ : I, J)} {r : x.Forms t}
    {d : Deck (U.bindConst V)} {di} (h : x.Choir t f d di r) :
    (express c f).ScanWorks U V x r where
  passport α := (pact.sings (trim_raw c r) (h.hum pact.ox) α).fare
  scans := (pact.rings (trim_raw c r) (h.hum pact.ox)).scan

lemma rail [SealLaw] [Lab.BookLaw] [Price.InitialAPI] [CanvasLaw] [CastLaw] :
    (express c f).RailRules (f.light (dims S)) where
  bench h := pact.seat (trim_raw c _) (h.trim_stay pact.ox) _
  hop h := pact.hop_works h
  back h := pact.back_works h
  comp h h' :=
    pact.hop_chain (trim_raw c _) (trim_raw c _) (trim_raw c _)
      (h.shift pact.ox) (h'.shift pact.ox) _
  scan h := pact.scan_works h
  square h h' hop rows :=
    pact.hop_scan (trim_raw c _) (trim_raw c _) (h.hum pact.ox) (h'.hum pact.ox)
      _ (hop.shift pact.ox) (rows.mono fun _ i => i.shift pact.ox)

end Tyrol.Dispatch
end OAI.NumberTheory.Langlands.ArithmeticShtukas
