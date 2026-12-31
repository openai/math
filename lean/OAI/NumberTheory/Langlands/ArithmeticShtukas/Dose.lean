module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Duration
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Trial

/-!
# Olympus dose criteria for the arc

Four `Trial` criteria, one each for

* long V
* thin V
* longitudinal lag
* thin lag

As in the Display supplement: long covers a full stock, thin one
that was tied, with a countable or general month index to be handled
orthogonally.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Diagonal WireSys RX
variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

open Filter _root_.Topology

namespace Agora
variable (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)


variable (S : Finset Nat.Primes) (hs : d.p ∉ S)

variable {J : Type} [Finite J]
local notation "G" => Tower.Lock.prod (W.T.levelLock S) (Option J)

/-- A pitch (any shape, e.g. parent) is played late enough at these widths. -/
def Late {I : Type} (U : UFrame I) (n : I → Mark d.p)
    (ls : I → J → ℤ) (σ : I → (G).Spec (W.tuneF d h)) : Prop :=
  Lags.Escapes U ls ∧ WideAfter U n σ

/-- Horizontal trajectory played at lags not necessarily those chosen
for the hatch, but agreeing away from y. -/
def Landing {I : Type} (U : UFrame I) (n : I → Mark d.p)
    (y : J) (ls : I → J → ℤ) (σ : I → (G).Spec (W.tuneF d h)) : Prop :=
  ∃ ws,
    (∀ i, (W.mic d h S hs).r.Lags 1 (ws i) (σ i)) ∧
    W.Late d h S U n ws σ ∧
    (∀ᶠ i in U.f, ∀ j, j ≠ y → ls i j = ws i j) ∧
    ∀ᶠ i in U.f, (n i).z.1.1 = Cyc.base d.p (ws i y)

variable {K : Type} [Finite K]
local notation "H" => Tower.Lock.prod (W.T.levelLock S) (Option K)

def Touchdown {I O : Type} (U : UFrame I) (n : I → Mark d.p)
    (y : J) (ls : I → J → ℤ) (μ : Option J → Option K)
    (σ : I → (H).Spec (W.tuneF d h))
    {V : UFrame O} (b : V.Branch U) : Prop :=
  ∃ ws,
    (∀ i, (W.mic d h S hs).r.Lags 1 (ws i) (σ i)) ∧
    (∀ᶠ o in V.f, W.Late d h S (b.over o) n ws σ) ∧
    (∀ᶠ i in U.f, ∀ j, j ≠ some y →
      j.elim 0 (ls i) = (μ j).elim 0 (ws i)) ∧
    ∀ᶠ i in U.f, (n i).z.1.1 = Cyc.base d.p ((μ (some y)).elim 0 (ws i))
end Agora

variable [Serre.Available.{0}] [Brew] [Blend]

namespace Olympus
variable (W : Olympus cfg)

variable [RankQuotients.{0}]
variable [W.Reception] [W.Installed] (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable (S : Finset Nat.Primes) (hs : d.p ∉ S)

variable {I : Type} (U : UFrame I) (n : I → Mark d.p)
variable {J : Type} [Finite J] [(W.T.levelLock S).CanFold]
variable (y : J) (ls : I → J → ℤ)
variable {A : Stock W.bg.N.op W.store}
variable (g : Console W.M ((W.T.levelLock S).prod (Option J)).op A)
local notation "G" => Tower.Lock.prod (W.T.levelLock S) (Option J)

/-- Main trial ABI. -/
abbrev Audition {Θ : Type} {L : WireSys W.bg.N.op} (age : I → Θ)
    (inc : L.Emb A.sys) (res : A.sys.Spec L)
    (ans : ∀ i, Reply (W.act d h) L (n i)) :=
  Trial (W.receiver d h) g U n (fun i => W.hatch d h S hs y (ls i) _) age inc res ans

local notation "Solo" => W.Audition d h S hs U n y ls g
  (fun _ => ()) (Emb.id A.sys) (Spec.id A.sys)

private theorem stereo
    (pick : ∀ _i : I, Pickup (W.act d h).toPodium G)
    (p : Stereo (k := W.rxKit) (d := W.act d h) (W.tunerRX d h S hs) y U n ls pick) :
    Solo (fun i {_} x => output (W.act d h).toPodium (n i).w (W.bright d h).full
      (W.knob d h) g (pick i) x) :=
  ⟨fun i => (W.receiver d h).send g (n i) (pick i),
    Stereo.audit g (W.receiver d h) (W.mounted d h S hs)
      (Reception.spin d h S hs) p, fun _ {_} _ => rfl⟩

/-- Regular lag test. -/
theorem audition_lag [W.T.SecantLaws]
    {σ} (p : W.Landing d h S hs U n y ls σ) :
    Solo (fun i {_} x => W.answerH d h g (σ i) (n i).w x) := by
  obtain ⟨_,play,⟨late,wide⟩,off,pt⟩ := p
  exact W.stereo d h S hs U n y ls g _
    ((W.tunerRX d h S hs).stereo_lag (k := W.rxKit) play late wide off pt)

variable {AH : Stock W.bg.N.op W.store}
variable {B : Cloud} {Z : TFun W.bg.N.op B.N} {w : Weather A AH B Z}
variable {x : J} {z : I → Cyc.Pt d.p}
variable {O : Type} {V : UFrame O} (b : V.Branch U) (duration : O → ℝ)

/-- Long vertical test, at fixed durations growing from outer stage. -/
theorem audition_long [A.Sound]
    (forecast : W.Forecast d h S hs g w x y)
    (hw : w.Long)
    (hl : Tendsto duration V.f atTop)
    (pace : ∀ᶠ o in V.f, VSpan (b.over o) x ls z n (duration o)) :
    Solo (fun i {_} a => W.answerV d h S hs g y (ls i) (z i) (n i).w a) :=
  W.stereo d h S hs U n y ls g _
    (stereo_weather hw b hl (pace.mono fun _ => forecast.sounding))

variable [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K] [HaveDiagFlat]
variable {K : Type} [Finite K]
variable (j : Console W.M ((W.T.levelLock S).prod (Option K)).op AH)
variable {e : Option K ↪ Option J} {μ : Option J → Option K}
variable {res : ((W.T.levelLock S).prod (Option J)).Spec ((W.T.levelLock S).prod (Option K))}
variable {Θ : Type} (age : I → Θ)
variable (month : ∀ᶠ o in V.f, ∃ θ, ∀ᶠ i in (b.over o).f, age i = θ)
variable (kn : Binds y e μ res)
variable (fee : Mark.Hushed U n)

local notation "add" => Tower.Lock.reindex (W.T.levelLock S) e
local notation "pairing" => g.tie j res.op (Emb.op add)
local notation "Duo" => W.Audition d h S hs U n y ls g age
  (extension add g j) (g.full.liftSpec j.amp res.op)

include month kn fee

private theorem crossfade
    (pick : ∀ _i : I, Pickup (W.act d h).toPodium G)
    (p : Crossfade (k := W.rxKit) (d := W.act d h) (W.tunerRX d h S hs)
      y e res U n ls pick b)
    {ans : ∀ i, Reply (W.act d h) AH.sys (n i)}
    (eq : ∀ i {X} (a : AH.sys.pred X),
      output (W.act d h).toPodium (n i).w (W.bright d h).full (W.knob d h) g (pick i)
        (extension add g j a) = ans i a) :
    Duo ans :=
  ⟨fun i => (W.receiver d h).send g (n i) (pick i),
    Crossfade.audit g (W.receiver d h) (W.mounted d h S hs)
      (Reception.spin d h S hs) j kn
      (Reception.mute d h S hs y U n ls fee) month p, eq⟩

theorem audition_touchdown [W.T.SecantLaws]
    {σ} (p : W.Touchdown d h S hs U n y ls μ σ b) :
    Duo (fun i {_} x => W.answerH d h j (σ i) (n i).w x) := by
  obtain ⟨_,play,late,off,pt⟩ := p
  refine W.crossfade d h S hs U n y ls g b j age month kn fee _
    ((W.tunerRX d h S hs).crossfade_lag (k := W.rxKit) (d := W.act d h) kn play late off pt) ?_
  intro i _ a
  exact (W.tunerRX d h S hs).output_ingest_extension (k := W.rxKit)
    g (n i) _ (W.receiver d h).firm j (σ i) kn.back a

theorem audition_short
    (forecast : W.Forecast d h S hs g w x y)
    (hw : w.Laws pairing)
    (small : Tendsto duration V.f (𝓝[>] 0))
    (pace : ∀ᶠ o in V.f, VSpan (b.over o) x ls z n (duration o)) :
    Duo (fun i {_} a =>
      W.answerV d h S hs g y (ls i) (z i) (n i).w (extension add g j a)) :=
  W.crossfade d h S hs U n y ls g b j age month kn fee _
    (crossfade_weather e res j hw b small (pace.mono fun _ => forecast.sounding)) (fun _ {_} _ => rfl)

end Olympus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
