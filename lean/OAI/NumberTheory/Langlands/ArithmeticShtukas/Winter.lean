module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Model
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Pay
public import OAI.NumberTheory.Langlands.Staging

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture.Crop
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Pad

/-!
# Wedge criterion at a channel

The seam with incoming chronology. See `Model` for bare EP and recore
arrows.

* The input to a comparison consists of two actual motions out of an
  old station. They pay endpoint fees after further motion to final pad.
* `Bronze` is the hypothesis needed on this input: a lift into D years,
  which recovers the motions under EP, uniform in policy.
* `Winter` is the comparison result at a fixed channel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory Filter DG
open scoped _root_.Topology Ac
open LatticeModifications Place Supply Emission Rush

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

set_option backward.isDefEq.lazyProjDelta false

namespace Alps.Rise
variable (x : Rise l y I)

/-- Needed range of policies for Bronze: slots may use trivial spin,
and widths within h₁ where the island has span. -/
def Adept : x.Reads → Prop
  | .ep .. => True
  | .slot _ _ _ a =>
    (∀ i j, (a i).spin j = 1) ∧
    (∀ i, (x.isle i).Span → (a i).scale ≤ (x.isle i).h₁)

abbrev adeptEp (e : Bool) (σ : x.Orbit) : {α // x.Adept α} := ⟨x.ep e σ,trivial⟩

end Alps.Rise

namespace Alps.Channel

variable (x : Channel l y U V)

abbrev hall (c : Cabin) : Rise l y (StageIdx J) := ⟨x.isle ∘ Sigma.fst,c⟩

abbrev raw (j : J) := (x.isle j).W
abbrev yaw (e : Bool) (j : J) := (x.isle j).T e

abbrev oldLeg : U.Branch (stage V) := staged x.leg

abbrev movie (hp : m.Polished) (s : g.Shop) :=
  (Tyrol.film hp s l).finalYears x.raw

variable {T : Theme I}

abbrev deck (i : T.Pad U) : Deck (stage V) :=
  {⟨i.tempo.roll x.oldLeg, i.pal, i.name⟩}

structure Alpine (f : Face) : Prop where
  unary : ∃ j, f.slots = {j}
  open' : x.Open f
  ratio : Tendsto (fun j => (x.isle j).h₃ / (x.isle j).h₁) V.f (𝓝 1)

end Alps.Channel

namespace Tyrol
open Alps

variable (M : Model t hp s l y) (f : Face) (x : Channel l y U V)

abbrev Tariff (hp : m.Polished) (s : g.Shop) (l : S.Scope p) :=
  (film hp s l).Tariff (depot B)

variable {T : Theme I} {K : Ac.{0}} [Tensor K]
variable (b : Years K T) (i : T.Pad U)

abbrev home := b.venue U .direct f i.data
abbrev homePic : Wedge.Picture (b.scene U f i.data).seed where
  C := (home f b i).C
  gen := (b.scene U f i.data).gen .direct

structure Wing (hp : m.Polished) (s : g.Shop) (f : Face) (x : Channel l y U V)
    (b : Years K T) (i : T.Pad U) where
  n : ((m.script S).theme (StageIdx J)).Records
  go : (home f b i).C ⟶ ((x.movie hp s).venue (stage V) .direct f n).C

namespace Wing
variable {f x b i} (w : Wing hp s f x b i)

abbrev Valid (e : Bool) :=
  ((film hp s l).finalPatch (x.yaw e)).Tight (x.deck i) w.n

abbrev pay (a : Tariff hp s l) (e : Bool) : (home f b i).C.Obj → ℂ :=
  Ketch.pay V a f (x.yaw e) x.raw (i.roll x.oldLeg w.n) w.go
end Wing

structure Bronze (M : Model t hp s l y) (f : Face) (x : Channel l y U V)
    (b : Years K T) (i : T.Pad U) where
  rate : ℝ
  seat (c : Cabin) : (x.hall c).Forms t
  go (c : Cabin) (α : {α // (x.hall c).Adept α}) :
    (home f b i).C ⟶ ((M.pod (stage V) (x.hall c) f (seat c)).v α.val).C

variable {M f x b i}

namespace Bronze
variable (d : Bronze M f x b i) (w : Bool → Wing hp s f x b i)

abbrev pod (c) := M.pod (stage V) (x.hall c) f (d.seat c)

structure Lifts : Prop where
  status (c) : (x.hall c).Status t f (x.deck i) (d.seat c)
  pairs (c k : Cabin) (ρ : k.Reindex c) :
    M.paint (x.hall c) ρ (d.seat c) = d.seat k
  passport (c α) :
    (home f b i).Passport ((d.pod c).v α.val) (.id _) d.rate (d.go c α)
  pass (c) : ∃ (H : Graph) (u : H.Map (b.scene U f i.data).seed),
    (homePic f b i).gen.Padded u ∧
    Wedge.Picture.Pass (fun _ => (homePic f b i).trim u) (fun α : {α // (x.hall c).Adept α} => (d.pod c).pic α.val) (d.go c)
  epic (c e σ) :
    d.go c ((x.hall c).adeptEp e σ) ≫
      M.epic (stage V) (x.hall c) f (d.seat c) e σ ((w e).n.pull Sigma.fst) =
    (w e).go ≫ (x.hall c).echo hp s (stage V) f (w e).n

  recore (c k : Cabin) (ρ : k.Reindex c)
    (α : {α // (x.hall c).Adept α}) (β : {β // (x.hall k).Adept β}) :
    Policy.Recore ρ α.val β.val →
    d.go c α ≫
      M.recore (stage V) (x.hall c) f ρ (d.seat c) (d.seat k) α.val β.val =
    d.go k β

end Bronze

/-- Comparison result. The area assumption isn't needed if a lift
is already in hand; in practice it can help to exhibit it. -/
structure Winter (M : Model t hp s l y) (f : Face) (x : Channel l y U V)
    (a : Tariff hp s l) : Prop where
  alpine : x.Alpine f
  area {T : Theme I} (i : T.Pad U) (c) : i.pal = f → i.tempo.Valid →
    (x.hall c).Area f (x.deck i)
  compare {T : Theme I} {K : Ac.{0}} [Tensor K]
    {b : Years K T} {i : T.Pad U} {p : b.Buttons} {n : ℕ → ℕ} {d : Deck U}
    (w : Bool → Wing hp s f x b i) (B : Bronze M f x b i) :
    i.pal = f → i.tempo.Valid →
    b.Age U p n d f i.data →
    (∀ e, (w e).Valid e) →
    B.Lifts w →
    (w false).pay a false = (w true).pay a true

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
