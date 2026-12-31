module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.RawD.Sampling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Choir
public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.DisplayAPI

/-!
# Sampling in D
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory _root_.Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {x : Rise l y (Σ _ : I, J)} {r : x.Forms t} {f : Face}

namespace Rise.RawD

variable (rd : x.RawD s r) (v : t.Valid) (U : UFrame I) (V : UFrame J) (f : Face)
  (H : (Σ _ : I, J) → ℝ)

open Wedge

def holly (α : x.Reads) :
    Picture ((rd.hedge v (U.bindConst V) f H).grove.seeds (bareHead f).eff) :=
  let X := (rd.sleigh v U V f H α).front f.cone
  ⟨(center X).C, gens X⟩

abbrev sprig (i) :
    (x.pre (rowIn J i)).RawD s (x.form r (rowIn J i)) :=
  fun j => rd ⟨i,j⟩

def mistle (α : x.Reads) (i) :
    Picture (((rd.sprig i).hedge v V f (H ∘ rowIn J i)).grove.seeds (bareHead f).eff) :=
  let X := ((rd.sprig i).platform v V f (H ∘ rowIn J i) (α.pre (rowIn J i))).full.scene f.cone
  ⟨(center X).C, gens X⟩

abbrev jingle (α : x.Reads) :
    Portal U (rd.holly v U V f H α).C (fun i => (rd.mistle v V f H α i).C) :=
  let w := rd.sleigh v U V f H α
  ⟨(w.family f.cone).bup, w.scan f.cone⟩

structure Rings : Prop where
  sings (α) : (rd.sleigh v U V f H α).Sings f.cone
  pinned (α) : (rd.sleigh v U V f H α).Pinned f.cone
  scan : Picture.Scan (rd.holly v U V f H) (rd.mistle v V f H) (rd.jingle v U V f H)

end Rise.RawD

open Rise

variable [JacketKit] {Flt : Fleet B.rates p}
variable (μ : Mist l y t) (c : t.DayRights s l y Flt)

structure Canticle : Prop where
  rings {I J : Type} {U : UFrame I} {V : UFrame J}
      {x : Rise l y (Σ _ : I, J)} {r : x.Forms t} {f : Face}
      {d : Deck (U.bindConst V)} {e : I → Deck V} {H : (Σ _ : I, J) → ℝ}
      (rd : x.RawD s r) (h : x.Stay t f d r) :
    Tale μ c (h.bare c H) → U.CI →
    (∀ᶠ i in U.f, ∃ g : (x.pre (rowIn J i)).Stay t f (e i) (x.form r (rowIn J i)),
      Tale μ c (g.bare c (H ∘ rowIn J i))) →
    rd.Rings c.amber.valid U V f H

variable {μ c}

lemma Canticle.thin (k : Canticle μ c) {d : Deck (U.bindConst V)} {e : I → Deck V}
    (rd : x.RawD s r) (h : x.Stay t f d r) (ci : U.CI)
    (rows : ∀ᶠ i in U.f, (x.pre (rowIn J i)).Stay t f (e i) (x.form r (rowIn J i))) :
    rd.Rings c.amber.valid U V f x.W₀ :=
  k.rings rd h (.thin _) ci (e := e) (rows.mono fun _ j => ⟨j,.thin _⟩)

end

class ChorusKit : Prop where
  canticle [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {m : Actual B p} {t : Timbral m}
      {g : Foundry B S} {s : g.Shop}
      {Flt : Fleet B.rates p} {μ : Mist l y t} {c : t.DayRights s l y Flt} :
    Snowman c μ → (∀ a, Display.Separable a t.pod) → Canticle μ c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
