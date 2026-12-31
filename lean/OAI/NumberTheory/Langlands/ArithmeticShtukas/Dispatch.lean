module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Express
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cairn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Chorus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hearth

/-!
# Express traffic through the thin halls

Our Tyrol model uses yearwise trim. This lets samples use *literally*
the same raw years when comparing row and block. To prove the rail
laws, we'll work with any raw years that stay. Trim is one instance.
-/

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

open Cart

namespace Alps.Rise

variable (x : Rise l y I)

/-- Configuration for hop, at the effective (already trimmed) records. -/
structure Shift (t : Timbral m) (f : Face)
    (d : Deck U) (r : x.Forms t) (d' : Deck U) (r' : x.Forms t) : Prop where
  src : x.Stay t f d r
  tgt : x.Stay t f d' r'
  sub : d ⊆ d'
  agree : Theme.Agree d r r'

/-- Configuration for scan, at the effective records. -/
structure Hum (x : Rise l y (Σ _ : I, J)) (t : Timbral m) (f : Face)
    (d : Deck (U.bindConst V)) (di : I → Deck V) (r : x.Forms t) : Prop where
  ci : U.CI
  flat : x.Stay t f d r
  sync : ∀ᶠ i in U.f, d.Sync (rowIn J i) (di i)
  rows : ∀ᶠ i in U.f,
    (x.row i).Stay t f (di i) (x.form r (rowIn J i))

open Tyrol

variable {x} {hp : m.Polished}

omit [JacketKit] in
lemma Incl.shift (ox : Oxygen t hp s l y f)
    {d d' : Deck U} {r r'} (h : x.Incl t f d r d' r') :
    x.Shift t f d (x.trim r) d' (x.trim r') where
  src := h.src.trim_stay ox
  tgt := h.tgt.trim_stay ox
  sub := h.sub
  agree := by rw [h.src.trim_eq, h.tgt.trim_eq]; exact h.agree

omit [JacketKit] in
lemma Choir.hum (ox : Oxygen t hp s l y f)
    {x : Rise l y (Σ _ : I, J)}
    {d : Deck (U.bindConst V)} {di r} (h : x.Choir t f d di r) :
    x.Hum t f d di (x.trim r) where
  ci := h.ci
  flat := h.port.trim_stay ox
  sync := h.sync
  rows := h.rows.mono fun _ k => k.trim_stay ox

lemma Port.trim_paint {k : Cabin} {ρ : k.Reindex x.cabin} {d : Deck U} {r w}
    (h : x.Port t f d r) (k' : (x.recore k).Port t f d w)
    (eq : (polar c).paint x ρ r = w) :
    x.paint c.amber.valid ρ (x.trim r) = (x.recore k).trim w := by
  rw [h.trim_eq, k'.trim_eq]; exact eq

end Alps.Rise

namespace Tyrol

structure Dispatch (μ : Mist l y t) (c : t.DayRights s l y Flt) (f : Face) : Prop where
  ox : Oxygen t c.mood.polished s l y f
  snow : Snowman c μ
  sep : ∀ a, Display.Separable a t.pod
  ferry : FerryLaw c
  wind : Crosswind c
  cornice : Cornice μ c
  cairn : Cairn μ c
  music : Canticle μ c
  hearth : Hearth c μ
  plays {I : Type} {U : UFrame I} {x : Rise l y I} {d : Deck U}
      {r : x.Forms t} (h : x.Stay t f d r) (α : x.Reads) :
    ∃ b, (((h.thin c).platform α).full).Production f.cone b

end Tyrol

namespace Alps.Rise.RawD

/-! Abbreviations for thin bare corners. -/

variable {x : Rise l y I} {r r' : x.Forms t}
variable (rd : x.RawD s r) (rd' : x.RawD s r') (c : t.DayRights s l y Flt) (U : UFrame I) (f : Face)

abbrev summit := rd.station c.amber.valid U f x.W₀
abbrev vista := rd.thyme c.amber.valid U f x.W₀
abbrev ridgePod := rd.pod c.amber.valid U f
abbrev stair := rd.climbPtr rd' c.amber.valid U f x.W₀
abbrev liftUp := rd.climb rd' c.amber.valid U f x.W₀

end Alps.Rise.RawD
end OAI.NumberTheory.Langlands.ArithmeticShtukas
