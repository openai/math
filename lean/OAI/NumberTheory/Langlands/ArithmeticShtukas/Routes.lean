module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Model
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Portal

/-!
# D era motions

Within D, we need inclusions and samples (only for constant
fiber frame). On a steady rise, we'll also need certain replays.
These will be used at a fixed wage counter so are not here.

The snow condition describes the geographic range where these
motions are needed: the D studio's arithmetic header, with spans
a.e. The latter then also holds deep into the epoch layers of
each tempo (by epoch self-integration).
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

abbrev form (r : x.Forms t) (g : J → I) : (x.pre g).Forms t :=
  fun j => r (g j)

abbrev rowIn (J : Type) (i : I) : J → (Σ _ : I, J) := fun j => ⟨i,j⟩

def Spans (U : UFrame I) : Prop := ∀ᶠ i in U.f, (x.isle i).Span

structure Snow (f : Face) (d : Deck U) : Prop extends x.Area f d where
  spans : x.Spans U

/-- D station on this terrain. -/
structure Port (t : Timbral m) (f : Face) (d : Deck U) (r : x.Forms t) :
    Prop extends x.Status t f d r where
  spans : x.Spans U

structure Incl (t : Timbral m) (f : Face)
    (d : Deck U) (r : x.Forms t) (d' : Deck U) (r' : x.Forms t) : Prop where
  src : x.Port t f d r
  tgt : x.Port t f d' r'
  sub : d ⊆ d'
  agree : Theme.Agree d r r'

end Alps.Rise

namespace Tyrol

open Alps Alps.Rise Lab.Venue

def Cofinal (d d' : Deck U) : Prop := ∃ a ∈ d, ∀ b ∈ d', b.tempo ≤ a.tempo

variable (M : Model t hp s l y)

namespace Model

variable (f : Face) (V : UFrame J) (x : Rise l y (Σ _ : I, J)) (r : x.Forms t)

abbrev row (i : I) := M.pod V (x.pre (rowIn J i)) f (x.form r (rowIn J i))

abbrev booths (α : x.Reads) :=
  fun i => (M.row f V x r i).v (α.pre (rowIn J i))

abbrev pics (α : x.Reads) :=
  fun i => (M.row f V x r i).pic (α.pre (rowIn J i))

end Model

structure Rail (f : Face) where
  hop {I : Type} (U : UFrame I) (x : Rise l y I) (r r' : x.Forms t) (α : x.Reads) :
    ((M.pod U x f r).v α).C ⟶ ((M.pod U x f r').v α).C
  scan {I J : Type} (U : UFrame I) (V : UFrame J) (x : Rise l y (Σ _ : I, J))
    (r : x.Forms t) (α : x.Reads) :
    ((M.pod (U.bindConst V) x f r).v α).C ⟶
      (mix U (M.booths f V x r α)).C

variable {M} {f : Face}

namespace Rail

variable (R : Rail M f)

abbrev portal (U : UFrame I) (V : UFrame J) (x : Rise l y (Σ _ : I, J))
    (r : x.Forms t) (α : x.Reads) :
    Wedge.Portal U ((M.pod (U.bindConst V) x f r).v α).C
      (fun i => (M.booths f V x r α i).C) where
  L := (Lab.Catalog.family U (M.booths f V x r α)).bup
  f := R.scan U V x r α

structure HopWorks (U : UFrame I) (x : Rise l y I) (r r' : x.Forms t) : Prop where
  passport (α) : ((M.pod U x f r).v α).Passport ((M.pod U x f r').v α)
    (.id _) 1 (R.hop U x r r' α)
  pass : Wedge.Picture.Pass (M.pod U x f r).pic (M.pod U x f r').pic (R.hop U x r r')

structure Back (U : UFrame I) (x : Rise l y I) (r r' : x.Forms t) : Prop where
  iso (α) : IsIso (R.hop U x r r' α)
  pass : letI := iso; Wedge.Picture.Pass (M.pod U x f r').pic (M.pod U x f r).pic
    (fun α => inv (R.hop U x r r' α))

structure ScanWorks (U : UFrame I) (V : UFrame J) (x : Rise l y (Σ _ : I, J))
    (r : x.Forms t) : Prop where
  passport (α) : ((M.pod (U.bindConst V) x f r).v α).Passport
    (mix U (M.booths f V x r α)) (.id _) 1 (R.scan U V x r α)
  scans : Wedge.Picture.Scan (M.pod (U.bindConst V) x f r).pic (M.pics f V x r)
    (R.portal U V x r)

end Rail
end Tyrol

namespace Alps.Rise

variable (x : Rise l y (Σ _ : I, J))

/-- D sampling configuration. -/
structure Choir (t : Timbral m) (f : Face)
    (d : Deck (U.bindConst V)) (d' : I → Deck V) (r : x.Forms t) : Prop where
  ci : U.CI
  port : x.Port t f d r
  sync : ∀ᶠ i in U.f, d.Sync (rowIn J i) (d' i)
  rows : ∀ᶠ i in U.f,
    (x.pre (rowIn J i)).Port t f (d' i) (x.form r (rowIn J i))

end Alps.Rise

namespace Tyrol.Rail
open Alps Alps.Rise Lab.Venue

variable {M : Model t hp s l y} {f : Face} (R : Rail M f)

/-- Laws within D. One fixed benchmark suffices (also into wage stalls). -/
structure RailRules (n : ℕ) : Prop where
  bench {I : Type} {U : UFrame I} {x : Rise l y I} {d r α} :
    x.Port t f (U := U) d r → ((M.pod U x f r).v α).P.Bench n
  hop {I : Type} {U : UFrame I} {x : Rise l y I} {d r d' r'} :
    x.Incl t f (U := U) d r d' r' → R.HopWorks U x r r'
  back {I : Type} {U : UFrame I} {x : Rise l y I} {d r d' r'} :
    x.Incl t f (U := U) d r d' r' → Cofinal d d' → R.Back U x r r'
  comp {I : Type} {U : UFrame I} {x : Rise l y I} {d r d' r' d'' r'' α} :
    x.Incl t f (U := U) d r d' r' → x.Incl t f (U := U) d' r' d'' r'' →
    R.hop U x r r' α ≫ R.hop U x r' r'' α = R.hop U x r r'' α
  scan {I J : Type} {U : UFrame I} {V : UFrame J} {x : Rise l y (Σ _ : I, J)}
    {d : Deck (U.bindConst V)} {di r} :
    x.Choir t f d di r → R.ScanWorks U V x r
  square {I J : Type} {U : UFrame I} {V : UFrame J} {x : Rise l y (Σ _ : I, J)}
    {d d' : Deck (U.bindConst V)} {di di' r r' α} :
    x.Choir t f d di r → x.Choir t f d' di' r' →
    x.Incl t f d r d' r' →
    (∀ᶠ i in U.f, (x.pre (rowIn J i)).Incl t f
      (di i) (x.form r (rowIn J i)) (di' i) (x.form r' (rowIn J i))) →
    R.hop (U.bindConst V) x r r' α ≫ R.scan U V x r' α =
      R.scan U V x r α ≫ mixMap U (M.booths f V x r α) (M.booths f V x r' α)
        (fun i => R.hop V (x.pre (rowIn J i)) (x.form r (rowIn J i)) (x.form r' (rowIn J i))
          (α.pre (rowIn J i)))

end Tyrol.Rail
end OAI.NumberTheory.Langlands.ArithmeticShtukas
