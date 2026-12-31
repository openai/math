module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Hymn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arches

/-!
# Crossing criterion

This is the main numeric subproblem: pull wages through the
Wing route to the two endpoints and compare them, given
the Bronze hypothesis and Hymns at good islands.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

abbrev destinations (hp : m.Polished) (s : g.Shop) (f : Face) (x : Channel l y U V) (e : Bool) :=
  fun j => goal hp s f (x.isle j) e

abbrev Wing.route (w : Wing hp s f x b i) (e : Bool) :
    (home f b i).C ⟶ (mix V (destinations hp s f x e)).C :=
  w.go ≫ Ketch.tail V (film hp s l) (depot B) f (x.yaw e) x.raw
    (i.roll x.oldLeg w.n)

abbrev Series (hp : m.Polished) (s : g.Shop) (x : Channel l y U V) (Q : Counter D f) :=
  ∀ e j, Wages hp s Q (x.isle j) e

namespace Series

variable (q : Series hp s x Q)

def Sung (μ : Mist l y t) (T : Rail M f) (n : ℕ) : Prop :=
  ∀ᶠ j in V.f, ∃ Y : Bay M Q (x.isle j), Y.Safe μ T n ∧
    ∀ e, Y.Hymn μ e (q e j)

abbrev endpoint (w : Wing hp s f x b i) (a : Q.dir.desk.Script) (e : Bool) :=
  Venue.bill V _ (w.route e) (fun j => q e j a)


end Series

structure Ready (w : Bool → Wing hp s f x b i) (d : Bronze M f x b i) : Prop where
  face : i.pal = f
  tempo : i.tempo.Valid
  age : ∃ p n g, b.Age U p n g f i.data
  wings (e) : (w e).Valid e
  lifts : d.Lifts w

def Crossing (M : Model t hp s l y) (f : Face) (x : Channel l y U V)
    (μ : Mist l y t) (T : Rail M f) (n : ℕ) : Prop :=
  ∀ {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
    {q : Series hp s x Q},
    q.Sung μ T n →
    ∀ {S₀ : Theme I} {K : Ac.{0}} [Tensor K] {b : Years K S₀} {i}
      {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i},
      Ready w d →
      ∀ {a}, Q.dir.Eligible a →
        q.endpoint (w false) a false = q.endpoint (w true) a true

structure Post (T : Rail M f) (n : ℕ) (x : Channel l y U V) : Prop where
  rail : T.Valid n
  oxygen : Oxygen t hp s l y f
  paint : Painter M f
  alpine : x.Alpine f
  ci : V.CI
  main : mainTempo.Valid

class CrossingLaw : Prop where
  cross [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I J : Type} {U : UFrame I} {V : UFrame J} {f : Face}
    {B : Backdrop} [QLinear B.N] {g : Foundry B S}
    {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
    {M : Model t hp s l y} {T : Rail M f} {n : ℕ} {x : Channel l y U V}
    (μ : Mist l y t) :
    Post T n x → Crossing M f x μ T n

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
